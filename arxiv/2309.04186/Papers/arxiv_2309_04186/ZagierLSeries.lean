module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Chatzakos, Gergely Harcos, Ikuya
   Kaneko, "The Prime Geodesic Theorem in Arithmetic Progressions", arXiv:2309.04186 (v1),
   https://arxiv.org/abs/2309.04186v1 (DOI: https://doi.org/10.1093/imrn/rnae198). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.LFunctions.DirichletBounds
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LSeries.Convolution

/-!
# Zagier's $L$-Series, Coefficients $\lambda_q(\delta)$, and Vertical-Strip Bounds

Formalizes fundamental-discriminant and conductor decompositions, Zagier's $L$-series
$L(s, \delta)$, its $p$-removed continuation $L^p(s, \delta)$, arithmetic coefficients
$\lambda_q(\delta)$, Dirichlet series representations, and critical-line and vertical-strip bounds.

## Main declarations

- `isFundamentalDiscr_pos_two_fac`, `fundDiscr_two_fac_cases`,
  `Papers.arxiv_2309_04186.fundDiscr_odd_fac_le_one`.
- `Papers.arxiv_2309_04186.existsUnique_fundDiscr_conductor`, `Papers.arxiv_2309_04186.fundDiscr`,
  `Papers.arxiv_2309_04186.conductor`, `Papers.arxiv_2309_04186.sq_sub_four_pos`,
  `sq_sub_four_emod_four`, `not_isSquare_sq_sub_four`.
- `Papers.arxiv_2309_04186.zagierFactor`, `Papers.arxiv_2309_04186.zagierLSeries`,
  `zagierLSeriesRemoved`, `zagierLSeries_one_eq_sum`,
  `Papers.arxiv_2309_04186.differentiable_zagierLSeriesRemoved`,
  `Papers.arxiv_2309_04186.zagierLSeries_one_eq_mul_zagierLSeriesRemoved`.
- `Papers.arxiv_2309_04186.zagierCoeff`, `Papers.arxiv_2309_04186.zagierCoeff_one`,
  `zagierCoeff_mul_of_coprime`, `abs_zagierCoeff_le`,
  `Papers.arxiv_2309_04186.hasSum_zagierLSeries_of_one_lt_re`,
  `Papers.arxiv_2309_04186.hasSum_zagierLSeriesRemoved_of_one_lt_re`.
- `Papers.arxiv_2309_04186.norm_zagierLSeriesRemoved_critical_line_le`,
  `Papers.arxiv_2309_04186.exists_norm_zagierLSeriesRemoved_le_on_strip`.

## Source correspondence

- arXiv:2309.04186v1: lines 202–218, Eq. (2.3), 275–278, and 328–364.
-/

@[expose] public section

namespace Papers.arxiv_2309_04186

open Complex Finset ArithmeticFunction
open TauCeti.Multiquadratic
open scoped Moebius

/-! ### Section 1: Fundamental Discriminant Decomposition -/

/-- Every fundamental discriminant `D` satisfies either `D % 4 = 1` with `D` squarefree, or
`D = 4 * m` with `m` squarefree and `m % 4 = 2` or `m % 4 = 3`. -/
theorem isFundamentalDiscr_pos_two_fac {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    (D % 4 = 1 ∧ Squarefree D) ∨
      ∃ m : ℤ, D = 4 * m ∧ Squarefree m ∧ (m % 4 = 2 ∨ m % 4 = 3) :=
  (Int.isFundamentalDiscr_iff_squarefree.mp hD).elim Or.inl fun ⟨_, h1, h2⟩ ↦
    Or.inr ⟨D / 4, by omega, h1, h2⟩

private lemma four_mul_factorization_two {D m : ℤ} (hm : D = 4 * m) (hm0 : m ≠ 0) :
    D.natAbs.factorization 2 = 2 + m.natAbs.factorization 2 := by
  have hm0' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
  have h4m : D.natAbs = 4 * m.natAbs := by
    have := congrArg Int.natAbs hm; simpa [Int.natAbs_mul] using this
  rw [h4m, Nat.factorization_mul (by decide) hm0', Finsupp.add_apply,
    show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_apply]; simp

/-- For a positive fundamental discriminant `D`, the `2`-adic valuation of `D.natAbs` is
`0`, `2`, or `3`. -/
theorem fundDiscr_two_fac_cases {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hpos : 0 < D) :
    D.natAbs.factorization 2 = 0 ∨ D.natAbs.factorization 2 = 2 ∨
      D.natAbs.factorization 2 = 3 := by
  rcases isFundamentalDiscr_pos_two_fac hD with ⟨_, _⟩ | ⟨m, hm, hmsf, hm4⟩
  · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd (by omega))
  · have hm0 : m.natAbs ≠ 0 := by omega
    have hmfac := four_mul_factorization_two hm (by omega)
    rcases hm4 with hm2 | hm3
    · have hm4' : ¬ (2 ^ 2 ∣ m.natAbs) := fun h ↦ (Int.isUnit_iff.not.mpr (by decide))
        (hmsf 2 (Int.natCast_dvd.mpr (by simpa [sq] using h)))
      have h2lt := not_le.mp fun h ↦
        hm4' ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h)
      have h2ge : 1 ≤ m.natAbs.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp
          (by rw [pow_one]; exact Int.natCast_dvd.mp ⟨2 * (m / 4) + 1, by omega⟩)
      right; right; omega
    · have hm20 : m.natAbs.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h ↦ by
        have : (2 : ℤ) ∣ m := Int.natCast_dvd.mpr h; omega
      rw [hm20] at hmfac; omega

private lemma exists_prime_sq_dvd_of_not_squarefree {x : ℤ} (hsf : ¬ Squarefree x) :
    ∃ p : ℕ, p.Prime ∧ ((p : ℤ) ^ 2) ∣ x := by
  have hnot := Nat.squarefree_iff_prime_squarefree.not.mp fun h ↦ hsf (Int.squarefree_natAbs.mp h)
  push Not at hnot; obtain ⟨p, hp, hp2⟩ := hnot
  exact ⟨p, hp, Int.natCast_dvd.mpr (by simpa [sq] using hp2)⟩

private lemma natAbs_lt_of_pos_lt {k x : ℤ} {n : ℕ} (hk : 0 < k) (hx : 0 < x)
    (hlt : k < x) (hxn : x.natAbs ≤ n) : k.natAbs < n :=
  lt_of_lt_of_le (Int.ofNat_lt.mp (by
    simpa [Int.natAbs_of_nonneg hk.le, Int.natAbs_of_nonneg hx.le] using hlt)) hxn

private lemma fundDiscr_existence {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) :
    ∃ D : ℤ, ∃ l : ℕ, 1 < D ∧ Int.IsFundamentalDiscr D ∧ 1 ≤ l ∧ δ = D * (l : ℤ) ^ 2 := by
  classical
  have hrec : ∀ n : ℕ, ∀ x : ℤ, x.natAbs ≤ n → 0 < x → (x % 4 = 0 ∨ x % 4 = 1) →
      ¬ IsSquare x →
      ∃ D : ℤ, ∃ l : ℕ, 1 < D ∧ Int.IsFundamentalDiscr D ∧ 1 ≤ l ∧ x = D * (l : ℤ) ^ 2 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxn hxpos hxmod hxnsq
      by_cases hsf : Squarefree x
      · have hx4 : x % 4 = 1 := hxmod.elim (fun h0 ↦ absurd (hsf 2 (Int.dvd_of_emod_eq_zero h0))
          (Int.isUnit_iff.not.mpr (by decide))) id
        have hx1 : 1 < x := (by omega : x = 1 ∨ 1 < x).elim
          (fun h ↦ False.elim (hxnsq ⟨1, by rw [h]; norm_num⟩)) id
        exact ⟨x, 1, hx1, Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hx4, hsf⟩),
          le_rfl, by simp⟩
      · obtain ⟨p, hp, k, hk⟩ := exists_prime_sq_dvd_of_not_squarefree hsf
        have hkpos : 0 < k := by nlinarith [pow_pos (Int.natCast_pos.mpr hp.pos) 2]
        by_cases hp2 : p = 2
        · subst hp2; have h4 : x = 4 * k := by simpa [sq] using hk
          by_cases hkmod : k % 4 = 0 ∨ k % 4 = 1
          · obtain ⟨D, l, hD1, hD, hl1, rfl⟩ := ih k.natAbs
              (natAbs_lt_of_pos_lt hkpos hxpos (by omega) hxn) k le_rfl hkpos hkmod
              (fun ⟨r, hr⟩ ↦ hxnsq ⟨2 * r, by rw [h4, hr]; ring⟩)
            exact ⟨D, 2 * l, hD1, hD, by omega, by push_cast; rw [h4]; ring⟩
          · have hk23 : k % 4 = 2 ∨ k % 4 = 3 := by omega
            by_cases hksf : Squarefree k
            · exact ⟨x, 1, by omega,
                by rw [h4]; exact Int.isFundamentalDiscr_four_mul.mpr ⟨hksf, hk23⟩,
                le_rfl, by simp⟩
            · obtain ⟨q, hq, m, hm⟩ := exists_prime_sq_dvd_of_not_squarefree hksf
              have hqodd : q ≠ 2 := by
                rintro rfl; have : (4 : ℤ) ∣ k := ⟨m, by simpa [sq] using hm⟩; omega
              have h4m_pos : 0 < 4 * m := by nlinarith [hq.two_le]
              have hqm : (4 * m) * (q : ℤ) ^ 2 = x := by rw [h4, hm]; ring
              have h4mlt : 4 * m < x := by
                nlinarith [show (1 : ℤ) < (q : ℤ) ^ 2 by nlinarith [hq.two_le]]
              obtain ⟨D, l, hD1, hD, hl1, h4m_eq⟩ := ih (4 * m).natAbs
                (natAbs_lt_of_pos_lt h4m_pos hxpos h4mlt hxn) (4 * m) le_rfl h4m_pos
                (Or.inl (by omega)) (fun ⟨r, hr⟩ ↦ hxnsq ⟨r * q, by rw [← hqm, hr]; ring⟩)
              exact ⟨D, q * l, hD1, hD, Nat.mul_pos hq.pos hl1,
                by rw [← hqm, h4m_eq]; push_cast; ring⟩
        · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
          have hp2_mod : ((p : ℤ) ^ 2) % 4 = 1 := by
            rcases (by omega : (p : ℤ) % 4 = 1 ∨ (p : ℤ) % 4 = 3) with h | h <;>
              simp [sq, Int.mul_emod, h]
          have hkmod : k % 4 = 0 ∨ k % 4 = 1 := by
            have hxk := congrArg (· % 4) hk
            rw [Int.mul_emod, hp2_mod, one_mul, Int.emod_emod] at hxk
            rcases hxmod with h0 | h1 <;> [left; right] <;> omega
          have hklt : k < x := by nlinarith [show (1 : ℤ) < (p : ℤ) ^ 2 by nlinarith [hp.two_le]]
          obtain ⟨D, l, hD1, hD, hl1, rfl⟩ := ih k.natAbs
            (natAbs_lt_of_pos_lt hkpos hxpos hklt hxn) k le_rfl hkpos hkmod
            (fun ⟨r, hr⟩ ↦ hxnsq ⟨(p : ℤ) * r, by rw [hk, hr]; ring⟩)
          exact ⟨D, p * l, hD1, hD, Nat.mul_pos hp.pos hl1, by push_cast; rw [hk]; ring⟩
  exact hrec δ.natAbs δ le_rfl hpos hmod hnsq

/-- For a positive fundamental discriminant `D` and an odd prime `q ≠ 2`, the `q`-adic valuation
of `D.natAbs` is at most `1`. -/
theorem fundDiscr_odd_fac_le_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDp : 0 < D)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : D.natAbs.factorization q ≤ 1 := by
  have hq2_ndvd : ¬ (q ^ 2) ∣ D.natAbs := fun hdvd ↦ by
    have hqu : ¬ IsUnit (q : ℤ) := Int.isUnit_iff.not.mpr (by have := hq.two_le; omega)
    rcases isFundamentalDiscr_pos_two_fac hD with ⟨_, hsf⟩ | ⟨m, hm, hmsf, _⟩
    · exact hqu (hsf q (by simpa [sq] using Int.natCast_dvd.mpr hdvd))
    · have hm4 : D.natAbs = 4 * m.natAbs := by
        have := congrArg Int.natAbs hm; simpa [Int.natAbs_mul] using this
      have hq_cop : (q ^ 2).Coprime 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (hq.coprime_iff_not_dvd.mpr fun hd ↦
          hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)).pow 2 2
      exact hqu (hmsf q (by
        simpa [sq] using Int.natCast_dvd.mpr (hq_cop.dvd_of_dvd_mul_left (hm4 ▸ hdvd))))
  have hlt : D.natAbs.factorization q < 2 := not_le.mp fun h ↦
    hq2_ndvd ((hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hDp.ne')).mpr h)
  omega

private lemma mod_four_disjoint_of_mul_sq {D₁ D₂ : ℤ} {l₁ l₂ : ℕ} (hD₁pos : 0 < D₁)
    (hD₂pos : 0 < D₂) (hD₁ : Int.IsFundamentalDiscr D₁) (hD₂ : Int.IsFundamentalDiscr D₂)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (heq : D₁ * (l₁ : ℤ) ^ 2 = D₂ * (l₂ : ℤ) ^ 2)
    (hv1 : D₁.natAbs.factorization 2 = 0) (hv2 : D₂.natAbs.factorization 2 = 2) : False := by
  have hD₁4 : D₁ % 4 = 1 := by
    rcases isFundamentalDiscr_pos_two_fac hD₁ with ⟨h, _⟩ | ⟨m, rfl, _, _⟩
    · exact h
    · have : 2 ∣ (4 * m).natAbs := by
        rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_left (by decide) _
      exact absurd (Nat.Prime.factorization_pos_of_dvd Nat.prime_two
        (Int.natAbs_ne_zero.mpr hD₁pos.ne') this) (by omega)
  obtain ⟨m, hm, _, hm4⟩ := (isFundamentalDiscr_pos_two_fac hD₂).resolve_left fun ⟨h, _⟩ ↦ by
    have : D₂.natAbs.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega); omega
  have hm3 : m % 4 = 3 := hm4.resolve_left fun hm2 ↦ by
    have h1 : 1 ≤ m.natAbs.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
        (by rw [pow_one]; exact Int.natCast_dvd.mp ⟨2 * (m / 4) + 1, by omega⟩)
    have h2 := four_mul_factorization_two hm (by omega); omega
  have hnat : D₁.natAbs * l₁ ^ 2 = D₂.natAbs * l₂ ^ 2 := by
    have := congrArg Int.natAbs heq; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hfac := congrArg (fun n : ℕ ↦ n.factorization 2) hnat
  rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hD₁pos.ne') (pow_ne_zero 2 (by omega)),
    Nat.factorization_mul (Int.natAbs_ne_zero.mpr hD₂pos.ne') (pow_ne_zero 2 (by omega)),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hv1, hv2] at hfac
  set k := l₂.factorization 2
  have hl1_fac : l₁.factorization 2 = k + 1 := by omega
  set a := l₁ / 2 ^ (k + 1); set b := l₂ / 2 ^ k
  have ha_eq : l₁ = 2 ^ (k + 1) * a := by
    dsimp only [a]; rw [← hl1_fac]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd l₁ 2)).symm
  have hb_eq : l₂ = 2 ^ k * b := (Nat.mul_div_cancel' (Nat.ordProj_dvd l₂ 2)).symm
  have ha_odd : (a : ℤ) ^ 2 % 4 = 1 := by
    have : ¬ 2 ∣ a := by
      dsimp only [a]; rw [← hl1_fac]; exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rcases (by omega : (a : ℤ) % 4 = 1 ∨ (a : ℤ) % 4 = 3) with h | h <;> simp [sq, Int.mul_emod, h]
  have hb_odd : (b : ℤ) ^ 2 % 4 = 1 := by
    have : ¬ 2 ∣ b := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rcases (by omega : (b : ℤ) % 4 = 1 ∨ (b : ℤ) % 4 = 3) with h | h <;> simp [sq, Int.mul_emod, h]
  have heq' : (4 * (2 ^ k : ℤ) ^ 2) * (D₁ * (a : ℤ) ^ 2) =
      (4 * (2 ^ k : ℤ) ^ 2) * (m * (b : ℤ) ^ 2) := by
    calc (4 * (2 ^ k : ℤ) ^ 2) * (D₁ * (a : ℤ) ^ 2) = D₁ * (l₁ : ℤ) ^ 2 := by
          rw [ha_eq]; push_cast; ring
      _ = D₂ * (l₂ : ℤ) ^ 2 := heq
      _ = (4 * (2 ^ k : ℤ) ^ 2) * (m * (b : ℤ) ^ 2) := by rw [hm, hb_eq]; push_cast; ring
  have hmod4 := congrArg (· % 4) (mul_left_cancel₀ (by positivity : (4 * (2 ^ k : ℤ) ^ 2) ≠ 0) heq')
  rw [Int.mul_emod D₁, ha_odd, Int.mul_emod m, hb_odd, hD₁4, hm3] at hmod4; simp at hmod4

private lemma fundDiscr_uniqueness {D₁ D₂ : ℤ} {l₁ l₂ : ℕ}
    (hD₁pos : 0 < D₁) (hD₂pos : 0 < D₂)
    (hD₁ : Int.IsFundamentalDiscr D₁) (hD₂ : Int.IsFundamentalDiscr D₂)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (heq : D₁ * (l₁ : ℤ) ^ 2 = D₂ * (l₂ : ℤ) ^ 2) :
    D₁ = D₂ ∧ l₁ = l₂ := by
  have hD_eq : D₁ = D₂ := by
    have hnat : D₁.natAbs * l₁ ^ 2 = D₂.natAbs * l₂ ^ 2 := by
      have := congrArg Int.natAbs heq; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hD₁0 := Int.natAbs_ne_zero.mpr hD₁pos.ne'; have hD₂0 := Int.natAbs_ne_zero.mpr hD₂pos.ne'
    have habs : D₁.natAbs = D₂.natAbs := Nat.factorization_inj hD₁0 hD₂0 (Finsupp.ext fun p ↦ by
      by_cases hp : p.Prime
      · have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hnat
        rw [Nat.factorization_mul hD₁0 (pow_ne_zero 2 (by omega)),
          Nat.factorization_mul hD₂0 (pow_ne_zero 2 (by omega)), Finsupp.add_apply,
          Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
          Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hfac
        by_cases hp2 : p = 2
        · subst hp2
          rcases fundDiscr_two_fac_cases hD₁ hD₁pos with h | h | h <;>
            rcases fundDiscr_two_fac_cases hD₂ hD₂pos with h' | h' | h'
          all_goals first
            | omega
            | exact False.elim (mod_four_disjoint_of_mul_sq
                hD₁pos hD₂pos hD₁ hD₂ hl₁ hl₂ heq h h')
            | exact False.elim (mod_four_disjoint_of_mul_sq
                hD₂pos hD₁pos hD₂ hD₁ hl₂ hl₁ heq.symm h' h)
        · have h1 := fundDiscr_odd_fac_le_one hD₁ hD₁pos hp hp2
          have h2 := fundDiscr_odd_fac_le_one hD₂ hD₂pos hp hp2; omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp])
    omega
  subst hD_eq
  exact ⟨rfl, by have : (l₁ : ℤ) ^ 2 = (l₂ : ℤ) ^ 2 := mul_left_cancel₀ hD₁pos.ne' heq; nlinarith⟩

/-- For any nonsquare positive discriminant `δ > 0` (`δ % 4 = 0 ∨ δ % 4 = 1`), there exists a
unique pair `(D, l)` with `1 < D`, `Int.IsFundamentalDiscr D`, `1 ≤ l`, and `δ = D * l^2`. -/
theorem existsUnique_fundDiscr_conductor {δ : ℤ} (hpos : 0 < δ)
    (hmod : δ % 4 = 0 ∨ δ % 4 = 1) (hnsq : ¬ IsSquare δ) :
    ∃! p : ℤ × ℕ,
      1 < p.1 ∧ Int.IsFundamentalDiscr p.1 ∧ 1 ≤ p.2 ∧ δ = p.1 * (p.2 : ℤ) ^ 2 := by
  obtain ⟨D, l, hD1, hD, hl1, hδ⟩ := fundDiscr_existence hpos hmod hnsq
  refine ⟨(D, l), ⟨hD1, hD, hl1, hδ⟩, fun ⟨D', l'⟩ ⟨_, hD', hl'1, hδ'⟩ ↦ ?_⟩
  have h := fundDiscr_uniqueness (by linarith) (by linarith) hD' hD hl'1 hl1 (hδ'.symm.trans hδ)
  exact Prod.ext h.1 h.2

/-- The fundamental discriminant `D > 1` in the canonical decomposition `δ = D * l ^ 2`. -/
noncomputable def fundDiscr (δ : ℤ) : ℤ := by
  classical
  exact if h : 0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ then
    (existsUnique_fundDiscr_conductor h.1 h.2.1 h.2.2).choose.1 else 0

/-- The conductor `l ≥ 1` in the canonical decomposition `δ = D * l ^ 2`. -/
noncomputable def conductor (δ : ℤ) : ℕ := by
  classical
  exact if h : 0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ then
    (existsUnique_fundDiscr_conductor h.1 h.2.1 h.2.2).choose.2 else 0

private lemma fundDiscr_spec {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) :
    1 < fundDiscr δ ∧ Int.IsFundamentalDiscr (fundDiscr δ) ∧ 1 ≤ conductor δ ∧
      δ = fundDiscr δ * (conductor δ : ℤ) ^ 2 := by
  classical
  have hc : 0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ := ⟨hpos, hmod, hnsq⟩
  simp only [fundDiscr, conductor, hc]
  exact (existsUnique_fundDiscr_conductor hpos hmod hnsq).choose_spec.1

/-- `1 < fundDiscr δ` for every positive nonsquare discriminant `δ`. -/
theorem one_lt_fundDiscr {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) : 1 < fundDiscr δ := (fundDiscr_spec hpos hmod hnsq).1

/-- `Int.IsFundamentalDiscr (fundDiscr δ)` for every positive nonsquare discriminant `δ`. -/
theorem isFundamentalDiscr_fundDiscr {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) : Int.IsFundamentalDiscr (fundDiscr δ) :=
  (fundDiscr_spec hpos hmod hnsq).2.1

/-- `1 ≤ conductor δ` for every positive nonsquare discriminant `δ`. -/
theorem one_le_conductor {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) : 1 ≤ conductor δ := (fundDiscr_spec hpos hmod hnsq).2.2.1

/-- Canonical decomposition `δ = fundDiscr δ * (conductor δ) ^ 2`. -/
theorem fundDiscr_mul_conductor_sq {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) : δ = fundDiscr δ * (conductor δ : ℤ) ^ 2 :=
  (fundDiscr_spec hpos hmod hnsq).2.2.2

private lemma discr_cond_of_eq_mul_sq {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ := by
  refine ⟨by rw [hδ]; positivity, ?_, fun ⟨r, hr⟩ ↦ hD.not_isSquare_rat hD1.ne'
    ⟨(r : ℚ) / (l : ℚ), ?_⟩⟩
  · rw [hδ, Int.mul_emod]
    rcases hD.emod_four_eq_zero_or_one with h0 | h1
    · left; simp [h0]
    · have hl4 : ((l : ℤ) ^ 2) % 4 = 0 ∨ ((l : ℤ) ^ 2) % 4 = 1 := by
        rcases (by omega : (l : ℤ) % 4 = 0 ∨ (l : ℤ) % 4 = 1 ∨
            (l : ℤ) % 4 = 2 ∨ (l : ℤ) % 4 = 3) with h | h | h | h <;>
          [left; right; left; right] <;> simp [sq, Int.mul_emod, h]
      rcases hl4 with h | h <;> [left; right] <;> simp [h1, h]
  · have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hZ : D * (l : ℤ) ^ 2 = r ^ 2 := by rw [← hδ, hr, sq]
    field_simp; exact_mod_cast hZ

/-- Uniqueness identification `fundDiscr δ = D` from any valid decomposition `δ = D * l ^ 2`. -/
theorem fundDiscr_eq_of_eq_mul_sq {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    fundDiscr δ = D := by
  have h := discr_cond_of_eq_mul_sq hD1 hD hl hδ; have hs := fundDiscr_spec h.1 h.2.1 h.2.2
  exact (fundDiscr_uniqueness (by linarith) (by linarith) hs.2.1 hD hs.2.2.1 hl
    (hs.2.2.2.symm.trans hδ)).1

/-- Uniqueness identification `conductor δ = l` from any valid decomposition `δ = D * l ^ 2`. -/
theorem conductor_eq_of_eq_mul_sq {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    conductor δ = l := by
  have h := discr_cond_of_eq_mul_sq hD1 hD hl hδ; have hs := fundDiscr_spec h.1 h.2.1 h.2.2
  exact (fundDiscr_uniqueness (by linarith) (by linarith) hs.2.1 hD hs.2.2.1 hl
    (hs.2.2.2.symm.trans hδ)).2

/-- For `t ≥ 3`, `0 < t ^ 2 - 4`. -/
theorem sq_sub_four_pos {t : ℕ} (ht : 3 ≤ t) : 0 < (t : ℤ) ^ 2 - 4 := by nlinarith

/-- For every `t : ℕ`, `(t ^ 2 - 4) % 4 ∈ {0, 1}`. -/
theorem sq_sub_four_emod_four (t : ℕ) :
    ((t : ℤ) ^ 2 - 4) % 4 = 0 ∨ ((t : ℤ) ^ 2 - 4) % 4 = 1 := by
  rw [sq, Int.sub_emod, Int.mul_emod]
  rcases (by omega : (t : ℤ) % 4 = 0 ∨ (t : ℤ) % 4 = 1 ∨
      (t : ℤ) % 4 = 2 ∨ (t : ℤ) % 4 = 3) with h | h | h | h <;>
    [left; right; left; right] <;> simp [h]

/-- For `t ≥ 3`, `t ^ 2 - 4` is never a square in `ℤ`. -/
theorem not_isSquare_sq_sub_four {t : ℕ} (ht : 3 ≤ t) : ¬ IsSquare ((t : ℤ) ^ 2 - 4) := by
  rintro ⟨r, hr⟩
  have hr2 : (r.natAbs : ℤ) ^ 2 = (t : ℤ) ^ 2 - 4 := by rw [Int.natAbs_sq, hr, sq]
  have hlt : (r.natAbs : ℤ) < (t : ℤ) := by nlinarith
  have hprod : ((t : ℤ) - r.natAbs) * ((t : ℤ) + r.natAbs) = 4 := by linear_combination -hr2
  have h1 : (t : ℤ) - r.natAbs = 1 := by nlinarith
  rw [h1, one_mul] at hprod; omega

/-! ### Section 2: Zagier's $L$-Series and $p$-Removed Analytic Continuation -/

/-- Auxiliary finite Euler-factor sum `∑_{u ∣ l} u^{1 - 2s} ∏_{q ∣ l/u} (1 - χ_D(q) q^{-s})`. -/
noncomputable def zagierFactor (s : ℂ) (D : ℤ) (hD : Int.IsFundamentalDiscr D) (l : ℕ) : ℂ :=
  let χ : DirichletCharacter ℂ D.natAbs :=
    (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
  ∑ u ∈ l.divisors, (u : ℂ) ^ (1 - 2 * s) *
    ∏ q ∈ (l / u).primeFactors, (1 - χ q * (q : ℂ) ^ (-s))

/-- Zagier's $L$-series `L(s, δ)` for positive nonsquare discriminants `δ = D * l ^ 2`. -/
noncomputable def zagierLSeries (s : ℂ) (δ : ℤ) : ℂ := by
  classical
  exact if h : 0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ then
    let D := fundDiscr δ; let hD := isFundamentalDiscr_fundDiscr h.1 h.2.1 h.2.2
    let χ : DirichletCharacter ℂ D.natAbs :=
      (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
    @DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s *
      zagierFactor s D hD (conductor δ)
  else 0

/-- $p$-removed Zagier $L$-series `L^p(s, δ)` with the Euler factor at prime `p` removed. -/
noncomputable def zagierLSeriesRemoved (p : ℕ) (s : ℂ) (δ : ℤ) : ℂ := by
  classical
  exact if h : 0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ then
    let D := fundDiscr δ; let hD := isFundamentalDiscr_fundDiscr h.1 h.2.1 h.2.2
    let l := conductor δ
    let χ : DirichletCharacter ℂ D.natAbs :=
      (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
    @DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s *
      (1 - χ p * (p : ℂ) ^ (-s)) * zagierFactor s D hD (l / p ^ (l.factorization p))
  else 0

private lemma fundamentalDiscriminantChar_congr {D₁ D₂ : ℤ} (h : D₁ = D₂)
    (h1 : Int.IsFundamentalDiscr D₁) (h2 : Int.IsFundamentalDiscr D₂) (n : ℕ) :
    (fundamentalDiscriminantChar D₁ h1 n : ℝ) = (fundamentalDiscriminantChar D₂ h2 n : ℝ) := by
  subst h; rfl

private lemma zagierLSeries_congr_fund {s : ℂ} {D₁ D₂ : ℤ} {l₁ l₂ : ℕ}
    (hD : D₁ = D₂) (hl : l₁ = l₂) (h1 : Int.IsFundamentalDiscr D₁)
    (h2 : Int.IsFundamentalDiscr D₂) :
    @DirichletCharacter.LFunction D₁.natAbs h1.neZero_natAbs
        ((fundamentalDiscriminantChar D₁ h1).ringHomComp (Int.castRingHom ℂ)) s *
        zagierFactor s D₁ h1 l₁ =
      @DirichletCharacter.LFunction D₂.natAbs h2.neZero_natAbs
        ((fundamentalDiscriminantChar D₂ h2).ringHomComp (Int.castRingHom ℂ)) s *
        zagierFactor s D₂ h2 l₂ := by
  subst hD hl; rfl

/-- Rewriting `zagierLSeries` using an explicit decomposition `δ = D * l ^ 2`. -/
theorem zagierLSeries_eq_of_eq_mul_sq {s : ℂ} {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    zagierLSeries s δ =
      @DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) s *
        zagierFactor s D hD l := by
  classical
  have h := discr_cond_of_eq_mul_sq hD1 hD hl hδ
  rw [zagierLSeries]; split_ifs
  exact zagierLSeries_congr_fund (fundDiscr_eq_of_eq_mul_sq hD1 hD hl hδ)
    (conductor_eq_of_eq_mul_sq hD1 hD hl hδ) _ hD

private lemma zagierLSeriesRemoved_congr_fund {p : ℕ} {s : ℂ} {D₁ D₂ : ℤ} {l₁ l₂ : ℕ}
    (hD : D₁ = D₂) (hl : l₁ = l₂) (h1 : Int.IsFundamentalDiscr D₁)
    (h2 : Int.IsFundamentalDiscr D₂) :
    @DirichletCharacter.LFunction D₁.natAbs h1.neZero_natAbs
        ((fundamentalDiscriminantChar D₁ h1).ringHomComp (Int.castRingHom ℂ)) s *
        (1 - ((fundamentalDiscriminantChar D₁ h1).ringHomComp (Int.castRingHom ℂ) p) *
          (p : ℂ) ^ (-s)) *
        zagierFactor s D₁ h1 (l₁ / p ^ (l₁.factorization p)) =
      @DirichletCharacter.LFunction D₂.natAbs h2.neZero_natAbs
        ((fundamentalDiscriminantChar D₂ h2).ringHomComp (Int.castRingHom ℂ)) s *
        (1 - ((fundamentalDiscriminantChar D₂ h2).ringHomComp (Int.castRingHom ℂ) p) *
          (p : ℂ) ^ (-s)) *
        zagierFactor s D₂ h2 (l₂ / p ^ (l₂.factorization p)) := by
  subst hD hl; rfl

/-- Rewriting `zagierLSeriesRemoved` using an explicit decomposition `δ = D * l ^ 2`. -/
theorem zagierLSeriesRemoved_eq_of_eq_mul_sq {p : ℕ} {s : ℂ} {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    zagierLSeriesRemoved p s δ =
      @DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) s *
        (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) *
          (p : ℂ) ^ (-s)) *
        zagierFactor s D hD (l / p ^ (l.factorization p)) := by
  classical
  have h := discr_cond_of_eq_mul_sq hD1 hD hl hδ
  rw [zagierLSeriesRemoved]; split_ifs
  exact zagierLSeriesRemoved_congr_fund (fundDiscr_eq_of_eq_mul_sq hD1 hD hl hδ)
    (conductor_eq_of_eq_mul_sq hD1 hD hl hδ) _ hD

/-- Finite-sum formula for `zagierLSeries 1 δ` (arXiv:2309.04186v1, Section 2). -/
theorem zagierLSeries_one_eq_sum {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    zagierLSeries 1 δ =
      ∑ u ∈ l.divisors, (u : ℂ)⁻¹ *
        (@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
          ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) 1 *
          ∏ q ∈ (l / u).primeFactors,
            (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) q) /
              (q : ℂ))) := by
  rw [zagierLSeries_eq_of_eq_mul_sq hD1 hD hl hδ, zagierFactor, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [show (1 - 2 * (1 : ℂ)) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
  have hprod : (∏ q ∈ (l / u).primeFactors,
      (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) q) *
        (q : ℂ) ^ (-(1 : ℂ)))) = ∏ q ∈ (l / u).primeFactors,
      (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) q) /
        (q : ℂ)) :=
    prod_congr rfl fun q _ ↦ by rw [Complex.cpow_neg_one, div_eq_mul_inv]
  rw [hprod]; ring

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) : Differentiable ℂ (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma differentiable_zagierFactor (D : ℤ) (hD : Int.IsFundamentalDiscr D) (l : ℕ) :
    Differentiable ℂ (fun s ↦ zagierFactor s D hD l) := by
  refine Differentiable.fun_sum fun u hu ↦ ?_
  have hu0 : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hu).ne'
  refine (Differentiable.const_cpow (differentiable_const 1 |>.sub
    (differentiable_id.const_mul 2)) (Or.inl hu0)).mul
      (differentiable_finset_prod _ _ fun q hq ↦ ?_)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
  exact (differentiable_const 1).sub ((differentiable_const _).mul
    (Differentiable.const_cpow differentiable_id.neg (Or.inl hq0)))

/-- Entirety of the $p$-removed Zagier $L$-series `zagierLSeriesRemoved p · δ` on all of `ℂ`. -/
theorem differentiable_zagierLSeriesRemoved (p : ℕ) (δ : ℤ) :
    Differentiable ℂ (fun s ↦ zagierLSeriesRemoved p s δ) := by
  classical
  rw [show (fun s ↦ zagierLSeriesRemoved p s δ) = _ from funext fun s ↦ rfl]
  by_cases h : 0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ
  · simp only [zagierLSeriesRemoved, h]
    set D := fundDiscr δ; have hD1 := one_lt_fundDiscr h.1 h.2.1 h.2.2
    have hD := isFundamentalDiscr_fundDiscr h.1 h.2.1 h.2.2
    set χ : DirichletCharacter ℂ D.natAbs :=
      (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
    have hχ : χ ≠ 1 := fun h1 ↦ fundamentalDiscriminantChar_ne_one hD hD1.ne' <| by
      ext u; have hu : χ u = 1 := by rw [h1]; simp
      simpa [χ] using hu
    have hL : Differentiable ℂ (@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ) :=
      @DirichletCharacter.differentiable_LFunction _ hD.neZero_natAbs χ hχ
    have hfac : Differentiable ℂ (fun s : ℂ ↦ 1 - χ p * (p : ℂ) ^ (-s)) := by
      rcases eq_or_ne p 0 with rfl | hp0
      · have hDne : D.natAbs ≠ 1 := by have := hD.emod_four_eq_zero_or_one; omega
        have : NeZero D.natAbs := hD.neZero_natAbs
        have hχz : χ 0 = 0 := @MulChar.map_zero _ _ _ _ (ZMod.nontrivial_iff.mpr hDne) χ
        simp [hχz, differentiable_const]
      · exact (differentiable_const 1).sub ((differentiable_const _).mul
          (Differentiable.const_cpow differentiable_id.neg (Or.inl (Nat.cast_ne_zero.mpr hp0))))
    exact (hL.mul hfac).mul (differentiable_zagierFactor D hD _)
  · simp only [zagierLSeriesRemoved, h]; exact differentiable_const 0

private lemma natCast_pow_cpow (a : ℕ) (z : ℂ) (k : ℕ) :
    ((a ^ k : ℕ) : ℂ) ^ z = ((a : ℂ) ^ z) ^ k := by
  have harg : (a : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg a)]
  have hlt : -Real.pi < (k : ℝ) * (a : ℂ).arg := by
    rw [harg, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos
  have hle : (k : ℝ) * (a : ℂ).arg ≤ Real.pi := by rw [harg, mul_zero]; exact Real.pi_pos.le
  rw [Nat.cast_pow, ← Complex.cpow_nat_mul' hlt hle, Complex.cpow_nat_mul]

private lemma cpow_mul_natCast_of_pos (a b : ℕ) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  push_cast; exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) z

private lemma sum_divisors_mul_coprime {R : Type*} [AddCommMonoid R] {n₁ n₂ : ℕ}
    (hn₁ : n₁ ≠ 0) (hcop : n₁.Coprime n₂) (f : ℕ → R) (g : ℕ × ℕ → R)
    (hg : ∀ d₁ ∈ n₁.divisors, ∀ d₂ ∈ n₂.divisors, g (d₁, d₂) = f (d₁ * d₂)) :
    ∑ d ∈ (n₁ * n₂).divisors, f d = ∑ p ∈ n₁.divisors ×ˢ n₂.divisors, g p := by
  classical
  rw [Nat.divisors_mul]
  refine (sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨d₁, d₂⟩ hp; rw [mem_product] at hp; exact mem_mul.mpr ⟨d₁, hp.1, d₂, hp.2, rfl⟩
  · rintro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq; rw [mem_product] at hp hq; dsimp only at heq
    have hd₁ := (Nat.mem_divisors.mp hp.1).1; have hd₂ := (Nat.mem_divisors.mp hp.2).1
    have he₁ := (Nat.mem_divisors.mp hq.1).1; have he₂ := (Nat.mem_divisors.mp hq.2).1
    have h1 : d₁ = e₁ := Nat.dvd_antisymm
      ((hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right he₂).dvd_of_dvd_mul_right
        (heq ▸ dvd_mul_right d₁ d₂))
      ((hcop.coprime_dvd_left he₁ |>.coprime_dvd_right hd₂).dvd_of_dvd_mul_right
        (heq.symm ▸ dvd_mul_right e₁ e₂))
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_dvd_of_pos hd₁ (Nat.pos_of_ne_zero hn₁)) (by simpa [h1] using heq))
  · intro d hd; obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_mul.mp hd
    exact ⟨(d₁, d₂), mem_product.mpr ⟨hd₁, hd₂⟩, rfl⟩
  · rintro ⟨d₁, d₂⟩ hp; rw [mem_product] at hp; exact hg d₁ hp.1 d₂ hp.2

private lemma div_mul_coprime_eq {n₁ n₂ d₁ d₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hd₁ : d₁ ∣ n₁) (hd₂ : d₂ ∣ n₂) : (n₁ * n₂) / (d₁ * d₂) = (n₁ / d₁) * (n₂ / d₂) := by
  conv_lhs => rw [(Nat.mul_div_cancel' hd₁).symm, (Nat.mul_div_cancel' hd₂).symm]
  rw [show d₁ * (n₁ / d₁) * (d₂ * (n₂ / d₂)) = (d₁ * d₂) * ((n₁ / d₁) * (n₂ / d₂)) by ring]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos
    (Nat.pos_of_dvd_of_pos hd₁ (Nat.pos_of_ne_zero hn₁))
    (Nat.pos_of_dvd_of_pos hd₂ (Nat.pos_of_ne_zero hn₂)))

/-- Multiplicativity of `zagierFactor s D hD` on coprime conductors `l₁, l₂`. -/
theorem zagierFactor_mul_of_coprime (s : ℂ) (D : ℤ) (hD : Int.IsFundamentalDiscr D)
    {l₁ l₂ : ℕ} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hcop : l₁.Coprime l₂) :
    zagierFactor s D hD (l₁ * l₂) = zagierFactor s D hD l₁ * zagierFactor s D hD l₂ := by
  simp only [zagierFactor]; rw [sum_mul_sum, ← sum_product']
  refine sum_divisors_mul_coprime hl₁ hcop _ _ fun u₁ hu₁ u₂ hu₂ ↦ ?_
  have hd₁ := (Nat.mem_divisors.mp hu₁).1; have hd₂ := (Nat.mem_divisors.mp hu₂).1
  have hcop' := (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁)).coprime_dvd_right
    (Nat.div_dvd_of_dvd hd₂)
  rw [cpow_mul_natCast_of_pos u₁ u₂, div_mul_coprime_eq hl₁ hl₂ hd₁ hd₂,
    hcop'.primeFactors_mul, prod_union hcop'.disjoint_primeFactors]; ring

/-- Explicit prime-power formula for `zagierFactor s D hD (p ^ v)`. -/
theorem zagierFactor_prime_pow (s : ℂ) (D : ℤ) (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) (v : ℕ) :
    zagierFactor s D hD (p ^ v) =
      (∑ j ∈ range v, (p : ℂ) ^ ((j : ℂ) * (1 - 2 * s))) *
        (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) *
          (p : ℂ) ^ (-s)) +
      (p : ℂ) ^ ((v : ℂ) * (1 - 2 * s)) := by
  simp only [zagierFactor, Nat.divisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk]
  rw [sum_range_succ, Nat.div_self (pow_pos hp.pos v), Nat.primeFactors_one, prod_empty, mul_one,
    natCast_pow_cpow, ← Complex.cpow_nat_mul]
  congr 1; rw [sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < v := mem_range.mp hj
  rw [Nat.pow_div hjlt.le hp.pos, Nat.primeFactors_pow p (Nat.sub_ne_zero_of_lt hjlt),
    hp.primeFactors, prod_singleton, natCast_pow_cpow, ← Complex.cpow_nat_mul]

/-- Local Euler-factor relation between `zagierLSeries` and `zagierLSeriesRemoved`. -/
theorem zagierLSeries_mul_localFactor {p : ℕ} (hp : p.Prime) (s : ℂ) {δ D : ℤ} {l : ℕ}
    (hD1 : 1 < D) (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) *
        (p : ℂ) ^ (-s)) * zagierLSeries s δ =
      ((∑ j ∈ range (l.factorization p), (p : ℂ) ^ ((j : ℂ) * (1 - 2 * s))) *
          (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) *
            (p : ℂ) ^ (-s)) +
        (p : ℂ) ^ (((l.factorization p : ℕ) : ℂ) * (1 - 2 * s))) *
        zagierLSeriesRemoved p s δ := by
  rw [zagierLSeries_eq_of_eq_mul_sq hD1 hD hl hδ,
    zagierLSeriesRemoved_eq_of_eq_mul_sq hD1 hD hl hδ]
  set v := l.factorization p; set l' := l / p ^ v; have hl0 : l ≠ 0 := by omega
  have hl_eq : l = p ^ v * l' := (Nat.mul_div_cancel' (Nat.ordProj_dvd l p)).symm
  have hl'0 : l' ≠ 0 := fun h ↦ hl0 (by rw [hl_eq, h, mul_zero])
  have hmul : zagierFactor s D hD l = zagierFactor s D hD (p ^ v) * zagierFactor s D hD l' := by
    conv_lhs => rw [hl_eq]
    exact zagierFactor_mul_of_coprime s D hD (pow_ne_zero v hp.ne_zero) hl'0
      ((Nat.coprime_ordCompl hp hl0).pow_left v)
  rw [hmul, zagierFactor_prime_pow s D hD hp v]; ring

private lemma norm_fundChar_le_one (D : ℤ) (hD : Int.IsFundamentalDiscr D) (x : ZMod D.natAbs) :
    ‖((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) x‖ ≤ 1 := by
  rcases fundamentalDiscriminantChar_isQuadratic hD x with h | h | h <;> simp [h]

/-- General `p`-adic valuation formula relating `zagierLSeries 1 δ` and
`zagierLSeriesRemoved p 1 δ` (arXiv:2309.04186v1, Section 3). -/
theorem zagierLSeries_one_eq_mul_zagierLSeriesRemoved {p : ℕ} (hp : p.Prime)
    {δ D : ℤ} {l : ℕ} (hD1 : 1 < D) (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l)
    (hδ : δ = D * (l : ℤ) ^ 2) :
    zagierLSeries 1 δ =
      ((∑ j ∈ range (l.factorization p), ((p : ℂ) ^ j)⁻¹) +
        ((p : ℂ) ^ (l.factorization p))⁻¹ *
          (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) /
            (p : ℂ))⁻¹) *
        zagierLSeriesRemoved p 1 δ := by
  set χ := (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
  have hrel := zagierLSeries_mul_localFactor hp 1 hD1 hD hl hδ
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpnorm : 1 < ‖(p : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast hp.one_lt
  have hχnorm : ‖χ p‖ ≤ 1 := norm_fundChar_le_one D hD p
  have hdiv_ne : 1 - χ p / (p : ℂ) ≠ 0 := fun h0 ↦ by
    have hn : ‖χ p / (p : ℂ)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_div] at hn; linarith [(div_eq_one_iff_eq (norm_ne_zero_iff.mpr hpC)).mp hn]
  have hcpow1 : (1 - χ p * (p : ℂ) ^ (-(1 : ℂ))) = 1 - χ p / (p : ℂ) := by
    rw [Complex.cpow_neg_one, div_eq_mul_inv]
  have hpowj : ∀ j : ℕ, (p : ℂ) ^ ((j : ℂ) * (1 - 2 * (1 : ℂ))) = ((p : ℂ) ^ j)⁻¹ := fun j ↦ by
    rw [show (j : ℂ) * (1 - 2 * (1 : ℂ)) = (-j : ℤ) by push_cast; ring,
      Complex.cpow_intCast, zpow_neg, zpow_natCast]
  rw [hcpow1] at hrel; simp_rw [hpowj] at hrel
  have hfinal := congrArg ((1 - χ p / (p : ℂ))⁻¹ * ·) hrel
  rw [← mul_assoc, inv_mul_cancel₀ hdiv_ne, one_mul] at hfinal
  rw [hfinal, ← mul_assoc]; congr 1
  set S := ∑ j ∈ range (l.factorization p), ((p : ℂ) ^ j)⁻¹
  calc (1 - χ p / (p : ℂ))⁻¹ * (S * (1 - χ p / (p : ℂ)) + ((p : ℂ) ^ (l.factorization p))⁻¹)
      = ((1 - χ p / (p : ℂ))⁻¹ * (1 - χ p / (p : ℂ))) * S +
          ((p : ℂ) ^ (l.factorization p))⁻¹ * (1 - χ p / (p : ℂ))⁻¹ := by ring
    _ = S + ((p : ℂ) ^ (l.factorization p))⁻¹ * (1 - χ p / (p : ℂ))⁻¹ := by
          rw [inv_mul_cancel₀ hdiv_ne, one_mul]

/-- When `p ∤ l` and `χ_D p = 1`, `L(1, δ) = (p / (p - 1)) * L^p(1, δ)`. -/
theorem zagierLSeries_one_eq_of_not_dvd_of_eq_one {p : ℕ} (hp : p.Prime)
    {δ D : ℤ} {l : ℕ} (hD1 : 1 < D) (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l)
    (hδ : δ = D * (l : ℤ) ^ 2) (hndvd : ¬ p ∣ l)
    (hχ : fundamentalDiscriminantChar D hD p = 1) :
    zagierLSeries 1 δ = ((p : ℂ) / ((p : ℂ) - 1)) * zagierLSeriesRemoved p 1 δ := by
  rw [zagierLSeries_one_eq_mul_zagierLSeriesRemoved hp hD1 hD hl hδ,
    Nat.factorization_eq_zero_of_not_dvd hndvd]
  have hχC : ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) = 1 := by
    simp [hχ]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := fun h ↦
    hp.ne_one (Nat.cast_injective (R := ℂ) (by linear_combination h))
  rw [hχC]; simp only [range_zero, sum_empty, zero_add, pow_zero, inv_one, one_mul]; field_simp

/-- When `p ∤ l` and `χ_D p = -1`, `L(1, δ) = (p / (p + 1)) * L^p(1, δ)`. -/
theorem zagierLSeries_one_eq_of_not_dvd_of_eq_neg_one {p : ℕ} (hp : p.Prime)
    {δ D : ℤ} {l : ℕ} (hD1 : 1 < D) (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l)
    (hδ : δ = D * (l : ℤ) ^ 2) (hndvd : ¬ p ∣ l)
    (hχ : fundamentalDiscriminantChar D hD p = -1) :
    zagierLSeries 1 δ = ((p : ℂ) / ((p : ℂ) + 1)) * zagierLSeriesRemoved p 1 δ := by
  rw [zagierLSeries_one_eq_mul_zagierLSeriesRemoved hp hD1 hD hl hδ,
    Nat.factorization_eq_zero_of_not_dvd hndvd]
  have hχC : ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) p) = -1 := by
    simp [hχ]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [hχC]; simp only [range_zero, sum_empty, zero_add, pow_zero, inv_one, one_mul]
  field_simp; ring

/-! ### Section 3: Coefficients $\lambda_q(\delta)$ and Dirichlet Series -/

/-- Arithmetic coefficient $\lambda_q(\delta)$ of Zagier's $L$-series (Section 2). -/
noncomputable def zagierCoeff (q : ℕ) (δ : ℤ) : ℝ := by
  classical
  exact if h : 0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ then
    let D := fundDiscr δ; let hD := isFundamentalDiscr_fundDiscr h.1 h.2.1 h.2.2
    let l := conductor δ
    ∑ u ∈ l.divisors with u ^ 2 ∣ q,
      (u : ℝ) * if Nat.Coprime (q / u ^ 2) (l / u) then
        (fundamentalDiscriminantChar D hD (q / u ^ 2) : ℝ) else 0
  else 0

/-- Rewriting `zagierCoeff q δ` using an explicit decomposition `δ = D * l ^ 2`. -/
theorem zagierCoeff_eq_of_eq_mul_sq {q : ℕ} {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    zagierCoeff q δ =
      ∑ u ∈ l.divisors with u ^ 2 ∣ q,
        (u : ℝ) * if Nat.Coprime (q / u ^ 2) (l / u) then
          (fundamentalDiscriminantChar D hD (q / u ^ 2) : ℝ) else 0 := by
  classical
  have h := discr_cond_of_eq_mul_sq hD1 hD hl hδ
  have hD_eq := fundDiscr_eq_of_eq_mul_sq hD1 hD hl hδ
  have hl_eq := conductor_eq_of_eq_mul_sq hD1 hD hl hδ
  rw [zagierCoeff]; split_ifs
  simp only [hl_eq]; refine sum_congr rfl fun u _ ↦ ?_; congr 1
  split_ifs
  · exact fundamentalDiscriminantChar_congr hD_eq _ _ _
  · rfl

/-- `zagierCoeff 0 δ = 0`. -/
theorem zagierCoeff_zero {δ : ℤ} : zagierCoeff 0 δ = 0 := by
  classical
  rw [zagierCoeff]; split_ifs with h
  · simp only [Nat.zero_div, Nat.coprime_zero_left]
    refine sum_eq_zero fun u _ ↦ ?_
    have hD1 := one_lt_fundDiscr h.1 h.2.1 h.2.2
    have hD := isFundamentalDiscr_fundDiscr h.1 h.2.1 h.2.2
    have hDne : (fundDiscr δ).natAbs ≠ 1 := by omega
    have : NeZero (fundDiscr δ).natAbs := hD.neZero_natAbs
    have hz := @MulChar.map_zero _ _ _ _ (ZMod.nontrivial_iff.mpr hDne)
      (fundamentalDiscriminantChar _ hD)
    split_ifs <;> simp [hz]
  · rfl

/-- `zagierCoeff 1 δ = 1` for every valid positive nonsquare discriminant `δ`. -/
theorem zagierCoeff_one {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1)
    (hnsq : ¬ IsSquare δ) : zagierCoeff 1 δ = 1 := by
  have hD1 := one_lt_fundDiscr hpos hmod hnsq
  have hD := isFundamentalDiscr_fundDiscr hpos hmod hnsq
  have hl := one_le_conductor hpos hmod hnsq
  rw [zagierCoeff_eq_of_eq_mul_sq hD1 hD hl (fundDiscr_mul_conductor_sq hpos hmod hnsq)]
  have hfilt : (conductor δ).divisors.filter (fun u ↦ u ^ 2 ∣ 1) = {1} := by
    ext u; simp only [mem_filter, Nat.mem_divisors, mem_singleton, Nat.dvd_one]
    exact ⟨fun ⟨_, hu1⟩ ↦ (pow_eq_one_iff_left (by decide)).mp hu1,
      fun hu ↦ by subst hu; exact ⟨⟨one_dvd _, by omega⟩, one_pow 2⟩⟩
  rw [hfilt, sum_singleton]; simp

private lemma zagierCoeff_mul_of_coprime_aux {q₁ q₂ : ℕ} (hcop : q₁.Coprime q₂)
    {δ D : ℤ} {l : ℕ} (hD1 : 1 < D) (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l)
    (hδ : δ = D * (l : ℤ) ^ 2) :
    zagierCoeff (q₁ * q₂) δ = zagierCoeff q₁ δ * zagierCoeff q₂ δ := by
  rw [zagierCoeff_eq_of_eq_mul_sq hD1 hD hl hδ, zagierCoeff_eq_of_eq_mul_sq hD1 hD hl hδ,
    zagierCoeff_eq_of_eq_mul_sq hD1 hD hl hδ, sum_mul_sum, ← sum_product']
  refine (sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨u₁, u₂⟩ hp; simp only [mem_product, mem_filter, Nat.mem_divisors] at hp ⊢
    have hucop : u₁.Coprime u₂ :=
      (hcop.coprime_dvd_left (dvd_trans (dvd_pow_self u₁ (by decide)) hp.1.2)).coprime_dvd_right
        (dvd_trans (dvd_pow_self u₂ (by decide)) hp.2.2)
    exact ⟨⟨hucop.mul_dvd_of_dvd_of_dvd hp.1.1.1 hp.2.1.1, by omega⟩,
      by rw [mul_pow]; exact mul_dvd_mul hp.1.2 hp.2.2⟩
  · rintro ⟨u₁, u₂⟩ hp ⟨v₁, v₂⟩ hq heq
    simp only [mem_product, mem_filter, Nat.mem_divisors] at hp hq; dsimp only at heq
    have h1 : u₁ = v₁ := Nat.dvd_antisymm
      (((hcop.coprime_dvd_left (dvd_trans (dvd_pow_self u₁ (by decide)) hp.1.2)).coprime_dvd_right
        (dvd_trans (dvd_pow_self v₂ (by decide)) hq.2.2)).dvd_of_dvd_mul_right
        (heq ▸ dvd_mul_right u₁ u₂))
      (((hcop.coprime_dvd_left (dvd_trans (dvd_pow_self v₁ (by decide)) hq.1.2)).coprime_dvd_right
        (dvd_trans (dvd_pow_self u₂ (by decide)) hp.2.2)).dvd_of_dvd_mul_right
        (heq.symm ▸ dvd_mul_right v₁ v₂))
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_dvd_of_pos hp.1.1.1 (by omega)) (by simpa [h1] using heq))
  · intro u hu; simp only [mem_filter, Nat.mem_divisors] at hu
    obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ :=
      _root_.exists_dvd_and_dvd_of_dvd_mul (dvd_trans (dvd_pow_self u (by decide)) hu.2)
    have hsq : u₁ ^ 2 * u₂ ^ 2 ∣ q₁ * q₂ := by simpa [mul_pow] using hu.2
    exact ⟨(u₁, u₂), mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_trans (dvd_mul_right _ _) hu.1.1, by omega⟩,
      ((hcop.coprime_dvd_left hu₁).pow_left 2).dvd_of_dvd_mul_right
        (dvd_trans (dvd_mul_right _ _) hsq)⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) hu.1.1, by omega⟩,
        ((hcop.coprime_dvd_right hu₂).pow_right 2).symm.dvd_of_dvd_mul_left
          (dvd_trans (dvd_mul_left _ _) hsq)⟩⟩, rfl⟩
  · rintro ⟨u₁, u₂⟩ hp; simp only [mem_product, mem_filter, Nat.mem_divisors] at hp
    have hu₁ := hp.1.1.1; have hu₂ := hp.2.1.1
    have hu₁pos : 0 < u₁ := Nat.pos_of_dvd_of_pos hu₁ (by omega)
    have hu₂pos : 0 < u₂ := Nat.pos_of_dvd_of_pos hu₂ (by omega)
    have hucop : u₁.Coprime u₂ :=
      (hcop.coprime_dvd_left (dvd_trans (dvd_pow_self u₁ (by decide)) hp.1.2)).coprime_dvd_right
        (dvd_trans (dvd_pow_self u₂ (by decide)) hp.2.2)
    have hdiv_q : (q₁ * q₂) / (u₁ * u₂) ^ 2 = (q₁ / u₁ ^ 2) * (q₂ / u₂ ^ 2) := by
      conv_lhs => rw [(Nat.mul_div_cancel' hp.1.2).symm, (Nat.mul_div_cancel' hp.2.2).symm]
      rw [show (u₁ ^ 2 * (q₁ / u₁ ^ 2)) * (u₂ ^ 2 * (q₂ / u₂ ^ 2)) =
        (u₁ * u₂) ^ 2 * ((q₁ / u₁ ^ 2) * (q₂ / u₂ ^ 2)) by ring]
      exact Nat.mul_div_cancel_left _ (pow_pos (Nat.mul_pos hu₁pos hu₂pos) 2)
    have hl12 := Nat.mul_div_cancel' (hucop.mul_dvd_of_dvd_of_dvd hu₁ hu₂)
    have hl1 : u₁ * (l / u₁) = l := mul_comm u₁ (l / u₁) ▸ Nat.mul_div_cancel' hu₁
    have hl2 : u₂ * (l / u₂) = l := mul_comm u₂ (l / u₂) ▸ Nat.mul_div_cancel' hu₂
    have h_eq1 : l / u₁ = u₂ * (l / (u₁ * u₂)) := Nat.eq_of_mul_eq_mul_left hu₁pos <| by
      calc u₁ * (l / u₁) = l := hl1
        _ = u₁ * u₂ * (l / (u₁ * u₂)) := hl12.symm
        _ = u₁ * (u₂ * (l / (u₁ * u₂))) := by ring
    have h_eq2 : l / u₂ = u₁ * (l / (u₁ * u₂)) := Nat.eq_of_mul_eq_mul_left hu₂pos <| by
      calc u₂ * (l / u₂) = l := hl2
        _ = u₁ * u₂ * (l / (u₁ * u₂)) := hl12.symm
        _ = u₂ * (u₁ * (l / (u₁ * u₂))) := by ring
    have hc1 : (q₁ / u₁ ^ 2).Coprime u₂ :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hp.1.2)).coprime_dvd_right
        (dvd_trans (dvd_pow_self u₂ (by decide)) hp.2.2)
    have hc2 : (q₂ / u₂ ^ 2).Coprime u₁ :=
      (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hp.2.2)).symm.coprime_dvd_right
        (dvd_trans (dvd_pow_self u₁ (by decide)) hp.1.2)
    have hcop_l : (q₁ / u₁ ^ 2 * (q₂ / u₂ ^ 2)).Coprime (l / (u₁ * u₂)) ↔
        (q₁ / u₁ ^ 2).Coprime (l / u₁) ∧ (q₂ / u₂ ^ 2).Coprime (l / u₂) := by
      conv_lhs => rw [Nat.coprime_mul_iff_left]
      conv_rhs => rw [h_eq1, h_eq2, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨hc1, a⟩, ⟨hc2, b⟩⟩, fun ⟨⟨_, a⟩, ⟨_, b⟩⟩ ↦ ⟨a, b⟩⟩
    dsimp only; rw [hdiv_q]; simp only [Nat.cast_mul, hcop_l]
    split_ifs with h12 <;> simp_all [map_mul]
    ring

/-- Multiplicativity `λ_{q₁ q₂}(δ) = λ_{q₁}(δ) λ_{q₂}(δ)` for coprime `q₁, q₂`. -/
theorem zagierCoeff_mul_of_coprime {q₁ q₂ : ℕ} (hcop : q₁.Coprime q₂) (δ : ℤ) :
    zagierCoeff (q₁ * q₂) δ = zagierCoeff q₁ δ * zagierCoeff q₂ δ := by
  classical
  by_cases h : 0 < δ ∧ (δ % 4 = 0 ∨ δ % 4 = 1) ∧ ¬ IsSquare δ
  · exact zagierCoeff_mul_of_coprime_aux hcop (one_lt_fundDiscr h.1 h.2.1 h.2.2)
      (isFundamentalDiscr_fundDiscr h.1 h.2.1 h.2.2) (one_le_conductor h.1 h.2.1 h.2.2)
      (fundDiscr_mul_conductor_sq h.1 h.2.1 h.2.2)
  · simp only [zagierCoeff, h]; simp

/-- Uniform bound `|λ_q(δ)| ≤ l * τ(l)` for fixed `δ = D * l ^ 2`. -/
theorem abs_zagierCoeff_le {q : ℕ} {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    |zagierCoeff q δ| ≤ (l : ℝ) * (l.divisors.card : ℝ) := by
  rw [zagierCoeff_eq_of_eq_mul_sq hD1 hD hl hδ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ u ∈ l.divisors.filter (fun u ↦ u ^ 2 ∣ q),
      |(u : ℝ) * if Nat.Coprime (q / u ^ 2) (l / u) then
        (fundamentalDiscriminantChar D hD (q / u ^ 2) : ℝ) else 0| ≤ (l : ℝ) := fun u hu ↦ by
    have hu_le : (u : ℝ) ≤ (l : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (mem_filter.mp hu).1).1)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
    have hchr : |if Nat.Coprime (q / u ^ 2) (l / u) then
        (fundamentalDiscriminantChar D hD (q / u ^ 2) : ℝ) else 0| ≤ 1 := by
      split_ifs
      · rcases fundamentalDiscriminantChar_isQuadratic hD (q / u ^ 2) with h | h | h <;> simp [h]
      · norm_num
    exact (mul_le_of_le_one_right (Nat.cast_nonneg u) hchr).trans hu_le
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg l)

private lemma prod_primes_dvd_of_all_dvd {m : ℕ} (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ∣ m) : (∏ q ∈ S, q) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have haP := (hS a (mem_insert_self a T)).1
    have hT : ∀ q ∈ T, q.Prime ∧ q ∣ m := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hcop : a.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
      (Nat.coprime_primes haP (hT q hq).1).mpr (fun heq ↦ ha (heq ▸ hq))
    rw [prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hS a (mem_insert_self a T)).2 (ih hT)

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have haP := hS a (mem_insert_self a T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hcop : a.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
      (Nat.coprime_primes haP (hT q hq)).mpr (fun heq ↦ ha (heq ▸ hq))
    rw [prod_insert ha]; exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, ih hT⟩

private lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) (S : Finset ℕ) :
    p ∣ ∏ q ∈ S, q ↔ ∃ q ∈ S, p ∣ q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a T ha ih =>
    rw [prod_insert ha, hp.dvd_mul, ih]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨a, mem_insert_self a T, h⟩)
      fun ⟨q, hq, hpq⟩ ↦ ⟨q, mem_insert_of_mem hq, hpq⟩,
      fun ⟨q, hq, hpq⟩ ↦ (mem_insert.mp hq).elim (fun h ↦ Or.inl (h ▸ hpq))
        fun h ↦ Or.inr ⟨q, h, hpq⟩⟩

private lemma prod_primes_inj {S₁ S₂ : Finset ℕ} (hp1 : ∀ q ∈ S₁, q.Prime)
    (hp2 : ∀ q ∈ S₂, q.Prime) (heq : ∏ q ∈ S₁, q = ∏ q ∈ S₂, q) : S₁ = S₂ := by
  ext q
  exact ⟨fun hq ↦ by
    obtain ⟨r, hr, hqr⟩ := (prime_dvd_finset_prod_iff (hp1 q hq) S₂).mp
      (heq ▸ dvd_prod_of_mem _ hq)
    rwa [(Nat.prime_dvd_prime_iff_eq (hp1 q hq) (hp2 r hr)).mp hqr],
    fun hq ↦ by
    obtain ⟨r, hr, hqr⟩ := (prime_dvd_finset_prod_iff (hp2 q hq) S₁).mp
      (heq.symm ▸ dvd_prod_of_mem _ hq)
    rwa [(Nat.prime_dvd_prime_iff_eq (hp2 q hq) (hp1 r hr)).mp hqr]⟩

private lemma cpow_finset_prod (S : Finset ℕ) (z : ℂ) :
    ((∏ q ∈ S, q : ℕ) : ℂ) ^ z = ∏ q ∈ S, (q : ℂ) ^ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [prod_insert ha, prod_insert ha, cpow_mul_natCast_of_pos, ih]

private lemma moebius_prod_primes (S : Finset ℕ) (hSp : ∀ q ∈ S, q.Prime) :
    (μ (∏ q ∈ S, q) : ℂ) = (-1 : ℂ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have haP := hSp a (mem_insert_self a T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hSp q (mem_insert_of_mem hq)
    have hcop : a.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
      (Nat.coprime_primes haP (hT q hq)).mpr (fun heq ↦ ha (heq ▸ hq))
    rw [prod_insert ha, isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul,
      moebius_apply_prime haP, ih hT, card_insert_of_notMem ha, pow_succ']; simp

private lemma prod_primeFactors_eq_LSeries_moebius (s : ℂ) (D : ℤ) (hD : Int.IsFundamentalDiscr D)
    (m : ℕ) (hm : m ≠ 0) :
    LSeries (fun b : ℕ ↦ if b ∣ m then
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) b) * (μ b : ℂ)
      else 0) s =
      ∏ q ∈ m.primeFactors,
        (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) q) *
          (q : ℂ) ^ (-s)) := by
  classical
  set χ := (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
  set g : ℕ → ℂ := fun b ↦ if b ∣ m then χ b * (μ b : ℂ) else 0
  have hfin : (∑' n : ℕ, LSeries.term g s n) = ∑ b ∈ m.divisors, LSeries.term g s b :=
    tsum_eq_sum fun b hb ↦ by
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · have hndvd : ¬ b ∣ m := fun h ↦ hb (Nat.mem_divisors.mpr ⟨h, hm⟩)
        simp [LSeries.term_of_ne_zero hb0, g, hndvd]
  rw [LSeries, hfin]
  have hsum_eq : (∑ b ∈ m.divisors, LSeries.term g s b) =
      ∑ b ∈ m.divisors, (μ b : ℂ) * (χ b * (b : ℂ) ^ (-s)) := sum_congr rfl fun b hb ↦ by
    have hb_dvd := (Nat.mem_divisors.mp hb).1
    have hb0 : b ≠ 0 := (Nat.pos_of_dvd_of_pos hb_dvd (Nat.pos_of_ne_zero hm)).ne'
    rw [LSeries.term_of_ne_zero hb0, Complex.cpow_neg, div_eq_mul_inv]
    simp only [g, hb_dvd, ↓reduceIte]; ring
  have hsf_eq : (∑ b ∈ m.divisors, (μ b : ℂ) * (χ b * (b : ℂ) ^ (-s))) =
      ∑ b ∈ m.divisors with Squarefree b, (μ b : ℂ) * (χ b * (b : ℂ) ^ (-s)) := by
    rw [← sum_filter_add_sum_filter_not m.divisors Squarefree]
    have h0 : ∑ b ∈ m.divisors with ¬ Squarefree b, (μ b : ℂ) * (χ b * (b : ℂ) ^ (-s)) = 0 :=
      sum_eq_zero fun b hb ↦ by simp [moebius_eq_zero_of_not_squarefree (mem_filter.mp hb).2]
    rw [h0, add_zero]
  have hprod : (∏ q ∈ m.primeFactors, (1 - χ q * (q : ℂ) ^ (-s))) =
      ∑ S ∈ m.primeFactors.powerset, ∏ q ∈ S, (-(χ (q : ℕ) * (q : ℂ) ^ (-s))) := by
    simpa [sub_eq_add_neg, add_comm (1 : ℂ)] using
      (Finset.prod_one_add (s := m.primeFactors) (f := fun q : ℕ ↦ -(χ q * (q : ℂ) ^ (-s))))
  rw [hsum_eq, hsf_eq, hprod]
  refine (sum_bij (fun S _ ↦ ∏ q ∈ S, q) ?_ ?_ ?_ ?_).symm
  · intro S hS
    have hSp : ∀ q ∈ S, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hq)
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨prod_primes_dvd_of_all_dvd S fun q hq ↦
      ⟨hSp q hq, Nat.dvd_of_mem_primeFactors (mem_powerset.mp hS hq)⟩, hm⟩,
      squarefree_prod_primes S hSp⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    exact prod_primes_inj
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₁ hq))
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₂ hq)) heq
  · intro b hb; rw [mem_filter, Nat.mem_divisors] at hb
    exact ⟨b.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hb.1.1 hm),
      Nat.prod_primeFactors_of_squarefree hb.2⟩
  · intro S hS
    have hSp : ∀ q ∈ S, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hq)
    have hχ : χ ((∏ q ∈ S, q : ℕ) : ZMod D.natAbs) = ∏ q ∈ S, χ ((q : ℕ) : ZMod D.natAbs) := by
      have : ((∏ q ∈ S, q : ℕ) : ZMod D.natAbs) = ∏ q ∈ S, ((q : ℕ) : ZMod D.natAbs) := by
        push_cast; rfl
      rw [this, map_prod]
    rw [moebius_prod_primes S hSp, hχ, cpow_finset_prod S (-s), prod_neg, ← prod_mul_distrib]

private lemma hasSum_zagierLSeries_term_u {s : ℂ} (hs : 1 < s.re) (D : ℤ)
    (hD : Int.IsFundamentalDiscr D) {l u : ℕ} (hu : u ∈ l.divisors) :
    HasSum (fun q : ℕ ↦
      if u ^ 2 ∣ q ∧ q ≠ 0 then
        (u : ℂ) ^ (1 - 2 * s) *
          (if Nat.Coprime (q / u ^ 2) (l / u) then
            ((fundamentalDiscriminantChar D hD (q / u ^ 2) : ℝ) : ℂ) else 0) /
          ((q / u ^ 2 : ℕ) : ℂ) ^ s
      else 0)
      (@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
        ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) s *
        ((u : ℂ) ^ (1 - 2 * s) * ∏ q ∈ (l / u).primeFactors,
          (1 - ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ) q) *
            (q : ℂ) ^ (-s)))) := by
  have hu_dvd := (Nat.mem_divisors.mp hu).1; have hl0 := (Nat.mem_divisors.mp hu).2
  have hu0 : u ≠ 0 := (Nat.pos_of_dvd_of_pos hu_dvd (Nat.pos_of_ne_zero hl0)).ne'
  set m := l / u; have hm0 : m ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hu_dvd).mpr ⟨hl0, hu0⟩
  set χ0 := fundamentalDiscriminantChar D hD
  set χ : DirichletCharacter ℂ D.natAbs := χ0.ringHomComp (Int.castRingHom ℂ)
  set f : ℕ → ℂ := fun a ↦ if a = 0 then 0 else χ a
  set g : ℕ → ℂ := fun b ↦ if b ∣ m then χ b * (μ b : ℂ) else 0
  have hf_sum : LSeriesSummable f s :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).congr fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn <;> simp [LSeries.term, f, *]
  have hg_sum : LSeriesSummable g s :=
    summable_of_ne_finset_zero (s := range (m + 1)) fun b hb ↦ by
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · have hbm : ¬ b ∣ m := fun h ↦
          hb (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)))
        simp [LSeries.term_of_ne_zero hb0, g, hbm]
  have hconv := LSeries_convolution' hf_sum hg_sum
  have hLf : LSeries f s = @DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s := by
    rw [@DirichletCharacter.LFunction_eq_LSeries _ hD.neZero_natAbs χ s hs, LSeries, LSeries]
    exact tsum_congr fun n ↦ by rcases eq_or_ne n 0 with rfl | hn <;> simp [LSeries.term, f, *]
  have hLg : LSeries g s = ∏ q ∈ m.primeFactors, (1 - χ q * (q : ℂ) ^ (-s)) :=
    prod_primeFactors_eq_LSeries_moebius s D hD m hm0
  have hconv_val : ∀ n : ℕ, LSeries.convolution f g n =
      if n = 0 then 0 else if n.Coprime m then χ n else 0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, LSeries.convolution_def]
      have hterm : ∀ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 =
          if x.2 ∣ m then χ n * (μ x.2 : ℂ) else 0 := fun ⟨a, b⟩ hab ↦ by
        have hab' := Nat.mem_divisorsAntidiagonal.mp hab
        have ha0 : a ≠ 0 := fun h ↦ hn (by rw [← hab'.1, h, zero_mul])
        simp only [f, g, ha0, ↓reduceIte]
        split_ifs with hbm
        · have : χ a * χ b = χ n := by rw [← map_mul, ← Nat.cast_mul, hab'.1]
          linear_combination (μ b : ℂ) * this
        · simp
      rw [sum_congr rfl hterm, Nat.sum_divisorsAntidiagonal'
        (fun _ b ↦ if b ∣ m then χ n * (μ b : ℂ) else 0), ← sum_filter]
      have hfilt : n.divisors.filter (· ∣ m) = (n.gcd m).divisors := by
        ext b; simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hn, Nat.gcd_eq_zero_iff]
      rw [hfilt, ← mul_sum]
      have hmob : (∑ b ∈ (n.gcd m).divisors, (μ b : ℂ)) = if n.Coprime m then 1 else 0 := by
        have hm1 : (μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n.gcd m) =
            (1 : ArithmeticFunction ℤ) (n.gcd m) := by rw [moebius_mul_coe_zeta]
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm1
        simpa [Nat.Coprime] using congrArg (Int.cast (R := ℂ)) hm1
      rw [hmob]; split_ifs <;> simp
  have hHas : HasSum (fun n : ℕ ↦ (u : ℂ) ^ (1 - 2 * s) *
      (if n = 0 then 0 else if n.Coprime m then χ n / (n : ℂ) ^ s else 0))
      ((u : ℂ) ^ (1 - 2 * s) * (@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s *
        ∏ q ∈ m.primeFactors, (1 - χ q * (q : ℂ) ^ (-s)))) := by
    have hL : HasSum (fun n ↦ (u : ℂ) ^ (1 - 2 * s) * LSeries.term (LSeries.convolution f g) s n)
        ((u : ℂ) ^ (1 - 2 * s) * LSeries (LSeries.convolution f g) s) :=
      (hf_sum.convolution hg_sum).hasSum.mul_left ((u : ℂ) ^ (1 - 2 * s))
    rw [hconv, hLf, hLg] at hL
    refine hL.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, hconv_val n, hn, ↓reduceIte]; split_ifs <;> simp
  have hinj : Function.Injective (fun k : ℕ ↦ k * u ^ 2) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hu0) 2) hab
  rw [show @DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s *
      ((u : ℂ) ^ (1 - 2 * s) * ∏ q ∈ m.primeFactors, (1 - χ q * (q : ℂ) ^ (-s))) =
      (u : ℂ) ^ (1 - 2 * s) * (@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s *
        ∏ q ∈ m.primeFactors, (1 - χ q * (q : ℂ) ^ (-s))) by ring]
  refine (hinj.hasSum_iff ?_).mp (hHas.congr_fun fun k ↦ ?_)
  · intro q hq; have hndvd : ¬ u ^ 2 ∣ q := fun ⟨k, hk⟩ ↦ hq ⟨k, by rw [hk, mul_comm]⟩
    simp [hndvd]
  · have hdiv : (k * u ^ 2) / u ^ 2 = k := Nat.mul_div_cancel k (pow_pos (Nat.pos_of_ne_zero hu0) 2)
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hknz : k * u ^ 2 ≠ 0 := mul_ne_zero hk0 (pow_ne_zero 2 hu0)
      by_cases hc : k.Coprime m <;>
        simp [hk0, hknz, hdiv, hc, χ, χ0, div_eq_mul_inv, mul_assoc]

private lemma hasSum_zagierLSeries_aux {s : ℂ} (hs : 1 < s.re) {δ D : ℤ} {l : ℕ}
    (hD1 : 1 < D) (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    HasSum (fun q : ℕ ↦ if q = 0 then 0 else (zagierCoeff q δ : ℂ) / (q : ℂ) ^ s)
      (zagierLSeries s δ) := by
  rw [zagierLSeries_eq_of_eq_mul_sq hD1 hD hl hδ, zagierFactor, mul_sum]
  have hsum := hasSum_sum fun u (hu : u ∈ l.divisors) ↦ hasSum_zagierLSeries_term_u hs D hD hu
  refine hsum.congr_fun fun q ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · simp only [hq0, ↓reduceIte, zagierCoeff_eq_of_eq_mul_sq hD1 hD hl hδ, Complex.ofReal_sum,
      sum_div, ← sum_filter]
    refine sum_congr (by ext u; simp [hq0]) fun u hu ↦ ?_
    have hud := (mem_filter.mp hu).2.1
    have hu0 : u ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hu).1).1
      (by omega)).ne'
    have hcp_q : (q : ℂ) ^ s = ((q / u ^ 2 : ℕ) : ℂ) ^ s * ((u : ℂ) ^ (2 * s)) := by
      conv_lhs => rw [(Nat.div_mul_cancel hud).symm, cpow_mul_natCast_of_pos]
      rw [natCast_pow_cpow, ← Complex.cpow_nat_mul]; congr 2
    have hu_cp : (u : ℂ) ^ (1 - 2 * s) = (u : ℂ) / (u : ℂ) ^ (2 * s) := by
      have huC : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
      rw [sub_eq_add_neg, Complex.cpow_add _ _ huC, Complex.cpow_one, Complex.cpow_neg,
        div_eq_mul_inv]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hcp_q, hu_cp]; split_ifs <;> [ring; simp]

/-- Dirichlet series representation of `zagierLSeries s δ` for `1 < s.re` (Section 2). -/
theorem hasSum_zagierLSeries_of_one_lt_re {s : ℂ} (hs : 1 < s.re) {δ : ℤ}
    (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1) (hnsq : ¬ IsSquare δ) :
    HasSum (fun q : ℕ ↦ if q = 0 then 0 else (zagierCoeff q δ : ℂ) / (q : ℂ) ^ s)
      (zagierLSeries s δ) :=
  hasSum_zagierLSeries_aux hs (one_lt_fundDiscr hpos hmod hnsq)
    (isFundamentalDiscr_fundDiscr hpos hmod hnsq) (one_le_conductor hpos hmod hnsq)
    (fundDiscr_mul_conductor_sq hpos hmod hnsq)

private lemma hasSum_zagierLSeriesRemoved_aux {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re)
    {δ D : ℤ} {l : ℕ} (hD1 : 1 < D) (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l)
    (hδ : δ = D * (l : ℤ) ^ 2) :
    HasSum (fun q : ℕ ↦
      if 1 ≤ q ∧ q.Coprime p then (zagierCoeff q δ : ℂ) / (q : ℂ) ^ s else 0)
      (zagierLSeriesRemoved p s δ) := by
  let v := l.factorization p; let l' := l / p ^ v; have hl0 : l ≠ 0 := by omega
  have hl_eq : l = p ^ v * l' := (Nat.mul_div_cancel' (Nat.ordProj_dvd l p)).symm
  have hl'0 : l' ≠ 0 := fun h ↦ hl0 (by rw [hl_eq, h, mul_zero])
  have hcop_p : l'.Coprime p := (Nat.coprime_ordCompl hp hl0).symm
  let δ' : ℤ := D * (l' : ℤ) ^ 2
  have hcond' :=
    discr_cond_of_eq_mul_sq hD1 hD (Nat.pos_of_ne_zero hl'0) (rfl : δ' = D * (l' : ℤ) ^ 2)
  have hL' := hasSum_zagierLSeries_of_one_lt_re hs hcond'.1 hcond'.2.1 hcond'.2.2
  let χ := (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
  have hshift_sum : HasSum (fun q : ℕ ↦
      if q = 0 then 0 else (χ p * (p : ℂ) ^ (-s)) * ((zagierCoeff q δ' : ℂ) / (q : ℂ) ^ s))
      ((χ p * (p : ℂ) ^ (-s)) * zagierLSeries s δ') :=
    (hL'.mul_left (χ p * (p : ℂ) ^ (-s))).congr_fun fun q ↦ by split_ifs <;> simp
  have hinj : Function.Injective (fun q : ℕ ↦ q * p) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_right hp.pos hab
  have hshift : HasSum (fun n : ℕ ↦
      if p ∣ n ∧ n ≠ 0 then
        (χ p * (p : ℂ) ^ (-s)) * ((zagierCoeff (n / p) δ' : ℂ) / ((n / p : ℕ) : ℂ) ^ s)
      else 0)
      ((χ p * (p : ℂ) ^ (-s)) * zagierLSeries s δ') := by
    refine (hinj.hasSum_iff ?_).mp (hshift_sum.congr_fun fun q ↦ ?_)
    · intro n hn; have hndvd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, by rw [hk, mul_comm]⟩; simp [hndvd]
    · rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · simp [dvd_mul_left p q, hq0, hp.ne_zero, Nat.mul_div_cancel q hp.pos]
  have hdiff := hL'.sub hshift
  have htarget : zagierLSeriesRemoved p s δ =
      zagierLSeries s δ' - (χ p * (p : ℂ) ^ (-s)) * zagierLSeries s δ' := by
    rw [zagierLSeriesRemoved_eq_of_eq_mul_sq hD1 hD hl hδ,
      zagierLSeries_eq_of_eq_mul_sq hD1 hD (Nat.pos_of_ne_zero hl'0) rfl]; ring
  rw [htarget]
  refine hdiff.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hpn : p ∣ n
    · have hncop : ¬ n.Coprime p := fun hc ↦ hp.not_dvd_one (hc ▸ Nat.dvd_gcd hpn dvd_rfl)
      have hlhs : (if n = 0 then 0 else (zagierCoeff n δ' : ℂ) / (n : ℂ) ^ s) -
          (if p ∣ n ∧ n ≠ 0 then (χ p * (p : ℂ) ^ (-s)) *
            ((zagierCoeff (n / p) δ' : ℂ) / ((n / p : ℕ) : ℂ) ^ s) else 0) =
          (zagierCoeff n δ' : ℂ) / (n : ℂ) ^ s - (χ p * (p : ℂ) ^ (-s)) *
            ((zagierCoeff (n / p) δ' : ℂ) / ((n / p : ℕ) : ℂ) ^ s) := by
        split_ifs <;> simp_all
      have hrhs : (if 1 ≤ n ∧ n.Coprime p then (zagierCoeff n δ : ℂ) / (n : ℂ) ^ s else 0) = 0 := by
        split_ifs with ha
        · exact absurd ha.2 hncop
        · rfl
      rw [hlhs, hrhs]
      have hcoeff : (zagierCoeff n δ' : ℂ) = χ p * (zagierCoeff (n / p) δ' : ℂ) := by
        rw [zagierCoeff_eq_of_eq_mul_sq hD1 hD (Nat.pos_of_ne_zero hl'0) rfl,
          zagierCoeff_eq_of_eq_mul_sq hD1 hD (Nat.pos_of_ne_zero hl'0) rfl]
        have hfilt : l'.divisors.filter (fun u ↦ u ^ 2 ∣ n) =
            l'.divisors.filter (fun u ↦ u ^ 2 ∣ n / p) := by
          ext u; simp only [mem_filter, Nat.mem_divisors]
          refine and_congr_right fun hu ↦ ?_
          have hu2p : (u ^ 2).Coprime p := (hcop_p.coprime_dvd_left hu.1).pow_left 2
          exact ⟨fun hd ↦ by
            obtain ⟨k, hk⟩ := hpn; have : u ^ 2 ∣ k := hu2p.dvd_of_dvd_mul_left (hk ▸ hd)
            rwa [hk, Nat.mul_div_cancel_left _ hp.pos],
            fun hd ↦ dvd_trans hd (Nat.div_dvd_of_dvd hpn)⟩
        rw [hfilt, Complex.ofReal_sum, Complex.ofReal_sum, mul_sum]
        refine sum_congr rfl fun u hu ↦ ?_
        have hu_dvd := (Nat.mem_divisors.mp (mem_filter.mp hu).1).1
        have hu2_dvd := (mem_filter.mp hu).2
        have hdiv_eq : n / u ^ 2 = p * ((n / p) / u ^ 2) := by
          have h1 : n = u ^ 2 * (p * ((n / p) / u ^ 2)) := by
            calc n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
              _ = p * (u ^ 2 * ((n / p) / u ^ 2)) := by rw [Nat.mul_div_cancel' hu2_dvd]
              _ = u ^ 2 * (p * ((n / p) / u ^ 2)) := by ring
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_dvd_of_pos hu_dvd
            (Nat.pos_of_ne_zero hl'0)) 2)
            ((Nat.mul_div_cancel' (dvd_trans hu2_dvd (Nat.div_dvd_of_dvd hpn))).trans h1)
        have hcop_eq : (p * ((n / p) / u ^ 2)).Coprime (l' / u) ↔
            ((n / p) / u ^ 2).Coprime (l' / u) := by
          have hpl : p.Coprime (l' / u) := hcop_p.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hu_dvd)
          rw [Nat.coprime_mul_iff_left]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpl, h⟩⟩
        simp only [Complex.ofReal_mul, hdiv_eq, hcop_eq]; split_ifs
        · simp only [χ, Nat.cast_mul, map_mul, Int.cast_mul, MulChar.ringHomComp_apply,
            Int.coe_castRingHom]
          push_cast; ring
        · simp
      have hnp_eq : (n : ℂ) ^ s = (p : ℂ) ^ s * ((n / p : ℕ) : ℂ) ^ s := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpn, cpow_mul_natCast_of_pos]
      rw [hcoeff, hnp_eq]; symm
      calc (χ p * (zagierCoeff (n / p) δ' : ℂ)) / ((p : ℂ) ^ s * ((n / p : ℕ) : ℂ) ^ s) -
            (χ p * (p : ℂ) ^ (-s)) * ((zagierCoeff (n / p) δ' : ℂ) / ((n / p : ℕ) : ℂ) ^ s)
          = χ p * (zagierCoeff (n / p) δ' : ℂ) / ((n / p : ℕ) : ℂ) ^ s *
              (((p : ℂ) ^ s)⁻¹ - (p : ℂ) ^ (-s)) := by ring
        _ = 0 := by rw [Complex.cpow_neg, sub_self, mul_zero]
    · have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hpn).symm
      have hlhs : (if n = 0 then 0 else (zagierCoeff n δ' : ℂ) / (n : ℂ) ^ s) -
          (if p ∣ n ∧ n ≠ 0 then (χ p * (p : ℂ) ^ (-s)) *
            ((zagierCoeff (n / p) δ' : ℂ) / ((n / p : ℕ) : ℂ) ^ s) else 0) =
          (zagierCoeff n δ' : ℂ) / (n : ℂ) ^ s := by simp [hn0, hpn]
      have hrhs : (if 1 ≤ n ∧ n.Coprime p then (zagierCoeff n δ : ℂ) / (n : ℂ) ^ s else 0) =
          (zagierCoeff n δ : ℂ) / (n : ℂ) ^ s := by
        split_ifs with ha
        · rfl
        · exact absurd ⟨hn1, hcop⟩ ha
      rw [hlhs, hrhs, zagierCoeff_eq_of_eq_mul_sq hD1 hD hl hδ,
        zagierCoeff_eq_of_eq_mul_sq hD1 hD (Nat.pos_of_ne_zero hl'0) rfl]
      have hfilt : l.divisors.filter (fun u ↦ u ^ 2 ∣ n) =
          l'.divisors.filter (fun u ↦ u ^ 2 ∣ n) := by
        ext u; simp only [mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨⟨hu_dvd, _⟩, hu2⟩ ↦
          ⟨⟨((hcop.coprime_dvd_left (dvd_trans (dvd_pow_self u (by decide)) hu2)).pow_right
            v).dvd_of_dvd_mul_left (hl_eq ▸ hu_dvd), hl'0⟩, hu2⟩,
          fun ⟨⟨hu_dvd, _⟩, hu2⟩ ↦
            ⟨⟨dvd_trans hu_dvd (hl_eq ▸ dvd_mul_left l' (p ^ v)), hl0⟩, hu2⟩⟩
      rw [hfilt, Complex.ofReal_sum, Complex.ofReal_sum]
      congr 1; norm_cast; refine sum_congr rfl fun u hu ↦ ?_
      have hu_dvd := (Nat.mem_divisors.mp (mem_filter.mp hu).1).1
      have hu2 := (mem_filter.mp hu).2
      have hdiv_eq : l / u = p ^ v * (l' / u) := by
        have hu0 : u ≠ 0 := (Nat.pos_of_dvd_of_pos hu_dvd (Nat.pos_of_ne_zero hl'0)).ne'
        have hl_u :=
          Nat.mul_div_cancel' (dvd_trans hu_dvd (hl_eq ▸ dvd_mul_left l' (p ^ v)))
        have hl'_u := Nat.mul_div_cancel' hu_dvd
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu0) <| by
          calc u * (l / u) = l := hl_u
            _ = p ^ v * l' := hl_eq
            _ = p ^ v * (u * (l' / u)) := by rw [hl'_u]
            _ = u * (p ^ v * (l' / u)) := by ring
      have hcop_nu : (n / u ^ 2).Coprime (p ^ v) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hu2)).pow_right v
      have hcop_iff : (n / u ^ 2).Coprime (l / u) ↔ (n / u ^ 2).Coprime (l' / u) := by
        rw [hdiv_eq, Nat.coprime_mul_iff_right]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcop_nu, h⟩⟩
      simp only [hcop_iff]

/-- Dirichlet series representation of `zagierLSeriesRemoved p s δ` for `1 < s.re` and prime `p`
(arXiv:2309.04186v1, Section 2). -/
theorem hasSum_zagierLSeriesRemoved_of_one_lt_re {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re)
    {δ : ℤ} (hpos : 0 < δ) (hmod : δ % 4 = 0 ∨ δ % 4 = 1) (hnsq : ¬ IsSquare δ) :
    HasSum (fun q : ℕ ↦
      if 1 ≤ q ∧ q.Coprime p then (zagierCoeff q δ : ℂ) / (q : ℂ) ^ s else 0)
      (zagierLSeriesRemoved p s δ) :=
  hasSum_zagierLSeriesRemoved_aux hp hs (one_lt_fundDiscr hpos hmod hnsq)
    (isFundamentalDiscr_fundDiscr hpos hmod hnsq) (one_le_conductor hpos hmod hnsq)
    (fundDiscr_mul_conductor_sq hpos hmod hnsq)

/-! ### Section 4: Critical-Line and Vertical-Strip Bounds -/

private lemma two_pow_primeFactors_card_le_divisors_card (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun S ↦ ∏ q ∈ S, q) ?_ ?_
  · intro S hS; rw [mem_coe, Nat.mem_divisors]
    exact ⟨prod_primes_dvd_of_all_dvd S fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors
      (mem_powerset.mp hS hq), Nat.dvd_of_mem_primeFactors (mem_powerset.mp hS hq)⟩, hn⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    exact prod_primes_inj
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₁ hq))
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₂ hq)) heq

/-- Uniform bound on `‖zagierLSeriesRemoved p s δ‖` for `1 / 2 ≤ s.re`. -/
theorem norm_zagierLSeriesRemoved_le_of_half_le_re {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) {δ D : ℤ} {l : ℕ} (hD1 : 1 < D)
    (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l) (hδ : δ = D * (l : ℤ) ^ 2) :
    ‖zagierLSeriesRemoved p s δ‖ ≤
      2 * (l.divisors.card : ℝ) ^ 2 *
        ‖@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
          ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)) s‖ := by
  set χ := (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
  rw [zagierLSeriesRemoved_eq_of_eq_mul_sq hD1 hD hl hδ, norm_mul, norm_mul]
  set l' := l / p ^ (l.factorization p)
  have hl'pos : 0 < l' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd l p))
    (pow_pos hp.pos _)
  have h1 : ‖1 - χ p * (p : ℂ) ^ (-s)‖ ≤ 2 := by
    have hp1 : ‖((p : ℂ)) ^ (-s)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos),
        Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
    calc ‖1 - χ p * (p : ℂ) ^ (-s)‖ ≤ 1 + ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖ := by
          simpa using norm_sub_le (1 : ℂ) (χ p * (p : ℂ) ^ (-s))
      _ ≤ 1 + 1 * 1 := by gcongr; exact norm_fundChar_le_one D hD p
      _ = 2 := by norm_num
  have h2 : ‖zagierFactor s D hD l'‖ ≤ (l.divisors.card : ℝ) ^ 2 := by
    rw [zagierFactor]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ u ∈ l'.divisors, ‖(u : ℂ) ^ (1 - 2 * s) *
        ∏ q ∈ (l' / u).primeFactors, (1 - χ q * (q : ℂ) ^ (-s))‖ ≤ (l.divisors.card : ℝ) := by
      intro u hu; have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
      have hu_norm : ‖(u : ℂ) ^ (1 - 2 * s)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hu_pos)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hu_pos) (by simp; linarith)
      have hprod_le : ‖∏ q ∈ (l' / u).primeFactors, (1 - χ q * (q : ℂ) ^ (-s))‖ ≤
          ((2 : ℝ) ^ (l' / u).primeFactors.card) := by
        rw [norm_prod]
        calc ∏ q ∈ (l' / u).primeFactors, ‖1 - χ q * (q : ℂ) ^ (-s)‖
            ≤ ∏ _q ∈ (l' / u).primeFactors, (2 : ℝ) := by
              refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q hq ↦ ?_
              have hq_pr := Nat.prime_of_mem_primeFactors hq
              have hq_cp : ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
                rw [← Complex.ofReal_natCast,
                  Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hq_pr.pos), Complex.neg_re]
                exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq_pr.one_lt.le)
                  (by linarith)
              calc ‖1 - χ q * (q : ℂ) ^ (-s)‖ ≤ 1 + ‖χ q‖ * ‖(q : ℂ) ^ (-s)‖ := by
                    simpa using norm_sub_le (1 : ℂ) (χ q * (q : ℂ) ^ (-s))
                _ ≤ 1 + 1 * 1 := by gcongr; exact norm_fundChar_le_one D hD q
                _ = 2 := by norm_num
          _ = (2 : ℝ) ^ (l' / u).primeFactors.card := by simp
      have hlu_pos : l' / u ≠ 0 :=
        (Nat.div_ne_zero_iff_of_dvd (Nat.mem_divisors.mp hu).1).mpr ⟨hl'pos.ne', hu_pos.ne'⟩
      have hcard_le : (l' / u).divisors.card ≤ l.divisors.card := card_le_card fun d hd ↦ by
        rw [Nat.mem_divisors] at hd ⊢
        exact ⟨dvd_trans hd.1 (dvd_trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hu).1)
          (Nat.div_dvd_of_dvd (Nat.ordProj_dvd l p))), by omega⟩
      rw [norm_mul]
      calc ‖(u : ℂ) ^ (1 - 2 * s)‖ * ‖∏ q ∈ (l' / u).primeFactors, (1 - χ q * (q : ℂ) ^ (-s))‖
          ≤ 1 * (2 : ℝ) ^ (l' / u).primeFactors.card := by gcongr
        _ = ((2 ^ (l' / u).primeFactors.card : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((l' / u).divisors.card : ℝ) :=
          Nat.cast_le.mpr (two_pow_primeFactors_card_le_divisors_card (l' / u) hlu_pos)
        _ ≤ (l.divisors.card : ℝ) := Nat.cast_le.mpr hcard_le
    have hl'card : l'.divisors.card ≤ l.divisors.card := card_le_card fun d hd ↦ by
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨dvd_trans hd.1 (Nat.div_dvd_of_dvd (Nat.ordProj_dvd l p)), by omega⟩
    calc ∑ u ∈ l'.divisors, ‖(u : ℂ) ^ (1 - 2 * s) *
          ∏ q ∈ (l' / u).primeFactors, (1 - χ q * (q : ℂ) ^ (-s))‖
        ≤ ∑ _u ∈ l'.divisors, (l.divisors.card : ℝ) := sum_le_sum hterm
      _ = (l'.divisors.card : ℝ) * (l.divisors.card : ℝ) := by simp
      _ ≤ (l.divisors.card : ℝ) * (l.divisors.card : ℝ) := by gcongr
      _ = (l.divisors.card : ℝ) ^ 2 := by ring
  calc ‖@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s‖ *
        ‖1 - χ p * (p : ℂ) ^ (-s)‖ * ‖zagierFactor s D hD l'‖
      ≤ ‖@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s‖ * 2 *
          (l.divisors.card : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (by positivity))
    _ = 2 * (l.divisors.card : ℝ) ^ 2 *
          ‖@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s‖ := by ring

/-- Critical-line bound on `Re s = 1 / 2` for `zagierLSeriesRemoved p`. -/
theorem norm_zagierLSeriesRemoved_critical_line_le {p : ℕ} (hp : p.Prime) (t : ℝ)
    {δ D : ℤ} {l : ℕ} (hD1 : 1 < D) (hD : Int.IsFundamentalDiscr D) (hl : 1 ≤ l)
    (hδ : δ = D * (l : ℤ) ^ 2) :
    ‖zagierLSeriesRemoved p ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) δ‖ ≤
      2 * (l.divisors.card : ℝ) ^ 2 *
        ‖@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs
          ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
  norm_zagierLSeriesRemoved_le_of_half_le_re hp (by simp) hD1 hD hl hδ

/-- Polynomial vertical-strip bound on `1 / 2 ≤ Re s ≤ 2` for `zagierLSeriesRemoved` (Section 2). -/
theorem exists_norm_zagierLSeriesRemoved_le_on_strip (a b : ℝ) (ha : 1 / 2 ≤ a) :
    ∃ C A B : ℝ, 0 < C ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (p : ℕ), p.Prime → ∀ (δ D : ℤ) (l : ℕ),
        1 < D → Int.IsFundamentalDiscr D → 1 ≤ l → δ = D * (l : ℤ) ^ 2 →
        ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
          ‖zagierLSeriesRemoved p s δ‖ ≤
            C * (l.divisors.card : ℝ) ^ 2 * (D.natAbs : ℝ) ^ A * (|s.im| + 4) ^ B := by
  obtain ⟨C, A, B, hC, hA, hB, hbound⟩ :=
    DirichletCharacter.exists_norm_LFunction_le_on_strip a b
  refine ⟨2 * C, A, B, by positivity, by linarith, by linarith, ?_⟩
  intro p hp δ D l hD1 hD hl hδ s hsa hsb
  have h1 := norm_zagierLSeriesRemoved_le_of_half_le_re hp (le_trans ha hsa) hD1 hD hl hδ
  set χ : DirichletCharacter ℂ D.natAbs :=
    (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ)
  have hχne : χ ≠ 1 := fun h1' ↦ fundamentalDiscriminantChar_ne_one hD hD1.ne' <| by
    ext u; have hu : χ u = 1 := by rw [h1']; simp
    simpa [χ] using hu
  have hχprim : χ.IsPrimitive :=
    (DirichletCharacter.isPrimitive_ringHomComp_iff
      (fundamentalDiscriminantChar D hD) (Int.castRingHom ℂ) Int.cast_injective).mpr
      (isPrimitive_fundamentalDiscriminantChar hD)
  have h2 := @hbound D.natAbs hD.neZero_natAbs χ hχprim hχne s hsa hsb
  have hL_le : 2 * (l.divisors.card : ℝ) ^ 2 *
      ‖@DirichletCharacter.LFunction D.natAbs hD.neZero_natAbs χ s‖ ≤
      2 * (l.divisors.card : ℝ) ^ 2 * (C * (D.natAbs : ℝ) ^ A * (|s.im| + 4) ^ B) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  refine h1.trans (hL_le.trans_eq ?_); ring

end Papers.arxiv_2309_04186
