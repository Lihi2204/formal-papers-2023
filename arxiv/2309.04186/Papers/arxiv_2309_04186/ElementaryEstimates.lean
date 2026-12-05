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


public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Elementary Analytic and Number-Theoretic Estimates for `arXiv:2309.04186`

This module formalizes the elementary analytic and number-theoretic estimates needed in the proof
of the prime geodesic theorem in arithmetic progressions (`arXiv:2309.04186`):

1. **Quadratic residue counting modulo an odd prime $p \ge 3$**: exact counts of residue classes
   $a \in \mathbb{Z}/p\mathbb{Z}$ with Legendre symbol
   $\left(\frac{a^2 - 4}{p}\right) \in \{0, 1, -1\}$ via $u \mapsto u + u^{-1}$ on
   $(\mathbb{Z}/p\mathbb{Z})^\times \setminus \{1, -1\}$.
2. **Geometric-series exponential sum bounds in arithmetic progressions**: sharp bound
   $\|\sum_{a \le j < b} e(j\theta)\| \le (2|\theta - \mathrm{round}(\theta)|)^{-1}$ and the
   consequent bound $\sum_{1 \le k < q_2} \|\sum_{\substack{3 \le t \le X \\ t \equiv r \pmod{p^n}}}
   e(kt / q_2)\| \le q_2 (\log q_2 + 1)$ for $\gcd(q_2, p) = 1$.
3. **Squarefree part and exponential-weight Möbius main-term evaluation**: `squarefreePart` and
   `squarePartRoot`, uniqueness of $q = b c^2$ with $b$ squarefree, the exact identity
   $\sum_{b, c \ge 1, (bc, p) = 1} \mu(b) / (b^2 c^2) = 1$, and the elementary asymptotic
   $\sum_{q \ge 1, (q, p) = 1} \frac{\mu(\mathrm{sf}(q))}{\mathrm{sf}(q)\,q} e^{-q/V} =
   1 + O(V^{-1/2})$ uniformly for $V \ge 1$.
4. **Partial summation, arithmetic progression counting, and divisor growth**: sub-polynomial
   divisor bound $\tau(n) \le C_\varepsilon n^\varepsilon$, weighted summation by parts on
   $(A, B]$, and the residue-class count $|\{3 \le t \le N : t \equiv r \pmod m\}| = N/m + O(1)$.

## Main declarations

- `Papers.arxiv_2309_04186.card_legendreSym_sq_sub_four_eq_zero`,
  `Papers.arxiv_2309_04186.card_legendreSym_sq_sub_four_eq_one`,
  `Papers.arxiv_2309_04186.card_legendreSym_sq_sub_four_eq_neg_one`.
- `Papers.arxiv_2309_04186.norm_sum_Ico_stdExp_le`,
  `Papers.arxiv_2309_04186.sum_norm_sum_Icc_filter_modEq_stdExp_le`.
- `Papers.arxiv_2309_04186.squarefreePart`, `Papers.arxiv_2309_04186.squarePartRoot`,
  `Papers.arxiv_2309_04186.squarefree_squarefreePart`, `Papers.arxiv_2309_04186.squarefreePart_pos`,
  `Papers.arxiv_2309_04186.squarePartRoot_pos`,
  `Papers.arxiv_2309_04186.squarefreePart_mul_squarePartRoot_sq`,
  `Papers.arxiv_2309_04186.eq_squarefreePart_and_squarePartRoot_of_mul_sq`,
  `Papers.arxiv_2309_04186.tsum_moebius_div_sq_mul_sq_eq_one`,
  `Papers.arxiv_2309_04186.summable_moebius_exp`,
  `Papers.arxiv_2309_04186.abs_tsum_moebius_exp_sub_one_le`.
- `Papers.arxiv_2309_04186.divisors_card_le_rpow`,
  `Papers.arxiv_2309_04186.partial_summation_Ioc_weighted`,
  `Papers.arxiv_2309_04186.card_Icc_filter_modEq_sub_div_le`.

## Source correspondence

- arXiv:2309.04186v1: Proposition 2.1, Proposition 2.2, Section 4 (`Proof of Corollary 1.2`).
-/

@[expose] public section

namespace Papers.arxiv_2309_04186

open CircleMethod Finset

/-! ### Section 1: Quadratic Residue Counting Modulo an Odd Prime -/

section QuadraticResidueCounting

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  omega

private lemma four_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) : (4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod hp3
  rw [show (4 : ZMod p) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

private lemma cast_sq_sub_four_zmod {p : ℕ} [NeZero p] (a : ZMod p) :
    (((a.val : ℤ) ^ 2 - 4 : ℤ) : ZMod p) = a ^ 2 - 4 := by
  push_cast; rw [ZMod.natCast_zmod_val]

/-- For an odd prime $p \ge 3$, exactly two residue classes $a \in \mathbb{Z}/p\mathbb{Z}$
satisfy $\left(\frac{a^2 - 4}{p}\right) = 0$. -/
theorem card_legendreSym_sq_sub_four_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ((Finset.univ : Finset (ZMod p)).filter
        (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 0)).card = 2 := by
  have hfilt : (Finset.univ : Finset (ZMod p)).filter
        (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 0) = {(2 : ZMod p), (-2 : ZMod p)} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      legendreSym.eq_zero_iff, cast_sq_sub_four_zmod]
    rw [show a ^ 2 - (4 : ZMod p) = (a - 2) * (a + 2) by ring, mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg]
  rw [hfilt]
  refine card_pair fun h ↦ four_ne_zero_zmod hp3 ?_
  calc (4 : ZMod p) = 2 - (-2) := by ring
    _ = 0 := sub_eq_zero.mpr h

private lemma unit_inv_ne_self {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ}
    (hu1 : u ≠ 1) (hu_neg : u ≠ -1) : u ≠ u⁻¹ := by
  intro h
  have hval : (u : ZMod p) ^ 2 = 1 := by
    calc (u : ZMod p) ^ 2 = (u : ZMod p) * (u : ZMod p) := sq _
      _ = (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by nth_rw 2 [h]
      _ = 1 := Units.mul_inv u
  have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) + 1) = 0 := by linear_combination hval
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact hu1 (Units.ext (sub_eq_zero.mp hsub))
  · exact hu_neg (Units.ext (eq_neg_of_add_eq_zero_left hadd))

private lemma legendreSym_add_inv_eq_one {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ}
    (hu1 : u ≠ 1) (hu_neg : u ≠ -1) :
    legendreSym p ((((u : ZMod p) + (u : ZMod p)⁻¹).val : ℤ) ^ 2 - 4) = 1 := by
  have hne : (u : ZMod p) - (u : ZMod p)⁻¹ ≠ 0 := by
    intro h
    have heq : (u : ZMod p) = ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      rw [Units.val_inv_eq_inv_val]; exact sub_eq_zero.mp h
    exact unit_inv_ne_self hu1 hu_neg (Units.ext heq)
  have hmul : (u : ZMod p) * (u : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero u)
  have hsq : (((((u : ZMod p) + (u : ZMod p)⁻¹).val : ℤ) ^ 2 - 4 : ℤ) : ZMod p) =
      ((u : ZMod p) - (u : ZMod p)⁻¹) ^ 2 := by
    rw [cast_sq_sub_four_zmod]
    linear_combination 4 * hmul
  have hne0 : (((((u : ZMod p) + (u : ZMod p)⁻¹).val : ℤ) ^ 2 - 4 : ℤ) : ZMod p) ≠ 0 := by
    rw [hsq]; exact pow_ne_zero 2 hne
  rw [legendreSym.eq_one_iff p hne0]
  exact ⟨(u : ZMod p) - (u : ZMod p)⁻¹, by rw [hsq, sq]⟩

private lemma exists_unit_add_inv_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a : ZMod p} (ha : legendreSym p ((a.val : ℤ) ^ 2 - 4) = 1) :
    ∃ u : (ZMod p)ˣ, u ≠ 1 ∧ u ≠ -1 ∧ (u : ZMod p) + (u : ZMod p)⁻¹ = a := by
  have ha0 : (((a.val : ℤ) ^ 2 - 4 : ℤ) : ZMod p) ≠ 0 := fun h ↦ by
    have := (legendreSym.eq_zero_iff p ((a.val : ℤ) ^ 2 - 4)).mpr h; omega
  obtain ⟨b, hb⟩ := (legendreSym.eq_one_iff p ha0).mp ha
  rw [cast_sq_sub_four_zmod] at hb
  have hb' : a ^ 2 - 4 = b ^ 2 := by simpa [sq] using hb
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have hprod : ((a + b) / 2) * ((a - b) / 2) = 1 := by
    have h1 : (a + b) * (a - b) = 4 := by linear_combination hb'
    calc ((a + b) / 2) * ((a - b) / 2)
        = ((a + b) * (a - b)) / (2 * 2) := div_mul_div_comm _ _ _ _
      _ = 4 / 4 := by rw [h1, show (2 : ZMod p) * 2 = 4 by norm_num]
      _ = 1 := div_self (four_ne_zero_zmod hp3)
  have hu0 : (a + b) / 2 ≠ 0 := fun h ↦ by rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  let u : (ZMod p)ˣ := Units.mk0 ((a + b) / 2) hu0
  have hu_val : (u : ZMod p) = (a + b) / 2 := rfl
  have hu_inv : (u : ZMod p)⁻¹ = (a - b) / 2 :=
    inv_eq_of_mul_eq_one_right hprod
  have hsum : (u : ZMod p) + (u : ZMod p)⁻¹ = a := by
    rw [hu_inv, hu_val]; field_simp [h2]; ring
  have hb0 : b ≠ 0 := fun h ↦ ha0 (by
    rw [h, zero_pow two_ne_zero] at hb'; simpa [cast_sq_sub_four_zmod] using hb')
  have hsub : (u : ZMod p) - (u : ZMod p)⁻¹ = b := by
    rw [hu_inv, hu_val]; field_simp [h2]; ring
  refine ⟨u, fun h ↦ ?_, fun h ↦ ?_, hsum⟩
  · have h1 : (u : ZMod p) = 1 := congrArg Units.val h
    rw [h1, inv_one, sub_self] at hsub; exact hb0 hsub.symm
  · have h1 : (u : ZMod p) = -1 := congrArg Units.val h
    rw [h1, inv_neg, inv_one, sub_self] at hsub; exact hb0 hsub.symm

private lemma add_inv_eq_iff {p : ℕ} [Fact p.Prime] (u v : (ZMod p)ˣ) :
    (u : ZMod p) + (u : ZMod p)⁻¹ = (v : ZMod p) + (v : ZMod p)⁻¹ ↔ u = v ∨ u = v⁻¹ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hu : (u : ZMod p) * (u : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero u)
    have hv : (v : ZMod p) * (v : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero v)
    have hfac : ((u : ZMod p) - (v : ZMod p)) * ((u : ZMod p) - (v : ZMod p)⁻¹) = 0 := by
      linear_combination (u : ZMod p) * h + hv - hu
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
    · exact Or.inr (Units.ext (by rw [Units.val_inv_eq_inv_val]; exact sub_eq_zero.mp h2))
  · rintro (rfl | rfl)
    · rfl
    · rw [Units.val_inv_eq_inv_val, inv_inv, add_comm]

/-- For an odd prime $p \ge 3$, the number of residue classes $a \in \mathbb{Z}/p\mathbb{Z}$
with $\left(\frac{a^2 - 4}{p}\right) = 1$ is $(p - 3) / 2$. -/
theorem card_legendreSym_sq_sub_four_eq_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ((Finset.univ : Finset (ZMod p)).filter
        (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 1)).card = (p - 3) / 2 := by
  let S₁ : Finset (ZMod p) :=
    (Finset.univ : Finset (ZMod p)).filter (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 1)
  let U : Finset (ZMod p)ˣ := ((Finset.univ : Finset (ZMod p)ˣ).erase 1).erase (-1)
  let phi : (ZMod p)ˣ → ZMod p := fun u ↦ (u : ZMod p) + (u : ZMod p)⁻¹
  have h1_ne_neg1 : (1 : (ZMod p)ˣ) ≠ -1 := fun h ↦ two_ne_zero_zmod hp3 (by
    have hv : (1 : ZMod p) = -1 := congrArg Units.val h
    calc (2 : ZMod p) = 1 - (-1) := by norm_num
      _ = 1 - 1 := by rw [← hv]
      _ = 0 := sub_self 1)
  have hU_card : U.card = p - 3 := by
    have hcard_units : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
      rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    have hmem : (-1 : (ZMod p)ˣ) ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1 :=
      mem_erase.mpr ⟨h1_ne_neg1.symm, mem_univ _⟩
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ _), hcard_units]
    omega
  have hmaps : ∀ u ∈ U, phi u ∈ S₁ := fun u hu ↦ by
    simp only [U, mem_erase, mem_univ, and_true, S₁, mem_filter, true_and] at hu ⊢
    exact legendreSym_add_inv_eq_one hu.2 hu.1
  have hfib : ∀ a ∈ S₁, (U.filter (fun u ↦ phi u = a)).card = 2 := by
    intro a ha
    simp only [S₁, mem_filter, mem_univ, true_and] at ha
    obtain ⟨u₀, hu₀1, hu₀_neg, hu₀_eq⟩ := exists_unit_add_inv_eq hp3 ha
    have hi1 : u₀⁻¹ ≠ 1 := fun h ↦ hu₀1 (by simpa using congrArg Inv.inv h)
    have hin : u₀⁻¹ ≠ -1 := fun h ↦ hu₀_neg (by simpa using congrArg Inv.inv h)
    have hfilt : U.filter (fun u ↦ phi u = a) = {u₀, u₀⁻¹} := by
      ext u
      simp only [mem_filter, U, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
      refine ⟨fun ⟨_, hphi⟩ ↦ (add_inv_eq_iff u u₀).mp (hphi.trans hu₀_eq.symm), ?_⟩
      rintro (rfl | rfl)
      · exact ⟨⟨hu₀_neg, hu₀1⟩, hu₀_eq⟩
      · refine ⟨⟨hin, hi1⟩, ?_⟩
        dsimp [phi]
        rw [Units.val_inv_eq_inv_val, inv_inv, add_comm]
        exact hu₀_eq
    rw [hfilt]
    exact card_pair (unit_inv_ne_self hu₀1 hu₀_neg)
  have h2mul : S₁.card * 2 = p - 3 := calc
    S₁.card * 2 = ∑ _a ∈ S₁, 2 := (Finset.sum_const_nat fun _ _ ↦ rfl).symm
    _ = ∑ a ∈ S₁, (U.filter (fun u ↦ phi u = a)).card := (sum_congr rfl hfib).symm
    _ = U.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ = p - 3 := hU_card
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | h <;> [omega; exact h]
  change S₁.card = (p - 3) / 2
  omega

/-- For an odd prime $p \ge 3$, the number of residue classes $a \in \mathbb{Z}/p\mathbb{Z}$
with $\left(\frac{a^2 - 4}{p}\right) = -1$ is $(p - 1) / 2$. -/
theorem card_legendreSym_sq_sub_four_eq_neg_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ((Finset.univ : Finset (ZMod p)).filter
        (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = -1)).card = (p - 1) / 2 := by
  let S₀ :=
    (Finset.univ : Finset (ZMod p)).filter (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 0)
  let S₁ :=
    (Finset.univ : Finset (ZMod p)).filter (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = 1)
  let S₂ :=
    (Finset.univ : Finset (ZMod p)).filter (fun a ↦ legendreSym p ((a.val : ℤ) ^ 2 - 4) = -1)
  have hpart : S₀.card + S₁.card + S₂.card = p := by
    have hunion : S₀ ∪ S₁ ∪ S₂ = Finset.univ := by
      ext a
      simp only [S₀, S₁, S₂, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h0 : (((a.val : ℤ) ^ 2 - 4 : ℤ) : ZMod p) = 0
      · exact Or.inl (Or.inl ((legendreSym.eq_zero_iff p _).mpr h0))
      · rcases legendreSym.eq_one_or_neg_one p h0 with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
    have hd01 : Disjoint S₀ S₁ := disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hd02 : Disjoint (S₀ ∪ S₁) S₂ := disjoint_union_left.mpr
      ⟨disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
        disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
    rw [← card_union_of_disjoint hd01, ← card_union_of_disjoint hd02, hunion, card_univ, ZMod.card]
  have h0 : S₀.card = 2 := card_legendreSym_sq_sub_four_eq_zero hp3
  have h1 : S₁.card = (p - 3) / 2 := card_legendreSym_sq_sub_four_eq_one hp3
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | h <;> [omega; exact h]
  change S₂.card = (p - 1) / 2
  omega

end QuadraticResidueCounting

/-! ### Section 2: Geometric-Series Bound for Exponential Sums in Arithmetic Progressions -/

section ExponentialSumBounds

/-- Geometric-series bound for `stdExp`: for any $a, b \in \mathbb{N}$ and
$\theta \in \mathbb{R} \setminus \mathbb{Z}$,
$\|\sum_{a \le j < b} e(j\theta)\| \le (2|\theta - \mathrm{round}(\theta)|)^{-1}$. -/
theorem norm_sum_Ico_stdExp_le (a b : ℕ) {θ : ℝ} (hθ : ¬ ∃ m : ℤ, θ = m) :
    ‖∑ j ∈ Finset.Ico a b, stdExp (j * θ)‖ ≤ 1 / (2 * |θ - round θ|) := by
  have hdist_pos : 0 < Real.distInt θ := lt_of_le_of_ne (Real.distInt_nonneg θ)
    fun h0 ↦ hθ (Real.distInt_eq_zero_iff.mp h0.symm)
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty, norm_zero]
    exact div_nonneg zero_le_one (mul_nonneg zero_le_two (abs_nonneg _))
  · have h4 := four_mul_distInt_le_norm_stdExp_sub_one θ
    have hne1 : stdExp θ ≠ 1 := fun heq ↦ by rw [heq, sub_self, norm_zero] at h4; linarith
    have hrew : ∑ j ∈ Finset.Ico a b, stdExp (j * θ) =
        stdExp ((a : ℝ) * θ) * ∑ k ∈ Finset.range (b - a), stdExp θ ^ k := by
      have hIco : Finset.Ico a b =
          (Finset.range (b - a)).map ⟨fun k ↦ a + k, add_right_injective a⟩ := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨haj, hjb⟩ ↦ ⟨j - a, by omega, by omega⟩, fun ⟨k, hkb, hkj⟩ ↦ by omega⟩
      rw [hIco, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, Nat.cast_add, add_mul, stdExp_add, stdExp_nat_mul]
    rw [hrew, norm_mul, norm_stdExp, one_mul, geom_sum_eq hne1, norm_div]
    have hnum : ‖stdExp θ ^ (b - a) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [norm_pow])
    refine (div_le_div₀ zero_le_two hnum (by positivity) h4).trans_eq ?_
    rw [Real.distInt_def]; ring

private def modEqStart (m r₀ : ℕ) : ℕ :=
  if r₀ < 3 then (3 - r₀ - 1) / m + 1 else 0

private def modEqStop (m r₀ N : ℕ) : ℕ :=
  if N < r₀ then 0 else (N - r₀) / m + 1

private lemma filter_Icc_modEq_eq_image {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (N : ℕ) :
    (Finset.Icc 3 N).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)]) =
      (Finset.Ico (modEqStart m (r % (m : ℤ)).toNat)
        (modEqStop m (r % (m : ℤ)).toNat N)).image
        (fun j ↦ (r % (m : ℤ)).toNat + j * m) := by
  set r₀ : ℕ := (r % (m : ℤ)).toNat
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
  have hr₀_eq : (r₀ : ℤ) = r % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r hm_pos.ne')
  have hr₀_lt : r₀ < m := by exact_mod_cast (hr₀_eq ▸ Int.emod_lt_of_pos r hm_pos)
  ext t
  simp only [mem_filter, mem_Icc, mem_image, mem_Ico]
  constructor
  · rintro ⟨⟨ht3, htN⟩, hmod⟩
    have htm_nat : t % m = r₀ := by exact_mod_cast (show (t : ℤ) % (m : ℤ) = (r₀ : ℤ) by
      rw [hr₀_eq]; exact hmod)
    have hdiv_add := Nat.div_add_mod' t m
    refine ⟨t / m, ⟨?_, ?_⟩, ?_⟩
    · dsimp [modEqStart]; split_ifs with hr3
      · have : 3 - r₀ ≤ (t / m) * m := by omega
        have hdiv : (3 - r₀ - 1) / m < t / m := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
        omega
      · exact Nat.zero_le _
    · dsimp [modEqStop]
      have hr₀_le_N : r₀ ≤ N := (htm_nat ▸ Nat.mod_le t m).trans htN
      rw [ite_eq_right (not_lt.mpr hr₀_le_N)]
      have hdiv := (Nat.le_div_iff_mul_le hm).mpr (by omega : (t / m) * m ≤ N - r₀)
      omega
    · omega
  · rintro ⟨j, ⟨hj_lo, hj_hi⟩, rfl⟩
    have ht_lo : 3 ≤ r₀ + j * m := by
      dsimp [modEqStart] at hj_lo; split_ifs at hj_lo with hr3
      · have hlt : 3 - r₀ - 1 < j * m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
        omega
      · omega
    have ht_hi : r₀ + j * m ≤ N := by
      dsimp [modEqStop] at hj_hi; split_ifs at hj_hi with hNr
      · omega
      · calc r₀ + j * m ≤ r₀ + (N - r₀) / m * m := by gcongr; omega
          _ ≤ r₀ + (N - r₀) := Nat.add_le_add_left (Nat.div_mul_le_self _ m) r₀
          _ = N := Nat.add_sub_cancel' (not_lt.mp hNr)
    refine ⟨⟨ht_lo, ht_hi⟩, ?_⟩
    rw [Int.ModEq, ← hr₀_eq]; push_cast
    rw [Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg r₀) (by exact_mod_cast hr₀_lt)]

private lemma distInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.distInt x = |x| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int x 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  rw [hm]
  have hx' := abs_le.mp hx
  rcases le_or_gt m (-1) with hm1 | hm0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    linarith [le_abs_self (x - m)]
  · rcases le_or_gt 1 m with hm2 | hm3
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith [neg_le_abs (x - m)]
    · have : m = 0 := by omega
      simp [this]

private lemma sum_Ico_one_inv_distInt_div_le {q₂ : ℕ} (hq₂ : 2 ≤ q₂) :
    ∑ r ∈ Finset.Ico 1 q₂, 1 / (2 * Real.distInt ((r : ℝ) / (q₂ : ℝ))) ≤
      (q₂ : ℝ) * (Real.log (q₂ : ℝ) + 1) := by
  have hq₂_pos : (0 : ℝ) < q₂ := by positivity
  have hpart : Finset.Ico 1 q₂ = Finset.Icc 1 (q₂ / 2) ∪ Finset.Ico (q₂ / 2 + 1) q₂ := by
    ext r; simp only [mem_Ico, mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q₂ / 2)) (Finset.Ico (q₂ / 2 + 1) q₂) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by simp only [mem_Icc, mem_Ico] at h1 h2; omega
  have hleft : ∑ r ∈ Finset.Icc 1 (q₂ / 2), 1 / (2 * Real.distInt ((r : ℝ) / (q₂ : ℝ))) =
      ((q₂ : ℝ) / 2) * ∑ r ∈ Finset.Icc 1 (q₂ / 2), (r : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [mem_Icc] at hr
    have hr_nn : 0 ≤ (r : ℝ) / (q₂ : ℝ) := by positivity
    have hr_le : (r : ℝ) / (q₂ : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hq₂_pos two_pos).mpr (by exact_mod_cast (show r * 2 ≤ 1 * q₂ by omega))
    rw [distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, hr_le⟩), abs_of_nonneg hr_nn]
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    field_simp
  have hright : ∑ r ∈ Finset.Ico (q₂ / 2 + 1) q₂, 1 / (2 * Real.distInt ((r : ℝ) / (q₂ : ℝ))) ≤
      ((q₂ : ℝ) / 2) * ∑ r ∈ Finset.Icc 1 (q₂ / 2), (r : ℝ)⁻¹ := by
    have hrew : ∑ r ∈ Finset.Ico (q₂ / 2 + 1) q₂, 1 / (2 * Real.distInt ((r : ℝ) / (q₂ : ℝ))) =
        ∑ r ∈ Finset.Ico (q₂ / 2 + 1) q₂, ((q₂ : ℝ) / 2) * ((q₂ - r : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [mem_Ico] at hr
      have h1 : (1 : ℝ) / 2 ≤ (r : ℝ) / (q₂ : ℝ) :=
        (div_le_div_iff₀ two_pos hq₂_pos).mpr (by exact_mod_cast (show 1 * q₂ ≤ r * 2 by omega))
      have h2 : (r : ℝ) / (q₂ : ℝ) ≤ 1 := (div_le_one hq₂_pos).mpr (by exact_mod_cast hr.2.le)
      rw [← Real.distInt_sub_one,
        distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩)]
      have hneg : (r : ℝ) / (q₂ : ℝ) - 1 = -(((q₂ - r : ℕ) : ℝ) / (q₂ : ℝ)) := by
        rw [Nat.cast_sub hr.2.le]; field_simp; ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
      have hne : ((q₂ - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₂ - r ≠ 0)
      field_simp
    rw [hrew, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have himg : ∑ r ∈ Finset.Ico (q₂ / 2 + 1) q₂, ((q₂ - r : ℕ) : ℝ)⁻¹ =
        ∑ k ∈ (Finset.Ico (q₂ / 2 + 1) q₂).image (fun r ↦ q₂ - r), (k : ℝ)⁻¹ := by
      rw [Finset.sum_image]
      intro r₁ hr₁ r₂ hr₂ h
      dsimp only at h
      simp only [mem_coe, mem_Ico] at hr₁ hr₂; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro k hk
    rcases mem_image.mp hk with ⟨r, hr, rfl⟩
    rw [mem_Ico] at hr
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hharm : ∑ r ∈ Finset.Icc 1 (q₂ / 2), (r : ℝ)⁻¹ ≤ Real.log (q₂ : ℝ) + 1 := calc
    ∑ r ∈ Finset.Icc 1 (q₂ / 2), (r : ℝ)⁻¹
      ≤ ∑ r ∈ Finset.Icc 1 q₂, (r : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self q₂ 2))
          (fun _ _ _ ↦ by positivity)
    _ = (harmonic q₂ : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ 1 + Real.log (q₂ : ℝ) := harmonic_le_one_add_log q₂
    _ = Real.log (q₂ : ℝ) + 1 := add_comm _ _
  rw [hpart, sum_union hdisj, hleft]
  calc ((q₂ : ℝ) / 2) * ∑ r ∈ Finset.Icc 1 (q₂ / 2), (r : ℝ)⁻¹ +
        ∑ r ∈ Finset.Ico (q₂ / 2 + 1) q₂, 1 / (2 * Real.distInt ((r : ℝ) / (q₂ : ℝ)))
      ≤ ((q₂ : ℝ) / 2) * ∑ r ∈ Finset.Icc 1 (q₂ / 2), (r : ℝ)⁻¹ +
          ((q₂ : ℝ) / 2) * ∑ r ∈ Finset.Icc 1 (q₂ / 2), (r : ℝ)⁻¹ := by gcongr
    _ = (q₂ : ℝ) * ∑ r ∈ Finset.Icc 1 (q₂ / 2), (r : ℝ)⁻¹ := by ring
    _ ≤ (q₂ : ℝ) * (Real.log (q₂ : ℝ) + 1) := mul_le_mul_of_nonneg_left hharm hq₂_pos.le

/-- Geometric-series bound summed over $1 \le k < q_2$ for exponential sums along an arithmetic
progression $t \equiv r \pmod{p^n}$ with $\gcd(q_2, p) = 1$. -/
theorem sum_norm_sum_Icc_filter_modEq_stdExp_le {p n : ℕ} (r : ℤ) {q₂ : ℕ}
    (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₂ p) (X : ℝ) :
    ∑ k ∈ Finset.Ico 1 q₂,
        ‖∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
          stdExp (((k : ℝ) * (t : ℝ)) / (q₂ : ℝ))‖ ≤
      (q₂ : ℝ) * (Real.log (q₂ : ℝ) + 1) := by
  rcases eq_or_lt_of_le hq₂ with rfl | hq₂_gt
  · simp
  have hcop_pow : Nat.Coprime q₂ (p ^ n) := hcop.pow_right n
  have hm_ne0 : p ^ n ≠ 0 := fun h0 ↦ by rw [h0, Nat.coprime_zero_right] at hcop_pow; omega
  have hm_pos : 1 ≤ p ^ n := Nat.pos_of_ne_zero hm_ne0
  set m : ℕ := p ^ n
  set r₀ : ℕ := (r % (m : ℤ)).toNat
  set a : ℕ := modEqStart m r₀
  set b : ℕ := modEqStop m r₀ ⌊X⌋₊
  have hinj : Function.Injective (fun j : ℕ ↦ r₀ + j * m) := fun j₁ j₂ h ↦
    mul_right_cancel₀ hm_ne0 (Nat.add_left_cancel h)
  have hinner : ∀ k ∈ Finset.Ico 1 q₂,
      ‖∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)]),
          stdExp (((k : ℝ) * (t : ℝ)) / (q₂ : ℝ))‖ ≤
        1 / (2 * Real.distInt ((((k * m) % q₂ : ℕ) : ℝ) / (q₂ : ℝ))) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [filter_Icc_modEq_eq_image hm_pos r ⌊X⌋₊, sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hsplit : ∑ j ∈ Finset.Ico a b, stdExp (((k : ℝ) * ((r₀ + j * m : ℕ) : ℝ)) / (q₂ : ℝ)) =
        stdExp (((k : ℝ) * (r₀ : ℝ)) / (q₂ : ℝ)) *
          ∑ j ∈ Finset.Ico a b, stdExp ((j : ℝ) * (((k : ℝ) * (m : ℝ)) / (q₂ : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← stdExp_add]; congr 1; push_cast; ring
    rw [hsplit, norm_mul, norm_stdExp, one_mul]
    have hnot_int : ¬ ∃ z : ℤ, ((k : ℝ) * (m : ℝ)) / (q₂ : ℝ) = z := by
      rintro ⟨z, hz⟩
      have hq₂_ne : (q₂ : ℝ) ≠ 0 := by positivity
      have heqZ : (k : ℤ) * (m : ℤ) = z * (q₂ : ℤ) := by
        exact_mod_cast (div_eq_iff hq₂_ne).mp hz
      have hcopZ : IsCoprime (q₂ : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_pow
      have hdvd_nat : q₂ ∣ k := Int.natCast_dvd_natCast.mp
        (hcopZ.dvd_of_dvd_mul_right ⟨z, by linarith⟩)
      have hle := Nat.le_of_dvd hk.1 hdvd_nat
      omega
    have hbound := norm_sum_Ico_stdExp_le a b hnot_int
    have hdist_eq : |((k : ℝ) * (m : ℝ)) / (q₂ : ℝ) - round (((k : ℝ) * (m : ℝ)) / (q₂ : ℝ))| =
        Real.distInt ((((k * m) % q₂ : ℕ) : ℝ) / (q₂ : ℝ)) := by
      rw [← Real.distInt_def]
      have hq₂_ne : (q₂ : ℝ) ≠ 0 := by positivity
      have hnatR : (k : ℝ) * (m : ℝ) =
          ((k * m / q₂ : ℕ) : ℝ) * (q₂ : ℝ) + (((k * m) % q₂ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod' (k * m) q₂).symm
      have hdiv : ((k : ℝ) * (m : ℝ)) / (q₂ : ℝ) =
          ((((k * m) % q₂ : ℕ) : ℝ) / (q₂ : ℝ)) + (((k * m / q₂ : ℕ) : ℤ) : ℝ) := by
        rw [hnatR, Int.cast_natCast]; field_simp; ring
      rw [hdiv, Real.distInt_add_intCast]
    rwa [hdist_eq] at hbound
  calc ∑ k ∈ Finset.Ico 1 q₂,
        ‖∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)]),
          stdExp (((k : ℝ) * (t : ℝ)) / (q₂ : ℝ))‖
      ≤ ∑ k ∈ Finset.Ico 1 q₂, 1 / (2 * Real.distInt ((((k * m) % q₂ : ℕ) : ℝ) / (q₂ : ℝ))) :=
        Finset.sum_le_sum hinner
    _ = ∑ s ∈ Finset.Ico 1 q₂, 1 / (2 * Real.distInt ((s : ℝ) / (q₂ : ℝ))) := by
        refine Finset.sum_bij (fun k _ ↦ (k * m) % q₂) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro k hk; rw [mem_Ico] at hk ⊢
          refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.mod_lt _ (by omega)⟩
          have := Nat.le_of_dvd hk.1 (hcop_pow.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [mem_Ico] at hk₁ hk₂
          have hmod_eq : ((k₁ * m : ℕ) : ZMod q₂) = ((k₂ * m : ℕ) : ZMod q₂) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq
          have hunit : IsUnit (m : ZMod q₂) := (ZMod.isUnit_iff_coprime m q₂).mpr hcop_pow.symm
          have hk_eq : (k₁ : ZMod q₂) = (k₂ : ZMod q₂) := by
            push_cast at hmod_eq; exact hunit.mul_right_cancel hmod_eq
          have hk_mod := (ZMod.natCast_eq_natCast_iff k₁ k₂ q₂).mp hk_eq
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hk₁.2, Nat.mod_eq_of_lt hk₂.2] at hk_mod
        · intro s hs
          rw [mem_Ico] at hs
          have : NeZero q₂ := ⟨by omega⟩
          have hunit : IsUnit (m : ZMod q₂) := (ZMod.isUnit_iff_coprime m q₂).mpr hcop_pow.symm
          let kZ : ZMod q₂ := (s : ZMod q₂) * ((hunit.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂)
          have hunit_mul : ((hunit.unit⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * (m : ZMod q₂) = 1 := by
            simp
          have hkZ_ne0 : kZ ≠ 0 := fun h0 ↦ by
            have hs0 : (s : ZMod q₂) = 0 := calc
              (s : ZMod q₂) = kZ * (m : ZMod q₂) := by
                dsimp [kZ]; rw [mul_assoc, hunit_mul, mul_one]
              _ = 0 := by rw [h0, zero_mul]
            have := Nat.le_of_dvd hs.1 ((ZMod.natCast_eq_zero_iff s q₂).mp hs0); omega
          have hk_pos : 1 ≤ kZ.val := by
            by_contra h0
            have hval0 : kZ.val = 0 := by omega
            exact hkZ_ne0 (by rw [← ZMod.natCast_zmod_val kZ, hval0, Nat.cast_zero])
          refine ⟨kZ.val, mem_Ico.mpr ⟨hk_pos, ZMod.val_lt kZ⟩, ?_⟩
          have heqZ : ((kZ.val * m : ℕ) : ZMod q₂) = (s : ZMod q₂) := by
            push_cast; rw [ZMod.natCast_zmod_val]; dsimp [kZ]
            rw [mul_assoc, hunit_mul, mul_one]
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hs.2] using
            (ZMod.natCast_eq_natCast_iff (kZ.val * m) s q₂).mp heqZ
    _ ≤ (q₂ : ℝ) * (Real.log (q₂ : ℝ) + 1) := sum_Ico_one_inv_distInt_div_le hq₂_gt

end ExponentialSumBounds

/-! ### Section 3: Squarefree Part & Elementary Exponential-Weight Main-Term Evaluation -/

section SquarefreePartAndMoebiusSum

open ArithmeticFunction
open scoped Moebius

/-- The squarefree part of $q \in \mathbb{N}$, defined as $\prod_{p \mid q,\, 2 \nmid v_p(q)} p$. -/
def squarefreePart (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, if q.factorization p % 2 = 1 then p else 1

/-- The square-part root of $q \in \mathbb{N}$, defined as
$\prod_{p \mid q} p^{\lfloor v_p(q)/2 \rfloor}$. -/
def squarePartRoot (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2)

/-- Definitional unfolding of `Papers.arxiv_2309_04186.squarefreePart`. -/
theorem squarefreePart_def (q : ℕ) :
    squarefreePart q = ∏ p ∈ q.primeFactors, if q.factorization p % 2 = 1 then p else 1 := rfl

/-- Definitional unfolding of `Papers.arxiv_2309_04186.squarePartRoot`. -/
theorem squarePartRoot_def (q : ℕ) :
    squarePartRoot q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p / 2) := rfl

/-- `squarefreePart q` is always positive. -/
theorem squarefreePart_pos (q : ℕ) : 0 < squarefreePart q := by
  rw [squarefreePart_def]
  exact Finset.prod_pos fun p hp ↦ by
    split_ifs <;> [exact (Nat.prime_of_mem_primeFactors hp).pos; exact one_pos]

/-- `squarePartRoot q` is always positive. -/
theorem squarePartRoot_pos (q : ℕ) : 0 < squarePartRoot q := by
  rw [squarePartRoot_def]
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- `squarefreePart q` is squarefree for every $q \in \mathbb{N}$. -/
theorem squarefree_squarefreePart (q : ℕ) : Squarefree (squarefreePart q) := by
  rw [squarefreePart_def, ← Finset.prod_filter]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp ↦ ?_
  · intro p hp r hr hne
    rw [mem_coe, mem_filter] at hp hr
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp.1)
        (Nat.prime_of_mem_primeFactors hr.1)).mpr hne)
  · rw [mem_filter] at hp
    exact (Nat.prime_of_mem_primeFactors hp.1).squarefree

/-- Fundamental decomposition `squarefreePart q * (squarePartRoot q) ^ 2 = q` for $q \ge 1$. -/
theorem squarefreePart_mul_squarePartRoot_sq {q : ℕ} (hq : 1 ≤ q) :
    squarefreePart q * (squarePartRoot q) ^ 2 = q := by
  rw [squarefreePart_def, squarePartRoot_def, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc ∏ p ∈ q.primeFactors,
        (if q.factorization p % 2 = 1 then p else 1) * (p ^ (q.factorization p / 2)) ^ 2
      = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [← pow_mul]
        set k := q.factorization p
        have hdm := Nat.div_add_mod k 2
        rcases Nat.mod_two_eq_zero_or_one k with h | h
        · rw [ite_eq_right (by omega), one_mul]; congr 1; omega
        · rw [ite_eq_left h]; nth_rw 1 [← pow_one p]; rw [← pow_add]; congr 1; omega
    _ = q := (Nat.prod_primeFactors_pow_factorization (by omega)).symm

/-- Uniqueness of the decomposition $q = b c^2$ with $b$ squarefree and $c \ge 1$. -/
theorem eq_squarefreePart_and_squarePartRoot_of_mul_sq {q b c : ℕ} (hq : 1 ≤ q)
    (hb : Squarefree b) (hc : 1 ≤ c) (hbc : b * c ^ 2 = q) :
    b = squarefreePart q ∧ c = squarePartRoot q := by
  have hb0 : b ≠ 0 := hb.ne_zero
  have hc0 : c ≠ 0 := by omega
  have hb' := squarefree_squarefreePart q
  have hbc' := squarefreePart_mul_squarePartRoot_sq hq
  have hfac_eq : ∀ r : ℕ,
      b.factorization r + 2 * c.factorization r =
        (squarefreePart q).factorization r + 2 * (squarePartRoot q).factorization r := fun r ↦ by
    have h1 : q.factorization r = b.factorization r + 2 * c.factorization r := by
      rw [← hbc, Nat.factorization_mul hb0 (pow_ne_zero 2 hc0), Nat.factorization_pow]
      simp [Finsupp.coe_add, Finsupp.coe_smul]
    have h2 : q.factorization r =
        (squarefreePart q).factorization r + 2 * (squarePartRoot q).factorization r := by
      conv_lhs => rw [← hbc']
      rw [Nat.factorization_mul (squarefreePart_pos q).ne'
        (pow_ne_zero 2 (squarePartRoot_pos q).ne'), Nat.factorization_pow]
      simp [Finsupp.coe_add, Finsupp.coe_smul]
    omega
  have hfeq : ∀ r : ℕ, b.factorization r = (squarefreePart q).factorization r ∧
      c.factorization r = (squarePartRoot q).factorization r := fun r ↦ by
    have h1 := hb.natFactorization_le_one r
    have h2 := hb'.natFactorization_le_one r
    have h3 := hfac_eq r
    omega
  exact ⟨Nat.eq_of_factorization_eq hb0 (squarefreePart_pos q).ne' (fun r ↦ (hfeq r).1),
    Nat.eq_of_factorization_eq hc0 (squarePartRoot_pos q).ne' (fun r ↦ (hfeq r).2)⟩

private lemma summable_inv_sq : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) :=
  (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun n ↦ by simp [inv_pow]

private lemma inv_succ_sq_le_sub (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hdiff : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
    push_cast; field_simp; ring
  rw [hdiff, inv_pow]
  refine inv_anti₀ (mul_pos hk_pos hk1_pos) ?_
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  nlinarith

private lemma tsum_inv_sq_le_two :
    ∑' n : ℕ, (if 1 ≤ n then (n : ℝ)⁻¹ ^ 2 else 0) ≤ 2 := by
  have hsum : Summable (fun n : ℕ ↦ if 1 ≤ n then (n : ℝ)⁻¹ ^ 2 else 0) :=
    summable_inv_sq.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  have hIcc : ∑ n ∈ Finset.range N, (if 1 ≤ n then (n : ℝ)⁻¹ ^ 2 else 0) ≤
      ∑ n ∈ Finset.Icc 1 (max N 1), (n : ℝ)⁻¹ ^ 2 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ by
        simp only [mem_filter, mem_range] at hn
        exact mem_Icc.mpr ⟨hn.2, le_max_of_le_left hn.1.le⟩)
      (fun _ _ _ ↦ by positivity)
  have hbound : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ ^ 2 ≤ 2 - (M : ℝ)⁻¹ := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hIcc' : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc', sum_insert (by simp)]
      linarith [inv_succ_sq_le_sub k hk]
  exact hIcc.trans ((hbound (max N 1) (le_max_right N 1)).trans
    (by linarith [show (0 : ℝ) ≤ ((max N 1 : ℕ) : ℝ)⁻¹ by positivity]))

private lemma tsum_inv_sq_shift_le {K : ℕ} (hK : 1 ≤ K) :
    ∑' i : ℕ, ((i + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ (K : ℝ)⁻¹ := by
  have hsum : Summable (fun i : ℕ ↦ ((i + K + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
    have h1 : (fun i : ℕ ↦ ((i + (K + 1) : ℕ) : ℝ)⁻¹ ^ 2) =
        fun i : ℕ ↦ ((i + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by ext i; simp [add_assoc]
    rw [← h1]
    exact summable_inv_sq.comp_injective (add_left_injective (K + 1))
  refine hsum.tsum_le_of_sum_range_le fun M ↦ ?_
  suffices h : ∑ i ∈ Finset.range M, ((i + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤
      (K : ℝ)⁻¹ - ((M + K : ℕ) : ℝ)⁻¹ by
    linarith [show 0 ≤ ((M + K : ℕ) : ℝ)⁻¹ by positivity]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep := inv_succ_sq_le_sub (m + K) (by omega)
    have hcast : ((m + 1 + K : ℕ) : ℝ) = ((m + K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + 1 + K = m + K + 1)
    rw [hcast]
    linarith

private lemma summable_prod_inv_sq :
    Summable (fun x : ℕ × ℕ ↦ (x.1 : ℝ)⁻¹ ^ 2 * (x.2 : ℝ)⁻¹ ^ 2) :=
  summable_inv_sq.mul_of_nonneg summable_inv_sq (fun _ ↦ by positivity) (fun _ ↦ by positivity)

private noncomputable def moebiusPairTerm (p b c : ℕ) : ℝ :=
  if 1 ≤ b ∧ 1 ≤ c ∧ Nat.Coprime (b * c) p then
    (μ b : ℝ) / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2)
  else 0

private lemma summable_moebiusPairTerm (p : ℕ) :
    Summable (fun x : ℕ × ℕ ↦ moebiusPairTerm p x.1 x.2) := by
  refine summable_prod_inv_sq.of_norm_bounded fun ⟨b, c⟩ ↦ ?_
  dsimp [moebiusPairTerm]
  split_ifs with h
  · have hmu : |(μ b : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
    have hbc_nn : (0 : ℝ) ≤ (b : ℝ) ^ 2 * (c : ℝ) ^ 2 := by positivity
    rw [abs_div, abs_of_nonneg hbc_nn]
    calc |(μ b : ℝ)| / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2)
        ≤ 1 / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) := div_le_div_of_nonneg_right hmu hbc_nn
      _ = (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 := by rw [inv_pow, inv_pow]; ring
  · rw [abs_zero]; positivity

/-- Exact double-series identity $\sum_{b, c \ge 1,\, \gcd(bc, p) = 1} \frac{\mu(b)}{b^2 c^2} = 1$.
-/
theorem tsum_moebius_div_sq_mul_sq_eq_one (p : ℕ) :
    ∑' b : ℕ, ∑' c : ℕ,
        (if 1 ≤ b ∧ 1 ≤ c ∧ Nat.Coprime (b * c) p then
          (ArithmeticFunction.moebius b : ℝ) / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2)
        else 0) = 1 := by
  have hgsum := summable_moebiusPairTerm p
  change ∑' b : ℕ, ∑' c : ℕ, moebiusPairTerm p b c = 1
  rw [← hgsum.tsum_prod]
  let e := Equiv.sigmaFiberEquiv (fun x : ℕ × ℕ ↦ x.1 * x.2)
  have hsigma : Summable (fun s : (n : ℕ) × { x : ℕ × ℕ // x.1 * x.2 = n } ↦
      moebiusPairTerm p s.2.1.1 s.2.1.2) :=
    e.summable_iff.mpr hgsum
  rw [← e.tsum_eq (fun x ↦ moebiusPairTerm p x.1 x.2)]
  change (∑' s : (n : ℕ) × { x : ℕ × ℕ // x.1 * x.2 = n },
    moebiusPairTerm p s.2.1.1 s.2.1.2) = 1
  rw [hsigma.tsum_sigma' (fun b ↦ hsigma.sigma_factor b)]
  have hfiber : ∀ n : ℕ,
      (∑' x : { x : ℕ × ℕ // x.1 * x.2 = n }, moebiusPairTerm p x.1.1 x.1.2) =
        if n = 1 then (1 : ℝ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : ∀ x : { x : ℕ × ℕ // x.1 * x.2 = 0 }, moebiusPairTerm p x.1.1 x.1.2 = 0 := by
        rintro ⟨⟨b, c⟩, hbc⟩
        rcases Nat.mul_eq_zero.mp hbc with rfl | rfl <;> simp [moebiusPairTerm]
      simp [h0]
    · let e_ant : { x : ℕ × ℕ // x.1 * x.2 = n } ≃ n.divisorsAntidiagonal :=
        { toFun := fun x ↦ ⟨x.1, Nat.mem_divisorsAntidiagonal.mpr ⟨x.2, hn0⟩⟩
          invFun := fun x ↦ ⟨x.1, (Nat.mem_divisorsAntidiagonal.mp x.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [show (∑' x : { x : ℕ × ℕ // x.1 * x.2 = n }, moebiusPairTerm p x.1.1 x.1.2) =
            ∑' x : n.divisorsAntidiagonal, moebiusPairTerm p x.1.1 x.1.2 from
          e_ant.tsum_eq (fun x : n.divisorsAntidiagonal ↦ moebiusPairTerm p x.1.1 x.1.2),
        tsum_fintype,
        Finset.sum_coe_sort n.divisorsAntidiagonal (fun x ↦ moebiusPairTerm p x.1 x.2)]
      have hterm : ∑ x ∈ n.divisorsAntidiagonal, moebiusPairTerm p x.1 x.2 =
          if Nat.Coprime n p then (∑ b ∈ n.divisors, (μ b : ℝ)) / (n : ℝ) ^ 2 else 0 := by
        by_cases hcop : Nat.Coprime n p
        · rw [ite_eq_left hcop, Finset.sum_div,
            ← Nat.sum_divisorsAntidiagonal (f := fun b c ↦ (μ b : ℝ) / (n : ℝ) ^ 2)]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' := Nat.mem_divisorsAntidiagonal.mp hx
          have hpos := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
          have hcond : 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ Nat.Coprime (x.1 * x.2) p :=
            ⟨Nat.pos_of_ne_zero hpos.1, Nat.pos_of_ne_zero hpos.2, hx'.1.symm ▸ hcop⟩
          dsimp [moebiusPairTerm]
          rw [ite_eq_left hcond]
          have hmulR : (x.1 : ℝ) ^ 2 * (x.2 : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
            have : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by exact_mod_cast hx'.1
            linear_combination ((x.1 : ℝ) * (x.2 : ℝ) + (n : ℝ)) * this
          rw [hmulR]
        · rw [ite_eq_right hcop]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx' := Nat.mem_divisorsAntidiagonal.mp hx
          have hnot : ¬ (1 ≤ x.1 ∧ 1 ≤ x.2 ∧ Nat.Coprime (x.1 * x.2) p) := fun ⟨_, _, hc⟩ ↦
            hcop (hx'.1 ▸ hc)
          simp [moebiusPairTerm, hnot]
      have hsum_mu : ∑ b ∈ n.divisors, (μ b : ℝ) = if n = 1 then 1 else 0 := by
        have hZ : ∑ b ∈ n.divisors, μ b = if n = 1 then 1 else 0 := by
          have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta n
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
          exact h
        exact_mod_cast hZ
      rw [hterm, hsum_mu]
      by_cases hcop : Nat.Coprime n p <;> by_cases hn1 : n = 1
      · simp [hn1]
      · simp [hn1]
      · subst hn1; exact absurd (Nat.coprime_one_left p) hcop
      · simp [hn1]
  simp_rw [hfiber]
  exact tsum_ite_eq 1 (fun _ : ℕ ↦ (1 : ℝ))

private noncomputable def moebiusExpTerm (p : ℕ) (V : ℝ) (q : ℕ) : ℝ :=
  if 1 ≤ q ∧ Nat.Coprime q p then
    (μ (squarefreePart q) : ℝ) / ((squarefreePart q : ℝ) * (q : ℝ)) * Real.exp (-(q : ℝ) / V)
  else 0

private noncomputable def moebiusPairExpTerm (p : ℕ) (V : ℝ) (b c : ℕ) : ℝ :=
  if 1 ≤ b ∧ 1 ≤ c ∧ Nat.Coprime (b * c) p then
    (μ b : ℝ) / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) * Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V)
  else 0

private lemma summable_moebiusPairExpTerm (p : ℕ) {V : ℝ} (hV : 0 < V) :
    Summable (fun x : ℕ × ℕ ↦ moebiusPairExpTerm p V x.1 x.2) := by
  refine summable_prod_inv_sq.of_norm_bounded fun ⟨b, c⟩ ↦ ?_
  dsimp [moebiusPairExpTerm]
  split_ifs with h
  · have hmu : |(μ b : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
    have hbc_nn : (0 : ℝ) ≤ (b : ℝ) ^ 2 * (c : ℝ) ^ 2 := by positivity
    have hexp_pos : 0 < Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V) := Real.exp_pos _
    have hexp_le : Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hV.le)
    rw [abs_mul, abs_div, abs_of_nonneg hbc_nn, abs_of_pos hexp_pos]
    calc |(μ b : ℝ)| / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) * Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V)
        ≤ 1 / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) * 1 := by gcongr
      _ = (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 := by rw [inv_pow, inv_pow]; ring
  · rw [abs_zero]; positivity

private lemma moebiusPairExpTerm_eq_moebiusExpTerm (p : ℕ) (V : ℝ) {b c : ℕ}
    (hb : Squarefree b) (hc : 1 ≤ c) :
    moebiusPairExpTerm p V b c = moebiusExpTerm p V (b * c ^ 2) := by
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb.ne_zero
  have hq1 : 1 ≤ b * c ^ 2 := Nat.mul_pos hb1 (pow_pos hc 2)
  have hcop_iff : Nat.Coprime (b * c) p ↔ Nat.Coprime (b * c ^ 2) p := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by omega)]
  have huniq := eq_squarefreePart_and_squarePartRoot_of_mul_sq hq1 hb hc rfl
  dsimp [moebiusPairExpTerm, moebiusExpTerm]
  simp only [hb1, hc, hq1, true_and, hcop_iff]
  split_ifs with h
  · rw [← huniq.1]; push_cast; ring_nf
  · rfl

private lemma summable_moebiusExpTerm_and_tsum_eq (p : ℕ) {V : ℝ} (hV : 0 < V) :
    Summable (moebiusExpTerm p V) ∧
      ∑' q : ℕ, moebiusExpTerm p V q = ∑' x : ℕ × ℕ, moebiusPairExpTerm p V x.1 x.2 := by
  have hpair_sum := summable_moebiusPairExpTerm p hV
  let S : Set (ℕ × ℕ) := { x | Squarefree x.1 ∧ 1 ≤ x.2 }
  let T : Set ℕ := { q | 1 ≤ q }
  let φ : S → T := fun x ↦ ⟨x.1.1 * x.1.2 ^ 2,
    Nat.mul_pos (Nat.pos_of_ne_zero x.2.1.ne_zero) (pow_pos x.2.2 2)⟩
  let ψ : T → S := fun q ↦ ⟨(squarefreePart q.1, squarePartRoot q.1),
    ⟨squarefree_squarefreePart q.1, squarePartRoot_pos q.1⟩⟩
  let e : S ≃ T :=
    { toFun := φ
      invFun := ψ
      left_inv := fun ⟨⟨b, c⟩, ⟨hb, hc⟩⟩ ↦ by
        apply Subtype.ext
        have hq1 : 1 ≤ b * c ^ 2 := Nat.mul_pos (Nat.pos_of_ne_zero hb.ne_zero) (pow_pos hc 2)
        have h := eq_squarefreePart_and_squarePartRoot_of_mul_sq hq1 hb hc rfl
        exact Prod.ext h.1.symm h.2.symm
      right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (squarefreePart_mul_squarePartRoot_sq hq) }
  have hS_sum : Summable ((fun q : T ↦ moebiusExpTerm p V q.1) ∘ e) :=
    (hpair_sum.subtype (· ∈ S)).congr fun x ↦
      moebiusPairExpTerm_eq_moebiusExpTerm p V x.2.1 x.2.2
  have hT_sum : Summable (fun q : T ↦ moebiusExpTerm p V q.1) :=
    e.summable_iff.mp hS_sum
  have hmain_sum : Summable (moebiusExpTerm p V) := by
    have hind : Summable (T.indicator (moebiusExpTerm p V)) :=
      (summable_subtype_iff_indicator (s := T) (f := moebiusExpTerm p V)).mp hT_sum
    refine hind.congr fun q ↦ ?_
    rcases eq_or_ne q 0 with rfl | hq
    · simp [T, moebiusExpTerm]
    · exact Set.indicator_of_mem (Nat.pos_of_ne_zero hq) _
  have hpair_eq_S : ∑' x : ℕ × ℕ, moebiusPairExpTerm p V x.1 x.2 =
      ∑' x : S, moebiusPairExpTerm p V x.1.1 x.1.2 := by
    rw [← tsum_subtype_eq_of_support_subset]
    rintro ⟨b, c⟩ hne
    simp only [Function.mem_support, ne_eq, moebiusPairExpTerm] at hne
    split_ifs at hne with hcond
    · refine ⟨?_, hcond.2.1⟩
      by_contra hnsq
      exact hne (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq])
    · exact False.elim (hne rfl)
  have hT_eq_main : ∑' q : T, moebiusExpTerm p V q.1 = ∑' q : ℕ, moebiusExpTerm p V q := by
    rw [tsum_subtype_eq_of_support_subset]
    intro q hne
    simp only [Function.mem_support, ne_eq, moebiusExpTerm] at hne
    split_ifs at hne with hcond
    · exact hcond.1
    · exact False.elim (hne rfl)
  have hS_eq_T : ∑' x : S, moebiusPairExpTerm p V x.1.1 x.1.2 =
      ∑' q : T, moebiusExpTerm p V q.1 := by
    rw [← e.tsum_eq (fun q : T ↦ moebiusExpTerm p V q.1)]
    exact tsum_congr fun x ↦ moebiusPairExpTerm_eq_moebiusExpTerm p V x.2.1 x.2.2
  exact ⟨hmain_sum, hT_eq_main.symm.trans (hS_eq_T.symm.trans hpair_eq_S.symm)⟩

/-- Summability of the exponentially weighted Möbius series $\sum_{q \ge 1,\, \gcd(q, p) = 1}
\frac{\mu(\mathrm{sf}(q))}{\mathrm{sf}(q)\,q} e^{-q/V}$ for any $p \in \mathbb{N}$ and $V > 0$. -/
theorem summable_moebius_exp (p : ℕ) {V : ℝ} (hV : 0 < V) :
    Summable (fun q : ℕ ↦
      if 1 ≤ q ∧ Nat.Coprime q p then
        (ArithmeticFunction.moebius (squarefreePart q) : ℝ) /
          ((squarefreePart q : ℝ) * (q : ℝ)) * Real.exp (-(q : ℝ) / V)
      else 0) :=
  (summable_moebiusExpTerm_and_tsum_eq p hV).1

private lemma one_sub_exp_neg_le_rpow_three_fourths {y : ℝ} (hy : 0 ≤ y) :
    1 - Real.exp (-y) ≤ y ^ (3 / 4 : ℝ) := by
  by_cases hy1 : 1 ≤ y
  · exact (by linarith [Real.exp_pos (-y)] : 1 - Real.exp (-y) ≤ 1).trans
      (Real.one_le_rpow hy1 (by norm_num))
  · have h1 : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · norm_num
    · refine h1.trans ?_
      nth_rw 1 [← Real.rpow_one y]
      exact Real.rpow_le_rpow_of_exponent_ge hy_pos (lt_of_not_ge hy1).le (by norm_num)

private lemma rpow_neg_five_fourths_le_tel {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      4 * (((b - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (b : ℝ) ^ (-(1 / 4 : ℝ))) := by
  set u : ℝ := (b : ℝ) ^ (1 / 4 : ℝ)
  set v : ℝ := ((b - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by
    have : 1 ≤ b - 1 := by omega
    positivity
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hb_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hb1_pos _
  have hu4 : u ^ 4 = (b : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; norm_num
  have hv4 : v ^ 4 = ((b - 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb1_pos.le]; norm_num
  have huv_le : v ≤ u :=
    Real.rpow_le_rpow hb1_pos.le (by exact_mod_cast Nat.sub_le b 1) (by norm_num)
  have hdiff4 : u ^ 4 - v ^ 4 = 1 := by
    rw [hu4, hv4, show ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 by exact_mod_cast Nat.cast_sub (by omega)]
    ring
  have hpoly : u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 ≤ 4 * u ^ 3 := by
    have h1 : u ^ 2 * v ≤ u ^ 3 := by nlinarith [pow_pos hu_pos 2]
    have h2 : u * v ^ 2 ≤ u ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left huv_le hv_pos.le]
    have h3 : v ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hv_pos.le huv_le 3
    linarith
  have huv_sub : 1 ≤ (u - v) * (4 * u ^ 3) := calc
    1 = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by rw [← hdiff4]; ring
    _ ≤ (u - v) * (4 * u ^ 3) := mul_le_mul_of_nonneg_left hpoly (sub_nonneg.mpr huv_le)
  have hmain : (u ^ 5)⁻¹ ≤ 4 * (v⁻¹ - u⁻¹) := by
    rw [show 4 * (v⁻¹ - u⁻¹) = 4 * (u - v) / (u * v) by field_simp,
      le_div_iff₀ (mul_pos hu_pos hv_pos)]
    calc (u ^ 5)⁻¹ * (u * v) ≤ (u ^ 5)⁻¹ * (u * u) := by gcongr
      _ = (u ^ 3)⁻¹ := by field_simp
      _ ≤ 4 * (u - v) := by rw [inv_le_iff_one_le_mul₀' (pow_pos hu_pos 3)]; linarith
  have hu5 : (b : ℝ) ^ (-(5 / 4 : ℝ)) = (u ^ 5)⁻¹ := by
    rw [Real.rpow_neg hb_pos.le]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; norm_num
  rw [hu5, Real.rpow_neg hb_pos.le, Real.rpow_neg hb1_pos.le]
  exact hmain

private lemma tsum_rpow_neg_five_fourths_le :
    ∑' b : ℕ, (if 1 ≤ b then (b : ℝ) ^ (-(5 / 4 : ℝ)) else 0) ≤ 5 := by
  have hsum : Summable (fun b : ℕ ↦ if 1 ≤ b then (b : ℝ) ^ (-(5 / 4 : ℝ)) else 0) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).of_nonneg_of_le
      (fun b ↦ by split_ifs <;> positivity)
      (fun b ↦ by split_ifs <;> [rw [Real.rpow_neg (by positivity)]; positivity])
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  have hIcc : ∑ b ∈ Finset.range N, (if 1 ≤ b then (b : ℝ) ^ (-(5 / 4 : ℝ)) else 0) ≤
      ∑ b ∈ Finset.Icc 1 (max N 1), (b : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ by simp only [mem_filter, mem_range] at hb
                     exact mem_Icc.mpr ⟨hb.2, le_max_of_le_left hb.1.le⟩)
      (fun _ _ _ ↦ by positivity)
  have hbound : ∀ M : ℕ, 1 ≤ M → ∑ b ∈ Finset.Icc 1 M, (b : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      5 - 4 * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hIcc' : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext b; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc', sum_insert (by simp)]
      have hstep := rpow_neg_five_fourths_le_tel (b := k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hstep
      linarith
  exact hIcc.trans ((hbound (max N 1) (le_max_right N 1)).trans
    (by linarith [show 0 ≤ 4 * ((max N 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) by positivity]))

private lemma sum_Icc_rpow_neg_half_le (K : ℕ) :
    ∑ c ∈ Finset.Icc 1 K, (c : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (K : ℝ) ^ (1 / 2 : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext c; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) - (k : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.rpow_neg hk1_pos.le, ← Real.sqrt_eq_rpow]
      have hmul : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k) = 1 := by
        calc _ = (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt k) ^ 2 := by ring
          _ = ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
            rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]
          _ = 1 := by push_cast; ring
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        linarith [Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by
          exact_mod_cast Nat.le_succ k)]
      have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k := by positivity
      calc (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹
          = 2 * (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
            have hsq := (Real.sqrt_pos.mpr hk1_pos).ne'; field_simp
        _ ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k)⁻¹ := by gcongr
        _ = 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) := by
            congr 1; exact inv_eq_of_mul_eq_one_right (by linarith)
    linarith

private noncomputable def absExpDiffBound (V : ℝ) (b c : ℕ) : ℝ :=
  if 1 ≤ b ∧ 1 ≤ c then
    (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V))
  else 0

private lemma tail_absExpDiffBound_le {V : ℝ} (hV : 1 ≤ V)
    (hsum : Summable (fun x : ℕ × ℕ ↦ absExpDiffBound V x.2 x.1)) :
    ∑' i : ℕ, (∑' b : ℕ, absExpDiffBound V b (i + (⌊Real.sqrt V⌋₊ + 1))) ≤
      4 * V ^ (-(1 / 2 : ℝ)) := by
  have hV_pos : 0 < V := by linarith
  set K : ℕ := ⌊Real.sqrt V⌋₊
  have hK_pos : 1 ≤ K := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hV)
  have hF_le : ∀ c : ℕ, (∑' b : ℕ, absExpDiffBound V b c) ≤ 2 * (c : ℝ)⁻¹ ^ 2 := by
    intro c
    have hterm_le : ∀ b : ℕ, absExpDiffBound V b c ≤
        (if 1 ≤ b then (b : ℝ)⁻¹ ^ 2 else 0) * (c : ℝ)⁻¹ ^ 2 := fun b ↦ by
      dsimp [absExpDiffBound]
      split_ifs with hbc hb
      · calc (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V))
            ≤ (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 * 1 := by
              gcongr; linarith [Real.exp_pos (-((b : ℝ) * (c : ℝ) ^ 2) / V)]
          _ = (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 := mul_one _
      · exact absurd hbc.1 hb
      · positivity
      · positivity
    have hdom : Summable (fun b : ℕ ↦ (if 1 ≤ b then (b : ℝ)⁻¹ ^ 2 else 0) * (c : ℝ)⁻¹ ^ 2) :=
      (summable_inv_sq.of_nonneg_of_le (fun b ↦ by split_ifs <;> positivity)
        (fun b ↦ by split_ifs <;> [exact le_rfl; positivity])).mul_right _
    calc (∑' b : ℕ, absExpDiffBound V b c)
        ≤ ∑' b : ℕ, (if 1 ≤ b then (b : ℝ)⁻¹ ^ 2 else 0) * (c : ℝ)⁻¹ ^ 2 :=
          (hsum.prod_factor c).tsum_le_tsum hterm_le hdom
      _ = (∑' b : ℕ, if 1 ≤ b then (b : ℝ)⁻¹ ^ 2 else 0) * (c : ℝ)⁻¹ ^ 2 := tsum_mul_right
      _ ≤ 2 * (c : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right tsum_inv_sq_le_two (by positivity)
  have hdom_shift : Summable (fun i : ℕ ↦ 2 * ((i + (K + 1) : ℕ) : ℝ)⁻¹ ^ 2) :=
    (summable_inv_sq.comp_injective (add_left_injective (K + 1))).mul_left 2
  have hK_inv : (K : ℝ)⁻¹ ≤ 2 * V ^ (-(1 / 2 : ℝ)) := by
    have hlt : Real.sqrt V < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
    have hK_le : Real.sqrt V ≤ 2 * (K : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
    rw [Real.rpow_neg hV_pos.le, ← Real.sqrt_eq_rpow]
    calc (K : ℝ)⁻¹ = 2 * (2 * (K : ℝ))⁻¹ := by field_simp
      _ ≤ 2 * (Real.sqrt V)⁻¹ := by gcongr
  calc ∑' i : ℕ, (∑' b : ℕ, absExpDiffBound V b (i + (K + 1)))
      ≤ ∑' i : ℕ, 2 * ((i + (K + 1) : ℕ) : ℝ)⁻¹ ^ 2 :=
        (hsum.prod.comp_injective (add_left_injective (K + 1))).tsum_le_tsum
          (fun i ↦ hF_le (i + (K + 1))) hdom_shift
    _ = 2 * ∑' i : ℕ, ((i + K + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
        rw [tsum_mul_left]; simp [add_assoc]
    _ ≤ 2 * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le hK_pos) zero_le_two
    _ ≤ 2 * (2 * V ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hK_inv zero_le_two
    _ = 4 * V ^ (-(1 / 2 : ℝ)) := by ring

private lemma head_absExpDiffBound_le {V : ℝ} (hV : 1 ≤ V)
    (hsum : Summable (fun x : ℕ × ℕ ↦ absExpDiffBound V x.2 x.1)) :
    ∑ c ∈ Finset.Icc 1 ⌊Real.sqrt V⌋₊, (∑' b : ℕ, absExpDiffBound V b c) ≤
      10 * V ^ (-(1 / 2 : ℝ)) := by
  have hV_pos : 0 < V := by linarith
  set K : ℕ := ⌊Real.sqrt V⌋₊
  have hF_le : ∀ c ∈ Finset.Icc 1 K,
      (∑' b : ℕ, absExpDiffBound V b c) ≤
        5 * V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro c hc
    have hc_pos : (0 : ℝ) < c := by exact_mod_cast (mem_Icc.mp hc).1
    have hterm_le : ∀ b : ℕ, absExpDiffBound V b c ≤
        (if 1 ≤ b then (b : ℝ) ^ (-(5 / 4 : ℝ)) else 0) *
          (V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ))) := fun b ↦ by
      dsimp [absExpDiffBound]
      split_ifs with hbc hb
      · have hb_pos : (0 : ℝ) < b := by exact_mod_cast hbc.1
        have hexp_le := one_sub_exp_neg_le_rpow_three_fourths (by positivity :
          0 ≤ (b : ℝ) * (c : ℝ) ^ 2 / V)
        have hrpow_mul : ((b : ℝ) * (c : ℝ) ^ 2 / V) ^ (3 / 4 : ℝ) =
            (b : ℝ) ^ (3 / 4 : ℝ) * (c : ℝ) ^ (3 / 2 : ℝ) * V ^ (-(3 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hb_pos.le (by positivity), Real.inv_rpow hV_pos.le,
            ← Real.rpow_neg hV_pos.le, ← Real.rpow_natCast (c : ℝ) 2,
            ← Real.rpow_mul hc_pos.le]; norm_num
        have hb_exp : (b : ℝ)⁻¹ ^ 2 * (b : ℝ) ^ (3 / 4 : ℝ) = (b : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast (b : ℝ) 2, ← Real.rpow_neg hb_pos.le,
            ← Real.rpow_add hb_pos]; norm_num
        have hc_exp : (c : ℝ)⁻¹ ^ 2 * (c : ℝ) ^ (3 / 2 : ℝ) = (c : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_neg hc_pos.le,
            ← Real.rpow_add hc_pos]; norm_num
        rw [show -((b : ℝ) * (c : ℝ) ^ 2) / V = -((b : ℝ) * (c : ℝ) ^ 2 / V) by ring]
        calc (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2 / V)))
            ≤ (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 * ((b : ℝ) * (c : ℝ) ^ 2 / V) ^ (3 / 4 : ℝ) := by
              gcongr
          _ = ((b : ℝ)⁻¹ ^ 2 * (b : ℝ) ^ (3 / 4 : ℝ)) *
                (((c : ℝ)⁻¹ ^ 2 * (c : ℝ) ^ (3 / 2 : ℝ)) * V ^ (-(3 / 4 : ℝ))) := by
              rw [hrpow_mul]; ring
          _ = (b : ℝ) ^ (-(5 / 4 : ℝ)) * (V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ))) := by
              rw [hb_exp, hc_exp]; ring
      · exact absurd hbc.1 hb
      · positivity
      · positivity
    have hdom : Summable (fun b : ℕ ↦ (if 1 ≤ b then (b : ℝ) ^ (-(5 / 4 : ℝ)) else 0) *
        (V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ)))) :=
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).of_nonneg_of_le
        (fun b ↦ by split_ifs <;> positivity)
        (fun b ↦ by split_ifs <;> [rw [Real.rpow_neg (by positivity)]; positivity])).mul_right _
    calc (∑' b : ℕ, absExpDiffBound V b c)
        ≤ ∑' b : ℕ, (if 1 ≤ b then (b : ℝ) ^ (-(5 / 4 : ℝ)) else 0) *
            (V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ))) :=
          (hsum.prod_factor c).tsum_le_tsum hterm_le hdom
      _ = (∑' b : ℕ, if 1 ≤ b then (b : ℝ) ^ (-(5 / 4 : ℝ)) else 0) *
            (V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ))) := tsum_mul_right
      _ ≤ 5 * (V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right tsum_rpow_neg_five_fourths_le (by positivity)
      _ = 5 * V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have hK_le : (K : ℝ) ^ (1 / 2 : ℝ) ≤ V ^ (1 / 4 : ℝ) := by
    have hK_rpow : (K : ℝ) ≤ V ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Nat.floor_le (Real.sqrt_nonneg V)
    calc (K : ℝ) ^ (1 / 2 : ℝ) ≤ (V ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg K) hK_rpow (by norm_num)
      _ = V ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hV_pos.le]; norm_num
  have hV_exp : V ^ (-(3 / 4 : ℝ)) * V ^ (1 / 4 : ℝ) = V ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hV_pos]; norm_num
  calc ∑ c ∈ Finset.Icc 1 K, (∑' b : ℕ, absExpDiffBound V b c)
      ≤ ∑ c ∈ Finset.Icc 1 K, 5 * V ^ (-(3 / 4 : ℝ)) * (c : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum hF_le
    _ = 5 * V ^ (-(3 / 4 : ℝ)) * ∑ c ∈ Finset.Icc 1 K, (c : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 5 * V ^ (-(3 / 4 : ℝ)) * (2 * (K : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_half_le K) (by positivity)
    _ ≤ 5 * V ^ (-(3 / 4 : ℝ)) * (2 * V ^ (1 / 4 : ℝ)) := by gcongr
    _ = 10 * V ^ (-(1 / 2 : ℝ)) := by
        rw [show 5 * V ^ (-(3 / 4 : ℝ)) * (2 * V ^ (1 / 4 : ℝ)) =
          10 * (V ^ (-(3 / 4 : ℝ)) * V ^ (1 / 4 : ℝ)) by ring, hV_exp]

/-- Uniform elementary asymptotic evaluation of the exponentially weighted Möbius sum:
there exists an absolute constant $C > 0$ such that for all $p \in \mathbb{N}$ and all $V \ge 1$,
$\left|\sum_{q \ge 1,\, \gcd(q, p) = 1} \frac{\mu(\mathrm{sf}(q))}{\mathrm{sf}(q)\,q} e^{-q/V}
- 1\right| \le C V^{-1/2}$. -/
theorem abs_tsum_moebius_exp_sub_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) (V : ℝ), 1 ≤ V →
      |(∑' q : ℕ,
        if 1 ≤ q ∧ Nat.Coprime q p then
          (ArithmeticFunction.moebius (squarefreePart q) : ℝ) /
            ((squarefreePart q : ℝ) * (q : ℝ)) * Real.exp (-(q : ℝ) / V)
        else 0) - 1| ≤ C * V ^ (-(1 / 2 : ℝ)) := by
  refine ⟨14, by norm_num, fun p V hV ↦ ?_⟩
  have hV_pos : 0 < V := by linarith
  have hexp_sum := summable_moebiusPairExpTerm p hV_pos
  have hmain_eq := (summable_moebiusExpTerm_and_tsum_eq p hV_pos).2
  have hpair_sum := summable_moebiusPairTerm p
  have h1_eq : (1 : ℝ) = ∑' x : ℕ × ℕ, moebiusPairTerm p x.1 x.2 := by
    rw [hpair_sum.tsum_prod]; exact (tsum_moebius_div_sq_mul_sq_eq_one p).symm
  change |∑' q : ℕ, moebiusExpTerm p V q - 1| ≤ 14 * V ^ (-(1 / 2 : ℝ))
  conv_lhs => rw [hmain_eq, h1_eq, ← hexp_sum.tsum_sub hpair_sum]
  have hH_nn : ∀ b c : ℕ, 0 ≤ absExpDiffBound V b c := fun b c ↦ by
    dsimp [absExpDiffBound]; split_ifs
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hV_pos.le)))
    · exact le_rfl
  have hH_le : ∀ b c : ℕ, absExpDiffBound V b c ≤ (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 := fun b c ↦ by
    dsimp [absExpDiffBound]; split_ifs
    · calc (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V))
          ≤ (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 * 1 := by
            gcongr; linarith [Real.exp_pos (-((b : ℝ) * (c : ℝ) ^ 2) / V)]
        _ = (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 := mul_one _
    · positivity
  have hH_sum : Summable (fun x : ℕ × ℕ ↦ absExpDiffBound V x.1 x.2) :=
    summable_prod_inv_sq.of_nonneg_of_le (fun x ↦ hH_nn x.1 x.2) (fun x ↦ hH_le x.1 x.2)
  have hdiff_le : ∀ x : ℕ × ℕ,
      ‖moebiusPairExpTerm p V x.1 x.2 - moebiusPairTerm p x.1 x.2‖ ≤
        absExpDiffBound V x.1 x.2 := by
    rintro ⟨b, c⟩
    dsimp [moebiusPairExpTerm, moebiusPairTerm, absExpDiffBound]
    by_cases hbc : 1 ≤ b ∧ 1 ≤ c
    · by_cases hcop : Nat.Coprime (b * c) p
      · rw [ite_eq_left ⟨hbc.1, hbc.2, hcop⟩, ite_eq_left ⟨hbc.1, hbc.2, hcop⟩, ite_eq_left hbc]
        have hmu : |(μ b : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
        have hbc_nn : (0 : ℝ) ≤ (b : ℝ) ^ 2 * (c : ℝ) ^ 2 := by positivity
        have hsub_eq : (μ b : ℝ) / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) *
              Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V) - (μ b : ℝ) / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) =
            -((μ b : ℝ) / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) *
              (1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V))) := by ring
        have hexp_nn : 0 ≤ 1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V) := sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hV_pos.le))
        rw [hsub_eq, abs_neg, abs_mul, abs_div, abs_of_nonneg hbc_nn,
          abs_of_nonneg hexp_nn]
        calc |(μ b : ℝ)| / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) *
                (1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V))
            ≤ 1 / ((b : ℝ) ^ 2 * (c : ℝ) ^ 2) * (1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V)) := by
              gcongr
          _ = (b : ℝ)⁻¹ ^ 2 * (c : ℝ)⁻¹ ^ 2 * (1 - Real.exp (-((b : ℝ) * (c : ℝ) ^ 2) / V)) := by
              rw [inv_pow, inv_pow]; ring
      · have hnot : ¬ (1 ≤ b ∧ 1 ≤ c ∧ Nat.Coprime (b * c) p) := fun ⟨_, _, hc⟩ ↦ hcop hc
        rw [ite_eq_right hnot, ite_eq_right hnot, sub_self, abs_zero]
        exact hH_nn b c
    · have hnot : ¬ (1 ≤ b ∧ 1 ≤ c ∧ Nat.Coprime (b * c) p) := fun ⟨h1, h2, _⟩ ↦ hbc ⟨h1, h2⟩
      rw [ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hbc, sub_self, abs_zero]
  have hH_symm : Summable (fun x : ℕ × ℕ ↦ absExpDiffBound V x.2 x.1) := hH_sum.prod_symm
  have hF_zero : (∑' b : ℕ, absExpDiffBound V b 0) = 0 := by simp [absExpDiffBound]
  have hsplit : ∑' c : ℕ, (∑' b : ℕ, absExpDiffBound V b c) =
      (∑ c ∈ Finset.Icc 1 ⌊Real.sqrt V⌋₊, ∑' b : ℕ, absExpDiffBound V b c) +
        ∑' i : ℕ, ∑' b : ℕ, absExpDiffBound V b (i + (⌊Real.sqrt V⌋₊ + 1)) := by
    rw [← hH_symm.prod.sum_add_tsum_nat_add (⌊Real.sqrt V⌋₊ + 1)]
    congr 1
    have hrange : Finset.range (⌊Real.sqrt V⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊Real.sqrt V⌋₊) := by
      ext c; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp), hF_zero, zero_add]
  have htsum_bound : |∑' x : ℕ × ℕ, (moebiusPairExpTerm p V x.1 x.2 - moebiusPairTerm p x.1 x.2)| ≤
      ∑' c : ℕ, ∑' b : ℕ, absExpDiffBound V b c := by
    have h1 := (norm_tsum_le_tsum_norm (hexp_sum.sub hpair_sum).norm).trans
      ((hexp_sum.sub hpair_sum).norm.tsum_le_tsum hdiff_le hH_sum)
    have hswap : ∑' x : ℕ × ℕ, absExpDiffBound V x.1 x.2 =
        ∑' c : ℕ, ∑' b : ℕ, absExpDiffBound V b c := by
      rw [hH_sum.tsum_prod]; exact hH_sum.tsum_comm.symm
    simpa [Real.norm_eq_abs, hswap] using h1
  calc |∑' x : ℕ × ℕ, (moebiusPairExpTerm p V x.1 x.2 - moebiusPairTerm p x.1 x.2)|
      ≤ ∑' c : ℕ, ∑' b : ℕ, absExpDiffBound V b c := htsum_bound
    _ = (∑ c ∈ Finset.Icc 1 ⌊Real.sqrt V⌋₊, ∑' b : ℕ, absExpDiffBound V b c) +
          ∑' i : ℕ, ∑' b : ℕ, absExpDiffBound V b (i + (⌊Real.sqrt V⌋₊ + 1)) := hsplit
    _ ≤ 10 * V ^ (-(1 / 2 : ℝ)) + 4 * V ^ (-(1 / 2 : ℝ)) :=
        add_le_add (head_absExpDiffBound_le hV hH_symm) (tail_absExpDiffBound_le hV hH_symm)
    _ = 14 * V ^ (-(1 / 2 : ℝ)) := by ring

end SquarefreePartAndMoebiusSum

/-! ### Section 4: Partial Summation, Arithmetic Progression Counting, and Divisor-Count Growth -/

section PartialSummationAndCounting

/-- Sub-polynomial growth bound for the divisor-counting function: for every $\varepsilon > 0$,
there exists $C > 0$ such that $\tau(n) \le C n^\varepsilon$ for all $n \ge 1$. -/
theorem divisors_card_le_rpow :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  exact ⟨C, hC_pos, fun n _ ↦ hC n⟩

/-- Weighted partial summation on $(A, B]$: if $\bigl|\sum_{3 \le t \le N} f(t) - \alpha N\bigr|
\le E$ for all $2 \le N \le B$, then $\bigl|2 \sum_{t \in (A, B]} t f(t) - \alpha(B^2 - A^2)\bigr|
\le 4 B E + 2 |\alpha| B$. -/
theorem partial_summation_Ioc_weighted {f : ℕ → ℝ} {α E : ℝ}
    {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B)
    (hf : ∀ N : ℕ, 2 ≤ N → N ≤ B → |(∑ t ∈ Finset.Icc 3 N, f t) - α * (N : ℝ)| ≤ E) :
    |(2 * ∑ t ∈ Finset.Ioc A B, (t : ℝ) * f t) - α * ((B : ℝ) ^ 2 - (A : ℝ) ^ 2)| ≤
      4 * (B : ℝ) * E + 2 * |α| * (B : ℝ) := by
  let S : ℕ → ℝ := fun N ↦ ∑ t ∈ Finset.Icc 3 N, f t
  let R : ℕ → ℝ := fun N ↦ S N - α * (N : ℝ)
  have hS_step : ∀ t ∈ Finset.Ioc A B, f t = S t - S (t - 1) := fun t ht ↦ by
    have ht3 : 3 ≤ t := by rw [mem_Ioc] at ht; omega
    have hIcc : Finset.Icc 3 t = insert t (Finset.Icc 3 (t - 1)) := by
      ext u; simp only [mem_Icc, mem_insert]; omega
    dsimp [S]; rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]; ring
  have hSBP : ∀ k : ℕ,
      ∑ t ∈ Finset.Ioc A (A + k), (t : ℝ) * (S t - S (t - 1)) =
        ((A + k : ℕ) : ℝ) * S (A + k) - (A : ℝ) * S A - ∑ t ∈ Finset.Ico A (A + k), S t := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hIoc : Finset.Ioc A (A + (m + 1)) = insert (A + m + 1) (Finset.Ioc A (A + m)) := by
        ext t; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Finset.Ico A (A + (m + 1)) = insert (A + m) (Finset.Ico A (A + m)) := by
        ext t; simp only [mem_Ico, mem_insert]; omega
      rw [hIoc, sum_insert (by simp only [mem_Ioc]; omega),
        show A + m + 1 - 1 = A + m by omega, hIco,
        sum_insert (by simp only [mem_Ico]; omega), ih,
        show A + (m + 1) = A + m + 1 by omega]
      push_cast; ring
  have hIco_id : ∀ k : ℕ, 2 * ∑ t ∈ Finset.Ico A (A + k), (t : ℝ) =
      ((A + k : ℕ) : ℝ) ^ 2 - (A : ℝ) ^ 2 - (((A + k : ℕ) : ℝ) - (A : ℝ)) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hIco : Finset.Ico A (A + (m + 1)) = insert (A + m) (Finset.Ico A (A + m)) := by
        ext t; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, sum_insert (by simp only [mem_Ico]; omega), mul_add, ih]
      push_cast; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
  have hsum_id : ∑ t ∈ Finset.Ioc A (A + k), (t : ℝ) * f t =
      ((A + k : ℕ) : ℝ) * S (A + k) - (A : ℝ) * S A - ∑ t ∈ Finset.Ico A (A + k), S t :=
    (Finset.sum_congr rfl fun t ht ↦ by rw [hS_step t ht]).trans (hSBP k)
  have hS_eq : ∀ N : ℕ, S N = α * (N : ℝ) + R N := fun N ↦ by dsimp [R]; ring
  have hdiff_eq : (2 * ∑ t ∈ Finset.Ioc A (A + k), (t : ℝ) * f t) -
      α * (((A + k : ℕ) : ℝ) ^ 2 - (A : ℝ) ^ 2) =
      α * (((A + k : ℕ) : ℝ) - (A : ℝ)) +
        2 * (((A + k : ℕ) : ℝ) * R (A + k) - (A : ℝ) * R A -
          ∑ t ∈ Finset.Ico A (A + k), R t) := by
    rw [hsum_id]; simp_rw [hS_eq]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -α * (hIco_id k)
  rw [hdiff_eq]
  have hR_Ak : |R (A + k)| ≤ E := hf (A + k) (by omega) le_rfl
  have hR_A : |R A| ≤ E := hf A hA (by omega)
  have hsum_R : |∑ t ∈ Finset.Ico A (A + k), R t| ≤ (k : ℝ) * E := calc
    |∑ t ∈ Finset.Ico A (A + k), R t|
      ≤ ∑ t ∈ Finset.Ico A (A + k), |R t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.Ico A (A + k), E :=
        Finset.sum_le_sum fun N hN ↦ by
          rw [mem_Ico] at hN; exact hf N (by omega) (by omega)
    _ = (k : ℝ) * E := by simp [Nat.card_Ico]
  have hAk_nn : (0 : ℝ) ≤ ((A + k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
  have herr : |((A + k : ℕ) : ℝ) * R (A + k) - (A : ℝ) * R A -
      ∑ t ∈ Finset.Ico A (A + k), R t| ≤ 2 * ((A + k : ℕ) : ℝ) * E := calc
    |((A + k : ℕ) : ℝ) * R (A + k) - (A : ℝ) * R A - ∑ t ∈ Finset.Ico A (A + k), R t|
      ≤ (|((A + k : ℕ) : ℝ) * R (A + k)| + |(A : ℝ) * R A|) + (k : ℝ) * E :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) hsum_R)
    _ = ((A + k : ℕ) : ℝ) * |R (A + k)| + (A : ℝ) * |R A| + (k : ℝ) * E := by
        rw [abs_mul, abs_mul, abs_of_nonneg hAk_nn, abs_of_nonneg hA_nn]
    _ ≤ ((A + k : ℕ) : ℝ) * E + (A : ℝ) * E + (k : ℝ) * E := by gcongr
    _ = 2 * ((A + k : ℕ) : ℝ) * E := by push_cast; ring
  have hdiff_nn : 0 ≤ ((A + k : ℕ) : ℝ) - (A : ℝ) := by
    push_cast; linarith [show (0 : ℝ) ≤ k by positivity]
  have hmain_term : |α * (((A + k : ℕ) : ℝ) - (A : ℝ))| ≤ 2 * |α| * ((A + k : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg hdiff_nn]
    calc |α| * (((A + k : ℕ) : ℝ) - (A : ℝ)) ≤ |α| * (2 * ((A + k : ℕ) : ℝ)) := by
          gcongr; push_cast; linarith
      _ = 2 * |α| * ((A + k : ℕ) : ℝ) := by ring
  calc |α * (((A + k : ℕ) : ℝ) - (A : ℝ)) +
        2 * (((A + k : ℕ) : ℝ) * R (A + k) - (A : ℝ) * R A - ∑ t ∈ Finset.Ico A (A + k), R t)|
      ≤ |α * (((A + k : ℕ) : ℝ) - (A : ℝ))| +
          2 * |((A + k : ℕ) : ℝ) * R (A + k) - (A : ℝ) * R A -
            ∑ t ∈ Finset.Ico A (A + k), R t| := by
        simpa [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using abs_add_le
          (α * (((A + k : ℕ) : ℝ) - (A : ℝ)))
          (2 * (((A + k : ℕ) : ℝ) * R (A + k) - (A : ℝ) * R A - ∑ t ∈ Finset.Ico A (A + k), R t))
    _ ≤ 2 * |α| * ((A + k : ℕ) : ℝ) + 2 * (2 * ((A + k : ℕ) : ℝ) * E) :=
        add_le_add hmain_term (mul_le_mul_of_nonneg_left herr zero_le_two)
    _ = 4 * ((A + k : ℕ) : ℝ) * E + 2 * |α| * ((A + k : ℕ) : ℝ) := by ring

/-- Counting integers in $[3, N]$ congruent to $r \pmod m$: for $m \ge 1$,
$\bigl|\#\{t \in [3, N] : t \equiv r \pmod m\} - N / m\bigr| \le 4$. -/
theorem card_Icc_filter_modEq_sub_div_le {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (N : ℕ) :
    |(((Finset.Icc 3 N).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)])).card : ℝ) -
        (N : ℝ) / (m : ℝ)| ≤ 4 := by
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
  have hm_posR : (0 : ℝ) < m := by positivity
  set r₀ : ℕ := (r % (m : ℤ)).toNat
  have hr₀_eq : (r₀ : ℤ) = r % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r hm_pos.ne')
  have hr₀_lt : r₀ < m := by exact_mod_cast (hr₀_eq ▸ Int.emod_lt_of_pos r hm_pos)
  set a : ℕ := modEqStart m r₀
  set b : ℕ := modEqStop m r₀ N
  have hinj : Function.Injective (fun j : ℕ ↦ r₀ + j * m) := fun j₁ j₂ h ↦
    mul_right_cancel₀ (by omega : m ≠ 0) (Nat.add_left_cancel h)
  have hcard : ((Finset.Icc 3 N).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)])).card =
      b - a := by
    rw [filter_Icc_modEq_eq_image hm r N, card_image_of_injective _ hinj, Nat.card_Ico]
  rw [hcard]
  have ha_le : a ≤ 3 := by
    dsimp [a, modEqStart]; split_ifs with hr3
    · have := Nat.div_le_self (3 - r₀ - 1) m; omega
    · omega
  by_cases hNr : N < r₀
  · have hb0 : b = 0 := by dsimp [b, modEqStop]; rw [ite_eq_left hNr]
    rw [hb0, Nat.zero_sub, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hm_posR.le)]
    have hdiv : (N : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hm_posR).mpr (by exact_mod_cast (hNr.trans hr₀_lt).le)
    linarith
  · have hNr' : r₀ ≤ N := not_lt.mp hNr
    have hb_eq : b = (N - r₀) / m + 1 := by dsimp [b, modEqStop]; rw [ite_eq_right hNr]
    have hmul_le : ((N - r₀) / m) * m ≤ N - r₀ := Nat.div_mul_le_self _ m
    have hlt_mul : N - r₀ < ((N - r₀) / m + 1) * m := by
      have := Nat.div_add_mod' (N - r₀) m; have := Nat.mod_lt (N - r₀) hm
      rw [add_mul, one_mul]; omega
    have hb_hi : (b : ℝ) ≤ (N : ℝ) / (m : ℝ) + 1 := by
      rw [hb_eq]
      have hdiv : (((N - r₀) / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        (le_div_iff₀ hm_posR).mpr (by exact_mod_cast hmul_le.trans (Nat.sub_le N r₀))
      push_cast; linarith
    have hb_lo : (N : ℝ) / (m : ℝ) - 1 < (b : ℝ) := by
      rw [hb_eq]
      have hlt' : N < ((N - r₀) / m + 1 + 1) * m := by
        calc N = (N - r₀) + r₀ := (Nat.sub_add_cancel hNr').symm
          _ < ((N - r₀) / m + 1) * m + m := Nat.add_lt_add hlt_mul hr₀_lt
          _ = ((N - r₀) / m + 1 + 1) * m := by ring
      have hdiv : (N : ℝ) / (m : ℝ) < (((N - r₀) / m + 1 : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hm_posR).mpr (by exact_mod_cast hlt')
      linarith
    by_cases hab : a ≤ b
    · rw [Nat.cast_sub hab, abs_le]
      have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have ha_leR : (a : ℝ) ≤ 3 := by exact_mod_cast ha_le
      exact ⟨by linarith, by linarith⟩
    · have hba : b < a := not_le.mp hab
      rw [Nat.sub_eq_zero_of_le hba.le, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hm_posR.le)]
      have hb_lt3 : (b : ℝ) < 3 := by exact_mod_cast hba.trans_le ha_le
      linarith

end PartialSummationAndCounting

end Papers.arxiv_2309_04186
