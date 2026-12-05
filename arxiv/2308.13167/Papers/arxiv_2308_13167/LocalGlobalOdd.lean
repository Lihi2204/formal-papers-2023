module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Almost No Finite Subset of
   Integers Contains a $q^{th}$ Power Modulo Almost Every Prime", arXiv:2308.13167,
   https://arxiv.org/abs/2308.13167, DOI: https://doi.org/10.7169/facm/2122. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13167.LocalGlobal

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Odd-Prime Local-Global Criteria and Hyperplane Coverings

Odd-prime local-global characterizations for finite sets of integers containing a $q$-th power
modulo almost every (and every) prime, from Section 2.1.1 of Bhawesh Mishra, *"Almost No Finite
Subset of Integers Contains a $q^{th}$ Power Modulo Almost Every Prime"* (`arXiv:2308.13167v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_13167.exists_disjoint_sum_eq_card_not_modEq_of_forall_dot_eq_zero`:
  Fourier-analytic covering-to-signed-dependence theorem over $\mathbb{F}_q$ for any odd prime $q$.
- `containsQthPowerModAlmostAllPrimes_iff_isHyperplaneCovering`,
  `containsQthPowerModAlmostAllPrimes_iff_forall_weights_exists_ratioPow`,
  `containsQthPowerModAlmostAllPrimes_iff_forall_weights_ratioPow`,
  `containsQthPowerModAlmostAllPrimes_iff_forall_prime`: Proposition 2.2 (`(1) ↔ (2) ↔ (3)`) and
  equivalence with all-prime solvability.
- `exists_disjoint_ratioPow_of_containsQthPowerModAlmostAllPrimes`: disjoint subset ratio condition
  at unit weights $c \equiv 1$ used in Section 4.

## Source correspondence (`arXiv:2308.13167v1`, `Mishra_Density.tex`)

- Section 2.1.1, Proposition 2.2 (`\label{FFAresult}`, lines 173–184):
  `containsQthPowerModAlmostAllPrimes_iff_isHyperplaneCovering`,
  `containsQthPowerModAlmostAllPrimes_iff_forall_weights_exists_ratioPow`,
  `containsQthPowerModAlmostAllPrimes_iff_forall_weights_ratioPow`,
  `containsQthPowerModAlmostAllPrimes_iff_forall_prime`, and
  `exists_disjoint_ratioPow_of_containsQthPowerModAlmostAllPrimes`.

## Formalization Notes

- Section 2.1.1, Proposition 2.2(2) (line 178): the source introduces $(c_j)_{j=1}^\ell \in
  \mathbb{Z}^\ell$ but omits $c_j$ inside the product $\prod_{j \in A} b_j = g^q \prod_{j \in B}
  b_j$ and states $g \in \mathbb{Z} \setminus \{0\}$ rather than $g \in \mathbb{Q}^\times$
  (`\cite[Theorem 10.2]{Sk}`). Here
  `containsQthPowerModAlmostAllPrimes_iff_forall_weights_exists_ratioPow` and
  `containsQthPowerModAlmostAllPrimes_iff_forall_weights_ratioPow` prove the sharp weighted
  equivalence over $\mathbb{Q}^\times$; the counterexamples demonstrating both repairs live in
  `Papers/arxiv_2308_13167/HyperplaneObstruction.lean` and are documented in
  `README.md#formalization-notes`.
-/

public section

open scoped NumberField Polynomial
open Filter IsDedekindDomain

namespace Papers.arxiv_2308_13167

/-! ### 1. Fourier covering-to-signed-dependence theorem over `𝔽_q` -/

private theorem zmod_sum_character_eq_ite {q r : ℕ} [Fact q.Prime] (ω : ℂ)
    (hω : IsPrimitiveRoot ω q) (v : Fin r → ZMod q) :
    (∑ x : Fin r → ZMod q, ω ^ (∑ i : Fin r, v i * x i).val) =
      if v = 0 then ((q : ℂ) ^ r) else 0 := by
  have hωq : ω ^ q = 1 := hω.pow_eq_one
  have hpow_add : ∀ a b : ZMod q, ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := fun a b ↦ by
    have hmod : (a + b).val = (a.val + b.val) % q := ZMod.val_add a b
    conv_rhs => rw [← pow_add]
    conv_lhs => rw [hmod]
    conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) q, pow_add, pow_mul, hωq, one_pow, mul_one]
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    let e : (Fin r → ZMod q) ≃ (Fin r → ZMod q) := Equiv.addRight (Pi.single i₀ (1 : ZMod q))
    have hshift :
        (∑ x : Fin r → ZMod q, ω ^ (∑ i : Fin r, v i * x i).val) =
          ω ^ (v i₀).val * ∑ x : Fin r → ZMod q, ω ^ (∑ i : Fin r, v i * x i).val := by
      calc (∑ x : Fin r → ZMod q, ω ^ (∑ i : Fin r, v i * x i).val)
          = ∑ x : Fin r → ZMod q, ω ^ (∑ i : Fin r, v i * (e x) i).val :=
              (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
        _ = ∑ x : Fin r → ZMod q, ω ^ (v i₀).val * ω ^ (∑ i : Fin r, v i * x i).val := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hdot : (∑ i : Fin r, v i * (e x) i) = v i₀ + ∑ i : Fin r, v i * x i := by
                have hexp : ∀ i : Fin r, v i * (e x) i =
                    v i * x i + (if i = i₀ then v i₀ else 0) := fun i ↦ by
                  change v i * (x i + Pi.single (M := fun _ : Fin r ↦ ZMod q) i₀ 1 i) = _
                  by_cases hi : i = i₀
                  · subst hi; simp [mul_add]
                  · simp [hi]
                simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                  ite_true, add_comm]
              rw [hdot, hpow_add]
        _ = ω ^ (v i₀).val * ∑ x : Fin r → ZMod q, ω ^ (∑ i : Fin r, v i * x i).val :=
              (Finset.mul_sum _ _ _).symm
    have hne1 : ω ^ (v i₀).val ≠ 1 := by
      intro heq1
      have hdvd := hω.pow_eq_one_iff_dvd (v i₀).val |>.mp heq1
      have hpos : 0 < (v i₀).val := Nat.pos_of_ne_zero fun h0 ↦
        hi₀ ((ZMod.val_eq_zero _).mp h0)
      exact Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt _) hdvd
    exact eq_zero_of_mul_eq_self_left hne1 hshift.symm

private theorem fourier_cos_kernel_nonneg {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) (y : ZMod q) :
    0 ≤ 1 + Real.cos (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (y.val : ℝ) / q) /
      Real.cos (Real.pi / q) ∧
      (y = 0 → 0 < 1 + Real.cos (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (y.val : ℝ) / q) /
        Real.cos (Real.pi / q)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by
    rcases hq_odd with ⟨m, rfl⟩
    have := hq.two_le
    omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hcos_pos : 0 < Real.cos (Real.pi / q) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hqR], by
      rw [div_lt_div_iff_of_pos_left Real.pi_pos hqR two_pos]
      exact_mod_cast (by omega : 2 < q)⟩
  have h2m : 2 * ((q - 1) / 2) = q - 1 := by
    rcases hq_odd with ⟨m, rfl⟩
    omega
  have hangle : 2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (y.val : ℝ) / q =
      (y.val : ℝ) * Real.pi - (y.val : ℝ) * Real.pi / q := by
    have h2mR : (2 : ℝ) * (((q - 1) / 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : (2 * ((q - 1) / 2) : ℕ) = q - 1 := h2m
      have hcast : ((2 * ((q - 1) / 2) : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hq.pos, Nat.cast_one] at hcast
      linarith
    calc 2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (y.val : ℝ) / q
        = (2 * (((q - 1) / 2 : ℕ) : ℝ)) * (Real.pi * (y.val : ℝ) / q) := by ring
      _ = ((q : ℝ) - 1) * (Real.pi * (y.val : ℝ) / q) := by rw [h2mR]
      _ = (y.val : ℝ) * Real.pi - (y.val : ℝ) * Real.pi / q := by field_simp
  rw [hangle, Real.cos_nat_mul_pi_sub]
  have hy_lt : y.val < q := ZMod.val_lt y
  refine ⟨?_, fun hy0 ↦ ?_⟩
  · rcases Nat.even_or_odd y.val with ⟨k, hk⟩ | hodd
    · have hev : (-1 : ℝ) ^ y.val = 1 := Even.neg_one_pow ⟨k, hk⟩
      rw [hev, one_mul]
      have hge : -Real.cos (Real.pi / q) ≤ Real.cos ((y.val : ℝ) * Real.pi / q) := by
        rw [← Real.cos_pi_sub]
        refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
        · refine ⟨by positivity, ?_⟩
          have h1 : (y.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast hy_lt.le
          exact (div_le_iff₀ hqR).mpr (by nlinarith [Real.pi_pos, h1])
        · refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (div_pos Real.pi_pos hqR).le⟩
          exact div_le_self Real.pi_pos.le (by exact_mod_cast hq.one_lt.le : (1 : ℝ) ≤ q)
        · have hy_le : y.val ≤ q - 1 := Nat.le_pred_of_lt hy_lt
          have hy_leR : (y.val : ℝ) ≤ (q : ℝ) - 1 := by
            have hcast : (y.val : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hy_le
            rwa [Nat.cast_sub hq.pos, Nat.cast_one] at hcast
          calc (y.val : ℝ) * Real.pi / q
              ≤ ((q : ℝ) - 1) * Real.pi / q :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hy_leR Real.pi_pos.le) hqR.le
            _ = Real.pi - Real.pi / q := by field_simp
      have hdiv_ge : -1 ≤ Real.cos ((y.val : ℝ) * Real.pi / q) / Real.cos (Real.pi / q) :=
        (le_div_iff₀ hcos_pos).mpr (by linarith [hge])
      linarith
    · have h1y : 1 ≤ y.val := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hodd; exact Nat.not_odd_zero hodd
      have hodd' : (-1 : ℝ) ^ y.val = -1 := hodd.neg_one_pow
      rw [hodd', neg_one_mul]
      have hle : Real.cos ((y.val : ℝ) * Real.pi / q) ≤ Real.cos (Real.pi / q) := by
        refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
        · exact ⟨(div_pos Real.pi_pos hqR).le,
            div_le_self Real.pi_pos.le (by exact_mod_cast hq.one_lt.le : (1 : ℝ) ≤ q)⟩
        · refine ⟨by positivity, ?_⟩
          have hy_le : (y.val : ℝ) ≤ q := by exact_mod_cast hy_lt.le
          exact (div_le_iff₀ hqR).mpr (by nlinarith [Real.pi_pos, hy_le])
        · refine div_le_div_of_nonneg_right ?_ hqR.le
          have h1yR : (1 : ℝ) ≤ y.val := by exact_mod_cast h1y
          nlinarith [Real.pi_pos, h1yR]
      have hdiv_le : Real.cos ((y.val : ℝ) * Real.pi / q) / Real.cos (Real.pi / q) ≤ 1 :=
        (div_le_one hcos_pos).mpr hle
      have hneg_div : -Real.cos ((y.val : ℝ) * Real.pi / q) / Real.cos (Real.pi / q) =
          -(Real.cos ((y.val : ℝ) * Real.pi / q) / Real.cos (Real.pi / q)) := neg_div _ _
      linarith [hdiv_le, hneg_div]
  · subst hy0
    simp only [ZMod.val_zero, CharP.cast_eq_zero, pow_zero, one_mul, zero_mul, zero_div,
      Real.cos_zero]
    positivity

/-- **Fourier zero-sum theorem for linear hyperplane coverings over `𝔽_q`.** For any odd prime
`q` and finite family of vectors `v : ι → Fin r → ZMod q` whose orthogonal hyperplanes cover
`Fin r → ZMod q`, there exist disjoint subsets `A₁, A₂ : Finset ι` with
`|A₁| ≢ |A₂| [MOD q]` and `∑ j ∈ A₁, v j = ∑ j ∈ A₂, v j`. -/
theorem exists_disjoint_sum_eq_card_not_modEq_of_forall_dot_eq_zero {q r : ℕ} (hq : q.Prime)
    (hq_odd : Odd q) {ι : Type*} [Finite ι] (v : ι → Fin r → ZMod q)
    (hcov : ∀ x : Fin r → ZMod q, ∃ j : ι, ∑ i : Fin r, v j i * x i = 0) :
    ∃ A₁ A₂ : Finset ι, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
      ∑ j ∈ A₁, v j = ∑ j ∈ A₂, v j := by
  classical
  cases nonempty_fintype ι
  have : Fact q.Prime := ⟨hq⟩
  by_contra hno
  push Not at hno
  have hzero_sum : ∀ ε : ι → Fin 3,
      (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) • v j) = 0 →
        (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q)) = 0 := by
    intro ε hvec
    let A₁ : Finset ι := Finset.univ.filter fun j ↦ ε j = 2
    let A₂ : Finset ι := Finset.univ.filter fun j ↦ ε j = 0
    have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      omega
    have hterm : ∀ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) =
        (if j ∈ A₁ then (1 : ZMod q) else 0) - (if j ∈ A₂ then (1 : ZMod q) else 0) := fun j ↦ by
      simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and]
      match ε j with
      | ⟨0, _⟩ => norm_num
      | ⟨1, _⟩ => norm_num
      | ⟨2, _⟩ => norm_num
      | ⟨n + 3, h⟩ => omega
    have hsum_v : ∑ j ∈ A₁, v j = ∑ j ∈ A₂, v j := by
      ext i
      have hi := congrFun hvec i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have hrewrite : (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) =
          (∑ j ∈ A₁, v j i) - (∑ j ∈ A₂, v j i) := by
        simp_rw [hterm, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · simp [Finset.sum_ite, A₁]
        · simp [Finset.sum_ite, A₂]
      rw [hrewrite, sub_eq_zero] at hi
      simpa [Finset.sum_apply] using hi
    have hmod : A₁.card ≡ A₂.card [MOD q] := by
      by_contra hnc
      exact hno A₁ A₂ hdisj hnc hsum_v
    have hcard_eq : (A₁.card : ZMod q) = (A₂.card : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ q).mpr hmod
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcard_eq, sub_self]
  let m : ℕ := (q - 1) / 2
  have hm_pos : 0 < m := by
    have : 3 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; have := hq.two_le; omega
    omega
  have hm_lt : m < q := by omega
  let θ : ℝ := 2 * Real.pi * (m : ℝ) / q
  let ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hω : IsPrimitiveRoot ω q := by
    have hcop : Nat.Coprime m q := by
      refine Nat.Coprime.symm (hq.coprime_iff_not_dvd.mpr ?_)
      exact Nat.not_dvd_of_pos_of_lt hm_pos hm_lt
    have hroot := Complex.isPrimitiveRoot_exp q hq.ne_zero
    have hpow : (Complex.exp (2 * Real.pi * Complex.I / q)) ^ m = ω := by
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
      ring
    rw [← hpow]
    exact hroot.pow_of_coprime m hcop
  have hωq : ω ^ q = 1 := hω.pow_eq_one
  have hω_pow_zmod : ∀ (a : ZMod q), ω ^ a.val * (ω ^ (-a).val) = 1 := fun a ↦ by
    rw [← pow_add]
    have hdvd : q ∣ a.val + (-a).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp
    rcases hdvd with ⟨k, hk⟩
    rw [hk, pow_mul, hωq, one_pow]
  have hω_inv_zmod : ∀ (a : ZMod q), ω ^ (-a).val = (ω ^ a.val)⁻¹ := fun a ↦
    (inv_eq_of_mul_eq_one_right (hω_pow_zmod a)).symm
  have hω_cos : ∀ (y : ZMod q), ω ^ y.val + ω ^ (-y).val =
      (2 * Real.cos (θ * (y.val : ℝ)) : ℂ) := fun y ↦ by
    rw [hω_inv_zmod y]
    have hpow : ω ^ y.val = Complex.exp (((θ * (y.val : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    have hpow_inv : (ω ^ y.val)⁻¹ = Complex.exp (-(((θ * (y.val : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      rw [hpow, Complex.exp_neg]
    have hz : -(((θ * (y.val : ℝ) : ℝ) : ℂ) * Complex.I) =
        (-((θ * (y.val : ℝ) : ℝ) : ℂ)) * Complex.I := (neg_mul _ _).symm
    rw [hpow_inv, hpow, hz, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have hcos_pos : 0 < Real.cos (Real.pi / q) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (Nat.cast_pos.mpr hq.pos)], by
        have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
        rw [div_lt_div_iff_of_pos_left Real.pi_pos hqR two_pos]
        rcases hq_odd with ⟨k, rfl⟩
        have := hq.two_le
        exact_mod_cast (by omega : 2 < 2 * k + 1)⟩
  let a : ℝ := 1 / (2 * Real.cos (Real.pi / q))
  have ha_pos : 0 < a := by positivity
  have ha_eq : (1 : ℂ) + (a : ℂ) * (ω ^ (1 : ZMod q).val + ω ^ (-(1 : ZMod q)).val) = 0 := by
    have h1val : ((1 : ZMod q).val : ℝ) = 1 := by
      rw [ZMod.val_one'' hq.ne_one, Nat.cast_one]
    have h2m : 2 * m = q - 1 := by
      rcases hq_odd with ⟨k, rfl⟩
      dsimp only [m]
      omega
    have hθ_eq : θ = Real.pi - Real.pi / q := by
      have h2mR : (2 : ℝ) * (m : ℝ) = (q : ℝ) - 1 := by
        have hcast : ((2 * m : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hq.pos, Nat.cast_one] at hcast
        linarith
      dsimp only [θ]
      calc 2 * Real.pi * (m : ℝ) / q
          = (2 * (m : ℝ)) * (Real.pi / q) := by ring
        _ = ((q : ℝ) - 1) * (Real.pi / q) := by rw [h2mR]
        _ = Real.pi - Real.pi / q := by field_simp [Nat.cast_ne_zero.mpr hq.ne_zero]
    rw [hω_cos (1 : ZMod q), h1val, mul_one, hθ_eq, Real.cos_pi_sub]
    have hreal : (1 : ℝ) + a * (2 * -Real.cos (Real.pi / q)) = 0 := by
      have hcos_ne : Real.cos (Real.pi / q) ≠ 0 := hcos_pos.ne'
      dsimp only [a]
      field_simp
      ring
    exact_mod_cast hreal
  let wC : Fin 3 → ℂ := fun e ↦ match e with
    | 0 => (a : ℂ)
    | 1 => 1
    | 2 => (a : ℂ)
  let cF : Fin 3 → ℂ := fun e ↦ match e with
    | 0 => (a : ℂ) * ω ^ (-(1 : ZMod q)).val
    | 1 => 1
    | 2 => (a : ℂ) * ω ^ (1 : ZMod q).val
  have hω_sum_eq : ∀ (x : Fin r → ZMod q),
      (∏ j : ι, ∑ e : Fin 3,
        cF e * ω ^ ((((e : ℤ) - 1 : ℤ) : ZMod q) * (∑ i : Fin r, v j i * x i)).val) = 0 := by
    intro x
    obtain ⟨j₀, hj₀⟩ := hcov x
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp only [hj₀, mul_zero, ZMod.val_zero, pow_zero, mul_one]
    have hsum : (∑ e : Fin 3, cF e) =
        (1 : ℂ) + (a : ℂ) * (ω ^ (1 : ZMod q).val + ω ^ (-(1 : ZMod q)).val) := by
      simp only [Fin.sum_univ_three, cF]
      ring
    rw [hsum, ha_eq]
  have hexpand_F :
      (∑ x : Fin r → ZMod q, ∏ j : ι, ∑ e : Fin 3,
        cF e * ω ^ ((((e : ℤ) - 1 : ℤ) : ZMod q) * (∑ i : Fin r, v j i * x i)).val) =
        (q : ℂ) ^ r * ∑ ε : ι → Fin 3,
          (if (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) • v j) = 0 then
            (∏ j : ι, wC (ε j)) * ω ^ (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q)).val else 0) := by
    have hterm : ∀ x : Fin r → ZMod q,
        (∏ j : ι, ∑ e : Fin 3,
          cF e * ω ^ ((((e : ℤ) - 1 : ℤ) : ZMod q) * (∑ i : Fin r, v j i * x i)).val) =
          ∑ ε : ι → Fin 3, (∏ j : ι, cF (ε j)) *
            ω ^ (∑ i : Fin r, (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) * x i).val := by
      intro x
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have hdot : ∀ j : ι,
          ((((ε j : ℤ) - 1 : ℤ) : ZMod q) * ∑ i : Fin r, v j i * x i) =
            ∑ i : Fin r, ((((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) * x i := fun j ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hpow_sum : ∀ (s : Finset ι) (f : ι → ZMod q),
          (∏ j ∈ s, ω ^ (f j).val) = ω ^ (∑ j ∈ s, f j).val := fun s f ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← pow_add]
          have hmod : (f a + ∑ j ∈ s, f j).val = ((f a).val + (∑ j ∈ s, f j).val) % q :=
            ZMod.val_add _ _
          conv_rhs => rw [hmod]
          conv_lhs =>
            rw [← Nat.mod_add_div ((f a).val + (∑ j ∈ s, f j).val) q, pow_add, pow_mul,
              hωq, one_pow, mul_one]
      calc (∏ j : ι, cF (ε j) *
              ω ^ ((((ε j : ℤ) - 1 : ℤ) : ZMod q) * ∑ i : Fin r, v j i * x i).val)
          = (∏ j : ι, cF (ε j)) *
              (∏ j : ι, ω ^ ((((ε j : ℤ) - 1 : ℤ) : ZMod q) * ∑ i : Fin r, v j i * x i).val) :=
              Finset.prod_mul_distrib
        _ = (∏ j : ι, cF (ε j)) *
              ω ^ (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * ∑ i : Fin r, v j i * x i).val := by
              rw [hpow_sum]
        _ = (∏ j : ι, cF (ε j)) *
              ω ^ (∑ i : Fin r, (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) * x i).val := by
              congr 1
              apply congrArg (fun z : ZMod q ↦ ω ^ z.val)
              simp_rw [hdot]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [← Finset.mul_sum, zmod_sum_character_eq_ite ω hω]
    have hvec_eq : (fun i ↦ ∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) =
        ∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) • v j := by
      ext i; simp [Finset.sum_apply]
    rw [hvec_eq]
    split_ifs with hvec
    · have hprod_cF : (∏ j : ι, cF (ε j)) =
          (∏ j : ι, wC (ε j)) * ω ^ (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q)).val := by
        have hstep : ∀ j : ι, cF (ε j) =
            wC (ε j) * ω ^ ((((ε j : ℤ) - 1 : ℤ) : ZMod q)).val := fun j ↦ by
          match ε j with
          | ⟨0, _⟩ => simp [cF, wC]
          | ⟨1, _⟩ => simp [cF, wC]
          | ⟨2, _⟩ => simp [cF, wC]
          | ⟨n + 3, h⟩ => omega
        simp_rw [hstep, Finset.prod_mul_distrib]
        congr 1
        have hpow_sum : ∀ (s : Finset ι) (f : ι → ZMod q),
            (∏ j ∈ s, ω ^ (f j).val) = ω ^ (∑ j ∈ s, f j).val := fun s f ↦ by
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← pow_add]
            have hmod : (f a + ∑ j ∈ s, f j).val = ((f a).val + (∑ j ∈ s, f j).val) % q :=
              ZMod.val_add _ _
            conv_rhs => rw [hmod]
            conv_lhs =>
              rw [← Nat.mod_add_div ((f a).val + (∑ j ∈ s, f j).val) q, pow_add, pow_mul,
                hωq, one_pow, mul_one]
        exact hpow_sum Finset.univ _
      rw [hprod_cF]
      ring
    · simp
  have hexpand_G :
      (∑ x : Fin r → ZMod q, ∏ j : ι, ∑ e : Fin 3,
        wC e * ω ^ ((((e : ℤ) - 1 : ℤ) : ZMod q) * (∑ i : Fin r, v j i * x i)).val) =
        (q : ℂ) ^ r * ∑ ε : ι → Fin 3,
          (if (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) • v j) = 0 then
            (∏ j : ι, wC (ε j)) else 0) := by
    have hterm : ∀ x : Fin r → ZMod q,
        (∏ j : ι, ∑ e : Fin 3,
          wC e * ω ^ ((((e : ℤ) - 1 : ℤ) : ZMod q) * (∑ i : Fin r, v j i * x i)).val) =
          ∑ ε : ι → Fin 3, (∏ j : ι, wC (ε j)) *
            ω ^ (∑ i : Fin r, (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) * x i).val := by
      intro x
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have hdot : ∀ j : ι,
          ((((ε j : ℤ) - 1 : ℤ) : ZMod q) * ∑ i : Fin r, v j i * x i) =
            ∑ i : Fin r, ((((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) * x i := fun j ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hpow_sum : ∀ (s : Finset ι) (f : ι → ZMod q),
          (∏ j ∈ s, ω ^ (f j).val) = ω ^ (∑ j ∈ s, f j).val := fun s f ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← pow_add]
          have hmod : (f a + ∑ j ∈ s, f j).val = ((f a).val + (∑ j ∈ s, f j).val) % q :=
            ZMod.val_add _ _
          conv_rhs => rw [hmod]
          conv_lhs =>
            rw [← Nat.mod_add_div ((f a).val + (∑ j ∈ s, f j).val) q, pow_add, pow_mul,
              hωq, one_pow, mul_one]
      calc (∏ j : ι, wC (ε j) *
              ω ^ ((((ε j : ℤ) - 1 : ℤ) : ZMod q) * ∑ i : Fin r, v j i * x i).val)
          = (∏ j : ι, wC (ε j)) *
              (∏ j : ι, ω ^ ((((ε j : ℤ) - 1 : ℤ) : ZMod q) * ∑ i : Fin r, v j i * x i).val) :=
              Finset.prod_mul_distrib
        _ = (∏ j : ι, wC (ε j)) *
              ω ^ (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * ∑ i : Fin r, v j i * x i).val := by
              rw [hpow_sum]
        _ = (∏ j : ι, wC (ε j)) *
              ω ^ (∑ i : Fin r, (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) * x i).val := by
              congr 1
              apply congrArg (fun z : ZMod q ↦ ω ^ z.val)
              simp_rw [hdot]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [← Finset.mul_sum, zmod_sum_character_eq_ite ω hω]
    have hvec_eq : (fun i ↦ ∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) * v j i) =
        ∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) • v j := by
      ext i; simp [Finset.sum_apply]
    rw [hvec_eq]
    split_ifs <;> simp [mul_comm]
  have hRHS_eq :
      (∑ ε : ι → Fin 3,
        (if (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) • v j) = 0 then
          (∏ j : ι, wC (ε j)) * ω ^ (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q)).val else 0)) =
        ∑ ε : ι → Fin 3,
          (if (∑ j : ι, (((ε j : ℤ) - 1 : ℤ) : ZMod q) • v j) = 0 then
            (∏ j : ι, wC (ε j)) else 0) := by
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    split_ifs with hvec
    · rw [hzero_sum ε hvec, ZMod.val_zero, pow_zero, mul_one]
    · rfl
  have hG_eq_zero :
      (∑ x : Fin r → ZMod q, ∏ j : ι, ∑ e : Fin 3,
        wC e * ω ^ ((((e : ℤ) - 1 : ℤ) : ZMod q) * (∑ i : Fin r, v j i * x i)).val) = 0 := by
    rw [hexpand_G, ← hRHS_eq, ← hexpand_F]
    exact Finset.sum_eq_zero fun x _ ↦ hω_sum_eq x
  let G_real : ZMod q → ℝ := fun y ↦
    1 + Real.cos (2 * Real.pi * (m : ℝ) * (y.val : ℝ) / q) / Real.cos (Real.pi / q)
  have hG_match : ∀ (y : ZMod q),
      (∑ e : Fin 3, wC e * ω ^ ((((e : ℤ) - 1 : ℤ) : ZMod q) * y).val) = (G_real y : ℂ) := by
    intro y
    have hpow_neg : ω ^ ((-1 : ZMod q) * y).val = ω ^ (-y).val := by simp
    have hpow_pos : ω ^ ((1 : ZMod q) * y).val = ω ^ y.val := by simp
    have hsum : (∑ e : Fin 3, wC e * ω ^ ((((e : ℤ) - 1 : ℤ) : ZMod q) * y).val) =
        1 + (a : ℂ) * (ω ^ y.val + ω ^ (-y).val) := by
      simp only [Fin.sum_univ_three, wC]
      rw [show ((((0 : Fin 3) : ℤ) - 1 : ℤ) : ZMod q) = -1 by norm_num,
        show ((((1 : Fin 3) : ℤ) - 1 : ℤ) : ZMod q) = 0 by norm_num,
        show ((((2 : Fin 3) : ℤ) - 1 : ℤ) : ZMod q) = 1 by norm_num,
        zero_mul, ZMod.val_zero, pow_zero, mul_one, hpow_neg, hpow_pos]
      ring
    rw [hsum, hω_cos y]
    dsimp only [G_real, a, θ]
    push_cast
    ring_nf
  have hreal_zero : (∑ x : Fin r → ZMod q, ∏ j : ι, G_real (∑ i : Fin r, v j i * x i)) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [hG_match] using hG_eq_zero
  have hpos_sum : 0 < ∑ x : Fin r → ZMod q, ∏ j : ι, G_real (∑ i : Fin r, v j i * x i) := by
    have hnonneg : ∀ x : Fin r → ZMod q, 0 ≤ ∏ j : ι, G_real (∑ i : Fin r, v j i * x i) :=
      fun x ↦ Finset.prod_nonneg fun j _ ↦ (fourier_cos_kernel_nonneg hq hq_odd _).1
    have hpos_zero : 0 < ∏ j : ι, G_real (∑ i : Fin r, v j i * (0 : Fin r → ZMod q) i) :=
      Finset.prod_pos fun j _ ↦
        (fourier_cos_kernel_nonneg hq hq_odd _).2 (by simp)
    exact Finset.sum_pos' (fun x _ ↦ hnonneg x) ⟨0, Finset.mem_univ _, hpos_zero⟩
  exact hpos_sum.ne' hreal_zero

/-! ### 2. Odd-prime Proposition 2.2 (`FFAresult`), Corollary 2.3, and Remark 1 -/

private lemma exists_rat_pow_eq_of_cyclotomic_pow_eq {q : ℕ} (hq : q.Prime) (u : ℚˣ)
    {α : CyclotomicField q ℚ} (hα : α ^ q = algebraMap ℚ (CyclotomicField q ℚ) (u : ℚ)) :
    ∃ r : ℚˣ, r ^ q = u := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  have hfin : Module.finrank ℚ (CyclotomicField q ℚ) = q - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank q (CyclotomicField q ℚ), Nat.totient_prime hq]
  have hnorm_pow : (Algebra.norm ℚ α) ^ q = (u : ℚ) ^ (q - 1) := by
    rw [← map_pow, hα, Algebra.norm_algebraMap, hfin]
  have hnorm_ne : Algebra.norm ℚ α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hq.ne_zero] at hnorm_pow
    exact pow_ne_zero (q - 1) u.ne_zero hnorm_pow.symm
  let rℚ : ℚ := (u : ℚ) / Algebra.norm ℚ α
  have hr_ne : rℚ ≠ 0 := div_ne_zero u.ne_zero hnorm_ne
  refine ⟨Units.mk0 rℚ hr_ne, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  dsimp only [rℚ]
  rw [div_pow, hnorm_pow, div_eq_iff (pow_ne_zero (q - 1) u.ne_zero)]
  calc (u : ℚ) ^ q
      = (u : ℚ) ^ ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq.pos]
    _ = (u : ℚ) * (u : ℚ) ^ (q - 1) := by rw [pow_succ, mul_comm]

private theorem hasEnoughRootsOfUnity_cyclotomicField (q : ℕ) [NeZero q] :
    HasEnoughRootsOfUnity (CyclotomicField q ℚ) q := by
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  exact ⟨⟨IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ),
    IsCyclotomicExtension.zeta_spec q ℚ (CyclotomicField q ℚ)⟩, rootsOfUnity.isCyclic _ _⟩

private theorem hyperplane_covering_implies_weights_ratioPow {q : ℕ} [Fact q.Prime]
    (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, ¬ IsPerfectPow q b)
    (hcov : IsHyperplaneCovering q (radQPrimeFactors q B).card (associatedHyperplanes q B))
    (c : ℤ → ℤ) :
    ∃ A₁ ⊆ B, ∃ A₂ ⊆ B, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
      ∃ g : ℚ, g ≠ 0 ∧ (∏ a ∈ A₁, (a : ℚ) ^ (c a)) = g ^ q * (∏ b ∈ A₂, (b : ℚ) ^ (c b)) := by
  have hq : q.Prime := Fact.out
  have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb ↦ ne_zero_of_not_isPerfectPow hq.ne_zero (hB b hb)
  by_cases hc0 : ∃ b₀ ∈ B, (q : ℤ) ∣ c b₀
  · rcases hc0 with ⟨b₀, hb₀B, k, hk⟩
    have hb₀_ne : (b₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hB0 b₀ hb₀B)
    refine ⟨{b₀}, Finset.singleton_subset_iff.mpr hb₀B, ∅, Finset.empty_subset B,
      Finset.disjoint_empty_right _, ?_, (b₀ : ℚ) ^ k, zpow_ne_zero k hb₀_ne, ?_⟩
    · simp only [Finset.card_singleton, Finset.card_empty]
      intro hmod
      have hdvd : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmod
      exact hq.ne_one (Nat.dvd_one.mp hdvd)
    · simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, hk]
      rw [mul_comm (q : ℤ) k, zpow_mul, zpow_natCast]
  · push Not at hc0
    let r : ℕ := (radQPrimeFactors q B).card
    let v : B → Fin r → ZMod q := fun b i ↦
      ((c b.1 : ZMod q) * (hyperplaneExp q B i b.1 : ZMod q))
    have hcov_v : ∀ x : Fin r → ZMod q, ∃ b : B, ∑ i : Fin r, v b i * x i = 0 := by
      intro x
      obtain ⟨b, hb⟩ := isLinearCovering_iff.mp (isHyperplaneCovering_iff.mp hcov).1 x
      refine ⟨b, ?_⟩
      have hb' := mem_associatedHyperplanes_iff.mp hb
      have hdot : (∑ i : Fin r, v b i * x i) =
          (c b.1 : ZMod q) * ∑ i : Fin r, (hyperplaneExp q B i b.1 : ZMod q) * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [v]; ring
      rw [hdot, hb', mul_zero]
    obtain ⟨S₁, S₂, hdisjS, hmodS, hsumS⟩ :=
      exists_disjoint_sum_eq_card_not_modEq_of_forall_dot_eq_zero hq hq_odd v hcov_v
    let A₁ : Finset ℤ := S₁.image Subtype.val
    let A₂ : Finset ℤ := S₂.image Subtype.val
    have hA₁B : A₁ ⊆ B := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩; exact x.2
    have hA₂B : A₂ ⊆ B := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩; exact x.2
    have hdisjA : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
      rcases Finset.mem_image.mp ha1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨x₂, hx₂, hx12⟩
      have hx_eq : x₁ = x₂ := Subtype.ext hx12.symm
      exact Finset.disjoint_left.mp hdisjS hx₁ (hx_eq ▸ hx₂)
    have hcard₁ : A₁.card = S₁.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hcard₂ : A₂.card = S₂.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hmodA : ¬ (A₁.card ≡ A₂.card [MOD q]) := by rwa [hcard₁, hcard₂]
    let numQ : ℚ := ∏ a ∈ A₁, (a : ℚ) ^ (c a)
    let denQ : ℚ := ∏ b ∈ A₂, (b : ℚ) ^ (c b)
    have hnum_ne : numQ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha ↦
      zpow_ne_zero _ (Int.cast_ne_zero.mpr (hB0 a (hA₁B ha)))
    have hden_ne : denQ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb ↦
      zpow_ne_zero _ (Int.cast_ne_zero.mpr (hB0 b (hA₂B hb)))
    let ratio : ℚˣ := Units.mk0 (numQ / denQ) (div_ne_zero hnum_ne hden_ne)
    have hval_zero : ∀ p : ℕ, p.Prime →
        Multiplicative.toAdd (ratValZMod q p ratio) = 0 := by
      intro p hp
      have hprod₁ : numQ = ∏ x ∈ S₁, (x.1 : ℚ) ^ (c x.1) := by
        dsimp only [numQ, A₁]
        exact Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h
      have hprod₂ : denQ = ∏ x ∈ S₂, (x.1 : ℚ) ^ (c x.1) := by
        dsimp only [denQ, A₂]
        exact Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h
      have hratio_eq : ratio =
          (∏ x ∈ S₁, (Units.mk0 (x.1 : ℚ) (Int.cast_ne_zero.mpr (hB0 x.1 x.2))) ^ (c x.1)) *
            (∏ x ∈ S₂,
              (Units.mk0 (x.1 : ℚ) (Int.cast_ne_zero.mpr (hB0 x.1 x.2))) ^ (c x.1))⁻¹ := by
        apply Units.ext
        simp only [ratio, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_prod,
          Units.val_zpow_eq_zpow_val, Units.val_mk0, ← hprod₁, ← hprod₂]
        exact div_eq_mul_inv numQ denQ
      have htoAdd : Multiplicative.toAdd (ratValZMod q p ratio) =
          (∑ x ∈ S₁, (c x.1 : ZMod q) * ((x.1.natAbs.factorization p : ℤ) : ZMod q)) -
            (∑ x ∈ S₂, (c x.1 : ZMod q) * ((x.1.natAbs.factorization p : ℤ) : ZMod q)) := by
        rw [hratio_eq, map_mul, map_inv, map_prod (ratValZMod q p), map_prod (ratValZMod q p),
          toAdd_mul, toAdd_inv, toAdd_prod, toAdd_prod, sub_eq_add_neg]
        congr 1
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_zpow, toAdd_zpow, zsmul_eq_mul,
            toAdd_ratValZMod_int q p (hB0 x.1 x.2), Int.cast_natCast]
        · congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_zpow, toAdd_zpow, zsmul_eq_mul,
            toAdd_ratValZMod_int q p (hB0 x.1 x.2), Int.cast_natCast]
      rw [htoAdd, sub_eq_zero]
      by_cases hp_rad : p ∈ radQPrimeFactors q B
      · have hp_range := (Finset.range_orderEmbOfFin (radQPrimeFactors q B) rfl).symm ▸
          (Finset.mem_coe.mpr hp_rad)
        rcases hp_range with ⟨i₀, hi₀⟩
        have hcoord := congrFun hsumS i₀
        simp only [Finset.sum_apply] at hcoord
        have hterm_eq : ∀ x : B, (c x.1 : ZMod q) * ((x.1.natAbs.factorization p : ℤ) : ZMod q) =
            v x i₀ := fun x ↦ by
          dsimp only [v]
          rw [hyperplaneExp_eq_factorization_mod, hi₀, ZMod.natCast_mod, Int.cast_natCast]
        simp_rw [hterm_eq]
        exact hcoord
      · have hp_mod0 : ∀ x : B, (x.1.natAbs.factorization p : ZMod q) = 0 := fun x ↦ by
          have hnot_mem : p ∉ (radQ q x.1.natAbs).primeFactors := fun hm ↦
            hp_rad (mem_radQPrimeFactors_iff.mpr ⟨x.1, x.2, hm⟩)
          have hfac0 : (radQ q x.1.natAbs).factorization p = 0 := by
            rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot_mem
            exact hnot_mem
          rw [factorization_radQ] at hfac0
          exact (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_of_mod_eq_zero hfac0)
        simp only [Int.cast_natCast, hp_mod0, mul_zero, Finset.sum_const_zero]
    have hna0 : (ratio : ℚ).num.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ratio.ne_zero)
    have hnum_pow : ∃ a : ℕ, a ^ q = (ratio : ℚ).num.natAbs := by
      refine (radQ_eq_one_iff_exists_pow hq.ne_zero hna0).mp ?_
      refine Nat.eq_of_factorization_eq (radQ_ne_zero q _) one_ne_zero fun p ↦ ?_
      rw [Nat.factorization_one, Finsupp.zero_apply, factorization_radQ]
      by_cases hp : p.Prime
      · have hv := hval_zero p hp
        rw [toAdd_ratValZMod] at hv
        have hcop : Nat.Coprime (ratio : ℚ).num.natAbs (ratio : ℚ).den := (ratio : ℚ).reduced
        by_cases hp_num : p ∣ (ratio : ℚ).num.natAbs
        · have hp_den : ¬ p ∣ (ratio : ℚ).den := fun hpd ↦ by
            have hd : p ∣ (ratio : ℚ).num.natAbs.gcd (ratio : ℚ).den := Nat.dvd_gcd hp_num hpd
            rw [hcop.gcd_eq_one] at hd
            exact hp.not_dvd_one hd
          have hden0 : (ratio : ℚ).den.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hp_den
          rw [hden0, Nat.cast_zero, Int.cast_zero, sub_zero, Int.cast_natCast] at hv
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ q).mp hv)
        · rw [Nat.factorization_eq_zero_of_not_dvd hp_num]
          exact Nat.mod_eq_zero_of_dvd (dvd_zero q)
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.mod_eq_zero_of_dvd (dvd_zero q)
    have hden_pow : ∃ b : ℕ, b ^ q = (ratio : ℚ).den := by
      refine (radQ_eq_one_iff_exists_pow hq.ne_zero (ratio : ℚ).den_nz).mp ?_
      refine Nat.eq_of_factorization_eq (radQ_ne_zero q _) one_ne_zero fun p ↦ ?_
      rw [Nat.factorization_one, Finsupp.zero_apply, factorization_radQ]
      by_cases hp : p.Prime
      · have hv := hval_zero p hp
        rw [toAdd_ratValZMod] at hv
        have hcop : Nat.Coprime (ratio : ℚ).num.natAbs (ratio : ℚ).den := (ratio : ℚ).reduced
        by_cases hp_den : p ∣ (ratio : ℚ).den
        · have hp_num : ¬ p ∣ (ratio : ℚ).num.natAbs := fun hpn ↦ by
            have hd : p ∣ (ratio : ℚ).num.natAbs.gcd (ratio : ℚ).den := Nat.dvd_gcd hpn hp_den
            rw [hcop.gcd_eq_one] at hd
            exact hp.not_dvd_one hd
          have hnum0 : (ratio : ℚ).num.natAbs.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hp_num
          rw [hnum0, Nat.cast_zero, Int.cast_zero, zero_sub, Int.cast_natCast, neg_eq_zero] at hv
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ q).mp hv)
        · rw [Nat.factorization_eq_zero_of_not_dvd hp_den]
          exact Nat.mod_eq_zero_of_dvd (dvd_zero q)
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.mod_eq_zero_of_dvd (dvd_zero q)
    rcases hnum_pow with ⟨a, ha⟩
    rcases hden_pow with ⟨b, hb⟩
    let s : ℚ := if 0 ≤ (ratio : ℚ) then (a : ℚ) / (b : ℚ) else -((a : ℚ) / (b : ℚ))
    have ha_ne : a ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hq.ne_zero] at ha
      exact Rat.num_ne_zero.mpr ratio.ne_zero (Int.natAbs_eq_zero.mp ha.symm)
    have hb_ne : b ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hq.ne_zero] at hb
      exact (ratio : ℚ).den_nz hb.symm
    have hs_ne : s ≠ 0 := by
      have hdiv_ne : (a : ℚ) / (b : ℚ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr ha_ne) (Nat.cast_ne_zero.mpr hb_ne)
      dsimp only [s]
      split_ifs
      · exact hdiv_ne
      · exact neg_ne_zero.mpr hdiv_ne
    have hs_pow : s ^ q = (ratio : ℚ) := by
      have hnum_div : ((ratio : ℚ).num : ℚ) / ((ratio : ℚ).den : ℚ) = (ratio : ℚ) :=
        Rat.num_div_den _
      dsimp only [s]
      split_ifs with hpos
      · rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, ha, hb]
        have hnum_nn : 0 ≤ (ratio : ℚ).num := Rat.num_nonneg.mpr hpos
        have hcast : (((ratio : ℚ).num.natAbs : ℕ) : ℚ) = ((ratio : ℚ).num : ℚ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
        rw [hcast, hnum_div]
      · rw [hq_odd.neg_pow, div_pow, ← Nat.cast_pow, ← Nat.cast_pow, ha, hb]
        have hneg : (ratio : ℚ) < 0 := lt_of_not_ge hpos
        have hnum_neg : (ratio : ℚ).num < 0 := Rat.num_neg.mpr hneg
        have hcast : (((ratio : ℚ).num.natAbs : ℕ) : ℚ) = -((ratio : ℚ).num : ℚ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hnum_neg.le, Int.cast_neg]
        rw [hcast, neg_div, neg_neg, hnum_div]
    refine ⟨A₁, hA₁B, A₂, hA₂B, hdisjA, hmodA, s, hs_ne, ?_⟩
    change numQ = s ^ q * denQ
    rw [hs_pow]
    dsimp only [ratio]
    rw [Units.val_mk0, div_mul_cancel₀ _ hden_ne]

private lemma isPrimitiveRoot_pow_eq_pow_iff_modEq {R : Type*} [CommRing R] {ζ : R} {q : ℕ}
    (hζ : IsPrimitiveRoot ζ q) (hq : 0 < q) {a b : ℕ} :
    ζ ^ a = ζ ^ b ↔ a ≡ b [MOD q] := by
  have ha : ζ ^ a = ζ ^ (a % q) := by
    conv_lhs => rw [← Nat.mod_add_div a q, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hb : ζ ^ b = ζ ^ (b % q) := by
    conv_lhs => rw [← Nat.mod_add_div b q, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rw [ha, hb]
  exact ⟨fun h ↦ hζ.pow_inj (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) h, fun h ↦ congrArg (ζ ^ ·) h⟩

private theorem weights_ratioPow_implies_gal_fixes_rootSet {q : ℕ} (hq : q.Prime)
    {B : Finset ℤ} (hB : ∀ b ∈ B, ¬ IsPerfectPow q b)
    (hrat : ∀ c : ℤ → ℤ, ∃ A₁ ⊆ B, ∃ A₂ ⊆ B, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
      ∃ g : ℚ, g ≠ 0 ∧ (∏ a ∈ A₁, (a : ℚ) ^ (c a)) = g ^ q * (∏ b ∈ A₂, (b : ℚ) ^ (c b))) :
    ∀ σ : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Gal,
      ∃ α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).rootSet
        ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField,
        σ (α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField) = α := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb ↦ ne_zero_of_not_isPerfectPow hq.ne_zero (hB b hb)
  have hB_nonempty : B.Nonempty := by
    obtain ⟨A₁, hA₁B, A₂, hA₂B, _, hmod, _⟩ := hrat (fun _ ↦ 1)
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    rw [Finset.subset_empty.mp hA₁B, Finset.subset_empty.mp hA₂B] at hmod
    exact hmod rfl
  set f := qthPowerPoly q B
  set g := f.map (Int.castRingHom ℚ)
  set M := g.SplittingField
  obtain ⟨b₀, hb₀B⟩ := hB_nonempty
  have hb₀_ne : (b₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hB0 b₀ hb₀B)
  let h_b₀ : ℚ[X] := Polynomial.X ^ q - Polynomial.C (b₀ : ℚ)
  have hg_prod : g = ∏ b ∈ B, (Polynomial.X ^ q - Polynomial.C (b : ℚ)) := by
    simp [g, f, qthPowerPoly_def, Polynomial.map_prod]
  have hdvd_b₀ : h_b₀ ∣ g := by
    rw [hg_prod]; exact Finset.dvd_prod_of_mem _ hb₀B
  have hgM_ne : (g.map (algebraMap ℚ M)) ≠ 0 :=
    Polynomial.map_ne_zero ((monic_qthPowerPoly hq.ne_zero B).map (Int.castRingHom ℚ)).ne_zero
  have hsplit_b₀ : (h_b₀.map (algebraMap ℚ M)).Splits :=
    Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits g) hgM_ne
      (Polynomial.map_dvd (algebraMap ℚ M) hdvd_b₀)
  have hsep_b₀ : (h_b₀.map (algebraMap ℚ M)).Separable := by
    have hsepQ : h_b₀.Separable :=
      (Polynomial.monic_X_pow_sub_C (b₀ : ℚ) hq.ne_zero).discr_ne_zero_iff.mp <| by
        rw [Polynomial.discr_X_pow_sub_C]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero)))
          (pow_ne_zero _ (neg_ne_zero.mpr hb₀_ne))
    exact hsepQ.map
  have hroots_nodup : (h_b₀.aroots M).Nodup := Polynomial.nodup_roots hsep_b₀
  have hroots_card : (h_b₀.aroots M).card = q := by
    rw [Polynomial.aroots_def, ← hsplit_b₀.natDegree_eq_card_roots, Polynomial.natDegree_map]
    exact Polynomial.natDegree_X_pow_sub_C (b₀ : ℚ)
  have hroots_gt1 : 1 < (h_b₀.aroots M).toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
    exact hq.one_lt
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hβ_ne⟩ := Finset.one_lt_card.mp hroots_gt1
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hβ₁ hβ₂
  have hβ₁_pow : β₁ ^ q = (b₀ : M) := by
    have := hβ₁.2
    simp only [h_b₀, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at this
    simpa using this
  have hβ₂_pow : β₂ ^ q = (b₀ : M) := by
    have := hβ₂.2
    simp only [h_b₀, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at this
    simpa using this
  have hβ₁_ne : β₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hq.ne_zero] at hβ₁_pow
    exact hB0 b₀ hb₀B (Int.cast_eq_zero.mp hβ₁_pow.symm)
  let ζ : M := β₂ / β₁
  have hζ_pow : ζ ^ q = 1 := by
    dsimp only [ζ]; rw [div_pow, hβ₁_pow, hβ₂_pow, div_self]
    exact_mod_cast hb₀_ne
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hβ_ne.symm ((div_eq_one_iff_eq hβ₁_ne).mp h1)
  have hζ : IsPrimitiveRoot ζ q := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hζ_pow, fun l hl ↦ ?_⟩
    have hord_dvd : orderOf ζ ∣ q := orderOf_dvd_of_pow_eq_one hζ_pow
    have hord_eq : orderOf ζ = q :=
      (Nat.dvd_prime hq).mp hord_dvd |>.resolve_left fun h1 ↦ hζ_ne1 (orderOf_eq_one_iff.mp h1)
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hl
  have hpow_root : ∀ b ∈ B, ∃ β : g.rootSet M, (β : M) ^ q = (b : M) := fun b hbB ↦ by
    have hdvd_b : (Polynomial.X ^ q - Polynomial.C (b : ℚ)) ∣ g := by
      rw [hg_prod]; exact Finset.dvd_prod_of_mem _ hbB
    have hsplit_b : ((Polynomial.X ^ q - Polynomial.C (b : ℚ)).map (algebraMap ℚ M)).Splits :=
      Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits g) hgM_ne
        (Polynomial.map_dvd (algebraMap ℚ M) hdvd_b)
    have hcard_b : ((Polynomial.X ^ q - Polynomial.C (b : ℚ)).aroots M).card = q := by
      rw [Polynomial.aroots_def, ← hsplit_b.natDegree_eq_card_roots, Polynomial.natDegree_map]
      exact Polynomial.natDegree_X_pow_sub_C (b : ℚ)
    obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.mp (hcard_b ▸ hq.pos)
    rw [Polynomial.mem_aroots] at hβ
    have hβ_pow : β ^ q = (b : M) := by
      have := hβ.2
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at this
      simpa using this
    have hmem_root : β ∈ g.rootSet M := Polynomial.mem_rootSet.mpr
      ⟨((monic_qthPowerPoly hq.ne_zero B).map (Int.castRingHom ℚ)).ne_zero, by
        have haeval_eq := congrArg (Polynomial.aeval β) hg_prod
        rw [haeval_eq, map_prod]
        refine Finset.prod_eq_zero hbB ?_
        simp [hβ_pow]⟩
    exact ⟨⟨β, hmem_root⟩, hβ_pow⟩
  intro σ
  have hσ_zeta_pow : (σ ζ) ^ q = 1 := by rw [← map_pow, hζ_pow, map_one]
  obtain ⟨c_nat, hc_lt, hc_eq⟩ := hζ.eq_pow_of_pow_eq_one hσ_zeta_pow
  let c₀ : ZMod q := c_nat
  have hc₀_eq : σ ζ = ζ ^ c₀.val := by
    have hval : c₀.val = c_nat := ZMod.val_natCast_of_lt hc_lt
    rw [hval, hc_eq]
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have hval0 : c₀.val = 0 := (ZMod.val_eq_zero _).mpr h0
    rw [hval0, pow_zero] at hc₀_eq
    have h1 : ζ = 1 := σ.injective (hc₀_eq.trans (map_one σ).symm)
    exact hζ_ne1 h1
  by_cases hc1 : c₀ = 1
  · have hσ_zeta : σ ζ = ζ := by
      have h1val : c₀.val = 1 := by rw [hc1, ZMod.val_one'' hq.ne_one]
      rw [h1val, pow_one] at hc₀_eq
      exact hc₀_eq
    by_contra hno_fix
    push Not at hno_fix
    choose β hβ_pow using hpow_root
    have hratio_pow : ∀ b (hb : b ∈ B), (σ (β b hb : M) / (β b hb : M)) ^ q = 1 := fun b hb ↦ by
      rw [div_pow, ← map_pow, hβ_pow b hb, map_intCast, div_self]
      exact Int.cast_ne_zero.mpr (hB0 b hb)
    have hx_exists : ∀ b (hb : b ∈ B), ∃ x : ZMod q,
        x ≠ 0 ∧ σ (β b hb : M) = ζ ^ x.val * (β b hb : M) := fun b hb ↦ by
      obtain ⟨k, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one (hratio_pow b hb)
      have hne0 : (β b hb : M) ≠ 0 := fun h0 ↦ by
        have := hβ_pow b hb
        rw [h0, zero_pow hq.ne_zero] at this
        exact hB0 b hb (Int.cast_eq_zero.mp this.symm)
      have hk0 : (k : ZMod q) ≠ 0 := by
        intro h0
        have hk_eq0 : k = 0 := by
          have := congrArg ZMod.val h0
          simpa [ZMod.val_natCast_of_lt hk_lt] using this
        rw [hk_eq0, pow_zero] at hk_eq
        exact hno_fix (β b hb) ((div_eq_one_iff_eq hne0).mp hk_eq.symm)
      refine ⟨(k : ZMod q), hk0, ?_⟩
      rw [ZMod.val_natCast_of_lt hk_lt, hk_eq, div_mul_cancel₀ _ hne0]
    choose x hx_ne hx_eq using hx_exists
    let c : ℤ → ℤ := fun b ↦ if hb : b ∈ B then ((x b hb)⁻¹.val : ℤ) else 0
    obtain ⟨A₁, hA₁B, A₂, hA₂B, _, hmod, g₀, hg₀, hrat_eq⟩ := hrat c
    have hσ_pow_prod : ∀ b (hb : b ∈ B),
        σ ((β b hb : M) ^ (c b)) = ζ * ((β b hb : M) ^ (c b)) := fun b hb ↦ by
      have hc_b : c b = ((x b hb)⁻¹.val : ℤ) := by simp [c, hb]
      rw [hc_b, zpow_natCast, map_pow, hx_eq b hb, mul_pow, ← pow_mul]
      have hm1 : (x b hb).val * (x b hb)⁻¹.val ≡ 1 [MOD q] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp [mul_inv_cancel₀ (hx_ne b hb)]
      have hm1' : (x b hb).val * (x b hb)⁻¹.val =
          1 + q * (((x b hb).val * (x b hb)⁻¹.val) / q) := by
        have hmod1 : ((x b hb).val * (x b hb)⁻¹.val) % q = 1 % q := hm1
        have h1lt : 1 % q = 1 := Nat.mod_eq_of_lt hq.one_lt
        rw [h1lt] at hmod1
        conv_lhs => rw [← Nat.mod_add_div ((x b hb).val * (x b hb)⁻¹.val) q, hmod1]
      have hζ_pow_1 : ζ ^ ((x b hb).val * (x b hb)⁻¹.val) = ζ := by
        rw [hm1', pow_add, pow_mul, hζ_pow, one_pow, mul_one, pow_one]
      rw [hζ_pow_1]
    let P₁ : M := ∏ b ∈ A₁.attach, (β b.1 (hA₁B b.2) : M) ^ (c b.1)
    let P₂ : M := ∏ b ∈ A₂.attach, (β b.1 (hA₂B b.2) : M) ^ (c b.1)
    have hP₁_ne : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ zpow_ne_zero _ fun h0 ↦ by
      have := hβ_pow b.1 (hA₁B b.2)
      rw [h0, zero_pow hq.ne_zero] at this
      exact hB0 b.1 (hA₁B b.2) (Int.cast_eq_zero.mp this.symm)
    have hP₂_ne : P₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ zpow_ne_zero _ fun h0 ↦ by
      have := hβ_pow b.1 (hA₂B b.2)
      rw [h0, zero_pow hq.ne_zero] at this
      exact hB0 b.1 (hA₂B b.2) (Int.cast_eq_zero.mp this.symm)
    have hγ_pow : (P₁ / ((g₀ : M) * P₂)) ^ q = 1 := by
      have hP₁_q : P₁ ^ q = ((∏ a ∈ A₁, (a : ℚ) ^ (c a) : ℚ) : M) := by
        dsimp only [P₁]
        rw [← Finset.prod_pow, Rat.cast_prod]
        refine Finset.prod_bij (fun b _ ↦ b.1) (fun b _ ↦ b.2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
          fun b _ ↦ ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm (c b.1), zpow_mul, zpow_natCast,
          hβ_pow b.1 (hA₁B b.2)]
        simp [Rat.cast_zpow]
      have hP₂_q : P₂ ^ q = ((∏ b ∈ A₂, (b : ℚ) ^ (c b) : ℚ) : M) := by
        dsimp only [P₂]
        rw [← Finset.prod_pow, Rat.cast_prod]
        refine Finset.prod_bij (fun b _ ↦ b.1) (fun b _ ↦ b.2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
          fun b _ ↦ ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm (c b.1), zpow_mul, zpow_natCast,
          hβ_pow b.1 (hA₂B b.2)]
        simp [Rat.cast_zpow]
      rw [div_pow, mul_pow, hP₁_q, hP₂_q, hrat_eq, Rat.cast_mul, Rat.cast_pow, div_self]
      refine mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr hg₀)) ?_
      exact Rat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun b hb ↦
        zpow_ne_zero _ (Int.cast_ne_zero.mpr (hB0 b (hA₂B hb))))
    obtain ⟨m₀, _, hm₀_eq⟩ := hζ.eq_pow_of_pow_eq_one hγ_pow
    have hσ_γ : σ (P₁ / ((g₀ : M) * P₂)) = P₁ / ((g₀ : M) * P₂) := by
      rw [← hm₀_eq, map_pow, hσ_zeta]
    have hσ_P₁ : σ P₁ = ζ ^ A₁.card * P₁ := by
      dsimp only [P₁]
      rw [map_prod]
      have hstep : ∀ b ∈ A₁.attach, σ ((β b.1 (hA₁B b.2) : M) ^ (c b.1)) =
          ζ * (β b.1 (hA₁B b.2) : M) ^ (c b.1) := fun b _ ↦ hσ_pow_prod b.1 (hA₁B b.2)
      rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_attach]
    have hσ_P₂ : σ P₂ = ζ ^ A₂.card * P₂ := by
      dsimp only [P₂]
      rw [map_prod]
      have hstep : ∀ b ∈ A₂.attach, σ ((β b.1 (hA₂B b.2) : M) ^ (c b.1)) =
          ζ * (β b.1 (hA₂B b.2) : M) ^ (c b.1) := fun b _ ↦ hσ_pow_prod b.1 (hA₂B b.2)
      rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_attach]
    have hg₀M : (g₀ : M) ≠ 0 := Rat.cast_ne_zero.mpr hg₀
    have hσ_g₀ : σ (g₀ : M) = (g₀ : M) := by simp
    have hσ_div : σ (P₁ / ((g₀ : M) * P₂)) =
        (ζ ^ A₁.card * P₁) / ((g₀ : M) * (ζ ^ A₂.card * P₂)) := by
      rw [map_div₀, map_mul, hσ_g₀, hσ_P₁, hσ_P₂]
    have hpow_eq : ζ ^ A₁.card = ζ ^ A₂.card := by
      have h1 := hσ_div.symm.trans hσ_γ
      have hden_ne : (g₀ : M) * P₂ ≠ 0 := mul_ne_zero hg₀M hP₂_ne
      have hden_ne2 : (g₀ : M) * (ζ ^ A₂.card * P₂) ≠ 0 :=
        mul_ne_zero hg₀M (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hq.ne_zero)) hP₂_ne)
      rw [div_eq_div_iff hden_ne2 hden_ne] at h1
      have h2 : (ζ ^ A₁.card - ζ ^ A₂.card) * (P₁ * ((g₀ : M) * P₂)) = 0 := by
        linear_combination h1
      rcases mul_eq_zero.mp h2 with hsub | hprod0
      · exact sub_eq_zero.mp hsub
      · exact absurd hprod0 (mul_ne_zero hP₁_ne hden_ne)
    exact hmod ((isPrimitiveRoot_pow_eq_pow_iff_modEq hζ hq.pos).mp hpow_eq)
  · obtain ⟨β, hβ_pow⟩ := hpow_root b₀ hb₀B
    have hβ_ne : (β : M) ≠ 0 := fun h0 ↦ by
      have := hβ_pow
      rw [h0, zero_pow hq.ne_zero] at this
      exact hB0 b₀ hb₀B (Int.cast_eq_zero.mp this.symm)
    have hratio_pow : (σ (β : M) / (β : M)) ^ q = 1 := by
      rw [div_pow, ← map_pow, hβ_pow, map_intCast, div_self]
      exact Int.cast_ne_zero.mpr (hB0 b₀ hb₀B)
    obtain ⟨k_nat, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one hratio_pow
    let k : ZMod q := k_nat
    let m : ℕ := (-k * (c₀ - 1)⁻¹).val
    let αM : M := ζ ^ m * (β : M)
    have hαM_pow : αM ^ q = (b₀ : M) := by
      dsimp only [αM]
      rw [mul_pow, ← pow_mul, mul_comm m q, pow_mul, hζ_pow, one_pow, one_mul, hβ_pow]
    have hαM_mem : αM ∈ g.rootSet M := Polynomial.mem_rootSet.mpr
      ⟨((monic_qthPowerPoly hq.ne_zero B).map (Int.castRingHom ℚ)).ne_zero, by
        have haeval_eq := congrArg (Polynomial.aeval αM) hg_prod
        rw [haeval_eq, map_prod]
        refine Finset.prod_eq_zero hb₀B ?_
        simp [hαM_pow]⟩
    refine ⟨⟨αM, hαM_mem⟩, ?_⟩
    change σ (ζ ^ m * (β : M)) = ζ ^ m * (β : M)
    rw [map_mul, map_pow, hc₀_eq]
    have hσ_β : σ (β : M) = ζ ^ k.val * (β : M) := by
      rw [ZMod.val_natCast_of_lt hk_lt, hk_eq, div_mul_cancel₀ _ hβ_ne]
    rw [hσ_β, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 1
    have hc_sub_ne : c₀ - 1 ≠ 0 := sub_ne_zero.mpr hc1
    have hmod_eq : c₀.val * m + k.val ≡ m [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [Nat.cast_add, Nat.cast_mul, m, ZMod.natCast_zmod_val]
      rw [← sub_eq_zero]
      calc c₀ * (-k * (c₀ - 1)⁻¹) + k - -k * (c₀ - 1)⁻¹
          = (c₀ - 1) * (-k * (c₀ - 1)⁻¹) + k := by ring
        _ = -k + k := by rw [← mul_assoc, mul_comm (c₀ - 1) (-k), mul_assoc,
              mul_inv_cancel₀ hc_sub_ne, mul_one]
        _ = 0 := by ring
    exact (isPrimitiveRoot_pow_eq_pow_iff_modEq hζ hq.pos).mpr hmod_eq

private theorem gal_fixes_rootSet_implies_forall_prime {q : ℕ} (hq : q ≠ 0) {B : Finset ℤ}
    (h0B : (0 : ℤ) ∉ B)
    (hgal : ∀ σ : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Gal,
      ∃ α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).rootSet
        ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField,
        σ (α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField) = α) :
    ∀ p : ℕ, p.Prime → ContainsQthPowerMod q p (B : Set ℤ) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  set f := qthPowerPoly q B
  set g := f.map (Int.castRingHom ℚ)
  set M := g.SplittingField
  have : NumberField M := {}
  have hsep : g.Separable := separable_map_rat_qthPowerPoly hq h0B
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field hsep
  have hp_ideal : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨⟨Q, _, _⟩⟩ := (Ideal.span {(p : ℤ)} : Ideal ℤ).nonempty_primesOver (S := 𝓞 M)
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := M) (p := p) Q
  obtain ⟨α, hσα⟩ := hgal σ
  obtain ⟨b, hbB, hα_pow⟩ := exists_mem_pow_eq_of_mem_rootSet_qthPowerPoly α
  have hα_int : IsIntegral ℤ (α : M) := ⟨Polynomial.X ^ q - Polynomial.C (b : ℤ),
    Polynomial.monic_X_pow_sub_C b hq, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        eq_intCast, hα_pow, sub_self]⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : 𝓞 M, algebraMap (𝓞 M) M α₀ = (α : M) :=
    ⟨_, IsIntegralClosure.algebraMap_mk' (𝓞 M) (α : M) hα_int⟩
  have hσα₀ : σ • α₀ = α₀ := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [NumberField.algebraMap_smul_eq_apply, hα₀]
    exact hσα
  have hp_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne_bot Q
  have : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ_ne_bot inferInstance
  let k := 𝓞 M ⧸ Q
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    have hmem : ((p : ℤ) : 𝓞 M) ∈ Q := (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) _).mp
      (Ideal.mem_span_singleton_self _)
    exact_mod_cast hmem
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hy_pow_p : (Ideal.Quotient.mk Q α₀) ^ p = Ideal.Quotient.mk Q α₀ := by
    have h : (MulSemiringAction.toAlgHom ℤ (𝓞 M) σ) α₀ - α₀ ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q :=
      hσ α₀
    rw [MulSemiringAction.toAlgHom_apply, hσα₀,
      ← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(p : ℤ)}), Int.card_ideal_quot] at h
    exact ((Ideal.Quotient.eq.mpr h).trans (map_pow (Ideal.Quotient.mk Q) α₀ p)).symm
  have hy_mem : Ideal.Quotient.mk Q α₀ ∈ Set.range (algebraMap (ZMod p) k) := by
    rw [← ZMod.card p] at hy_pow_p
    exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp hy_pow_p
  rcases hy_mem with ⟨x, hx⟩
  refine containsQthPowerMod_iff.mpr ⟨b, Finset.mem_coe.mpr hbB, x, ?_⟩
  apply (algebraMap (ZMod p) k).injective
  have hx_pow : (algebraMap (ZMod p) k x) ^ q = algebraMap (ZMod p) k (b : ZMod p) := by
    rw [hx, ← map_pow, show Ideal.Quotient.mk Q (α₀ ^ q) = Ideal.Quotient.mk Q (b : 𝓞 M) by
      congr 1
      apply FaithfulSMul.algebraMap_injective (𝓞 M) M
      rw [map_pow, hα₀, hα_pow, map_intCast]]
    simp [map_intCast]
  simpa only [map_pow, map_intCast] using hx_pow.symm

private theorem containsQthPowerModAlmostAllPrimes_implies_isHyperplaneCovering {q : ℕ}
    [Fact q.Prime] (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, ¬ IsPerfectPow q b)
    (hmod : ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ)) :
    IsHyperplaneCovering q (radQPrimeFactors q B).card (associatedHyperplanes q B) := by
  have hq : q.Prime := Fact.out
  rw [isHyperplaneCovering_associatedHyperplanes_iff_isLinearCovering hq_odd hB]
  by_contra hnot_cov
  rw [isLinearCovering_iff] at hnot_cov
  push Not at hnot_cov
  rcases hnot_cov with ⟨x, hx⟩
  have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb ↦ ne_zero_of_not_isPerfectPow hq.ne_zero (hB b hb)
  have h0B : (0 : ℤ) ∉ B := fun h0 ↦ hB0 0 h0 rfl
  let r : ℕ := (radQPrimeFactors q B).card
  let p_emb := (radQPrimeFactors q B).orderEmbOfFin rfl
  let φ : ℚˣ →* Multiplicative (ZMod q) :=
    { toFun := fun u ↦ Multiplicative.ofAdd
        (∑ i : Fin r, x i * Multiplicative.toAdd (ratValZMod q (p_emb i) u))
      map_one' := by simp
      map_mul' := fun u₁ u₂ ↦ by
        rw [← ofAdd_add]
        congr 1
        simp [map_mul, mul_add, Finset.sum_add_distrib] }
  have hφ_pow : ∀ u : ℚˣ, φ (u ^ q) = 1 := fun u ↦ by
    have hsum0 : (∑ i : Fin r, x i * Multiplicative.toAdd (ratValZMod q (p_emb i) (u ^ q))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [toAdd_ratValZMod_pow, mul_zero]
    change Multiplicative.ofAdd _ = 1
    rw [hsum0, ofAdd_zero]
  have hφ_b : ∀ b : B, Multiplicative.toAdd (φ (Units.mk0 (b.1 : ℚ)
      (Int.cast_ne_zero.mpr (hB0 b.1 b.2)))) ≠ 0 := fun b ↦ by
    change (∑ i : Fin r, x i * Multiplicative.toAdd
      (ratValZMod q (p_emb i) (Units.mk0 (b.1 : ℚ) (Int.cast_ne_zero.mpr (hB0 b.1 b.2))))) ≠ 0
    have hsum_eq : (∑ i : Fin r, x i * Multiplicative.toAdd
        (ratValZMod q (p_emb i) (Units.mk0 (b.1 : ℚ) (Int.cast_ne_zero.mpr (hB0 b.1 b.2))))) =
        ∑ i : Fin r, (hyperplaneExp q B i b.1 : ZMod q) * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toAdd_ratValZMod_int q (p_emb i) (hB0 b.1 b.2), hyperplaneExp_eq_factorization_mod,
        ZMod.natCast_mod, mul_comm]
    rw [hsum_eq]
    simpa [mem_associatedHyperplanes_iff] using hx b
  have : NeZero q := ⟨hq.ne_zero⟩
  let K := CyclotomicField q ℚ
  have : IsCyclotomicExtension {q} ℚ K := CyclotomicField.isCyclotomicExtension q ℚ
  have : HasEnoughRootsOfUnity K q := hasEnoughRootsOfUnity_cyclotomicField q
  let ζ : K := IsCyclotomicExtension.zeta q ℚ K
  have hζ : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q ℚ K
  let ζ_unit : rootsOfUnity q K := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  let toRoots : Multiplicative (ZMod q) →* rootsOfUnity q K :=
    { toFun := fun m ↦ ζ_unit ^ (Multiplicative.toAdd m).val
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ by
        rw [toAdd_mul, ← pow_add]
        have hmod : ((Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂ : ZMod q).val) =
            ((Multiplicative.toAdd m₁).val + (Multiplicative.toAdd m₂).val) % q :=
          ZMod.val_add _ _
        rw [hmod]
        conv_rhs =>
          rw [← Nat.mod_add_div ((Multiplicative.toAdd m₁).val +
            (Multiplicative.toAdd m₂).val) q, pow_add, pow_mul,
            show ζ_unit ^ q = 1 from Subtype.ext (Units.ext hζ.pow_eq_one),
            one_pow, mul_one] }
  have htoRoots_ne_one : ∀ {m : ZMod q}, m ≠ 0 → toRoots (Multiplicative.ofAdd m) ≠ 1 :=
    fun {m} hm heq ↦ by
      have h1 : ζ ^ m.val = 1 := by
        have := congrArg (fun u : rootsOfUnity q K ↦ ((u : Kˣ) : K)) heq
        simpa [toRoots, ζ_unit] using this
      have hdvd : q ∣ m.val := hζ.pow_eq_one_iff_dvd m.val |>.mp h1
      have hpos : 0 < m.val := Nat.pos_of_ne_zero fun h0 ↦ hm ((ZMod.val_eq_zero _).mp h0)
      exact Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt m) hdvd
  let ιK : ℚˣ →* Kˣ := Units.map (algebraMap ℚ K).toMonoidHom
  have hιK_inj : Function.Injective ιK :=
    Units.map_injective (FaithfulSMul.algebraMap_injective ℚ K)
  let uB : B → ℚˣ := fun b ↦ Units.mk0 (b.1 : ℚ) (Int.cast_ne_zero.mpr (hB0 b.1 b.2))
  let Δ₀ : Subgroup ℚˣ := Subgroup.closure (Set.range uB)
  let Δ : Subgroup Kˣ := Δ₀.map ιK
  have hΔ_eq : Δ = Subgroup.closure (Set.range (fun b : B ↦ ιK (uB b))) := by
    dsimp only [Δ, Δ₀]
    rw [MonoidHom.map_closure, ← Set.range_comp]
    rfl
  let P_K : Subgroup Kˣ := (powMonoidHom q : Kˣ →* Kˣ).range
  have : P_K.IsFiniteRelIndex Δ := by
    rw [hΔ_eq]; exact isFiniteRelIndex_closure_range hq.ne_zero (fun b : B ↦ ιK (uB b))
  let eΔ : Δ₀ ≃* Δ := Δ₀.equivMapOfInjective ιK hιK_inj
  let ψΔ : Δ →* rootsOfUnity q K := (toRoots.comp (φ.comp Δ₀.subtype)).comp eΔ.symm.toMonoidHom
  have hψΔ_ker : P_K.subgroupOf Δ ≤ ψΔ.ker := by
    rintro d hd
    rw [Subgroup.mem_subgroupOf] at hd
    rcases hd with ⟨α, hα⟩
    obtain ⟨u, rfl⟩ := eΔ.surjective d
    have hα_pow : (α : K) ^ q = algebraMap ℚ K (u.1 : ℚ) := by
      have h1 := congrArg (fun k : Kˣ ↦ (k : K)) hα
      change (α : K) ^ q = ((ιK u.1 : Kˣ) : K) at h1
      simpa [ιK] using h1
    obtain ⟨v, hv⟩ := exists_rat_pow_eq_of_cyclotomic_pow_eq hq u.1 hα_pow
    rw [MonoidHom.mem_ker]
    simp only [ψΔ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    change toRoots (φ (u.1 : ℚˣ)) = 1
    rw [← hv, hφ_pow v, map_one]
  let χ : Δ ⧸ P_K.subgroupOf Δ →* rootsOfUnity q K :=
    QuotientGroup.lift (P_K.subgroupOf Δ) ψΔ hψΔ_ker
  let E := AlgebraicClosure K
  have hroots : ∀ a ∈ Δ, ∃ y : E, y ^ q = algebraMap K E a :=
    fun a _ ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap K E a) hq.pos
  set M := TauCeti.kummerField E q Δ
  have hex : ∃ σ : M ≃ₐ[K] M, ∀ (a : Δ) (y : M), y ^ q = algebraMap K M (a : Kˣ) →
      σ y = ((χ (QuotientGroup.mk a) : Kˣ) : K) • y := by
    have : NeZero q := ⟨hq.ne_zero⟩
    have : (P_K.subgroupOf Δ).FiniteIndex := ⟨Subgroup.relIndex_ne_zero⟩
    have : FiniteDimensional K M := TauCeti.finiteDimensional_kummerField
    have : IsAbelianGalois K M := TauCeti.isAbelianGalois_kummerField
    have hinj : Function.Injective (algebraMap K M) := (algebraMap K M).injective
    choose r hr using fun a : Δ ↦ TauCeti.exists_pow_eq_kummerField hroots a a.2
    have hr0 : ∀ a : Δ, r a ≠ 0 := fun a h0 ↦ by
      have h := hr a
      rw [h0, zero_pow hq.ne_zero] at h
      exact (map_ne_zero_iff (algebraMap K M) hinj).mpr a.1.ne_zero h.symm
    have hunit : ∀ (σ : M ≃ₐ[K] M) (a : Δ),
        ∃ z : rootsOfUnity q K, algebraMap K M ((z : Kˣ) : K) = σ (r a) / r a := by
      intro σ a
      obtain ⟨u, hu⟩ := σ.exists_apply_eq_algebraMap_mul_of_pow_eq (hr a)
      have hu_div : algebraMap K M (u : K) = σ (r a) / r a := by
        rw [hu, mul_div_cancel_right₀ _ (hr0 a)]
      have hu_pow : u ^ q = 1 := by
        apply Units.ext; apply hinj
        rw [Units.val_pow_eq_pow_val, map_pow, hu_div, div_pow, ← map_pow, hr a,
          AlgEquiv.commutes, div_self (by simp), Units.val_one, map_one]
      exact ⟨⟨u, (mem_rootsOfUnity q u).mpr hu_pow⟩, hu_div⟩
    choose pairUnit hpairUnit using hunit
    let Φ (σ : M ≃ₐ[K] M) : Δ ⧸ P_K.subgroupOf Δ →* rootsOfUnity q K :=
      QuotientGroup.lift (P_K.subgroupOf Δ)
        { toFun := pairUnit σ
          map_one' := by
            apply Subtype.ext; apply Units.ext; apply hinj
            rw [hpairUnit, OneMemClass.coe_one, Units.val_one, map_one]
            exact σ.apply_div_self_eq_one_of_pow_eq (n := q) (c := 1) (by simp [hr])
          map_mul' := fun a b ↦ by
            apply Subtype.ext; apply Units.ext; apply hinj
            rw [Subgroup.coe_mul, Units.val_mul, map_mul, hpairUnit, hpairUnit, hpairUnit]
            exact σ.apply_div_self_eq_mul_of_pow_eq (n := q) (by simp [mul_pow, hr]) }
        fun a ha ↦ by
          obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 ha
          apply Subtype.ext; apply Units.ext; apply hinj
          dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
          rw [hpairUnit, OneMemClass.coe_one, Units.val_one, map_one]
          exact σ.apply_div_self_eq_one_of_pow_eq (n := q) (c := c) (by simp [hr, ← hc, M])
    have hΦ_inj : Function.Injective Φ := by
      intro σ τ h
      apply AlgEquiv.coe_toAlgHom_injective
      refine IntermediateField.algHom_ext_of_eq_adjoin K TauCeti.kummerField_def
        fun x ⟨a, ha, hx⟩ ↦ ?_
      let y : M := ⟨x, TauCeti.mem_kummerField_of_pow_eq ha hx⟩
      have hy : y ^ q = algebraMap K M a := Subtype.ext (by simpa using hx)
      have hy0 : y ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hq.ne_zero] at hy
        exact (map_ne_zero_iff (algebraMap K M) hinj).mpr a.ne_zero hy.symm
      have hpair_eq : pairUnit σ ⟨a, ha⟩ = pairUnit τ ⟨a, ha⟩ :=
        DFunLike.congr_fun h (QuotientGroup.mk (⟨a, ha⟩ : Δ))
      have hdiv_r : σ (r ⟨a, ha⟩) / r ⟨a, ha⟩ = τ (r ⟨a, ha⟩) / r ⟨a, ha⟩ := by
        rw [← hpairUnit, ← hpairUnit, hpair_eq]
      have hpow : y ^ q = r ⟨a, ha⟩ ^ q := hy.trans (hr ⟨a, ha⟩).symm
      have hdiv_y : σ y / y = τ y / y := by
        rw [σ.apply_div_self_eq_of_pow_eq hpow, τ.apply_div_self_eq_of_pow_eq hpow, hdiv_r]
      exact (div_left_inj₀ hy0).mp hdiv_y
    let emb : (Δ ⧸ P_K.subgroupOf Δ →* rootsOfUnity q K) → (Δ ⧸ P_K.subgroupOf Δ →* K) :=
      fun ψ ↦ ((Units.coeHom K).comp (rootsOfUnity q K).subtype).comp ψ
    have hemb_inj : Function.Injective emb := fun ψ₁ ψ₂ h ↦ by
      apply MonoidHom.ext; intro d
      exact Subtype.ext (Units.ext (DFunLike.congr_fun h d))
    have : Finite (Δ ⧸ P_K.subgroupOf Δ →* rootsOfUnity q K) :=
      Finite.of_injective emb hemb_inj
    have hcard_le :
        Nat.card (Δ ⧸ P_K.subgroupOf Δ →* rootsOfUnity q K) ≤ Nat.card (M ≃ₐ[K] M) := by
      calc Nat.card (Δ ⧸ P_K.subgroupOf Δ →* rootsOfUnity q K)
          ≤ Nat.card (Δ ⧸ P_K.subgroupOf Δ →* K) := Nat.card_le_card_of_injective emb hemb_inj
        _ ≤ Nat.card (Δ ⧸ P_K.subgroupOf Δ) := TauCeti.natCard_monoidHom_le _ _
        _ = P_K.relIndex Δ := rfl
        _ = Module.finrank K M := (TauCeti.finrank_kummerField hroots).symm
        _ = Nat.card (M ≃ₐ[K] M) := (IsGalois.card_aut_eq_finrank K M).symm
    have hΦ_surj : Function.Surjective Φ := by
      have := Fintype.ofFinite (M ≃ₐ[K] M)
      have := Fintype.ofFinite (Δ ⧸ P_K.subgroupOf Δ →* rootsOfUnity q K)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_le
      exact ((Fintype.bijective_iff_injective_and_card Φ).mpr
        ⟨hΦ_inj, le_antisymm (Fintype.card_le_of_injective Φ hΦ_inj) hcard_le⟩).2
    obtain ⟨σ, hσ⟩ := hΦ_surj χ
    refine ⟨σ, fun a y hy ↦ ?_⟩
    have hy0 : y ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hq.ne_zero] at hy
      exact (map_ne_zero_iff (algebraMap K M) hinj).mpr a.1.ne_zero hy.symm
    have hdiv : σ y / y = algebraMap K M ((χ (QuotientGroup.mk a) : Kˣ) : K) := by
      rw [σ.apply_div_self_eq_of_pow_eq (hy.trans (hr a).symm), ← hpairUnit, ← hσ]
      rfl
    rw [Algebra.smul_def, ← hdiv, div_mul_cancel₀ _ hy0]
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hsplit : (((qthPowerPoly q B).map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).Splits := by
    refine splits_qthPowerPoly_of_isPrimitiveRoot B (hζ.map_of_injective
      (FaithfulSMul.algebraMap_injective K M)) fun b hb ↦ ?_
    have hd_mem : ιK (uB ⟨b, hb⟩) ∈ Δ := Subgroup.mem_map_of_mem ιK
      (Subgroup.subset_closure ⟨⟨b, hb⟩, rfl⟩)
    obtain ⟨y, hy⟩ := TauCeti.exists_pow_eq_kummerField hroots (ιK (uB ⟨b, hb⟩)) hd_mem
    refine ⟨y, ?_⟩
    rw [hy]
    simp [ιK, uB]
  have hnot := not_containsQthPowerModAlmostAllPrimes_of_exists_algEquiv hq.ne_zero h0B M hsplit
    (σ₀.restrictScalars ℚ) fun y hy_fix ↦ ?_
  · exact hnot hmod
  · obtain ⟨b, hbB, hy_pow⟩ := exists_mem_pow_eq_of_mem_rootSet_qthPowerPoly y
    let d : Δ := ⟨ιK (uB ⟨b, hbB⟩), Subgroup.mem_map_of_mem ιK
      (Subgroup.subset_closure ⟨⟨b, hbB⟩, rfl⟩)⟩
    have hy_pow' : (y : M) ^ q = algebraMap K M (d : Kˣ) := by
      rw [hy_pow]
      simp [d, ιK, uB]
    have hsmul := hσ₀ d y hy_pow'
    have hpair_ne1 : χ (QuotientGroup.mk d) ≠ 1 := by
      change ψΔ d ≠ 1
      have heΔ : eΔ.symm d = ⟨uB ⟨b, hbB⟩, Subgroup.subset_closure ⟨⟨b, hbB⟩, rfl⟩⟩ :=
        eΔ.symm_apply_eq.mpr rfl
      change toRoots (φ ((eΔ.symm d).1 : ℚˣ)) ≠ 1
      rw [heΔ, ← ofAdd_toAdd (φ (uB ⟨b, hbB⟩))]
      exact htoRoots_ne_one (hφ_b ⟨b, hbB⟩)
    have hpairK_ne1 : ((χ (QuotientGroup.mk d) : Kˣ) : K) ≠ 1 := fun h1 ↦
      hpair_ne1 (Subtype.ext (Units.ext h1))
    have hy_ne0 : (y : M) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hq.ne_zero] at hy_pow
      exact hB0 b hbB (Int.cast_eq_zero.mp hy_pow.symm)
    have hy_eq : ((χ (QuotientGroup.mk d) : Kˣ) : K) • (y : M) = (y : M) :=
      hsmul.symm.trans (by simpa using hy_fix)
    rw [Algebra.smul_def, mul_eq_right₀ hy_ne0,
      ← map_one (algebraMap K M), (FaithfulSMul.algebraMap_injective K M).eq_iff] at hy_eq
    exact hpairK_ne1 hy_eq

/-- **Local-global equivalence with hyperplane coverings (odd `q`).** For an odd prime `q` and a
finite subset `B` of integers containing no perfect `q`-th power, `B` contains a `q`-th power
modulo almost every prime if and only if `associatedHyperplanes q B` forms a covering by
hyperplanes of `𝔽_q^r`. -/
theorem containsQthPowerModAlmostAllPrimes_iff_isHyperplaneCovering {q : ℕ} [Fact q.Prime]
    (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, ¬ IsPerfectPow q b) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
      IsHyperplaneCovering q (radQPrimeFactors q B).card (associatedHyperplanes q B) := by
  have hq : q.Prime := Fact.out
  have h0B : (0 : ℤ) ∉ B := fun h0 ↦ ne_zero_of_not_isPerfectPow hq.ne_zero (hB 0 h0) rfl
  refine ⟨containsQthPowerModAlmostAllPrimes_implies_isHyperplaneCovering hq_odd hB,
    fun hcov ↦ ?_⟩
  exact containsQthPowerModAlmostAllPrimes_of_forall_prime <|
    gal_fixes_rootSet_implies_forall_prime hq.ne_zero h0B <|
      weights_ratioPow_implies_gal_fixes_rootSet hq hB <|
        hyperplane_covering_implies_weights_ratioPow hq_odd hB hcov

/-- **Weighted Skałba criterion with disjoint subsets (odd `q`).** For an odd prime `q` and a
finite subset `B` of integers containing no perfect `q`-th power, `B` contains a `q`-th power
modulo almost every prime if and only if for every integer weight vector `c : ℤ → ℤ`, there exist
disjoint subsets `A₁, A₂ ⊆ B` with `|A₁| ≢ |A₂| (mod q)` and
`∏_{a ∈ A₁} a^{c(a)} = g^q ∏_{b ∈ A₂} b^{c(b)}` for some nonzero `g : ℚ`. -/
theorem containsQthPowerModAlmostAllPrimes_iff_forall_weights_ratioPow {q : ℕ} (hq : q.Prime)
    (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, ¬ IsPerfectPow q b) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
      ∀ c : ℤ → ℤ, ∃ A₁ ⊆ B, ∃ A₂ ⊆ B, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
        ∃ g : ℚ, g ≠ 0 ∧ (∏ a ∈ A₁, (a : ℚ) ^ (c a)) = g ^ q * (∏ b ∈ A₂, (b : ℚ) ^ (c b)) := by
  have : Fact q.Prime := ⟨hq⟩
  have h0B : (0 : ℤ) ∉ B := fun h0 ↦ ne_zero_of_not_isPerfectPow hq.ne_zero (hB 0 h0) rfl
  refine ⟨fun hmod ↦ hyperplane_covering_implies_weights_ratioPow hq_odd hB
      ((containsQthPowerModAlmostAllPrimes_iff_isHyperplaneCovering hq_odd hB).mp hmod),
    fun hrat ↦ containsQthPowerModAlmostAllPrimes_of_forall_prime <|
      gal_fixes_rootSet_implies_forall_prime hq.ne_zero h0B <|
        weights_ratioPow_implies_gal_fixes_rootSet hq hB hrat⟩

/-- **Weighted Skałba criterion over general subsets (odd `q`).** For an odd prime `q` and a finite
subset `B` of integers containing no perfect `q`-th power, `B` contains a `q`-th power modulo
almost every prime if and only if for every integer weight vector `c : ℤ → ℤ`, there exist subsets
`A₁, A₂ ⊆ B` with `|A₁| ≢ |A₂| (mod q)` and `∏_{a ∈ A₁} a^{c(a)} = g^q ∏_{b ∈ A₂} b^{c(b)}` for
some nonzero `g : ℚ`. -/
theorem containsQthPowerModAlmostAllPrimes_iff_forall_weights_exists_ratioPow {q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, ¬ IsPerfectPow q b) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
      ∀ c : ℤ → ℤ, ∃ A₁ ⊆ B, ∃ A₂ ⊆ B, ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
        ∃ g : ℚ, g ≠ 0 ∧ (∏ a ∈ A₁, (a : ℚ) ^ (c a)) = g ^ q * (∏ b ∈ A₂, (b : ℚ) ^ (c b)) := by
  classical
  rw [containsQthPowerModAlmostAllPrimes_iff_forall_weights_ratioPow hq hq_odd hB]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨A₁, hA₁, A₂, hA₂, _, hmod, g, hg, hrat⟩ := h c
    exact ⟨A₁, hA₁, A₂, hA₂, hmod, g, hg, hrat⟩
  · obtain ⟨A₁, hA₁, A₂, hA₂, hmod, g, hg, hrat⟩ := h c
    have hB0 : ∀ b ∈ B, (b : ℚ) ≠ 0 := fun b hb ↦
      Int.cast_ne_zero.mpr (ne_zero_of_not_isPerfectPow hq.ne_zero (hB b hb))
    have hI_ne : (∏ x ∈ A₁ ∩ A₂, (x : ℚ) ^ (c x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦
        zpow_ne_zero _ (hB0 x (hA₁ (Finset.mem_inter.mp hx).1))
    have hcard1 : (A₁ \ A₂).card + (A₁ ∩ A₂).card = A₁.card :=
      Finset.card_sdiff_add_card_inter A₁ A₂
    have hcard2 : (A₂ \ A₁).card + (A₁ ∩ A₂).card = A₂.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter A₂ A₁
    have hdisj : Disjoint (A₁ \ A₂) (A₂ \ A₁) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    refine ⟨A₁ \ A₂, Finset.sdiff_subset.trans hA₁, A₂ \ A₁, Finset.sdiff_subset.trans hA₂,
      hdisj, fun hmod' ↦ hmod ?_, g, hg, ?_⟩
    · rw [← hcard1, ← hcard2]
      exact hmod'.add_right _
    · apply mul_right_cancel₀ hI_ne
      have hs1 : A₁ \ (A₁ ∩ A₂) = A₁ \ A₂ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hs2 : A₂ \ (A₁ ∩ A₂) = A₂ \ A₁ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hp1 : (∏ a ∈ A₁ \ A₂, (a : ℚ) ^ (c a)) * (∏ x ∈ A₁ ∩ A₂, (x : ℚ) ^ (c x)) =
          ∏ a ∈ A₁, (a : ℚ) ^ (c a) := by
        rw [← hs1]; exact Finset.prod_sdiff Finset.inter_subset_left
      have hp2 : (∏ b ∈ A₂ \ A₁, (b : ℚ) ^ (c b)) * (∏ x ∈ A₁ ∩ A₂, (x : ℚ) ^ (c x)) =
          ∏ b ∈ A₂, (b : ℚ) ^ (c b) := by
        rw [← hs2]; exact Finset.prod_sdiff Finset.inter_subset_right
      rw [hp1, mul_assoc, hp2, hrat]

/-- **Almost-every-prime vs. every-prime equivalence (all primes `q`).** For any prime `q` and any
finite subset `B` of `ℤ`, `B` contains a `q`-th power modulo almost every prime if and only if `B`
contains a `q`-th power modulo every prime. -/
theorem containsQthPowerModAlmostAllPrimes_iff_forall_prime {q : ℕ} (hq : q.Prime) (B : Finset ℤ) :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
      ∀ p : ℕ, p.Prime → ContainsQthPowerMod q p (B : Set ℤ) := by
  refine ⟨fun hmod ↦ ?_, containsQthPowerModAlmostAllPrimes_of_forall_prime⟩
  by_cases hex : ∃ b ∈ B, IsPerfectPow q b
  · exact fun _ _ ↦ containsQthPowerMod_of_exists_isPerfectPow hex
  · push Not at hex
    have h0B : (0 : ℤ) ∉ B := fun h0 ↦ ne_zero_of_not_isPerfectPow hq.ne_zero (hex 0 h0) rfl
    have hgal : ∀ σ : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Gal,
        ∃ α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).rootSet
          ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField,
          σ (α : ((qthPowerPoly q B).map (Int.castRingHom ℚ)).SplittingField) = α :=
      (containsQthPowerModAlmostAllPrimes_iff_forall_gal_exists_rootSet hq B).mp hmod
    exact gal_fixes_rootSet_implies_forall_prime hq.ne_zero h0B hgal

/-- **Disjoint unit-weight `q`-th power ratio criterion (odd `q`).** If an odd prime `q` and a
finite subset `D` containing no perfect `q`-th power satisfy
`ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ)`, then there exist disjoint `A₁, A₂ ⊆ D` with
`|A₁| ≢ |A₂| (mod q)` and `∏_{a ∈ A₁} a = g ^ q * ∏_{b ∈ A₂} b` for some nonzero `g : ℚ`. -/
theorem exists_disjoint_ratioPow_of_containsQthPowerModAlmostAllPrimes {q : ℕ} (hq : q.Prime)
    (hq_odd : Odd q) {D : Finset ℤ} (hD : ∀ d ∈ D, ¬ IsPerfectPow q d)
    (hmod : ContainsQthPowerModAlmostAllPrimes q (D : Set ℤ)) :
    ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
      ∃ g : ℚ, g ≠ 0 ∧ (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ)) := by
  obtain ⟨A₁, hA₁D, A₂, hA₂D, hdisj, hmod', g, hg, hrat⟩ :=
    ((containsQthPowerModAlmostAllPrimes_iff_forall_weights_ratioPow hq hq_odd hD).mp hmod)
      (fun _ ↦ 1)
  refine ⟨A₁, hA₁D, A₂, hA₂D, hdisj, hmod', g, hg, ?_⟩
  simpa using hrat

end Papers.arxiv_2308_13167
