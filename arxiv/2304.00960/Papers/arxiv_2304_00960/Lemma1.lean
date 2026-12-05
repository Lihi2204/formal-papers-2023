module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihong He, Xiaoxia Wang, "Two curious
   q-supercongruences and their extensions", arXiv:2304.00960, https://arxiv.org/abs/2304.00960,
   DOI: https://doi.org/10.1515/forum-2023-0164. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00960.Bridge
import PaperLib.Analysis.QCalculus.KarlssonMinton

/-!
# Section 2 Lemma 2.1: Tail Truncation, Creative Microscoping, and $q$-Congruences

Formalization of Lemma 2.1 (, `(2.1)`--`(2.2)`) and its proof ingredients
`(2.3)`--`(2.8)` (`\eqref{eq:equality of lemma1}`,
`\eqref{eq:parametric form of equality of lemma1}`, `\eqref{d odd}`, `\eqref{polynomial}`) from
Section 2 of He and Wang (`arXiv:2304.00960`), *Two curious $q$-supercongruences and their
extensions*.

## Main declarations

* `Papers.arxiv_2304_00960.lemma_one_tail_modEq_zero`: vanishing of tail summands modulo
  $\Phi_n(q)^2$ for $n - (n + r)/d \le k < n$.
* `Papers.arxiv_2304_00960.lemmaOneParamTerm`, `_def`, `_one`, `_inv`: parametric shifted summand
  over an arbitrary field using `QCalculus.qPochhammerZ`, its $a = 1$ specialization, and its
  $a \leftrightarrow a^{-1}$ symmetry.
* `Papers.arxiv_2304_00960.lemma_one_param_sum_neg_eq_zero`,
  `Papers.arxiv_2304_00960.lemma_one_param_sum_pos_eq_zero`: vanishing at $a = q^{\pm n}$ via
  Andrews' $q$-binomial polynomial vanishing theorem.
* `Papers.arxiv_2304_00960.lemma_one_param_modEq`, `lemma_one_odd_param_modEq`,
  `lemma_one_odd_odd_param_modEq`: `RatFunc.QModEq` congruences modulo $(1 - a q^n)(a - q^n)$ over
  $\mathbb{Q}(q)(a)$.
* `Papers.arxiv_2304_00960.lemma_one_shifted_modEq_zero`, `lemma_one`, `lemma_one_r_one`:
  negative-shift `RatFunc.QModEq` congruence modulo $\Phi_n(q)^2$ and the full truncated
  congruences.

## Source correspondence

* `main.tex`:
  - Lemma 2.1 (, `(2.1)` / `\eqref{eq:lemma1}`, `(2.2)` / `\eqref{r=1}`,
    `main.tex:183-195`): `lemma_one`, `lemma_one_r_one`.
  - Tail truncation (`main.tex:197`): `lemma_one_tail_modEq_zero`.
  - Negative-shift congruence `(2.3)` (`\eqref{eq:equality of lemma1}`, `main.tex:203-204`):
    `lemma_one_shifted_modEq_zero`.
  - Parametric congruences `(2.4)` (`\eqref{eq:parametric form of equality of lemma1}`,
    `main.tex:208-215`) and `(2.5)` (`\eqref{d odd}`, `main.tex:217-225`):
    `lemma_one_odd_param_modEq`, `lemma_one_odd_odd_param_modEq`.
  - Polynomial vanishing `(2.6)` (`\eqref{polynomial}`, `main.tex:231-269`):
    `lemma_one_param_sum_neg_eq_zero`, `lemma_one_param_sum_pos_eq_zero`.
-/

public section

namespace Papers.arxiv_2304_00960

open PaperLib

/-! ### Arithmetic, coprimality, and tail truncation -/

section TailTruncation

private lemma div_add_of_modEq {d r n : ℕ} (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    d * ((n + r) / d) = n + r :=
  Nat.mul_div_cancel' <| Int.natCast_dvd_natCast.mp <| by
    simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hn_mod.symm

private lemma coprime_of_modEq {d r n : ℕ} (hcop : d.Coprime r)
    (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) : d.Coprime n :=
  Nat.coprime_of_dvd fun _ hp hpd hpn ↦ hp.not_dvd_one <| hcop ▸ Nat.dvd_gcd hpd
    ((Nat.dvd_add_right hpn).mp (hpd.trans ⟨(n + r) / d, (div_add_of_modEq hn_mod).symm⟩))

private lemma bounds_of_lemma_one {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n) :
    0 < d ∧ 2 ≤ (n + r) / d ∧ (n + r) / d + 4 < n ∧
      (n - 1 - (n + r) / d) + 1 = n - (n + r) / d := by
  have hmul := div_add_of_modEq hn_mod
  have hm2 : 2 ≤ (n + r) / d := by
    by_contra h; have := Nat.mul_le_mul_left d (show (n + r) / d ≤ 1 by omega); omega
  have hlt : (n + r) / d + 4 < n := Nat.lt_of_mul_lt_mul_left (a := d) <| by
    have : d + 3 ≤ n ∧ 4 ≤ d := by omega
    zify [show 1 ≤ d by omega]; zify at hmul; nlinarith
  exact ⟨by omega, hm2, hlt, by omega⟩

private lemma not_dvd_r_and_sub {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hn_ge : 2 * d - r ≤ n) : ¬ (n : ℤ) ∣ (r : ℤ) ∧ ¬ (n : ℤ) ∣ (r : ℤ) - (d : ℤ) :=
  ⟨fun h ↦ by have := Int.le_of_dvd (by omega) h; omega,
   fun h ↦ by have := Int.le_of_dvd (by omega) (dvd_neg.mpr h); omega⟩

private lemma x_zpow_mul_pow (a b : ℤ) (j : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ a * ((RatFunc.X : RatFunc ℚ) ^ b) ^ j =
      (RatFunc.X : RatFunc ℚ) ^ (a + b * j) := by
  rw [← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ b) j, ← zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]

private lemma isQLocalAt_one_sub_X_zpow (n : ℕ) (z : ℤ) :
    RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℚ) (1 - (RatFunc.X : RatFunc ℚ) ^ z) :=
  (RatFunc.isQLocalAt_one _).sub
    (RatFunc.isQLocalAt_iff_isCoprime_denom.mpr (isCoprime_cyclotomic_X_zpow n z).2.symm)

private lemma isQLocalAt_qPochhammer_zpow (n d k : ℕ) (a : ℤ) :
    RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℚ) (TauCeti.qPochhammer
      ((RatFunc.X : RatFunc ℚ) ^ a) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k) := by
  rw [TauCeti.qPochhammer_def]
  exact RatFunc.IsQLocalAt.prod _ fun _ _ ↦
    x_zpow_mul_pow _ _ _ ▸ isQLocalAt_one_sub_X_zpow n _

private lemma qPochhammer_base_ne_zero {d : ℕ} (hd : 0 < d) (len : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
      ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) len ≠ 0 :=
  qPochhammer_X_zpow_ne_zero fun i _ h0 ↦ by
    have := mul_nonneg (Int.natCast_pos.mpr hd).le (Int.natCast_nonneg i); omega

/-- Tail truncation: for `0 < r`, `3 + r ≤ d`, `d.Coprime r`, `n ≥ 2 * d - r` with
`n ≡ -r (mod d)`, and `n - (n + r) / d ≤ k < n`, the `k`-th summand of the series is
congruent to `0` modulo `cyclotomic n ℚ ^ 2`. -/
theorem lemma_one_tail_modEq_zero {d r n k : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    (hk_ge : n - (n + r) / d ≤ k) (hk_lt : k < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      ((TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - r - 1) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (r : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ r *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
      TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
        ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d) 0 := by
  let q : RatFunc ℚ := RatFunc.X
  set Q : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ (d : ℤ); set P := Polynomial.cyclotomic n ℚ
  obtain ⟨hd0, _, hlt, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  have hmul := div_add_of_modEq hn_mod; have hdn := coprime_of_modEq hcop hn_mod
  set j₀ := n - 1 - (n + r) / d; have hj₀_lt : j₀ < k := by omega
  have hexp : d + r + d * j₀ = (d - 1) * n := by
    have h1 : j₀ + (n + r) / d + 1 = n := by omega
    zify [show 1 ≤ d by omega]; zify at hmul h1; nlinarith
  let F : RatFunc ℚ := 1 - q ^ (((d - 1) * n : ℕ) : ℤ)
  have hfac : TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) Q k =
      F * ∏ j ∈ (Finset.range k).erase j₀, (1 - q ^ ((d + r : ℕ) : ℤ) * Q ^ j) := by
    rw [TauCeti.qPochhammer_def, ← Finset.mul_prod_erase (Finset.range k) _
      (Finset.mem_range.mpr hj₀_lt), x_zpow_mul_pow,
      show ((d + r : ℕ) : ℤ) + (d : ℤ) * (j₀ : ℤ) = (((d - 1) * n : ℕ) : ℤ) by
        exact_mod_cast hexp]
  set R : RatFunc ℚ := F ^ (d - r - 3) *
    (∏ j ∈ (Finset.range k).erase j₀, (1 - q ^ ((d + r : ℕ) : ℤ) * Q ^ j)) ^ (d - r - 1) *
    TauCeti.qPochhammer (q ^ (r : ℤ)) Q k ^ r *
    TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) Q k * Q ^ k * (TauCeti.qPochhammer Q Q k ^ d)⁻¹
  have hterm_eq : (TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) Q k ^ (d - r - 1) *
      TauCeti.qPochhammer (q ^ (r : ℤ)) Q k ^ r *
      TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) Q k * Q ^ k) /
      TauCeti.qPochhammer Q Q k ^ d = F ^ 2 * R := by
    rw [hfac, mul_pow, show F ^ (d - r - 1) = F ^ 2 * F ^ (d - r - 3) by
      rw [← pow_add, show 2 + (d - r - 3) = d - r - 1 by omega]]
    dsimp only [R]; rw [div_eq_mul_inv]; ring
  have hsq : RatFunc.QModEq (P ^ 2) (F ^ 2) 0 := by
    have hdvd1 : P ∣ 1 - (Polynomial.X : Polynomial ℚ) ^ ((d - 1) * n) := by
      have hcyc := (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ).neg_right; rw [neg_sub] at hcyc
      rw [mul_comm (d - 1) n, pow_mul, ← QAnalogue.one_sub_mul_qInt]
      exact dvd_mul_of_dvd_left hcyc _
    exact qModEq_of_eq_div one_ne_zero (pow_dvd_pow_of_dvd hdvd1 2) isCoprime_one_right
      (by simp [F, q, RatFunc.algebraMap_X]; norm_cast)
  have hden_loc : RatFunc.IsQLocalAt (P ^ 2) R :=
    (RatFunc.isQLocalAt_pow_iff (by decide : 1 ≤ 2)).mpr <| by
      have hb := isCoprime_cyclotomic_qPochhammer_base hdn hk_lt
      have hbase_inv : RatFunc.IsQLocalAt P (TauCeti.qPochhammer Q Q k)⁻¹ :=
        RatFunc.IsQLocalAt.inv (RatFunc.num_ne_zero (qPochhammer_base_ne_zero hd0 k)) hb.1.symm
      refine ((((((isQLocalAt_one_sub_X_zpow n (((d - 1) * n : ℕ) : ℤ)).pow _).mul
        ((RatFunc.IsQLocalAt.prod _ fun _ _ ↦
          x_zpow_mul_pow _ _ _ ▸ isQLocalAt_one_sub_X_zpow n _).pow _)).mul
        ((isQLocalAt_qPochhammer_zpow n d k (r : ℤ)).pow _)).mul
        (isQLocalAt_qPochhammer_zpow n d k ((r : ℤ) - (d : ℤ)))).mul
        (by
          rw [← zpow_natCast Q k, ← zpow_mul q]
          exact RatFunc.isQLocalAt_iff_isCoprime_denom.mpr
            (isCoprime_cyclotomic_X_zpow n _).2.symm)).mul
        (by rw [← inv_pow]; exact hbase_inv.pow d)
  rw [hterm_eq]; simpa only [zero_mul] using hsq.mul_right hden_loc

end TailTruncation

/-! ### Parametric generalizations `(2.4)`--`(2.5)` and $a \leftrightarrow a^{-1}$ symmetry -/

section Parametric

/-- Parametric `k`-th summand of the negative-shift series with base `q` and parameter `a`
over a field `K`, associated with a subset `S ⊆ Finset.Icc 1 (d - 2)`. -/
@[expose] noncomputable def lemmaOneParamTerm {K : Type*} [Field K] (q a : K)
    (d r : ℕ) (S : Finset ℕ) (k : ℕ) : K :=
  ((∏ j ∈ Finset.range d \ S, TauCeti.qPochhammer
      (a ^ ((d : ℤ) - 2 * j - 1) * q ^ ((d + r : ℕ) : ℤ))
      (q ^ (d : ℤ)) k) *
    (∏ j ∈ S, QCalculus.qPochhammerZ
      (a ^ ((d : ℤ) - 2 * j - 1) * q ^ ((d + r : ℕ) : ℤ))
      (q ^ (d : ℤ)) ((k : ℤ) - 2)) *
    (1 - q ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ))) ^ r *
    (q ^ (d : ℤ)) ^ k) /
  (TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k *
    ∏ j ∈ Finset.Icc 1 (d - 1), TauCeti.qPochhammer
      (a ^ ((d : ℤ) - 2 * j) * q ^ (d : ℤ))
      (q ^ (d : ℤ)) k)

/-- Definitional equation for `lemmaOneParamTerm`. -/
theorem lemmaOneParamTerm_def {K : Type*} [Field K] (q a : K)
    (d r : ℕ) (S : Finset ℕ) (k : ℕ) :
    lemmaOneParamTerm q a d r S k =
      ((∏ j ∈ Finset.range d \ S, TauCeti.qPochhammer
          (a ^ ((d : ℤ) - 2 * j - 1) * q ^ ((d + r : ℕ) : ℤ))
          (q ^ (d : ℤ)) k) *
        (∏ j ∈ S, QCalculus.qPochhammerZ
          (a ^ ((d : ℤ) - 2 * j - 1) * q ^ ((d + r : ℕ) : ℤ))
          (q ^ (d : ℤ)) ((k : ℤ) - 2)) *
        (1 - q ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ))) ^ r *
        (q ^ (d : ℤ)) ^ k) /
      (TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k *
        ∏ j ∈ Finset.Icc 1 (d - 1), TauCeti.qPochhammer
          (a ^ ((d : ℤ) - 2 * j) * q ^ (d : ℤ))
          (q ^ (d : ℤ)) k) := rfl

/-- Specialization of `lemmaOneParamTerm` at `a = 1` for `1 ≤ d` and `S ⊆ Finset.Icc 1 (d - 2)`
with `S.card = r + 1`. -/
theorem lemmaOneParamTerm_one {K : Type*} [Field K] (q : K) {d r : ℕ} (hd : 1 ≤ d)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 (d - 2)) (hS_card : S.card = r + 1) (k : ℕ) :
    lemmaOneParamTerm q 1 d r S k =
      (TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) (q ^ (d : ℤ)) k ^ (d - r - 1) *
        QCalculus.qPochhammerZ (q ^ ((d + r : ℕ) : ℤ)) (q ^ (d : ℤ)) ((k : ℤ) - 2) ^ (r + 1) *
        (1 - q ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ))) ^ r * (q ^ (d : ℤ)) ^ k) /
      TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k ^ d := by
  have hcard : (Finset.range d \ S).card = d - r - 1 := by
    rw [Finset.card_sdiff_of_subset fun j hj ↦ Finset.mem_range.mpr
      (by have := (Finset.mem_Icc.mp (hS_sub hj)).2; omega), Finset.card_range, hS_card]; omega
  rw [lemmaOneParamTerm]
  simp only [one_zpow, one_mul, Finset.prod_const, hcard, hS_card, Nat.card_Icc,
    Nat.add_sub_cancel]
  congr 1; rw [← pow_succ', Nat.sub_add_cancel hd]

private noncomputable def lemmaOneTermNum (d r : ℕ) (S : Finset ℕ) (k : ℕ) :
    Polynomial (RatFunc ℚ) :=
  (∏ j ∈ Finset.range d \ S, (qZPochhammerPair ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
      ((d : ℤ) - 2 * j - 1) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k).1) *
    (∏ j ∈ S, (qZPochhammerPair ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
      ((d : ℤ) - 2 * j - 1) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((k : ℤ) - 2)).1) *
    (∏ j ∈ Finset.Icc 1 (d - 1), (qZPochhammerPair ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
      ((d : ℤ) - 2 * j) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k).2) *
    Polynomial.C ((1 - (RatFunc.X : RatFunc ℚ) ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ))) ^ r *
      ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k)

private noncomputable def lemmaOneTermDen (d r : ℕ) (S : Finset ℕ) (k : ℕ) :
    Polynomial (RatFunc ℚ) :=
  (∏ j ∈ Finset.range d \ S, (qZPochhammerPair ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
      ((d : ℤ) - 2 * j - 1) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k).2) *
    (∏ j ∈ S, (qZPochhammerPair ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
      ((d : ℤ) - 2 * j - 1) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((k : ℤ) - 2)).2) *
    (∏ j ∈ Finset.Icc 1 (d - 1), (qZPochhammerPair ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
      ((d : ℤ) - 2 * j) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k).1) *
    Polynomial.C (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
      ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k)

private lemma eval₂_prod {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (s : Finset ι) (g : ι → Polynomial R) :
    (∏ i ∈ s, g i).eval₂ f x = ∏ i ∈ s, (g i).eval₂ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Polynomial.eval₂_mul, ih]

private lemma eval₂_C_X_eq_algebraMap (p : Polynomial (RatFunc ℚ)) :
    p.eval₂ RatFunc.C (RatFunc.X : RatFunc (RatFunc ℚ)) =
      algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private lemma lemmaOneTerm_eval₂_div {L : Type*} [Field L] (f : RatFunc ℚ →+* L)
    (d r : ℕ) (S : Finset ℕ) (k : ℕ) {a : L} (ha : a ≠ 0) :
    (lemmaOneTermNum d r S k).eval₂ f a / (lemmaOneTermDen d r S k).eval₂ f a =
      lemmaOneParamTerm (f RatFunc.X) a d r S k := by
  have hmap : ∀ c Q m, f (TauCeti.qPochhammer c Q m) = TauCeti.qPochhammer (f c) (f Q) m :=
    fun _ _ _ ↦ by
      simp only [TauCeti.qPochhammer_def, map_prod, map_sub, map_one, map_mul, map_pow]
  simp only [lemmaOneTermNum, lemmaOneTermDen, lemmaOneParamTerm, Polynomial.eval₂_mul,
    eval₂_prod, Polynomial.eval₂_C]
  rw [← div_mul_div_comm, ← div_mul_div_comm, ← div_mul_div_comm,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  simp_rw [qZPochhammerPair_eval₂ f _ _ ha, QCalculus.qPochhammerZ_natCast]
  conv_lhs =>
    arg 1; arg 2; arg 2; intro j
    rw [← inv_div ((qZPochhammerPair _ _ _ _).1.eval₂ f a),
      qZPochhammerPair_eval₂ f _ _ ha, QCalculus.qPochhammerZ_natCast]
  rw [Finset.prod_inv_distrib]
  simp only [map_mul, map_pow, map_sub, map_one, map_zpow₀, hmap]
  ring

private lemma lemmaOneTerm_eval_div (d r : ℕ) (S : Finset ℕ) (k : ℕ) {a : RatFunc ℚ}
    (ha : a ≠ 0) :
    (lemmaOneTermNum d r S k).eval a / (lemmaOneTermDen d r S k).eval a =
      lemmaOneParamTerm (RatFunc.X : RatFunc ℚ) a d r S k := by
  simpa only [Polynomial.eval₂_id, RingHom.id_apply] using
    lemmaOneTerm_eval₂_div (RingHom.id (RatFunc ℚ)) d r S k ha

private lemma prod_bij_invol {α : Type*} [CommMonoid α] (T : Finset ℕ) (g : ℕ → ℕ)
    (f₁ f₂ : ℕ → α) (hg_mem : ∀ j ∈ T, g j ∈ T) (hg_inv : ∀ j ∈ T, g (g j) = j)
    (hf : ∀ j ∈ T, f₁ j = f₂ (g j)) : ∏ j ∈ T, f₁ j = ∏ j ∈ T, f₂ j :=
  Finset.prod_bij (fun j _ ↦ g j) hg_mem
    (fun a ha b hb h ↦ by rw [← hg_inv a ha, ← hg_inv b hb, h])
    (fun b hb ↦ ⟨g b, hg_mem b hb, hg_inv b hb⟩) hf

/-- Symmetry of `lemmaOneParamTerm` under $a \mapsto a^{-1}$ for any `1 ≤ d` and any subset
`S ⊆ Finset.Icc 1 (d - 2)` invariant under $j \mapsto d - 1 - j$. -/
theorem lemmaOneParamTerm_inv {K : Type*} [Field K] (q a : K) {d r : ℕ} (hd : 1 ≤ d)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 (d - 2)) (hS_sym : ∀ j ∈ S, d - 1 - j ∈ S)
    (k : ℕ) : lemmaOneParamTerm q a⁻¹ d r S k = lemmaOneParamTerm q a d r S k := by
  rw [lemmaOneParamTerm, lemmaOneParamTerm]
  have hexp_n (j : ℕ) (hj : j < d) :
      (a⁻¹) ^ ((d : ℤ) - 2 * (j : ℤ) - 1) = a ^ ((d : ℤ) - 2 * ((d - 1 - j : ℕ) : ℤ) - 1) := by
    rw [inv_zpow, ← zpow_neg]; congr 1; omega
  have hexp_d (j : ℕ) (hj : j ≤ d) :
      (a⁻¹) ^ ((d : ℤ) - 2 * (j : ℤ)) = a ^ ((d : ℤ) - 2 * ((d - j : ℕ) : ℤ)) := by
    rw [inv_zpow, ← zpow_neg]; congr 1; omega
  refine congrArg₂ (· / ·) (congrArg (· * _ * _) (congrArg₂ (· * ·)
    (prod_bij_invol (Finset.range d \ S) (fun j ↦ d - 1 - j) _ _
      (fun j hj ↦ by rw [Finset.mem_sdiff, Finset.mem_range] at hj ⊢; exact ⟨by omega, fun hm ↦
        hj.2 <| by simpa [show d - 1 - (d - 1 - j) = j by omega] using hS_sym _ hm⟩)
      (fun j hj ↦ by have := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1; omega)
      (fun j hj ↦ by rw [hexp_n j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)]))
    (prod_bij_invol S (fun j ↦ d - 1 - j) _ _ hS_sym
      (fun j hj ↦ by have := (Finset.mem_Icc.mp (hS_sub hj)).2; omega)
      (fun j hj ↦ by rw [hexp_n j (by have := (Finset.mem_Icc.mp (hS_sub hj)).2; omega)]))))
    (congrArg (_ * ·) (prod_bij_invol (Finset.Icc 1 (d - 1)) (fun j ↦ d - j) _ _
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).2; omega)
      (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).2; rw [hexp_d j (by omega)])))

private lemma lemmaOneTerm_coeffDenomCoprime {d r n k : ℕ} (hcop : d.Coprime n) (hk : k < n)
    (S : Finset ℕ) :
    CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) (lemmaOneTermNum d r S k) ∧
      CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) (lemmaOneTermDen d r S k) := by
  set P := Polynomial.cyclotomic n ℚ; let q : RatFunc ℚ := RatFunc.X
  have hq (z : ℤ) := (isCoprime_cyclotomic_X_zpow n z).2
  have hQnum (m : ℕ) : IsCoprime P ((q ^ (d : ℤ)) ^ m).num := by
    rw [← zpow_natCast (q ^ (d : ℤ)) m, ← zpow_mul q]; exact (isCoprime_cyclotomic_X_zpow n _).1
  have hC1 : IsCoprime P
      ((1 - q ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ))) ^ r * (q ^ (d : ℤ)) ^ k).denom :=
    (RatFunc.isQLocalAt_iff_isCoprime_denom.mp <|
      ((isQLocalAt_one_sub_X_zpow n _).pow r).mul <| by
        rw [← zpow_natCast (q ^ (d : ℤ)) k, ← zpow_mul q]
        exact RatFunc.isQLocalAt_iff_isCoprime_denom.mpr (hq _).symm).symm
  let cop1 := qZPochhammerPair_coeffDenomCoprime (hq ((d + r : ℕ) : ℤ)) (hq d) hQnum
  let cop2 := qZPochhammerPair_coeffDenomCoprime (hq d) (hq d) hQnum
  exact ⟨((coeffDenomCoprime_prod _ _ fun _ _ ↦ (cop1 _ _).1).mul
      (coeffDenomCoprime_prod _ _ fun _ _ ↦ (cop1 _ _).1)).mul
      (coeffDenomCoprime_prod _ _ fun _ _ ↦ (cop2 _ _).2) |>.mul (coeffDenomCoprime_C hC1),
    ((coeffDenomCoprime_prod _ _ fun _ _ ↦ (cop1 _ _).2).mul
      (coeffDenomCoprime_prod _ _ fun _ _ ↦ (cop1 _ _).2)).mul
      (coeffDenomCoprime_prod _ _ fun _ _ ↦ (cop2 _ _).1) |>.mul
      (coeffDenomCoprime_C (isCoprime_cyclotomic_qPochhammer_base hcop hk).2)⟩

private lemma pair_snd_eval_nz_nonneg (c Q : RatFunc ℚ) (s : ℤ) (k : ℕ) {a : RatFunc ℚ}
    (ha : a ≠ 0) : (qZPochhammerPair c s Q (k : ℤ)).2.eval a ≠ 0 := by
  cases s with
  | ofNat => change (1 : Polynomial (RatFunc ℚ)).eval a ≠ 0; simp
  | negSucc m =>
    change (Polynomial.X ^ ((m + 1) * k) : Polynomial (RatFunc ℚ)).eval a ≠ 0
    simp [pow_ne_zero _ ha]

private lemma pair_fst_eval_nz_nonneg {c Q : RatFunc ℚ} {s : ℤ} {k : ℕ} {a : RatFunc ℚ}
    (ha : a ≠ 0) (hne : TauCeti.qPochhammer (a ^ s * c) Q k ≠ 0) :
    (qZPochhammerPair c s Q (k : ℤ)).1.eval a ≠ 0 := fun h0 ↦ hne <| by
  have hev := qZPochhammerPair_eval (c := c) (Q := Q) s (k : ℤ) ha; simp_all

private lemma pair_snd_eval_nz_negSucc {c Q : RatFunc ℚ} {s : ℤ} {k : ℕ} {a : RatFunc ℚ}
    (ha : a ≠ 0) (hne : ∀ i < k + 1, 1 - a ^ s * c * (Q ^ (i + 1))⁻¹ ≠ 0) :
    (qZPochhammerPair c s Q (Int.negSucc k)).2.eval a ≠ 0 := fun h0 ↦ by
  have hev := qZPochhammerPair_eval (c := c) (Q := Q) s (Int.negSucc k) ha
  rw [h0, div_zero, QCalculus.qPochhammerZ_def] at hev
  dsimp only at hev
  refine inv_ne_zero ?_ hev.symm
  rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hQ : Q = 0
  · subst hQ; rw [zero_zpow _ (by omega), mul_zero, zero_mul, sub_zero]; exact one_ne_zero
  · have hexp : Q ^ (-(k + 1 : ℤ)) * Q ^ j = (Q ^ (k - j + 1))⁻¹ := by
      rw [← zpow_natCast Q j, ← zpow_add₀ hQ,
        show -(k + 1 : ℤ) + (j : ℤ) = -((k - j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [mul_assoc, hexp]
    exact hne (k - j) (by omega)

private lemma pair_snd_eval_one_nonneg (c Q : RatFunc ℚ) (s : ℤ) (k : ℕ) :
    (qZPochhammerPair c s Q (k : ℤ)).2.eval 1 = 1 := by
  cases s with
  | ofNat => change (1 : Polynomial (RatFunc ℚ)).eval 1 = 1; simp
  | negSucc m => change (Polynomial.X ^ ((m + 1) * k) : Polynomial (RatFunc ℚ)).eval 1 = 1; simp

private lemma pair_snd_eval_one_negSucc (c Q : RatFunc ℚ) (s : ℤ) (k : ℕ) :
    (qZPochhammerPair c s Q (Int.negSucc k)).2.eval 1 =
      ∏ i ∈ Finset.range (k + 1), (1 - c * (Q ^ (i + 1))⁻¹) := by
  have hev (p : ℕ → Polynomial (RatFunc ℚ)) (h : ∀ j, (p j).eval 1 = 1 - c * (Q ^ (j + 1))⁻¹) :
      (∏ j ∈ Finset.range (k + 1), p j).eval 1 =
        ∏ i ∈ Finset.range (k + 1), (1 - c * (Q ^ (i + 1))⁻¹) := by
    rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun j _ ↦ h j
  cases s with
  | ofNat m => exact hev _ fun j ↦ by simp
  | negSucc m => exact hev _ fun j ↦ by simp

private lemma int_sub_two_cases (k : ℕ) :
    (∃ m : ℕ, m < 2 ∧ (k : ℤ) - 2 = Int.negSucc m) ∨ (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) := by
  rcases k with _ | _ | k <;> [exact .inl ⟨1, by omega, rfl⟩; exact .inl ⟨0, by omega, rfl⟩;
    exact .inr (by omega)]

private lemma x_zpow_mul_inv_pow (d r i : ℕ) (e : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ e * (RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ) *
      (((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ (i + 1))⁻¹ =
      (RatFunc.X : RatFunc ℚ) ^ (e + (r : ℤ) - (d : ℤ) * (i : ℤ)) := by
  rw [← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (i + 1), ← zpow_mul, ← zpow_neg,
    ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero]; congr 1; push_cast; ring

private lemma lemmaOneTermDen_eval_nz_at_zpow {d r n k : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    (hk_lt : k < n) (S : Finset ℕ) {z : ℤ} (hz : z = n ∨ z = -(n : ℤ)) :
    (lemmaOneTermDen d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ z) ≠ 0 := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (d : ℤ); let a : RatFunc ℚ := q ^ z
  obtain ⟨hd0, _, _, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  have hdn := coprime_of_modEq hcop hn_mod; have ha : a ≠ 0 := zpow_ne_zero z RatFunc.X_ne_zero
  obtain ⟨hr_ndvd, hrd_ndvd⟩ := not_dvd_r_and_sub hr hdr hn_ge
  have ha_pow (s e : ℤ) : a ^ s * q ^ e = q ^ (z * s + e) := by
    dsimp only [a]; rw [← zpow_mul q z s, ← zpow_add₀ RatFunc.X_ne_zero]
  rw [lemmaOneTermDen, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_prod, Polynomial.eval_prod, Polynomial.eval_C]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (qPochhammer_base_ne_zero hd0 k)
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pair_snd_eval_nz_nonneg _ _ _ k ha
  · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rcases int_sub_two_cases k with ⟨m, hm2, hm_eq⟩ | hm_eq
    · rw [hm_eq]; refine pair_snd_eval_nz_negSucc ha fun i hi ↦ ?_
      rw [show a ^ ((d : ℤ) - 2 * j - 1) = q ^ (z * ((d : ℤ) - 2 * j - 1)) from
        (zpow_mul q z _).symm, x_zpow_mul_inv_pow]
      refine one_sub_ratFunc_X_zpow_ne_zero fun h0 ↦ ?_
      have hz_dvd : (n : ℤ) ∣ z * ((d : ℤ) - 2 * j - 1) :=
        dvd_mul_of_dvd_left (by rcases hz with rfl | rfl <;> simp) _
      have hnd : (n : ℤ) ∣ (r : ℤ) - (d : ℤ) * (i : ℤ) :=
        (Int.dvd_add_right hz_dvd).mp (by convert h0 ▸ dvd_zero (n : ℤ) using 1; ring)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero] at hnd <;>
        [exact hr_ndvd hnd; exact hrd_ndvd hnd]
    · rw [hm_eq]; exact pair_snd_eval_nz_nonneg _ _ _ _ ha
  · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ pair_fst_eval_nz_nonneg ha ?_
    rw [ha_pow]; refine qPochhammer_X_zpow_ne_zero fun i _ h0 ↦ ?_
    have hz_dvd : (n : ℤ) ∣ z * ((d : ℤ) - 2 * j) :=
      dvd_mul_of_dvd_left (by rcases hz with rfl | rfl <;> simp) _
    have hnd_mul : n ∣ d * (i + 1) := Int.natCast_dvd_natCast.mp ((Int.dvd_add_right hz_dvd).mp
      (by convert h0 ▸ dvd_zero (n : ℤ) using 1; push_cast; ring))
    exact absurd (Nat.le_of_dvd (Nat.succ_pos i)
      (hdn.symm.dvd_of_dvd_mul_left hnd_mul)) (by omega)

private lemma lemmaOneTermDen_eval_one_cop_nz {d r n k : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    (hk_lt : k < n) (S : Finset ℕ) :
    (IsCoprime (Polynomial.cyclotomic n ℚ) ((lemmaOneTermDen d r S k).eval 1).num ∧
        IsCoprime (Polynomial.cyclotomic n ℚ) ((lemmaOneTermDen d r S k).eval 1).denom) ∧
      (lemmaOneTermDen d r S k).eval 1 ≠ 0 := by
  let q : RatFunc ℚ := RatFunc.X
  set Q : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ (d : ℤ); set P := Polynomial.cyclotomic n ℚ
  obtain ⟨hd0, _, _, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  have hdn := coprime_of_modEq hcop hn_mod
  obtain ⟨hr_ndvd, hrd_ndvd⟩ := not_dvd_r_and_sub hr hdr hn_ge
  have hbase_cop := isCoprime_cyclotomic_qPochhammer_base hdn hk_lt
  have hbase_nz := qPochhammer_base_ne_zero hd0 k
  rw [lemmaOneTermDen, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_prod, Polynomial.eval_prod, Polynomial.eval_C,
    Finset.prod_eq_one fun _ _ ↦ pair_snd_eval_one_nonneg _ _ _ k, one_mul]
  set f2 := ∏ j ∈ S, (qZPochhammerPair (q ^ ((d + r : ℕ) : ℤ))
    ((d : ℤ) - 2 * j - 1) Q ((k : ℤ) - 2)).2.eval 1
  have h2 : (IsCoprime P f2.num ∧ IsCoprime P f2.denom) ∧ f2 ≠ 0 := by
    dsimp only [f2]; rcases int_sub_two_cases k with ⟨m, hm2, hm_eq⟩ | hm_eq
    · simp_rw [hm_eq, pair_snd_eval_one_negSucc]
      have hfac (i : ℕ) : q ^ ((d + r : ℕ) : ℤ) * (Q ^ (i + 1))⁻¹ =
          q ^ ((r : ℤ) - (d : ℤ) * (i : ℤ)) := by
        dsimp only [Q]; simpa using x_zpow_mul_inv_pow d r i 0
      refine ⟨isCoprime_num_denom_prod S _ fun _ _ ↦
          isCoprime_num_denom_prod (Finset.range (m + 1)) _ fun i hi ↦ ?_,
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_⟩
      · rw [hfac]; rcases (by have := Finset.mem_range.mp hi; omega : i = 0 ∨ i = 1) with
          rfl | rfl <;> [simpa using isCoprime_cyclotomic_one_sub_X_zpow hr_ndvd;
            simpa using isCoprime_cyclotomic_one_sub_X_zpow hrd_ndvd]
      · rw [hfac]; exact one_sub_ratFunc_X_zpow_ne_zero fun h0 ↦ by
          rcases (by have := Finset.mem_range.mp hi; omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero] at h0 <;> omega
    · rw [hm_eq]; simp_rw [pair_snd_eval_one_nonneg, Finset.prod_const_one]
      exact ⟨by simp [isCoprime_one_right], one_ne_zero⟩
  have h3_eq : (∏ j ∈ Finset.Icc 1 (d - 1),
      (qZPochhammerPair Q ((d : ℤ) - 2 * j) Q k).1.eval 1) =
      ∏ _j ∈ Finset.Icc 1 (d - 1), TauCeti.qPochhammer Q Q k :=
    Finset.prod_congr rfl fun j _ ↦ by
      have h := qZPochhammerPair_eval (c := Q) (Q := Q) ((d : ℤ) - 2 * j) (k : ℤ) one_ne_zero
      rwa [pair_snd_eval_one_nonneg, div_one, one_zpow, one_mul,
        QCalculus.qPochhammerZ_natCast] at h
  rw [h3_eq]
  have h3_cop := isCoprime_num_denom_prod (Finset.Icc 1 (d - 1))
    (fun _ ↦ TauCeti.qPochhammer Q Q k) fun _ _ ↦ hbase_cop
  have h23 := isCoprime_num_denom_mul h2.1.1 h2.1.2 h3_cop.1 h3_cop.2
  exact ⟨isCoprime_num_denom_mul h23.1 h23.2 hbase_cop.1 hbase_cop.2,
    mul_ne_zero (mul_ne_zero h2.2 (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hbase_nz)) hbase_nz⟩

private lemma choose_two_sub_add_mul {N k : ℕ} (hkn : k ≤ N) :
    (N - k).choose 2 + N * k = N.choose 2 + k.choose 2 + k := by
  have h2 (m : ℕ) : 2 * m.choose 2 = m * (m - 1) :=
    Nat.choose_two_right m ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn; rw [Nat.add_sub_cancel_left]
  have heq : 2 * (r.choose 2 + (k + r) * k) = 2 * ((k + r).choose 2 + k.choose 2 + k) := by
    rw [mul_add, mul_add, mul_add, h2 r, h2 (k + r), h2 k]
    rcases r with _ | r <;> rcases k with _ | k <;> simp <;> ring
  omega

private noncomputable def linPoly (c Q : RatFunc ℚ) (len : ℕ) : Polynomial (RatFunc ℚ) :=
  ∏ i ∈ Finset.range len, (1 - Polynomial.C (c * Q ^ i) * Polynomial.X)

private lemma natDegree_one_sub_C_mul_X (c : RatFunc ℚ) :
    (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

private lemma natDegree_linPoly_le (c Q : RatFunc ℚ) (len : ℕ) :
    (linPoly c Q len).natDegree ≤ len :=
  (Polynomial.natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ ↦ natDegree_one_sub_C_mul_X _).trans_eq (by simp)

private noncomputable def lemmaOneAuxPoly (d r n : ℕ) (S : Finset ℕ) : Polynomial (RatFunc ℚ) :=
  (∏ j ∈ Finset.Icc 1 (d - 1) \ S,
      linPoly ((RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) - ((d : ℤ) - 2 * j) * n))
        ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + r) / d)) *
    (∏ j ∈ S, linPoly ((RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) - ((d : ℤ) - 2 * j) * n))
      ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + r) / d - 2)) *
    (1 - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ))) * Polynomial.X) ^ r

private lemma natDegree_lemmaOneAuxPoly_lt {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 1 (d - 2)) (hS_card : S.card = r + 1) :
    (lemmaOneAuxPoly d r n S).natDegree < n - 1 - (n + r) / d := by
  set m := (n + r) / d; set N := n - 1 - m
  obtain ⟨_, hm2, _, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  have hmul : d * m = n + r := div_add_of_modEq hn_mod
  have hcard_out : (Finset.Icc 1 (d - 1) \ S).card = d - r - 2 := by
    rw [Finset.card_sdiff_of_subset (hS_sub.trans (Finset.Icc_subset_Icc_right (by omega))),
      Nat.card_Icc, Nat.add_sub_cancel, hS_card]; omega
  have hdeg_prod : ∀ T : Finset ℕ, ∀ len : ℕ,
      (∏ j ∈ T, linPoly ((RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) - ((d : ℤ) - 2 * j) * n))
        ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) len).natDegree ≤ T.card * len := fun T len ↦
    (Polynomial.natDegree_prod_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ natDegree_linPoly_le _ _ len).trans_eq (by simp)
  have hsum_deg : (d - r - 2) * m + (r + 1) * (m - 2) + r < N := by
    dsimp only [N]; zify [show 2 ≤ m from hm2, show r ≤ d by omega, show 2 ≤ d - r by omega,
      show 1 ≤ n by omega, show m ≤ n - 1 by omega]
    nlinarith [show (d : ℤ) * m = n + r from by exact_mod_cast hmul]
  rw [lemmaOneAuxPoly]
  exact ((Polynomial.natDegree_mul_le).trans (add_le_add ((Polynomial.natDegree_mul_le).trans
    (add_le_add ((hdeg_prod _ m).trans_eq (by rw [hcard_out]))
      ((hdeg_prod S (m - 2)).trans_eq (by rw [hS_card])))) ((Polynomial.natDegree_pow_le.trans
      (Nat.mul_le_mul_left r (natDegree_one_sub_C_mul_X _))).trans_eq (mul_one r)))).trans_lt
    hsum_deg

private lemma lemma_one_param_neg_term_eq {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 (d - 2)) {k : ℕ}
    (hk : k ≤ n - 1 - (n + r) / d) :
    lemmaOneParamTerm (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) d r S k =
      (-1 : RatFunc ℚ) ^ k *
        ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ ((n - 1 - (n + r) / d - k).choose 2) *
        QAnalogue.qBinom ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1 - (n + r) / d) k *
        (lemmaOneAuxPoly d r n S).eval (((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
      (((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ ((n - 1 - (n + r) / d).choose 2) *
        ∏ j ∈ Finset.Icc 1 (d - 1), TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) - ((d : ℤ) - 2 * j) * n))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + r) / d)) := by
  let q : RatFunc ℚ := RatFunc.X; set Q : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ (d : ℤ)
  set m := (n + r) / d; set N := n - 1 - m
  set x : ℕ → RatFunc ℚ := fun j ↦ (RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) - ((d : ℤ) - 2 * j) * n)
  obtain ⟨hd0, hm2, _, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  have hmul : d * m = n + r := div_add_of_modEq hn_mod
  have hm : (d : ℤ) * m = (n : ℤ) + r := by exact_mod_cast hmul
  have hdn := coprime_of_modEq hcop hn_mod; have hQ0 : Q ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  have hkn : k < n := by omega
  have hm_lt : m < n := by omega
  have hS_icc : S ⊆ Finset.Icc 1 (d - 1) := hS_sub.trans (Finset.Icc_subset_Icc_right (by omega))
  have hxp (a b c : ℤ) : (q ^ a) ^ b * q ^ c = q ^ (a * b + c) := by
    rw [← zpow_mul q, ← zpow_add₀ RatFunc.X_ne_zero]
  have hx_ne : ∀ j len, len < n → TauCeti.qPochhammer (x j) Q len ≠ 0 := fun j len hlen ↦
    qPochhammer_X_zpow_ne_zero fun i _ h0 ↦ by
      have hnd : (n : ℤ) ∣ ((d * (i + 1) : ℕ) : ℤ) :=
        (Int.dvd_add_right (dvd_mul_left (n : ℤ) (-((d : ℤ) - 2 * j)))).mp
          (by convert h0 ▸ dvd_zero (n : ℤ) using 1; push_cast; ring)
      exact absurd (Nat.le_of_dvd (Nat.succ_pos i)
        (hdn.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hnd))) (by omega)
  have h0_mem : 0 ∈ Finset.range d \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hd0,
    fun h0S ↦ by have := (Finset.mem_Icc.mp (hS_sub h0S)).1; omega⟩
  have herase0 : (Finset.range d \ S).erase 0 = Finset.Icc 1 (d - 1) \ S := by
    ext j; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]
    by_cases hjS : j ∈ S <;> simp [hjS]; omega
  have hbase0 : ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) ^ ((d : ℤ) - 2 * (0 : ℕ) - 1) *
      (RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ) = (Q ^ N)⁻¹ := by
    have hN : (N : ℤ) = (n : ℤ) - 1 - m := by dsimp only [N, m]; omega
    rw [hxp, show -(n : ℤ) * ((d : ℤ) - 2 * (0 : ℕ) - 1) + ((d + r : ℕ) : ℤ) =
        -((d : ℤ) * (N : ℤ)) by push_cast; rw [hN]; linear_combination -hm]
    dsimp only [Q]
    rw [zpow_neg, ← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) N, ← zpow_mul q]
  have hbase_j (j : ℕ) : ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) ^ ((d : ℤ) - 2 * (j : ℤ) - 1) *
      (RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ) = x j * Q ^ m := by
    dsimp only [x, Q]; rw [hxp, ← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) m,
      ← zpow_mul q, ← zpow_add₀ RatFunc.X_ne_zero]
    exact congrArg (q ^ ·) (by push_cast; linear_combination -hm)
  have hden_j (j : ℕ) : ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) ^ ((d : ℤ) - 2 * (j : ℤ)) *
      (RatFunc.X : RatFunc ℚ) ^ (d : ℤ) = x j := by
    dsimp only [x, Q]; rw [hxp]; exact congrArg (q ^ ·) (by ring)
  have hq0_fac : TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k / TauCeti.qPochhammer Q Q k * Q ^ k =
      (-1 : RatFunc ℚ) ^ k * Q ^ ((N - k).choose 2) * QAnalogue.qBinom Q N k /
        Q ^ (N.choose 2) := by
    have hQNk : TauCeti.qPochhammer Q Q (N - k) ≠ 0 := qPochhammer_base_ne_zero hd0 (N - k)
    have hQk : TauCeti.qPochhammer Q Q k ≠ 0 := qPochhammer_base_ne_zero hd0 k
    rw [QCalculus.qPochhammer_inv_pow_eq hQ0 hk hQNk,
      QCalculus.qBinom_eq_qPochhammer_div hk hQk hQNk]
    have hexp : Q ^ (k.choose 2) * Q ^ k * Q ^ (N.choose 2) =
        Q ^ ((N - k).choose 2) * Q ^ (k * N) := by
      rw [← pow_add, ← pow_add, ← pow_add, show k.choose 2 + k + N.choose 2 =
        (N - k).choose 2 + k * N by have := choose_two_sub_add_mul hk; nlinarith]
    field_simp [hQk, hQNk, pow_ne_zero _ hQ0]; linear_combination TauCeti.qPochhammer Q Q N * hexp
  have heval_lin : ∀ c len, (linPoly c Q len).eval (Q ^ k) =
      TauCeti.qPochhammer (c * Q ^ k) Q len := fun c len ↦ by
    simp only [linPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, TauCeti.qPochhammer_def]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hro_pt (j : ℕ) : TauCeti.qPochhammer (x j * Q ^ m) Q k / TauCeti.qPochhammer (x j) Q k =
      (linPoly (x j) Q m).eval (Q ^ k) / TauCeti.qPochhammer (x j) Q m := by
    rw [heval_lin, qPochhammer_shift_div (hx_ne j k hkn) (hx_ne j m hm_lt)]
  have hri_pt (j : ℕ) : QCalculus.qPochhammerZ (x j * Q ^ m) Q ((k : ℤ) - 2) /
      TauCeti.qPochhammer (x j) Q k =
      (linPoly (x j) Q (m - 2)).eval (Q ^ k) / TauCeti.qPochhammer (x j) Q m := by
    rw [heval_lin, qPochhammerZ_sub_two_div hQ0 hm2 (hx_ne j k hkn) (hx_ne j m hm_lt)]
  have hextra : (1 - q ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ))) ^ r =
      ((1 - Polynomial.C (q ^ ((r : ℤ) - (d : ℤ))) * Polynomial.X) ^ r).eval (Q ^ k) := by
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; dsimp only [Q]
    rw [mul_comm (q ^ ((r : ℤ) - d)), ← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k, hxp]
    congr 3; ring
  have hsplit_p (f : ℕ → RatFunc ℚ) : (∏ j ∈ Finset.Icc 1 (d - 1), f j) =
      (∏ j ∈ Finset.Icc 1 (d - 1) \ S, f j) * (∏ j ∈ S, f j) := by
    rw [← Finset.prod_sdiff hS_icc, mul_comm]
  rw [lemmaOneParamTerm, ← Finset.mul_prod_erase (Finset.range d \ S) _ h0_mem, herase0, hbase0]
  simp_rw [hbase_j, hden_j]
  rw [hsplit_p (fun j ↦ TauCeti.qPochhammer (x j) Q k), hextra, lemmaOneAuxPoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_prod]
  rw [show ∀ a0 b0 A B C D E qk : RatFunc ℚ,
      a0 * A * C * E * qk / (b0 * (B * D)) = (a0 / b0 * qk) * (A / B) * (C / D) * E from
      fun _ _ _ _ _ _ _ _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring,
    hq0_fac, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib,
    Finset.prod_congr rfl (fun j _ ↦ hro_pt j), Finset.prod_congr rfl (fun j _ ↦ hri_pt j),
    Finset.prod_div_distrib, Finset.prod_div_distrib,
    hsplit_p (fun j ↦ TauCeti.qPochhammer (x j) Q m)]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Vanishing of the `S`-parametric sum at $a = q^{-n}$ via Andrews' $q$-binomial polynomial
vanishing theorem when $0 < r$, $3 + r \le d$, $\gcd(d, r) = 1$, $n \equiv -r \pmod d$,
$n \ge 2d - r$, `S ⊆ Finset.Icc 1 (d - 2)`, and `S.card = r + 1`. -/
theorem lemma_one_param_sum_neg_eq_zero {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 (d - 2)) (hS_card : S.card = r + 1) :
    ∑ k ∈ Finset.range (n - (n + r) / d),
      lemmaOneParamTerm (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ)))
        d r S k = 0 := by
  obtain ⟨_, _, _, hN_succ⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  have hdeg := natDegree_lemmaOneAuxPoly_lt hr hdr hn_mod hn_ge hS_sub hS_card
  rw [← hN_succ, Finset.sum_congr rfl fun k hk ↦
    lemma_one_param_neg_term_eq hr hdr hcop hn_mod hn_ge hS_sub
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), ← Finset.sum_div,
    QCalculus.sum_neg_one_pow_qBinom_mul_poly_eval_eq_zero _ _ hdeg, zero_div]

/-- Vanishing of the `S`-parametric sum at $a = q^n$, deduced from the value at $a = q^{-n}$ via
$a \leftrightarrow a^{-1}$ symmetry when `S` is invariant under $j \mapsto d - 1 - j$. -/
theorem lemma_one_param_sum_pos_eq_zero {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 (d - 2)) (hS_card : S.card = r + 1)
    (hS_sym : ∀ j ∈ S, d - 1 - j ∈ S) :
    ∑ k ∈ Finset.range (n - (n + r) / d),
      lemmaOneParamTerm (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) d r S k =
      0 := by
  rw [Finset.sum_congr rfl fun k _ ↦ by
    rw [show (RatFunc.X : RatFunc ℚ) ^ (n : ℤ) = ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ)))⁻¹ by
      rw [zpow_neg, inv_inv], lemmaOneParamTerm_inv _ _ (by omega) hS_sub hS_sym]]
  exact lemma_one_param_sum_neg_eq_zero hr hdr hcop hn_mod hn_ge hS_sub hS_card

private lemma odd_sum_S_props {d r : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d) (hodd : Odd (d + r)) :
    let S := Finset.Icc ((d - r - 1) / 2) ((d + r - 1) / 2)
    S ⊆ Finset.Icc 1 (d - 2) ∧ S.card = r + 1 ∧ ∀ j ∈ S, d - 1 - j ∈ S := by
  obtain ⟨_, _⟩ := hodd; intro S
  refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩ <;>
    simp only [S, Finset.mem_Icc, Nat.card_Icc] at * <;> omega

private lemma odd_odd_S_props {d r : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hd_odd : Odd d) (hr_odd : Odd r) :
    let S := (Finset.Icc ((d - r - 2) / 2) ((d + r) / 2)).erase ((d - 1) / 2)
    S ⊆ Finset.Icc 1 (d - 2) ∧ S.card = r + 1 ∧ ∀ j ∈ S, d - 1 - j ∈ S := by
  obtain ⟨_, _⟩ := hd_odd; obtain ⟨_, _⟩ := hr_odd; intro S
  have hmem : (d - 1) / 2 ∈ Finset.Icc ((d - r - 2) / 2) ((d + r) / 2) := by
    rw [Finset.mem_Icc]; omega
  refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · have := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj); rw [Finset.mem_Icc]; omega
  · dsimp only [S]; have hc := Finset.card_erase_add_one hmem; rw [Nat.card_Icc] at hc; omega
  · rw [Finset.mem_erase, Finset.mem_Icc] at hj ⊢; omega

private lemma lemmaOne_roots_eval {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 (d - 2)) (hS_card : S.card = r + 1)
    (hS_sym : ∀ j ∈ S, d - 1 - j ∈ S) :
    let K := n - (n + r) / d
    (∀ k ∈ Finset.range K,
      (lemmaOneTermDen d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) ≠ 0) ∧
    (∀ k ∈ Finset.range K,
      (lemmaOneTermDen d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) ≠ 0) ∧
    (∑ k ∈ Finset.range K, (lemmaOneTermNum d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) /
      (lemmaOneTermDen d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) = 0) ∧
    (∑ k ∈ Finset.range K, (lemmaOneTermNum d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) /
      (lemmaOneTermDen d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) = 0) := by
  obtain ⟨_, _, _, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  have hk_lt : ∀ k ∈ Finset.range (n - (n + r) / d), k < n :=
    fun _ hk ↦ (Finset.mem_range.mp hk).trans (by omega)
  have hsum_ev (z : ℤ) : ∑ k ∈ Finset.range (n - (n + r) / d),
      (lemmaOneTermNum d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ z) /
        (lemmaOneTermDen d r S k).eval ((RatFunc.X : RatFunc ℚ) ^ z) =
      ∑ k ∈ Finset.range (n - (n + r) / d),
        lemmaOneParamTerm (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ z) d r S k :=
    Finset.sum_congr rfl fun _ _ ↦
      lemmaOneTerm_eval_div d r S _ (zpow_ne_zero z RatFunc.X_ne_zero)
  exact ⟨fun k hk ↦ lemmaOneTermDen_eval_nz_at_zpow hr hdr hcop hn_mod hn_ge (hk_lt k hk) S
      (.inl rfl),
    fun k hk ↦ lemmaOneTermDen_eval_nz_at_zpow hr hdr hcop hn_mod hn_ge (hk_lt k hk) S (.inr rfl),
    (hsum_ev n).trans (lemma_one_param_sum_pos_eq_zero hr hdr hcop hn_mod hn_ge
      hS_sub hS_card hS_sym),
    (hsum_ev (-(n : ℤ))).trans (lemma_one_param_sum_neg_eq_zero hr hdr hcop hn_mod hn_ge
      hS_sub hS_card)⟩

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ for any subset
`S ⊆ Finset.Icc 1 (d - 2)` with `S.card = r + 1` invariant under $j \mapsto d - 1 - j$. -/
theorem lemma_one_param_modEq {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 (d - 2)) (hS_card : S.card = r + 1)
    (hS_sym : ∀ j ∈ S, d - 1 - j ∈ S) :
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (∑ k ∈ Finset.range (n - (n + r) / d),
        lemmaOneParamTerm (RatFunc.C (RatFunc.X : RatFunc ℚ))
          (RatFunc.X : RatFunc (RatFunc ℚ)) d r S k) 0 := by
  obtain ⟨_, _, _, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  obtain ⟨hpos_nz, hneg_nz, hpos_sum, hneg_sum⟩ :=
    lemmaOne_roots_eval hr hdr hcop hn_mod hn_ge hS_sub hS_card hS_sym
  have hmod_res := paramQModEq_of_sum_frac_roots (by omega : 1 ≤ n)
    (Finset.range (n - (n + r) / d)) (lemmaOneTermNum d r S) (lemmaOneTermDen d r S)
    hpos_nz hneg_nz hpos_sum hneg_sum
  have halg : ∑ k ∈ Finset.range (n - (n + r) / d),
      algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (lemmaOneTermNum d r S k) /
        algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (lemmaOneTermDen d r S k) =
      ∑ k ∈ Finset.range (n - (n + r) / d),
        lemmaOneParamTerm (RatFunc.C (RatFunc.X : RatFunc ℚ))
          (RatFunc.X : RatFunc (RatFunc ℚ)) d r S k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← eval₂_C_X_eq_algebraMap, ← eval₂_C_X_eq_algebraMap,
        lemmaOneTerm_eval₂_div RatFunc.C d r S k
          (RatFunc.X_ne_zero : (RatFunc.X : RatFunc (RatFunc ℚ)) ≠ 0)]
  rwa [halg] at hmod_res

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ for
`Odd (d + r)`, where `S = Finset.Icc ((d - r - 1) / 2) ((d + r - 1) / 2)`. -/
theorem lemma_one_odd_param_modEq {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    (hodd : Odd (d + r)) :
    let S := Finset.Icc ((d - r - 1) / 2) ((d + r - 1) / 2)
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (∑ k ∈ Finset.range (n - (n + r) / d),
        lemmaOneParamTerm (RatFunc.C (RatFunc.X : RatFunc ℚ))
          (RatFunc.X : RatFunc (RatFunc ℚ)) d r S k) 0 := by
  obtain ⟨hsub, hcard, hsym⟩ := odd_sum_S_props hr hdr hodd
  exact lemma_one_param_modEq hr hdr hcop hn_mod hn_ge hsub hcard hsym

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ for
`Odd d ∧ Odd r`, where
`S = (Finset.Icc ((d - r - 2) / 2) ((d + r) / 2)).erase ((d - 1) / 2)`. -/
theorem lemma_one_odd_odd_param_modEq {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n)
    (hd_odd : Odd d) (hr_odd : Odd r) :
    let S := (Finset.Icc ((d - r - 2) / 2) ((d + r) / 2)).erase ((d - 1) / 2)
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (∑ k ∈ Finset.range (n - (n + r) / d),
        lemmaOneParamTerm (RatFunc.C (RatFunc.X : RatFunc ℚ))
          (RatFunc.X : RatFunc (RatFunc ℚ)) d r S k) 0 := by
  obtain ⟨hsub, hcard, hsym⟩ := odd_odd_S_props hr hdr hd_odd hr_odd
  exact lemma_one_param_modEq hr hdr hcop hn_mod hn_ge hsub hcard hsym

end Parametric

/-! ### Negative-shift congruence `(2.3)` and Lemma 2.1 (`(2.1)`, `(2.2)`) -/

section MainLemma

private lemma exists_symmetric_S {d r : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d) (hcop : d.Coprime r) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (d - 2) ∧ S.card = r + 1 ∧ ∀ j ∈ S, d - 1 - j ∈ S := by
  rcases Nat.even_or_odd (d + r) with hev | hodd
  · rcases Nat.even_or_odd d with hd_ev | hd_odd
    · exact absurd (hcop ▸ Nat.dvd_gcd (even_iff_two_dvd.mp hd_ev)
        (even_iff_two_dvd.mp ((Nat.even_add.mp hev).mp hd_ev))) (by decide)
    · exact ⟨_, odd_odd_S_props hr hdr hd_odd (Nat.not_even_iff_odd.mp fun h ↦
        (Nat.not_even_iff_odd.mpr hd_odd) ((Nat.even_add.mp hev).mpr h))⟩
  · exact ⟨_, odd_sum_S_props hr hdr hodd⟩

/-- Negative-shift congruence modulo $\Phi_n(q)^2$ obtained by specializing $a = 1$ in the
parametric congruence for `0 < r`, `3 + r ≤ d`, `d.Coprime r`, `n ≡ -r (mod d)`, and
`2 * d - r ≤ n`. -/
theorem lemma_one_shifted_modEq_zero {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d)
    (hcop : d.Coprime r) (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range (n - (n + r) / d),
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - r - 1) *
          QCalculus.qPochhammerZ ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((k : ℤ) - 2) ^ (r + 1) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ))) ^ r *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d) 0 := by
  obtain ⟨hd0, _, hlt, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  have hdn := coprime_of_modEq hcop hn_mod; have hK_lt : n - (n + r) / d < n := by omega
  obtain ⟨S, hS_sub, hS_card, hS_sym⟩ := exists_symmetric_S hr hdr hcop
  obtain ⟨hpos_nz, hneg_nz, hpos_sum, hneg_sum⟩ :=
    lemmaOne_roots_eval hr hdr hcop hn_mod hn_ge hS_sub hS_card hS_sym
  have hk_lt : ∀ k ∈ Finset.range (n - (n + r) / d), k < n :=
    fun _ hk ↦ (Finset.mem_range.mp hk).trans hK_lt
  have hcdc := fun k hk ↦ lemmaOneTerm_coeffDenomCoprime (r := r) hdn (hk_lt k hk) S
  have h1 := fun k hk ↦ lemmaOneTermDen_eval_one_cop_nz (r := r) hr hdr hcop hn_mod hn_ge
    (hk_lt k hk) S
  exact (qModEq_cyclotomic_sq_of_sum_frac_roots (by omega) (Finset.range (n - (n + r) / d))
    (lemmaOneTermNum d r S) (lemmaOneTermDen d r S) (fun k hk ↦ (hcdc k hk).1)
    (fun k hk ↦ (hcdc k hk).2) hpos_nz hneg_nz (fun k hk ↦ (h1 k hk).1) (fun k hk ↦ (h1 k hk).2)
    hpos_sum hneg_sum).congr (Finset.sum_congr rfl fun k _ ↦ by
      rw [lemmaOneTerm_eval_div d r S k one_ne_zero,
        lemmaOneParamTerm_one _ hd0 hS_sub hS_card k]) rfl

/-- For positive integers $d, r$ with $d \ge 3 + r$, $\gcd(d, r) = 1$, and any integer
$n \ge 2d - r$ with $n \equiv -r \pmod d$,
$\sum_{k=0}^{n-1} \frac{(q^{d+r}; q^d)_k^{d-r-1} (q^r; q^d)_k^r (q^{r-d}; q^d)_k q^{dk}}
{(q^d; q^d)_k^d} \equiv 0 \pmod{\Phi_n(q)^2}$. -/
theorem lemma_one {d r n : ℕ} (hr : 0 < r) (hdr : 3 + r ≤ d) (hcop : d.Coprime r)
    (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - r - 1) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (r : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ r *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d) 0 := by
  let q : RatFunc ℚ := RatFunc.X
  set Q : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ (d : ℤ); set K := n - (n + r) / d
  obtain ⟨_, _, hlt, _⟩ := bounds_of_lemma_one hr hdr hn_mod hn_ge
  let term : ℕ → RatFunc ℚ := fun k ↦
    (TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) Q k ^ (d - r - 1) *
        TauCeti.qPochhammer (q ^ (r : ℤ)) Q k ^ r *
        TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) Q k * Q ^ k) /
      TauCeti.qPochhammer Q Q k ^ d
  have htail : RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range (n - K), term (K + k)) 0 :=
    (RatFunc.QModEq.sum (Finset.range (n - K)) fun k hk ↦ lemma_one_tail_modEq_zero hr hdr hcop
      hn_mod hn_ge (Nat.le_add_right K k) (by have := Finset.mem_range.mp hk; omega)).congr rfl
      (by simp)
  set C : RatFunc ℚ := (1 - q ^ ((r : ℤ) - (d : ℤ))) * (1 - q ^ (r : ℤ)) ^ (r + 1)
  have hC_loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℚ ^ 2) C :=
    (RatFunc.isQLocalAt_pow_iff (by decide : 1 ≤ 2)).mpr
      ((isQLocalAt_one_sub_X_zpow n ((r : ℤ) - d)).mul
        ((isQLocalAt_one_sub_X_zpow n (r : ℤ)).pow (r + 1)))
  have ht1 : q ^ (r : ℤ) * Q⁻¹ = q ^ ((r : ℤ) - (d : ℤ)) := by
    dsimp only [Q]; rw [← zpow_neg, ← zpow_add₀ RatFunc.X_ne_zero, sub_eq_add_neg]
  have hhead_eq : C * (∑ k ∈ Finset.range K,
      (TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) Q k ^ (d - r - 1) *
        QCalculus.qPochhammerZ (q ^ ((d + r : ℕ) : ℤ)) Q ((k : ℤ) - 2) ^ (r + 1) *
        (1 - q ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ))) ^ r * Q ^ k) /
      TauCeti.qPochhammer Q Q k ^ d) = ∑ k ∈ Finset.range K, term k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hid := qPochhammer_sub_two_identity (zpow_ne_zero (d : ℤ) RatFunc.X_ne_zero)
      (one_sub_ratFunc_X_zpow_ne_zero (by omega))
      (ht1 ▸ one_sub_ratFunc_X_zpow_ne_zero (by omega)) r k
    rw [ht1, show q ^ (r : ℤ) * Q = q ^ ((d + r : ℕ) : ℤ) by
        dsimp only [Q]; rw [← zpow_add₀ RatFunc.X_ne_zero]; congr 1; push_cast; ring,
      show q ^ (r : ℤ) * Q ^ k * Q⁻¹ = q ^ ((d * k : ℤ) - (d : ℤ) + (r : ℤ)) by
        dsimp only [Q]; rw [x_zpow_mul_pow, ← zpow_neg, ← zpow_add₀ RatFunc.X_ne_zero]
        congr 1; ring] at hid
    dsimp only [term, C]
    linear_combination (TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) Q k ^ (d - r - 1) * Q ^ k /
      TauCeti.qPochhammer Q Q k ^ d) * hid.symm
  rw [show ∑ k ∈ Finset.range n, term k = (∑ k ∈ Finset.range K, term k) +
      ∑ k ∈ Finset.range (n - K), term (K + k) by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le (Nat.sub_le n _)]]
  simpa only [add_zero] using (((lemma_one_shifted_modEq_zero hr hdr hcop hn_mod hn_ge).mul_left
    hC_loc).congr hhead_eq (mul_zero C)).add htail

/-- For integers $d \ge 4$ and $n \ge 2d - 1$ with $n \equiv -1 \pmod d$,
$\sum_{k=0}^{n-1} \frac{(q^{d+1}; q^d)_k^{d-2} (q, q^{1-d}; q^d)_k q^{dk}}{(q^d; q^d)_k^d}
\equiv 0 \pmod{\Phi_n(q)^2}$. -/
theorem lemma_one_r_one {d n : ℕ} (hd : 4 ≤ d) (hn_mod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d])
    (hn_ge : 2 * d - 1 ≤ n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + 1 : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - 2) *
          TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((1 : ℤ) - (d : ℤ)))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d) 0 := by
  simpa only [Nat.cast_one, zpow_one, pow_one, show d - 1 - 1 = d - 2 by omega] using
    lemma_one (d := d) (r := 1) (n := n) Nat.one_pos hd (Nat.coprime_one_right d) hn_mod hn_ge

end MainLemma

end Papers.arxiv_2304_00960
