module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shraddha Rajkhowa, Nipen Saikia, "Some
   Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight, and
   Vanishing Coefficients", arXiv:2305.14988, https://arxiv.org/abs/2305.14988. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14988.ThetaDefs

/-!
# Berndt Entry 30 and Entry 18 Theta-Function Toolkit

This module establishes the Berndt Entry 30 Ramanujan theta identities, the Entry 18 septic
theta-product identities, general residue-class splittings of infinite $q$-Pochhammer products,
and auxiliary reciprocal-sum/difference and positivity lemmas used in Section 2 of Shraddha
Rajkhowa and Nipen Saikia, *"Some Identities of Ramanujan's q-Continued Fractions of Order
Fourteen and Twenty-Eight, and Vanishing Coefficients"* (`arXiv:2305.14988v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2305_14988.qPochhammer_mul`,
  `Papers.arxiv_2305_14988.qPochhammerInf_eq_prod_mod`: modulo-$m$ residue-class splittings of
  finite and infinite $q$-Pochhammer symbols.
* `Papers.arxiv_2305_14988.ramanujanTheta_two_dissect`,
  `Papers.arxiv_2305_14988.ramanujanTheta_mul_thetaPsi`,
  `Papers.arxiv_2305_14988.ramanujanTheta_mul_neg`,
  `Papers.arxiv_2305_14988.ramanujanTheta_sq_eq`: Berndt Part III, p. 46, Entry 30 (i)--(vi)
  theta-function identities over any complete normed field.
* `Papers.arxiv_2305_14988.thetaQuot_inv_sub`,
  `Papers.arxiv_2305_14988.thetaQuot_inv_add`: general reciprocal-difference and reciprocal-sum
  identities for theta quotients arising from Entry 30.
* `Papers.arxiv_2305_14988.theta_septic_prod_pos`,
  `Papers.arxiv_2305_14988.theta_septic_prod_neg`,
  `Papers.arxiv_2305_14988.theta_septic_prod_odd`: Berndt Part III, p. 306, Entry 18 (iii)--(v)
  septic theta-product identities over any complete normed field.
* `Papers.arxiv_2305_14988.thetaFNeg_sq_div_thetaChi_neg`,
  `Papers.arxiv_2305_14988.thetaFNeg_sq_div_thetaChi`,
  `Papers.arxiv_2305_14988.summable_thetaPsi`,
  `Papers.arxiv_2305_14988.thetaPsi_neg_lt_thetaPsi`: $\psi$-quotient reductions and strict
  comparison $\psi(-q) < \psi(q)$ for $0 < q < 1$.

## Source correspondence

* `main.tex` (`arXiv:2305.14988v1`), Section 2 (lines 205--246):
  * Equation `(2.2)` (`\eqref{fa1}`): `ramanujanTheta_two_dissect`.
  * Equation `(2.8)` (`\eqref{tf2}`): `ramanujanTheta_mul_thetaPsi`.
  * Equation `(2.9)` (`\eqref{sr3}`): `ramanujanTheta_mul_neg`.
  * Equation `(2.13)` (`\eqref{as3}`): `ramanujanTheta_sq_eq`.
  * Equations `(2.16)`--`(2.18)` (`\eqref{y40}`--`\eqref{y42}`): `theta_septic_prod_pos`,
    `theta_septic_prod_neg`, `theta_septic_prod_odd`.

## Formalization Notes

None in this toolkit module; see `README.md#formalization-notes` for errata in Section 2
Theorem 2.1(viii).
-/

public section

namespace Papers.arxiv_2305_14988

/-! ### Private Arithmetic and Norm Helpers -/

private lemma int_two_mul_tri_add (t : ℤ) : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
  Int.mul_ediv_cancel' (Int.even_iff.mp (Int.even_mul_succ_self t) |> Int.dvd_of_emod_eq_zero)

private lemma int_two_mul_tri_sub (t : ℤ) : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
  Int.mul_ediv_cancel' (Int.even_iff.mp (Int.even_mul_pred_self t) |> Int.dvd_of_emod_eq_zero)

private lemma norm_pow_lt_one_of_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma tendsto_mul_atTop {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun k : ℕ ↦ m * k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left m h)
    fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hm⟩

/-! ### Residue-Class Splitting of $q$-Pochhammer Products -/

section QPochhammerSplitting

/-- Finite modulo-$m$ splitting of the $q$-Pochhammer symbol:
$(a; q)_{m k} = \prod_{r = 0}^{m - 1} (a q^r; q^m)_k$. -/
theorem qPochhammer_mul {R : Type*} [CommRing R] (m : ℕ) (a q : R) (k : ℕ) :
    TauCeti.qPochhammer a q (m * k) =
      ∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, TauCeti.qPochhammer_add, ih]
    have hprod :
        ∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) (k + 1) =
          (∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) k) *
            ∏ r ∈ Finset.range m, (1 - a * q ^ r * (q ^ m) ^ k) := by
      simp_rw [TauCeti.qPochhammer_succ, Finset.prod_mul_distrib]
    rw [hprod, TauCeti.qPochhammer_def]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← pow_mul]
    ring

/-- Infinite modulo-$m$ splitting of the $q$-Pochhammer product: for $m > 0$ and
$\lVert q \rVert < 1$, $(a; q)_\infty = \prod_{r = 0}^{m - 1} (a q^r; q^m)_\infty$. -/
theorem qPochhammerInf_eq_prod_mod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (m : ℕ) (hm : 0 < m) (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q =
      ∏ r ∈ Finset.range m, TauCeti.qPochhammerInf (a * q ^ r) (q ^ m) := by
  have hqm : ‖q ^ m‖ < 1 := norm_pow_lt_one_of_pos hq hm
  have hlim₁ : Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer a q (m * k))
      Filter.atTop (nhds (TauCeti.qPochhammerInf a q)) :=
    (TauCeti.tendsto_qPochhammer hq a).comp (tendsto_mul_atTop hm)
  have hlim₂ : Filter.Tendsto
      (fun k : ℕ ↦ ∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) k)
      Filter.atTop
      (nhds (∏ r ∈ Finset.range m, TauCeti.qPochhammerInf (a * q ^ r) (q ^ m))) :=
    tendsto_finsetProd _ fun r _ ↦ TauCeti.tendsto_qPochhammer hqm (a * q ^ r)
  exact tendsto_nhds_unique hlim₁ (hlim₂.congr fun k ↦ (qPochhammer_mul m a q k).symm)

end QPochhammerSplitting

/-! ### Berndt Entry 30 Theta-Function Identities -/

section Entry30

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 1 - 2 * k)
  invFun t := if t % 2 = 0 then Sum.inl (t / 2) else Sum.inr ((1 - t) / 2)
  left_inv x := by
    cases x with
    | inl k => simp
    | inr k =>
      have hmod : (1 - 2 * k) % 2 ≠ 0 := by omega
      simp only [Sum.elim_inr, hmod, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv t := by
    by_cases h : t % 2 = 0
    · simp only [h, ↓reduceIte, Sum.elim_inl]
      omega
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      omega

/-- Even--odd two-dissection of Ramanujan's general theta function: for $a \ne 0$ and
$\lVert a b \rVert < 1$,
$\mathfrak{f}(a, b) = \mathfrak{f}(a^3 b, a b^3) + a \mathfrak{f}(b / a, a^5 b^3)$. -/
theorem ramanujanTheta_two_dissect {a b : 𝕜} (ha : a ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b =
      ramanujanTheta (a ^ 3 * b) (a * b ^ 3) + a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) := by
  by_cases hb : b = 0
  · subst hb; simp
  have hsum : Summable fun t : ℤ ↦ a ^ (t * (t + 1) / 2) * b ^ (t * (t - 1) / 2) :=
    summable_ramanujanTheta hab
  let f : ℤ ⊕ ℤ → 𝕜 := fun c ↦
    a ^ (intEvenOddEquiv c * (intEvenOddEquiv c + 1) / 2) *
      b ^ (intEvenOddEquiv c * (intEvenOddEquiv c - 1) / 2)
  have hsum_comp : Summable f := intEvenOddEquiv.summable_iff.mpr hsum
  have hsplit := Summable.tsum_sum (f := f)
    (hsum_comp.comp_injective Sum.inl_injective)
    (hsum_comp.comp_injective Sum.inr_injective)
  rw [ramanujanTheta_def, ← intEvenOddEquiv.tsum_eq]
  change (∑' c : ℤ ⊕ ℤ, f c) = _
  rw [hsplit, ramanujanTheta_def, ramanujanTheta_def, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    change a ^ ((2 * k) * (2 * k + 1) / 2) * b ^ ((2 * k) * (2 * k - 1) / 2) =
      (a ^ 3 * b) ^ (k * (k + 1) / 2) * (a * b ^ 3) ^ (k * (k - 1) / 2)
    have h1 := int_two_mul_tri_add k
    have h2 := int_two_mul_tri_sub k
    have ha_exp : (2 * k) * (2 * k + 1) / 2 =
        3 * (k * (k + 1) / 2) + (k * (k - 1) / 2) := by
      have h := int_two_mul_tri_add (2 * k)
      linarith
    have hb_exp : (2 * k) * (2 * k - 1) / 2 =
        (k * (k + 1) / 2) + 3 * (k * (k - 1) / 2) := by
      have h := int_two_mul_tri_sub (2 * k)
      linarith
    rw [ha_exp, hb_exp, zpow_add₀ ha, zpow_add₀ hb, mul_zpow, mul_zpow,
      ← zpow_natCast a 3, ← zpow_natCast b 3, ← zpow_mul, ← zpow_mul,
      show (3 : ℤ) * (k * (k + 1) / 2) = (3 : ℕ) * (k * (k + 1) / 2) by rfl,
      show (3 : ℤ) * (k * (k - 1) / 2) = (3 : ℕ) * (k * (k - 1) / 2) by rfl]
    ring
  · refine tsum_congr fun k ↦ ?_
    change a ^ ((1 - 2 * k) * (1 - 2 * k + 1) / 2) * b ^ ((1 - 2 * k) * (1 - 2 * k - 1) / 2) =
      a * ((b / a) ^ (k * (k + 1) / 2) * (a ^ 5 * b ^ 3) ^ (k * (k - 1) / 2))
    have h1 := int_two_mul_tri_add k
    have h2 := int_two_mul_tri_sub k
    have ha_exp : (1 - 2 * k) * (1 - 2 * k + 1) / 2 =
        1 - (k * (k + 1) / 2) + 5 * (k * (k - 1) / 2) := by
      have h := int_two_mul_tri_add (1 - 2 * k)
      linarith
    have hb_exp : (1 - 2 * k) * (1 - 2 * k - 1) / 2 =
        (k * (k + 1) / 2) + 3 * (k * (k - 1) / 2) := by
      have h := int_two_mul_tri_sub (1 - 2 * k)
      linarith
    rw [ha_exp, hb_exp, zpow_add₀ ha, zpow_sub₀ ha, zpow_one, zpow_add₀ hb,
      div_zpow, mul_zpow, ← zpow_natCast a 5, ← zpow_natCast b 3, ← zpow_mul, ← zpow_mul,
      show (5 : ℤ) * (k * (k - 1) / 2) = (5 : ℕ) * (k * (k - 1) / 2) by rfl,
      show (3 : ℤ) * (k * (k - 1) / 2) = (3 : ℕ) * (k * (k - 1) / 2) by rfl]
    have ha_pow_ne : a ^ (k * (k + 1) / 2) ≠ 0 := zpow_ne_zero _ ha
    field_simp [ha_pow_ne]

/-- Product identity for Ramanujan's general theta function and $\psi$: for
$\lVert a b \rVert < 1$,
$\mathfrak{f}(a, a b^2) \mathfrak{f}(b, a^2 b) = \mathfrak{f}(a, b) \psi(a b)$. -/
theorem ramanujanTheta_mul_thetaPsi {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a (a * b ^ 2) * ramanujanTheta b (a ^ 2 * b) =
      ramanujanTheta a b * thetaPsi (a * b) := by
  have hab2 : ‖(a * b) ^ 2‖ < 1 := norm_pow_lt_one_of_pos hab two_pos
  have h1 : ‖a * (a * b ^ 2)‖ < 1 := by
    rwa [show a * (a * b ^ 2) = (a * b) ^ 2 by ring]
  have h2 : ‖b * (a ^ 2 * b)‖ < 1 := by
    rwa [show b * (a ^ 2 * b) = (a * b) ^ 2 by ring]
  rw [ramanujanTheta_eq_qPochhammerInf h1, ramanujanTheta_eq_qPochhammerInf h2,
    ramanujanTheta_eq_qPochhammerInf hab, thetaPsi_eq_qPochhammerInf_div hab,
    show a * (a * b ^ 2) = (a * b) ^ 2 by ring,
    show b * (a ^ 2 * b) = (a * b) ^ 2 by ring]
  have hev_a : TauCeti.qPochhammerInf (-a) (a * b) =
      TauCeti.qPochhammerInf (-a) ((a * b) ^ 2) *
        TauCeti.qPochhammerInf (-(a ^ 2 * b)) ((a * b) ^ 2) := by
    simpa [show -a * (a * b) = -(a ^ 2 * b) by ring] using
      QCalculus.qPochhammerInf_eq_mul_even_odd (-a) hab
  have hev_b : TauCeti.qPochhammerInf (-b) (a * b) =
      TauCeti.qPochhammerInf (-b) ((a * b) ^ 2) *
        TauCeti.qPochhammerInf (-(a * b ^ 2)) ((a * b) ^ 2) := by
    simpa [show -b * (a * b) = -(a * b ^ 2) by ring] using
      QCalculus.qPochhammerInf_eq_mul_even_odd (-b) hab
  have hev_ab : TauCeti.qPochhammerInf (a * b) (a * b) =
      TauCeti.qPochhammerInf (a * b) ((a * b) ^ 2) *
        TauCeti.qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2) := by
    simpa [sq] using QCalculus.qPochhammerInf_eq_mul_even_odd (a * b) hab
  have hden_ne : TauCeti.qPochhammerInf (a * b) ((a * b) ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hab2 hab
  rw [hev_a, hev_b, hev_ab, ← mul_div_assoc]
  exact (eq_div_iff hden_ne).mpr (by ring)

/-- Sign-reflection product identity for Ramanujan's general theta function: for
$\lVert a b \rVert < 1$,
$\mathfrak{f}(a, b) \mathfrak{f}(-a, -b) = \mathfrak{f}(-a^2, -b^2) \phi(-a b)$. -/
theorem ramanujanTheta_mul_neg {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b * ramanujanTheta (-a) (-b) =
      ramanujanTheta (-a ^ 2) (-b ^ 2) * thetaPhi (-a * b) := by
  have hnab : ‖-a * b‖ < 1 := by simpa [neg_mul] using hab
  have hneg : ‖(-a) * (-b)‖ < 1 := by simpa [neg_mul_neg] using hab
  have hsq : ‖(-a ^ 2) * (-b ^ 2)‖ < 1 := by
    rw [show (-a ^ 2) * (-b ^ 2) = (a * b) ^ 2 by ring]
    exact norm_pow_lt_one_of_pos hab two_pos
  rw [ramanujanTheta_eq_qPochhammerInf hab, ramanujanTheta_eq_qPochhammerInf hneg,
    ramanujanTheta_eq_qPochhammerInf hsq, thetaPhi_eq_qPochhammerInf hnab,
    neg_mul_neg, neg_neg, neg_neg, neg_neg, neg_neg,
    show (-a ^ 2) * (-b ^ 2) = (a * b) ^ 2 by ring,
    show -(-a * b) = a * b by ring,
    show (-a * b) ^ 2 = (a * b) ^ 2 by ring]
  have hsq_a := QCalculus.qPochhammerInf_sq_eq_mul_neg a hab
  have hsq_b := QCalculus.qPochhammerInf_sq_eq_mul_neg b hab
  have hev_ab : TauCeti.qPochhammerInf (a * b) (a * b) =
      TauCeti.qPochhammerInf (a * b) ((a * b) ^ 2) *
        TauCeti.qPochhammerInf ((a * b) ^ 2) ((a * b) ^ 2) := by
    simpa [sq] using QCalculus.qPochhammerInf_eq_mul_even_odd (a * b) hab
  rw [hsq_a, hsq_b, hev_ab]
  ring

omit [CompleteSpace 𝕜] in
/-- Absolute summability of the triangular-number series defining $\psi(q)$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_thetaPsi {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun t : ℕ ↦ ‖q ^ (t * (t + 1) / 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_pow]
  have hle : t ≤ t * (t + 1) / 2 := by
    have h2 : 2 * t ≤ t * (t + 1) := by
      cases t with
      | zero => simp
      | succ k => nlinarith
    omega
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle

/-- Summability of the triangular-number series defining $\psi(q)$ for $\lVert q \rVert < 1$. -/
theorem summable_thetaPsi {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun t : ℕ ↦ q ^ (t * (t + 1) / 2) :=
  (summable_norm_thetaPsi hq).of_norm

private def intNatSplitEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -(n : ℤ) - 1)
  invFun k := if 0 ≤ k then Sum.inl k.toNat else Sum.inr (-k - 1).toNat
  left_inv x := by
    cases x with
    | inl n => simp
    | inr n =>
      have hneg : ¬ (0 ≤ -(n : ℤ) - 1) := by omega
      simp only [Sum.elim_inr, hneg, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv k := by
    by_cases h : 0 ≤ k
    · simp only [h, ↓reduceIte, Sum.elim_inl]
      omega
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      omega

/-- Bilateral triangular-number series $\sum_{k \in \mathbb{Z}} q^{k(k+1)/2} = 2 \psi(q)$ for
$\lVert q \rVert < 1$. -/
theorem tsum_int_tri_eq_two_mul_thetaPsi {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, q ^ (k * (k + 1) / 2)) = 2 * thetaPsi q := by
  have hpos : ∀ n : ℕ, q ^ (((n : ℤ) * ((n : ℤ) + 1) / 2)) = q ^ (n * (n + 1) / 2) := by
    intro n
    have hcast : ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      rw [Int.natCast_ediv]; push_cast; rfl
    rw [hcast, zpow_natCast]
  have hneg : ∀ n : ℕ,
      q ^ ((-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) / 2) = q ^ (n * (n + 1) / 2) := by
    intro n
    have hcast : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      have h1 : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
      rw [h1, Int.natCast_ediv]; push_cast; rfl
    rw [hcast, zpow_natCast]
  let f : ℕ ⊕ ℕ → 𝕜 := fun c ↦ q ^ (intNatSplitEquiv c * (intNatSplitEquiv c + 1) / 2)
  have hL_eq : ∀ n : ℕ, f (Sum.inl n) = q ^ (n * (n + 1) / 2) := hpos
  have hR_eq : ∀ n : ℕ, f (Sum.inr n) = q ^ (n * (n + 1) / 2) := hneg
  have hsumL : Summable (f ∘ Sum.inl) := (summable_thetaPsi hq).congr fun n ↦ (hL_eq n).symm
  have hsumR : Summable (f ∘ Sum.inr) := (summable_thetaPsi hq).congr fun n ↦ (hR_eq n).symm
  rw [← intNatSplitEquiv.tsum_eq]
  change (∑' c : ℕ ⊕ ℕ, f c) = 2 * thetaPsi q
  rw [Summable.tsum_sum hsumL hsumR, tsum_congr hL_eq, tsum_congr hR_eq, ← thetaPsi_def]
  ring

private def intProdParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p ↦ (p.1 + p.2, p.1 - p.2)) (fun p ↦ (p.2 - p.1 + 1, -p.2 - p.1))
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((1 - (p.1 + p.2)) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨r, k⟩
      have hmod : (r + k + (r - k)) % 2 = 0 := by omega
      simp only [Sum.elim_inl, hmod, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
      constructor <;> omega
    | inr p =>
      rcases p with ⟨r, k⟩
      have hmod : (k - r + 1 + (-k - r)) % 2 ≠ 0 := by omega
      simp only [Sum.elim_inr, hmod, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      constructor <;> omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    by_cases h : (m + n) % 2 = 0
    · simp only [h, ↓reduceIte, Sum.elim_inl, Prod.mk.injEq]
      constructor <;> omega
    · simp only [h, ↓reduceIte, Sum.elim_inr, Prod.mk.injEq]
      constructor <;> omega

/-- Squaring identity for Ramanujan's general theta function: for $a \ne 0$ and
$\lVert a b \rVert < 1$,
$\mathfrak{f}(a, b)^2 = \mathfrak{f}(a^2, b^2) \phi(a b) +
2 a \mathfrak{f}(b / a, a^3 b) \psi(a^2 b^2)$. -/
theorem ramanujanTheta_sq_eq {a b : 𝕜} (ha : a ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b ^ 2 =
      ramanujanTheta (a ^ 2) (b ^ 2) * thetaPhi (a * b) +
        2 * a * ramanujanTheta (b / a) (a ^ 3 * b) * thetaPsi (a ^ 2 * b ^ 2) := by
  by_cases hb : b = 0
  · subst hb
    have hphi0 : thetaPhi (0 : 𝕜) = 1 := by rw [thetaPhi_def]; simp
    have hpsi0 : thetaPsi (0 : 𝕜) = 1 := by
      rw [thetaPsi_eq_ramanujanTheta (by simp)]; simp
    simp [hphi0, hpsi0]
    ring
  have hab2 : ‖(a * b) ^ 2‖ < 1 := norm_pow_lt_one_of_pos hab two_pos
  have hab2' : ‖a ^ 2 * b ^ 2‖ < 1 := by rwa [show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring]
  have hnorm := summable_norm_ramanujanTheta hab
  let g : ℤ → 𝕜 := fun t ↦ a ^ (t * (t + 1) / 2) * b ^ (t * (t - 1) / 2)
  have hprod_norm : Summable fun p : ℤ × ℤ ↦ ‖g p.1 * g p.2‖ := by
    refine (hnorm.mul_of_nonneg hnorm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
    exact (norm_mul (g p.1) (g p.2)).symm
  have hprod_sum : Summable fun p : ℤ × ℤ ↦ g p.1 * g p.2 := hprod_norm.of_norm
  have hsq_eq : ramanujanTheta a b ^ 2 = ∑' p : ℤ × ℤ, g p.1 * g p.2 := by
    rw [sq, ramanujanTheta_def]
    exact tsum_mul_tsum_of_summable_norm hnorm hnorm
  let f : (ℤ × ℤ) ⊕ (ℤ × ℤ) → 𝕜 := fun c ↦
    g (intProdParityEquiv c).1 * g (intProdParityEquiv c).2
  have hcomp_sum : Summable f := intProdParityEquiv.summable_iff.mpr hprod_sum
  have hsplit := Summable.tsum_sum (f := f)
    (hcomp_sum.comp_injective Sum.inl_injective)
    (hcomp_sum.comp_injective Sum.inr_injective)
  rw [hsq_eq, ← intProdParityEquiv.tsum_eq]
  change (∑' c : (ℤ × ℤ) ⊕ (ℤ × ℤ), f c) = _
  rw [hsplit]
  congr 1
  · have hterm_even : ∀ p : ℤ × ℤ,
        g (p.1 + p.2) * g (p.1 - p.2) =
          ((a ^ 2) ^ (p.1 * (p.1 + 1) / 2) * (b ^ 2) ^ (p.1 * (p.1 - 1) / 2)) *
            (a * b) ^ (p.2 ^ 2) := by
      rintro ⟨r, k⟩
      dsimp only [g]
      have h1 := int_two_mul_tri_add r
      have h2 := int_two_mul_tri_sub r
      have ha_exp : (r + k) * (r + k + 1) / 2 + (r - k) * (r - k + 1) / 2 =
          2 * (r * (r + 1) / 2) + k ^ 2 := by
        have h3 := int_two_mul_tri_add (r + k)
        have h4 := int_two_mul_tri_add (r - k)
        linarith
      have hb_exp : (r + k) * (r + k - 1) / 2 + (r - k) * (r - k - 1) / 2 =
          2 * (r * (r - 1) / 2) + k ^ 2 := by
        have h3 := int_two_mul_tri_sub (r + k)
        have h4 := int_two_mul_tri_sub (r - k)
        linarith
      rw [mul_mul_mul_comm, ← zpow_add₀ ha, ← zpow_add₀ hb, ha_exp, hb_exp,
        zpow_add₀ ha, zpow_add₀ hb, mul_zpow,
        ← zpow_natCast a 2, ← zpow_natCast b 2, ← zpow_mul, ← zpow_mul,
        show (2 : ℤ) * (r * (r + 1) / 2) = (2 : ℕ) * (r * (r + 1) / 2) by rfl,
        show (2 : ℤ) * (r * (r - 1) / 2) = (2 : ℕ) * (r * (r - 1) / 2) by rfl]
      ring
    have hnorm1 : Summable fun r : ℤ ↦
        ‖(a ^ 2) ^ (r * (r + 1) / 2) * (b ^ 2) ^ (r * (r - 1) / 2)‖ :=
      summable_norm_ramanujanTheta hab2'
    have hnorm2 : Summable fun k : ℤ ↦ ‖(a * b) ^ (k ^ 2)‖ := by
      have hab_sq : ‖(a * b) * (a * b)‖ < 1 := by rwa [← sq]
      have h := summable_norm_ramanujanTheta hab_sq
      refine h.congr fun k ↦ ?_
      have h1 := int_two_mul_tri_add k
      have h2 := int_two_mul_tri_sub k
      have hk : k * (k + 1) / 2 + k * (k - 1) / 2 = k ^ 2 := by linarith
      rw [← zpow_add₀ (mul_ne_zero ha hb), hk]
    calc
      (∑' p : ℤ × ℤ, g (p.1 + p.2) * g (p.1 - p.2))
        = ∑' p : ℤ × ℤ,
            ((a ^ 2) ^ (p.1 * (p.1 + 1) / 2) * (b ^ 2) ^ (p.1 * (p.1 - 1) / 2)) *
              (a * b) ^ (p.2 ^ 2) := tsum_congr hterm_even
      _ = (∑' r : ℤ, (a ^ 2) ^ (r * (r + 1) / 2) * (b ^ 2) ^ (r * (r - 1) / 2)) *
            (∑' k : ℤ, (a * b) ^ (k ^ 2)) :=
          (tsum_mul_tsum_of_summable_norm hnorm1 hnorm2).symm
      _ = ramanujanTheta (a ^ 2) (b ^ 2) * thetaPhi (a * b) := by
          rw [← ramanujanTheta_def, ← thetaPhi_eq_tsum_sq]
  · have hterm_odd : ∀ p : ℤ × ℤ,
        g (p.2 - p.1 + 1) * g (-p.2 - p.1) =
          a * (((b / a) ^ (p.1 * (p.1 + 1) / 2) * (a ^ 3 * b) ^ (p.1 * (p.1 - 1) / 2)) *
            (a ^ 2 * b ^ 2) ^ (p.2 * (p.2 + 1) / 2)) := by
      rintro ⟨r, k⟩
      dsimp only [g]
      have h1 := int_two_mul_tri_add r
      have h2 := int_two_mul_tri_sub r
      have h3 := int_two_mul_tri_add k
      have ha_exp : (k - r + 1) * (k - r + 1 + 1) / 2 + (-k - r) * (-k - r + 1) / 2 =
          1 - (r * (r + 1) / 2) + 3 * (r * (r - 1) / 2) + 2 * (k * (k + 1) / 2) := by
        have hm := int_two_mul_tri_add (k - r + 1)
        have hn := int_two_mul_tri_add (-k - r)
        linarith
      have hb_exp : (k - r + 1) * (k - r + 1 - 1) / 2 + (-k - r) * (-k - r - 1) / 2 =
          (r * (r + 1) / 2) + (r * (r - 1) / 2) + 2 * (k * (k + 1) / 2) := by
        have hm := int_two_mul_tri_sub (k - r + 1)
        have hn := int_two_mul_tri_sub (-k - r)
        linarith
      rw [mul_mul_mul_comm, ← zpow_add₀ ha, ← zpow_add₀ hb, ha_exp, hb_exp,
        zpow_add₀ ha, zpow_add₀ ha, zpow_sub₀ ha, zpow_one, zpow_add₀ hb, zpow_add₀ hb,
        div_zpow, mul_zpow, mul_zpow,
        ← zpow_natCast a 3, ← zpow_natCast a 2, ← zpow_natCast b 2,
        ← zpow_mul, ← zpow_mul, ← zpow_mul,
        show (3 : ℤ) * (r * (r - 1) / 2) = (3 : ℕ) * (r * (r - 1) / 2) by rfl,
        show (2 : ℤ) * (k * (k + 1) / 2) = (2 : ℕ) * (k * (k + 1) / 2) by rfl]
      have ha_pow_ne : a ^ (r * (r + 1) / 2) ≠ 0 := zpow_ne_zero _ ha
      field_simp [ha_pow_ne]
    have hnorm1 : Summable fun r : ℤ ↦
        ‖(b / a) ^ (r * (r + 1) / 2) * (a ^ 3 * b) ^ (r * (r - 1) / 2)‖ := by
      have hba : ‖(b / a) * (a ^ 3 * b)‖ < 1 := by
        rwa [show (b / a) * (a ^ 3 * b) = a ^ 2 * b ^ 2 by field_simp [ha]]
      exact summable_norm_ramanujanTheta hba
    have hnorm2 : Summable fun k : ℤ ↦ ‖(a ^ 2 * b ^ 2) ^ (k * (k + 1) / 2)‖ := by
      rw [← intNatSplitEquiv.summable_iff]
      refine Summable.sum _ ?_ ?_
      · refine (summable_norm_thetaPsi hab2').congr fun n ↦ ?_
        have hcast : ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
          rw [Int.natCast_ediv]; push_cast; rfl
        change ‖(a ^ 2 * b ^ 2) ^ (n * (n + 1) / 2)‖ =
          ‖(a ^ 2 * b ^ 2) ^ ((n : ℤ) * ((n : ℤ) + 1) / 2)‖
        rw [hcast, zpow_natCast]
      · refine (summable_norm_thetaPsi hab2').congr fun n ↦ ?_
        have hcast : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) / 2 =
            ((n * (n + 1) / 2 : ℕ) : ℤ) := by
          have h1 : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
          rw [h1, Int.natCast_ediv]; push_cast; rfl
        change ‖(a ^ 2 * b ^ 2) ^ (n * (n + 1) / 2)‖ =
          ‖(a ^ 2 * b ^ 2) ^ ((-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) / 2)‖
        rw [hcast, zpow_natCast]
    calc
      (∑' p : ℤ × ℤ, g (p.2 - p.1 + 1) * g (-p.2 - p.1))
        = ∑' p : ℤ × ℤ,
            a * (((b / a) ^ (p.1 * (p.1 + 1) / 2) * (a ^ 3 * b) ^ (p.1 * (p.1 - 1) / 2)) *
              (a ^ 2 * b ^ 2) ^ (p.2 * (p.2 + 1) / 2)) := tsum_congr hterm_odd
      _ = a * ∑' p : ℤ × ℤ,
            ((b / a) ^ (p.1 * (p.1 + 1) / 2) * (a ^ 3 * b) ^ (p.1 * (p.1 - 1) / 2)) *
              (a ^ 2 * b ^ 2) ^ (p.2 * (p.2 + 1) / 2) := tsum_mul_left
      _ = a * ((∑' r : ℤ, (b / a) ^ (r * (r + 1) / 2) * (a ^ 3 * b) ^ (r * (r - 1) / 2)) *
            (∑' k : ℤ, (a ^ 2 * b ^ 2) ^ (k * (k + 1) / 2))) := by
          rw [tsum_mul_tsum_of_summable_norm hnorm1 hnorm2]
      _ = 2 * a * ramanujanTheta (b / a) (a ^ 3 * b) * thetaPsi (a ^ 2 * b ^ 2) := by
          rw [← ramanujanTheta_def, tsum_int_tri_eq_two_mul_thetaPsi hab2']
          ring

/-- General reciprocal-difference identity for Entry 30 theta quotients: if
$S = a \mathfrak{f}(b / a, a^5 b^3) / \mathfrak{f}(a^3 b, a b^3)$ with $a \ne 0$,
$\lVert a b \rVert < 1$, and nonvanishing numerator and denominator, then
$1 / S - S = \phi(-a b) \mathfrak{f}(-a^2, -b^2) /
(a \psi(a^2 b^2) \mathfrak{f}(b / a, a^3 b))$. -/
theorem thetaQuot_inv_sub {S a b : 𝕜} (ha : a ≠ 0) (hab : ‖a * b‖ < 1)
    (hU : ramanujanTheta (b / a) (a ^ 5 * b ^ 3) ≠ 0)
    (hW : ramanujanTheta (a ^ 3 * b) (a * b ^ 3) ≠ 0)
    (hS : S = a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) /
      ramanujanTheta (a ^ 3 * b) (a * b ^ 3)) :
    1 / S - S =
      thetaPhi (-a * b) * ramanujanTheta (-a ^ 2) (-b ^ 2) /
        (a * thetaPsi (a ^ 2 * b ^ 2) * ramanujanTheta (b / a) (a ^ 3 * b)) := by
  have hneg : ‖(-a) * (-b)‖ < 1 := by simpa [neg_mul_neg] using hab
  have hba : ‖(b / a) * (a ^ 3 * b)‖ < 1 := by
    rw [show (b / a) * (a ^ 3 * b) = (a * b) ^ 2 by field_simp [ha]]
    exact norm_pow_lt_one_of_pos hab two_pos
  have hd1 := ramanujanTheta_two_dissect ha hab
  have hd2 := ramanujanTheta_two_dissect (neg_ne_zero.mpr ha) hneg
  rw [show (-a) ^ 3 * (-b) = a ^ 3 * b by ring,
    show (-a) * (-b) ^ 3 = a * b ^ 3 by ring,
    neg_div_neg_eq,
    show (-a) ^ 5 * (-b) ^ 3 = a ^ 5 * b ^ 3 by ring] at hd2
  have hprod_num :
      ramanujanTheta (a ^ 3 * b) (a * b ^ 3) ^ 2 -
          a ^ 2 * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) ^ 2 =
        thetaPhi (-a * b) * ramanujanTheta (-a ^ 2) (-b ^ 2) := by
    calc
      ramanujanTheta (a ^ 3 * b) (a * b ^ 3) ^ 2 -
          a ^ 2 * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) ^ 2
        = ramanujanTheta a b * ramanujanTheta (-a) (-b) := by
            rw [hd1, hd2]; ring
      _ = thetaPhi (-a * b) * ramanujanTheta (-a ^ 2) (-b ^ 2) := by
            rw [ramanujanTheta_mul_neg hab, mul_comm]
  have hprod_den :
      ramanujanTheta (b / a) (a ^ 5 * b ^ 3) * ramanujanTheta (a ^ 3 * b) (a * b ^ 3) =
        ramanujanTheta (b / a) (a ^ 3 * b) * thetaPsi (a ^ 2 * b ^ 2) := by
    have h := ramanujanTheta_mul_thetaPsi hba
    rw [show (b / a) * (a ^ 3 * b) ^ 2 = a ^ 5 * b ^ 3 by field_simp [ha],
      show (b / a) ^ 2 * (a ^ 3 * b) = a * b ^ 3 by field_simp [ha],
      show (b / a) * (a ^ 3 * b) = a ^ 2 * b ^ 2 by field_simp [ha]] at h
    exact h
  rw [hS]
  have hcalc :
      1 / (a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) /
          ramanujanTheta (a ^ 3 * b) (a * b ^ 3)) -
        a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) /
          ramanujanTheta (a ^ 3 * b) (a * b ^ 3) =
        (ramanujanTheta (a ^ 3 * b) (a * b ^ 3) ^ 2 -
          a ^ 2 * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) ^ 2) /
          (a * (ramanujanTheta (b / a) (a ^ 5 * b ^ 3) *
            ramanujanTheta (a ^ 3 * b) (a * b ^ 3))) := by
    field_simp [ha, hU, hW]
  rw [hcalc, hprod_num, hprod_den]
  ring

/-- General reciprocal-sum identity for Entry 30 theta quotients: if
$S = a \mathfrak{f}(b / a, a^5 b^3) / \mathfrak{f}(a^3 b, a b^3)$ with $a \ne 0$,
$\lVert a b \rVert < 1$, and nonvanishing numerator and denominator, then
$1 / S + S = \phi(a b) \mathfrak{f}(a^2, b^2) /
(a \psi(a^2 b^2) \mathfrak{f}(b / a, a^3 b))$. -/
theorem thetaQuot_inv_add {S a b : 𝕜} (ha : a ≠ 0) (hab : ‖a * b‖ < 1)
    (hU : ramanujanTheta (b / a) (a ^ 5 * b ^ 3) ≠ 0)
    (hW : ramanujanTheta (a ^ 3 * b) (a * b ^ 3) ≠ 0)
    (hS : S = a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) /
      ramanujanTheta (a ^ 3 * b) (a * b ^ 3)) :
    1 / S + S =
      thetaPhi (a * b) * ramanujanTheta (a ^ 2) (b ^ 2) /
        (a * thetaPsi (a ^ 2 * b ^ 2) * ramanujanTheta (b / a) (a ^ 3 * b)) := by
  have hba : ‖(b / a) * (a ^ 3 * b)‖ < 1 := by
    rw [show (b / a) * (a ^ 3 * b) = (a * b) ^ 2 by field_simp [ha]]
    exact norm_pow_lt_one_of_pos hab two_pos
  have hd1 := ramanujanTheta_two_dissect ha hab
  have hprod_den :
      ramanujanTheta (b / a) (a ^ 5 * b ^ 3) * ramanujanTheta (a ^ 3 * b) (a * b ^ 3) =
        ramanujanTheta (b / a) (a ^ 3 * b) * thetaPsi (a ^ 2 * b ^ 2) := by
    have h := ramanujanTheta_mul_thetaPsi hba
    rw [show (b / a) * (a ^ 3 * b) ^ 2 = a ^ 5 * b ^ 3 by field_simp [ha],
      show (b / a) ^ 2 * (a ^ 3 * b) = a * b ^ 3 by field_simp [ha],
      show (b / a) * (a ^ 3 * b) = a ^ 2 * b ^ 2 by field_simp [ha]] at h
    exact h
  have hsum_num :
      ramanujanTheta (a ^ 3 * b) (a * b ^ 3) ^ 2 +
          a ^ 2 * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) ^ 2 =
        thetaPhi (a * b) * ramanujanTheta (a ^ 2) (b ^ 2) := by
    have hsq := ramanujanTheta_sq_eq ha hab
    rw [hd1] at hsq
    linear_combination hsq - 2 * a * hprod_den
  rw [hS]
  have hcalc :
      1 / (a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) /
          ramanujanTheta (a ^ 3 * b) (a * b ^ 3)) +
        a * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) /
          ramanujanTheta (a ^ 3 * b) (a * b ^ 3) =
        (ramanujanTheta (a ^ 3 * b) (a * b ^ 3) ^ 2 +
          a ^ 2 * ramanujanTheta (b / a) (a ^ 5 * b ^ 3) ^ 2) /
          (a * (ramanujanTheta (b / a) (a ^ 5 * b ^ 3) *
            ramanujanTheta (a ^ 3 * b) (a * b ^ 3))) := by
    field_simp [ha, hU, hW]
  rw [hcalc, hsum_num, hprod_den]
  ring

end Entry30

/-! ### Berndt Entry 18 Septic Theta-Product Identities -/

section Entry18

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Septic positive theta-product identity: for $\lVert q \rVert < 1$,
$\mathfrak{f}(q, q^6) \mathfrak{f}(q^2, q^5) \mathfrak{f}(q^3, q^4) =
\frac{f(-q^7)^2 \phi(-q^7)}{\chi(-q)}$. -/
theorem theta_septic_prod_pos {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 6) * ramanujanTheta (q ^ 2) (q ^ 5) * ramanujanTheta (q ^ 3) (q ^ 4) =
      thetaFNeg (q ^ 7) ^ 2 * thetaPhi (-q ^ 7) / thetaChi (-q) := by
  have hq7 : ‖q ^ 7‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have hnq7 : ‖-q ^ 7‖ < 1 := by simpa using hq7
  have h1 : ‖q * q ^ 6‖ < 1 := by rwa [show q * q ^ 6 = q ^ 7 by ring]
  have h2 : ‖q ^ 2 * q ^ 5‖ < 1 := by rwa [show q ^ 2 * q ^ 5 = q ^ 7 by ring]
  have h3 : ‖q ^ 3 * q ^ 4‖ < 1 := by rwa [show q ^ 3 * q ^ 4 = q ^ 7 by ring]
  rw [ramanujanTheta_eq_qPochhammerInf h1, ramanujanTheta_eq_qPochhammerInf h2,
    ramanujanTheta_eq_qPochhammerInf h3,
    show q * q ^ 6 = q ^ 7 by ring, show q ^ 2 * q ^ 5 = q ^ 7 by ring,
    show q ^ 3 * q ^ 4 = q ^ 7 by ring,
    thetaFNeg_eq_qPochhammerInf hq7, thetaPhi_eq_qPochhammerInf_div hnq7,
    thetaChi_def, neg_neg, neg_neg, show (-q) ^ 2 = q ^ 2 by ring]
  have hsplit := qPochhammerInf_eq_prod_mod 7 (by decide) (-q) hq
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
    pow_one, mul_one] at hsplit
  rw [show -q * q = -q ^ 2 by ring, show -q * q ^ 2 = -q ^ 3 by ring,
    show -q * q ^ 3 = -q ^ 4 by ring, show -q * q ^ 4 = -q ^ 5 by ring,
    show -q * q ^ 5 = -q ^ 6 by ring, show -q * q ^ 6 = -q ^ 7 by ring] at hsplit
  have heuler : TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2) = 1 :=
    QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have hden1 : TauCeti.qPochhammerInf (-q ^ 7) (q ^ 7) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq7 hnq7
  have hden2 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq two_pos) hq
  field_simp [hden1, hden2]
  have hL :
      TauCeti.qPochhammerInf (-q) (q ^ 7) * TauCeti.qPochhammerInf (-q ^ 6) (q ^ 7) *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3 *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 7) * TauCeti.qPochhammerInf (-q ^ 5) (q ^ 7) *
        TauCeti.qPochhammerInf (-q ^ 3) (q ^ 7) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 7) *
        TauCeti.qPochhammerInf (-q ^ 7) (q ^ 7) =
        TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3 := by
    rw [hsplit]; ring
  linear_combination TauCeti.qPochhammerInf q (q ^ 2) * hL +
    TauCeti.qPochhammerInf (q ^ 7) (q ^ 7) ^ 3 * heuler

/-- Septic negative theta-product identity: for $\lVert q \rVert < 1$,
$\mathfrak{f}(-q, -q^6) \mathfrak{f}(-q^2, -q^5) \mathfrak{f}(-q^3, -q^4) = f(-q) f(-q^7)^2$. -/
theorem theta_septic_prod_neg {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanTheta (-q) (-q ^ 6) * ramanujanTheta (-q ^ 2) (-q ^ 5) *
        ramanujanTheta (-q ^ 3) (-q ^ 4) =
      thetaFNeg q * thetaFNeg (q ^ 7) ^ 2 := by
  have hq7 : ‖q ^ 7‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have h1 : ‖(-q) * (-q ^ 6)‖ < 1 := by rwa [show (-q) * (-q ^ 6) = q ^ 7 by ring]
  have h2 : ‖(-q ^ 2) * (-q ^ 5)‖ < 1 := by rwa [show (-q ^ 2) * (-q ^ 5) = q ^ 7 by ring]
  have h3 : ‖(-q ^ 3) * (-q ^ 4)‖ < 1 := by rwa [show (-q ^ 3) * (-q ^ 4) = q ^ 7 by ring]
  rw [ramanujanTheta_eq_qPochhammerInf h1, ramanujanTheta_eq_qPochhammerInf h2,
    ramanujanTheta_eq_qPochhammerInf h3,
    show (-q) * (-q ^ 6) = q ^ 7 by ring, show (-q ^ 2) * (-q ^ 5) = q ^ 7 by ring,
    show (-q ^ 3) * (-q ^ 4) = q ^ 7 by ring,
    neg_neg, neg_neg, neg_neg, neg_neg, neg_neg, neg_neg,
    thetaFNeg_eq_qPochhammerInf hq, thetaFNeg_eq_qPochhammerInf hq7]
  have hsplit := qPochhammerInf_eq_prod_mod 7 (by decide) q hq
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
    pow_one, mul_one] at hsplit
  rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
    show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring,
    show q * q ^ 5 = q ^ 6 by ring, show q * q ^ 6 = q ^ 7 by ring] at hsplit
  rw [hsplit]
  ring

/-- Septic odd-exponent theta-product identity: for $\lVert q \rVert < 1$,
$\mathfrak{f}(q, q^{13}) \mathfrak{f}(q^3, q^{11}) \mathfrak{f}(q^5, q^9) =
\chi(q) \psi(-q^7) f(-q^{14})^2$. -/
theorem theta_septic_prod_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 13) * ramanujanTheta (q ^ 3) (q ^ 11) * ramanujanTheta (q ^ 5) (q ^ 9) =
      thetaChi q * thetaPsi (-q ^ 7) * thetaFNeg (q ^ 14) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have hq7 : ‖q ^ 7‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have hnq7 : ‖-q ^ 7‖ < 1 := by simpa using hq7
  have hq14 : ‖q ^ 14‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have h1 : ‖q * q ^ 13‖ < 1 := by rwa [show q * q ^ 13 = q ^ 14 by ring]
  have h2 : ‖q ^ 3 * q ^ 11‖ < 1 := by rwa [show q ^ 3 * q ^ 11 = q ^ 14 by ring]
  have h3 : ‖q ^ 5 * q ^ 9‖ < 1 := by rwa [show q ^ 5 * q ^ 9 = q ^ 14 by ring]
  rw [ramanujanTheta_eq_qPochhammerInf h1, ramanujanTheta_eq_qPochhammerInf h2,
    ramanujanTheta_eq_qPochhammerInf h3,
    show q * q ^ 13 = q ^ 14 by ring, show q ^ 3 * q ^ 11 = q ^ 14 by ring,
    show q ^ 5 * q ^ 9 = q ^ 14 by ring,
    thetaChi_def, thetaPsi_eq_qPochhammerInf_div hnq7, thetaFNeg_eq_qPochhammerInf hq14,
    show (-q ^ 7) ^ 2 = q ^ 14 by ring]
  have hsplit := qPochhammerInf_eq_prod_mod 7 (by decide) (-q) hq2
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
    pow_one, mul_one] at hsplit
  rw [show (q ^ 2) ^ 7 = q ^ 14 by ring,
    show -q * q ^ 2 = -q ^ 3 by ring,
    show -q * (q ^ 2) ^ 2 = -q ^ 5 by ring,
    show -q * (q ^ 2) ^ 3 = -q ^ 7 by ring,
    show -q * (q ^ 2) ^ 4 = -q ^ 9 by ring,
    show -q * (q ^ 2) ^ 5 = -q ^ 11 by ring,
    show -q * (q ^ 2) ^ 6 = -q ^ 13 by ring] at hsplit
  have hden_ne : TauCeti.qPochhammerInf (-q ^ 7) (q ^ 14) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq14 hnq7
  rw [hsplit]
  field_simp [hden_ne]

end Entry18

/-! ### Auxiliary $\psi$-Quotient and Positivity Lemmas -/

section AuxiliaryPsi

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Quotient identity $f(-q^2) / \chi(-q) = \psi(q)$ for $\lVert q \rVert < 1$. -/
theorem thetaFNeg_sq_div_thetaChi_neg {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaFNeg (q ^ 2) / thetaChi (-q) = thetaPsi q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  rw [thetaFNeg_eq_qPochhammerInf hq2, thetaChi_def, neg_neg, show (-q) ^ 2 = q ^ 2 by ring,
    thetaPsi_eq_qPochhammerInf_div hq]

/-- Quotient identity $f(-q^2) / \chi(q) = \psi(-q)$ for $\lVert q \rVert < 1$. -/
theorem thetaFNeg_sq_div_thetaChi {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaFNeg (q ^ 2) / thetaChi q = thetaPsi (-q) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  simpa [neg_neg, show (-q) ^ 2 = q ^ 2 by ring] using thetaFNeg_sq_div_thetaChi_neg hnq

/-- Strict inequality $\psi(-q) < \psi(q)$ for every real $0 < q < 1$. -/
theorem thetaPsi_neg_lt_thetaPsi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    thetaPsi (-q) < thetaPsi q := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hnqn : ‖-q‖ < 1 := by simpa using hqn
  have hs1 : Summable fun t : ℕ ↦ q ^ (t * (t + 1) / 2) := summable_thetaPsi hqn
  have hs2 : Summable fun t : ℕ ↦ (-q) ^ (t * (t + 1) / 2) := summable_thetaPsi hnqn
  have hnonneg : ∀ t : ℕ, 0 ≤ q ^ (t * (t + 1) / 2) - (-q) ^ (t * (t + 1) / 2) := by
    intro t
    have hpow : 0 ≤ q ^ (t * (t + 1) / 2) := pow_nonneg hq0.le _
    rcases Nat.even_or_odd (t * (t + 1) / 2) with hev | hodd
    · rw [hev.neg_pow, sub_self]
    · rw [hodd.neg_pow, sub_neg_eq_add]
      linarith
  have hge : 2 * q ≤ thetaPsi q - thetaPsi (-q) := by
    rw [thetaPsi_def, thetaPsi_def, ← hs1.tsum_sub hs2]
    have h1 := (hs1.sub hs2).le_tsum 1 (fun t _ ↦ hnonneg t)
    simpa [show 1 * (1 + 1) / 2 = 1 by decide, two_mul, sub_neg_eq_add] using h1
  linarith

end AuxiliaryPsi

end Papers.arxiv_2305_14988
