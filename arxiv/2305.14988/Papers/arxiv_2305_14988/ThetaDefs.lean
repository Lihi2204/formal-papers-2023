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

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Int

/-!
# Ramanujan Theta Functions and Order-14 / Order-28 $q$-Product Quotients

This module establishes the foundational analytic definitions for Shraddha Rajkhowa and Nipen
Saikia, *"Some Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight,
and Vanishing Coefficients"* (`arXiv:2305.14988`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_14988.ramanujanTheta`, `thetaPhi`, `thetaPsi`, `thetaFNeg`, `thetaChi`:
  Ramanujan's general bilateral theta function $\mathfrak{f}(a, b)$ and special theta functions
  $\phi(q)$, $\psi(q)$, $f(-q)$, and $\chi(q)$ over normed fields, together with symmetry,
  vanishing at $-1$, nonvanishing, Jacobi's triple product identity, and infinite $q$-Pochhammer
  representations.
* `Papers.arxiv_2305_14988.S1Root`, `S2Root`, `S3Root`, `S1Real`, `S2Real`, `S3Real`:
  order-fourteen $q$-product quotients $S_1(q)$, $S_2(q)$, $S_3(q)$ (parameterized over any normed
  field via $r = q^{1/4}$ and specialized to positive real $q$) with their Ramanujan theta-quotient
  representations and nonvanishing.
* `Papers.arxiv_2305_14988.V1`, `V2`, `V3`: order-twenty-eight $q$-product quotients $V_1(q)$,
  $V_2(q)$, $V_3(q)$ over any normed field, with their Ramanujan theta-quotient representations
  and nonvanishing.

## Source correspondence

* `main.tex` (`arXiv:2305.14988`), Section 1 (lines 142--187):
  * Equation `(1.2)` (`\eqref{eq2}`): `ramanujanTheta`, `ramanujanTheta_def`,
    `ramanujanTheta_comm`, `ramanujanTheta_neg_one_left`.
  * Equation `(1.3)` (`\eqref{eqjn1}`): `ramanujanTheta_eq_qPochhammerInf`.
  * Equations `(1.4)`--`(1.7)` (`\eqref{phidef}`--`\eqref{chidef}`): `thetaPhi`, `thetaPsi`,
    `thetaFNeg`, `thetaChi` and their series/product representations.
  * Equations `(1.10)`--`(1.12)` (`\eqref{S1q}`--`\eqref{S3q}`, product and theta-quotient forms):
    `S1Root`, `S2Root`, `S3Root`, `S1Real`, `S2Real`, `S3Real`.
  * Equations `(1.13)`--`(1.15)` (`\eqref{V1q}`--`\eqref{V3q}`, product and theta-quotient forms):
    `V1`, `V2`, `V3`.

## Formalization Notes

None in this foundational definitions module; see `README.md#formalization-notes` for errata
across the paper.
-/

public section

namespace Papers.arxiv_2305_14988

/-! ### Analytic Ramanujan Theta Functions -/

section RamanujanTheta

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma int_tri_add_nonneg (t : ℤ) : 0 ≤ t * (t + 1) / 2 :=
  Int.ediv_nonneg (by rcases le_or_gt 0 t with h | h <;> nlinarith) (by omega)

private lemma int_tri_sub_nonneg (t : ℤ) : 0 ≤ t * (t - 1) / 2 :=
  Int.ediv_nonneg (by rcases le_or_gt t 0 with h | h <;> nlinarith) (by omega)

private lemma int_two_mul_tri_add (t : ℤ) : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
  Int.mul_ediv_cancel' (Int.even_iff.mp (Int.even_mul_succ_self t) |> Int.dvd_of_emod_eq_zero)

private lemma int_two_mul_tri_sub (t : ℤ) : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
  Int.mul_ediv_cancel' (Int.even_iff.mp (Int.even_mul_pred_self t) |> Int.dvd_of_emod_eq_zero)

private lemma int_tri_sub_add_self (t : ℤ) : t * (t - 1) / 2 + t = t * (t + 1) / 2 := by
  have h1 := int_two_mul_tri_sub t
  have h2 := int_two_mul_tri_add t
  linarith

private lemma int_tri_add_add_tri_sub (t : ℤ) :
    t * (t + 1) / 2 + t * (t - 1) / 2 = t ^ 2 := by
  have h1 := int_two_mul_tri_add t
  have h2 := int_two_mul_tri_sub t
  linarith

private lemma int_tri_neg_add (t : ℤ) : (-t) * (-t + 1) / 2 = t * (t - 1) / 2 := by
  congr 1; ring

private lemma int_tri_neg_sub (t : ℤ) : (-t) * (-t - 1) / 2 = t * (t + 1) / 2 := by
  congr 1; ring

/-- Ramanujan's general bilateral theta function
$\mathfrak{f}(a, b) = \sum_{t \in \mathbb{Z}} a^{t(t + 1)/2} b^{t(t - 1)/2}$ over a normed field
`𝕜` (convergent for $\lVert a b \rVert < 1$). -/
noncomputable def ramanujanTheta (a b : 𝕜) : 𝕜 :=
  ∑' t : ℤ, a ^ (t * (t + 1) / 2) * b ^ (t * (t - 1) / 2)

/-- Defining bilateral series of `ramanujanTheta`. -/
theorem ramanujanTheta_def (a b : 𝕜) :
    ramanujanTheta a b = ∑' t : ℤ, a ^ (t * (t + 1) / 2) * b ^ (t * (t - 1) / 2) := by
  rfl

/-- Symmetry $\mathfrak{f}(a, b) = \mathfrak{f}(b, a)$ of Ramanujan's general theta function. -/
theorem ramanujanTheta_comm (a b : 𝕜) : ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta_def, ramanujanTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun t ↦ ?_
  change a ^ ((-t) * (-t + 1) / 2) * b ^ ((-t) * (-t - 1) / 2) = _
  rw [int_tri_neg_add, int_tri_neg_sub, mul_comm]

/-- Evaluation $\mathfrak{f}(0, b) = 1 + b$ at $a = 0$. -/
@[simp, grind =]
theorem ramanujanTheta_zero_left (b : 𝕜) : ramanujanTheta 0 b = 1 + b := by
  rw [ramanujanTheta_def, tsum_eq_sum (s := ({0, -1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide)]
    simp
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have hpos : 0 < t * (t + 1) / 2 := by
      have h2 := int_two_mul_tri_add t
      have hge : 2 ≤ t * (t + 1) := by
        rcases lt_or_gt_of_ne ht.2 with hlt | hgt
        · nlinarith
        · rcases lt_or_gt_of_ne ht.1 with hlt0 | hgt0 <;> [omega; nlinarith]
      omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (int_tri_add_nonneg t)
    have hk0 : k ≠ 0 := by omega
    rw [hk, zpow_natCast, zero_pow hk0, zero_mul]

/-- Evaluation $\mathfrak{f}(a, 0) = 1 + a$ at $b = 0$. -/
@[simp, grind =]
theorem ramanujanTheta_zero_right (a : 𝕜) : ramanujanTheta a 0 = 1 + a := by
  rw [ramanujanTheta_comm, ramanujanTheta_zero_left]

/-- Ramanujan's theta function $\phi(q) := \mathfrak{f}(q, q)$. -/
noncomputable def thetaPhi (q : 𝕜) : 𝕜 := ramanujanTheta q q

/-- Defining identity $\phi(q) = \mathfrak{f}(q, q)$. -/
theorem thetaPhi_def (q : 𝕜) : thetaPhi q = ramanujanTheta q q := by rfl

/-- Bilateral square-series representation $\phi(q) = \sum_{t \in \mathbb{Z}} q^{t^2}$. -/
theorem thetaPhi_eq_tsum_sq (q : 𝕜) : thetaPhi q = ∑' t : ℤ, q ^ (t ^ 2) := by
  rw [thetaPhi_def, ramanujanTheta_def]
  refine tsum_congr fun t ↦ ?_
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (int_tri_add_nonneg t)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (int_tri_sub_nonneg t)
  have hsq : t ^ 2 = ((m + n : ℕ) : ℤ) := by
    have := int_tri_add_add_tri_sub t
    omega
  rw [hm, hn, hsq, zpow_natCast, zpow_natCast, zpow_natCast, ← pow_add]

/-- Ramanujan's triangular-number theta function $\psi(q) := \sum_{t=0}^\infty q^{t(t + 1)/2}$. -/
noncomputable def thetaPsi (q : 𝕜) : 𝕜 := ∑' t : ℕ, q ^ (t * (t + 1) / 2)

/-- Defining series $\psi(q) = \sum_{t=0}^\infty q^{t(t + 1)/2}$. -/
theorem thetaPsi_def (q : 𝕜) : thetaPsi q = ∑' t : ℕ, q ^ (t * (t + 1) / 2) := by rfl

/-- Ramanujan's pentagonal theta function $f(-q) := \mathfrak{f}(-q, -q^2)$. -/
noncomputable def thetaFNeg (q : 𝕜) : 𝕜 := ramanujanTheta (-q) (-q ^ 2)

/-- Defining identity $f(-q) = \mathfrak{f}(-q, -q^2)$. -/
theorem thetaFNeg_def (q : 𝕜) : thetaFNeg q = ramanujanTheta (-q) (-q ^ 2) := by rfl

/-- Ramanujan's product function $\chi(q) := (-q; q^2)_\infty$. -/
noncomputable def thetaChi (q : 𝕜) : 𝕜 := TauCeti.qPochhammerInf (-q) (q ^ 2)

/-- Defining infinite product $\chi(q) = (-q; q^2)_\infty$. -/
theorem thetaChi_def (q : 𝕜) : thetaChi q = TauCeti.qPochhammerInf (-q) (q ^ 2) := by rfl

private lemma norm_pow_lt_one_of_pos {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

/-- Nonvanishing of $\chi(q) = (-q; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem thetaChi_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : thetaChi q ≠ 0 := by
  rw [thetaChi_def]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq two_pos)
    (by rwa [norm_neg])

variable [CompleteSpace 𝕜]

/-- Absolute summability of the bilateral series defining $\mathfrak{f}(a, b)$ when
$\lVert a b \rVert < 1$. -/
theorem summable_norm_ramanujanTheta {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    Summable fun t : ℤ ↦ ‖a ^ (t * (t + 1) / 2) * b ^ (t * (t - 1) / 2)‖ := by
  by_cases ha : a = 0
  · subst ha
    refine summable_of_ne_finset_zero (s := ({0, -1} : Finset ℤ)) fun t ht ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have hpos : 0 < t * (t + 1) / 2 := by
      have h2 := int_two_mul_tri_add t
      have hge : 2 ≤ t * (t + 1) := by
        rcases lt_or_gt_of_ne ht.2 with hlt | hgt
        · nlinarith
        · rcases lt_or_gt_of_ne ht.1 with hlt0 | hgt0 <;> [omega; nlinarith]
      omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (int_tri_add_nonneg t)
    rw [hk, zpow_natCast, zero_pow (by omega), zero_mul, norm_zero]
  · by_cases hb : b = 0
    · subst hb
      refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hpos : 0 < t * (t - 1) / 2 := by
        have h2 := int_two_mul_tri_sub t
        have hge : 2 ≤ t * (t - 1) := by
          rcases lt_or_gt_of_ne ht.1 with hlt | hgt
          · nlinarith
          · rcases lt_or_gt_of_ne ht.2 with hlt1 | hgt1 <;> [omega; nlinarith]
        omega
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (int_tri_sub_nonneg t)
      rw [hk, zpow_natCast, zero_pow (by omega), mul_zero, norm_zero]
    · refine (QCalculus.summable_norm_jacobi_triple_product hab (neg_ne_zero.mpr ha)).congr
        fun t ↦ ?_
      have hterm : (-1 : 𝕜) ^ t * (a * b) ^ (t * (t - 1) / 2) * (-a) ^ t =
          a ^ (t * (t + 1) / 2) * b ^ (t * (t - 1) / 2) := by
        have h1 : (-1 : 𝕜) ^ t * (-a) ^ t = a ^ t := by
          rw [neg_eq_neg_one_mul a, mul_zpow, ← mul_assoc,
            ← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two,
            neg_mul_neg, one_mul, one_zpow, one_mul]
        rw [mul_comm ((-1 : 𝕜) ^ t), mul_assoc, h1, mul_zpow, mul_right_comm, ← zpow_add₀ ha,
          int_tri_sub_add_self]
      rw [hterm]

/-- Summability of the bilateral series defining $\mathfrak{f}(a, b)$ when
$\lVert a b \rVert < 1$. -/
theorem summable_ramanujanTheta {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    Summable fun t : ℤ ↦ a ^ (t * (t + 1) / 2) * b ^ (t * (t - 1) / 2) :=
  (summable_norm_ramanujanTheta hab).of_norm

/-- Jacobi's triple product identity in Ramanujan's form: for $\lVert a b \rVert < 1$,
$\mathfrak{f}(a, b) = (-a; a b)_\infty (-b; a b)_\infty (a b; a b)_\infty$. -/
theorem ramanujanTheta_eq_qPochhammerInf {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b =
      TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
        TauCeti.qPochhammerInf (a * b) (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hjtp := QCalculus.tsum_jacobi_triple_product_pos hab ha
      rw [show -(a * b) / a = -b by field_simp [ha]] at hjtp
      have hsum : ramanujanTheta a b = ∑' t : ℤ, (a * b) ^ (t * (t - 1) / 2) * a ^ t := by
        rw [ramanujanTheta_def]
        refine tsum_congr fun t ↦ ?_
        rw [mul_zpow, mul_right_comm, ← zpow_add₀ ha, int_tri_sub_add_self]
      rw [hsum, hjtp]
      ring

/-- Nonvanishing of $\mathfrak{f}(a, b)$ when $\lVert a \rVert < 1$ and $\lVert b \rVert < 1$. -/
theorem ramanujanTheta_ne_zero {a b : 𝕜} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ramanujanTheta a b ≠ 0 := by
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg b)
      _ < 1 := by simpa using hb
  rw [ramanujanTheta_eq_qPochhammerInf hab]
  exact mul_ne_zero
    (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hab (by rwa [norm_neg]))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hab (by rwa [norm_neg])))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hab hab)

/-- Vanishing identity $\mathfrak{f}(-1, a) = 0$ for $\lVert a \rVert < 1$. -/
theorem ramanujanTheta_neg_one_left {a : 𝕜} (ha : ‖a‖ < 1) :
    ramanujanTheta (-1) a = 0 := by
  have hab : ‖(-1 : 𝕜) * a‖ < 1 := by simpa using ha
  rw [ramanujanTheta_eq_qPochhammerInf hab, neg_neg, TauCeti.qPochhammerInf_one_left, zero_mul,
    zero_mul]

/-- Vanishing identity $\mathfrak{f}(a, -1) = 0$ for $\lVert a \rVert < 1$. -/
theorem ramanujanTheta_neg_one_right {a : 𝕜} (ha : ‖a‖ < 1) :
    ramanujanTheta a (-1) = 0 := by
  rw [ramanujanTheta_comm, ramanujanTheta_neg_one_left ha]

/-- Infinite product representation $\phi(q) = (-q; q^2)_\infty^2 (q^2; q^2)_\infty$ for
$\lVert q \rVert < 1$. -/
theorem thetaPhi_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPhi q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hqq : ‖q * q‖ < 1 := by simpa only [← sq] using norm_pow_lt_one_of_pos hq two_pos
  rw [thetaPhi_def, ramanujanTheta_eq_qPochhammerInf hqq, ← sq, ← sq]

/-- Nonvanishing of $\phi(q)$ for $\lVert q \rVert < 1$. -/
theorem thetaPhi_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : thetaPhi q ≠ 0 := by
  rw [thetaPhi_def]; exact ramanujanTheta_ne_zero hq hq

/-- Infinite product quotient representation $\phi(q) = (-q; -q)_\infty / (q; -q)_\infty$ for
$\lVert q \rVert < 1$. -/
theorem thetaPhi_eq_qPochhammerInf_div {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPhi q = TauCeti.qPochhammerInf (-q) (-q) / TauCeti.qPochhammerInf q (-q) := by
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hden_ne : TauCeti.qPochhammerInf q (-q) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnq hq
  refine eq_div_of_mul_eq hden_ne ?_
  have hnum := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hnq
  have hden := QCalculus.qPochhammerInf_eq_mul_even_odd q hnq
  have hneg2 : (-q) ^ 2 = q ^ 2 := by ring
  have hqq : -q * -q = q ^ 2 := by ring
  have hqnq : q * -q = -q ^ 2 := by ring
  rw [hneg2, hqq] at hnum
  rw [hneg2, hqnq] at hden
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -q ^ 2 by ring] at hev
  have heuler := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  calc
    thetaPhi q * TauCeti.qPochhammerInf q (-q)
      = TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          ((TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) *
            TauCeti.qPochhammerInf q (q ^ 2)) := by
          rw [thetaPhi_eq_qPochhammerInf hq, hden]; ring
    _ = TauCeti.qPochhammerInf (-q) (-q) := by
          rw [← hev, heuler, mul_one, ← hnum]

/-- Ramanujan theta specialization $\psi(q) = \mathfrak{f}(q, q^3)$ for $\lVert q \rVert < 1$. -/
theorem thetaPsi_eq_ramanujanTheta {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPsi q = ramanujanTheta q (q ^ 3) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have hq4 : ‖q * q ^ 3‖ < 1 := by
    rw [show q * q ^ 3 = q ^ 4 by ring]; exact norm_pow_lt_one_of_pos hq (by decide)
  rw [thetaPsi_def, QSeries.tsum_pow_tri_eq_qPochhammerInf hq, ramanujanTheta_eq_qPochhammerInf hq4,
    show q * q ^ 3 = q ^ 4 by ring]
  have hev1 : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (-q) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show -q * q ^ 2 = -q ^ 3 by ring] using
      QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq2
  have hsq4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  have hev2 : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    simpa [show -q * q = -q ^ 2 by ring] using QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [hsq4, ← hev1]; linear_combination TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * hev2

/-- Nonvanishing of $\psi(q)$ for $\lVert q \rVert < 1$. -/
theorem thetaPsi_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : thetaPsi q ≠ 0 := by
  rw [thetaPsi_eq_ramanujanTheta hq]
  exact ramanujanTheta_ne_zero hq (norm_pow_lt_one_of_pos hq (by decide))

/-- Infinite product quotient representation $\psi(q) = (q^2; q^2)_\infty / (q; q^2)_\infty$ for
$\lVert q \rVert < 1$. -/
theorem thetaPsi_eq_qPochhammerInf_div {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPsi q = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  rw [thetaPsi_def, QSeries.tsum_pow_tri_eq_qPochhammerInf hq,
    QCalculus.qPochhammerInf_neg_eq_inv_odd hq, inv_mul_eq_div]

/-- Euler's infinite product representation $f(-q) = (q; q)_\infty$ for $\lVert q \rVert < 1$. -/
theorem thetaFNeg_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaFNeg q = TauCeti.qPochhammerInf q q := by
  have hq3 : ‖(-q) * (-q ^ 2)‖ < 1 := by
    rw [show (-q) * (-q ^ 2) = q ^ 3 by ring]; exact norm_pow_lt_one_of_pos hq (by decide)
  rw [thetaFNeg_def, ramanujanTheta_eq_qPochhammerInf hq3]
  have hcube := QCalculus.qPochhammerInf_eq_mul_cube q hq
  rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at hcube
  simpa [show (-q) * (-q ^ 2) = q ^ 3 by ring] using hcube.symm

/-- Nonvanishing of $f(-q)$ for $\lVert q \rVert < 1$. -/
theorem thetaFNeg_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : thetaFNeg q ≠ 0 := by
  rw [thetaFNeg_eq_qPochhammerInf hq]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

/-- Euler's pentagonal series representation
$f(-q) = \sum_{t \in \mathbb{Z}} (-1)^t q^{t(3t - 1)/2}$ for $\lVert q \rVert < 1$. -/
theorem thetaFNeg_eq_tsum_pentagonal {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaFNeg q = ∑' t : ℤ, (-1 : 𝕜) ^ t * q ^ (t * (3 * t - 1) / 2) := by
  rw [thetaFNeg_eq_qPochhammerInf hq, ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]

end RamanujanTheta

/-! ### Order-14 and Order-28 $q$-Product Quotients $S_i(q)$ and $V_i(q)$ -/

section Quotients

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Order-fourteen $q$-product quotient $S_1(r^4) = r \frac{(r^{12}, r^{44}; r^{56})_\infty}
{(r^{16}, r^{40}; r^{56})_\infty}$, parameterized by $r = q^{1/4}$ over any normed field `𝕜`. -/
noncomputable def S1Root (r : 𝕜) : 𝕜 :=
  r * (TauCeti.qPochhammerInf (r ^ 12) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 44) (r ^ 56)) /
    (TauCeti.qPochhammerInf (r ^ 16) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 40) (r ^ 56))

/-- Order-fourteen $q$-product quotient $S_2(r^4) = r^3 \frac{(r^8, r^{48}; r^{56})_\infty}
{(r^{20}, r^{36}; r^{56})_\infty}$, parameterized by $r = q^{1/4}$ over any normed field `𝕜`. -/
noncomputable def S2Root (r : 𝕜) : 𝕜 :=
  r ^ 3 * (TauCeti.qPochhammerInf (r ^ 8) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 48) (r ^ 56)) /
    (TauCeti.qPochhammerInf (r ^ 20) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 36) (r ^ 56))

/-- Order-fourteen $q$-product quotient $S_3(r^4) = r^5 \frac{(r^4, r^{52}; r^{56})_\infty}
{(r^{24}, r^{32}; r^{56})_\infty}$, parameterized by $r = q^{1/4}$ over any normed field `𝕜`. -/
noncomputable def S3Root (r : 𝕜) : 𝕜 :=
  r ^ 5 * (TauCeti.qPochhammerInf (r ^ 4) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 52) (r ^ 56)) /
    (TauCeti.qPochhammerInf (r ^ 24) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 32) (r ^ 56))

/-- Defining $q$-Pochhammer quotient of `S1Root`. -/
theorem S1Root_def (r : 𝕜) :
    S1Root r =
      r * (TauCeti.qPochhammerInf (r ^ 12) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 44) (r ^ 56)) /
        (TauCeti.qPochhammerInf (r ^ 16) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 40) (r ^ 56)) := by
  rfl

/-- Defining $q$-Pochhammer quotient of `S2Root`. -/
theorem S2Root_def (r : 𝕜) :
    S2Root r =
      r ^ 3 * (TauCeti.qPochhammerInf (r ^ 8) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 48) (r ^ 56)) /
        (TauCeti.qPochhammerInf (r ^ 20) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 36) (r ^ 56)) := by
  rfl

/-- Defining $q$-Pochhammer quotient of `S3Root`. -/
theorem S3Root_def (r : 𝕜) :
    S3Root r =
      r ^ 5 * (TauCeti.qPochhammerInf (r ^ 4) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 52) (r ^ 56)) /
        (TauCeti.qPochhammerInf (r ^ 24) (r ^ 56) * TauCeti.qPochhammerInf (r ^ 32) (r ^ 56)) := by
  rfl

/-- Order-twenty-eight $q$-product quotient $V_1(q) = q^3 \frac{(q, q^{27}; q^{28})_\infty}
{(q^{13}, q^{15}; q^{28})_\infty}$ over any normed field `𝕜`. -/
noncomputable def V1 (q : 𝕜) : 𝕜 :=
  q ^ 3 * (TauCeti.qPochhammerInf q (q ^ 28) * TauCeti.qPochhammerInf (q ^ 27) (q ^ 28)) /
    (TauCeti.qPochhammerInf (q ^ 13) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 28))

/-- Order-twenty-eight $q$-product quotient $V_2(q) = q^2 \frac{(q^3, q^{25}; q^{28})_\infty}
{(q^{11}, q^{17}; q^{28})_\infty}$ over any normed field `𝕜`. -/
noncomputable def V2 (q : 𝕜) : 𝕜 :=
  q ^ 2 * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 25) (q ^ 28)) /
    (TauCeti.qPochhammerInf (q ^ 11) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 17) (q ^ 28))

/-- Order-twenty-eight $q$-product quotient $V_3(q) = q \frac{(q^5, q^{23}; q^{28})_\infty}
{(q^9, q^{19}; q^{28})_\infty}$ over any normed field `𝕜`. -/
noncomputable def V3 (q : 𝕜) : 𝕜 :=
  q * (TauCeti.qPochhammerInf (q ^ 5) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 23) (q ^ 28)) /
    (TauCeti.qPochhammerInf (q ^ 9) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 19) (q ^ 28))

/-- Defining $q$-Pochhammer quotient of `V1`. -/
theorem V1_def (q : 𝕜) :
    V1 q =
      q ^ 3 * (TauCeti.qPochhammerInf q (q ^ 28) * TauCeti.qPochhammerInf (q ^ 27) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 13) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 28)) := by
  rfl

/-- Defining $q$-Pochhammer quotient of `V2`. -/
theorem V2_def (q : 𝕜) :
    V2 q =
      q ^ 2 * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 25) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 11) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 17) (q ^ 28)) := by
  rfl

/-- Defining $q$-Pochhammer quotient of `V3`. -/
theorem V3_def (q : 𝕜) :
    V3 q =
      q * (TauCeti.qPochhammerInf (q ^ 5) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 23) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 9) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 19) (q ^ 28)) := by
  rfl

private lemma qPochhammer_pair_div_eq_ramanujanTheta [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {a b c d m : ℕ} (hm : 0 < m) (hab : a + b = m) (hcd : c + d = m) :
    (TauCeti.qPochhammerInf (q ^ a) (q ^ m) * TauCeti.qPochhammerInf (q ^ b) (q ^ m)) /
        (TauCeti.qPochhammerInf (q ^ c) (q ^ m) * TauCeti.qPochhammerInf (q ^ d) (q ^ m)) =
      ramanujanTheta (-q ^ a) (-q ^ b) / ramanujanTheta (-q ^ c) (-q ^ d) := by
  have hqm : ‖q ^ m‖ < 1 := norm_pow_lt_one_of_pos hq hm
  have h1 : (-q ^ a) * (-q ^ b) = q ^ m := by rw [neg_mul_neg, ← pow_add, hab]
  have h2 : (-q ^ c) * (-q ^ d) = q ^ m := by rw [neg_mul_neg, ← pow_add, hcd]
  have hqm_ne : TauCeti.qPochhammerInf (q ^ m) (q ^ m) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqm hqm
  rw [ramanujanTheta_eq_qPochhammerInf (h1.symm ▸ hqm),
    ramanujanTheta_eq_qPochhammerInf (h2.symm ▸ hqm), h1, h2, neg_neg, neg_neg, neg_neg, neg_neg,
    mul_div_mul_right _ _ hqm_ne]

/-- Nonvanishing of `S1Root r` for $r \ne 0$ and $\lVert r \rVert < 1$. -/
theorem S1Root_ne_zero {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) : S1Root r ≠ 0 := by
  have hp : ∀ k : ℕ, 0 < k → ‖r ^ k‖ < 1 := fun _ hk ↦ norm_pow_lt_one_of_pos hr1 hk
  rw [S1Root_def]
  exact div_ne_zero
    (mul_ne_zero hr0 (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 12 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 44 (by decide)))))
    (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 16 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 40 (by decide))))

/-- Nonvanishing of `S2Root r` for $r \ne 0$ and $\lVert r \rVert < 1$. -/
theorem S2Root_ne_zero {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) : S2Root r ≠ 0 := by
  have hp : ∀ k : ℕ, 0 < k → ‖r ^ k‖ < 1 := fun _ hk ↦ norm_pow_lt_one_of_pos hr1 hk
  rw [S2Root_def]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero 3 hr0) (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 8 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 48 (by decide)))))
    (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 20 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 36 (by decide))))

/-- Nonvanishing of `S3Root r` for $r \ne 0$ and $\lVert r \rVert < 1$. -/
theorem S3Root_ne_zero {r : 𝕜} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) : S3Root r ≠ 0 := by
  have hp : ∀ k : ℕ, 0 < k → ‖r ^ k‖ < 1 := fun _ hk ↦ norm_pow_lt_one_of_pos hr1 hk
  rw [S3Root_def]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero 5 hr0) (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 4 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 52 (by decide)))))
    (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 24 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 56 (by decide)) (hp 32 (by decide))))

/-- Nonvanishing of `V1 q` for $q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem V1_ne_zero {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : V1 q ≠ 0 := by
  have hp : ∀ k : ℕ, 0 < k → ‖q ^ k‖ < 1 := fun _ hk ↦ norm_pow_lt_one_of_pos hq1 hk
  rw [V1_def]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero 3 hq0) (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) hq1)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 27 (by decide)))))
    (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 13 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 15 (by decide))))

/-- Nonvanishing of `V2 q` for $q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem V2_ne_zero {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : V2 q ≠ 0 := by
  have hp : ∀ k : ℕ, 0 < k → ‖q ^ k‖ < 1 := fun _ hk ↦ norm_pow_lt_one_of_pos hq1 hk
  rw [V2_def]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero 2 hq0) (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 3 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 25 (by decide)))))
    (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 11 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 17 (by decide))))

/-- Nonvanishing of `V3 q` for $q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem V3_ne_zero {q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : V3 q ≠ 0 := by
  have hp : ∀ k : ℕ, 0 < k → ‖q ^ k‖ < 1 := fun _ hk ↦ norm_pow_lt_one_of_pos hq1 hk
  rw [V3_def]
  exact div_ne_zero
    (mul_ne_zero hq0 (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 5 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 23 (by decide)))))
    (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 9 (by decide)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hp 28 (by decide)) (hp 19 (by decide))))

variable [CompleteSpace 𝕜]

/-- Ramanujan theta-quotient representation $S_1(r^4) = r \frac{\mathfrak{f}(-r^{12}, -r^{44})}
{\mathfrak{f}(-r^{16}, -r^{40})}$ for $\lVert r \rVert < 1$. -/
theorem S1Root_eq_ramanujanTheta_div {r : 𝕜} (hr : ‖r‖ < 1) :
    S1Root r = r * ramanujanTheta (-r ^ 12) (-r ^ 44) / ramanujanTheta (-r ^ 16) (-r ^ 40) := by
  rw [S1Root_def, mul_div_assoc,
    qPochhammer_pair_div_eq_ramanujanTheta hr (by decide : 0 < 56)
      (by decide : 12 + 44 = 56) (by decide : 16 + 40 = 56), ← mul_div_assoc]

/-- Ramanujan theta-quotient representation $S_2(r^4) = r^3 \frac{\mathfrak{f}(-r^8, -r^{48})}
{\mathfrak{f}(-r^{20}, -r^{36})}$ for $\lVert r \rVert < 1$. -/
theorem S2Root_eq_ramanujanTheta_div {r : 𝕜} (hr : ‖r‖ < 1) :
    S2Root r = r ^ 3 * ramanujanTheta (-r ^ 8) (-r ^ 48) / ramanujanTheta (-r ^ 20) (-r ^ 36) := by
  rw [S2Root_def, mul_div_assoc,
    qPochhammer_pair_div_eq_ramanujanTheta hr (by decide : 0 < 56)
      (by decide : 8 + 48 = 56) (by decide : 20 + 36 = 56), ← mul_div_assoc]

/-- Ramanujan theta-quotient representation $S_3(r^4) = r^5 \frac{\mathfrak{f}(-r^4, -r^{52})}
{\mathfrak{f}(-r^{24}, -r^{32})}$ for $\lVert r \rVert < 1$. -/
theorem S3Root_eq_ramanujanTheta_div {r : 𝕜} (hr : ‖r‖ < 1) :
    S3Root r = r ^ 5 * ramanujanTheta (-r ^ 4) (-r ^ 52) / ramanujanTheta (-r ^ 24) (-r ^ 32) := by
  rw [S3Root_def, mul_div_assoc,
    qPochhammer_pair_div_eq_ramanujanTheta hr (by decide : 0 < 56)
      (by decide : 4 + 52 = 56) (by decide : 24 + 32 = 56), ← mul_div_assoc]

/-- Ramanujan theta-quotient representation $V_1(q) = q^3 \frac{\mathfrak{f}(-q, -q^{27})}
{\mathfrak{f}(-q^{13}, -q^{15})}$ for $\lVert q \rVert < 1$. -/
theorem V1_eq_ramanujanTheta_div {q : 𝕜} (hq : ‖q‖ < 1) :
    V1 q = q ^ 3 * ramanujanTheta (-q) (-q ^ 27) / ramanujanTheta (-q ^ 13) (-q ^ 15) := by
  rw [V1_def, mul_div_assoc]
  have h := qPochhammer_pair_div_eq_ramanujanTheta hq (by decide : 0 < 28)
    (by decide : 1 + 27 = 28) (by decide : 13 + 15 = 28)
  rw [pow_one] at h
  rw [h, ← mul_div_assoc]

/-- Ramanujan theta-quotient representation $V_2(q) = q^2 \frac{\mathfrak{f}(-q^3, -q^{25})}
{\mathfrak{f}(-q^{11}, -q^{17})}$ for $\lVert q \rVert < 1$. -/
theorem V2_eq_ramanujanTheta_div {q : 𝕜} (hq : ‖q‖ < 1) :
    V2 q = q ^ 2 * ramanujanTheta (-q ^ 3) (-q ^ 25) / ramanujanTheta (-q ^ 11) (-q ^ 17) := by
  rw [V2_def, mul_div_assoc,
    qPochhammer_pair_div_eq_ramanujanTheta hq (by decide : 0 < 28)
      (by decide : 3 + 25 = 28) (by decide : 11 + 17 = 28), ← mul_div_assoc]

/-- Ramanujan theta-quotient representation $V_3(q) = q \frac{\mathfrak{f}(-q^5, -q^{23})}
{\mathfrak{f}(-q^9, -q^{19})}$ for $\lVert q \rVert < 1$. -/
theorem V3_eq_ramanujanTheta_div {q : 𝕜} (hq : ‖q‖ < 1) :
    V3 q = q * ramanujanTheta (-q ^ 5) (-q ^ 23) / ramanujanTheta (-q ^ 9) (-q ^ 19) := by
  rw [V3_def, mul_div_assoc,
    qPochhammer_pair_div_eq_ramanujanTheta hq (by decide : 0 < 28)
      (by decide : 5 + 23 = 28) (by decide : 9 + 19 = 28), ← mul_div_assoc]

end Quotients

/-! ### Real Specializations $S_1(q)$, $S_2(q)$, $S_3(q)$ -/

section RealOrder14

/-- Real specialization $S_1(q) = S_1^{\mathrm{root}}(q^{1/4})$ for $q \in \mathbb{R}$. -/
noncomputable def S1Real (q : ℝ) : ℝ := S1Root (q ^ (1 / 4 : ℝ))

/-- Real specialization $S_2(q) = S_2^{\mathrm{root}}(q^{1/4})$ for $q \in \mathbb{R}$. -/
noncomputable def S2Real (q : ℝ) : ℝ := S2Root (q ^ (1 / 4 : ℝ))

/-- Real specialization $S_3(q) = S_3^{\mathrm{root}}(q^{1/4})$ for $q \in \mathbb{R}$. -/
noncomputable def S3Real (q : ℝ) : ℝ := S3Root (q ^ (1 / 4 : ℝ))

/-- Defining identity of `S1Real`. -/
theorem S1Real_def (q : ℝ) : S1Real q = S1Root (q ^ (1 / 4 : ℝ)) := by rfl

/-- Defining identity of `S2Real`. -/
theorem S2Real_def (q : ℝ) : S2Real q = S2Root (q ^ (1 / 4 : ℝ)) := by rfl

/-- Defining identity of `S3Real`. -/
theorem S3Real_def (q : ℝ) : S3Real q = S3Root (q ^ (1 / 4 : ℝ)) := by rfl

private lemma rpow_quarter_pow_four {q : ℝ} (hq : 0 ≤ q) : (q ^ (1 / 4 : ℝ)) ^ 4 = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num

private lemma rpow_quarter_pow_four_mul {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (q ^ (1 / 4 : ℝ)) ^ (4 * k) = q ^ k := by
  rw [pow_mul, rpow_quarter_pow_four hq]

/-- Positive real evaluation $S_1(q) = q^{1/4} \frac{(q^3, q^{11}; q^{14})_\infty}
{(q^4, q^{10}; q^{14})_\infty}$ for $q \ge 0$. -/
theorem S1Real_eq_qPochhammerInf {q : ℝ} (hq : 0 ≤ q) :
    S1Real q = q ^ (1 / 4 : ℝ) *
      (TauCeti.qPochhammerInf (q ^ 3) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 11) (q ^ 14)) /
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 14)) := by
  rw [S1Real_def, S1Root_def,
    show (q ^ (1 / 4 : ℝ)) ^ 12 = q ^ 3 from rpow_quarter_pow_four_mul hq 3,
    show (q ^ (1 / 4 : ℝ)) ^ 44 = q ^ 11 from rpow_quarter_pow_four_mul hq 11,
    show (q ^ (1 / 4 : ℝ)) ^ 16 = q ^ 4 from rpow_quarter_pow_four_mul hq 4,
    show (q ^ (1 / 4 : ℝ)) ^ 40 = q ^ 10 from rpow_quarter_pow_four_mul hq 10,
    show (q ^ (1 / 4 : ℝ)) ^ 56 = q ^ 14 from rpow_quarter_pow_four_mul hq 14]

/-- Positive real evaluation $S_2(q) = q^{3/4} \frac{(q^2, q^{12}; q^{14})_\infty}
{(q^5, q^9; q^{14})_\infty}$ for $q \ge 0$. -/
theorem S2Real_eq_qPochhammerInf {q : ℝ} (hq : 0 ≤ q) :
    S2Real q = q ^ (3 / 4 : ℝ) *
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 12) (q ^ 14)) /
      (TauCeti.qPochhammerInf (q ^ 5) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 9) (q ^ 14)) := by
  have h34 : (q ^ (1 / 4 : ℝ)) ^ 3 = q ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  rw [S2Real_def, S2Root_def, h34,
    show (q ^ (1 / 4 : ℝ)) ^ 8 = q ^ 2 from rpow_quarter_pow_four_mul hq 2,
    show (q ^ (1 / 4 : ℝ)) ^ 48 = q ^ 12 from rpow_quarter_pow_four_mul hq 12,
    show (q ^ (1 / 4 : ℝ)) ^ 20 = q ^ 5 from rpow_quarter_pow_four_mul hq 5,
    show (q ^ (1 / 4 : ℝ)) ^ 36 = q ^ 9 from rpow_quarter_pow_four_mul hq 9,
    show (q ^ (1 / 4 : ℝ)) ^ 56 = q ^ 14 from rpow_quarter_pow_four_mul hq 14]

/-- Positive real evaluation $S_3(q) = q^{5/4} \frac{(q, q^{13}; q^{14})_\infty}
{(q^6, q^8; q^{14})_\infty}$ for $q \ge 0$. -/
theorem S3Real_eq_qPochhammerInf {q : ℝ} (hq : 0 ≤ q) :
    S3Real q = q ^ (5 / 4 : ℝ) *
      (TauCeti.qPochhammerInf q (q ^ 14) * TauCeti.qPochhammerInf (q ^ 13) (q ^ 14)) /
      (TauCeti.qPochhammerInf (q ^ 6) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 14)) := by
  have h54 : (q ^ (1 / 4 : ℝ)) ^ 5 = q ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  rw [S3Real_def, S3Root_def, h54, rpow_quarter_pow_four hq,
    show (q ^ (1 / 4 : ℝ)) ^ 52 = q ^ 13 from rpow_quarter_pow_four_mul hq 13,
    show (q ^ (1 / 4 : ℝ)) ^ 24 = q ^ 6 from rpow_quarter_pow_four_mul hq 6,
    show (q ^ (1 / 4 : ℝ)) ^ 32 = q ^ 8 from rpow_quarter_pow_four_mul hq 8,
    show (q ^ (1 / 4 : ℝ)) ^ 56 = q ^ 14 from rpow_quarter_pow_four_mul hq 14]

/-- Real theta-quotient representation $S_1(q) = q^{1/4} \frac{\mathfrak{f}(-q^3, -q^{11})}
{\mathfrak{f}(-q^4, -q^{10})}$ for $0 \le q < 1$. -/
theorem S1Real_eq_ramanujanTheta_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    S1Real q = q ^ (1 / 4 : ℝ) * ramanujanTheta (-q ^ 3) (-q ^ 11) /
      ramanujanTheta (-q ^ 4) (-q ^ 10) := by
  have hr : ‖q ^ (1 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq0 _)]
    exact Real.rpow_lt_one hq0 hq1 (by norm_num)
  rw [S1Real_def, S1Root_eq_ramanujanTheta_div hr,
    show (q ^ (1 / 4 : ℝ)) ^ 12 = q ^ 3 from rpow_quarter_pow_four_mul hq0 3,
    show (q ^ (1 / 4 : ℝ)) ^ 44 = q ^ 11 from rpow_quarter_pow_four_mul hq0 11,
    show (q ^ (1 / 4 : ℝ)) ^ 16 = q ^ 4 from rpow_quarter_pow_four_mul hq0 4,
    show (q ^ (1 / 4 : ℝ)) ^ 40 = q ^ 10 from rpow_quarter_pow_four_mul hq0 10]

/-- Real theta-quotient representation $S_2(q) = q^{3/4} \frac{\mathfrak{f}(-q^2, -q^{12})}
{\mathfrak{f}(-q^5, -q^9)}$ for $0 \le q < 1$. -/
theorem S2Real_eq_ramanujanTheta_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    S2Real q = q ^ (3 / 4 : ℝ) * ramanujanTheta (-q ^ 2) (-q ^ 12) /
      ramanujanTheta (-q ^ 5) (-q ^ 9) := by
  have hr : ‖q ^ (1 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq0 _)]
    exact Real.rpow_lt_one hq0 hq1 (by norm_num)
  have h34 : (q ^ (1 / 4 : ℝ)) ^ 3 = q ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  rw [S2Real_def, S2Root_eq_ramanujanTheta_div hr, h34,
    show (q ^ (1 / 4 : ℝ)) ^ 8 = q ^ 2 from rpow_quarter_pow_four_mul hq0 2,
    show (q ^ (1 / 4 : ℝ)) ^ 48 = q ^ 12 from rpow_quarter_pow_four_mul hq0 12,
    show (q ^ (1 / 4 : ℝ)) ^ 20 = q ^ 5 from rpow_quarter_pow_four_mul hq0 5,
    show (q ^ (1 / 4 : ℝ)) ^ 36 = q ^ 9 from rpow_quarter_pow_four_mul hq0 9]

/-- Real theta-quotient representation $S_3(q) = q^{5/4} \frac{\mathfrak{f}(-q, -q^{13})}
{\mathfrak{f}(-q^6, -q^8)}$ for $0 \le q < 1$. -/
theorem S3Real_eq_ramanujanTheta_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    S3Real q = q ^ (5 / 4 : ℝ) * ramanujanTheta (-q) (-q ^ 13) /
      ramanujanTheta (-q ^ 6) (-q ^ 8) := by
  have hr : ‖q ^ (1 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq0 _)]
    exact Real.rpow_lt_one hq0 hq1 (by norm_num)
  have h54 : (q ^ (1 / 4 : ℝ)) ^ 5 = q ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  rw [S3Real_def, S3Root_eq_ramanujanTheta_div hr, h54, rpow_quarter_pow_four hq0,
    show (q ^ (1 / 4 : ℝ)) ^ 52 = q ^ 13 from rpow_quarter_pow_four_mul hq0 13,
    show (q ^ (1 / 4 : ℝ)) ^ 24 = q ^ 6 from rpow_quarter_pow_four_mul hq0 6,
    show (q ^ (1 / 4 : ℝ)) ^ 32 = q ^ 8 from rpow_quarter_pow_four_mul hq0 8]

/-- Squaring relation $S_1(q^2) = S_1^{\mathrm{root}}(\sqrt{q})$ for $q \ge 0$. -/
theorem S1Real_sq_eq_S1Root_sqrt {q : ℝ} (hq : 0 ≤ q) : S1Real (q ^ 2) = S1Root (Real.sqrt q) := by
  rw [S1Real_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq]
  norm_num

/-- Squaring relation $S_2(q^2) = S_2^{\mathrm{root}}(\sqrt{q})$ for $q \ge 0$. -/
theorem S2Real_sq_eq_S2Root_sqrt {q : ℝ} (hq : 0 ≤ q) : S2Real (q ^ 2) = S2Root (Real.sqrt q) := by
  rw [S2Real_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq]
  norm_num

/-- Squaring relation $S_3(q^2) = S_3^{\mathrm{root}}(\sqrt{q})$ for $q \ge 0$. -/
theorem S3Real_sq_eq_S3Root_sqrt {q : ℝ} (hq : 0 ≤ q) : S3Real (q ^ 2) = S3Root (Real.sqrt q) := by
  rw [S3Real_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq]
  norm_num

/-- Nonvanishing of `S1Real q` for $0 < q < 1$. -/
theorem S1Real_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : S1Real q ≠ 0 :=
  S1Root_ne_zero (Real.rpow_pos_of_pos hq0 _).ne' <| by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _)]
    exact Real.rpow_lt_one hq0.le hq1 (by norm_num)

/-- Nonvanishing of `S2Real q` for $0 < q < 1$. -/
theorem S2Real_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : S2Real q ≠ 0 :=
  S2Root_ne_zero (Real.rpow_pos_of_pos hq0 _).ne' <| by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _)]
    exact Real.rpow_lt_one hq0.le hq1 (by norm_num)

/-- Nonvanishing of `S3Real q` for $0 < q < 1$. -/
theorem S3Real_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : S3Real q ≠ 0 :=
  S3Root_ne_zero (Real.rpow_pos_of_pos hq0 _).ne' <| by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _)]
    exact Real.rpow_lt_one hq0.le hq1 (by norm_num)

end RealOrder14

end Papers.arxiv_2305_14988
