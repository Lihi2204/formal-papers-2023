module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.DegreeThreeZero
public import Papers.arxiv_2302_04429.DegreeThreeTwo

/-!
# Explicit Degree-Three Siegel Series: Shared $d = 0$ Reduction Helpers

This module defines the finite geometric sums (`s11`, `sLo`, `sTri`, `uTail`), cleared-denominator
evaluation lemmas (`dm_mul_s11`, `mul_sLo_of_lt`, `dm_mul_sTri`, `uTail_even`, `d0_mul_uTail_odd`),
and partition-term collapse lemmas (`partTerm_len1_eq`, `partTerm_len2_eq`, `partTerm_len2_id_eq`,
`partTerm_len2_swap_tail`, `partTerm_len3_eq`, `sum_xi_geo_S0`) used by `DegreeThreeZeroEven`
and `DegreeThreeZeroOdd` to prove Theorem 6.3 ($n = 3$, $d = 0$) for Masahiro Watanabe,
*On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2302_04429.s11`, `Papers.arxiv_2302_04429.sLo`,
  `Papers.arxiv_2302_04429.sTri`, `Papers.arxiv_2302_04429.uTail`: auxiliary geometric and
  tail sums for the $d = 0$ partition-term calculation.
- `Papers.arxiv_2302_04429.dm_mul_s11`, `Papers.arxiv_2302_04429.mul_sLo_of_lt`,
  `Papers.arxiv_2302_04429.dm_mul_sTri`: cleared-denominator geometric-sum identities.
- `Papers.arxiv_2302_04429.uTail_even`, `Papers.arxiv_2302_04429.d0_mul_uTail_odd`:
  closed evaluations of the $u$-tail sum by parity of $e_0 + e_1$.
- `Papers.arxiv_2302_04429.partTerm_len1_eq`, `Papers.arxiv_2302_04429.partTerm_len2_eq`,
  `Papers.arxiv_2302_04429.partTerm_len2_id_eq`,
  `Papers.arxiv_2302_04429.partTerm_len2_swap_tail`,
  `Papers.arxiv_2302_04429.partTerm_len3_eq`,
  `Papers.arxiv_2302_04429.sum_xi_geo_S0`: collapse lemmas for the surviving partition terms.

## Source correspondence

- `main.tex` lines 1491–1509 (Theorem 6.3, $d = 0$).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section ClearedGeometricHelpers

private noncomputable abbrev qC (F : Type*) [Field F] [ValuativeRel F] : ℂ :=
  (Nat.card 𝓀[F] : ℂ)

private noncomputable abbrev Hq (F : Type*) [Field F] [ValuativeRel F] : ℂ :=
  (qC F) ^ (1 / 2 : ℂ)

private noncomputable abbrev Xq (F : Type*) [Field F] [ValuativeRel F] (s : ℂ) : ℂ :=
  (qC F) ^ (-s)

private lemma natCard_ne_zero {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : qC F ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'

private lemma cpow_part_factor {q : ℂ} (hq : q ≠ 0) (nu : ℤ) (tc : ℕ) (rho : ℤ) (s : ℂ) :
    q ^ ((1 / 2 : ℂ) * (nu : ℂ) * (tc : ℂ) * (2 * (s + 2) - 1 - (tc : ℂ)) +
        (rho : ℂ) / 2) =
      (q ^ (-s)) ^ (-(nu * (tc : ℤ))) *
        (q ^ (1 / 2 : ℂ)) ^ (nu * (tc : ℤ) * (3 - (tc : ℤ)) + rho) := by
  have hexp : (1 / 2 : ℂ) * (nu : ℂ) * (tc : ℂ) * (2 * (s + 2) - 1 - (tc : ℂ)) +
      (rho : ℂ) / 2 =
      ((nu * (tc : ℤ) : ℤ) : ℂ) * s +
        ((nu * (tc : ℤ) * (3 - (tc : ℤ)) + rho : ℤ) : ℂ) / 2 := by
    push_cast; ring
  rw [hexp, cpow_linear_eq_neg_mul_half hq]

private lemma q_inv_eq_H_neg_two (q : ℂ) : q⁻¹ = (q ^ (1 / 2 : ℂ)) ^ (-2 : ℤ) := by
  nth_rw 1 [← cpow_half_sq_zpow q]; rw [← zpow_neg_one, ← zpow_mul]; norm_num

private lemma q_neg_zpow (q : ℂ) (k : ℤ) : q ^ (-k) = (q ^ (1 / 2 : ℂ)) ^ (-2 * k) := by
  nth_rw 1 [← cpow_half_sq_zpow q]; rw [← zpow_mul]; congr 1; ring

private lemma q_cpow_neg_half (q : ℂ) : q ^ (-(1 : ℂ) / 2) = (q ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) := by
  rw [show -(1 : ℂ) / 2 = ((-1 : ℤ) : ℂ) * (1 / 2 : ℂ) by norm_num, Complex.cpow_int_mul]

private lemma cpow_XH {q X H : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (hH : H = q ^ (1 / 2 : ℂ)) (a b : ℤ) {c : ℂ} (hc : c = (a : ℂ) * s + (b : ℂ) / 2) :
    q ^ c = X ^ (-a) * H ^ b := by rw [hc, hX, hH, cpow_linear_eq_neg_mul_half hq0]

private lemma zpow_sq_eq {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ} (h : Even (a - b)) :
    x ^ a = x ^ b := by
  rw [show a = b + (a - b) by ring, zpow_add₀ (ne_zero_of_sq_eq_one hx),
    zpow_even_eq_one hx h, mul_one]

private lemma mul_inv_zpow_sum_Icc_neg {r : ℂ} (hr0 : r ≠ 0) {e0 : ℤ} (he0 : 0 ≤ e0) :
    (1 - r⁻¹) * ∑ k ∈ Finset.Icc (-e0) (-1), r ^ k = r ^ (-1 : ℤ) - r ^ (-e0 - 1) := by
  have h := mul_zpow_sum_Icc hr0 (a := -e0) (b := -1) (by omega)
  have h1 : 1 - r⁻¹ = -r⁻¹ * (1 - r) := by field_simp [hr0]; ring
  rw [h1, mul_assoc, h, show (-1 : ℤ) + 1 = 0 by rfl, zpow_zero, zpow_neg_one]
  have h2 : r⁻¹ * r ^ (-e0) = r ^ (-e0 - 1) := by
    rw [← zpow_neg_one, ← zpow_add₀ hr0]; ring_nf
  linear_combination -h2

private lemma sum_Icc_filter_not_dvd_split_all {r : ℂ} (hr0 : r ≠ 0) {a b p : ℤ}
    (hb : (2 : ℤ) ∣ (b - p)) :
    ∑ k ∈ Finset.Icc a b, r ^ k =
      (if a ≤ b then if (2 : ℤ) ∣ (a - p) then r ^ a else 0 else 0) +
        (1 + r) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k := by
  have hodd (c : ℤ) (hc : ¬ (2 : ℤ) ∣ (c - p)) : ∑ k ∈ Finset.Icc c b, r ^ k =
      (1 + r) * ∑ k ∈ (Finset.Icc c b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc c b)
      (fun k ↦ ¬ (2 : ℤ) ∣ (k - p))]
    simp only [not_not]
    suffices h : ∑ k ∈ (Finset.Icc c b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)), r ^ k =
        r * ∑ k ∈ (Finset.Icc c b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k by
      rw [h]; ring
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hneb : k ≠ b := fun he ↦ hk.2 (he ▸ hb)
        exact ⟨⟨by omega, by omega⟩, by have := hk.2; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        have hnec : m ≠ c := fun he ↦ hc (he ▸ hm.2)
        exact ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by have := hm.2; omega⟩, by omega⟩)
      (fun k _ ↦ by rw [zpow_add_one₀ hr0, mul_comm])).symm
  by_cases hab : a ≤ b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h]
    by_cases ha : (2 : ℤ) ∣ (a - p)
    · have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hfilt : (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)) =
          (Finset.Icc (a + 1) b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)) := by
        rw [hIcc, Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ (h ha).elim]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, hfilt, hIcc,
        Finset.sum_insert (by simp [Finset.mem_Icc]), hodd (a + 1) (by omega)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_add, hodd a ha]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, Finset.Icc_eq_empty hab,
      Finset.filter_empty, Finset.sum_empty, mul_zero, zero_add]

private lemma sum_Icc_eq_ite_neg_e0_sub_one {e0 : ℤ} (_he0 : 0 ≤ e0) (l₀ : ℤ) (f : ℤ → ℂ)
    (hf : ∀ l₁, -e0 ≤ l₁ → f l₁ = 0) :
    ∑ l₁ ∈ Finset.Icc (max (-e0 - 1) (l₀ + 1)) (-1), f l₁ =
      if l₀ ≤ -e0 - 2 then f (-e0 - 1) else 0 := by
  by_cases hl : l₀ ≤ -e0 - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
    exact Finset.sum_eq_single (-e0 - 1)
      (fun x hx _ ↦ hf x (by rw [Finset.mem_Icc, max_le_iff] at hx; omega))
      (fun hm ↦ (hm (Finset.mem_Icc.mpr ⟨max_le le_rfl (by omega), by omega⟩)).elim)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
    exact Finset.sum_eq_zero fun x hx ↦ hf x (by rw [Finset.mem_Icc, max_le_iff] at hx; omega)

private lemma sum_Icc_cut_tri {a b c : ℤ} (hc : c ≤ -2) (f : ℤ → ℤ → ℂ) :
    ∑ l₀ ∈ Finset.Icc a (-3), ∑ l₁ ∈ Finset.Icc (max b (l₀ + 1)) c, f l₀ l₁ =
      ∑ l₀ ∈ Finset.Icc a c, ∑ l₁ ∈ Finset.Icc (max b (l₀ + 1)) c, f l₀ l₁ := by
  by_cases hc3 : c ≤ -3
  · refine (Finset.sum_subset (fun x hx ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2.trans hc3⟩) fun x hx1 hx2 ↦ ?_).symm
    rw [Finset.mem_Icc] at hx1 hx2
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · have hce : c = -2 := by omega
    rw [hce]
    refine Finset.sum_subset (fun x hx ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩) fun x hx1 hx2 ↦ ?_
    rw [Finset.mem_Icc] at hx1 hx2
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

end ClearedGeometricHelpers

section PartTermEvaluations

/-- Finite geometric sum $\sum_{l_1 = -e_0}^{-1} (X^{-1} H)^{2 l_1}$ arising in the $d = 0$
diagonal block terms. -/
noncomputable def s11 (X H : ℂ) (e0 : ℤ) : ℂ :=
  ∑ l₁ ∈ Finset.Icc (-e0) (-1), (X⁻¹ * H) ^ (2 * l₁)

/-- Defining formula for `s11`. -/
theorem s11_def (X H : ℂ) (e0 : ℤ) :
    s11 X H e0 = ∑ l₁ ∈ Finset.Icc (-e0) (-1), (X⁻¹ * H) ^ (2 * l₁) := by rfl

/-- Parity-filtered geometric sum $\sum_{l_0 \in [-e_1, -e_0 - 2],\, 2 \nmid (e_0 - l_0)} r^{l_0}$.
-/
noncomputable def sLo (r : ℂ) (e0 e1 : ℤ) : ℂ :=
  ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)), r ^ l₀

/-- Defining formula for `sLo`. -/
theorem sLo_def (r : ℂ) (e0 e1 : ℤ) :
    sLo r e0 e1 =
      ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)), r ^ l₀ := by rfl

/-- Triangular parity-filtered double geometric sum over $-e_1 \le l_0 < l_1 \le -e_0 - 2$. -/
noncomputable def sTri (X H : ℂ) (e0 e1 : ℤ) : ℂ :=
  ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)),
    (X⁻¹ * H⁻¹) ^ l₀ *
      ∑ l₁ ∈ (Finset.Icc (l₀ + 1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)),
        (X⁻¹ * H) ^ l₁

/-- Defining formula for `sTri`. -/
theorem sTri_def (X H : ℂ) (e0 e1 : ℤ) :
    sTri X H e0 e1 =
      ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)),
        (X⁻¹ * H⁻¹) ^ l₀ *
          ∑ l₁ ∈ (Finset.Icc (l₀ + 1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)),
            (X⁻¹ * H) ^ l₁ := by rfl

/-- Vanishing of `sLo` when `e0 = e1`. -/
theorem sLo_self (r : ℂ) (e0 : ℤ) : sLo r e0 e0 = 0 := by
  simp only [sLo, Finset.Icc_eq_empty (by omega : ¬ (-e0 ≤ -e0 - 2)), Finset.filter_empty,
    Finset.sum_empty]

/-- Vanishing of `sTri` when `e0 = e1`. -/
theorem sTri_self (X H : ℂ) (e0 : ℤ) : sTri X H e0 e0 = 0 := by
  simp only [sTri, Finset.Icc_eq_empty (by omega : ¬ (-e0 ≤ -e0 - 2)), Finset.filter_empty,
    Finset.sum_empty]

/-- Cleared-denominator identity for `s11` under multiplication by $1 - X^2 H^{-2}$. -/
theorem dm_mul_s11 {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 : ℤ} (he0 : 0 ≤ e0) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * s11 X H e0 =
      X ^ 2 * H ^ (-2 : ℤ) - X ^ (2 * e0 + 2) * H ^ (-2 * e0 - 2) := by
  let r : ℂ := (X⁻¹ * H) ^ (2 : ℤ)
  have hr0 : r ≠ 0 := zpow_ne_zero 2 (mul_ne_zero (inv_ne_zero hX) hH)
  have hr1 : r⁻¹ = X ^ 2 * H ^ (-2 : ℤ) := by
    dsimp [r]; rw [zpow_neg, zpow_ofNat, zpow_ofNat]; field_simp [hX, hH]
  have hsum : s11 X H e0 = ∑ k ∈ Finset.Icc (-e0) (-1), r ^ k :=
    Finset.sum_congr rfl fun l₁ _ ↦ by dsimp [r]; rw [← zpow_mul, mul_comm]
  have hm := mul_inv_zpow_sum_Icc_neg hr0 he0
  rw [← hsum, hr1] at hm; rw [hm, zpow_neg_one, hr1]; congr 1
  dsimp [r]; rw [← zpow_mul, mul_zpow, inv_zpow, ← zpow_neg]
  congr 1; · congr 1; ring
  · congr 1; ring

/-- Cleared-denominator evaluation of `sLo` when `e0 < e1`. -/
theorem mul_sLo_of_lt {r : ℂ} (hr0 : r ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1) :
    (1 - r ^ 2) * sLo r e0 e1 =
      r ^ (if Even (e0 + e1) then -e1 + 1 else -e1) - r ^ (-e0 - 1) := by
  have hfilt (k : ℤ) : (¬ (2 : ℤ) ∣ (e0 - k)) ↔ ¬ (2 : ℤ) ∣ (k - e0) :=
    not_congr dvd_sub_comm
  simp_rw [sLo, hfilt]; rw [mul_zpow_sum_Icc_filter_not_dvd hr0 (-e1) (-e0 - 2) e0]
  by_cases hle : -e1 ≤ -e0 - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      show (if ¬ (2 : ℤ) ∣ (-e0 - 2 - e0) then -e0 - 2 else -e0 - 2 - 1) = -e0 - 3 by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨-e0 - 1, by ring⟩ h]; ring]
    have hpar : (¬ (2 : ℤ) ∣ (-e1 - e0)) ↔ ¬ Even (e0 + e1) := by rw [Int.even_iff]; omega
    by_cases hev : Even (e0 + e1)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpar.mp h) (not_not.mpr hev),
        ite_eq_left_iff.mpr fun h ↦ absurd hev h]; ring_nf
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpar.mpr hev) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hev]; ring_nf
  · have heq : e1 = e0 + 1 := by omega
    have hodd : ¬ Even (e0 + e1) := by rw [heq, Int.even_iff]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
      ite_eq_right_iff.mpr fun h ↦ absurd h hodd, heq]; ring_nf

/-- Cleared-denominator reduction of `sTri` to `sLo` under multiplication by $1 - X^2 H^{-2}$. -/
theorem dm_mul_sTri {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) (e0 e1 : ℤ) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * sTri X H e0 e1 =
      -(sLo (X ^ (-2 : ℤ)) e0 e1) +
        X ^ (e0 + 3) * H ^ (-e0 - 3) * sLo (X⁻¹ * H⁻¹) e0 e1 := by
  have hfilt (k : ℤ) : (¬ (2 : ℤ) ∣ (e0 - k)) ↔ ¬ (2 : ℤ) ∣ (k - e0) :=
    not_congr dvd_sub_comm
  let r₀ : ℂ := X⁻¹ * H⁻¹; let r₁ : ℂ := X⁻¹ * H
  have hr₀0 : r₀ ≠ 0 := mul_ne_zero (inv_ne_zero hX) (inv_ne_zero hH)
  have hr₁0 : r₁ ≠ 0 := mul_ne_zero (inv_ne_zero hX) hH
  have hdm : 1 - X ^ 2 * H ^ (-2 : ℤ) = -(X ^ 2 * H ^ (-2 : ℤ)) * (1 - r₁ ^ 2) := by
    dsimp [r₁]; rw [zpow_neg]; field_simp [hX, hH]; ring
  have hr01 : r₀ * r₁ = X ^ (-2 : ℤ) := by dsimp [r₀, r₁]; rw [zpow_neg]; field_simp [hX, hH]
  have hs : sTri X H e0 e1 =
      ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - e0)), r₀ ^ l₀ *
        ∑ l₁ ∈ (Finset.Icc (l₀ + 1) (-e0 - 2)).filter
          (fun k ↦ ¬ (2 : ℤ) ∣ (k - e0)), r₁ ^ l₁ := by
    dsimp only [sTri, r₀, r₁]; simp only [hfilt]
  rw [hdm, mul_assoc, hs, mul_zpow_sum_Icc_tri_not_dvd hr₀0 hr₁0 (le_refl (-e0 - 2)) e0, hr01,
    show (if ¬ (2 : ℤ) ∣ (-e0 - 2 - e0) then -e0 - 2 else -e0 - 2 - 1) = -e0 - 3 by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨-e0 - 1, by ring⟩ h]; ring]
  have hs01 : ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - e0)),
      (X ^ (-2 : ℤ)) ^ l₀ = sLo (X ^ (-2 : ℤ)) e0 e1 := by simp only [sLo, hfilt]
  have hs0 : ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - e0)),
      r₀ ^ l₀ = sLo (X⁻¹ * H⁻¹) e0 e1 := by simp only [sLo, hfilt, r₀]
  rw [hs01, hs0, mul_sub]
  have c1 : -(X ^ 2 * H ^ (-2 : ℤ)) * (r₁ ^ 2 * sLo (X ^ (-2 : ℤ)) e0 e1) =
      -(sLo (X ^ (-2 : ℤ)) e0 e1) := by dsimp [r₁]; rw [zpow_neg]; field_simp [hX, hH]
  have c2 : -(X ^ 2 * H ^ (-2 : ℤ)) * (r₁ ^ (-e0 - 3 + 2) * sLo (X⁻¹ * H⁻¹) e0 e1) =
      -(X ^ (e0 + 3) * H ^ (-e0 - 3) * sLo (X⁻¹ * H⁻¹) e0 e1) := by
    dsimp [r₁]; rw [show -e0 - 3 + 2 = -e0 - 1 by ring, mul_zpow, inv_zpow, ← zpow_neg]
    have hx : X ^ 2 * X ^ (-(-e0 - 1)) = X ^ (e0 + 3) := by
      rw [← zpow_natCast X 2, ← zpow_add₀ hX]; congr 1; ring
    have hh : H ^ (-2 : ℤ) * H ^ (-e0 - 1) = H ^ (-e0 - 3) := by
      rw [← zpow_add₀ hH]; congr 1; ring
    rw [← hx, ← hh]; ring
  rw [c1, c2]; ring

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Tail sum over $l_0 \in [-e_2 - 1, -e_1 - 1]$ of index-2 $\xi$-factors for $d = 0$. -/
noncomputable def uTail (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (X H : ℂ) : ℂ :=
  ∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 1 - 1),
    chiNegOne h2u ϖ ^ l₀ * X ^ (-l₀) * H ^ min (e 2 + l₀) 0 * xiChi h2u ϖ α e 2 l₀

/-- Defining formula for `uTail`. -/
theorem uTail_def (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (X H : ℂ) :
    uTail h2u ϖ α e X H =
      ∑ l₀ ∈ Finset.Icc (-e 2 - 1) (-e 1 - 1),
        chiNegOne h2u ϖ ^ l₀ * X ^ (-l₀) * H ^ min (e 2 + l₀) 0 *
          xiChi h2u ϖ α e 2 l₀ := by rfl

/-- Closed evaluation of `uTail` when `e 0 ≤ e 1 ≤ e 2` and `Even (e 0 + e 1)`. -/
theorem uTail_even (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1))
    (X H : ℂ) :
    uTail h2u ϖ α e X H =
      chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (α 2) *
        (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2 + 1) *
        X ^ (e 2 + 1) * H ^ (-1 : ℤ) := by
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hc0 : chiNegOne h2u ϖ ≠ 0 := ne_zero_of_sq_eq_one hc2
  have ha01 : (chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ 2 = 1 := by
    rw [mul_pow, chiUnit_sq, chiUnit_sq, mul_one]
  rw [uTail, show Finset.Icc (-e 2 - 1) (-e 1 - 1) =
      insert (-e 2 - 1) (Finset.Icc (-e 2) (-e 1 - 1)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp [Finset.mem_Icc]),
    Finset.sum_eq_zero fun l₀ hl₀ ↦ by
      rw [Finset.mem_Icc] at hl₀
      rw [(xiFactorChi_three_2_of_ge h2u ϖ α he01 hl₀.1 hl₀.2).1 hev, mul_zero],
    add_zero, show min (e 2 + (-e 2 - 1)) 0 = (-1 : ℤ) by omega,
    show -(-e 2 - 1) = e 2 + 1 by ring, xiFactorChi_three_2_eval]
  dsimp only
  have hP01 : (e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1))) ↔
      (e 1 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 2 - 1))) := by
    rcases hev with ⟨m, hm⟩; constructor <;> rintro ⟨_, h⟩ <;> exact ⟨by omega, by omega⟩
  have hneg1 : ¬ (0 : ℤ) ≤ -1 := by decide
  simp only [show e 2 + (-e 2 - 1) = -1 by ring, eq_false hneg1, ↓reduceIte]
  by_cases h12 : Even (e 1 + e 2)
  · have hP0 : e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1)) := by
      rcases hev with ⟨m, hm⟩; rcases h12 with ⟨k, hk⟩; exact ⟨by omega, by omega⟩
    simp only [eq_true hP0, eq_true (hP01.mp hP0), ↓reduceIte,
      show Even ((1 : ℕ) + 1) by decide, show ((1 : ℕ) + 1) / 2 + 1 = 2 by decide,
      chiNegOne_sq, mul_one]
    rw [zpow_odd_eq_self ha01 (by rcases h12 with ⟨k, hk⟩; exact ⟨k, by omega⟩),
      zpow_sq_eq hc2 (b := e 0 + 1) (even_iff_two_dvd.mpr (by
        rcases hev with ⟨m, hm⟩; rcases h12 with ⟨k, hk⟩; omega))]; ring
  · have hP0 : ¬ (e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1))) := by
      rcases hev with ⟨m, hm⟩; rw [Int.not_even_iff_odd] at h12
      rcases h12 with ⟨k, hk⟩; omega
    have hP1 : ¬ (e 1 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 2 - 1))) :=
      fun h ↦ hP0 (hP01.mpr h)
    simp only [eq_false hP0, eq_false hP1, ↓reduceIte, add_zero, one_mul,
      show Even (0 : ℕ) by decide, Nat.zero_div, zero_add, pow_one]
    rw [zpow_even_eq_one ha01 (by
        rw [Int.not_even_iff_odd] at h12; rcases h12 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩),
      mul_one]
    have hcc : chiNegOne h2u ϖ ^ (-e 2 - 1) * chiNegOne h2u ϖ =
        chiNegOne h2u ϖ ^ (e 0 + 1) := by
      rw [← zpow_add_one₀ hc0]
      exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by
        rcases hev with ⟨m, hm⟩; rw [Int.not_even_iff_odd] at h12
        rcases h12 with ⟨k, hk⟩; omega))
    linear_combination chiUnit h2u ϖ (α 2) * X ^ (e 2 + 1) * H ^ (-1 : ℤ) * hcc

/-- Cleared-denominator evaluation of `uTail` when `e 0 ≤ e 1 ≤ e 2` and `Odd (e 0 + e 1)`. -/
theorem d0_mul_uTail_odd (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1))
    {X : ℂ} (hX : X ≠ 0) :
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    let c : ℂ := chiNegOne h2u ϖ
    let a0 : ℂ := chiUnit h2u ϖ (α 0)
    let a1 : ℂ := chiUnit h2u ϖ (α 1)
    (1 - X ^ 2) * uTail h2u ϖ α e X H =
      c ^ e 0 * (1 - H ^ (-2 : ℤ)) * (c * a1 * X ^ (e 1 + 1) + a0 * X ^ (e 1 + 2)) *
          (1 - (c * a0 * a1) ^ (e 1 + e 2) * X ^ (e 2 - e 1)) -
        c ^ e 1 * a1 * (c * a0 * a1) ^ (e 1 + e 2) * X ^ (e 2 + 1) *
          H ^ (-2 : ℤ) * (1 - X ^ 2) := by
  dsimp only
  set H : ℂ := Hq F
  have hH : H ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hc0 : chiNegOne h2u ϖ ≠ 0 := ne_zero_of_sq_eq_one hc2
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have ha12 : chiUnit h2u ϖ (α 1) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 1)
  have hcaa2 : (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, hc2, ha02, ha12]; norm_num
  rw [uTail, show Finset.Icc (-e 2 - 1) (-e 1 - 1) =
      insert (-e 2 - 1) (Finset.Icc (-e 2) (-e 1 - 1)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp [Finset.mem_Icc])]
  have hbd : chiNegOne h2u ϖ ^ (-e 2 - 1) * X ^ (-(-e 2 - 1)) *
      H ^ min (e 2 + (-e 2 - 1)) 0 * xiChi h2u ϖ α e 2 (-e 2 - 1) =
      -(chiNegOne h2u ϖ ^ e 1 * chiUnit h2u ϖ (α 1) *
        (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 1 + e 2) *
        X ^ (e 2 + 1) * H ^ (-2 : ℤ)) := by
    rw [xiFactorChi_three_2_eval]; dsimp only
    have hP0 : (e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1))) ↔
        ¬ (2 : ℤ) ∣ (e 0 + e 2 + 1) :=
      ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
    have hP1 : (e 1 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 2 - 1))) ↔
        (2 : ℤ) ∣ (e 0 + e 2 + 1) := by
      rcases hodd with ⟨m, hm⟩
      exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩
    rw [show min (e 2 + (-e 2 - 1)) 0 = (-1 : ℤ) by omega,
      show -(-e 2 - 1) = e 2 + 1 by ring,
      show e 2 + (-e 2 - 1) = -1 by ring,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬ (0 ≤ (-1 : ℤ))),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hH2 : H ^ (-1 : ℤ) * H ^ (-1 : ℤ) = H ^ (-2 : ℤ) := by
      rw [← zpow_add₀ hH]; rfl
    have hHq1 : ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-1 : ℤ) = H ^ (-1 : ℤ) := rfl
    by_cases hdvd : (2 : ℤ) ∣ (e 0 + e 2 + 1)
    · have hP0f : ¬ (e 0 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 2 - 1))) := by
        rw [hP0]; exact not_not.mpr hdvd
      simp only [eq_false hP0f, eq_true (hP1.mpr hdvd), ↓reduceIte, zero_add, one_mul,
        show ¬ Even (1 : ℕ) by decide, Nat.reduceDiv, pow_one, hHq1]
      have hev12 : Even (e 1 + e 2) := by rcases hodd with ⟨m, hm⟩; rw [Int.even_iff]; omega
      rw [zpow_even_eq_one hcaa2 hev12, mul_one]
      have hcc : chiNegOne h2u ϖ ^ (-e 2 - 1) * chiNegOne h2u ϖ = chiNegOne h2u ϖ ^ e 1 := by
        rw [← zpow_add_one₀ hc0]
        exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by rcases hev12 with ⟨k, hk⟩; omega))
      calc chiNegOne h2u ϖ ^ (-e 2 - 1) * X ^ (e 2 + 1) * H ^ (-1 : ℤ) *
            (chiUnit h2u ϖ (α 1) * (-(H ^ (-1 : ℤ)) * chiNegOne h2u ϖ))
          = -(chiNegOne h2u ϖ ^ (-e 2 - 1) * chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) *
              X ^ (e 2 + 1) * (H ^ (-1 : ℤ) * H ^ (-1 : ℤ))) := by ring
        _ = _ := by rw [hcc, hH2]
    · have hP1f : ¬ (e 1 + (-e 2 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 2 - 1))) := by
        rw [hP1]; exact hdvd
      simp only [eq_true (hP0.mpr hdvd), eq_false hP1f, ↓reduceIte, add_zero, mul_one,
        show ¬ Even (1 : ℕ) by decide, Nat.reduceDiv, zero_add, pow_one, hHq1]
      have hodd12 : Odd (e 1 + e 2) := by rcases hodd with ⟨m, hm⟩; rw [Int.odd_iff]; omega
      rw [zpow_odd_eq_self hcaa2 hodd12]
      have hcc : chiNegOne h2u ϖ ^ (-e 2 - 1) * chiNegOne h2u ϖ =
          chiNegOne h2u ϖ ^ (e 1 + 1) := by
        rw [← zpow_add_one₀ hc0]
        exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by rcases hodd12 with ⟨k, hk⟩; omega))
      calc chiNegOne h2u ϖ ^ (-e 2 - 1) * X ^ (e 2 + 1) * H ^ (-1 : ℤ) *
            (chiUnit h2u ϖ (α 0) * (-(H ^ (-1 : ℤ)) * chiNegOne h2u ϖ))
          = -(chiNegOne h2u ϖ ^ (-e 2 - 1) * chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) *
              X ^ (e 2 + 1) * (H ^ (-1 : ℤ) * H ^ (-1 : ℤ))) := by ring
        _ = -(chiNegOne h2u ϖ ^ e 1 * chiNegOne h2u ϖ * (chiUnit h2u ϖ (α 1) ^ 2) *
              chiUnit h2u ϖ (α 0) * X ^ (e 2 + 1) * H ^ (-2 : ℤ)) := by
            rw [hcc, hH2, zpow_add_one₀ hc0, ha12]; ring
        _ = _ := by ring
  have hbulk : ∑ l₀ ∈ Finset.Icc (-e 2) (-e 1 - 1),
      chiNegOne h2u ϖ ^ l₀ * X ^ (-l₀) * H ^ min (e 2 + l₀) 0 * xiChi h2u ϖ α e 2 l₀ =
      (1 - H ^ (-2 : ℤ)) *
        (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) *
            ∑ k ∈ (Finset.Icc (e 1 + 1) (e 2)).filter
              (fun k ↦ ¬ (2 : ℤ) ∣ (k - (e 1 + 1))), X ^ k +
          chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (α 1) *
            ∑ k ∈ (Finset.Icc (e 1 + 1) (e 2)).filter
              (fun k ↦ ¬ (2 : ℤ) ∣ (k - e 1)), X ^ k) := by
    have hbij : ∑ l₀ ∈ Finset.Icc (-e 2) (-e 1 - 1),
        (chiNegOne h2u ϖ ^ l₀ * X ^ (-l₀) * H ^ min (e 2 + l₀) 0 *
          xiChi h2u ϖ α e 2 l₀) =
        ∑ k ∈ Finset.Icc (e 1 + 1) (e 2),
          if ¬ (2 : ℤ) ∣ (k - (e 1 + 1)) then
            (1 - H ^ (-2 : ℤ)) * (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0)) * X ^ k
          else (1 - H ^ (-2 : ℤ)) *
            (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (α 1)) * X ^ k := by
      refine Finset.sum_bij (fun l₀ _ ↦ -l₀)
        (fun l₀ hl₀ ↦ by rw [Finset.mem_Icc] at hl₀ ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩) fun l₀ hl₀ ↦ ?_
      rw [Finset.mem_Icc] at hl₀
      rw [show min (e 2 + l₀) 0 = 0 by omega, zpow_zero, mul_one,
        (xiFactorChi_three_2_of_ge h2u ϖ α he01 hl₀.1 hl₀.2).2 hodd]
      have hHq2 : ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ) = H ^ (-2 : ℤ) := rfl
      have hp : (¬ (2 : ℤ) ∣ (e 0 - l₀)) ↔ ¬ (2 : ℤ) ∣ (-l₀ - (e 1 + 1)) := by
        rcases hodd with ⟨m, hm⟩; omega
      by_cases hk : ¬ (2 : ℤ) ∣ (-l₀ - (e 1 + 1))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hp.mpr hk) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hk h, hHq2]
        have hcc : chiNegOne h2u ϖ ^ l₀ * chiNegOne h2u ϖ = chiNegOne h2u ϖ ^ e 0 := by
          rw [← zpow_add_one₀ hc0]
          exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by rcases hodd with ⟨m, hm⟩; omega))
        linear_combination X ^ (-l₀) * (1 - H ^ (-2 : ℤ)) * chiUnit h2u ϖ (α 0) * hcc
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hp.mp h) hk,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk, hHq2]
        have hcc : chiNegOne h2u ϖ ^ l₀ * chiNegOne h2u ϖ =
            chiNegOne h2u ϖ ^ (e 0 + 1) := by
          rw [← zpow_add_one₀ hc0]
          exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by rcases hodd with ⟨m, hm⟩; omega))
        linear_combination X ^ (-l₀) * (1 - H ^ (-2 : ℤ)) * chiUnit h2u ϖ (α 1) * hcc
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (e 1 + 1) (e 2))
      (fun k ↦ ¬ (2 : ℤ) ∣ (k - (e 1 + 1)))]
    have hfe : (Finset.Icc (e 1 + 1) (e 2)).filter
        (fun k ↦ ¬ ¬ (2 : ℤ) ∣ (k - (e 1 + 1))) =
        (Finset.Icc (e 1 + 1) (e 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - e 1)) := by
      ext k; simp only [Finset.mem_filter, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [show ∑ k ∈ (Finset.Icc (e 1 + 1) (e 2)).filter
        (fun k ↦ ¬ (2 : ℤ) ∣ (k - (e 1 + 1))), _ =
        (1 - H ^ (-2 : ℤ)) * (chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0)) *
          ∑ k ∈ (Finset.Icc (e 1 + 1) (e 2)).filter
            (fun k ↦ ¬ (2 : ℤ) ∣ (k - (e 1 + 1))), X ^ k by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hk).2 h],
      show ∑ k ∈ (Finset.Icc (e 1 + 1) (e 2)).filter
        (fun k ↦ ¬ ¬ (2 : ℤ) ∣ (k - (e 1 + 1))), _ =
        (1 - H ^ (-2 : ℤ)) * (chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (α 1)) *
          ∑ k ∈ (Finset.Icc (e 1 + 1) (e 2)).filter
            (fun k ↦ ¬ (2 : ℤ) ∣ (k - e 1)), X ^ k by
        rw [Finset.mul_sum, hfe]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦
          absurd (by have := (Finset.mem_filter.mp hk).2; omega) h]]
    ring
  rw [hbd, hbulk, mul_add, mul_left_comm (1 - X ^ 2) (1 - H ^ (-2 : ℤ)), mul_add,
    mul_left_comm (1 - X ^ 2) (chiNegOne h2u ϖ ^ e 0 * _),
    mul_left_comm (1 - X ^ 2) (chiNegOne h2u ϖ ^ _ * _),
    mul_zpow_sum_Icc_filter_not_dvd hX (e 1 + 1) (e 2) (e 1 + 1),
    mul_zpow_sum_Icc_filter_not_dvd hX (e 1 + 1) (e 2) (e 1)]
  dsimp only
  by_cases he12' : e 1 + 1 ≤ e 2
  · simp only [eq_true he12', eq_true (show ¬ (2 : ℤ) ∣ (e 1 + 1 - e 1) by omega),
      eq_false (show ¬ ¬ (2 : ℤ) ∣ (e 1 + 1 - (e 1 + 1)) by omega), ↓reduceIte]
    have hXe2 : X ^ e 2 = X ^ e 1 * X ^ (e 2 - e 1) := by rw [← zpow_add₀ hX]; congr 1; ring
    have hX21 : X ^ (e 2 + 1) = X ^ e 1 * X ^ (e 2 - e 1) * X := by
      rw [zpow_add_one₀ hX, hXe2]
    have hX22 : X ^ (e 2 + 2) = X ^ e 1 * X ^ (e 2 - e 1) * X ^ 2 := by
      rw [show e 2 + 2 = e 2 + (2 : ℕ) by ring, zpow_add₀ hX, zpow_natCast, hXe2]
    have hX11 : X ^ (e 1 + 1) = X ^ e 1 * X := zpow_add_one₀ hX (e 1)
    have hX12 : X ^ (e 1 + 2) = X ^ e 1 * X ^ 2 := by
      rw [show e 1 + 2 = e 1 + (2 : ℕ) by ring, zpow_add₀ hX, zpow_natCast]
    have hX111 : X ^ (e 1 + 1 + 1) = X ^ e 1 * X ^ 2 := by
      rw [show e 1 + 1 + 1 = e 1 + 2 by ring, hX12]
    have hX212 : X ^ (e 2 - 1 + 2) = X ^ e 1 * X ^ (e 2 - e 1) * X := by
      rw [show e 2 - 1 + 2 = e 2 + 1 by ring, hX21]
    have hce1 : chiNegOne h2u ϖ ^ e 1 = chiNegOne h2u ϖ ^ (e 0 + 1) :=
      zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by rcases hodd with ⟨m, hm⟩; omega))
    by_cases hev12 : Even (e 1 + e 2)
    · have hp1 : ¬ (2 : ℤ) ∣ (e 2 - (e 1 + 1)) := by rcases hev12 with ⟨k, hk⟩; omega
      have hp2 : (2 : ℤ) ∣ (e 2 - e 1) := by rcases hev12 with ⟨k, hk⟩; omega
      simp only [eq_true hp1, eq_false (not_not.mpr hp2), ↓reduceIte]
      rw [zpow_even_eq_one hcaa2 hev12, mul_one, hce1, zpow_add_one₀ hc0,
        hX111, hX212, hX21, hX22, hX11, hX12]
      ring
    · rw [Int.not_even_iff_odd] at hev12
      have hp1 : (2 : ℤ) ∣ (e 2 - (e 1 + 1)) := by rcases hev12 with ⟨k, hk⟩; omega
      have hp2 : ¬ (2 : ℤ) ∣ (e 2 - e 1) := by rcases hev12 with ⟨k, hk⟩; omega
      simp only [eq_false (not_not.mpr hp1), eq_true hp2, ↓reduceIte]
      rw [zpow_odd_eq_self hcaa2 hev12, hce1, zpow_add_one₀ hc0,
        hX111, hX212, hX21, hX22, hX11, hX12]
      ring_nf
      simp only [hc2, ha02, ha12]
      ring
  · have heq12 : e 1 = e 2 := by omega
    have he22 : (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^
        (e 2 + e 2) = 1 := zpow_even_eq_one hcaa2 ⟨e 2, rfl⟩
    rw [heq12, ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, zero_add,
      ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, mul_zero, add_zero, sub_self, zpow_zero]
    rw [show (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) ^ (e 2 + e 2) = 1
      from he22]
    ring

private lemma blockLowerBound_eq_of_le {σ : Equiv.Perm (Fin 3)} {S : Finset (Fin 3)}
    {e : Fin 3 → ℤ} {a : Fin 3} {z : ℤ} (ha : a ∈ S)
    (h1 : (if a < σ a then e a else e a + 1) ≤ z)
    (h2 : ∀ i ∈ S, z ≤ if i < σ i then e i else e i + 1) : blockLowerBound σ S e = z := by
  rw [blockLowerBound_of_nonempty _ ⟨a, ha⟩]
  exact le_antisymm ((Finset.inf'_le _ ha).trans h1) (Finset.le_inf' _ _ h2)

private lemma partTerm_len1_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3))
    (hcross : sigmaCrossing σ [({0, 1, 2} : Finset (Fin 3))] = 0) :
    let X : ℂ := Xq F s; let H : ℂ := Hq F; let c : ℂ := chiNegOne h2u ϖ
    partTerm h2u ϖ α e s σ [({0, 1, 2} : Finset (Fin 3))] =
      (1 - H ^ (-2 : ℤ)) ^ twoCycleCount σ * H ^ (-2 * (twoCycleCount σ : ℤ)) *
        ∑ l₀ ∈ Finset.Icc (-blockLowerBound σ {0, 1, 2} e) (-1),
          c ^ l₀ * X ^ (-3 * l₀) * H ^ rhoTildeTwo σ {0, 1, 2} e l₀ *
            ∏ i ∈ ({0, 1, 2} : Finset (Fin 3)).filter (fun i ↦ σ i = i),
              xiChi h2u ϖ α e i l₀ := by
  have hq0 : qC F ≠ 0 := natCard_ne_zero
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  rw [partTerm_def, partitionInversion_three_zero_vals.1, hcross, add_zero, add_zero,
    q_inv_eq_H_neg_two, q_neg_zpow (qC F),
    show ([({0, 1, 2} : Finset (Fin 3))]).length = 1 by rfl, sum_nuIndexSet_three_len1]
  congr 1; refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  have htc : tailCount [({0, 1, 2} : Finset (Fin 3))] 0 = 3 := by simp [tailCount_def]
  rw [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero, htc,
    show (Finset.univ.filter (· ≤ (0 : Fin 1))) = {0} by decide, Finset.sum_singleton]
  dsimp only; rw [cpow_part_factor hq0]
  have hc_pow : chiNegOne h2u ϖ ^ (l₀ * (3 : ℕ)) = chiNegOne h2u ϖ ^ l₀ := by
    rw [show l₀ * (3 : ℕ) = l₀ + 2 * l₀ by push_cast; ring,
      zpow_add₀ (ne_zero_of_sq_eq_one hc2), zpow_even_eq_one hc2 ⟨l₀, two_mul l₀⟩, mul_one]
  rw [hc_pow]; ring_nf

private lemma partTerm_len2_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (A B : Finset (Fin 3))
    (hsum : A.card + B.card = 3) (hB : B.card = 1 ∨ B.card = 2) :
    let X : ℂ := Xq F s; let H : ℂ := Hq F; let c : ℂ := chiNegOne h2u ϖ
    partTerm h2u ϖ α e s σ [A, B] =
      (1 - H ^ (-2 : ℤ)) ^ twoCycleCount σ *
        H ^ (-2 * (twoCycleCount σ + partitionInversion [A, B] + sigmaCrossing σ [A, B] : ℤ)) *
        ∑ l₀ ∈ Finset.Icc (-blockLowerBound σ A e) (-2),
          ∑ l₁ ∈ Finset.Icc (max (-blockLowerBound σ B e) (l₀ + 1)) (-1),
            c ^ (3 * l₀ + (l₁ - l₀) * (B.card : ℤ)) *
              X ^ (-(3 * l₀ + (l₁ - l₀) * (B.card : ℤ))) *
              H ^ (2 * (l₁ - l₀) + rhoTildeTwo σ A e l₀ + rhoTildeTwo σ B e l₁) *
              (∏ i ∈ A.filter (fun i ↦ σ i = i), xiChi h2u ϖ α e i l₀) *
              (∏ i ∈ B.filter (fun i ↦ σ i = i), xiChi h2u ϖ α e i l₁) := by
  have hq0 : qC F ≠ 0 := natCard_ne_zero
  have hc0 : chiNegOne h2u ϖ ≠ 0 := chiNegOne_ne_zero h2u ϖ
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero hq0
  have htc0 : tailCount [A, B] 0 = 3 := by simp [tailCount_def, hsum]
  have htc1 : tailCount [A, B] 1 = B.card := by simp [tailCount_def]
  have hB2 : (B.card : ℤ) * (3 - (B.card : ℤ)) = 2 := by
    rcases hB with h | h <;> rw [h] <;> norm_num
  rw [partTerm_def, q_inv_eq_H_neg_two, q_neg_zpow (qC F),
    show ([A, B] : List (Finset (Fin 3))).length = 2 by rfl,
    sum_nuIndexSet_three_len2, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero]
  push_cast; congr 1
  refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_cons_zero, show (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} by decide,
    show (Finset.univ.filter (· ≤ (1 : Fin 2))) = {0, 1} by decide,
    Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), htc0, htc1,
    cpow_part_factor hq0, cpow_part_factor hq0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel,
    show ((3 : ℕ) : ℤ) = 3 by rfl]
  have hcpow : chiNegOne h2u ϖ ^ (l₀ * 3) * chiNegOne h2u ϖ ^ ((l₁ - l₀) * (B.card : ℤ)) =
      chiNegOne h2u ϖ ^ (3 * l₀ + (l₁ - l₀) * (B.card : ℤ)) := by
    rw [← zpow_add₀ hc0]; congr 1; ring
  have hXpow : Xq F s ^ (-(l₀ * 3)) * Xq F s ^ (-((l₁ - l₀) * (B.card : ℤ))) =
      Xq F s ^ (-(3 * l₀ + (l₁ - l₀) * (B.card : ℤ))) := by
    rw [← zpow_add₀ hX0]; congr 1; ring
  have hHpow : Hq F ^ (l₀ * 3 * (3 - 3) + rhoTildeTwo σ A e l₀) *
      Hq F ^ ((l₁ - l₀) * (B.card : ℤ) * (3 - (B.card : ℤ)) + rhoTildeTwo σ B e l₁) =
      Hq F ^ (2 * (l₁ - l₀) + rhoTildeTwo σ A e l₀ + rhoTildeTwo σ B e l₁) := by
    rw [← zpow_add₀ hH0]; congr 1; rw [mul_assoc (l₁ - l₀), hB2]; ring
  calc (chiNegOne h2u ϖ ^ (l₀ * 3) * ((qC F ^ (-s)) ^ (-(l₀ * 3)) *
          (qC F ^ (1 / 2 : ℂ)) ^ (l₀ * 3 * (3 - 3) + rhoTildeTwo σ A e l₀)) *
        ∏ i ∈ A with σ i = i, xiChi h2u ϖ α e i l₀) *
      (chiNegOne h2u ϖ ^ ((l₁ - l₀) * (B.card : ℤ)) *
          ((qC F ^ (-s)) ^ (-((l₁ - l₀) * (B.card : ℤ))) *
            (qC F ^ (1 / 2 : ℂ)) ^
              ((l₁ - l₀) * (B.card : ℤ) * (3 - (B.card : ℤ)) + rhoTildeTwo σ B e l₁)) *
        ∏ x ∈ B with σ x = x, xiChi h2u ϖ α e x l₁)
      = (chiNegOne h2u ϖ ^ (l₀ * 3) * chiNegOne h2u ϖ ^ ((l₁ - l₀) * (B.card : ℤ))) *
          (Xq F s ^ (-(l₀ * 3)) * Xq F s ^ (-((l₁ - l₀) * (B.card : ℤ)))) *
          (Hq F ^ (l₀ * 3 * (3 - 3) + rhoTildeTwo σ A e l₀) *
            Hq F ^ ((l₁ - l₀) * (B.card : ℤ) * (3 - (B.card : ℤ)) +
              rhoTildeTwo σ B e l₁)) *
          (∏ i ∈ A with σ i = i, xiChi h2u ϖ α e i l₀) *
          (∏ x ∈ B with σ x = x, xiChi h2u ϖ α e x l₁) := by ring
    _ = _ := by rw [hcpow, hXpow, hHpow]

private lemma partTerm_len2_id_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ)
    (A B : Finset (Fin 3)) (hsum : A.card + B.card = 3) (hB : B.card = 1 ∨ B.card = 2)
    (h0B : (0 : Fin 3) ∈ B) :
    let X : ℂ := Xq F s; let H : ℂ := Hq F; let c : ℂ := chiNegOne h2u ϖ
    partTerm h2u ϖ α e s 1 [A, B] =
      H ^ (-2 * (partitionInversion [A, B] : ℤ)) *
        ∑ l₀ ∈ Finset.Icc (-blockLowerBound 1 A e) (-e 0 - 2),
          c ^ (3 * l₀ + (-e 0 - 1 - l₀) * (B.card : ℤ)) *
            X ^ (-(3 * l₀ + (-e 0 - 1 - l₀) * (B.card : ℤ))) *
            H ^ (2 * (-e 0 - 1 - l₀) + rhoTildeTwo 1 A e l₀ +
              rhoTildeTwo 1 B e (-e 0 - 1)) *
            (∏ i ∈ A, xiChi h2u ϖ α e i l₀) *
            (∏ i ∈ B, xiChi h2u ϖ α e i (-e 0 - 1)) := by
  have hblB : blockLowerBound (1 : Equiv.Perm (Fin 3)) B e = e 0 + 1 :=
    blockLowerBound_eq_of_le (a := 0) h0B (by simp) fun i _ ↦ by
      fin_cases i <;> simp <;> omega
  have hfl (S : Finset (Fin 3)) : S.filter (fun i ↦ (1 : Equiv.Perm (Fin 3)) i = i) = S := by
    ext i; simp
  rw [partTerm_len2_eq h2u ϖ α e s 1 A B hsum hB, twoCycleCount_three_eq.1,
    sigmaCrossing_three_zero_vals.1, pow_zero, one_mul, Nat.cast_zero, zero_add, add_zero, hblB,
    show -(e 0 + 1) = -e 0 - 1 by ring, hfl A, hfl B]
  congr 1
  rw [show Finset.Icc (-blockLowerBound 1 A e) (-e 0 - 2) =
      (Finset.Icc (-blockLowerBound 1 A e) (-2)).filter (· ≤ -e 0 - 2) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_filter]; omega, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  rw [sum_Icc_eq_ite_neg_e0_sub_one he0]
  intro l₁ hl₁
  rw [Finset.prod_eq_zero h0B (xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₁ 0), mul_zero]

private lemma partTerm_len2_swap_tail (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ)
    (σ : Equiv.Perm (Fin 3)) (a : Fin 3) (B : Finset (Fin 3))
    (hsum : ({a} : Finset (Fin 3)).card + B.card = 3) (hB2 : B.card = 2)
    (h2c : twoCycleCount σ = 1) (hcr : sigmaCrossing σ [{a}, B] = 0)
    (hσa : σ a = a) (hσB : ∀ i ∈ B, σ i ≠ i)
    (hmax : ∀ l₀, -e a - 1 ≤ l₀ → l₀ ≤ -e 0 - 1 →
      max (-blockLowerBound σ B e) (l₀ + 1) = -e 0)
    (h00 : e 0 = 0 → blockLowerBound σ B e = 0 ∨ a = 0)
    (hρB : ∀ l₁, -e 0 ≤ l₁ → rhoTildeTwo σ B e l₁ = 0) :
    let X : ℂ := Xq F s; let H : ℂ := Hq F; let c : ℂ := chiNegOne h2u ϖ
    partTerm h2u ϖ α e s σ [{a}, B] =
      (1 - H ^ (-2 : ℤ)) * H ^ (-2 * (1 + (partitionInversion [{a}, B] : ℤ))) *
        (∑ l₀ ∈ Finset.Icc (-e a - 1) (-e 0 - 1),
          c ^ l₀ * X ^ (-l₀) * H ^ (-2 * l₀ + rhoTildeTwo σ {a} e l₀) *
            xiChi h2u ϖ α e a l₀) * s11 X H (e 0) := by
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hblA : blockLowerBound σ {a} e = e a + 1 :=
    blockLowerBound_eq_of_le (a := a) (Finset.mem_singleton_self a)
      (by simp [hσa]) fun i hi ↦ by rw [Finset.mem_singleton.mp hi, hσa]; simp
  have hfA : ({a} : Finset (Fin 3)).filter (fun i ↦ σ i = i) = {a} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hσa⟩⟩
  have hfB : B.filter (fun i ↦ σ i = i) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i hi ↦ hσB i hi
  rw [partTerm_len2_eq h2u ϖ α e s σ {a} B hsum (Or.inr hB2), h2c, hcr, hblA, hfA, hfB]
  simp only [pow_one, Nat.cast_one, Finset.prod_singleton, Finset.prod_empty, mul_one,
    hB2, show -(e a + 1) = -e a - 1 by ring, Nat.cast_zero, add_zero]
  by_cases he00 : e 0 = 0
  · rw [he00, s11, show Finset.Icc (-0 : ℤ) (-1) = ∅ by simp, Finset.sum_empty, mul_zero]
    rcases h00 he00 with hbl0 | rfl
    · rw [hbl0, Finset.sum_eq_zero fun l₀ hl₀ ↦ by
        rw [Finset.Icc_eq_empty (by rw [Finset.mem_Icc] at hl₀; omega), Finset.sum_empty],
        mul_zero]
    · rw [he00, show Finset.Icc (-(0 : ℤ) - 1) (-2) = ∅ by simp, Finset.sum_empty, mul_zero]
  · have hsub : Finset.Icc (-e a - 1) (-e 0 - 1) ⊆ Finset.Icc (-e a - 1) (-2) := fun x hx ↦ by
      rw [Finset.mem_Icc] at hx ⊢; omega
    have hzero : ∀ l₀ ∈ Finset.Icc (-e a - 1) (-2),
        l₀ ∉ Finset.Icc (-e a - 1) (-e 0 - 1) →
          ∑ l₁ ∈ Finset.Icc (max (-blockLowerBound σ B e) (l₀ + 1)) (-1),
            chiNegOne h2u ϖ ^ (3 * l₀ + (l₁ - l₀) * ((2 : ℕ) : ℤ)) *
              Xq F s ^ (-(3 * l₀ + (l₁ - l₀) * ((2 : ℕ) : ℤ))) *
              Hq F ^ (2 * (l₁ - l₀) + rhoTildeTwo σ {a} e l₀ + rhoTildeTwo σ B e l₁) *
              xiChi h2u ϖ α e a l₀ = 0 := by
      intro l₀ hl₀ hnm
      rw [Finset.mem_Icc] at hl₀
      simp only [Finset.mem_Icc, not_and, not_le] at hnm
      have hl₀_ge : -e 0 ≤ l₀ := by omega
      exact Finset.sum_eq_zero fun l₁ _ ↦ by
        rw [xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₀_ge a, mul_zero]
    rw [← Finset.sum_subset hsub hzero]
    conv_rhs => rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l₀ hl₀mem ↦ ?_
    rw [Finset.mem_Icc] at hl₀mem
    rw [hmax l₀ hl₀mem.1 hl₀mem.2, s11, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
    rw [hρB l₁ (Finset.mem_Icc.mp hl₁).1, add_zero]
    rw [show chiNegOne h2u ϖ ^ (3 * l₀ + (l₁ - l₀) * ((2 : ℕ) : ℤ)) =
          chiNegOne h2u ϖ ^ l₀ from
        zpow_sq_eq hc2 (even_iff_two_dvd.mpr ⟨l₁, by push_cast; ring⟩),
      show Xq F s ^ (-(3 * l₀ + (l₁ - l₀) * ((2 : ℕ) : ℤ))) =
        Xq F s ^ (-l₀) * ((Xq F s)⁻¹ ^ (2 * l₁)) by
        rw [inv_zpow, ← zpow_neg, ← zpow_add₀ hX0]; congr 1; push_cast; ring,
      show Hq F ^ (2 * (l₁ - l₀) + rhoTildeTwo σ {a} e l₀) =
        Hq F ^ (-2 * l₀ + rhoTildeTwo σ {a} e l₀) * Hq F ^ (2 * l₁) by
        rw [← zpow_add₀ hH0]; congr 1; ring,
      mul_zpow]
    ring

private lemma partTerm_len3_eq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ)
    (a b : Fin 3) :
    let X : ℂ := Xq F s; let H : ℂ := Hq F; let c : ℂ := chiNegOne h2u ϖ
    partTerm h2u ϖ α e s 1 [{a}, {b}, {0}] =
      H ^ (-2 * (partitionInversion [{a}, {b}, {0}] : ℤ)) *
        ∑ l₀ ∈ Finset.Icc (-e a - 1) (-e 0 - 2),
          ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2),
            c ^ (l₀ + l₁ - e 0 - 1) * X ^ (e 0 + 1 - l₀ - l₁) *
              H ^ (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ +
                rhoTildeTwo 1 {b} e l₁ - 1) *
              xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁ * (chiUnit h2u ϖ (α 0) * c) := by
  have hq0 : qC F ≠ 0 := natCard_ne_zero
  have hc0 : chiNegOne h2u ϖ ≠ 0 := chiNegOne_ne_zero h2u ϖ
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero hq0
  have htc : tailCount ([{a}, {b}, {0}] : List (Finset (Fin 3))) 0 = 3 ∧
      tailCount ([{a}, {b}, {0}] : List (Finset (Fin 3))) 1 = 2 ∧
      tailCount ([{a}, {b}, {0}] : List (Finset (Fin 3))) 2 = 1 := by simp [tailCount_def]
  rw [partTerm_def, twoCycleCount_three_eq.1, sigmaCrossing_three_zero_vals.1]
  simp only [pow_zero, one_mul, zero_add, add_zero, q_neg_zpow (qC F)]
  rw [show ([{a}, {b}, {0}] : List (Finset (Fin 3))).length = 3 by rfl, sum_nuIndexSet_three_len3]
  simp only [List.getD_cons_zero, List.getD_cons_succ, blockLowerBound_of_nonempty,
    Finset.singleton_nonempty, Finset.inf'_singleton, Equiv.Perm.one_apply, lt_self_iff_false,
    ↓reduceIte, show ∀ z : ℤ, -(z + 1) = -z - 1 from fun z ↦ by ring, Finset.filter_true]
  congr 1
  trans ∑ l₀ ∈ Finset.Icc (-e a - 1) (-3),
      ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2),
        chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) * Xq F s ^ (e 0 + 1 - l₀ - l₁) *
          Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ +
            rhoTildeTwo 1 {b} e l₁ - 1) *
          xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁ *
          (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ)
  · refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
    rw [show Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 2) =
        (Finset.Icc (max (-e b - 1) (l₀ + 1)) (-2)).filter (· ≤ -e 0 - 2) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_filter]; omega, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [sum_Icc_eq_ite_neg_e0_sub_one he0]
    · split_ifs with hl₁
      · rw [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (Finset.univ.filter (· ≤ (0 : Fin 3))) = {0} by decide,
          show (Finset.univ.filter (· ≤ (1 : Fin 3))) = {0, 1} by decide,
          show (Finset.univ.filter (· ≤ (2 : Fin 3))) = {0, 1, 2} by decide,
          Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
          Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        simp only [List.getD_cons_zero, List.getD_cons_succ, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [htc.1, htc.2.1, htc.2.2, show l₀ + (l₁ - l₀) = l₁ by ring,
          show l₀ + ((l₁ - l₀) + (-e 0 - 1 - l₁)) = -e 0 - 1 by ring, cpow_part_factor hq0,
          cpow_part_factor hq0, cpow_part_factor hq0, (rhoTildeTwo_three_vals he01 he12).1,
          Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
          xiFactorChi_three_0 h2u ϖ α he01 he12]
        have hcpow : chiNegOne h2u ϖ ^ (l₀ * (3 : ℕ)) * chiNegOne h2u ϖ ^ ((l₁ - l₀) * (2 : ℕ)) *
            chiNegOne h2u ϖ ^ ((-e 0 - 1 - l₁) * (1 : ℕ)) =
            chiNegOne h2u ϖ ^ (l₀ + l₁ - e 0 - 1) := by
          rw [← zpow_add₀ hc0, ← zpow_add₀ hc0]; congr 1; push_cast; ring
        have hXpow : Xq F s ^ (-(l₀ * (3 : ℕ))) * Xq F s ^ (-((l₁ - l₀) * (2 : ℕ))) *
            Xq F s ^ (-((-e 0 - 1 - l₁) * (1 : ℕ))) = Xq F s ^ (e 0 + 1 - l₀ - l₁) := by
          rw [← zpow_add₀ hX0, ← zpow_add₀ hX0]; congr 1; push_cast; ring
        have hHpow : Hq F ^ (l₀ * (3 : ℕ) * (3 - (3 : ℕ)) + rhoTildeTwo 1 {a} e l₀) *
            Hq F ^ ((l₁ - l₀) * (2 : ℕ) * (3 - (2 : ℕ)) + rhoTildeTwo 1 {b} e l₁) *
            Hq F ^ ((-e 0 - 1 - l₁) * (1 : ℕ) * (3 - (1 : ℕ)) + (-1)) =
            Hq F ^ (-2 * e 0 - 2 - 2 * l₀ + rhoTildeTwo 1 {a} e l₀ +
              rhoTildeTwo 1 {b} e l₁ - 1) := by
          rw [← zpow_add₀ hH0, ← zpow_add₀ hH0]; congr 1; push_cast; ring
        calc (chiNegOne h2u ϖ ^ (l₀ * (3 : ℕ)) * (Xq F s ^ (-(l₀ * (3 : ℕ))) *
                Hq F ^ (l₀ * (3 : ℕ) * (3 - (3 : ℕ)) + rhoTildeTwo 1 {a} e l₀)) *
              xiChi h2u ϖ α e a l₀) *
            (chiNegOne h2u ϖ ^ ((l₁ - l₀) * (2 : ℕ)) * (Xq F s ^ (-((l₁ - l₀) * (2 : ℕ))) *
                Hq F ^ ((l₁ - l₀) * (2 : ℕ) * (3 - (2 : ℕ)) + rhoTildeTwo 1 {b} e l₁)) *
              xiChi h2u ϖ α e b l₁) *
            (chiNegOne h2u ϖ ^ ((-e 0 - 1 - l₁) * (1 : ℕ)) *
                (Xq F s ^ (-((-e 0 - 1 - l₁) * (1 : ℕ))) *
                  Hq F ^ ((-e 0 - 1 - l₁) * (1 : ℕ) * (3 - (1 : ℕ)) + (-1))) *
              (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ))
            = (chiNegOne h2u ϖ ^ (l₀ * (3 : ℕ)) * chiNegOne h2u ϖ ^ ((l₁ - l₀) * (2 : ℕ)) *
                  chiNegOne h2u ϖ ^ ((-e 0 - 1 - l₁) * (1 : ℕ))) *
                (Xq F s ^ (-(l₀ * (3 : ℕ))) * Xq F s ^ (-((l₁ - l₀) * (2 : ℕ))) *
                  Xq F s ^ (-((-e 0 - 1 - l₁) * (1 : ℕ)))) *
                (Hq F ^ (l₀ * (3 : ℕ) * (3 - (3 : ℕ)) + rhoTildeTwo 1 {a} e l₀) *
                  Hq F ^ ((l₁ - l₀) * (2 : ℕ) * (3 - (2 : ℕ)) + rhoTildeTwo 1 {b} e l₁) *
                  Hq F ^ ((-e 0 - 1 - l₁) * (1 : ℕ) * (3 - (1 : ℕ)) + (-1))) *
                xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁ *
                (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ) := by ring
          _ = _ := by rw [hcpow, hXpow, hHpow]
      · rfl
    · intro l₂ hl₂
      refine Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) ?_
      rw [Fin.val_two, show (Finset.univ.filter (· ≤ (2 : Fin 3))) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [show l₀ + ((l₁ - l₀) + (l₂ - l₁)) = l₂ by ring, Finset.prod_singleton,
        xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₂ 0, mul_zero]
  · exact sum_Icc_cut_tri (by omega) _

private lemma sum_xi_geo_S0 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) (a : Fin 3)
    (ha : a = 1 ∨ a = 2) (b : ℤ) (hb : b ≤ -e 0 - 1) (X : ℂ) {H : ℂ} (hH : H ≠ 0) :
    ∑ l₀ ∈ Finset.Icc (-e 1) b,
      chiNegOne h2u ϖ ^ l₀ * X ^ (-l₀) * H ^ (e 0 - l₀) * xiChi h2u ϖ α e a l₀ =
      chiNegOne h2u ϖ ^ e 0 * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * H ^ e 0 *
        ∑ l₀ ∈ (Finset.Icc (-e 1) b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)),
          (X⁻¹ * H⁻¹) ^ l₀ := by
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hc0 : chiNegOne h2u ϖ ≠ 0 := ne_zero_of_sq_eq_one hc2
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  rw [Finset.mem_Icc] at hl₀
  have hxi := xiFactorChi_three_1_2_of_ge h2u ϖ α he12 hl₀.1 (hl₀.2.trans hb)
  have hxa : xiChi h2u ϖ α e a l₀ = if ¬ (2 : ℤ) ∣ (e 0 - l₀) then
      chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * chiNegOne h2u ϖ else 0 := by
    rcases ha with rfl | rfl <;> [exact hxi.1; exact hxi.2]
  rw [hxa]
  by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₀)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hcc : chiNegOne h2u ϖ ^ l₀ * chiNegOne h2u ϖ = chiNegOne h2u ϖ ^ e 0 := by
      rw [← zpow_add_one₀ hc0]; exact zpow_sq_eq hc2 (even_iff_two_dvd.mpr (by omega))
    have hH' : H ^ (e 0 - l₀) = H ^ e 0 * H⁻¹ ^ l₀ := by
      rw [sub_eq_add_neg, zpow_add₀ hH, zpow_neg, inv_zpow]
    have hX' : X ^ (-l₀) = X⁻¹ ^ l₀ := by rw [zpow_neg, inv_zpow]
    rw [hH', hX', mul_zpow]
    linear_combination X⁻¹ ^ l₀ * H ^ e 0 * H⁻¹ ^ l₀ * chiUnit h2u ϖ (α 0) *
      (1 - Hq F ^ (-2 : ℤ)) * hcc
  · simp [hp]

end PartTermEvaluations

end Papers.arxiv_2302_04429
