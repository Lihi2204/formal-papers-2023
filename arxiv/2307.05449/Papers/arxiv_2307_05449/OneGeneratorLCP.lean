module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliabadi, Cem Güneri, Tekgül
   Kalaycı, "On the hull and complementarity of one generator quasi-cyclic codes and
   four-circulant codes", arXiv:2307.05449 (v2), https://arxiv.org/abs/2307.05449. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05449.OneGeneratorQC

/-!
# Section 3 (Part 1b): Self-Reciprocity and Complementarity of 1-Generator QC Codes

This module formalizes the second half of the general 1-generator `ℓ`-QC code theory in Section
3 of Zohreh Aliabadi, Cem Güneri, and Tekgül Kalaycı, *"On the hull and
complementarity of one generator quasi-cyclic codes and four-circulant codes"*
(`arXiv:2307.05449v2`):

1. **Proposition 3.3 (`isSelfReciprocal_oneGenGenPoly_of_isLCD`,
   `isSelfReciprocal_oneGenParityPoly_of_isLCD`)**:
   If a 1-generator `ℓ`-QC code `C = ⟨(a₁(x), …, a_ℓ(x))⟩` is LCD, then its generator polynomial
   `g(x)` (and parity-check polynomial `h(x)`) is self-reciprocal.
2. **Remark 3.4 (`remark3_4_counterexample`)**:
   For `ℓ > 1`, the converse of Proposition 3.3 does not hold: over `𝔽₂`, the 1-generator 2-QC code
   `C = ⟨(x^2 + x, x^2 + 1)⟩` of length `6` (`m = 3`) has `g(x) = x + 1` self-reciprocal,
   `h(x) = x^2 + x + 1` self-reciprocal, and `dim C = 2`, yet `h(C) = 2 ≠ 0` so `C` is not LCD.
3. **Tables 1 and 2 (`table1_m3_binary_isLCD`, `table2_m4_ternary_isLCD`)**:
   Verified binary (`m = 3`) and ternary (`m = 4`) maximal 1-generator 2-QC LCD code witnesses.
4. **Lemma 3.5 (`lcp_oneGenQCCode_index_le_two`,
   `lcp_oneGenQCCode_eq_two_and_maximal`, `lcp_oneGenQCCode_index_eq_two_and_maximal`)**:
   If `(C, D)` is an LCP of 1-generator `ℓ`-QC codes of length `mℓ` (`ℓ ≥ 2`), then `ℓ = 2` and
   both `C` and `D` are maximal (`dim C = dim D = m`).
5. **Proposition 3.6 (`isLCP_oneGenQCCode_two_iff`)**:
   For 1-generator 2-QC codes `C = ⟨(a₁(x), a₂(x))⟩` and `D = ⟨(b₁(x), b₂(x))⟩`, `(C, D)` is an LCP
   of codes if and only if `gcd(a₁(x) b₂(x) - a₂(x) b₁(x), x^m - 1) = 1`.
-/

public section

namespace Papers.arxiv_2307_05449

open Polynomial Matrix Submodule

noncomputable section

/-! ### 1. Proposition 3.3, Remark 3.4, and Table 1 & 2 Witnesses -/

section SelfReciprocalAndTables

variable {F : Type*} [Field F] {m l : ℕ}

/-- **Proposition 3.3 (`arXiv:2307.05449v2`, Section 3, p. 5, generator polynomial)**:
If the 1-generator `ℓ`-QC code `C = ⟨(a₁(x), …, a_ℓ(x))⟩` is LCD, then its generator polynomial
`g(x) = oneGenGenPoly m a` is self-reciprocal (`IsSelfReciprocal (oneGenGenPoly m a)`). -/
theorem isSelfReciprocal_oneGenGenPoly_of_isLCD (m : ℕ) [NeZero m] (a : Fin l → F[X])
    (hlcd : (oneGenQCCode m a).IsLCD) :
    IsSelfReciprocal (oneGenGenPoly m a) := by
  have hhull0 : (oneGenQCCode m a).hullDim = 0 := hlcd.hullDim_eq_zero
  rw [hullDim_oneGenQCCode_general m a] at hhull0
  set g := oneGenGenPoly m a
  set P := oneGenHullPoly m a
  set w := gcdWithXMPowSubOne m P
  have hg_w : g ∣ w :=
    dvd_gcdWithXMPowSubOne (oneGenGenPoly_dvd_oneGenHullPoly m a)
      (oneGenGenPoly_dvd_X_pow_sub_one m a)
  have hg_mon : g.Monic := monic_oneGenGenPoly m a
  have hw_mon : w.Monic := monic_gcdWithXMPowSubOne P
  have hdeg_le : g.natDegree ≤ w.natDegree :=
    Polynomial.natDegree_le_of_dvd hg_w hw_mon.ne_zero
  have hdeg_eq : w.natDegree = g.natDegree := by omega
  have hw_eq_g : w = g := by
    obtain ⟨q, hq⟩ := hg_w
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hw_mon.ne_zero hq
    have hdeg_q : q.natDegree = 0 := by
      have := natDegree_mul hg_mon.ne_zero hq0
      rw [← hq, hdeg_eq] at this
      omega
    have hq_mon : q.Monic := by
      have hlc := congrArg leadingCoeff hq
      rw [hw_mon.leadingCoeff, leadingCoeff_mul, hg_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg_q
    rw [hq1, mul_one] at hq
    exact hq
  have hg_recip_w : monicReciprocal g ∣ w :=
    dvd_gcdWithXMPowSubOne (monicReciprocal_oneGenGenPoly_dvd_oneGenHullPoly m a)
      (monicReciprocal_dvd_X_pow_sub_one (oneGenGenPoly_dvd_X_pow_sub_one m a))
  rw [hw_eq_g] at hg_recip_w
  obtain ⟨q, hq⟩ := hg_recip_w
  have hrecip_mon : (monicReciprocal g).Monic :=
    monic_monicReciprocal_of_dvd_X_pow_sub_one (oneGenGenPoly_dvd_X_pow_sub_one m a)
  have hrecip_deg : (monicReciprocal g).natDegree = g.natDegree :=
    natDegree_monicReciprocal_of_dvd_X_pow_sub_one (oneGenGenPoly_dvd_X_pow_sub_one m a)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg_mon.ne_zero hq
  have hdeg_q : q.natDegree = 0 := by
    have := natDegree_mul hrecip_mon.ne_zero hq0
    rw [← hq, hrecip_deg] at this
    omega
  have hq_mon : q.Monic := by
    have hlc := congrArg leadingCoeff hq
    rw [hg_mon.leadingCoeff, leadingCoeff_mul, hrecip_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg_q
  rw [hq1, mul_one] at hq
  exact (isSelfReciprocal_def g).mpr hq.symm

/-- **Proposition 3.3 (`arXiv:2307.05449v2`, Section 3, p. 5, parity-check polynomial)**:
If the 1-generator `ℓ`-QC code `C = ⟨(a₁(x), …, a_ℓ(x))⟩` is LCD, then its parity-check polynomial
`h(x) = oneGenParityPoly m a` is self-reciprocal (`IsSelfReciprocal (oneGenParityPoly m a)`). -/
theorem isSelfReciprocal_oneGenParityPoly_of_isLCD (m : ℕ) [NeZero m] (a : Fin l → F[X])
    (hlcd : (oneGenQCCode m a).IsLCD) :
    IsSelfReciprocal (oneGenParityPoly m a) := by
  have hgsr : IsSelfReciprocal (oneGenGenPoly m a) :=
    isSelfReciprocal_oneGenGenPoly_of_isLCD m a hlcd
  set g := oneGenGenPoly m a
  set h := oneGenParityPoly m a
  have hgh : g * h = X ^ m - 1 := oneGenGenPoly_mul_oneGenParityPoly m a
  have hgh_eval0 : g.eval 0 * h.eval 0 = -1 := by
    have hev := congrArg (eval 0) hgh
    rw [eval_mul, eval_sub, eval_pow, eval_X, zero_pow (NeZero.ne m), eval_one, zero_sub] at hev
    exact hev
  have hmul_recip : g * monicReciprocal h = g * h := by
    calc
      g * monicReciprocal h = monicReciprocal g * monicReciprocal h := by
        rw [(isSelfReciprocal_def g).mp hgsr]
      _ = C (g.eval 0 * h.eval 0)⁻¹ * (g * h).reverse := by
        rw [monicReciprocal_def, monicReciprocal_def, reverse_mul_of_domain, _root_.mul_inv_rev,
          map_mul]
        ring
      _ = C (-1 : F)⁻¹ * -(X ^ m - 1) := by
        rw [hgh_eval0, hgh, TauCeti.reverse_X_pow_sub_one m]
      _ = X ^ m - 1 := by
        rw [inv_neg, inv_one, map_neg, map_one, neg_one_mul, neg_neg]
      _ = g * h := hgh.symm
  exact (isSelfReciprocal_def h).mpr
    (mul_left_cancel₀ (monic_oneGenGenPoly m a).ne_zero hmul_recip)

/-- **Remark 3.4 (`arXiv:2307.05449v2`, Section 3, p. 5 — Counterexample to the converse of
Proposition 3.3 for `ℓ > 1`)**:
Over `𝔽₂` (`ZMod 2`), for `m = 3` and `ℓ = 2` with `a = ![X^2 + X, X^2 + 1]`:
- `g(X) = gcd(X^2 + X, X^2 + 1, X^3 - 1) = X + 1` is self-reciprocal,
- `h(X) = (X^3 - 1) / (X + 1) = X^2 + X + 1` is self-reciprocal,
- `dim_{𝔽₂} C = 2`,
- yet `u(X) = gcd(a₁(X) a₁(X²) + a₂(X) a₂(X²), h(X)) = X^2 + X + 1` has degree `2`, so
  `h(C) = 2 ≠ 0` and `C` is not LCD. -/
theorem remark3_4_counterexample :
    let a : Fin 2 → (ZMod 2)[X] := ![X ^ 2 + X, X ^ 2 + 1]
    oneGenGenPoly 3 a = X + 1 ∧
      oneGenParityPoly 3 a = X ^ 2 + X + 1 ∧
      Module.finrank (ZMod 2) (oneGenQCCode 3 a) = 2 ∧
      IsSelfReciprocal (oneGenGenPoly 3 a) ∧
      IsSelfReciprocal (oneGenParityPoly 3 a) ∧
      (oneGenQCCode 3 a).hullDim = 2 ∧
      ¬ (oneGenQCCode 3 a).IsLCD := by
  intro a
  have hchar : ∀ p : (ZMod 2)[X], -p = p := fun p ↦ CharTwo.neg_eq p
  have h2_zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hxm : (X ^ 3 - 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 2 + X + 1) := by
    calc
      (X ^ 3 - 1 : (ZMod 2)[X]) = X ^ 3 + 1 := by rw [sub_eq_add_neg, hchar]
      _ = (X + 1) * (X ^ 2 + X + 1) - 2 * (X ^ 2 + X) := by ring
      _ = (X + 1) * (X ^ 2 + X + 1) := by rw [h2_zero, zero_mul, sub_zero]
  have ha0 : a 0 = (X + 1) * X := by
    change X ^ 2 + X = (X + 1) * X; ring
  have ha1 : a 1 = (X + 1) * (X + 1) := by
    change X ^ 2 + 1 = (X + 1) * (X + 1)
    calc
      (X ^ 2 + 1 : (ZMod 2)[X]) = (X + 1) * (X + 1) - 2 * X := by ring
      _ = (X + 1) * (X + 1) := by rw [h2_zero, zero_mul, sub_zero]
  have hx1_mon : (X + 1 : (ZMod 2)[X]).Monic := by
    rw [← C_1]; exact monic_X_add_C (1 : ZMod 2)
  have hx2_mon : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
    have hmul : ((X + 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]).Monic := by
      rw [← hxm, ← C_1]; exact monic_X_pow_sub_C (1 : ZMod 2) (by decide)
    have hlc := hmul.leadingCoeff
    rw [leadingCoeff_mul, hx1_mon.leadingCoeff, one_mul] at hlc
    exact hlc
  have hg : oneGenGenPoly 3 a = X + 1 := by
    have hd1 : (X + 1 : (ZMod 2)[X]) ∣ oneGenGenPoly 3 a := by
      refine dvd_oneGenGenPoly ⟨X ^ 2 + X + 1, hxm⟩ ?_
      intro i
      fin_cases i
      · exact ⟨X, ha0⟩
      · exact ⟨X + 1, ha1⟩
    have hd2 : oneGenGenPoly 3 a ∣ X + 1 := by
      have hd_a0 := oneGenGenPoly_dvd_apply 3 a 0
      have hd_a1 := oneGenGenPoly_dvd_apply 3 a 1
      have hbez : (X + 1 : (ZMod 2)[X]) = a 0 - a 1 := by
        change X + 1 = (X ^ 2 + X) - (X ^ 2 + 1)
        calc
          (X + 1 : (ZMod 2)[X]) = X - 1 + 2 := by ring
          _ = (X ^ 2 + X) - (X ^ 2 + 1) := by rw [h2_zero, add_zero]; ring
      rw [hbez]
      exact dvd_sub hd_a0 hd_a1
    exact Polynomial.eq_of_monic_of_associated (monic_oneGenGenPoly 3 a) hx1_mon
      (associated_of_dvd_dvd hd2 hd1)
  have hh : oneGenParityPoly 3 a = X ^ 2 + X + 1 := by
    have hgh := oneGenGenPoly_mul_oneGenParityPoly 3 a
    rw [hg, hxm] at hgh
    exact mul_left_cancel₀ hx1_mon.ne_zero hgh
  have hdeg_x1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
    rw [← C_1, natDegree_X_add_C]
  have hdim : Module.finrank (ZMod 2) (oneGenQCCode 3 a) = 2 := by
    rw [(finrank_oneGenQCCode 3 a).2, hg, hdeg_x1]
  have hrev_x1 : (X + 1 : (ZMod 2)[X]).reverse = X + 1 := by
    have h1 : (X + 1 : (ZMod 2)[X]) = X ^ 1 - 1 := by
      rw [pow_one, sub_eq_add_neg, hchar]
    rw [h1, TauCeti.reverse_X_pow_sub_one 1, hchar]
  have hgsr : IsSelfReciprocal (oneGenGenPoly 3 a) := by
    rw [hg, isSelfReciprocal_def, monicReciprocal_def]
    have hev0 : (X + 1 : (ZMod 2)[X]).eval 0 = 1 := by simp
    rw [hev0, inv_one, map_one, one_mul, hrev_x1]
  have hhsr : IsSelfReciprocal (oneGenParityPoly 3 a) := by
    rw [hh, isSelfReciprocal_def, monicReciprocal_def]
    have hev0 : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval 0 = 1 := by simp
    have hrev_x2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).reverse = X ^ 2 + X + 1 := by
      have hmul_rev := congrArg Polynomial.reverse hxm
      rw [TauCeti.reverse_X_pow_sub_one 3, hchar, reverse_mul_of_domain, hrev_x1, hxm] at hmul_rev
      exact mul_left_cancel₀ hx1_mon.ne_zero hmul_rev.symm
    rw [hev0, inv_one, map_one, one_mul, hrev_x2]
  have hP : oneGenHullPoly 3 a = (X ^ 3 - 1) * (X ^ 2 + 1) := by
    rw [oneGenHullPoly_def, Fin.sum_univ_two]
    have hp0 : polyInvSubst 3 (a 0) = (X ^ 2 : (ZMod 2)[X]) ^ 2 + X ^ 2 := by
      change polyInvSubst 3 (X ^ 2 + X) = (X ^ 2) ^ 2 + X ^ 2
      simp [polyInvSubst_add, polyInvSubst_pow, polyInvSubst_X]
    have hp1 : polyInvSubst 3 (a 1) = (X ^ 2 : (ZMod 2)[X]) ^ 2 + 1 := by
      change polyInvSubst 3 (X ^ 2 + 1) = (X ^ 2) ^ 2 + 1
      simp [polyInvSubst_add, polyInvSubst_pow, polyInvSubst_X, polyInvSubst_one]
    rw [hp0, hp1]
    change (X ^ 2 + X : (ZMod 2)[X]) * ((X ^ 2) ^ 2 + X ^ 2) +
        (X ^ 2 + 1) * ((X ^ 2) ^ 2 + 1) =
      (X ^ 3 - 1) * (X ^ 2 + 1)
    calc
      (X ^ 2 + X : (ZMod 2)[X]) * ((X ^ 2) ^ 2 + X ^ 2) +
          (X ^ 2 + 1) * ((X ^ 2) ^ 2 + 1) =
          (X ^ 3 - 1) * (X ^ 2 + 1) + 2 * (X ^ 6 + X ^ 4 + X ^ 2 + 1) := by
        ring
      _ = (X ^ 3 - 1) * (X ^ 2 + 1) := by
        rw [h2_zero, zero_mul, add_zero]
  have hu : oneGenHullGcd 3 a = X ^ 2 + X + 1 := by
    have hd1 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ oneGenHullGcd 3 a := by
      refine dvd_oneGenHullGcd ?_ ?_
      · rw [hP, hxm]
        exact ⟨(X + 1) * (X ^ 2 + 1), by ring⟩
      · rw [hh]
    have hd2 : oneGenHullGcd 3 a ∣ X ^ 2 + X + 1 := by
      rw [← hh]
      exact oneGenHullGcd_dvd_right 3 a
    exact Polynomial.eq_of_monic_of_associated (monic_oneGenHullGcd 3 a) hx2_mon
      (associated_of_dvd_dvd hd2 hd1)
  have hm_ne : (3 : ZMod 2) ≠ 0 := by decide
  have hhull : (oneGenQCCode 3 a).hullDim = 2 := by
    rw [hullDim_oneGenQCCode 3 a hm_ne, hu]
    have hdeg_mul := natDegree_mul hx1_mon.ne_zero hx2_mon.ne_zero
    have hdeg_xm : (X ^ 3 - 1 : (ZMod 2)[X]).natDegree = 3 := by
      rw [← C_1, natDegree_X_pow_sub_C]
    rw [← hxm, hdeg_xm, hdeg_x1] at hdeg_mul
    omega
  have hnot_lcd : ¬ (oneGenQCCode 3 a).IsLCD := by
    rw [Submodule.isLCD_iff_hullDim_eq_zero, hhull]
    omega
  exact ⟨hg, hh, hdim, hgsr, hhsr, hhull, hnot_lcd⟩

/-- **Table 1 Witness (`arXiv:2307.05449v2`, Section 3, p. 5)**:
Over `𝔽₂` (`ZMod 2`), for `m = 3` and `a = ![X + 1, X^2 + X + 1]`, the 1-generator 2-QC code
`oneGenQCCode 3 a` of length `6` is maximal (`dim C = 3`) and LCD (`hullDim = 0`). -/
theorem table1_m3_binary_isLCD :
    let a : Fin 2 → (ZMod 2)[X] := ![X + 1, X ^ 2 + X + 1]
    IsMaximalOneGenQC 3 a ∧ (oneGenQCCode 3 a).IsLCD := by
  intro a
  have h2_zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hbez_a : X * a 0 - a 1 = (-1 : (ZMod 2)[X]) := by
    change X * (X + 1) - (X ^ 2 + X + 1) = -1
    ring
  have hg : oneGenGenPoly 3 a = 1 := by
    have hd : oneGenGenPoly 3 a ∣ 1 := by
      have hd0 := oneGenGenPoly_dvd_apply 3 a 0
      have hd1 := oneGenGenPoly_dvd_apply 3 a 1
      have hneg1 : oneGenGenPoly 3 a ∣ (-1 : (ZMod 2)[X]) := by
        rw [← hbez_a]
        exact dvd_sub (dvd_mul_of_dvd_right hd0 X) hd1
      exact dvd_neg.mp hneg1
    exact Polynomial.eq_one_of_monic_natDegree_zero (monic_oneGenGenPoly 3 a)
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr hd))
  have hmax : IsMaximalOneGenQC 3 a :=
    (isMaximalOneGenQC_iff_genPoly_eq_one 3 a).mpr hg
  have hh : oneGenParityPoly 3 a = X ^ 3 - 1 :=
    (isMaximalOneGenQC_iff_parityPoly_eq_X_pow_sub_one 3 a).mp hmax
  have hP :
      oneGenHullPoly 3 a =
        (X ^ 3 - 1) * (X ^ 3 + X ^ 2 + 1) + 1 := by
    rw [oneGenHullPoly_def, Fin.sum_univ_two]
    have hp0 : polyInvSubst 3 (a 0) = X ^ 2 + 1 := by
      change polyInvSubst 3 (X + 1) = X ^ 2 + 1
      simp [polyInvSubst_add, polyInvSubst_X, polyInvSubst_one]
    have hp1 : polyInvSubst 3 (a 1) = (X ^ 2 : (ZMod 2)[X]) ^ 2 + X ^ 2 + 1 := by
      change polyInvSubst 3 (X ^ 2 + X + 1) = (X ^ 2) ^ 2 + X ^ 2 + 1
      simp [polyInvSubst_add, polyInvSubst_pow, polyInvSubst_X, polyInvSubst_one]
    rw [hp0, hp1]
    change (X + 1 : (ZMod 2)[X]) * (X ^ 2 + 1) +
        (X ^ 2 + X + 1) * ((X ^ 2) ^ 2 + X ^ 2 + 1) =
      (X ^ 3 - 1) * (X ^ 3 + X ^ 2 + 1) + 1
    calc
      (X + 1 : (ZMod 2)[X]) * (X ^ 2 + 1) +
          (X ^ 2 + X + 1) * ((X ^ 2) ^ 2 + X ^ 2 + 1) =
          (X ^ 3 - 1) * (X ^ 3 + X ^ 2 + 1) + 1 + 2 * (X ^ 4 + X ^ 3 + 2 * X ^ 2 + X + 1) := by
        ring
      _ = (X ^ 3 - 1) * (X ^ 3 + X ^ 2 + 1) + 1 := by
        rw [h2_zero, zero_mul, add_zero]
  have hu : oneGenHullGcd 3 a = 1 := by
    have hd : oneGenHullGcd 3 a ∣ 1 := by
      have hdP := oneGenHullGcd_dvd_left 3 a
      have hdh := oneGenHullGcd_dvd_right 3 a
      rw [hh] at hdh
      have hsub := dvd_sub hdP (dvd_mul_of_dvd_left hdh (X ^ 3 + X ^ 2 + 1))
      rwa [hP, add_sub_cancel_left] at hsub
    exact Polynomial.eq_one_of_monic_natDegree_zero (monic_oneGenHullGcd 3 a)
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr hd))
  have hm_ne : (3 : ZMod 2) ≠ 0 := by decide
  exact ⟨hmax, (isLCD_oneGenQCCode_iff 3 a hm_ne).mpr hu⟩

/-- **Table 2 Witness (`arXiv:2307.05449v2`, Section 3, p. 5)**:
Over `𝔽₃` (`ZMod 3`), for `m = 4` and `a = ![X + 1, X + 2]`, the 1-generator 2-QC code
`oneGenQCCode 4 a` of length `8` is maximal (`dim C = 4`) and LCD (`hullDim = 0`). -/
theorem table2_m4_ternary_isLCD :
    let a : Fin 2 → (ZMod 3)[X] := ![X + 1, X + 2]
    IsMaximalOneGenQC 4 a ∧ (oneGenQCCode 4 a).IsLCD := by
  intro a
  have h3_zero : (3 : (ZMod 3)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 3)[X] 3)
  have hbez_a : a 1 - a 0 = (1 : (ZMod 3)[X]) := by
    change (X + 2) - (X + 1) = 1
    ring
  have hg : oneGenGenPoly 4 a = 1 := by
    have hd : oneGenGenPoly 4 a ∣ 1 := by
      rw [← hbez_a]
      exact dvd_sub (oneGenGenPoly_dvd_apply 4 a 1) (oneGenGenPoly_dvd_apply 4 a 0)
    exact Polynomial.eq_one_of_monic_natDegree_zero (monic_oneGenGenPoly 4 a)
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr hd))
  have hmax : IsMaximalOneGenQC 4 a :=
    (isMaximalOneGenQC_iff_genPoly_eq_one 4 a).mpr hg
  have hh : oneGenParityPoly 4 a = X ^ 4 - 1 :=
    (isMaximalOneGenQC_iff_parityPoly_eq_X_pow_sub_one 4 a).mp hmax
  have hP : oneGenHullPoly 4 a = 2 * (X ^ 4 - 1) + 1 := by
    rw [oneGenHullPoly_def, Fin.sum_univ_two]
    have hp0 : polyInvSubst 4 (a 0) = X ^ 3 + 1 := by
      change polyInvSubst 4 (X + 1) = X ^ 3 + 1
      simp [polyInvSubst_add, polyInvSubst_X, polyInvSubst_one]
    have hp1 : polyInvSubst 4 (a 1) = X ^ 3 + 2 := by
      change polyInvSubst 4 (X + 2) = X ^ 3 + 2
      have h2_eq : (2 : (ZMod 3)[X]) = 1 + 1 := by ring
      rw [h2_eq]
      simp [polyInvSubst_add, polyInvSubst_X, polyInvSubst_one]
    rw [hp0, hp1]
    change (X + 1 : (ZMod 3)[X]) * (X ^ 3 + 1) + (X + 2) * (X ^ 3 + 2) =
      2 * (X ^ 4 - 1) + 1
    calc
      (X + 1 : (ZMod 3)[X]) * (X ^ 3 + 1) + (X + 2) * (X ^ 3 + 2) =
          2 * (X ^ 4 - 1) + 1 + 3 * (X ^ 3 + X + 2) := by
        ring
      _ = 2 * (X ^ 4 - 1) + 1 := by
        rw [h3_zero, zero_mul, add_zero]
  have hu : oneGenHullGcd 4 a = 1 := by
    have hd : oneGenHullGcd 4 a ∣ 1 := by
      have hdP := oneGenHullGcd_dvd_left 4 a
      have hdh := oneGenHullGcd_dvd_right 4 a
      rw [hh] at hdh
      have hsub := dvd_sub hdP (dvd_mul_of_dvd_right hdh 2)
      rwa [hP, add_sub_cancel_left] at hsub
    exact Polynomial.eq_one_of_monic_natDegree_zero (monic_oneGenHullGcd 4 a)
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_dvd_one.mpr hd))
  have hm_ne : (4 : ZMod 3) ≠ 0 := by decide
  exact ⟨hmax, (isLCD_oneGenQCCode_iff 4 a hm_ne).mpr hu⟩

end SelfReciprocalAndTables

/-! ### 2. Lemma 3.5 and Proposition 3.6 (LCP of 1-Generator QC Codes) -/

section OneGenLCP

variable {F : Type*} [Field F] {m l : ℕ}

/-- **Lemma 3.5 (`main.tex:364–370`, General index bound)**:
If `(C, D)` is an LCP of 1-generator `ℓ`-QC codes of length `mℓ` over `F`, then `ℓ ≤ 2`. -/
theorem lcp_oneGenQCCode_index_le_two (m : ℕ) [NeZero m] (a b : Fin l → F[X])
    (hlcp : IsLCP (oneGenQCCode m a) (oneGenQCCode m b)) :
    l ≤ 2 := by
  have hsum := hlcp.finrank_add_finrank_eq
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  have hle_a := finrank_oneGenQCCode_le m a
  have hle_b := finrank_oneGenQCCode_le m b
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hml : m * l ≤ m * 2 := by omega
  exact Nat.le_of_mul_le_mul_left hml hm_pos

/-- **Lemma 3.5 (`main.tex:364–370`, Non-cyclic QC index `ℓ ≥ 2`)**:
If `(C, D)` is an LCP of 1-generator `ℓ`-QC codes of length `mℓ` with `ℓ ≥ 2`, then `ℓ = 2` and
both `C` and `D` are maximal (`dim_F C = m` and `dim_F D = m`). -/
theorem lcp_oneGenQCCode_index_eq_two_and_maximal (m : ℕ) [NeZero m]
    (hl : 2 ≤ l) (a b : Fin l → F[X])
    (hlcp : IsLCP (oneGenQCCode m a) (oneGenQCCode m b)) :
    l = 2 ∧ IsMaximalOneGenQC m a ∧ IsMaximalOneGenQC m b := by
  have hle : l ≤ 2 := lcp_oneGenQCCode_index_le_two m a b hlcp
  have hl2 : l = 2 := le_antisymm hle hl
  have hsum := hlcp.finrank_add_finrank_eq
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  have hml : m * l = m * 2 := by rw [hl2]
  have hle_a := finrank_oneGenQCCode_le m a
  have hle_b := finrank_oneGenQCCode_le m b
  rw [isMaximalOneGenQC_def, isMaximalOneGenQC_def]
  exact ⟨hl2, by omega, by omega⟩

/-- **Lemma 3.5 (`main.tex:364–370`, `ℓ = 2` form)**:
If `(C, D)` is an LCP of 1-generator `2`-QC codes of length `2m` over `F`, then both `C` and `D`
are maximal (`dim_F C = m` and `dim_F D = m`). -/
theorem lcp_oneGenQCCode_eq_two_and_maximal (m : ℕ) [NeZero m] (a b : Fin 2 → F[X])
    (hlcp : IsLCP (oneGenQCCode m a) (oneGenQCCode m b)) :
    IsMaximalOneGenQC m a ∧ IsMaximalOneGenQC m b :=
  (lcp_oneGenQCCode_index_eq_two_and_maximal m le_rfl a b hlcp).2

/-- **Counterexample to unguarded Lemma 3.5 (`main.tex:364–370`) for cyclic index `ℓ = 1`**:
Over `𝔽₂` (`ZMod 2`), taking `m = 3`, `ℓ = 1`, `a = ![X + 1]`, and `b = ![X^2 + X + 1]`, the
1-generator `1`-QC (cyclic) codes `C = oneGenQCCode 3 a` and `D = oneGenQCCode 3 b` satisfy
`dim C = 2`, `dim D = 1`, and form an LCP (`IsLCP C D`), yet `ℓ = 1 ≠ 2` and neither `C` nor `D`
is maximal (`dim < 3`). Thus `2 ≤ ℓ` is necessary in `lcp_oneGenQCCode_index_eq_two_and_maximal`. -/
theorem lemma3_5_cyclic_counterexample :
    let a : Fin 1 → (ZMod 2)[X] := ![X + 1]
    let b : Fin 1 → (ZMod 2)[X] := ![X ^ 2 + X + 1]
    Module.finrank (ZMod 2) (oneGenQCCode 3 a) = 2 ∧
      Module.finrank (ZMod 2) (oneGenQCCode 3 b) = 1 ∧
      IsLCP (oneGenQCCode 3 a) (oneGenQCCode 3 b) ∧
      ¬ ((1 : ℕ) = 2 ∧ IsMaximalOneGenQC 3 a ∧ IsMaximalOneGenQC 3 b) := by
  intro a b
  have hchar : ∀ p : (ZMod 2)[X], -p = p := fun p ↦ CharTwo.neg_eq p
  have h2_zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hxm : (X ^ 3 - 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 2 + X + 1) := by
    calc
      (X ^ 3 - 1 : (ZMod 2)[X]) = X ^ 3 + 1 := by rw [sub_eq_add_neg, hchar]
      _ = (X + 1) * (X ^ 2 + X + 1) - 2 * (X ^ 2 + X) := by ring
      _ = (X + 1) * (X ^ 2 + X + 1) := by rw [h2_zero, zero_mul, sub_zero]
  have hx1_mon : (X + 1 : (ZMod 2)[X]).Monic := by
    rw [← C_1]; exact monic_X_add_C (1 : ZMod 2)
  have hx2_mon : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
    have hmul : ((X + 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]).Monic := by
      rw [← hxm, ← C_1]; exact monic_X_pow_sub_C (1 : ZMod 2) (by decide)
    have hlc := hmul.leadingCoeff
    rw [leadingCoeff_mul, hx1_mon.leadingCoeff, one_mul] at hlc
    exact hlc
  have ha_gen : oneGenGenPoly 3 a = X + 1 := by
    have hd1 : (X + 1 : (ZMod 2)[X]) ∣ oneGenGenPoly 3 a :=
      dvd_oneGenGenPoly ⟨X ^ 2 + X + 1, hxm⟩ fun i ↦ by fin_cases i; exact ⟨1, by simp [a]⟩
    have hd2 : oneGenGenPoly 3 a ∣ X + 1 := oneGenGenPoly_dvd_apply 3 a 0
    exact Polynomial.eq_of_monic_of_associated (monic_oneGenGenPoly 3 a) hx1_mon
      (associated_of_dvd_dvd hd2 hd1)
  have hb_gen : oneGenGenPoly 3 b = X ^ 2 + X + 1 := by
    have hd1 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ oneGenGenPoly 3 b :=
      dvd_oneGenGenPoly ⟨X + 1, by rw [hxm, mul_comm]⟩
        fun i ↦ by fin_cases i; exact ⟨1, by simp [b]⟩
    have hd2 : oneGenGenPoly 3 b ∣ X ^ 2 + X + 1 := oneGenGenPoly_dvd_apply 3 b 0
    exact Polynomial.eq_of_monic_of_associated (monic_oneGenGenPoly 3 b) hx2_mon
      (associated_of_dvd_dvd hd2 hd1)
  have hdeg1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
  have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    have hm := natDegree_mul hx1_mon.ne_zero hx2_mon.ne_zero
    have hdeg3 : (X ^ 3 - 1 : (ZMod 2)[X]).natDegree = 3 := by rw [← C_1, natDegree_X_pow_sub_C]
    rw [← hxm, hdeg3, hdeg1] at hm; omega
  have hdim_a : Module.finrank (ZMod 2) (oneGenQCCode 3 a) = 2 := by
    rw [(finrank_oneGenQCCode 3 a).2, ha_gen, hdeg1]
  have hdim_b : Module.finrank (ZMod 2) (oneGenQCCode 3 b) = 1 := by
    rw [(finrank_oneGenQCCode 3 b).2, hb_gen, hdeg2]
  have hsup : oneGenQCCode 3 a ⊔ oneGenQCCode 3 b = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hbez : (X : (ZMod 2)[X]) * (X + 1) + (X ^ 2 + X + 1) = 1 := by
      calc
        (X : (ZMod 2)[X]) * (X + 1) + (X ^ 2 + X + 1) = 2 * (X ^ 2 + X) + 1 := by ring
        _ = 1 := by rw [h2_zero, zero_mul, zero_add]
    set w := qcPolyEquiv (ZMod 2) 3 1 c
    set c₁ := (qcPolyEquiv (ZMod 2) 3 1).symm ((w 0 * toRm 3 X) • fun i ↦ toRm 3 (a i))
    set c₂ := (qcPolyEquiv (ZMod 2) 3 1).symm (w 0 • fun i ↦ toRm 3 (b i))
    have hc₁ : c₁ ∈ oneGenQCCode 3 a := by
      rw [oneGenQCCode_def, Submodule.mem_map]; refine ⟨_, ?_, rfl⟩
      change _ ∈ oneGenRmSubmodule 3 a; rw [mem_oneGenRmSubmodule_iff]
      exact ⟨w 0 * toRm 3 X, rfl⟩
    have hc₂ : c₂ ∈ oneGenQCCode 3 b := by
      rw [oneGenQCCode_def, Submodule.mem_map]; refine ⟨_, ?_, rfl⟩
      change _ ∈ oneGenRmSubmodule 3 b; rw [mem_oneGenRmSubmodule_iff]
      exact ⟨w 0, rfl⟩
    have hsum : c₁ + c₂ = c := by
      apply (qcPolyEquiv (ZMod 2) 3 1).injective
      rw [map_add]
      ext i
      fin_cases i
      simp only [c₁, c₂, (qcPolyEquiv (ZMod 2) 3 1).apply_symm_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, a, b, w]
      have h1 : toRm 3 (X : (ZMod 2)[X]) * toRm 3 (X + 1) + toRm 3 (X ^ 2 + X + 1) = 1 := by
        rw [← map_mul (toRm 3), ← map_add (toRm 3), hbez, map_one]
      calc
        qcPolyEquiv (ZMod 2) 3 1 c 0 * toRm 3 (X : (ZMod 2)[X]) * toRm 3 (X + 1) +
            qcPolyEquiv (ZMod 2) 3 1 c 0 * toRm 3 (X ^ 2 + X + 1) =
            qcPolyEquiv (ZMod 2) 3 1 c 0 *
              (toRm 3 (X : (ZMod 2)[X]) * toRm 3 (X + 1) + toRm 3 (X ^ 2 + X + 1)) := by ring
        _ = qcPolyEquiv (ZMod 2) 3 1 c 0 := by rw [h1, mul_one]
    exact hsum ▸ Submodule.add_mem_sup hc₁ hc₂
  have hinf : oneGenQCCode 3 a ⊓ oneGenQCCode 3 b = ⊥ := by
    have hrank := Submodule.finrank_sup_add_finrank_inf_eq (oneGenQCCode 3 a) (oneGenQCCode 3 b)
    have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 3 × Fin 1 → ZMod 2)) = 3 := by
      rw [finrank_top, Module.finrank_pi_fintype, Fintype.sum_prod_type]; simp
    rw [hsup, htop, hdim_a, hdim_b] at hrank
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hlcp : IsLCP (oneGenQCCode 3 a) (oneGenQCCode 3 b) := by
    rw [isLCP_def, isCompl_iff, disjoint_iff, codisjoint_iff]
    exact ⟨hinf, hsup⟩
  exact ⟨hdim_a, hdim_b, hlcp, fun h ↦ absurd h.1 (by decide)⟩

/-- The joint parameterization `Rm F m × Rm F m →ₗ[F] (Fin 2 → Rm F m)` of two 1-generator 2-QC
codes `C = ⟨(a₁(x), a₂(x))⟩` and `D = ⟨(b₁(x), b₂(x))⟩`. -/
def oneGenTwoJointMap (m : ℕ) (a b : Fin 2 → F[X]) :
    (Rm F m × Rm F m) →ₗ[F] (Fin 2 → Rm F m) where
  toFun r i := r.1 * toRm m (a i) + r.2 * toRm m (b i)
  map_add' r s := by ext i; dsimp; ring
  map_smul' c r := by
    ext i
    dsimp
    rw [smul_add, smul_mul_assoc, smul_mul_assoc]

/-- The range of `oneGenTwoJointMap m a b` is the sum of the `Rm F m`-submodules
`oneGenRmSubmodule m a` and `oneGenRmSubmodule m b`. -/
theorem range_oneGenTwoJointMap (m : ℕ) (a b : Fin 2 → F[X]) :
    LinearMap.range (oneGenTwoJointMap m a b) =
      (oneGenRmSubmodule m a).restrictScalars F ⊔
        (oneGenRmSubmodule m b).restrictScalars F := by
  ext v
  rw [LinearMap.mem_range, Submodule.mem_sup]
  simp only [Submodule.restrictScalars_mem, mem_oneGenRmSubmodule_iff]
  constructor
  · rintro ⟨⟨r₁, r₂⟩, rfl⟩
    exact ⟨fun i ↦ r₁ * toRm m (a i), ⟨r₁, rfl⟩,
      fun i ↦ r₂ * toRm m (b i), ⟨r₂, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨r₁, rfl⟩, w, ⟨r₂, rfl⟩, rfl⟩
    exact ⟨(r₁, r₂), rfl⟩

/-- **Proposition 3.6 (`arXiv:2307.05449v2`, Section 3, p. 5)**:
Let `C = ⟨(a₁(x), a₂(x))⟩` and `D = ⟨(b₁(x), b₂(x))⟩` be 1-generator 2-QC codes of length `2m`
over `F`. Then `(C, D)` is an LCP of codes if and only if
`gcd(a₁(x) b₂(x) - a₂(x) b₁(x), x^m - 1) = 1`. -/
theorem isLCP_oneGenQCCode_two_iff (m : ℕ) [NeZero m] (a b : Fin 2 → F[X]) :
    IsLCP (oneGenQCCode m a) (oneGenQCCode m b) ↔
      gcdWithXMPowSubOne m (a 0 * b 1 - a 1 * b 0) = 1 := by
  rw [← rmMatrix2x2_ker_eq_bot_iff (a 0) (a 1) (b 0) (b 1)]
  let Ψ := oneGenTwoJointMap m a b
  have hker_iff :
      (∀ r₁ r₂ : Rm F m,
        r₁ * toRm m (a 0) + r₂ * toRm m (b 0) = 0 →
        r₁ * toRm m (a 1) + r₂ * toRm m (b 1) = 0 →
        r₁ = 0 ∧ r₂ = 0) ↔
      LinearMap.ker Ψ = ⊥ := by
    rw [eq_bot_iff]
    constructor
    · intro h ⟨r₁, r₂⟩ hr
      rw [LinearMap.mem_ker, funext_iff, Fin.forall_fin_two] at hr
      obtain ⟨h1, h2⟩ := h r₁ r₂ hr.1 hr.2
      exact Prod.ext h1 h2
    · intro h r₁ r₂ h0 h1
      have hr : (r₁, r₂) ∈ LinearMap.ker Ψ := by
        rw [LinearMap.mem_ker, funext_iff, Fin.forall_fin_two]
        exact ⟨h0, h1⟩
      have hbot := h hr
      rw [Submodule.mem_bot, Prod.ext_iff] at hbot
      exact hbot
  rw [hker_iff]
  have hdim_eq :
      Module.finrank F (Rm F m × Rm F m) =
        Module.finrank F (Fin 2 → Rm F m) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Fin.sum_univ_two]
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have hEquiv :
      IsLCP (oneGenQCCode m a) (oneGenQCCode m b) ↔
        IsCompl ((oneGenRmSubmodule m a).restrictScalars F)
          ((oneGenRmSubmodule m b).restrictScalars F) := by
    rw [isLCP_def, oneGenQCCode_def, oneGenQCCode_def]
    exact (Submodule.orderIsoMapComap (qcPolyEquiv F m 2).symm).isCompl_iff.symm
  rw [hEquiv]
  constructor
  · intro hcompl
    have hsup : LinearMap.range Ψ = ⊤ := by
      rw [range_oneGenTwoJointMap m a b, hcompl.sup_eq_top]
    have hrange_dim :
        Module.finrank F (LinearMap.range Ψ) =
          Module.finrank F (Fin 2 → Rm F m) := by
      rw [hsup, finrank_top]
    have hker0 : Module.finrank F (LinearMap.ker Ψ) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0
  · intro hker_bot
    have hker0 : Module.finrank F (LinearMap.ker Ψ) = 0 := by
      rw [hker_bot, finrank_bot]
    have hrange_dim :
        Module.finrank F (LinearMap.range Ψ) =
          Module.finrank F (Fin 2 → Rm F m) := by omega
    have hrange_top : LinearMap.range Ψ = ⊤ :=
      Submodule.eq_top_of_finrank_eq hrange_dim
    rw [range_oneGenTwoJointMap m a b] at hrange_top
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, hrange_top⟩
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem,
      mem_oneGenRmSubmodule_iff, mem_oneGenRmSubmodule_iff] at hv
    rcases hv with ⟨⟨r₁, rfl⟩, ⟨r₂, hr₂⟩⟩
    have hmem_ker : (r₁, -r₂) ∈ LinearMap.ker Ψ := by
      rw [LinearMap.mem_ker]
      ext i
      change r₁ * toRm m (a i) + -r₂ * toRm m (b i) = 0
      have hi := congrFun hr₂ i
      rw [hi, neg_mul, add_neg_cancel]
    rw [hker_bot, Submodule.mem_bot, Prod.ext_iff] at hmem_ker
    rcases hmem_ker with ⟨rfl, _⟩
    ext i
    exact zero_mul _

end OneGenLCP

end

end Papers.arxiv_2307_05449
