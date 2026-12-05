module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Bounds
   for orders of zeros of a class of Eisenstein series and their applications on dual pairs of
   eta quotients", arXiv:2306.10218, https://arxiv.org/abs/2306.10218, DOI:
   https://doi.org/10.1090/proc/16533. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.HalfWeightEta
public import Papers.arxiv_2306_10218.EtaBasics
import Mathlib.NumberTheory.ModularForms.OrderAtInfty
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Multiplier Homomorphism, Valence Sum, and Ligozat Cusp-Order Formula for Eta Quotients

Analytic and arithmetic order formulas for Dedekind eta quotients on `Γ₀(N)`, supporting the
classification of eta quotients in `ℰ_k(p^m)` and their dual pairs in Akbary–Aygin
(`arXiv:2306.10218`).

## Main declarations

- `etaSqMultiplier`, `eta_sq_SL_smul`, `etaSqMultiplier_pow_12`, `etaSqMultiplier_T`,
  `etaSqMultiplier_S`, `etaSqMultiplier_neg_one`: the `SL(2, ℤ) →* ℂˣ` multiplier homomorphism
  of `η(z)^2` and its values on `T`, `S`, and `-1`.
- `sum_orderAtCuspTranslationOrbit_of_ne_zero`,
  `sum_orderAtCuspTranslationOrbit_of_ne_zero_prime_pow`: the valence-formula cusp sum for
  nonvanishing modular forms on `Γ₀(N)` and `Γ₀(p^m)`.
- `etaQuotient_weight_eq`: weight identification `∑_{t ∣ N} r_t = 2k` for a modular eta quotient
  of weight `k` on `Γ₀(N)`.
- `etaQuotient_orderAtCuspTranslationOrbit`, `etaQuotient_orderAtCuspTranslationOrbit_rat`,
  `etaQuotient_orderAtCuspTranslationOrbit_prime_pow`: Ligozat's cusp-order formula for modular
  eta quotients at arbitrary cusps and prime-power cusps.
- `etaQuotient_dvd_twentyFour_etaQOrder24`, `etaQuotient_dvd_twentyFour_dualOrder24`: the
  `24`-divisibility conditions at `∞` and `0`.

## Source correspondence

- `main.tex` (`arXiv:2306.10218`, Section 1 line 256 and Section 3 proof of Theorem `main`,
  citing Choi Lemma 2.1 for the prime-power valence sum of eta quotients, plus Ligozat's
  cusp-order formula and the `η^2` multiplier system used in Section 3–4).
-/

public section

open scoped MatrixGroups ModularForm Manifold Pointwise Topology
open Asymptotics Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace Papers.arxiv_2306_10218

/-! ### `SL(2, ℤ)` multiplier homomorphism for `η^2` -/

private lemma etaInvMultiplier_ne_zero (γ : SL(2, ℤ)) :
    Derivative.etaInvMultiplier γ ≠ 0 := by
  intro h0
  have h1 := Derivative.etaInvMultiplier_pow_24 γ
  rw [h0, zero_pow (by norm_num)] at h1
  exact zero_ne_one h1

private lemma eta_sq_SL_smul_aux (γ : SL(2, ℤ)) (z : ℍ) :
    ModularForm.eta ((γ • z : ℍ) : ℂ) ^ 2 =
      (Derivative.etaInvMultiplier γ)⁻¹ ^ 2 * denom γ z * ModularForm.eta (z : ℂ) ^ 2 := by
  have hsq : ((ModularForm.eta ((γ • z : ℍ) : ℂ))⁻¹) ^ 2 =
      Derivative.etaInvMultiplier γ ^ 2 * (denom γ z)⁻¹ * ((ModularForm.eta (z : ℂ))⁻¹) ^ 2 := by
    rw [Derivative.inv_eta_SL_smul γ z, mul_pow, mul_pow, Derivative.etaHalfWeightFactor_sq]
  have hinv2 := congrArg (·⁻¹) hsq
  simp only [inv_pow, inv_inv, mul_inv] at hinv2
  rw [hinv2]
  ring

private lemma denom_SL_mul (γ₁ γ₂ : SL(2, ℤ)) (z : ℍ) :
    denom ((γ₁ * γ₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) z = denom γ₁ ((γ₂ • z : ℍ) : ℂ) * denom γ₂ z := by
  have hcoe : ((γ₂ • z : ℍ) : ℂ) = num (mapGL ℝ γ₂) (z : ℂ) / denom (mapGL ℝ γ₂) (z : ℂ) := by
    change ((mapGL ℝ γ₂ • z : ℍ) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  have hcoc := UpperHalfPlane.denom_cocycle (mapGL ℝ γ₁) (mapGL ℝ γ₂) z.im_ne_zero
  rw [← map_mul, ← hcoe] at hcoc
  rwa [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]

/-- The `SL(2, ℤ)` multiplier homomorphism `SL(2, ℤ) →* ℂˣ` for `η(z)^2`, defined from
`Derivative.etaInvMultiplier` via `γ ↦ (etaInvMultiplier γ)⁻¹ ^ 2`. -/
noncomputable def etaSqMultiplier : SL(2, ℤ) →* ℂˣ where
  toFun γ :=
    Units.mk0 ((Derivative.etaInvMultiplier γ)⁻¹ ^ 2)
      (pow_ne_zero 2 (inv_ne_zero (etaInvMultiplier_ne_zero γ)))
  map_one' := by
    apply Units.ext
    have h1 := eta_sq_SL_smul_aux 1 UpperHalfPlane.I
    have hden : denom (1 : SL(2, ℤ)) UpperHalfPlane.I = 1 := by
      change (((1 : SL(2, ℤ)) 1 0 : ℤ) : ℝ) * (UpperHalfPlane.I : ℂ) +
        (((1 : SL(2, ℤ)) 1 1 : ℤ) : ℝ) = 1
      simp
    rw [one_smul, hden, mul_one] at h1
    exact mul_right_cancel₀ (pow_ne_zero 2 (ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos))
      (by simpa [one_mul] using h1.symm)
  map_mul' γ₁ γ₂ := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul]
    have h12 := eta_sq_SL_smul_aux (γ₁ * γ₂) UpperHalfPlane.I
    rw [mul_smul, eta_sq_SL_smul_aux γ₁ (γ₂ • UpperHalfPlane.I),
      eta_sq_SL_smul_aux γ₂ UpperHalfPlane.I, denom_SL_mul γ₁ γ₂ UpperHalfPlane.I] at h12
    have hne : denom γ₁ ((γ₂ • UpperHalfPlane.I : ℍ) : ℂ) * denom γ₂ UpperHalfPlane.I *
        ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (UpperHalfPlane.denom_ne_zero _ _)
        (UpperHalfPlane.denom_ne_zero _ _))
        (pow_ne_zero 2 (ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos))
    exact mul_right_cancel₀ hne (by linear_combination -h12)

/-- Underlying complex value of `etaSqMultiplier γ`. -/
theorem etaSqMultiplier_apply (γ : SL(2, ℤ)) :
    (etaSqMultiplier γ : ℂ) = (Derivative.etaInvMultiplier γ)⁻¹ ^ 2 := by rfl

/-- Transformation law for `η(z)^2` under `SL(2, ℤ)`:
`η(γ • z)^2 = etaSqMultiplier γ * (cz + d) * η(z)^2`. -/
theorem eta_sq_SL_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ModularForm.eta ((γ • z : ℍ) : ℂ) ^ 2 =
      (etaSqMultiplier γ : ℂ) * denom γ z * ModularForm.eta (z : ℂ) ^ 2 :=
  eta_sq_SL_smul_aux γ z

/-- Every value of `etaSqMultiplier` is a `12`-th root of unity. -/
theorem etaSqMultiplier_pow_12 (γ : SL(2, ℤ)) : etaSqMultiplier γ ^ 12 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, etaSqMultiplier_apply, ← pow_mul, inv_pow,
    show 2 * 12 = 24 by rfl, Derivative.etaInvMultiplier_pow_24, inv_one]

/-- Value of `etaSqMultiplier` on `T = !![1, 1; 0, 1]`: `exp(πi / 6)`. -/
theorem etaSqMultiplier_T :
    (etaSqMultiplier ModularGroup.T : ℂ) = Complex.exp (Real.pi * Complex.I / 6) := by
  have hsmul := eta_sq_SL_smul ModularGroup.T UpperHalfPlane.I
  have hTI : ((ModularGroup.T • UpperHalfPlane.I : ℍ) : ℂ) = (1 : ℂ) + (UpperHalfPlane.I : ℂ) := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  have hden : denom ModularGroup.T UpperHalfPlane.I = 1 := by
    change (((ModularGroup.T 1 0 : ℤ) : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) +
      (((ModularGroup.T 1 1 : ℤ) : ℝ) : ℂ) = 1
    simp [ModularGroup.T]
  have hetaT : ModularForm.eta ((1 : ℂ) + (UpperHalfPlane.I : ℂ)) =
      Complex.exp (Real.pi * Complex.I / 12) * ModularForm.eta (UpperHalfPlane.I : ℂ) := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod]
    have hq : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) + (UpperHalfPlane.I : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (UpperHalfPlane.I : ℂ)) := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) + (UpperHalfPlane.I : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (UpperHalfPlane.I : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I := by ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) + (UpperHalfPlane.I : ℂ)) / 24) =
        Complex.exp (Real.pi * Complex.I / 12) *
          Complex.exp (2 * Real.pi * Complex.I * (UpperHalfPlane.I : ℂ) / 24) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hq, hexp, mul_assoc]
  rw [hTI, hden, mul_one, hetaT, mul_pow, ← Complex.exp_nat_mul] at hsmul
  have harg : (2 : ℕ) * ((Real.pi : ℂ) * Complex.I / 12) = (Real.pi : ℂ) * Complex.I / 6 := by
    push_cast; ring
  rw [harg] at hsmul
  exact mul_right_cancel₀ (pow_ne_zero 2 (ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos))
    hsmul.symm

/-- Value of `etaSqMultiplier` on `S = !![0, -1; 1, 0]`: `-i`. -/
theorem etaSqMultiplier_S : (etaSqMultiplier ModularGroup.S : ℂ) = -Complex.I := by
  have hsmul := eta_sq_SL_smul ModularGroup.S UpperHalfPlane.I
  have hSI : ((ModularGroup.S • UpperHalfPlane.I : ℍ) : ℂ) = -1 / (UpperHalfPlane.I : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
  have hden : denom ModularGroup.S UpperHalfPlane.I = (UpperHalfPlane.I : ℂ) := by
    change (((ModularGroup.S 1 0 : ℤ) : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) +
      (((ModularGroup.S 1 1 : ℤ) : ℝ) : ℂ) = (UpperHalfPlane.I : ℂ)
    simp [ModularGroup.S]
  rw [hSI, hden, TauCeti.ModularForm.eta_neg_one_div_sq UpperHalfPlane.I.im_pos] at hsmul
  have hne : (UpperHalfPlane.I : ℂ) * ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero UpperHalfPlane.I.ne_zero
      (pow_ne_zero 2 (ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos))
  exact mul_right_cancel₀ hne (by linear_combination -hsmul)

/-- Value of `etaSqMultiplier` on `-1 ∈ SL(2, ℤ)`: `-1`. -/
theorem etaSqMultiplier_neg_one : (etaSqMultiplier (-1) : ℂ) = -1 := by
  have hS2 : ModularGroup.S ^ 2 = (-1 : SL(2, ℤ)) := by
    rw [sq]
    apply Subtype.ext
    change (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * ModularGroup.S = -1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
  rw [← hS2, map_pow, Units.val_pow_eq_pow_val, etaSqMultiplier_S, neg_sq, Complex.I_sq]

/-! ### Valence sum for nonvanishing modular forms on `Γ₀(N)` -/

private lemma card_SL_quotient_Gamma0 (N : ℕ) :
    Nat.card (𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = (Gamma0 N).index := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
    MonoidHom.range_eq_map (mapGL ℝ), ← Subgroup.relIndex_comap,
    Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
    Subgroup.relIndex_top_right]

/-- Valence-formula cusp sum for a nonvanishing modular form on `Γ₀(N)`:
`∑_{c ∈ R(N)} v_c(f) = k · [SL(2, ℤ) : Γ₀(N)] / 12`. -/
theorem sum_orderAtCuspTranslationOrbit_of_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (hf : ∀ z : ℍ, f z ≠ 0) :
    ∑ c : TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ)),
      (TauCeti.ModularForm.orderAtCuspTranslationOrbit f c : ℚ) =
      (k : ℚ) * ((Gamma0 N).index : ℚ) / 12 := by
  have hf_ne : (⇑f : ℍ → ℂ) ≠ 0 := fun h ↦
    hf UpperHalfPlane.I (congrFun h UpperHalfPlane.I)
  have hval := TauCeti.ModularForm.valence_formula_finiteIndex (Γ := Gamma0 N) f hf_ne
  have hinterior : (∑ᶠ o : MulAction.orbitRel.Quotient ((Gamma0 N).map (mapGL ℝ)) ℍ,
      TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit (Γ := Gamma0 N) f o) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun o ↦ ?_
    induction o using Quotient.inductionOn' with
    | _ p =>
      rw [TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit_mk,
        (TauCeti.orderOfVanishingAt_eq_zero_iff (ModularFormClass.holo f) hf_ne).mpr (hf p)]
      simp
  change (∑ᶠ o : MulAction.orbitRel.Quotient ((Gamma0 N).map (mapGL ℝ)) ℍ,
      TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit (Γ := Gamma0 N) f o) +
      ∑ c : TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ)),
        (TauCeti.ModularForm.orderAtCuspTranslationOrbit f c : ℚ) =
      (k : ℚ) * Nat.card (𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) / 12 at hval
  rw [hinterior, zero_add, card_SL_quotient_Gamma0] at hval
  exact hval

/-- Prime-power specialization of the nonvanishing valence sum (`main.tex` line 256 & lines
801–808, citing Choi Lemma 2.1): for prime `p` and `m : ℕ`,
`∑_{c ∈ R(p^m)} v_c(f)` equals `k / 12` when `m = 0` and `k (p^m + p^(m-1)) / 12` when
`m ≠ 0`. -/
theorem sum_orderAtCuspTranslationOrbit_of_ne_zero_prime_pow {p : ℕ} (hp : p.Prime)
    (m : ℕ) [NeZero (p ^ m)] {k : ℤ}
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) (hf : ∀ z : ℍ, f z ≠ 0) :
    ∑ c : TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
      (TauCeti.ModularForm.orderAtCuspTranslationOrbit f c : ℚ) =
      if m = 0 then (k : ℚ) / 12
      else (k : ℚ) * ((p ^ m : ℕ) + (p ^ (m - 1) : ℕ)) / 12 := by
  rw [sum_orderAtCuspTranslationOrbit_of_ne_zero f hf]
  by_cases hm : m = 0
  · subst hm; simp [CongruenceSubgroup.Gamma0_one_top, Subgroup.index_top]
  · simp only [hm, ↓reduceIte]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [CongruenceSubgroup.Gamma0_prime_power_index p hp m hmpos]
    have hpow : p ^ (m - 1) * (p + 1) = p ^ m + p ^ (m - 1) := by
      rw [mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel hmpos]
    rw [hpow, Nat.cast_add]

/-! ### Weight identification for modular eta quotients -/

/-- A modular form of weight `k` on `Γ₀(N)` that is a nonzero scalar multiple of an eta quotient
`∏_{t ∣ N} η(tz)^{r_t}` satisfies `∑_{t ∣ N} r_t = 2k`. -/
theorem etaQuotient_weight_eq {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hf : ∀ z : ℍ, f z = c₀ * etaQuotient N r z) :
    ∑ t ∈ N.divisors, r t = 2 * k := by
  let M : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hM : M ∈ Gamma0 N :=
    CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr ⟨1, by simp [M]⟩
  have hslash := congrFun (f.slash_action_eq' (mapGL ℝ M) (Subgroup.mem_map_of_mem _ hM))
    UpperHalfPlane.I
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at hslash
  have hden : denom M UpperHalfPlane.I ≠ 0 := UpperHalfPlane.denom_ne_zero M UpperHalfPlane.I
  have hfM : f (M • UpperHalfPlane.I) = denom M UpperHalfPlane.I ^ k * f UpperHalfPlane.I := by
    have hmul := congrArg (denom M UpperHalfPlane.I ^ k * ·) hslash
    have hcancel : denom M UpperHalfPlane.I ^ k *
        (f (M • UpperHalfPlane.I) * denom M UpperHalfPlane.I ^ (-k)) =
        f (M • UpperHalfPlane.I) := by
      rw [← mul_assoc, mul_comm (denom M UpperHalfPlane.I ^ k), mul_assoc, ← zpow_add₀ hden,
        add_neg_cancel, zpow_zero, mul_one]
    change denom M UpperHalfPlane.I ^ k *
        (f (M • UpperHalfPlane.I) * denom M UpperHalfPlane.I ^ (-k)) =
        denom M UpperHalfPlane.I ^ k * f UpperHalfPlane.I at hmul
    rwa [hcancel] at hmul
  rw [hf (M • UpperHalfPlane.I), hf UpperHalfPlane.I] at hfM
  have hetaM : etaQuotient N r (M • UpperHalfPlane.I) =
      denom M UpperHalfPlane.I ^ k * etaQuotient N r UpperHalfPlane.I :=
    mul_left_cancel₀ hc₀ (by linear_combination hfM)
  have h24a : etaQuotient N r (M • UpperHalfPlane.I) ^ 24 =
      denom M UpperHalfPlane.I ^ (24 * k) * etaQuotient N r UpperHalfPlane.I ^ 24 := by
    rw [hetaM, mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k (24 : ℕ)]
    norm_cast
  have hpow_eq : denom M UpperHalfPlane.I ^ (24 * k) =
      denom M UpperHalfPlane.I ^ (12 * ∑ t ∈ N.divisors, r t) :=
    mul_right_cancel₀ (pow_ne_zero 24 (etaQuotient_ne_zero N r UpperHalfPlane.I))
      (h24a.symm.trans (etaQuotient_pow_24_Gamma0 r hM UpperHalfPlane.I))
  have hnorm_eq : ‖denom M UpperHalfPlane.I‖ ^ (24 * k) =
      ‖denom M UpperHalfPlane.I‖ ^ (12 * ∑ t ∈ N.divisors, r t) := by
    simpa only [norm_zpow] using congrArg norm hpow_eq
  have hnorm_gt : 1 < ‖denom M UpperHalfPlane.I‖ := by
    have hval : denom M UpperHalfPlane.I = (N : ℂ) * Complex.I + 1 := by
      change (((M 1 0 : ℤ) : ℝ) : ℂ) * (UpperHalfPlane.I : ℂ) +
        (((M 1 1 : ℤ) : ℝ) : ℂ) = _
      simp [M]
    have hsq : 1 < ‖denom M UpperHalfPlane.I‖ ^ 2 := by
      rw [hval, Complex.sq_norm, Complex.normSq_apply]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.I_re, mul_zero,
        Complex.natCast_im, Complex.I_im, mul_one, sub_self, Complex.one_re, zero_add,
        Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg (denom M UpperHalfPlane.I)]
  have hexp_eq : 24 * k = 12 * ∑ t ∈ N.divisors, r t :=
    (zpow_right_strictMono₀ hnorm_gt).injective hnorm_eq
  omega

/-! ### Arithmetic helpers for `cuspExpMult` and matrix factorization -/

private lemma nat_gcd_sq (a b : ℕ) : Nat.gcd (a ^ 2) (b ^ 2) = Nat.gcd a b ^ 2 := by
  let d := Nat.gcd a b
  rcases eq_or_ne d 0 with hd0 | hd0
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hd0
    simp
  have hcop : Nat.Coprime (a / d) (b / d) := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hd0)
  have ha2 : a ^ 2 = d ^ 2 * (a / d) ^ 2 := by
    rw [← mul_pow, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  have hb2 : b ^ 2 = d ^ 2 * (b / d) ^ 2 := by
    rw [← mul_pow, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  rw [ha2, hb2, Nat.gcd_mul_left, (hcop.pow 2 2).gcd_eq_one, mul_one]

private lemma cuspExpMult_dvd_aux {t N : ℕ} (ht : t ∣ N) (c : ℤ) :
    t * Nat.gcd (c.natAbs ^ 2) N ∣ Int.gcd c t ^ 2 * N := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [zero_dvd_iff.mp ht]
  obtain ⟨q, rfl⟩ := ht
  have hgcd_sq : Int.gcd c t ^ 2 = Nat.gcd (c.natAbs ^ 2) (t ^ 2) :=
    (nat_gcd_sq c.natAbs t).symm
  have hdvd : Nat.gcd (c.natAbs ^ 2) (t * q) ∣ Int.gcd c t ^ 2 * q := by
    rw [hgcd_sq, ← Nat.gcd_mul_right]
    refine Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)) ?_
    rw [show t ^ 2 * q = t * (t * q) by ring]
    exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)
  simpa [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_dvd_mul_left t hdvd

private lemma cuspExpMult_cast_rat {t N : ℕ} (hN : N ≠ 0) (ht : t ∣ N) (c : ℤ) :
    (cuspExpMult t c N : ℚ) =
      (Int.gcd c t : ℚ) ^ 2 * (N : ℚ) /
        ((t : ℚ) * (Nat.gcd (c.natAbs ^ 2) N : ℚ)) := by
  have ht0 : t ≠ 0 := ne_zero_of_dvd_ne_zero hN ht
  have hden0 : (t : ℚ) * (Nat.gcd (c.natAbs ^ 2) N : ℚ) ≠ 0 := by
    have hg : 0 < Nat.gcd (c.natAbs ^ 2) N := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hN)
    positivity
  rw [cuspExpMult_def, Nat.cast_div (cuspExpMult_dvd_aux ht c) (by exact_mod_cast hden0)]
  push_cast
  rfl

/-- At `c = 0` (the cusp `∞`), `cuspExpMult t 0 N = t` for every divisor `t ∣ N` (`N ≠ 0`). -/
theorem cuspExpMult_zero_of_dvd {t N : ℕ} (hN : N ≠ 0) (ht : t ∣ N) :
    cuspExpMult t 0 N = t := by
  have ht0 : 0 < t := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hN ht)
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  rw [cuspExpMult_def]
  simp only [Int.gcd_zero_left, Int.natAbs_natCast, Int.natAbs_zero, zero_pow two_ne_zero,
    Nat.gcd_zero_left]
  rw [sq, mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos ht0 hN0)]

/-- At `c = 1` (the cusp `0`), `cuspExpMult t 1 N = N / t`. -/
theorem cuspExpMult_one (t N : ℕ) :
    cuspExpMult t 1 N = N / t := by
  rw [cuspExpMult_def]; simp

private lemma nat_gcd_pow_eq (p a b : ℕ) : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle, Nat.gcd_eq_left (Nat.pow_dvd_pow p hle)]
  · rw [min_eq_right hle, Nat.gcd_eq_right (Nat.pow_dvd_pow p hle)]

/-- Prime-power specialization of `cuspExpMult` at `t = p^j`, `c = p^i`, `N = p^m` (`j ≤ m`). -/
theorem cuspExpMult_prime_pow_min {p : ℕ} (hp : p.Prime) {m i j : ℕ} (hjm : j ≤ m) :
    cuspExpMult (p ^ j) (p ^ i : ℤ) (p ^ m) =
      p ^ (2 * min i j + m - j - min (2 * i) m) := by
  rw [cuspExpMult_def]
  have h1 : Int.gcd (p ^ i : ℤ) ((p ^ j : ℕ) : ℤ) = p ^ min i j := by
    have hnat : (p ^ i : ℤ).natAbs = p ^ i := by rw [← Int.natCast_pow, Int.natAbs_natCast]
    change Nat.gcd (p ^ i : ℤ).natAbs (p ^ j) = _
    rw [hnat, nat_gcd_pow_eq]
  have h2 : Nat.gcd ((p ^ i : ℤ).natAbs ^ 2) (p ^ m) = p ^ min (2 * i) m := by
    have hnat : (p ^ i : ℤ).natAbs ^ 2 = p ^ (2 * i) := by
      rw [← Int.natCast_pow, Int.natAbs_natCast, ← pow_mul, mul_comm]
    rw [hnat, nat_gcd_pow_eq]
  rw [h1, h2, ← pow_mul, mul_comm (min i j) 2, ← pow_add, ← pow_add]
  have hle : j + min (2 * i) m ≤ 2 * min i j + m := by omega
  rw [Nat.pow_div hle hp.pos, Nat.sub_add_eq]

private lemma exists_SL2Z_factor_scaleUHP_smul (M : SL(2, ℤ)) {t : ℕ} (ht : 0 < t) :
    ∃ (A : SL(2, ℤ)) (w : ℍ → ℍ),
      (∀ z : ℍ, scaleUHP t ht (M • z) = A • w z) ∧
      (∀ z : ℍ, denom A (w z) = ((Int.gcd (M 1 0) t : ℂ) / (t : ℂ)) * denom M z) ∧
      (∀ z : ℍ, (w z).im = ((Int.gcd (M 1 0) t : ℝ) ^ 2 / (t : ℝ)) * z.im) := by
  let a : ℤ := M 0 0; let b : ℤ := M 0 1; let c : ℤ := M 1 0; let d : ℤ := M 1 1
  have hdet : a * d - b * c = 1 := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M
  let g : ℕ := Int.gcd c t
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right c (by exact_mod_cast ht.ne')
  have hg_dvd_t : g ∣ t := Int.ofNat_dvd.mp (Int.gcd_dvd_right c (t : ℤ))
  let c' : ℤ := c / (g : ℤ); let t' : ℕ := t / g
  have hc : (g : ℤ) * c' = c := Int.mul_ediv_cancel' (Int.gcd_dvd_left c (t : ℤ))
  have ht'_nat : g * t' = t := Nat.mul_div_cancel' hg_dvd_t
  have ht'_int : (g : ℤ) * (t' : ℤ) = (t : ℤ) := by exact_mod_cast ht'_nat
  have ht'_pos : 0 < t' := Nat.div_pos (Nat.le_of_dvd ht hg_dvd_t) hg_pos
  have hcop_a : IsCoprime a c' := ⟨d, -(b * (g : ℤ)), by linear_combination hdet - b * hc⟩
  have hcop_t' : IsCoprime (t' : ℤ) c' := by
    have hbez : (g : ℤ) = c * Int.gcdA c (t : ℤ) + (t : ℤ) * Int.gcdB c (t : ℤ) :=
      Int.gcd_eq_gcd_ab c (t : ℤ)
    have hmul : (g : ℤ) * (Int.gcdB c (t : ℤ) * (t' : ℤ) + Int.gcdA c (t : ℤ) * c') =
        (g : ℤ) * 1 := by
      linear_combination -hbez + Int.gcdA c (t : ℤ) * hc + Int.gcdB c (t : ℤ) * ht'_int
    exact ⟨Int.gcdB c (t : ℤ), Int.gcdA c (t : ℤ),
      mul_left_cancel₀ (by exact_mod_cast hg_pos.ne') hmul⟩
  obtain ⟨u, v', huv'⟩ := hcop_t'.mul_left hcop_a
  let v : ℤ := -v'
  have huv : (t' : ℤ) * a * u - v * c' = 1 := by dsimp only [v]; linear_combination huv'
  let A : SL(2, ℤ) := ⟨!![(t' : ℤ) * a, v; c', u], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact huv⟩
  let β : ℤ := u * (t : ℤ) * b - v * d
  have him_eq : ∀ z : ℍ,
      (((g : ℂ) * (z : ℂ) + (β : ℂ)) / (t' : ℂ)).im = ((g : ℝ) / (t' : ℝ)) * z.im := fun z ↦ by
    rw [show (t' : ℂ) = ((t' : ℝ) : ℂ) from rfl, Complex.div_ofReal_im]
    simp [Complex.add_im, Complex.mul_im, div_mul_eq_mul_div]
  let w : ℍ → ℍ := fun z ↦ ⟨((g : ℂ) * (z : ℂ) + (β : ℂ)) / (t' : ℂ), by
    rw [him_eq z]
    have : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have : (0 : ℝ) < (t' : ℝ) := by exact_mod_cast ht'_pos
    exact mul_pos (div_pos ‹_› ‹_›) z.im_pos⟩
  have hlin_den : c' * β + u * (t' : ℤ) = d := by
    dsimp only [β]
    linear_combination u * b * c' * ht'_int.symm + u * b * (t' : ℤ) * hc -
      u * (t' : ℤ) * hdet + d * huv
  have hlin_num : (t' : ℤ) * a * β + v * (t' : ℤ) = (t : ℤ) * b := by
    dsimp only [β]
    linear_combination (t : ℤ) * b * huv + v * b * (t' : ℤ) * hc +
      v * b * c' * ht'_int.symm - v * (t' : ℤ) * hdet
  have ht'_ne : (t' : ℂ) ≠ 0 := by exact_mod_cast ht'_pos.ne'
  have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hgt : (g : ℂ) * (t' : ℂ) = (t : ℂ) := by exact_mod_cast ht'_nat
  have hden_eq : ∀ z : ℍ, denom A (w z) = ((g : ℂ) / (t : ℂ)) * denom M z := fun z ↦ by
    have hA : denom A (w z) = (c' : ℂ) * (w z : ℂ) + (u : ℂ) := by
      change (((A 1 0 : ℤ) : ℝ) : ℂ) * (w z : ℂ) + (((A 1 1 : ℤ) : ℝ) : ℂ) = _; simp [A]
    have hM : denom M z = (c : ℂ) * (z : ℂ) + (d : ℂ) := by
      change (((M 1 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((M 1 1 : ℤ) : ℝ) : ℂ) = _; simp [c, d]
    have hcC : (g : ℂ) * (c' : ℂ) = (c : ℂ) := by exact_mod_cast hc
    have hldC : (c' : ℂ) * (β : ℂ) + (u : ℂ) * (t' : ℂ) = (d : ℂ) := by exact_mod_cast hlin_den
    rw [hA, hM]
    change (c' : ℂ) * (((g : ℂ) * (z : ℂ) + (β : ℂ)) / (t' : ℂ)) + (u : ℂ) = _
    rw [← hgt, ← hcC, ← hldC]
    field_simp [ht'_ne, hgC]
    ring
  refine ⟨A, w, fun z ↦ ?_, hden_eq, fun z ↦ ?_⟩
  · apply UpperHalfPlane.ext
    rw [coe_scaleUHP]
    have hMz : ((M • z : ℍ) : ℂ) = ((a : ℂ) * (z : ℂ) + (b : ℂ)) / denom M z := by
      change ((mapGL ℝ M • z : ℍ) : ℂ) = _
      rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
      congr 1
    have hAw : ((A • w z : ℍ) : ℂ) =
        (((t' : ℂ) * (a : ℂ)) * (w z : ℂ) + (v : ℂ)) / denom A (w z) := by
      change ((mapGL ℝ A • w z : ℍ) : ℂ) = _
      rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
      congr 1
      change (((A 0 0 : ℤ) : ℝ) : ℂ) * (w z : ℂ) + (((A 0 1 : ℤ) : ℝ) : ℂ) = _; simp [A]
    rw [hMz, hAw, hden_eq z]
    have hdenM : denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
    have hlnC : (t' : ℂ) * (a : ℂ) * (β : ℂ) + (v : ℂ) * (t' : ℂ) = (t : ℂ) * (b : ℂ) := by
      exact_mod_cast hlin_num
    change (t : ℂ) * (((a : ℂ) * (z : ℂ) + (b : ℂ)) / denom M z) =
      ((t' : ℂ) * (a : ℂ) * (((g : ℂ) * (z : ℂ) + (β : ℂ)) / (t' : ℂ)) + (v : ℂ)) /
        ((g : ℂ) / (t : ℂ) * denom M z)
    have hnum_rw : (t : ℂ) * ((a : ℂ) * (z : ℂ) + (b : ℂ)) =
        (g : ℂ) * (t' : ℂ) * (a : ℂ) * (z : ℂ) +
          ((t' : ℂ) * (a : ℂ) * (β : ℂ) + (v : ℂ) * (t' : ℂ)) := by
      rw [hlnC, hgt]; ring
    rw [← mul_div_assoc, hnum_rw, ← hgt]
    field_simp [hdenM, ht'_ne, hgC]; ring
  · change (((g : ℂ) * (z : ℂ) + (β : ℂ)) / (t' : ℂ)).im = _
    rw [him_eq z]
    have hgtR : (g : ℝ) * (t' : ℝ) = (t : ℝ) := by exact_mod_cast ht'_nat
    have ht'R : (t' : ℝ) ≠ 0 := by exact_mod_cast ht'_pos.ne'
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hfrac : (g : ℝ) / (t' : ℝ) = (Int.gcd (M 1 0) t : ℝ) ^ 2 / (t : ℝ) := by
      change (g : ℝ) / (t' : ℝ) = (g : ℝ) ^ 2 / (t : ℝ)
      rw [← hgtR]; field_simp [ht'R, hgR]
    rw [hfrac]

/-! ### Ligozat's cusp-order formula for modular eta quotients -/

private lemma discriminant_SL_smul (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) = denom A z ^ 12 * ModularForm.discriminant z := by
  have hslash := congrFun (CuspForm.discriminant.slash_action_eq' (mapGL ℝ A)
    (Set.mem_range_self _)) z
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at hslash
  change ModularForm.discriminant (A • z) * denom A z ^ (-12 : ℤ) =
    ModularForm.discriminant z at hslash
  have hden : denom A z ≠ 0 := UpperHalfPlane.denom_ne_zero A z
  have hmul := congrArg (denom A z ^ 12 * ·) hslash
  have hcancel : denom A z ^ 12 * (ModularForm.discriminant (A • z) * denom A z ^ (-12 : ℤ)) =
      ModularForm.discriminant (A • z) := by
    rw [_root_.zpow_neg, zpow_ofNat]; field_simp [hden]
  rwa [hcancel] at hmul

private lemma zpow_finset_sum_aux {ι : Type*} {a : ℂ} (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

private lemma real_exp_int_mul (x : ℝ) (n : ℤ) : Real.exp ((n : ℝ) * x) = Real.exp x ^ n :=
  Complex.ofReal_injective (by simp [Complex.exp_int_mul])

private lemma isTheta_const_one_of_tendsto_ne_zero {f : ℍ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : Tendsto f atImInfty (𝓝 c)) :
    f =Θ[atImInfty] fun _ : ℍ ↦ (1 : ℝ) := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hball := hf.norm.eventually (Metric.ball_mem_nhds ‖c‖ (half_pos hpos))
  refine ⟨Asymptotics.IsBigO.of_bound (2 * ‖c‖) ?_, Asymptotics.IsBigO.of_bound (2 / ‖c‖) ?_⟩
  · filter_upwards [hball] with z hz
    rw [Real.dist_eq, abs_lt] at hz
    simp only [Real.norm_eq_abs, abs_one, mul_one]; linarith
  · filter_upwards [hball] with z hz
    rw [Real.dist_eq, abs_lt] at hz
    simp only [Real.norm_eq_abs, abs_one]
    have h1 : (2 / ‖c‖) * (‖c‖ / 2) = 1 := by field_simp [hpos.ne']
    have h2 : (2 / ‖c‖) * (‖c‖ / 2) ≤ (2 / ‖c‖) * ‖f z‖ :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- **Ligozat's cusp-order formula** (integer form): for a modular form `f` of weight `k` on
`Γ₀(N)` equal to `c₀ * ∏_{t ∣ N} η(tz)^{r_t}` (`c₀ ≠ 0`) and any `M ∈ SL(2, ℤ)`,
`24 · ord_{M • ∞}(f) = ∑_{t ∣ N} cuspExpMult(t, M₁₀, N) · r_t`. -/
theorem etaQuotient_orderAtCuspTranslationOrbit {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hf : ∀ z : ℍ, f z = c₀ * etaQuotient N r z) (M : SL(2, ℤ)) :
    24 * TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M) =
      ∑ t ∈ N.divisors, (cuspExpMult t (M 1 0) N : ℤ) * r t := by
  let q : 𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ :=
    QuotientGroup.mk ((mapGL ℝ).rangeRestrict M⁻¹)
  let g : ℍ → ℂ := SlashInvariantForm.quotientFunc f q
  let wN : ℕ := N / Nat.gcd N ((M 1 0).natAbs ^ 2)
  have hper_eq : Function.minimalPeriod (TauCeti.ModularForm.TSL • ·) q = wN := by
    have hw := TauCeti.ModularForm.cuspTranslationOrbitWidth_Gamma0 N M⁻¹
    rw [TauCeti.ModularForm.cuspTranslationOrbitWidth_mk] at hw
    have hc_inv : (M⁻¹ 1 0).natAbs = (M 1 0).natAbs := by simp
    simpa only [q, wN, hc_inv] using hw
  have hw_pos : 0 < wN :=
    Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))
  have hwR : (0 : ℝ) < (wN : ℝ) := by exact_mod_cast hw_pos
  have hg_per : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) (wN : ℝ) := by
    simpa only [hper_eq] using TauCeti.ModularForm.periodic_quotientFunc f q
  have hg_hol : MDiff g := TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc f q
  have hg_bdd : IsBoundedAtImInfty g :=
    TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc f q
  have hf_ne : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦
    mul_ne_zero hc₀ (etaQuotient_ne_zero N r UpperHalfPlane.I)
      (by rw [← hf UpperHalfPlane.I]; exact congrFun h0 UpperHalfPlane.I)
  have hg_ne : g ≠ 0 := (TauCeti.SlashInvariantForm.quotientFunc_eq_zero_iff q).not.mpr hf_ne
  have hg_apply : ∀ z : ℍ, g z = f (M • z) * denom M z ^ (-k) := fun z ↦ by
    dsimp only [g, q]
    rw [SlashInvariantForm.quotientFunc_mk, MonoidHom.coe_rangeRestrict, map_inv, inv_inv,
      ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply]
  have hord_eq : TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M) =
      ((analyticOrderNatAt (UpperHalfPlane.cuspFunction (wN : ℝ) g) 0 : ℕ) : ℤ) := by
    rw [gamma0CuspOfSL2Z_def, TauCeti.ModularForm.orderAtCuspTranslationOrbit_mk, hper_eq,
      TauCeti.qExpansionOrderAtCusp_eq_analyticOrderAt
        (UpperHalfPlane.analyticAt_cuspFunction_zero hwR hg_per hg_hol hg_bdd),
      analyticOrderNatAt]
  set v : ℕ := analyticOrderNatAt (UpperHalfPlane.cuspFunction (wN : ℝ) g) 0
  have htheta_g : g =Θ[atImInfty]
      fun τ ↦ Real.exp (-(2 * Real.pi * τ.im * ((v : ℝ) / (wN : ℝ)))) := by
    simpa only [mul_div_assoc] using
      UpperHalfPlane.isTheta_analyticOrderAt hwR hg_per hg_hol hg_bdd hg_ne
  have htheta_g24_lhs : (fun τ ↦ g τ ^ 24) =Θ[atImInfty]
      fun τ ↦ Real.exp (-(2 * Real.pi * τ.im * (24 * (v : ℝ) / (wN : ℝ)))) := by
    have heq : (fun τ : ℍ ↦ Real.exp (-(2 * Real.pi * τ.im * ((v : ℝ) / (wN : ℝ)))) ^ 24) =
        fun τ ↦ Real.exp (-(2 * Real.pi * τ.im * (24 * (v : ℝ) / (wN : ℝ)))) := funext fun τ ↦ by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simpa only [heq] using htheta_g.pow 24
  have horder_lhs : UpperHalfPlane.orderAtInfty (fun τ ↦ g τ ^ 24) =
      ((24 * (v : ℝ) / (wN : ℝ) : ℝ) : EReal) :=
    UpperHalfPlane.orderAtInfty_eq_of_isTheta htheta_g24_lhs
  have hwt : ∑ t ∈ N.divisors, r t = 2 * k := etaQuotient_weight_eq f hc₀ hf
  have hfac : ∀ (t : ℕ) (ht : t ∈ N.divisors), ∃ (A : SL(2, ℤ)) (w : ℍ → ℍ),
      (∀ z : ℍ, scaleUHP t (Nat.pos_of_mem_divisors ht) (M • z) = A • w z) ∧
      (∀ z : ℍ, denom A (w z) = ((Int.gcd (M 1 0) t : ℂ) / (t : ℂ)) * denom M z) ∧
      (∀ z : ℍ, (w z).im = ((Int.gcd (M 1 0) t : ℝ) ^ 2 / (t : ℝ)) * z.im) :=
    fun t ht ↦ exists_SL2Z_factor_scaleUHP_smul M (Nat.pos_of_mem_divisors ht)
  choose A w hAw hAden hAim using hfac
  let Cprod : ℂ := c₀ ^ 24 * ∏ t ∈ N.divisors,
    ((((Int.gcd (M 1 0) t : ℂ) / (t : ℂ)) ^ 12) ^ r t)
  have hCprod_ne : Cprod ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 24 hc₀) (Finset.prod_ne_zero_iff.mpr fun t ht ↦ ?_)
    have htpos : 0 < t := Nat.pos_of_mem_divisors ht
    have hgpos : 0 < Int.gcd (M 1 0) t :=
      Int.gcd_pos_of_ne_zero_right (M 1 0) (by exact_mod_cast htpos.ne')
    exact zpow_ne_zero _ (pow_ne_zero 12 (div_ne_zero (by exact_mod_cast hgpos.ne')
      (by exact_mod_cast htpos.ne')))
  let P_all : ℍ → ℂ := fun τ ↦ Cprod * ∏ t ∈ N.divisors.attach,
    (∏' n : ℕ, (1 - ModularForm.eta_q n (w t.1 t.2 τ)) ^ 24) ^ r t.1
  let L : ℤ := ∑ t ∈ N.divisors, (cuspExpMult t (M 1 0) N : ℤ) * r t
  have hg24_eq : (fun τ ↦ g τ ^ 24) = fun τ ↦
      P_all τ * ∏ t ∈ N.divisors.attach, Function.Periodic.qParam 1 (w t.1 t.2 τ) ^ r t.1 := by
    ext τ
    rw [hg_apply τ, hf (M • τ), mul_pow, mul_pow, etaQuotient_def, ← Finset.prod_pow]
    have hden_pow : (denom M τ ^ (-k)) ^ (24 : ℕ) =
        denom M τ ^ (-(12 * ∑ t ∈ N.divisors, r t)) := by
      rw [← zpow_natCast, ← _root_.zpow_mul, hwt]; congr 1; ring
    have hprod_Δ : (∏ t ∈ N.divisors, (ModularForm.eta ((t : ℂ) * ((M • τ : ℍ) : ℂ)) ^ r t) ^ 24) =
        (∏ t ∈ N.divisors, (((Int.gcd (M 1 0) t : ℂ) / (t : ℂ)) ^ 12) ^ r t) *
        denom M τ ^ (12 * ∑ t ∈ N.divisors, r t) *
        ∏ t ∈ N.divisors.attach, ModularForm.discriminant (w t.1 t.2 τ) ^ r t.1 := by
      rw [Finset.mul_sum, zpow_finset_sum_aux (UpperHalfPlane.denom_ne_zero M τ),
        ← Finset.prod_mul_distrib, ← Finset.prod_attach N.divisors, ← Finset.prod_attach N.divisors,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have htpos : 0 < t.1 := Nat.pos_of_mem_divisors t.2
      have hswap : ∀ zc : ℂ, (ModularForm.eta zc ^ r t.1) ^ (24 : ℕ) =
          (ModularForm.eta zc ^ (24 : ℕ)) ^ r t.1 := fun zc ↦ by
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]
      rw [hswap, ← coe_scaleUHP t.1 htpos (M • τ), eta_pow_24_eq_discriminant,
        hAw t.1 t.2 τ, discriminant_SL_smul, hAden t.1 t.2 τ, mul_pow, mul_zpow, mul_zpow,
        ← zpow_natCast (denom M τ), ← _root_.zpow_mul]
      norm_cast
    have hden_cancel : denom M τ ^ (12 * ∑ t ∈ N.divisors, r t) *
        denom M τ ^ (-(12 * ∑ t ∈ N.divisors, r t)) = 1 := by
      rw [← zpow_add₀ (UpperHalfPlane.denom_ne_zero M τ), add_neg_cancel, zpow_zero]
    have hsplit : ∏ t ∈ N.divisors.attach, ModularForm.discriminant (w t.1 t.2 τ) ^ r t.1 =
        (∏ t ∈ N.divisors.attach, Function.Periodic.qParam 1 (w t.1 t.2 τ) ^ r t.1) *
        (∏ t ∈ N.divisors.attach,
          (∏' n : ℕ, (1 - ModularForm.eta_q n (w t.1 t.2 τ)) ^ 24) ^ r t.1) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [ModularForm.discriminant_eq_q_prod, mul_zpow]
    rw [hden_pow, hprod_Δ, hsplit]
    dsimp only [P_all, Cprod]
    linear_combination (c₀ ^ 24 *
      (∏ t ∈ N.divisors, (((Int.gcd (M 1 0) t : ℂ) / (t : ℂ)) ^ 12) ^ r t) *
      (∏ t ∈ N.divisors.attach, Function.Periodic.qParam 1 (w t.1 t.2 τ) ^ r t.1) *
      (∏ t ∈ N.divisors.attach,
        (∏' n : ℕ, (1 - ModularForm.eta_q n (w t.1 t.2 τ)) ^ 24) ^ r t.1)) * hden_cancel
  have hP_tendsto : Tendsto P_all atImInfty (𝓝 Cprod) := by
    have hprod_one : Tendsto (fun τ : ℍ ↦ ∏ t ∈ N.divisors.attach,
        (∏' n : ℕ, (1 - ModularForm.eta_q n (w t.1 t.2 τ)) ^ 24) ^ r t.1) atImInfty (𝓝 1) := by
      have hfactor : ∀ t ∈ N.divisors.attach, Tendsto (fun τ : ℍ ↦
          (∏' n : ℕ, (1 - ModularForm.eta_q n (w t.1 t.2 τ)) ^ 24) ^ r t.1) atImInfty (𝓝 1) := by
        intro t _
        have htpos : 0 < t.1 := Nat.pos_of_mem_divisors t.2
        have hgpos : 0 < Int.gcd (M 1 0) t.1 :=
          Int.gcd_pos_of_ne_zero_right (M 1 0) (by exact_mod_cast htpos.ne')
        have hw_tend : Tendsto (w t.1 t.2) atImInfty atImInfty := by
          rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
          rw [show (UpperHalfPlane.im ∘ w t.1 t.2) =
              fun τ : ℍ ↦ ((Int.gcd (M 1 0) t.1 : ℝ) ^ 2 / (t.1 : ℝ)) * τ.im from
            funext (hAim t.1 t.2)]
          exact (Filter.tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop
            (by positivity)
        have htprod : Tendsto (fun τ : ℍ ↦
            ∏' n : ℕ, (1 - ModularForm.eta_q n (w t.1 t.2 τ)) ^ 24) atImInfty (𝓝 1) :=
          ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp hw_tend
        have hzpow := htprod.zpow₀ (r t.1) (Or.inl one_ne_zero)
        rwa [_root_.one_zpow] at hzpow
      simpa only [Finset.prod_const_one] using tendsto_finsetProd N.divisors.attach hfactor
    simpa only [mul_one] using hprod_one.const_mul Cprod
  have hnorm_q : (fun τ : ℍ ↦
      ‖∏ t ∈ N.divisors.attach, Function.Periodic.qParam 1 (w t.1 t.2 τ) ^ r t.1‖) =
      fun τ ↦ Real.exp (-(2 * Real.pi * τ.im * ((L : ℝ) / (wN : ℝ)))) := by
    ext τ
    rw [norm_prod]
    have hw_cast : (wN : ℝ) = (N : ℝ) / (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℝ) := by
      dsimp only [wN]; rw [Nat.gcd_comm]
      exact Nat.cast_div (Nat.gcd_dvd_right _ _)
        (by exact_mod_cast (Nat.gcd_pos_of_pos_right _ (NeZero.pos N)).ne')
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hg0 : (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_right _ (NeZero.pos N)).ne'
    have hterm : ∀ t ∈ N.divisors.attach,
        ‖Function.Periodic.qParam 1 (w t.1 t.2 τ) ^ r t.1‖ =
          Real.exp (-(2 * Real.pi * τ.im *
            (((cuspExpMult t.1 (M 1 0) N : ℝ) * (r t.1 : ℝ)) / (wN : ℝ)))) := fun t _ ↦ by
      rw [norm_zpow, Function.Periodic.norm_qParam, div_one, ← real_exp_int_mul,
        UpperHalfPlane.coe_im, hAim t.1 t.2 τ]
      congr 1
      have ht0 : (t.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors t.2).ne'
      have hcastR : (cuspExpMult t.1 (M 1 0) N : ℝ) =
          (Int.gcd (M 1 0) t.1 : ℝ) ^ 2 * (N : ℝ) /
            ((t.1 : ℝ) * (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℝ)) := by
        rw [cuspExpMult_def,
          Nat.cast_div (cuspExpMult_dvd_aux (Nat.dvd_of_mem_divisors t.2) (M 1 0))
            (by exact_mod_cast mul_ne_zero ht0 hg0)]
        push_cast; rfl
      rw [hcastR, hw_cast]; field_simp [hN0, ht0, hg0]
    rw [Finset.prod_congr rfl hterm, ← Real.exp_sum, Finset.sum_neg_distrib]
    congr 1
    rw [← Finset.mul_sum, ← Finset.sum_div]
    congr 2
    rw [Finset.sum_attach (f := fun t ↦ (cuspExpMult t (M 1 0) N : ℝ) * (r t : ℝ))]
    dsimp only [L]; push_cast; rfl
  have htheta_g24_rhs : (fun τ ↦ g τ ^ 24) =Θ[atImInfty]
      fun τ ↦ Real.exp (-(2 * Real.pi * τ.im * ((L : ℝ) / (wN : ℝ)))) := by
    have hPθ := isTheta_const_one_of_tendsto_ne_zero hCprod_ne hP_tendsto
    have hqθ : (fun τ : ℍ ↦
        ∏ t ∈ N.divisors.attach, Function.Periodic.qParam 1 (w t.1 t.2 τ) ^ r t.1) =Θ[atImInfty]
        fun τ ↦ Real.exp (-(2 * Real.pi * τ.im * ((L : ℝ) / (wN : ℝ)))) :=
      Asymptotics.isTheta_norm_left.mp (hnorm_q ▸ Asymptotics.isTheta_refl _ _)
    rw [hg24_eq]
    simpa only [one_mul] using hPθ.mul hqθ
  have horder_rhs : UpperHalfPlane.orderAtInfty (fun τ ↦ g τ ^ 24) =
      (((L : ℝ) / (wN : ℝ) : ℝ) : EReal) :=
    UpperHalfPlane.orderAtInfty_eq_of_isTheta htheta_g24_rhs
  have heq_mul : (24 * (v : ℝ)) = (L : ℝ) :=
    (div_left_inj₀ hwR.ne').mp (EReal.coe_injective (horder_lhs.symm.trans horder_rhs))
  rw [hord_eq]
  exact_mod_cast heq_mul

/-- **Ligozat's cusp-order formula** (rational form):
`ord_{M • ∞}(f) = N / (24 · gcd(M₁₀², N)) · ∑_{t ∣ N} (gcd(M₁₀, t)² / t) · r_t`. -/
theorem etaQuotient_orderAtCuspTranslationOrbit_rat {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hf : ∀ z : ℍ, f z = c₀ * etaQuotient N r z) (M : SL(2, ℤ)) :
    (TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M) : ℚ) =
      (N : ℚ) / (24 * (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℚ)) *
        ∑ t ∈ N.divisors, ((Int.gcd (M 1 0) t : ℚ) ^ 2 / (t : ℚ)) * (r t : ℚ) := by
  have h24q : (24 : ℚ) *
      (TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M) : ℚ) =
      ∑ t ∈ N.divisors, (cuspExpMult t (M 1 0) N : ℚ) * (r t : ℚ) := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast] using
      congrArg (Int.cast (R := ℚ)) (etaQuotient_orderAtCuspTranslationOrbit f hc₀ hf M)
  have hsum : ∑ t ∈ N.divisors, (cuspExpMult t (M 1 0) N : ℚ) * (r t : ℚ) =
      (N : ℚ) / (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℚ) *
        ∑ t ∈ N.divisors, ((Int.gcd (M 1 0) t : ℚ) ^ 2 / (t : ℚ)) * (r t : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [cuspExpMult_cast_rat (NeZero.ne N) (Nat.dvd_of_mem_divisors ht) (M 1 0)]; ring
  rw [hsum] at h24q
  have hg0 : (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right _ (NeZero.pos N)).ne'
  have hdiv : (TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M) : ℚ) =
      ((N : ℚ) / (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℚ) *
        ∑ t ∈ N.divisors, ((Int.gcd (M 1 0) t : ℚ) ^ 2 / (t : ℚ)) * (r t : ℚ)) / 24 := by
    linarith
  rw [hdiv]; field_simp [hg0]

/-- At the cusp `∞` (`M = 1`), `24 · ord_∞(f) = ∑_{t ∣ N} t · r_t = etaQOrder24 N r`. -/
theorem etaQuotient_orderAtCuspTranslationOrbit_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hf : ∀ z : ℍ, f z = c₀ * etaQuotient N r z) :
    24 * TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N 1) =
      etaQOrder24 N r := by
  rw [etaQuotient_orderAtCuspTranslationOrbit f hc₀ hf 1, etaQOrder24_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [show ((1 : SL(2, ℤ)) 1 0 : ℤ) = 0 by simp,
    cuspExpMult_zero_of_dvd (NeZero.ne N) (Nat.dvd_of_mem_divisors ht)]

/-- A modular eta quotient on `Γ₀(N)` satisfies Newman's divisibility `24 ∣ ∑_{t ∣ N} t r_t`. -/
theorem etaQuotient_dvd_twentyFour_etaQOrder24 {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hf : ∀ z : ℍ, f z = c₀ * etaQuotient N r z) :
    (24 : ℤ) ∣ etaQOrder24 N r :=
  ⟨_, (etaQuotient_orderAtCuspTranslationOrbit_one f hc₀ hf).symm⟩

/-- At the cusp `0` (`M = S`), `24 · ord_0(f) = ∑_{t ∣ N} (N / t) · r_t`. -/
theorem etaQuotient_orderAtCuspTranslationOrbit_S {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hf : ∀ z : ℍ, f z = c₀ * etaQuotient N r z) :
    24 * TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N ModularGroup.S) =
      ∑ t ∈ N.divisors, ((N / t : ℕ) : ℤ) * r t := by
  rw [etaQuotient_orderAtCuspTranslationOrbit f hc₀ hf ModularGroup.S]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show (ModularGroup.S 1 0 : ℤ) = 1 by simp [ModularGroup.S], cuspExpMult_one t N]

/-- A modular eta quotient on `Γ₀(N)` satisfies Newman's dual divisibility
`24 ∣ ∑_{t ∣ N} (N / t) r_t`. -/
theorem etaQuotient_dvd_twentyFour_dualOrder24 {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hf : ∀ z : ℍ, f z = c₀ * etaQuotient N r z) :
    (24 : ℤ) ∣ ∑ t ∈ N.divisors, ((N / t : ℕ) : ℤ) * r t :=
  ⟨_, (etaQuotient_orderAtCuspTranslationOrbit_S f hc₀ hf).symm⟩

/-- Explicit Ligozat cusp-order formula at prime-power level `N = p^m` and cusp denominator
`M 1 0 = p^i`:
`24 · ord_{M • ∞}(f) = ∑_{j = 0}^m p^(2 min(i, j) + m - j - min(2i, m)) · r(p^j)`. -/
theorem etaQuotient_orderAtCuspTranslationOrbit_prime_pow {p : ℕ} (hp : p.Prime)
    {m i : ℕ} {k : ℤ}
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    {r : ℕ → ℤ} (hf : ∀ z : ℍ, f z = c₀ * etaQuotient (p ^ m) r z)
    {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ)) :
    24 * TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M) =
      ∑ j ∈ Finset.range (m + 1),
        (p ^ (2 * min i j + m - j - min (2 * i) m) : ℤ) * r (p ^ j) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [etaQuotient_orderAtCuspTranslationOrbit f hc₀ hf M, hM, Nat.divisors_prime_pow hp,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [cuspExpMult_prime_pow_min hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  push_cast; rfl

end Papers.arxiv_2306_10218
