module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2306_08493.Characters

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Polynomial Gauss Sums and Residue Additive Characters over $\mathbb{F}_q[T]$

Top-residue additive characters `resAddChar` and `resAddCharQuot` modulo monic polynomials $R$,
subspace orthogonality, primitive polynomial Gauss sums `polyGaussSum`, multiplicative separability,
and the Gauss-sum modulus identity $|G(\psi_0, \chi)|^2 = |R|$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08493.resAddChar`, `Papers.arxiv_2306_08493.resAddCharQuot`,
  `Papers.arxiv_2306_08493.resAddChar_zero`, `Papers.arxiv_2306_08493.resAddChar_add`,
  `Papers.arxiv_2306_08493.resAddChar_congr_of_dvd_sub`: top-residue additive character modulo a
  monic polynomial $R$ and its quotient descent.
* `Papers.arxiv_2306_08493.degLtFinset`, `Papers.arxiv_2306_08493.finite_quotient_of_ne_zero`,
  `Papers.arxiv_2306_08493.degLtQuotEquiv`: bounded-degree polynomial strata and quotient
  ring finiteness and canonical representatives.
* `Papers.arxiv_2306_08493.exists_addChar_ne_one`, `Papers.arxiv_2306_08493.polyGaussSum`,
  `Papers.arxiv_2306_08493.polyGaussSum_mulShift`,
  `Papers.arxiv_2306_08493.norm_polyGaussSum_sq`: nontrivial complex additive characters on
  finite fields, primitive Gauss sums $G(\psi_0, \chi)$, multiplicative separability, and
  $|G(\psi_0, \chi)|^2 = |R|$.

## Source correspondence

* `main.tex`, Section 3 (Gauss-sum input to Lemma 3.1):
  `resAddChar`, `resAddCharQuot`, `polyGaussSum`, `polyGaussSum_mulShift`,
  `norm_polyGaussSum_sq`.

## Formalization Notes

None in this module; see `Papers.arxiv_2306_08493.PreliminaryLemmas` for the Lemma 3.1
parity-resolved functional equations and `Papers.arxiv_2306_08493.OffDiagBounds` for the
`ZMod 3` counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Top-Residue Additive Characters -/

section GaussSumDefs

variable {Fq : Type*} [Field Fq]

private theorem modByMonic_eq_of_dvd_sub {R f r : Fq[X]} (hR : R.Monic) (hr : r.degree < R.degree)
    (hdvd : R ∣ f - r) : f %ₘ R = r := by
  obtain ⟨q, hq⟩ := hdvd
  have h1 := Polynomial.modByMonic_add_div f R
  have h2 : R ∣ f %ₘ R - r := ⟨q - f /ₘ R, by linear_combination hq + h1⟩
  by_contra hne
  have hdeg_lt : (f %ₘ R - r).degree < R.degree :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_modByMonic_lt f hR) hr)
  exact not_lt_of_ge (Polynomial.degree_le_of_dvd h2 (sub_ne_zero.mpr hne)) hdeg_lt

private theorem add_modByMonic {R : Fq[X]} (hR : R.Monic) (f g : Fq[X]) :
    (f + g) %ₘ R = f %ₘ R + g %ₘ R := by
  by_cases hR1 : R = 1
  · subst hR1; simp
  · refine modByMonic_eq_of_dvd_sub hR ?_ ?_
    · exact (Polynomial.degree_add_le _ _).trans_lt
        (max_lt (Polynomial.degree_modByMonic_lt f hR) (Polynomial.degree_modByMonic_lt g hR))
    · exact ⟨f /ₘ R + g /ₘ R,
        by linear_combination -Polynomial.modByMonic_add_div f R -
          Polynomial.modByMonic_add_div g R⟩

private theorem neg_modByMonic {R : Fq[X]} (hR : R.Monic) (f : Fq[X]) :
    (-f) %ₘ R = -(f %ₘ R) := by
  refine modByMonic_eq_of_dvd_sub hR ?_ ?_
  · rw [Polynomial.degree_neg]; exact Polynomial.degree_modByMonic_lt f hR
  · exact ⟨-(f /ₘ R), by linear_combination Polynomial.modByMonic_add_div f R⟩

/-- Top-residue additive character on `Fq[X]` modulo `R`: evaluates `ψ₀` on the degree-`(deg R - 1)`
coefficient of `f %ₘ R`. -/
noncomputable def resAddChar (R : Fq[X]) (ψ₀ : AddChar Fq ℂ) (f : Fq[X]) : ℂ :=
  ψ₀ ((f %ₘ R).coeff (R.natDegree - 1))

/-- Definitional unfolding of `resAddChar`. -/
theorem resAddChar_def (R : Fq[X]) (ψ₀ : AddChar Fq ℂ) (f : Fq[X]) :
    resAddChar R ψ₀ f = ψ₀ ((f %ₘ R).coeff (R.natDegree - 1)) := rfl

@[simp, grind =]
theorem resAddChar_zero (R : Fq[X]) (ψ₀ : AddChar Fq ℂ) : resAddChar R ψ₀ 0 = 1 := by
  rw [resAddChar_def, Polynomial.zero_modByMonic, coeff_zero, AddChar.map_zero_eq_one]

/-- Additivity-to-multiplicativity law for `resAddChar` modulo a monic polynomial `R`. -/
theorem resAddChar_add {R : Fq[X]} (hR : R.Monic) (ψ₀ : AddChar Fq ℂ) (f g : Fq[X]) :
    resAddChar R ψ₀ (f + g) = resAddChar R ψ₀ f * resAddChar R ψ₀ g := by
  rw [resAddChar_def, add_modByMonic hR, coeff_add, AddChar.map_add_eq_mul, resAddChar_def,
    resAddChar_def]

/-- Congruence invariance of `resAddChar` modulo a monic polynomial `R`. -/
theorem resAddChar_congr_of_dvd_sub {R : Fq[X]} (hR : R.Monic) (ψ₀ : AddChar Fq ℂ) {f g : Fq[X]}
    (h : R ∣ f - g) : resAddChar R ψ₀ f = resAddChar R ψ₀ g := by
  have hmod : f %ₘ R = g %ₘ R := by
    refine modByMonic_eq_of_dvd_sub hR (Polynomial.degree_modByMonic_lt g hR) ?_
    obtain ⟨q, hq⟩ := h
    exact ⟨q + g /ₘ R, by linear_combination hq - Polynomial.modByMonic_add_div g R⟩
  rw [resAddChar_def, resAddChar_def, hmod]

/-- Quotient descent of `resAddChar R ψ₀` to `Fq[X] ⧸ Ideal.span {R}` (totalized to `0` if `R` is
not monic). -/
noncomputable def resAddCharQuot (R : Fq[X]) (ψ₀ : AddChar Fq ℂ)
    (x : Fq[X] ⧸ Ideal.span {R}) : ℂ := by
  classical
  exact if hR : R.Monic then
    Quotient.liftOn' x (resAddChar R ψ₀) fun f g hfg ↦
      resAddChar_congr_of_dvd_sub hR ψ₀ (Ideal.mem_span_singleton.mp
        ((Ideal.Quotient.eq (I := Ideal.span {R})).mp (Quotient.sound' hfg)))
  else 0

/-- Evaluation of `resAddCharQuot` on a quotient class modulo monic `R`. -/
@[simp, grind =]
theorem resAddCharQuot_mk {R : Fq[X]} (hR : R.Monic) (ψ₀ : AddChar Fq ℂ) (f : Fq[X]) :
    resAddCharQuot R ψ₀ (Ideal.Quotient.mk (Ideal.span {R}) f) = resAddChar R ψ₀ f := by
  classical unfold resAddCharQuot; rw [dite_eq_left hR]; rfl

theorem resAddCharQuot_add {R : Fq[X]} (hR : R.Monic) (ψ₀ : AddChar Fq ℂ)
    (x y : Fq[X] ⧸ Ideal.span {R}) :
    resAddCharQuot R ψ₀ (x + y) = resAddCharQuot R ψ₀ x * resAddCharQuot R ψ₀ y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, resAddCharQuot_mk hR, resAddCharQuot_mk hR, resAddCharQuot_mk hR,
    resAddChar_add hR]

/-- **Polynomial Gauss sum** $G(\psi_0, \chi) = \sum_{x \in \mathbb{F}_q[X]/(R)} \chi(x)
\psi_0(\mathrm{res}_R(x))$ associated to an additive character `ψ₀ : AddChar Fq ℂ` and a Dirichlet
character `χ : DirichletCharMod R`. -/
noncomputable def polyGaussSum {R : Fq[X]} (ψ₀ : AddChar Fq ℂ) (χ : DirichletCharMod R) : ℂ :=
  ∑ᶠ x : Fq[X] ⧸ Ideal.span {R}, χ x * resAddCharQuot R ψ₀ x

/-- Definitional unfolding of `polyGaussSum`. -/
theorem polyGaussSum_def {R : Fq[X]} (ψ₀ : AddChar Fq ℂ) (χ : DirichletCharMod R) :
    polyGaussSum ψ₀ χ = ∑ᶠ x : Fq[X] ⧸ Ideal.span {R}, χ x * resAddCharQuot R ψ₀ x := rfl

/-- Unit characterization of quotient classes modulo `R`: `IsUnit (mk R f) ↔ IsCoprime R f`. -/
theorem isUnit_mk_iff_isCoprime (R f : Fq[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {R}) f) ↔ IsCoprime R f := by
  have h := evalChar_eq_zero_iff (1 : DirichletCharMod R) f
  rw [evalChar_def, MulChar.apply_eq_zero_iff] at h
  exact not_iff_not.mp h

end GaussSumDefs

/-! ### 2. Subspace Orthogonality, Separability, and Gauss-Sum Modulus -/

section FiniteFieldGaussSums

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Existence of a nontrivial complex additive character on any finite field `Fq`. -/
theorem exists_addChar_ne_one : ∃ ψ₀ : AddChar Fq ℂ, ψ₀ ≠ 1 := by
  have _ : NeZero (Monoid.exponent (Multiplicative Fq)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative Fq)) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  have hg : Multiplicative.ofAdd (1 : Fq) ≠ 1 := by simp
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative Fq) ℂ hg
  refine ⟨{ toFun := fun x ↦ (φ (Multiplicative.ofAdd x) : ℂ)
            map_zero_eq_one' := by simp
            map_add_eq_mul' := fun x y ↦ by simp [ofAdd_add, map_mul] }, fun h ↦ hφ ?_⟩
  exact Units.val_eq_one.mp (DFunLike.congr_fun h (1 : Fq))

private theorem norm_addChar_apply (ψ₀ : AddChar Fq ℂ) (x : Fq) : ‖ψ₀ x‖ = 1 := by
  have hp : (ringChar Fq).Prime := CharP.char_is_prime Fq (ringChar Fq)
  have hpow : (ψ₀ x) ^ ringChar Fq = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]
  have hnorm_pow : ‖ψ₀ x‖ ^ ringChar Fq = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).mp hnorm_pow

private theorem star_addChar_apply (ψ₀ : AddChar Fq ℂ) (x : Fq) :
    star (ψ₀ x) = ψ₀ (-x) := by
  rw [RCLike.star_def, ← Complex.inv_eq_conj (norm_addChar_apply ψ₀ x)]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem star_resAddCharQuot {R : Fq[X]} (hR : R.Monic) (ψ₀ : AddChar Fq ℂ)
    (x : Fq[X] ⧸ Ideal.span {R}) :
    star (resAddCharQuot R ψ₀ x) = resAddCharQuot R ψ₀ (-x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_neg, resAddCharQuot_mk hR, resAddCharQuot_mk hR, resAddChar_def, resAddChar_def,
    neg_modByMonic hR, coeff_neg, star_addChar_apply]

variable (Fq) in
/-- Finite set of polynomials in `Fq[X]` of degree strictly below `k`. -/
noncomputable def degLtFinset (k : ℕ) : Finset Fq[X] :=
  let _ : Fintype Fq := Fintype.ofFinite Fq
  (Finset.univ : Finset (Fin k → Fq)).map
    ⟨fun v ↦ ((Polynomial.degreeLTEquiv Fq k).symm v).1, fun _ _ heq ↦
      (Polynomial.degreeLTEquiv Fq k).symm.injective (Subtype.ext heq)⟩

/-- Cardinality `(degLtFinset Fq k).card = Nat.card Fq ^ k`. -/
theorem card_degLtFinset (k : ℕ) : (degLtFinset Fq k).card = Nat.card Fq ^ k := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  dsimp only [degLtFinset]
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.card_eq_fintype_card]

/-- Membership characterization `h ∈ degLtFinset Fq k ↔ h.degree < k`. -/
@[simp, grind =]
theorem mem_degLtFinset {k : ℕ} {h : Fq[X]} :
    h ∈ degLtFinset Fq k ↔ h.degree < (k : WithBot ℕ) := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp only [degLtFinset, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ Polynomial.mem_degreeLT.mp
    ((Polynomial.degreeLTEquiv Fq k).symm v).2, fun hh ↦ ?_⟩
  exact ⟨Polynomial.degreeLTEquiv Fq k ⟨h, Polynomial.mem_degreeLT.mpr hh⟩,
    congrArg Subtype.val ((Polynomial.degreeLTEquiv Fq k).symm_apply_apply _)⟩

/-- Subspace orthogonality for `resAddChar`: summing `resAddChar R ψ₀ (r * h)` over `deg Lt k`
detects `r.degree < deg R - k`. -/
theorem sum_degLtFinset_resAddChar {R : Fq[X]} (hR : R.Monic) (hd : 1 ≤ R.natDegree)
    {ψ₀ : AddChar Fq ℂ} (hψ₀ : ψ₀ ≠ 1) {k : ℕ} (hk : k ≤ R.natDegree) {r : Fq[X]}
    (hr : r.degree < R.degree) :
    ∑ h ∈ degLtFinset Fq k, resAddChar R ψ₀ (r * h) =
      if r.degree < ((R.natDegree - k : ℕ) : WithBot ℕ) then (Nat.card Fq : ℂ) ^ k else 0 := by
  classical
  let d := R.natDegree
  have hRdeg : R.degree = (d : WithBot ℕ) := Polynomial.degree_eq_natDegree hR.ne_zero
  by_cases hlt : r.degree < ((d - k : ℕ) : WithBot ℕ)
  · rw [ite_eq_left hlt]
    have hterm : ∀ h ∈ degLtFinset Fq k, resAddChar R ψ₀ (r * h) = 1 := fun h hh ↦ by
      have hh_deg := mem_degLtFinset.mp hh
      by_cases hr0 : r = 0
      · rw [hr0, zero_mul, resAddChar_zero]
      · by_cases hh0 : h = 0
        · rw [hh0, mul_zero, resAddChar_zero]
        · rw [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt] at hlt
          rw [Polynomial.degree_eq_natDegree hh0, Nat.cast_lt] at hh_deg
          have hprod_deg : (r * h).natDegree < d - 1 := by
            rw [Polynomial.natDegree_mul hr0 hh0]; omega
          have hmod : (r * h) %ₘ R = r * h := by
            refine (Polynomial.modByMonic_eq_self_iff hR).mpr ?_
            rw [hRdeg, Polynomial.degree_eq_natDegree (mul_ne_zero hr0 hh0), Nat.cast_lt]; omega
          rw [resAddChar_def, hmod, Polynomial.coeff_eq_zero_of_natDegree_lt hprod_deg,
            AddChar.map_zero_eq_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_degLtFinset, nsmul_one, Nat.cast_pow]
  · rw [ite_eq_right hlt]
    have hr0 : r ≠ 0 := fun h0 ↦ hlt (by rw [h0, degree_zero]; exact WithBot.bot_lt_coe _)
    have hr_ge : d - k ≤ r.natDegree := by
      rw [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt] at hlt; omega
    have hr_lt : r.natDegree < d := by
      rwa [hRdeg, Polynomial.degree_eq_natDegree hr0, Nat.cast_lt] at hr
    let j := d - 1 - r.natDegree
    have hj_lt : j < k := by omega
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ₀
    have ha0 : a ≠ 0 := fun h0 ↦ ha (by rw [h0, AddChar.map_zero_eq_one])
    have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr0
    let c : Fq := a * r.leadingCoeff⁻¹
    have hc0 : c ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hlc)
    let m : Fq[X] := C c * X ^ j
    have hm_deg : m.degree < (k : WithBot ℕ) := by
      dsimp only [m]; rw [Polynomial.degree_C_mul_X_pow j hc0, Nat.cast_lt]; exact hj_lt
    have hrm : resAddChar R ψ₀ (r * m) = ψ₀ a := by
      have hp_eq : r * m = C c * (r * X ^ j) := by dsimp only [m]; ring
      have hp0 : C c * (r * X ^ j) ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc0)
        (mul_ne_zero hr0 (pow_ne_zero j X_ne_zero))
      have hp_nat : (C c * (r * X ^ j)).natDegree = d - 1 := by
        rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_mul hr0 (pow_ne_zero j X_ne_zero),
          natDegree_X_pow]
        omega
      have hp_mod : (r * m) %ₘ R = C c * (r * X ^ j) := by
        rw [hp_eq]
        refine (Polynomial.modByMonic_eq_self_iff hR).mpr ?_
        rw [hRdeg, Polynomial.degree_eq_natDegree hp0, hp_nat, Nat.cast_lt]; omega
      have hp_coeff : (C c * (r * X ^ j)).coeff (d - 1) = a := by
        have hsum_idx : d - 1 = r.natDegree + j := by omega
        rw [coeff_C_mul, hsum_idx, Polynomial.coeff_mul_X_pow, Polynomial.coeff_natDegree]
        dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hlc, mul_one]
      rw [resAddChar_def, hp_mod, hp_coeff]
    have hbij : (∑ h ∈ degLtFinset Fq k, resAddChar R ψ₀ (r * h)) =
        ∑ h ∈ degLtFinset Fq k, resAddChar R ψ₀ (r * h) * ψ₀ a := by
      symm
      refine Finset.sum_bij (fun h _ ↦ h + m) ?_ (fun _ _ _ _ heq ↦ add_right_cancel heq) ?_ ?_
      · intro h hh
        exact mem_degLtFinset.mpr ((Polynomial.degree_add_le h m).trans_lt
          (max_lt (mem_degLtFinset.mp hh) hm_deg))
      · intro h hh
        refine ⟨h - m, mem_degLtFinset.mpr ?_, sub_add_cancel h m⟩
        exact (Polynomial.degree_sub_le h m).trans_lt (max_lt (mem_degLtFinset.mp hh) hm_deg)
      · intro h _
        rw [mul_add, resAddChar_add hR, hrm]
    rw [← Finset.sum_mul] at hbij
    have hzero : (∑ h ∈ degLtFinset Fq k, resAddChar R ψ₀ (r * h)) * (ψ₀ a - 1) = 0 := by
      linear_combination -hbij
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr ha)

/-- Finiteness of the polynomial quotient ring modulo a nonzero polynomial `R`. -/
theorem finite_quotient_of_ne_zero {R : Fq[X]} (hR : R ≠ 0) :
    Finite (Fq[X] ⧸ Ideal.span {R}) :=
  Nat.finite_of_card_ne_zero ((Polynomial.natCard_quotient_span_eq_polyNorm hR).trans_ne
    (Polynomial.polyNorm_pos_iff.mpr hR).ne')

/-- Bijection between `degLtFinset Fq R.natDegree` and the quotient ring `Fq[X] ⧸ Ideal.span {R}`
for monic `R`. -/
noncomputable def degLtQuotEquiv {R : Fq[X]} (hR : R.Monic) :
    degLtFinset Fq R.natDegree ≃ (Fq[X] ⧸ Ideal.span {R}) := by
  refine Equiv.ofBijective (fun g ↦ Ideal.Quotient.mk (Ideal.span {R}) g.1) ⟨?_, ?_⟩
  · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
    apply Subtype.ext; by_contra hne
    have hlt : (g₁ - g₂).degree < R.degree := by
      rw [Polynomial.degree_eq_natDegree hR.ne_zero]
      exact (Polynomial.degree_sub_le g₁ g₂).trans_lt
        (max_lt (mem_degLtFinset.mp hg₁) (mem_degLtFinset.mp hg₂))
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd heq (sub_ne_zero.mpr hne)) hlt
  · intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hlt : (f %ₘ R).degree < (R.natDegree : WithBot ℕ) := by
      rw [← Polynomial.degree_eq_natDegree hR.ne_zero]
      exact Polynomial.degree_modByMonic_lt f hR
    refine ⟨⟨f %ₘ R, mem_degLtFinset.mpr hlt⟩, ?_⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-(f /ₘ R), by linear_combination Polynomial.modByMonic_add_div f R⟩

@[simp, grind =]
theorem degLtQuotEquiv_apply {R : Fq[X]} (hR : R.Monic) (g : degLtFinset Fq R.natDegree) :
    degLtQuotEquiv hR g = Ideal.Quotient.mk (Ideal.span {R}) g.1 := rfl

/-- **Gauss sum separability for primitive characters**: for monic `R`, any additive character
`ψ₀`, any primitive `χ : DirichletCharMod R`, and all `g : Fq[X]`,
`∑ᶠ x, χ x * resAddCharQuot R ψ₀ (mk g * x) = star (evalChar χ g) * polyGaussSum ψ₀ χ`. -/
theorem polyGaussSum_mulShift {R : Fq[X]} (hR : R.Monic) (ψ₀ : AddChar Fq ℂ)
    {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ) (g : Fq[X]) :
    (∑ᶠ x : Fq[X] ⧸ Ideal.span {R},
      χ x * resAddCharQuot R ψ₀ (Ideal.Quotient.mk (Ideal.span {R}) g * x)) =
      star (evalChar χ g) * polyGaussSum ψ₀ χ := by
  classical
  have _ : Finite (Fq[X] ⧸ Ideal.span {R}) := finite_quotient_of_ne_zero hR.ne_zero
  let _ : Fintype (Fq[X] ⧸ Ideal.span {R}) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, polyGaussSum_def, finsum_eq_sum_of_fintype]
  let π := Ideal.Quotient.mk (Ideal.span {R})
  by_cases hcop : IsCoprime R g
  · obtain ⟨u, hu⟩ := (isUnit_mk_iff_isCoprime R g).mpr hcop
    let e : (Fq[X] ⧸ Ideal.span {R}) ≃ (Fq[X] ⧸ Ideal.span {R}) :=
      { toFun := fun x ↦ (↑u⁻¹ : _) * x
        invFun := fun x ↦ (u : _) * x
        left_inv := fun x ↦ by simp [← mul_assoc]
        right_inv := fun x ↦ by simp [← mul_assoc] }
    rw [← Equiv.sum_comp e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hux : π g * e x = x := by
      change π g * ((↑u⁻¹ : _) * x) = x
      rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hχu : χ (e x) = star (evalChar χ g) * χ x := by
      change χ ((↑u⁻¹ : _) * x) = _
      rw [map_mul, (MulChar.inv_apply_unit χ u).symm, ← MulChar.star_apply_complex, hu,
        evalChar_def]
    rw [hux, hχu, mul_assoc]
  · rw [(evalChar_eq_zero_iff χ g).mpr hcop, star_zero, zero_mul]
    have hd₀_ne : EuclideanDomain.gcd R g ≠ 0 :=
      fun h0 ↦ hR.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    obtain ⟨hDm, hassoc⟩ := monicAssociate_spec hd₀_ne
    let D := C (EuclideanDomain.gcd R g).leadingCoeff⁻¹ * EuclideanDomain.gcd R g
    have hDR : D ∣ R := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left R g)
    have hDg : D ∣ g := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right R g)
    have hD1 : D ≠ 1 := fun h1 ↦ hcop <| by
      have hu : IsUnit (EuclideanDomain.gcd R g) := associated_one_iff_isUnit.mp (h1 ▸ hassoc)
      obtain ⟨c, hc⟩ : EuclideanDomain.gcd R g ∣ 1 := hu.dvd
      have hab := EuclideanDomain.gcd_eq_gcd_ab R g
      exact ⟨EuclideanDomain.gcdA R g * c, EuclideanDomain.gcdB R g * c,
        by linear_combination -c * hab + hc.symm⟩
    let S := R /ₘ D
    have hDS : D * S = R := by
      have hm := Polynomial.modByMonic_add_div R D
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hDR, zero_add] at hm
    have hSm : S.Monic := monic_of_mul_monic_left hDm (hDS.symm ▸ hR)
    have hSR : S ∣ R := ⟨D, hDS.symm.trans (mul_comm _ _)⟩
    have hSR_ne : S ≠ R := fun heq ↦ hD1 <|
      mul_right_cancel₀ hR.ne_zero (by rw [heq] at hDS; simpa using hDS)
    have hnind : ¬ IsInducedModulus χ S :=
      (isPrimitiveChar_iff_forall_proper_monic_divisor hR χ).mp hχ S hSm hSR hSR_ne
    rw [isInducedModulus_iff_ker_le hR.ne_zero hSR χ, IsConcreteLE.not_le_iff_exists] at hnind
    obtain ⟨v, hv_ker, hv_nker⟩ := hnind
    have hχv : χ (v : _) ≠ 1 := fun h1 ↦ hv_nker <| by
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]; exact h1
    obtain ⟨V, hV⟩ := Ideal.Quotient.mk_surjective v.val
    have hSV : S ∣ V - 1 := by
      rw [MonoidHom.mem_ker, Units.ext_iff] at hv_ker
      change factorModulus hSR v.val = 1 at hv_ker
      rwa [← hV, factorModulus_mk, ← map_one (Ideal.Quotient.mk _),
        Ideal.Quotient.eq, Ideal.mem_span_singleton] at hv_ker
    have hgV : π g * (v : _) = π g := by
      rw [← hV, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hdvd : D * S ∣ g * (V - 1) := mul_dvd_mul hDg hSV
      rw [hDS] at hdvd; exact hdvd.trans ⟨1, by ring⟩
    let ev : (Fq[X] ⧸ Ideal.span {R}) ≃ (Fq[X] ⧸ Ideal.span {R}) :=
      { toFun := fun x ↦ (v : _) * x
        invFun := fun x ↦ (↑v⁻¹ : _) * x
        left_inv := fun x ↦ by simp [← mul_assoc]
        right_inv := fun x ↦ by simp [← mul_assoc] }
    let L := ∑ x : Fq[X] ⧸ Ideal.span {R}, χ x * resAddCharQuot R ψ₀ (π g * x)
    have hL : L = χ (v : _) * L := by
      dsimp only [L]
      rw [Finset.mul_sum]
      conv_lhs => rw [← Equiv.sum_comp ev]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change χ ((v : _) * x) * resAddCharQuot R ψ₀ (π g * ((v : _) * x)) = _
      have hgx : π g * ((v : _) * x) = π g * x := by rw [← mul_assoc, hgV]
      rw [map_mul, hgx, mul_assoc]
    have hzero : (χ (v : _) - 1) * L = 0 := by linear_combination -hL
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hχv)

/-- **Modulus of a primitive polynomial Gauss sum**: for monic `R` (`1 ≤ R.natDegree`), any
nontrivial additive character `ψ₀ ≠ 1`, and any primitive character `χ` modulo `R`,
`‖polyGaussSum ψ₀ χ‖ ^ 2 = Polynomial.polyNorm R`. -/
theorem norm_polyGaussSum_sq {R : Fq[X]} (hR : R.Monic) (hd : 1 ≤ R.natDegree)
    {ψ₀ : AddChar Fq ℂ} (hψ₀ : ψ₀ ≠ 1) {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ) :
    ‖polyGaussSum ψ₀ χ‖ ^ 2 = (Polynomial.polyNorm R : ℝ) := by
  classical
  have _ : Finite (Fq[X] ⧸ Ideal.span {R}) := finite_quotient_of_ne_zero hR.ne_zero
  let _ : Fintype (Fq[X] ⧸ Ideal.span {R}) := Fintype.ofFinite _
  let _ : Fintype (Fq[X] ⧸ Ideal.span {R})ˣ := Fintype.ofFinite _
  let π := Ideal.Quotient.mk (Ideal.span {R})
  have hshift_quot : ∀ y : Fq[X] ⧸ Ideal.span {R},
      (∑ x : Fq[X] ⧸ Ideal.span {R}, χ x * resAddCharQuot R ψ₀ (y * x)) =
        star (χ y) * polyGaussSum ψ₀ χ := fun y ↦ by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := polyGaussSum_mulShift hR ψ₀ hχ g
    rwa [finsum_eq_sum_of_fintype, evalChar_def] at h
  have horth_quot : ∀ z : Fq[X] ⧸ Ideal.span {R},
      (∑ y : Fq[X] ⧸ Ideal.span {R}, resAddCharQuot R ψ₀ (y * z)) =
        if z = 0 then (Polynomial.polyNorm R : ℂ) else 0 := fun z ↦ by
    rw [← Equiv.sum_comp (degLtQuotEquiv hR)]
    obtain ⟨r, hr_mem⟩ := (degLtQuotEquiv hR).surjective z
    have hzr : z = π r.1 := hr_mem.symm
    have hr_deg : r.1.degree < R.degree := by
      rw [Polynomial.degree_eq_natDegree hR.ne_zero]; exact mem_degLtFinset.mp r.2
    have hterm : ∀ h : degLtFinset Fq R.natDegree,
        resAddCharQuot R ψ₀ ((degLtQuotEquiv hR h) * z) = resAddChar R ψ₀ (r.1 * h.1) := fun h ↦ by
      rw [degLtQuotEquiv_apply, hzr, mul_comm, ← map_mul, resAddCharQuot_mk hR]
    simp_rw [hterm]
    rw [Finset.sum_coe_sort (degLtFinset Fq R.natDegree) (fun h ↦ resAddChar R ψ₀ (r.1 * h)),
      sum_degLtFinset_resAddChar hR hd hψ₀ le_rfl hr_deg, Nat.sub_self, hR.polyNorm, Nat.cast_pow]
    have hz0_iff : z = 0 ↔ r.1.degree < ((0 : ℕ) : WithBot ℕ) := by
      refine ⟨fun hz0 ↦ ?_, fun hd0 ↦ ?_⟩
      · have hr0 : r = ⟨0, mem_degLtFinset.mpr (WithBot.bot_lt_coe _)⟩ :=
          (degLtQuotEquiv hR).injective (by rw [hr_mem, hz0, degLtQuotEquiv_apply, map_zero])
        have hr10 : r.1 = 0 := congrArg Subtype.val hr0
        rw [hr10, degree_zero]; exact WithBot.bot_lt_coe _
      · have hr10 : r.1 = 0 := by
          by_contra hne; rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hd0; omega
        rw [hzr, hr10, map_zero]
    by_cases hz0 : z = 0
    · rw [ite_eq_left hz0, ite_eq_left (hz0_iff.mp hz0)]
    · rw [ite_eq_right hz0, ite_eq_right (mt hz0_iff.mpr hz0)]
  have hunit_sum : (∑ y : Fq[X] ⧸ Ideal.span {R}, χ y * star (χ y)) =
      (Polynomial.polyTotient R : ℂ) := by
    have hsplit : (∑ y : Fq[X] ⧸ Ideal.span {R}, χ y * star (χ y)) =
        ∑ u : (Fq[X] ⧸ Ideal.span {R})ˣ, (1 : ℂ) := by
      symm
      refine Finset.sum_bij_ne_zero (fun (u : (Fq[X] ⧸ Ideal.span {R})ˣ) _ _ ↦ (u : _))
        (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Units.ext h) ?_ ?_
      · intro y _ hy_ne
        have hyu : IsUnit y := by
          by_contra hnu; rw [χ.map_nonunit hnu, zero_mul] at hy_ne; exact hy_ne rfl
        exact ⟨hyu.unit, Finset.mem_univ _, one_ne_zero, hyu.unit_spec⟩
      · intro u _ _
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          MulChar.norm_apply_unit χ u, one_pow, Complex.ofReal_one]
    rw [hsplit, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Polynomial.polyTotient_of_ne_zero hR.ne_zero, nsmul_one]
  have hrhs : (∑ y : Fq[X] ⧸ Ideal.span {R},
      (star (χ y) * polyGaussSum ψ₀ χ) * star (star (χ y) * polyGaussSum ψ₀ χ)) =
      (Polynomial.polyTotient R : ℂ) * ((‖polyGaussSum ψ₀ χ‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ y : Fq[X] ⧸ Ideal.span {R},
        (star (χ y) * polyGaussSum ψ₀ χ) * star (star (χ y) * polyGaussSum ψ₀ χ) =
          (χ y * star (χ y)) * ((‖polyGaussSum ψ₀ χ‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
      rw [star_mul, star_star]
      have hG : polyGaussSum ψ₀ χ * star (polyGaussSum ψ₀ χ) =
          ((‖polyGaussSum ψ₀ χ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (χ y) * polyGaussSum ψ₀ χ * (star (polyGaussSum ψ₀ χ) * χ y)
        _ = (χ y * star (χ y)) * (polyGaussSum ψ₀ χ * star (polyGaussSum ψ₀ χ)) := by ring
        _ = (χ y * star (χ y)) * ((‖polyGaussSum ψ₀ χ‖ ^ 2 : ℝ) : ℂ) := by rw [hG]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_mul, hunit_sum]
  have hlhs : (∑ y : Fq[X] ⧸ Ideal.span {R},
      (∑ x₁ : Fq[X] ⧸ Ideal.span {R}, χ x₁ * resAddCharQuot R ψ₀ (y * x₁)) *
        star (∑ x₂ : Fq[X] ⧸ Ideal.span {R}, χ x₂ * resAddCharQuot R ψ₀ (y * x₂))) =
      (Polynomial.polyTotient R : ℂ) * (Polynomial.polyNorm R : ℂ) := by
    have hexp : ∀ y : Fq[X] ⧸ Ideal.span {R},
        (∑ x₁ : Fq[X] ⧸ Ideal.span {R}, χ x₁ * resAddCharQuot R ψ₀ (y * x₁)) *
          star (∑ x₂ : Fq[X] ⧸ Ideal.span {R}, χ x₂ * resAddCharQuot R ψ₀ (y * x₂)) =
        ∑ x₁ : Fq[X] ⧸ Ideal.span {R}, ∑ x₂ : Fq[X] ⧸ Ideal.span {R},
          (χ x₁ * star (χ x₂)) * resAddCharQuot R ψ₀ (y * (x₁ - x₂)) := fun y ↦ by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [star_mul, star_resAddCharQuot hR]
      have hsub : resAddCharQuot R ψ₀ (y * x₁) * resAddCharQuot R ψ₀ (-(y * x₂)) =
          resAddCharQuot R ψ₀ (y * (x₁ - x₂)) := by
        rw [← resAddCharQuot_add hR]; congr 1; ring
      calc χ x₁ * resAddCharQuot R ψ₀ (y * x₁) * (resAddCharQuot R ψ₀ (-(y * x₂)) * star (χ x₂))
        _ = (χ x₁ * star (χ x₂)) *
              (resAddCharQuot R ψ₀ (y * x₁) * resAddCharQuot R ψ₀ (-(y * x₂))) := by ring
        _ = (χ x₁ * star (χ x₂)) * resAddCharQuot R ψ₀ (y * (x₁ - x₂)) := by rw [hsub]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, horth_quot, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.sum_mul, hunit_sum]
  have heq_c : ((Polynomial.polyTotient R : ℝ) : ℂ) * ((‖polyGaussSum ψ₀ χ‖ ^ 2 : ℝ) : ℂ) =
      ((Polynomial.polyTotient R : ℝ) : ℂ) * ((Polynomial.polyNorm R : ℝ) : ℂ) := by
    simp only [Complex.ofReal_natCast]
    rw [← hrhs, ← hlhs]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hshift_quot y]
  have htot_pos : 0 < Polynomial.polyTotient R := by
    rw [Polynomial.polyTotient_of_ne_zero hR.ne_zero]; exact Nat.card_pos
  have heq_r : (Polynomial.polyTotient R : ℝ) * ‖polyGaussSum ψ₀ χ‖ ^ 2 =
      (Polynomial.polyTotient R : ℝ) * (Polynomial.polyNorm R : ℝ) := by
    exact_mod_cast heq_c
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr htot_pos.ne') heq_r

end FiniteFieldGaussSums

end Papers.arxiv_2306_08493
