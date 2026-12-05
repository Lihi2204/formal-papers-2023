module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Avitabile, Sandro Mattarei, "The
   Artin-Hasse series and Laguerre polynomials modulo a prime", arXiv:2308.14736,
   https://arxiv.org/abs/2308.14736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14736.ArtinHasse
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Cartier
import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Weak Functional Equation of `E_p` and Mattarei's Exponential Characterization

Formalization (under standard Lean axioms) of the bivariate total-degree-divisibility predicate
`IsMulDegreeSupport`, the weak exponential quotient `weakExpQuotient`, the weak functional
equation `\eqref{eq:Ep_fe}` for the mod-$p$ Artin–Hasse series `artinHasseMod p`, and
Mattarei's exponential characterization `\label{thm:mat_exp}` for Marina Avitabile and Sandro
Mattarei, *The Artin-Hasse series and Laguerre polynomials modulo a prime*, `arXiv:2308.14736`.

## Main declarations

* **Degree-divisibility support**: `IsMulDegreeSupport`, `isMulDegreeSupport_def`,
  `isMulDegreeSupport_iff`, closure under `0`, `1`, `C`, `+`, `-`, `neg`, `smul`, `*`, `pow`,
  `sum`, `MvPowerSeries.rescale`, `MvPowerSeries.map`, injective pullbacks, `⁻¹`, and
  substitution.
* **Weak exponential quotient**: `weakExpQuotient`, `weakExpQuotient_def`,
  `constantCoeff_weakExpQuotient`, `weakExpQuotient_zero`, `weakExpQuotient_one`,
  `weakExpQuotient_mul`, `weakExpQuotient_inv`, `weakExpQuotient_rescale`,
  `weakExpQuotient_expand`.
* **Weak functional equation (`\eqref{eq:Ep_fe}`)**:
  `coeff_artinHasseTailLogQ_eq_zero_of_not_dvd`,
  `isMulDegreeSupport_weakExpQuotient_artinHasseMod`, `artinHasseMod_weak_functional_eq`.
* **Mattarei's characterization (`\label{thm:mat_exp}`)**: `mat_exponential_iff`,
  `mat_exponential_subst_iff`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Section 2 (Equation (7), lines 288–294): weak functional equation for `E_p`.
  - Theorem 5 (lines 298–308): characterization of series `S(X) ∈ 1 + X𝔽_p⟦X⟧` whose weak
    exponential quotient `(S(X+Y))⁻¹ S(X) S(Y)` is supported on total degrees divisible by `p`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_14736

/-! ### Bivariate Degree-Divisibility Support (`IsMulDegreeSupport`) -/

/-- A bivariate power series `F ∈ R⟦X, Y⟧` satisfies `IsMulDegreeSupport p F` if every monomial
`X^i Y^j` with nonzero coefficient has total degree `i + j` divisible by `p`. -/
def IsMulDegreeSupport (p : ℕ) {R : Type*} [Semiring R] (F : MvPowerSeries (Fin 2) R) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, ¬ p ∣ (d 0 + d 1) → F.coeff d = 0

/-- Definitional unfolding of `IsMulDegreeSupport`. -/
theorem isMulDegreeSupport_def (p : ℕ) {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin 2) R) :
    IsMulDegreeSupport p F = ∀ d : Fin 2 →₀ ℕ, ¬ p ∣ (d 0 + d 1) → F.coeff d = 0 := by
  rfl

/-- Equivalence characterizing `IsMulDegreeSupport`. -/
theorem isMulDegreeSupport_iff (p : ℕ) {R : Type*} [Semiring R]
    (F : MvPowerSeries (Fin 2) R) :
    IsMulDegreeSupport p F ↔ ∀ d : Fin 2 →₀ ℕ, ¬ p ∣ (d 0 + d 1) → F.coeff d = 0 :=
  Iff.rfl

/-- Coefficient vanishing from `IsMulDegreeSupport`. -/
theorem IsMulDegreeSupport.coeff_eq_zero {p : ℕ} {R : Type*} [Semiring R]
    {F : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F) {d : Fin 2 →₀ ℕ}
    (hd : ¬ p ∣ (d 0 + d 1)) : F.coeff d = 0 :=
  hF d hd

/-- The zero bivariate series has `IsMulDegreeSupport p`. -/
theorem isMulDegreeSupport_zero (p : ℕ) {R : Type*} [Semiring R] :
    IsMulDegreeSupport p (0 : MvPowerSeries (Fin 2) R) := fun _ _ ↦ by
  simp

/-- The identity `1` has `IsMulDegreeSupport p`. -/
theorem isMulDegreeSupport_one (p : ℕ) {R : Type*} [Semiring R] :
    IsMulDegreeSupport p (1 : MvPowerSeries (Fin 2) R) := fun d hd ↦ by
  rw [MvPowerSeries.coeff_one, ite_eq_right_iff]
  rintro rfl
  exact (hd (by simp)).elim

/-- Constant series `MvPowerSeries.C r` has `IsMulDegreeSupport p`. -/
theorem isMulDegreeSupport_C (p : ℕ) {R : Type*} [Semiring R] (r : R) :
    IsMulDegreeSupport p (MvPowerSeries.C r : MvPowerSeries (Fin 2) R) := fun d hd ↦ by
  rw [MvPowerSeries.coeff_C, ite_eq_right_iff]
  rintro rfl
  exact (hd (by simp)).elim

/-- Closure of `IsMulDegreeSupport p` under addition. -/
theorem IsMulDegreeSupport.add {p : ℕ} {R : Type*} [Semiring R]
    {F G : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F)
    (hG : IsMulDegreeSupport p G) : IsMulDegreeSupport p (F + G) := fun d hd ↦ by
  rw [map_add, hF.coeff_eq_zero hd, hG.coeff_eq_zero hd, add_zero]

/-- Closure of `IsMulDegreeSupport p` under negation. -/
theorem IsMulDegreeSupport.neg {p : ℕ} {R : Type*} [Ring R]
    {F : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F) :
    IsMulDegreeSupport p (-F) := fun d hd ↦ by
  rw [map_neg, hF.coeff_eq_zero hd, neg_zero]

/-- Closure of `IsMulDegreeSupport p` under subtraction. -/
theorem IsMulDegreeSupport.sub {p : ℕ} {R : Type*} [Ring R]
    {F G : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F)
    (hG : IsMulDegreeSupport p G) : IsMulDegreeSupport p (F - G) := fun d hd ↦ by
  rw [map_sub, hF.coeff_eq_zero hd, hG.coeff_eq_zero hd, sub_zero]

/-- Closure of `IsMulDegreeSupport p` under scalar multiplication. -/
theorem IsMulDegreeSupport.smul {p : ℕ} {A R : Type*} [Semiring A] [Semiring R]
    [Module A R] (a : A) {F : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F) :
    IsMulDegreeSupport p (a • F) := fun d hd ↦ by
  change a • F.coeff d = 0
  rw [hF.coeff_eq_zero hd, smul_zero]

/-- Closure of `IsMulDegreeSupport p` under multiplication. -/
theorem IsMulDegreeSupport.mul {p : ℕ} {R : Type*} [Semiring R]
    {F G : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F)
    (hG : IsMulDegreeSupport p G) : IsMulDegreeSupport p (F * G) := fun d hd ↦ by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  have hsum : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) = d 0 + d 1 := by
    have h0 : x.1 0 + x.2 0 = d 0 := congrArg (· 0) hx
    have h1 : x.1 1 + x.2 1 = d 1 := congrArg (· 1) hx
    omega
  by_cases hp1 : p ∣ (x.1 0 + x.1 1)
  · have hp2 : ¬ p ∣ (x.2 0 + x.2 1) := fun h2 ↦
      hd (by rw [← hsum]; exact Nat.dvd_add hp1 h2)
    rw [hG.coeff_eq_zero hp2, mul_zero]
  · rw [hF.coeff_eq_zero hp1, zero_mul]

/-- Closure of `IsMulDegreeSupport p` under natural-number powers. -/
theorem IsMulDegreeSupport.pow {p : ℕ} {R : Type*} [Semiring R]
    {F : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F) (n : ℕ) :
    IsMulDegreeSupport p (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMulDegreeSupport_one p
  | succ n ih => rw [pow_succ]; exact ih.mul hF

/-- Closure of `IsMulDegreeSupport p` under finite sums. -/
theorem IsMulDegreeSupport.sum {p : ℕ} {ι R : Type*} [Semiring R]
    {s : Finset ι} {f : ι → MvPowerSeries (Fin 2) R}
    (hf : ∀ i ∈ s, IsMulDegreeSupport p (f i)) :
    IsMulDegreeSupport p (∑ i ∈ s, f i) := fun d hd ↦ by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ (hf i hi).coeff_eq_zero hd

/-- Closure of `IsMulDegreeSupport p` under `MvPowerSeries.rescale`. -/
theorem IsMulDegreeSupport.rescale {p : ℕ} {R : Type*} [CommSemiring R] (a : Fin 2 → R)
    {F : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F) :
    IsMulDegreeSupport p (MvPowerSeries.rescale a F) := fun d hd ↦ by
  rw [MvPowerSeries.coeff_rescale, hF.coeff_eq_zero hd, mul_zero]

/-- Closure of `IsMulDegreeSupport p` under `MvPowerSeries.map`. -/
theorem IsMulDegreeSupport.map {p : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {F : MvPowerSeries (Fin 2) R} (hF : IsMulDegreeSupport p F) :
    IsMulDegreeSupport p (F.map f) := fun d hd ↦ by
  rw [MvPowerSeries.coeff_map, hF.coeff_eq_zero hd, map_zero]

/-- Pullback of `IsMulDegreeSupport p` along an injective ring homomorphism. -/
theorem IsMulDegreeSupport.of_map_injective {p : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    {f : R →+* S} (hf : Function.Injective f) {F : MvPowerSeries (Fin 2) R}
    (hF : IsMulDegreeSupport p (F.map f)) : IsMulDegreeSupport p F := fun d hd ↦
  hf (by rw [← MvPowerSeries.coeff_map, hF.coeff_eq_zero hd, map_zero])

/-- Closure of `IsMulDegreeSupport p` under multiplicative inverse in `MvPowerSeries (Fin 2) K`.
-/
theorem IsMulDegreeSupport.inv {p : ℕ} {K : Type*} [Field K]
    {F : MvPowerSeries (Fin 2) K} (hF : IsMulDegreeSupport p F) :
    IsMulDegreeSupport p F⁻¹ := by
  classical
  have hind : ∀ n : ℕ, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = n → ¬ p ∣ (d 0 + d 1) →
      F⁻¹.coeff d = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hdeg hndvd
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hndvd (by simp)
      rw [MvPowerSeries.coeff_inv, ite_eq_right_iff.mpr (fun h ↦ (hd0 h).elim),
        neg_mul, neg_eq_zero, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      split_ifs with hlt
      · have h0_eq : x.1 0 + x.2 0 = d 0 := congrArg (· 0) hx
        have h1_eq : x.1 1 + x.2 1 = d 1 := congrArg (· 1) hx
        have hne : x.2 ≠ d := hlt.ne
        have hlt_deg : x.2 0 + x.2 1 < d 0 + d 1 := by
          have hex : ∃ i : Fin 2, x.2 i ≠ d i := by
            by_contra! hall
            exact hne (Finsupp.ext hall)
          rcases hex with ⟨i, hi⟩
          fin_cases i
          · change x.2 0 ≠ d 0 at hi
            omega
          · change x.2 1 ≠ d 1 at hi
            omega
        have hsum : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) = d 0 + d 1 := by omega
        by_cases hp1 : p ∣ (x.1 0 + x.1 1)
        · have hp2 : ¬ p ∣ (x.2 0 + x.2 1) := fun h2 ↦
            hndvd (by rw [← hsum]; exact Nat.dvd_add hp1 h2)
          rw [ih (x.2 0 + x.2 1) (hdeg ▸ hlt_deg) x.2 rfl hp2, mul_zero]
        · rw [hF.coeff_eq_zero hp1, zero_mul]
      · rfl
  exact fun d hd ↦ hind (d 0 + d 1) d rfl hd

/-- Substituting `X 0 + X 1` into a univariate series whose non-`p`-multiples vanish yields
`IsMulDegreeSupport p`. -/
theorem isMulDegreeSupport_subst_add_of_coeff_eq_zero {p : ℕ} {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf : ∀ n, ¬ p ∣ n → f.coeff n = 0) :
    IsMulDegreeSupport p (f.subst (MvPowerSeries.X (0 : Fin 2) +
      MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R)) := fun d hd ↦ by
  rw [PowerSeries.coeff_subst_X_zero_add_X_one, hf (d 0 + d 1) hd, mul_zero]

/-- Substituting `X i` (`i : Fin 2`) into a univariate series whose non-`p`-multiples vanish
yields `IsMulDegreeSupport p`. -/
theorem isMulDegreeSupport_subst_X_of_coeff_eq_zero {p : ℕ} {R : Type*} [CommRing R]
    (i : Fin 2) {f : PowerSeries R} (hf : ∀ n, ¬ p ∣ n → f.coeff n = 0) :
    IsMulDegreeSupport p (f.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) :=
  fun d hd ↦ by
    classical
    rw [PowerSeries.coeff_subst_single]
    split_ifs with he
    · have hdeg : d 0 + d 1 = d i := by
        rw [he]
        fin_cases i <;> simp
      rw [hf (d i) (hdeg ▸ hd)]
    · rfl

/-- Substituting a bivariate series `Δ` with `Δ.constantCoeff = 0` and
`IsMulDegreeSupport p Δ` into any univariate power series preserves `IsMulDegreeSupport p`. -/
theorem IsMulDegreeSupport.subst {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {Δ : MvPowerSeries (Fin 2) S} (hΔ0 : Δ.constantCoeff = 0)
    (hΔ : IsMulDegreeSupport p Δ) (f : PowerSeries R) :
    IsMulDegreeSupport p (f.subst Δ) := fun d hd ↦ by
  rw [PowerSeries.coeff_subst_eq_sum_range_degree hΔ0 f d]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [(hΔ.pow n).coeff_eq_zero hd, smul_zero]

/-! ### The Weak Exponential Quotient `weakExpQuotient` -/

/-- The weak exponential quotient `(S(X + Y))⁻¹ * S(X) * S(Y)` in `K⟦X, Y⟧`. -/
noncomputable def weakExpQuotient {K : Type*} [Field K] (S : PowerSeries K) :
    MvPowerSeries (Fin 2) K :=
  (S.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)))⁻¹ *
    S.subst (MvPowerSeries.X (0 : Fin 2)) * S.subst (MvPowerSeries.X (1 : Fin 2))

/-- Definitional unfolding of `weakExpQuotient`. -/
theorem weakExpQuotient_def {K : Type*} [Field K] (S : PowerSeries K) :
    weakExpQuotient S =
      (S.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)))⁻¹ *
        S.subst (MvPowerSeries.X (0 : Fin 2)) * S.subst (MvPowerSeries.X (1 : Fin 2)) := by
  rfl

private lemma constantCoeff_X_zero_add_X_one (R : Type*) [CommSemiring R] :
    MvPowerSeries.constantCoeff
        (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) R) = 0 := by
  simp

private lemma constantCoeff_subst_X_zero_add_X_one {R : Type*} [CommRing R]
    (f : PowerSeries R) :
    (f.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
      MvPowerSeries (Fin 2) R)).constantCoeff = f.constantCoeff := by
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X_zero_add_X_one R),
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Constant term of `weakExpQuotient S`. -/
@[simp, grind =]
theorem constantCoeff_weakExpQuotient {K : Type*} [Field K] (S : PowerSeries K) :
    (weakExpQuotient S).constantCoeff =
      (S.constantCoeff)⁻¹ * S.constantCoeff * S.constantCoeff := by
  rw [weakExpQuotient_def, map_mul, map_mul, MvPowerSeries.constantCoeff_inv,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X_zero_add_X_one K),
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Constant term of `weakExpQuotient S` when `S.constantCoeff ≠ 0`. -/
theorem constantCoeff_weakExpQuotient_of_ne_zero {K : Type*} [Field K]
    {S : PowerSeries K} (hS : S.constantCoeff ≠ 0) :
    (weakExpQuotient S).constantCoeff = S.constantCoeff := by
  rw [constantCoeff_weakExpQuotient, inv_mul_cancel₀ hS, one_mul]

/-- Constant term of `weakExpQuotient S` is `1` when `S.constantCoeff = 1`. -/
theorem constantCoeff_weakExpQuotient_eq_one {K : Type*} [Field K]
    {S : PowerSeries K} (hS : S.constantCoeff = 1) :
    (weakExpQuotient S).constantCoeff = 1 := by
  simp [hS]

/-- `weakExpQuotient 0 = 0`. -/
theorem weakExpQuotient_zero {K : Type*} [Field K] :
    weakExpQuotient (0 : PowerSeries K) = 0 := by
  rw [weakExpQuotient_def, PowerSeries.subst_zero, MvPowerSeries.zero_inv, zero_mul, zero_mul]

/-- `weakExpQuotient 1 = 1`. -/
theorem weakExpQuotient_one {K : Type*} [Field K] :
    weakExpQuotient (1 : PowerSeries K) = 1 := by
  rw [weakExpQuotient_def, PowerSeries.subst_one, PowerSeries.subst_one,
    PowerSeries.subst_one, inv_one, one_mul, one_mul]

private lemma hasSubst_X_fin2 (R : Type*) [CommRing R] (i : Fin 2) :
    PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
  PowerSeries.HasSubst.X i

private lemma hasSubst_X_zero_add_X_one (R : Type*) [CommRing R] :
    PowerSeries.HasSubst
      (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) R) :=
  (PowerSeries.HasSubst.X (0 : Fin 2)).add (PowerSeries.HasSubst.X (1 : Fin 2))

/-- Multiplicativity of `weakExpQuotient`: `weakExpQuotient (S * T) = weakExpQuotient S *
weakExpQuotient T`. -/
theorem weakExpQuotient_mul {K : Type*} [Field K] (S T : PowerSeries K) :
    weakExpQuotient (S * T) = weakExpQuotient S * weakExpQuotient T := by
  rw [weakExpQuotient_def, weakExpQuotient_def, weakExpQuotient_def,
    PowerSeries.subst_mul (hasSubst_X_zero_add_X_one K),
    PowerSeries.subst_mul (hasSubst_X_fin2 K 0),
    PowerSeries.subst_mul (hasSubst_X_fin2 K 1),
    MvPowerSeries.mul_inv_rev]
  ring

/-- Inversion compatibility: `weakExpQuotient S⁻¹ = (weakExpQuotient S)⁻¹`. -/
theorem weakExpQuotient_inv {K : Type*} [Field K] (S : PowerSeries K) :
    weakExpQuotient S⁻¹ = (weakExpQuotient S)⁻¹ := by
  by_cases hS : S.constantCoeff = 0
  · have hW0 : (weakExpQuotient S).constantCoeff = 0 := by simp [hS]
    rw [PowerSeries.inv_eq_zero.mpr hS, weakExpQuotient_zero,
      MvPowerSeries.inv_eq_zero.mpr hW0]
  · have hWne : (weakExpQuotient S).constantCoeff ≠ 0 := by
      rwa [constantCoeff_weakExpQuotient_of_ne_zero hS]
    refine (MvPowerSeries.eq_inv_iff_mul_eq_one hWne).mpr ?_
    rw [← weakExpQuotient_mul, PowerSeries.inv_mul_cancel S hS, weakExpQuotient_one]

private lemma mvPowerSeries_rescale_inv {K : Type*} [Field K] {σ : Type*} (a : σ → K)
    (f : MvPowerSeries σ K) :
    MvPowerSeries.rescale a f⁻¹ = (MvPowerSeries.rescale a f)⁻¹ := by
  have hconst : (MvPowerSeries.rescale a f).constantCoeff = f.constantCoeff := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale]
    simp [Finsupp.prod]
  by_cases h0 : f.constantCoeff = 0
  · rw [MvPowerSeries.inv_eq_zero.mpr h0, map_zero,
      MvPowerSeries.inv_eq_zero.mpr (hconst ▸ h0)]
  · refine (MvPowerSeries.eq_inv_iff_mul_eq_one (hconst ▸ h0)).mpr ?_
    rw [← map_mul, MvPowerSeries.inv_mul_cancel f h0, map_one]

/-- Rescaling compatibility: `weakExpQuotient (PowerSeries.rescale c S)` equals
`MvPowerSeries.rescale (Function.const (Fin 2) c) (weakExpQuotient S)`. -/
theorem weakExpQuotient_rescale {K : Type*} [Field K] (c : K) (S : PowerSeries K) :
    weakExpQuotient (PowerSeries.rescale c S) =
      MvPowerSeries.rescale (Function.const (Fin 2) c) (weakExpQuotient S) := by
  have hlin_add : ∀ d ∈ Function.support
      (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) K),
      d.degree = 1 := by
    intro d hd
    have hd' : (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) K).coeff d ≠ 0 := by
      rw [MvPowerSeries.coeff_apply]
      exact hd
    rw [map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X] at hd'
    by_cases h0 : d = Finsupp.single (0 : Fin 2) 1
    · simp [h0]
    · by_cases h1 : d = Finsupp.single (1 : Fin 2) 1
      · simp [h1]
      · simp [h0, h1] at hd'
  have hlin_X : ∀ i : Fin 2, ∀ d ∈ Function.support
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) K), d.degree = 1 := by
    intro i d hd
    have hd' : (MvPowerSeries.X i : MvPowerSeries (Fin 2) K).coeff d ≠ 0 := by
      rw [MvPowerSeries.coeff_apply]
      exact hd
    rw [MvPowerSeries.coeff_X] at hd'
    by_cases hi : d = Finsupp.single i 1
    · simp [hi]
    · simp [hi] at hd'
  rw [weakExpQuotient_def,
    PowerSeries.subst_rescale_of_degree_eq_one c _ hlin_add S,
    PowerSeries.subst_rescale_of_degree_eq_one c _ (hlin_X 0) S,
    PowerSeries.subst_rescale_of_degree_eq_one c _ (hlin_X 1) S,
    ← mvPowerSeries_rescale_inv, ← map_mul, ← map_mul, ← weakExpQuotient_def]

/-- Rescaling preserves `IsMulDegreeSupport p` of `weakExpQuotient`. -/
theorem IsMulDegreeSupport.weakExpQuotient_rescale {p : ℕ} {K : Type*} [Field K] (c : K)
    {S : PowerSeries K} (hS : IsMulDegreeSupport p (weakExpQuotient S)) :
    IsMulDegreeSupport p (weakExpQuotient (PowerSeries.rescale c S)) := by
  rw [_root_.Papers.arxiv_2308_14736.weakExpQuotient_rescale]
  exact hS.rescale _

/-- If `G.coeff n = 0` whenever `¬ p ∣ n`, then `weakExpQuotient G` has `IsMulDegreeSupport p`.
-/
theorem isMulDegreeSupport_weakExpQuotient_of_coeff_eq_zero {p : ℕ} {K : Type*} [Field K]
    {G : PowerSeries K} (hG : ∀ n, ¬ p ∣ n → G.coeff n = 0) :
    IsMulDegreeSupport p (weakExpQuotient G) := by
  rw [weakExpQuotient_def]
  exact ((isMulDegreeSupport_subst_add_of_coeff_eq_zero hG).inv.mul
    (isMulDegreeSupport_subst_X_of_coeff_eq_zero 0 hG)).mul
    (isMulDegreeSupport_subst_X_of_coeff_eq_zero 1 hG)

/-- Any `p`-expanded series `PowerSeries.expand p hp G` has `IsMulDegreeSupport p` on its weak
exponential quotient. -/
theorem weakExpQuotient_expand {p : ℕ} {K : Type*} [Field K] (hp : p ≠ 0)
    (G : PowerSeries K) :
    IsMulDegreeSupport p (weakExpQuotient (PowerSeries.expand p hp G)) :=
  isMulDegreeSupport_weakExpQuotient_of_coeff_eq_zero fun _ hn ↦
    PowerSeries.coeff_expand_of_not_dvd p hp G hn

/-! ### Weak Functional Equation for `artinHasseMod` (`\eqref{eq:Ep_fe}`) -/

private lemma exp_subst_X_zero_add_X_one :
    (PowerSeries.exp ℚ).subst
        (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) ℚ) =
      (PowerSeries.exp ℚ).subst (MvPowerSeries.X (0 : Fin 2)) *
        (PowerSeries.exp ℚ).subst (MvPowerSeries.X (1 : Fin 2)) := by
  ext e
  rw [PowerSeries.coeff_subst_X_zero_add_X_one, PowerSeries.coeff_subst_X_zero_subst_mul_X_one,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hfac : ((e 0 + e 1).choose (e 0) * (e 0).factorial * (e 1).factorial : ℚ) =
      ((e 0 + e 1).factorial : ℚ) := by
    exact_mod_cast (by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1)))
  have hne0 : ((e 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne1 : ((e 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne01 : ((e 0 + e 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  linear_combination hfac

private lemma exp_subst_add {τ : Type*} {u v : MvPowerSeries τ ℚ}
    (hu : u.constantCoeff = 0) (hv : v.constantCoeff = 0) :
    (PowerSeries.exp ℚ).subst (u + v) =
      (PowerSeries.exp ℚ).subst u * (PowerSeries.exp ℚ).subst v := by
  let b : Fin 2 → MvPowerSeries τ ℚ := ![u, v]
  have hb : MvPowerSeries.HasSubst b :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (Fin.forall_fin_two.mpr ⟨hu, hv⟩)
  have h := congrArg (MvPowerSeries.subst b) exp_subst_X_zero_add_X_one
  have hadd : MvPowerSeries.subst b
      ((PowerSeries.exp ℚ).subst (MvPowerSeries.X (0 : Fin 2) +
        MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ)) =
      (PowerSeries.exp ℚ).subst (u + v) := by
    rw [PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (hasSubst_X_zero_add_X_one ℚ).const hb,
      MvPowerSeries.subst_add hb, MvPowerSeries.subst_X hb, MvPowerSeries.subst_X hb,
      ← PowerSeries.subst_def]
    rfl
  have hmul : MvPowerSeries.subst b
      ((PowerSeries.exp ℚ).subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) *
        (PowerSeries.exp ℚ).subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ)) =
      (PowerSeries.exp ℚ).subst u * (PowerSeries.exp ℚ).subst v := by
    rw [MvPowerSeries.subst_mul hb, PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (hasSubst_X_fin2 ℚ 0).const hb,
      MvPowerSeries.subst_comp_subst_apply (hasSubst_X_fin2 ℚ 1).const hb,
      MvPowerSeries.subst_X hb, MvPowerSeries.subst_X hb,
      ← PowerSeries.subst_def, ← PowerSeries.subst_def]
    rfl
  rw [hadd, hmul] at h
  exact h

/-- For `¬ p ∣ n`, the `n`-th coefficient of `artinHasseTailLogQ p` vanishes. -/
theorem coeff_artinHasseTailLogQ_eq_zero_of_not_dvd {p n : ℕ} (hn : ¬ p ∣ n) :
    (artinHasseTailLogQ p).coeff n = 0 := by
  rw [coeff_artinHasseTailLogQ, ite_eq_right_iff]
  rintro ⟨hn1, hpow⟩
  have hlog : Nat.log p n ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hpow; omega
  exact (hn (hpow ▸ dvd_pow_self p hlog)).elim

private lemma artinHasseSeries_subst_mul_eq (p : ℕ) [hp : Fact p.Prime] :
    ∃ Δ : MvPowerSeries (Fin 2) ℚ,
      IsMulDegreeSupport p Δ ∧ Δ.constantCoeff = 0 ∧
        (Dwork.artinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2)) *
            (Dwork.artinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2)) =
          (Dwork.artinHasseSeries p).subst
              (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) *
            (PowerSeries.exp ℚ).subst Δ := by
  let L := artinHasseLogQ p
  let Lt := artinHasseTailLogQ p
  let Δ : MvPowerSeries (Fin 2) ℚ :=
    Lt.subst (MvPowerSeries.X (0 : Fin 2)) + Lt.subst (MvPowerSeries.X (1 : Fin 2)) -
      Lt.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2))
  have hΔ_supp : IsMulDegreeSupport p Δ :=
    ((isMulDegreeSupport_subst_X_of_coeff_eq_zero 0
      (fun _ ↦ coeff_artinHasseTailLogQ_eq_zero_of_not_dvd)).add
      (isMulDegreeSupport_subst_X_of_coeff_eq_zero 1
        (fun _ ↦ coeff_artinHasseTailLogQ_eq_zero_of_not_dvd))).sub
      (isMulDegreeSupport_subst_add_of_coeff_eq_zero
        (fun _ ↦ coeff_artinHasseTailLogQ_eq_zero_of_not_dvd))
  have hΔ0 : Δ.constantCoeff = 0 := by
    dsimp [Δ]
    rw [map_sub, map_add, constantCoeff_subst_X_zero_add_X_one,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
      constantCoeff_artinHasseTailLogQ, map_zero, add_zero, sub_self]
  have hL_eq : L = PowerSeries.X + Lt := by
    dsimp [L, Lt]; rw [artinHasseTailLogQ_def]; ring
  have hL_subst : ∀ a : MvPowerSeries (Fin 2) ℚ, PowerSeries.HasSubst a →
      L.subst a = a + Lt.subst a := fun a ha ↦ by
    rw [hL_eq, PowerSeries.subst_add ha, PowerSeries.subst_X ha]
  have hL_sum :
      L.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) +
          L.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ) =
        L.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) ℚ) + Δ := by
    rw [hL_subst _ (hasSubst_X_fin2 ℚ 0), hL_subst _ (hasSubst_X_fin2 ℚ 1),
      hL_subst _ (hasSubst_X_zero_add_X_one ℚ)]
    dsimp [Δ]; ring
  have hL0 : PowerSeries.HasSubst L := .of_constantCoeff_zero (constantCoeff_artinHasseLogQ p)
  have hL_c0 :
      (L.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ)).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
      constantCoeff_artinHasseLogQ, map_zero]
  have hL_c1 :
      (L.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ)).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
      constantCoeff_artinHasseLogQ, map_zero]
  have hL_c01 :
      (L.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) ℚ)).constantCoeff = 0 := by
    rw [constantCoeff_subst_X_zero_add_X_one, constantCoeff_artinHasseLogQ]
  refine ⟨Δ, hΔ_supp, hΔ0, ?_⟩
  rw [artinHasseSeries_eq_subst_exp hp.out.one_lt,
    PowerSeries.subst_comp_subst_apply hL0 (hasSubst_X_fin2 ℚ 0),
    PowerSeries.subst_comp_subst_apply hL0 (hasSubst_X_fin2 ℚ 1),
    PowerSeries.subst_comp_subst_apply hL0 (hasSubst_X_zero_add_X_one ℚ),
    ← exp_subst_add hL_c0 hL_c1, hL_sum, exp_subst_add hL_c01 hΔ0]

/-- **Weak functional equation (`\eqref{eq:Ep_fe}`)**: `weakExpQuotient (artinHasseMod p)`
is supported on monomials whose total degree is divisible by `p`. -/
theorem isMulDegreeSupport_weakExpQuotient_artinHasseMod (p : ℕ) [Fact p.Prime] :
    IsMulDegreeSupport p (weakExpQuotient (artinHasseMod p)) := by
  obtain ⟨Δ, hΔ_supp, hΔ0, hQ_eq⟩ := artinHasseSeries_subst_mul_eq p
  have hExp_supp : IsMulDegreeSupport p ((PowerSeries.exp ℚ).subst Δ) :=
    hΔ_supp.subst hΔ0 (PowerSeries.exp ℚ)
  let A_zp := (padicArtinHasseSeries p).subst
    (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p])
  have hA_zp_c : A_zp.constantCoeff = 1 := by
    dsimp [A_zp]
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X_zero_add_X_one _),
      constantCoeff_padicArtinHasseSeries, map_one]
  have hA_unit : IsUnit A_zp := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hA_zp_c]
    exact isUnit_one
  let u := hA_unit.unit
  let Q_zp : MvPowerSeries (Fin 2) ℤ_[p] :=
    (padicArtinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2)) *
      (padicArtinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2)) *
      (↑u⁻¹ : MvPowerSeries (Fin 2) ℤ_[p])
  have hQ_zp_eq : A_zp * Q_zp =
      (padicArtinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2)) *
        (padicArtinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2)) := by
    dsimp [Q_zp]
    calc
      A_zp * ((padicArtinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2)) *
          (padicArtinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2)) * ↑u⁻¹)
          = (padicArtinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2)) *
              (padicArtinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2)) * (↑u * ↑u⁻¹) := by
            rw [IsUnit.unit_spec]
            ring
      _ = (padicArtinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2)) *
            (padicArtinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hmap_subst : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
      (g : PowerSeries R),
      ((g.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R)).map f =
          (g.map f).subst (MvPowerSeries.X (0 : Fin 2)) ∧
        (g.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R)).map f =
          (g.map f).subst (MvPowerSeries.X (1 : Fin 2)) ∧
        (g.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) R)).map f =
          (g.map f).subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2))) := by
    intro R S _ _ f g
    refine ⟨?_, ?_, ?_⟩
    · rw [PowerSeries.map_subst (hasSubst_X_fin2 R 0), MvPowerSeries.map_X]
    · rw [PowerSeries.map_subst (hasSubst_X_fin2 R 1), MvPowerSeries.map_X]
    · rw [PowerSeries.map_subst (hasSubst_X_zero_add_X_one R), map_add, MvPowerSeries.map_X,
        MvPowerSeries.map_X]
  let ι_zp : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  let ι_q : ℚ →+* ℚ_[p] := algebraMap ℚ ℚ_[p]
  have hQ_qp : Q_zp.map ι_zp = ((PowerSeries.exp ℚ).subst Δ).map ι_q := by
    have hq := congrArg (MvPowerSeries.map ι_q) hQ_eq
    rcases hmap_subst ι_zp (padicArtinHasseSeries p) with ⟨hz0, hz1, hz01⟩
    rcases hmap_subst ι_q (Dwork.artinHasseSeries p) with ⟨hq0, hq1, hq01⟩
    have hAH_map := map_algebraMap_padicArtinHasseSeries p
    have hz : A_zp.map ι_zp * Q_zp.map ι_zp =
        A_zp.map ι_zp * (((PowerSeries.exp ℚ).subst Δ).map ι_q) := by
      calc
        A_zp.map ι_zp * Q_zp.map ι_zp
            = MvPowerSeries.map ι_zp (A_zp * Q_zp) := (map_mul _ _ _).symm
        _ = MvPowerSeries.map ι_zp
              ((padicArtinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2)) *
                (padicArtinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2))) := by
              rw [hQ_zp_eq]
        _ = MvPowerSeries.map ι_zp
                ((padicArtinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2))) *
              MvPowerSeries.map ι_zp
                ((padicArtinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2))) :=
              map_mul _ _ _
        _ = A_zp.map ι_zp * (((PowerSeries.exp ℚ).subst Δ).map ι_q) := by
              rw [hz0, hz1, hAH_map, ← hq0, ← hq1, ← map_mul, hq, map_mul, hq01,
                ← hAH_map, ← hz01]
    have hmul_inv : ((↑u⁻¹ : MvPowerSeries (Fin 2) ℤ_[p]).map ι_zp) * (A_zp.map ι_zp) = 1 := by
      rw [← map_mul, ← IsUnit.unit_spec hA_unit, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, map_one]
    have hcancel := congrArg (((↑u⁻¹ : MvPowerSeries (Fin 2) ℤ_[p]).map ι_zp) * ·) hz
    simpa [← mul_assoc, hmul_inv, one_mul] using hcancel
  have hQ_zp_supp : IsMulDegreeSupport p Q_zp := by
    refine IsMulDegreeSupport.of_map_injective (f := ι_zp) (fun x y h ↦ PadicInt.ext ?_) ?_
    · simpa [ι_zp, PadicInt.algebraMap_apply] using h
    · rw [hQ_qp]
      exact hExp_supp.map ι_q
  let π : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have hW_eq : Q_zp.map π = weakExpQuotient (artinHasseMod p) := by
    rcases hmap_subst π (padicArtinHasseSeries p) with ⟨hp0, hp1, hp01⟩
    have hz : (artinHasseMod p).subst
          (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) (ZMod p)) * Q_zp.map π =
        (artinHasseMod p).subst (MvPowerSeries.X (0 : Fin 2)) *
          (artinHasseMod p).subst (MvPowerSeries.X (1 : Fin 2)) := by
      calc
        (artinHasseMod p).subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
              MvPowerSeries (Fin 2) (ZMod p)) * Q_zp.map π
            = A_zp.map π * Q_zp.map π := by
              dsimp [A_zp]
              rw [hp01, ← artinHasseMod_def]
        _ = MvPowerSeries.map π (A_zp * Q_zp) := (map_mul _ _ _).symm
        _ = MvPowerSeries.map π
              ((padicArtinHasseSeries p).subst (MvPowerSeries.X (0 : Fin 2)) *
                (padicArtinHasseSeries p).subst (MvPowerSeries.X (1 : Fin 2))) := by
              rw [hQ_zp_eq]
        _ = (artinHasseMod p).subst (MvPowerSeries.X (0 : Fin 2)) *
              (artinHasseMod p).subst (MvPowerSeries.X (1 : Fin 2)) := by
              rw [map_mul, hp0, hp1, ← artinHasseMod_def]
    have hmod_c :
        ((artinHasseMod p).subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) (ZMod p))).constantCoeff ≠ 0 := by
      rw [constantCoeff_subst_X_zero_add_X_one, constantCoeff_artinHasseMod]
      exact one_ne_zero
    have hz' := congrArg (((artinHasseMod p).subst (MvPowerSeries.X (0 : Fin 2) +
      MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) (ZMod p)))⁻¹ * ·) hz
    rw [← mul_assoc, MvPowerSeries.inv_mul_cancel _ hmod_c, one_mul] at hz'
    rw [weakExpQuotient_def, mul_assoc]
    exact hz'
  rw [← hW_eq]
  exact hQ_zp_supp.map π

/-- **Product form of `\eqref{eq:Ep_fe}`**:
`E_p(X) E_p(Y) = E_p(X + Y) (1 + R)` for some `R ∈ 𝔽_p⟦X, Y⟧` with zero constant term and
only terms of total degree divisible by `p`. -/
theorem artinHasseMod_weak_functional_eq (p : ℕ) [Fact p.Prime] :
    ∃ R : MvPowerSeries (Fin 2) (ZMod p),
      R.constantCoeff = 0 ∧
      IsMulDegreeSupport p R ∧
      (artinHasseMod p).subst (MvPowerSeries.X (0 : Fin 2)) *
          (artinHasseMod p).subst (MvPowerSeries.X (1 : Fin 2)) =
        (artinHasseMod p).subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) *
          (1 + R) := by
  refine ⟨weakExpQuotient (artinHasseMod p) - 1, ?_, ?_, ?_⟩
  · rw [map_sub, constantCoeff_weakExpQuotient_eq_one (constantCoeff_artinHasseMod p),
      map_one, sub_self]
  · exact (isMulDegreeSupport_weakExpQuotient_artinHasseMod p).sub (isMulDegreeSupport_one p)
  · have hmod_c :
        ((artinHasseMod p).subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) (ZMod p))).constantCoeff ≠ 0 := by
      rw [constantCoeff_subst_X_zero_add_X_one, constantCoeff_artinHasseMod]
      exact one_ne_zero
    rw [add_sub_cancel, weakExpQuotient_def, ← mul_assoc, ← mul_assoc,
      MvPowerSeries.mul_inv_cancel _ hmod_c, one_mul]

/-! ### Mattarei's Exponential Characterization (`\label{thm:mat_exp}`) -/

private lemma coeff_mul_of_lt_eq_zero {K : Type*} [Field K] {A B : PowerSeries K}
    (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1) {m : ℕ} (hm : 1 ≤ m)
    (hAlt : ∀ j, 1 ≤ j → j < m → A.coeff j = 0) :
    (A * B).coeff m = A.coeff m + B.coeff m := by
  rw [PowerSeries.coeff_mul,
    ← Finset.add_sum_erase _ _ ((Finset.mem_antidiagonal (a := (0, m))).mpr (zero_add m))]
  have hmem : (m, 0) ∈ (Finset.antidiagonal m).erase (0, m) :=
    Finset.mem_erase.mpr ⟨fun h ↦ by cases h; omega,
      (Finset.mem_antidiagonal (a := (m, 0))).mpr (add_zero m)⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ x ∈ ((Finset.antidiagonal m).erase (0, m)).erase (m, 0),
      A.coeff x.1 * B.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_antidiagonal] at hx
    obtain ⟨hxm, hx0, hsum⟩ := hx
    have h1 : 1 ≤ x.1 := by
      by_contra! h
      exact hx0 (Prod.ext (by omega) (by omega))
    have hlt : x.1 < m := by
      by_contra! h
      exact hxm (Prod.ext (by omega) (by omega))
    rw [hAlt x.1 h1 hlt, zero_mul]
  rw [hrest, add_zero, hA0, one_mul, hB0, mul_one, add_comm]

private lemma mvCoeff_mul_of_middle_eq_zero {K : Type*} [Field K]
    {A B : MvPowerSeries (Fin 2) K} (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    {d : Fin 2 →₀ ℕ} (hd : d ≠ 0)
    (hAmid : ∀ e : Fin 2 →₀ ℕ, e ≠ 0 → e ≠ d → e ≤ d → A.coeff e = 0) :
    (A * B).coeff d = A.coeff d + B.coeff d := by
  classical
  rw [MvPowerSeries.coeff_mul,
    ← Finset.add_sum_erase _ _ ((Finset.mem_antidiagonal (a := (0, d))).mpr (zero_add d))]
  have hmem : (d, 0) ∈ (Finset.antidiagonal d).erase (0, d) :=
    Finset.mem_erase.mpr ⟨fun h ↦ hd (congrArg Prod.fst h),
      (Finset.mem_antidiagonal (a := (d, 0))).mpr (add_zero d)⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ x ∈ ((Finset.antidiagonal d).erase (0, d)).erase (d, 0),
      A.coeff x.1 * B.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_antidiagonal] at hx
    obtain ⟨hxd, hx0, hsum⟩ := hx
    have hx1_ne0 : x.1 ≠ 0 := fun h ↦ hx0 (Prod.ext h (by simpa [h] using hsum))
    have hx1_ned : x.1 ≠ d := fun h ↦ hxd (Prod.ext h (by
      have := hsum; rw [h] at this; exact add_left_cancel (this.trans (add_zero d).symm)))
    have hx1_le : x.1 ≤ d := fun i ↦ by
      have : x.1 i + x.2 i = d i := congrArg (· i) hsum
      omega
    rw [hAmid x.1 hx1_ne0 hx1_ned hx1_le, zero_mul]
  rw [hrest, add_zero, hA0, one_mul, hB0, mul_one, add_comm]

/-- **Mattarei's exponential characterization (`\label{thm:mat_exp}`)**:
a series `S ∈ 1 + X𝔽_p⟦X⟧` satisfies `IsMulDegreeSupport p (weakExpQuotient S)` if and only if
`S(X) = E_p(c X) * G(X^p)` for some `c ∈ 𝔽_p` and `G ∈ 1 + X𝔽_p⟦X⟧`. -/
theorem mat_exponential_iff (p : ℕ) [hp : Fact p.Prime] {S : PowerSeries (ZMod p)}
    (hS : S.constantCoeff = 1) :
    IsMulDegreeSupport p (weakExpQuotient S) ↔
      ∃ (c : ZMod p) (G : PowerSeries (ZMod p)),
        G.constantCoeff = 1 ∧
          S = PowerSeries.rescale c (artinHasseMod p) *
            PowerSeries.expand p hp.out.ne_zero G := by
  constructor
  · intro hWS
    let c := S.coeff 1
    let E_c := PowerSeries.rescale c (artinHasseMod p)
    have hEc0 : E_c.constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [E_c, PowerSeries.coeff_rescale, coeff_zero_artinHasseMod]
    have hEc_coeff0 : E_c.coeff 0 = 1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hEc1 : E_c.coeff 1 = c := by
      simp [E_c, PowerSeries.coeff_rescale, coeff_one_artinHasseMod]
    have hWEc : IsMulDegreeSupport p (weakExpQuotient E_c) :=
      (isMulDegreeSupport_weakExpQuotient_artinHasseMod p).weakExpQuotient_rescale c
    let F := S * E_c⁻¹
    have hF0 : F.constantCoeff = 1 := by
      dsimp [F]; rw [map_mul, PowerSeries.constantCoeff_inv, hS, hEc0, inv_one, mul_one]
    have hF_coeff0 : F.coeff 0 = 1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hFE_eq : F * E_c = S := by
      dsimp [F]
      rw [mul_assoc, PowerSeries.inv_mul_cancel E_c (by rw [hEc0]; exact one_ne_zero), mul_one]
    have hF1 : F.coeff 1 = 0 := by
      have h1 := congrArg (PowerSeries.coeff 1) hFE_eq
      rw [coeff_mul_of_lt_eq_zero hF_coeff0 hEc_coeff0 le_rfl (fun _ _ _ ↦ by omega),
        hEc1] at h1
      exact add_right_cancel (h1.trans (zero_add c).symm)
    have hWF : IsMulDegreeSupport p (weakExpQuotient F) := by
      dsimp [F]; rw [weakExpQuotient_mul, weakExpQuotient_inv]; exact hWS.mul hWEc.inv
    have hF_all : ∀ n, ¬ p ∣ n → F.coeff n = 0 := by
      by_contra! hex
      let k := Nat.find hex
      have hk_ndvd : ¬ p ∣ k := (Nat.find_spec hex).1
      have hk_coeff : F.coeff k ≠ 0 := (Nat.find_spec hex).2
      have hk_min : ∀ m < k, ¬ p ∣ m → F.coeff m = 0 := fun m hm hnd ↦
        not_not.mp fun hne ↦ Nat.find_min hex hm ⟨hnd, hne⟩
      have hk2 : 2 ≤ k := by
        have hk0 : k ≠ 0 := fun h ↦ hk_ndvd (h ▸ dvd_zero p)
        have hk1 : k ≠ 1 := fun h ↦ hk_coeff (h ▸ hF1)
        omega
      let G₀ := PowerSeries.cartier (ZMod p) p 0 F
      let E₀ := PowerSeries.expand p hp.out.ne_zero G₀
      let R := F * E₀⁻¹
      have hG0_c : G₀.constantCoeff = 1 := by rw [PowerSeries.constantCoeff_cartier, hF_coeff0]
      have hE0_c : E₀.constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, hG0_c]
      have hE0_coeff0 : E₀.coeff 0 = 1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hR_c : R.constantCoeff = 1 := by
        dsimp [R]; rw [map_mul, PowerSeries.constantCoeff_inv, hF0, hE0_c, inv_one, mul_one]
      have hR_coeff0 : R.coeff 0 = 1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hRE0 : R * E₀ = F := by
        dsimp [R]
        rw [mul_assoc, PowerSeries.inv_mul_cancel E₀ (by rw [hE0_c]; exact one_ne_zero), mul_one]
      have hE0_coeff : ∀ m, E₀.coeff m = if p ∣ m then F.coeff m else 0 := fun m ↦ by
        dsimp [E₀, G₀]; rw [PowerSeries.coeff_expand, PowerSeries.coeff_cartier, add_zero]
        split_ifs with hd
        · rw [Nat.mul_div_cancel' hd]
        · rfl
      have hE0_lt : ∀ m < k, E₀.coeff m = F.coeff m := fun m hm ↦ by
        rw [hE0_coeff]; split_ifs with hd <;> [rfl; exact (hk_min m hm hd).symm]
      have hE0_k : E₀.coeff k = 0 := by
        rw [hE0_coeff, ite_eq_right_iff.mpr fun h ↦ (hk_ndvd h).elim]
      have hR_lt : ∀ m, 1 ≤ m → m < k → R.coeff m = 0 := fun m ↦ by
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm1 hmk
          have hm := congrArg (PowerSeries.coeff m) hRE0
          rw [coeff_mul_of_lt_eq_zero hR_coeff0 hE0_coeff0 hm1
              (fun j hj1 hjm ↦ ih j hjm hj1 (hjm.trans hmk)),
            hE0_lt m hmk] at hm
          exact add_right_cancel (hm.trans (zero_add _).symm)
      have hRk : R.coeff k = F.coeff k := by
        have hk := congrArg (PowerSeries.coeff k) hRE0
        rw [coeff_mul_of_lt_eq_zero hR_coeff0 hE0_coeff0 (by omega) hR_lt,
          hE0_k, add_zero] at hk
        exact hk
      have hWR : IsMulDegreeSupport p (weakExpQuotient R) := by
        dsimp [R]; rw [weakExpQuotient_mul, weakExpQuotient_inv]
        exact hWF.mul (weakExpQuotient_expand hp.out.ne_zero G₀).inv
      let W := weakExpQuotient R
      let d : Fin 2 →₀ ℕ :=
        Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (k - 1)
      have hd0 : d 0 = 1 := by simp [d]
      have hd1 : d 1 = k - 1 := by simp [d]
      have hd_sum : d 0 + d 1 = k := by rw [hd0, hd1]; omega
      have hd_ne0 : d ≠ 0 := fun h ↦ by have h0 : d 0 = 0 := h ▸ rfl; omega
      have hW0 : W.coeff 0 = 1 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_weakExpQuotient_eq_one hR_c]
      have hR_add_0 : (R.subst (MvPowerSeries.X (0 : Fin 2) +
          MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) (ZMod p))).coeff 0 = 1 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_subst_X_zero_add_X_one, hR_c]
      have hR_add_mid : ∀ e : Fin 2 →₀ ℕ, e ≠ 0 → e ≠ d → e ≤ d →
          (R.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) (ZMod p))).coeff e = 0 := by
        intro e he0 hed hle
        rw [PowerSeries.coeff_subst_X_zero_add_X_one]
        have he1 : 1 ≤ e 0 + e 1 := by
          by_contra! h
          refine he0 (Finsupp.ext fun i ↦ ?_)
          fin_cases i <;> [change e 0 = 0; change e 1 = 0] <;> omega
        have hek : e 0 + e 1 < k := by
          have hex_lt : ∃ i : Fin 2, e i < d i := by
            by_contra! hall
            exact hed (Finsupp.ext fun i ↦ le_antisymm (hle i) (hall i))
          have hle0 : e 0 ≤ d 0 := hle 0
          have hle1 : e 1 ≤ d 1 := hle 1
          rcases hex_lt with ⟨i, hi⟩
          fin_cases i <;> [change e 0 < d 0 at hi; change e 1 < d 1 at hi] <;> omega
        rw [hR_lt (e 0 + e 1) he1 hek, mul_zero]
      have hW_mul_eq : R.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) (ZMod p)) * W =
          R.subst (MvPowerSeries.X (0 : Fin 2)) * R.subst (MvPowerSeries.X (1 : Fin 2)) := by
        dsimp [W]
        rw [weakExpQuotient_def, ← mul_assoc, ← mul_assoc,
          MvPowerSeries.mul_inv_cancel _ (by
            rw [constantCoeff_subst_X_zero_add_X_one, hR_c]; exact one_ne_zero), one_mul]
      have hcoeff_d := congrArg (MvPowerSeries.coeff d) hW_mul_eq
      rw [mvCoeff_mul_of_middle_eq_zero hR_add_0 hW0 hd_ne0 hR_add_mid,
        PowerSeries.coeff_subst_X_zero_subst_mul_X_one, hd0, hR_lt 1 (by omega) (by omega),
        zero_mul, PowerSeries.coeff_subst_X_zero_add_X_one, hd_sum, hd0, Nat.choose_one_right,
        hRk, hWR.coeff_eq_zero (hd_sum ▸ hk_ndvd), add_zero] at hcoeff_d
      have hk_ne_mod : (k : ZMod p) ≠ 0 := fun h0 ↦
        hk_ndvd ((ZMod.natCast_eq_zero_iff k p).mp h0)
      exact hk_coeff (mul_left_cancel₀ hk_ne_mod (hcoeff_d.trans (mul_zero _).symm))
    refine ⟨c, PowerSeries.cartier (ZMod p) p 0 F, ?_, ?_⟩
    · rw [PowerSeries.constantCoeff_cartier, hF_coeff0]
    · rw [PowerSeries.expand_cartier_zero_of_coeff_eq_zero p hp.out.ne_zero hF_all, ← hFE_eq,
        mul_comm]
  · rintro ⟨c, G, _, rfl⟩
    rw [weakExpQuotient_mul]
    exact ((isMulDegreeSupport_weakExpQuotient_artinHasseMod p).weakExpQuotient_rescale c).mul
      (weakExpQuotient_expand hp.out.ne_zero G)

/-- Substitution variant of `mat_exponential_iff`:
`S(X) = E_p(c X) * G(X^p)` written with `PowerSeries.subst`. -/
theorem mat_exponential_subst_iff (p : ℕ) [hp : Fact p.Prime] {S : PowerSeries (ZMod p)}
    (hS : S.constantCoeff = 1) :
    IsMulDegreeSupport p (weakExpQuotient S) ↔
      ∃ (c : ZMod p) (G : PowerSeries (ZMod p)),
        G.constantCoeff = 1 ∧
          S = (artinHasseMod p).subst (PowerSeries.C c * PowerSeries.X) *
            G.subst (PowerSeries.X ^ p) := by
  rw [mat_exponential_iff p hS]
  constructor <;> rintro ⟨c, G, hG, hEq⟩ <;> refine ⟨c, G, hG, ?_⟩
  · simpa [PowerSeries.rescale_eq_subst, Algebra.smul_def, PowerSeries.algebraMap_eq,
      PowerSeries.expand_apply] using hEq
  · simpa [PowerSeries.rescale_eq_subst, Algebra.smul_def, PowerSeries.algebraMap_eq,
      PowerSeries.expand_apply] using hEq

end Papers.arxiv_2308_14736
