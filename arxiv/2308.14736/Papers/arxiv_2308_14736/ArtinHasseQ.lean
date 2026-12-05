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

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.ArtinHasse
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Rational Artin–Hasse Series, Factorizations, and Kanesaka–Sekiguchi Recurrence

Formalization (under standard Lean axioms) of the rational Artin–Hasse exponential series
`Dwork.artinHasseSeries p ∈ ℚ⟦X⟧`, its logarithm, exponential–tail and infinite-product
representations, the Kanesaka–Sekiguchi rational recurrence `\eqref{eq:FR}`, odd-prime inversion
`AH(X) AH(-X) = 1`, and Dieudonné–Dwork rational $p$-integrality for Marina Avitabile and Sandro
Mattarei, *The Artin-Hasse series and Laguerre polynomials modulo a prime*, `arXiv:2308.14736`.

## Main declarations

* **Rational Artin–Hasse logarithm, tail exponential, and product formula**:
  `artinHasseLogQ`, `artinHasseSeries_eq_subst_exp`, `artinHasseTailLogQ`,
  `artinHasseTailExpQ`, `artinHasseSeries_eq_exp_mul_tailExp`, `artinHasseTailExpQ_eq_expand`,
  `artinHasseTailExpQ_pow`, `artinHasseTailExpQ_mul_rescale_neg_one`, `artinHassePartialProd`,
  `coeff_artinHassePartialProd_eq`.
* **Rational Kanesaka–Sekiguchi recurrence, odd-prime inversion, and $p$-integrality**:
  `artinHasseCoeff_of_lt`, `artinHasseCoeff_one`, `artinHasseIntCoeff`,
  `artinHasseCoeff_eq_one_div_mul_sum`, `summable_artinHasseIntCoeff_sub_pow`,
  `artinHasseCoeff_eq_one_div_mul_tsum`, `rescale_neg_one_artinHasseSeries`,
  `artinHasseSeries_mul_rescale_neg_one`, `norm_artinHasseCoeff_padic_le_one`,
  `not_dvd_artinHasseCoeff_den`, `not_dvd_den_of_padicNorm_le_one`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Section 1 (lines 164–170): exponential and infinite-product descriptions of `AH(X) ∈ ℚ⟦X⟧`.
  - Section 2 (Equations (5) and (6), lines 271–282): Kanesaka–Sekiguchi recursive formula for
    `u_n` and Dieudonné–Dwork $p$-integrality.
  - Section 3 (lines 374, 481–496): `AH(X) = exp(X) AH(X^p)^{1/p}` and odd-prime inversion
    `AH(X) AH(-X) = 1`.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2308_14736

/-! ### Rational Artin–Hasse Logarithm, Tail Exponential, and Product Formula -/

/-- The formal Artin–Hasse logarithm series $\sum_{i=0}^\infty X^{p^i} / p^i \in \mathbb{Q}⟦X⟧$. -/
noncomputable def artinHasseLogQ (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n ≠ 0 ∧ p ^ Nat.log p n = n then (n : ℚ)⁻¹ else 0

/-- Definitional unfolding of `artinHasseLogQ`. -/
theorem artinHasseLogQ_def (p : ℕ) :
    artinHasseLogQ p =
      PowerSeries.mk fun n ↦ if n ≠ 0 ∧ p ^ Nat.log p n = n then (n : ℚ)⁻¹ else 0 := by
  rfl

/-- Coefficient formula for `artinHasseLogQ`. -/
@[simp, grind =]
theorem coeff_artinHasseLogQ (p n : ℕ) :
    (artinHasseLogQ p).coeff n = if n ≠ 0 ∧ p ^ Nat.log p n = n then (n : ℚ)⁻¹ else 0 := by
  simp [artinHasseLogQ]

/-- Constant term of `artinHasseLogQ` is zero. -/
@[simp]
theorem constantCoeff_artinHasseLogQ (p : ℕ) : (artinHasseLogQ p).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_artinHasseLogQ]; simp

/-- For `1 < p`, the `p ^ i`-th coefficient of `artinHasseLogQ p` equals `((p : ℚ) ^ i)⁻¹`. -/
theorem coeff_artinHasseLogQ_pow {p : ℕ} (hp : 1 < p) (i : ℕ) :
    (artinHasseLogQ p).coeff (p ^ i) = ((p : ℚ) ^ i)⁻¹ := by
  rw [coeff_artinHasseLogQ,
    ite_eq_left_iff.mpr (fun h ↦ (h ⟨(Nat.pow_pos (by omega)).ne', by rw [Nat.log_pow hp]⟩).elim),
    Nat.cast_pow]

/-- Weighted derivative `X * derivative (artinHasseLogQ p) = Dwork.primePowIndicator p`. -/
theorem X_mul_derivative_artinHasseLogQ (p : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseLogQ p) =
      Dwork.primePowIndicator p := by
  ext k; cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul, Dwork.coeff_primePowIndicator]; simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_artinHasseLogQ,
      Dwork.coeff_primePowIndicator]
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    split_ifs with h
    · simp only [Nat.cast_add, Nat.cast_one] at hne ⊢; exact inv_mul_cancel₀ hne
    · simp

/-- **Exponential composition formula**: for `1 < p`,
`Dwork.artinHasseSeries p = (PowerSeries.exp ℚ).subst (artinHasseLogQ p)`. -/
theorem artinHasseSeries_eq_subst_exp {p : ℕ} (hp : 1 < p) :
    Dwork.artinHasseSeries p = (PowerSeries.exp ℚ).subst (artinHasseLogQ p) := by
  have h0 := constantCoeff_artinHasseLogQ p
  apply Dwork.eq_of_X_mul_derivative_eq (Dwork.constantCoeff_primePowIndicator p)
    (Dwork.X_mul_derivative_artinHasseSeries hp)
  · rw [PowerSeries.derivative_subst (.of_constantCoeff_zero' h0), PowerSeries.derivative_exp]
    calc
      PowerSeries.X *
          ((PowerSeries.exp ℚ).subst (artinHasseLogQ p) *
            PowerSeries.derivative (artinHasseLogQ p))
          = (PowerSeries.X * PowerSeries.derivative (artinHasseLogQ p)) *
              (PowerSeries.exp ℚ).subst (artinHasseLogQ p) := by ring
      _ = Dwork.primePowIndicator p * (PowerSeries.exp ℚ).subst (artinHasseLogQ p) := by
            rw [X_mul_derivative_artinHasseLogQ]
  · have hc := PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0 (PowerSeries.exp ℚ)
    rw [Dwork.constantCoeff_artinHasseSeries,
      show PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (artinHasseLogQ p)) =
        algebraMap ℚ ℚ (PowerSeries.exp ℚ).constantCoeff from hc]; simp

/-- The tail Artin–Hasse logarithm $\sum_{i=1}^\infty X^{p^i} / p^i = \log \mathrm{AH}(X) - X$. -/
noncomputable def artinHasseTailLogQ (p : ℕ) : PowerSeries ℚ :=
  artinHasseLogQ p - PowerSeries.X

/-- Definitional unfolding of `artinHasseTailLogQ`. -/
theorem artinHasseTailLogQ_def (p : ℕ) :
    artinHasseTailLogQ p = artinHasseLogQ p - PowerSeries.X := by
  rfl

/-- Coefficient formula for `artinHasseTailLogQ`. -/
@[simp, grind =]
theorem coeff_artinHasseTailLogQ (p n : ℕ) :
    (artinHasseTailLogQ p).coeff n =
      if 1 < n ∧ p ^ Nat.log p n = n then (n : ℚ)⁻¹ else 0 := by
  rw [artinHasseTailLogQ_def, map_sub, coeff_artinHasseLogQ, PowerSeries.coeff_X]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [Nat.log_one_right]
    · have h1 : 1 < n := by omega
      simp [hn0, hn1, h1]

/-- Constant term of `artinHasseTailLogQ` is zero. -/
@[simp]
theorem constantCoeff_artinHasseTailLogQ (p : ℕ) : (artinHasseTailLogQ p).constantCoeff = 0 := by
  rw [artinHasseTailLogQ_def, map_sub, constantCoeff_artinHasseLogQ, PowerSeries.constantCoeff_X,
    sub_self]

private lemma X_mul_derivative_artinHasseTailLogQ (p : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseTailLogQ p) =
      Dwork.primePowIndicator p - PowerSeries.X := by
  rw [artinHasseTailLogQ_def, map_sub, mul_sub, X_mul_derivative_artinHasseLogQ,
    PowerSeries.derivative_X, mul_one]

/-- The tail exponential $\exp(\sum_{i=1}^\infty X^{p^i}/p^i) = \mathrm{AH}(X^p)^{1/p}$. -/
noncomputable def artinHasseTailExpQ (p : ℕ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (artinHasseTailLogQ p)

/-- Definitional unfolding of `artinHasseTailExpQ`. -/
theorem artinHasseTailExpQ_def (p : ℕ) :
    artinHasseTailExpQ p = (PowerSeries.exp ℚ).subst (artinHasseTailLogQ p) := by
  rfl

/-- Constant term of `artinHasseTailExpQ` is `1`. -/
@[simp]
theorem constantCoeff_artinHasseTailExpQ (p : ℕ) : (artinHasseTailExpQ p).constantCoeff = 1 := by
  have hc := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (constantCoeff_artinHasseTailLogQ p) (PowerSeries.exp ℚ)
  rw [artinHasseTailExpQ_def,
    show PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (artinHasseTailLogQ p)) =
      algebraMap ℚ ℚ (PowerSeries.exp ℚ).constantCoeff from hc]; simp

private lemma X_mul_derivative_artinHasseTailExpQ (p : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHasseTailExpQ p) =
      (Dwork.primePowIndicator p - PowerSeries.X) * artinHasseTailExpQ p := by
  rw [artinHasseTailExpQ_def,
    PowerSeries.derivative_subst (.of_constantCoeff_zero' (constantCoeff_artinHasseTailLogQ p)),
    PowerSeries.derivative_exp]
  calc
    PowerSeries.X *
        ((PowerSeries.exp ℚ).subst (artinHasseTailLogQ p) *
          PowerSeries.derivative (artinHasseTailLogQ p))
        = (PowerSeries.X * PowerSeries.derivative (artinHasseTailLogQ p)) *
            (PowerSeries.exp ℚ).subst (artinHasseTailLogQ p) := by ring
    _ = (Dwork.primePowIndicator p - PowerSeries.X) *
          (PowerSeries.exp ℚ).subst (artinHasseTailLogQ p) := by
          rw [X_mul_derivative_artinHasseTailLogQ]

/-- **Exponential–tail factorization**: `AH(X) = exp(X) * artinHasseTailExpQ p`. -/
theorem artinHasseSeries_eq_exp_mul_tailExp {p : ℕ} (hp : 1 < p) :
    Dwork.artinHasseSeries p = PowerSeries.exp ℚ * artinHasseTailExpQ p := by
  apply Dwork.eq_of_X_mul_derivative_eq (Dwork.constantCoeff_primePowIndicator p)
    (Dwork.X_mul_derivative_artinHasseSeries hp)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_exp, mul_add]
    calc
      PowerSeries.X * (PowerSeries.exp ℚ * PowerSeries.derivative (artinHasseTailExpQ p)) +
          PowerSeries.X * (artinHasseTailExpQ p * PowerSeries.exp ℚ)
          = PowerSeries.exp ℚ * (PowerSeries.X * PowerSeries.derivative (artinHasseTailExpQ p)) +
              PowerSeries.X * (PowerSeries.exp ℚ * artinHasseTailExpQ p) := by ring
      _ = PowerSeries.exp ℚ *
              ((Dwork.primePowIndicator p - PowerSeries.X) * artinHasseTailExpQ p) +
            PowerSeries.X * (PowerSeries.exp ℚ * artinHasseTailExpQ p) := by
            rw [X_mul_derivative_artinHasseTailExpQ]
      _ = Dwork.primePowIndicator p * (PowerSeries.exp ℚ * artinHasseTailExpQ p) := by ring
  · rw [Dwork.constantCoeff_artinHasseSeries, map_mul, PowerSeries.constantCoeff_exp,
      constantCoeff_artinHasseTailExpQ, mul_one]

/-- **Expansion identity for the tail exponential**:
`artinHasseTailExpQ p = expand p (exp (p⁻¹ • artinHasseLogQ p))`. -/
theorem artinHasseTailExpQ_eq_expand {p : ℕ} (hp : 1 < p) :
    artinHasseTailExpQ p =
      PowerSeries.expand p (by omega)
        ((PowerSeries.exp ℚ).subst ((p : ℚ)⁻¹ • artinHasseLogQ p)) := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  set g : PowerSeries ℚ := (PowerSeries.exp ℚ).subst ((p : ℚ)⁻¹ • artinHasseLogQ p)
  have hlog0 : ((p : ℚ)⁻¹ • artinHasseLogQ p).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, constantCoeff_artinHasseLogQ, smul_zero]
  have hder_smul : PowerSeries.derivative ((p : ℚ)⁻¹ • artinHasseLogQ p) =
      (p : ℚ)⁻¹ • PowerSeries.derivative (artinHasseLogQ p) := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, Derivation.leibniz, PowerSeries.derivative_C,
      smul_zero, add_zero, smul_eq_mul, ← PowerSeries.algebraMap_eq, ← Algebra.smul_def]
  have hg_ode : (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative g =
      (p : ℚ)⁻¹ • (Dwork.primePowIndicator p * g) := by
    rw [PowerSeries.derivative_subst (.of_constantCoeff_zero' hlog0), PowerSeries.derivative_exp,
      hder_smul, mul_smul_comm, mul_smul_comm]
    congr 1
    calc
      PowerSeries.X * (g * PowerSeries.derivative (artinHasseLogQ p))
          = (PowerSeries.X * PowerSeries.derivative (artinHasseLogQ p)) * g := by ring
      _ = Dwork.primePowIndicator p * g := by rw [X_mul_derivative_artinHasseLogQ]
  have hind : PowerSeries.expand p (by omega) (Dwork.primePowIndicator p) =
      Dwork.primePowIndicator p - PowerSeries.X := by
    exact eq_sub_of_add_eq' (Dwork.primePowIndicator_eq_X_add_expand hp).symm
  apply Dwork.eq_of_X_mul_derivative_eq (A := Dwork.primePowIndicator p - PowerSeries.X)
  · rw [map_sub, Dwork.constantCoeff_primePowIndicator, PowerSeries.constantCoeff_X, sub_self]
  · exact X_mul_derivative_artinHasseTailExpQ p
  · rw [Dwork.X_mul_derivative_expand (by omega), hg_ode, map_smul, map_mul, smul_smul,
      mul_inv_cancel₀ hp0, one_smul, hind]
  · have hcg : g.constantCoeff = 1 := by
      have hc := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hlog0 (PowerSeries.exp ℚ)
      rw [show g.constantCoeff = algebraMap ℚ ℚ (PowerSeries.exp ℚ).constantCoeff from hc]; simp
    rw [constantCoeff_artinHasseTailExpQ, PowerSeries.constantCoeff_expand, hcg]

/-- **Power identity**: `(artinHasseTailExpQ p) ^ p = expand p (Dwork.artinHasseSeries p)`. -/
theorem artinHasseTailExpQ_pow {p : ℕ} (hp : 1 < p) :
    (artinHasseTailExpQ p) ^ p =
      PowerSeries.expand p (by omega) (Dwork.artinHasseSeries p) := by
  have hind : PowerSeries.expand p (by omega) (Dwork.primePowIndicator p) =
      Dwork.primePowIndicator p - PowerSeries.X := by
    exact eq_sub_of_add_eq' (Dwork.primePowIndicator_eq_X_add_expand hp).symm
  apply Dwork.eq_of_X_mul_derivative_eq
    (A := (p : ℚ) • (Dwork.primePowIndicator p - PowerSeries.X))
  · rw [PowerSeries.constantCoeff_smul, map_sub, Dwork.constantCoeff_primePowIndicator,
      PowerSeries.constantCoeff_X, sub_self, smul_zero]
  · rw [PowerSeries.derivative_pow]
    have hpow : artinHasseTailExpQ p ^ (p - 1) * artinHasseTailExpQ p =
        artinHasseTailExpQ p ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc
      PowerSeries.X *
          ((p : PowerSeries ℚ) * artinHasseTailExpQ p ^ (p - 1) *
            PowerSeries.derivative (artinHasseTailExpQ p))
          = (p : ℚ) • (artinHasseTailExpQ p ^ (p - 1) *
              (PowerSeries.X * PowerSeries.derivative (artinHasseTailExpQ p))) := by
            rw [Algebra.smul_def, PowerSeries.algebraMap_eq,
              ← map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ)]; ring
      _ = (p : ℚ) • (artinHasseTailExpQ p ^ (p - 1) *
            ((Dwork.primePowIndicator p - PowerSeries.X) * artinHasseTailExpQ p)) := by
            rw [X_mul_derivative_artinHasseTailExpQ]
      _ = ((p : ℚ) • (Dwork.primePowIndicator p - PowerSeries.X)) *
            (artinHasseTailExpQ p) ^ p := by
            rw [smul_mul_assoc]; congr 1
            calc
              artinHasseTailExpQ p ^ (p - 1) *
                  ((Dwork.primePowIndicator p - PowerSeries.X) * artinHasseTailExpQ p)
                  = (Dwork.primePowIndicator p - PowerSeries.X) *
                      (artinHasseTailExpQ p ^ (p - 1) * artinHasseTailExpQ p) := by ring
              _ = (Dwork.primePowIndicator p - PowerSeries.X) * artinHasseTailExpQ p ^ p := by
                    rw [hpow]
  · rw [Dwork.X_mul_derivative_expand (by omega), Dwork.X_mul_derivative_artinHasseSeries hp,
      map_mul, hind, smul_mul_assoc]
  · rw [map_pow, constantCoeff_artinHasseTailExpQ, one_pow, PowerSeries.constantCoeff_expand,
      Dwork.constantCoeff_artinHasseSeries]

private lemma X_mul_derivative_rescale (c : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.rescale c f) =
      PowerSeries.rescale c (PowerSeries.X * PowerSeries.derivative f) := by
  ext k; cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_X_mul, mul_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; ring

private lemma rescale_neg_one_primePowIndicator {p : ℕ} (hodd : Odd p) :
    PowerSeries.rescale (-1 : ℚ) (Dwork.primePowIndicator p) = -Dwork.primePowIndicator p := by
  ext k; rw [PowerSeries.coeff_rescale, map_neg, Dwork.coeff_primePowIndicator]
  split_ifs with hk
  · rw [(hk.2 ▸ hodd.pow : Odd k).neg_one_pow, mul_one]
  · simp

/-- For odd `p > 1`, `artinHasseTailExpQ p * rescale (-1) (artinHasseTailExpQ p) = 1`. -/
theorem artinHasseTailExpQ_mul_rescale_neg_one {p : ℕ} (hodd : Odd p) (_hp : 1 < p) :
    artinHasseTailExpQ p * PowerSeries.rescale (-1 : ℚ) (artinHasseTailExpQ p) = 1 := by
  set f := artinHasseTailExpQ p
  set g := PowerSeries.rescale (-1 : ℚ) f
  have hresX : PowerSeries.rescale (-1 : ℚ) (PowerSeries.X : PowerSeries ℚ) = -PowerSeries.X := by
    ext k; rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_X]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hg_ode : PowerSeries.X * PowerSeries.derivative g =
      -(Dwork.primePowIndicator p - PowerSeries.X) * g := by
    rw [X_mul_derivative_rescale, X_mul_derivative_artinHasseTailExpQ, map_mul, map_sub,
      rescale_neg_one_primePowIndicator hodd, hresX]; ring
  apply Dwork.eq_of_X_mul_derivative_eq (A := 0) (map_zero _)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    calc
      PowerSeries.X * (f * PowerSeries.derivative g) +
          PowerSeries.X * (g * PowerSeries.derivative f)
          = f * (PowerSeries.X * PowerSeries.derivative g) +
              (PowerSeries.X * PowerSeries.derivative f) * g := by ring
      _ = f * (-(Dwork.primePowIndicator p - PowerSeries.X) * g) +
            ((Dwork.primePowIndicator p - PowerSeries.X) * f) * g := by
            rw [X_mul_derivative_artinHasseTailExpQ, hg_ode]
      _ = 0 * (f * g) := by ring
  · rw [PowerSeries.derivative_one, mul_zero, zero_mul]
  · rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.rescale _ _),
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_artinHasseTailExpQ, map_one, mul_one]

/-- The `N`-th partial product $\prod_{i=0}^{N-1} \exp(X^{p^i} / p^i)$ of the Artin–Hasse
infinite product formula. -/
noncomputable def artinHassePartialProd (p N : ℕ) : PowerSeries ℚ :=
  ∏ i ∈ Finset.range N,
    (PowerSeries.exp ℚ).subst (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i))

/-- Definitional unfolding of `artinHassePartialProd`. -/
theorem artinHassePartialProd_def (p N : ℕ) :
    artinHassePartialProd p N =
      ∏ i ∈ Finset.range N,
        (PowerSeries.exp ℚ).subst (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i)) := by
  rfl

private lemma constantCoeff_exp_term {p : ℕ} (hp : 1 < p) (i : ℕ) :
    ((PowerSeries.exp ℚ).subst
      (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i))).constantCoeff = 1 := by
  have hpi : p ^ i ≠ 0 := (Nat.pow_pos (by omega)).ne'
  have h0 :
      (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * (PowerSeries.X : PowerSeries ℚ) ^ (p ^ i)).constantCoeff =
        0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hpi, mul_zero]
  have hc := PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0 (PowerSeries.exp ℚ)
  rw [show ((PowerSeries.exp ℚ).subst
      (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i))).constantCoeff =
      algebraMap ℚ ℚ (PowerSeries.exp ℚ).constantCoeff from hc]; simp

private lemma X_mul_derivative_exp_term {p : ℕ} (hp : 1 < p) (i : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) *
        PowerSeries.derivative ((PowerSeries.exp ℚ).subst
          (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i))) =
      PowerSeries.X ^ (p ^ i) *
        (PowerSeries.exp ℚ).subst (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i)) := by
  have hpi_pos : 0 < p ^ i := Nat.pow_pos (by omega)
  have h0 :
      (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * (PowerSeries.X : PowerSeries ℚ) ^ (p ^ i)).constantCoeff =
        0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hpi_pos.ne', mul_zero]
  have hder : PowerSeries.X *
      PowerSeries.derivative (PowerSeries.C (((p : ℚ) ^ i)⁻¹) *
        (PowerSeries.X : PowerSeries ℚ) ^ (p ^ i)) = PowerSeries.X ^ (p ^ i) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero,
      add_zero, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
    have hpow : (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X ^ (p ^ i - 1) =
        PowerSeries.X ^ (p ^ i) := by
      rw [← pow_succ', Nat.sub_add_cancel hpi_pos]
    have hne : ((p : ℚ) ^ i) ≠ 0 := by positivity
    calc
      PowerSeries.X *
          (PowerSeries.C (((p : ℚ) ^ i)⁻¹) *
            (((p ^ i : ℕ) : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (p ^ i - 1)))
          = PowerSeries.C (((p : ℚ) ^ i)⁻¹ * ((p ^ i : ℕ) : ℚ)) *
              (PowerSeries.X * PowerSeries.X ^ (p ^ i - 1)) := by
            rw [map_mul, map_natCast]; ring
      _ = PowerSeries.X ^ (p ^ i) := by
            rw [hpow, Nat.cast_pow, inv_mul_cancel₀ hne, map_one, one_mul]
  rw [PowerSeries.derivative_subst (.of_constantCoeff_zero' h0), PowerSeries.derivative_exp]
  calc
    PowerSeries.X *
        ((PowerSeries.exp ℚ).subst (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i)) *
          PowerSeries.derivative (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i)))
    = (PowerSeries.X * PowerSeries.derivative
          (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i))) *
          (PowerSeries.exp ℚ).subst
            (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i)) := by ring
    _ = PowerSeries.X ^ (p ^ i) *
          (PowerSeries.exp ℚ).subst
            (PowerSeries.C (((p : ℚ) ^ i)⁻¹) * PowerSeries.X ^ (p ^ i)) := by rw [hder]

private lemma X_mul_derivative_artinHassePartialProd {p : ℕ} (hp : 1 < p) (N : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative (artinHassePartialProd p N) =
      (∑ i ∈ Finset.range N, (PowerSeries.X : PowerSeries ℚ) ^ (p ^ i)) *
        artinHassePartialProd p N := by
  induction N with
  | zero =>
    rw [artinHassePartialProd_def, Finset.range_zero, Finset.prod_empty, Finset.sum_empty,
      PowerSeries.derivative_one, mul_zero, zero_mul]
  | succ N ih =>
    rw [artinHassePartialProd_def, Finset.prod_range_succ, ← artinHassePartialProd_def,
      Finset.sum_range_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    set F := artinHassePartialProd p N
    set E := (PowerSeries.exp ℚ).subst
      (PowerSeries.C (((p : ℚ) ^ N)⁻¹) * PowerSeries.X ^ (p ^ N))
    calc
      PowerSeries.X * (F * PowerSeries.derivative E) +
          PowerSeries.X * (E * PowerSeries.derivative F)
          = F * (PowerSeries.X * PowerSeries.derivative E) +
              (PowerSeries.X * PowerSeries.derivative F) * E := by ring
      _ = F * (PowerSeries.X ^ (p ^ N) * E) +
            ((∑ i ∈ Finset.range N, (PowerSeries.X : PowerSeries ℚ) ^ (p ^ i)) * F) * E := by
            rw [ih, X_mul_derivative_exp_term hp N]
      _ = ((∑ i ∈ Finset.range N, (PowerSeries.X : PowerSeries ℚ) ^ (p ^ i)) +
            PowerSeries.X ^ (p ^ N)) * (F * E) := by ring

/-- **Infinite product formula**: for `1 < p`, `artinHassePartialProd p N` agrees with
`Dwork.artinHasseSeries p` in all degrees `n < p ^ N`. -/
theorem coeff_artinHassePartialProd_eq {p : ℕ} (hp : 1 < p) (N : ℕ) {n : ℕ} (hn : n < p ^ N) :
    (artinHassePartialProd p N).coeff n = (Dwork.artinHasseSeries p).coeff n := by
  set A : PowerSeries ℚ := ∑ i ∈ Finset.range N, (PowerSeries.X : PowerSeries ℚ) ^ (p ^ i)
  have hA_coeff : ∀ m < p ^ N, A.coeff m = (Dwork.primePowIndicator p).coeff m := by
    intro m hm
    rw [map_sum, Dwork.coeff_primePowIndicator]
    simp only [PowerSeries.coeff_X_pow]
    by_cases hpow : m ≠ 0 ∧ p ^ Nat.log p m = m
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hpow).elim)]
      have hlog_lt : Nat.log p m < N := by
        by_contra hge
        have hle : p ^ N ≤ p ^ Nat.log p m := Nat.pow_le_pow_right (by omega) (not_lt.mp hge)
        omega
      rw [Finset.sum_eq_single (Nat.log p m)]
      · exact ite_eq_left_iff.mpr (fun h ↦ (h hpow.2.symm).elim)
      · intro i _ hne
        refine ite_eq_right_iff.mpr fun heq ↦ (hne ?_).elim
        rw [heq, Nat.log_pow hp]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hlog_lt)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hpow h).elim)]
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ (hpow ?_).elim
      exact ⟨heq ▸ (Nat.pow_pos (by omega)).ne', by rw [heq, Nat.log_pow hp]⟩
  have hF0 : (artinHassePartialProd p N).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, artinHassePartialProd_def, map_prod]
    exact Finset.prod_eq_one fun i _ ↦ constantCoeff_exp_term hp i
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hF0, Dwork.coeff_artinHasseSeries, Dwork.artinHasseCoeff_zero]
    | succ k =>
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      have hL : ((k + 1 : ℕ) : ℚ) * (artinHassePartialProd p N).coeff (k + 1) =
          (A * artinHassePartialProd p N).coeff (k + 1) := by
        rw [← X_mul_derivative_artinHassePartialProd hp N, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative]; push_cast; ring
      have hR : ((k + 1 : ℕ) : ℚ) * (Dwork.artinHasseSeries p).coeff (k + 1) =
          (Dwork.primePowIndicator p * Dwork.artinHasseSeries p).coeff (k + 1) := by
        rw [← Dwork.X_mul_derivative_artinHasseSeries hp, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative]; push_cast; ring
      rw [hL, hR, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      rcases eq_or_ne x.1 0 with h0 | hpos
      · have hA0 : A.coeff 0 = 0 := by
          rw [hA_coeff 0 (Nat.pow_pos (by omega)), Dwork.coeff_primePowIndicator]; simp
        rw [h0, hA0, Dwork.coeff_primePowIndicator]; simp
      · rw [hA_coeff x.1 (by omega), ih x.2 (by omega) (by omega)]

/-! ### Rational Kanesaka–Sekiguchi Recurrence, Odd-Prime Inversion, and `p`-Integrality -/

/-- Below degree `p`, `Dwork.artinHasseCoeff p k = 1 / k!`. -/
theorem artinHasseCoeff_of_lt {p : ℕ} (hp : 1 < p) {k : ℕ} (hk : k < p) :
    Dwork.artinHasseCoeff p k = 1 / (k ! : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dwork.artinHasseCoeff_succ hp k, Finset.sum_eq_single 0]
    · simp only [pow_zero, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (by omega), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]
      ring
    · intro m _ hm0
      have hp1 : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      exact ite_eq_right_iff.mpr fun h ↦ by simp only [pow_one] at hp1; omega
    · simp

/-- For `1 < p`, `Dwork.artinHasseCoeff p 1 = 1`. -/
theorem artinHasseCoeff_one {p : ℕ} (hp : 1 < p) : Dwork.artinHasseCoeff p 1 = 1 := by
  simpa using artinHasseCoeff_of_lt hp hp

/-- Integer-indexed extension of `Dwork.artinHasseCoeff p`, vanishing on negative integers. -/
def artinHasseIntCoeff (p : ℕ) (m : ℤ) : ℚ :=
  if 0 ≤ m then Dwork.artinHasseCoeff p m.toNat else 0

/-- Definitional unfolding of `artinHasseIntCoeff`. -/
theorem artinHasseIntCoeff_def (p : ℕ) (m : ℤ) :
    artinHasseIntCoeff p m = if 0 ≤ m then Dwork.artinHasseCoeff p m.toNat else 0 := by
  rfl

/-- Evaluation of `artinHasseIntCoeff` on nonnegative integers. -/
@[simp, grind =]
theorem artinHasseIntCoeff_natCast (p n : ℕ) :
    artinHasseIntCoeff p (n : ℤ) = Dwork.artinHasseCoeff p n := by simp [artinHasseIntCoeff]

/-- Vanishing of `artinHasseIntCoeff` on negative integers. -/
@[simp, grind =]
theorem artinHasseIntCoeff_of_neg {p : ℕ} {m : ℤ} (hm : m < 0) :
    artinHasseIntCoeff p m = 0 := by
  rw [artinHasseIntCoeff_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hm h).elim]

/-- Evaluation of `artinHasseIntCoeff` at `0`. -/
@[simp]
theorem artinHasseIntCoeff_zero (p : ℕ) : artinHasseIntCoeff p 0 = 1 := by
  simpa using artinHasseIntCoeff_natCast p 0

/-- **Kanesaka–Sekiguchi recursive formula** over `ℚ` (finite sum): for `1 < p` and `1 ≤ n`,
`Dwork.artinHasseCoeff p n = (1 / n) * ∑_{i=0}^n [p^i ≤ n] Dwork.artinHasseCoeff p (n - p^i)`. -/
theorem artinHasseCoeff_eq_one_div_mul_sum {p : ℕ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    Dwork.artinHasseCoeff p n =
      (1 / (n : ℚ)) *
        ∑ i ∈ Finset.range (n + 1),
          if p ^ i ≤ n then Dwork.artinHasseCoeff p (n - p ^ i) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Dwork.artinHasseCoeff_succ hp k]; push_cast; ring

private lemma artinHasseIntCoeff_sub_pow_eq_ite (p n i : ℕ) :
    artinHasseIntCoeff p ((n : ℤ) - (p : ℤ) ^ i) =
      if p ^ i ≤ n then Dwork.artinHasseCoeff p (n - p ^ i) else 0 := by
  by_cases hle : p ^ i ≤ n
  · rw [show (n : ℤ) - (p : ℤ) ^ i = ((n - p ^ i : ℕ) : ℤ) by
      rw [Int.ofNat_sub hle, Int.natCast_pow], artinHasseIntCoeff_natCast,
      ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)]
  · have hlt : (n : ℤ) < (p : ℤ) ^ i := by exact_mod_cast not_le.mp hle
    rw [artinHasseIntCoeff_of_neg (by linarith), ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)]

/-- For `1 < p`, `i ↦ artinHasseIntCoeff p (n - p ^ i)` is finitely supported and summable. -/
theorem summable_artinHasseIntCoeff_sub_pow {p : ℕ} (hp : 1 < p) (n : ℕ) :
    Summable fun i : ℕ ↦ artinHasseIntCoeff p ((n : ℤ) - (p : ℤ) ^ i) :=
  summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun i hi ↦ by
    rw [Finset.mem_range, not_lt] at hi
    rw [artinHasseIntCoeff_sub_pow_eq_ite, ite_eq_right_iff]
    intro hle; have := Nat.lt_pow_self hp (n := i); omega

/-- **Kanesaka–Sekiguchi recursive formula** over `ℚ` (infinite `tsum`, `\eqref{eq:FR}`). -/
theorem artinHasseCoeff_eq_one_div_mul_tsum {p : ℕ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    Dwork.artinHasseCoeff p n =
      (1 / (n : ℚ)) * ∑' i : ℕ, artinHasseIntCoeff p ((n : ℤ) - (p : ℤ) ^ i) := by
  rw [artinHasseCoeff_eq_one_div_mul_sum hp hn,
    tsum_eq_sum (s := Finset.range (n + 1)) fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      rw [artinHasseIntCoeff_sub_pow_eq_ite, ite_eq_right_iff]
      intro hle; have := Nat.lt_pow_self hp (n := i); omega]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (artinHasseIntCoeff_sub_pow_eq_ite p n i).symm)

/-- For odd `p > 1`, `AH(-X) = Dwork.artinHasseInvSeries p` in `ℚ⟦X⟧`. -/
theorem rescale_neg_one_artinHasseSeries {p : ℕ} (hodd : Odd p) (hp : 1 < p) :
    PowerSeries.rescale (-1 : ℚ) (Dwork.artinHasseSeries p) = Dwork.artinHasseInvSeries p := by
  apply Dwork.eq_of_X_mul_derivative_eq (A := -Dwork.primePowIndicator p)
  · rw [map_neg, Dwork.constantCoeff_primePowIndicator, neg_zero]
  · rw [X_mul_derivative_rescale, Dwork.X_mul_derivative_artinHasseSeries hp, map_mul,
      rescale_neg_one_primePowIndicator hodd]
  · exact Dwork.X_mul_derivative_artinHasseInvSeries hp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, Dwork.constantCoeff_artinHasseSeries,
      Dwork.constantCoeff_artinHasseInvSeries]

/-- For odd `p > 1`, `AH(X) * AH(-X) = 1` in `ℚ⟦X⟧`. -/
theorem artinHasseSeries_mul_rescale_neg_one {p : ℕ} (hodd : Odd p) (hp : 1 < p) :
    Dwork.artinHasseSeries p * PowerSeries.rescale (-1 : ℚ) (Dwork.artinHasseSeries p) = 1 := by
  rw [rescale_neg_one_artinHasseSeries hodd hp, Dwork.artinHasseSeries_mul_inv]

/-- **Dieudonné–Dwork $p$-integrality in `ℚ_[p]`**: `‖(Dwork.artinHasseCoeff p n : ℚ_[p])‖ ≤ 1`. -/
theorem norm_artinHasseCoeff_padic_le_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(Dwork.artinHasseCoeff p n : ℚ_[p])‖ ≤ 1 := by
  rw [← Dwork.norm_ratCast_padicComplex (p := p)]; exact Dwork.norm_artinHasseCoeff_le_one n

/-- A rational number with $p$-adic norm `≤ 1` has denominator coprime to `p`. -/
theorem not_dvd_den_of_padicNorm_le_one {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : ‖(q : ℚ_[p])‖ ≤ 1) : ¬ p ∣ q.den := by
  intro hdvd
  have hnum_ndvd : ¬ p ∣ q.num.natAbs := fun h ↦
    hp.out.not_dvd_one (q.reduced ▸ Nat.dvd_gcd h hdvd)
  have hnum_norm : ‖(q.num : ℚ_[p])‖ = 1 := by
    have habs : ‖(q.num : ℚ_[p])‖ = ‖(q.num.natAbs : ℚ_[p])‖ := by
      rcases Int.natAbs_eq q.num with h | h
      · conv_lhs => rw [h]
        simp
      · conv_lhs => rw [h]
        simp
    rw [habs, Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr hnum_ndvd
  have hden_lt : ‖(q.den : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr hdvd
  have hden_pos : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz)
  have hgt : 1 < ‖(q : ℚ_[p])‖ := by
    conv_rhs => rw [← Rat.num_div_den q]
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_div, hnum_norm]
    exact one_lt_one_div hden_pos hden_lt
  exact not_lt.mpr hq hgt

/-- **Rational $p$-integrality**: `p` never divides `(Dwork.artinHasseCoeff p n).den`. -/
theorem not_dvd_artinHasseCoeff_den (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ p ∣ (Dwork.artinHasseCoeff p n).den :=
  not_dvd_den_of_padicNorm_le_one (norm_artinHasseCoeff_padic_le_one p n)

end Papers.arxiv_2308_14736
