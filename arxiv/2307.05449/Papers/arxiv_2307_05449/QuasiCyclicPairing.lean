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

public import PaperLib.InformationTheory.Coding.QuasiTwisted.CRT
public import Papers.arxiv_2307_05449.Preliminaries

/-!
# Section 2 (Part 2): Reciprocal Polynomials, Euclidean-`Rm` Pairing, and Constituents

Formalizes the second part of Section 2 of Aliabadi, Güneri, and Kalaycı,
*On the Hull and Complementarity of One Generator Quasi-Cyclic Codes and Four-Circulant Codes*
(`arXiv:2307.05449v2`):

1. **Reciprocal polynomials and the `X ↦ X ^ (m - 1)` involution**: monic reciprocal
   `monicReciprocal`, `IsSelfReciprocal`, substitution `polyInvSubst`, and the Euclidean dot-product
   pairing theorem characterizing Euclidean orthogonality to all row shifts via `Rm F m` inner
   products.
2. **Ideal/annihilator dimension formulas and `2 × 2` matrix kernel triviality over `Rm F m`**:
   `gcdWithXMPowSubOne`, `finrank_ker_rmMulRightLinearMap`, and `rmMatrix2x2_ker_eq_bot_iff`.
3. **Self-reciprocal degree parity and Ling–Solé CRT decomposition (Equations (4)–(9))**:
   `eval_one_eq_zero_or_eval_neg_one_eq_zero_of_isSelfReciprocal_of_odd`,
   `even_natDegree_of_irreducible_of_isSelfReciprocal`, `isCompl_pi_constituents_iff`,
   `constituentHullDimSum_eq_zero_iff`, self-reciprocal/reciprocal-pair factorization of `X ^ m - 1`
   (Eq. (4)), CRT constituent decomposition of `IsQCCode` and `C.euclideanDual` (Eqs. (5)–(6)),
   QC hull dimension formula (Eq. (7)), and constituent LCP/LCD criteria (Eqs. (8)–(9)).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05449

open Finset Polynomial Matrix TauCeti
open scoped Matrix

/-! ### 4. Reciprocal polynomials, `X ↦ X ^ (m - 1)` involution, and Euclidean-`Rm` pairing -/

section ReciprocalAndPairing

variable {F : Type*} [Field F]

/-- The **monic reciprocal polynomial** `f^*(x) = f(0)⁻¹ x^{\deg f} f(x⁻¹)` (Section 2, p. 3). -/
@[expose] def monicReciprocal (f : F[X]) : F[X] :=
  C (f.eval 0)⁻¹ * f.reverse

/-- Definitional unfolding of `monicReciprocal`. -/
theorem monicReciprocal_def (f : F[X]) :
    monicReciprocal f = C (f.eval 0)⁻¹ * f.reverse := rfl

/-- A polynomial `f ∈ F[X]` is **self-reciprocal** if `monicReciprocal f = f`. -/
def IsSelfReciprocal (f : F[X]) : Prop :=
  monicReciprocal f = f

/-- Definitional unfolding of `IsSelfReciprocal`. -/
theorem isSelfReciprocal_def (f : F[X]) :
    IsSelfReciprocal f ↔ monicReciprocal f = f := Iff.rfl

/-- Every divisor `f ∣ X ^ m - 1` (`m ≠ 0`) has `monicReciprocal f` monic of the same
`natDegree`. -/
theorem monic_monicReciprocal_of_dvd_X_pow_sub_one {m : ℕ} [NeZero m] {f : F[X]}
    (hf : f ∣ X ^ m - 1) : (monicReciprocal f).Monic := by
  have hf0 : f.eval 0 ≠ 0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hf
  rw [monicReciprocal_def, Polynomial.Monic.def, leadingCoeff_mul, leadingCoeff_C,
    Polynomial.reverse_leadingCoeff]
  have htrail : f.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr
      (Or.inr (by simpa [coeff_zero_eq_eval_zero] using hf0))
  rw [Polynomial.trailingCoeff, htrail, coeff_zero_eq_eval_zero, inv_mul_cancel₀ hf0]

/-- For `f ∣ X ^ m - 1` (`m ≠ 0`), `(monicReciprocal f).natDegree = f.natDegree`. -/
theorem natDegree_monicReciprocal_of_dvd_X_pow_sub_one {m : ℕ} [NeZero m] {f : F[X]}
    (hf : f ∣ X ^ m - 1) : (monicReciprocal f).natDegree = f.natDegree := by
  have hf0 : f.eval 0 ≠ 0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hf
  rw [monicReciprocal_def, natDegree_C_mul (inv_ne_zero hf0),
    TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one hf]

/-- For `f ∣ X ^ m - 1` (`m ≠ 0`), `monicReciprocal f ∣ X ^ m - 1`. -/
theorem monicReciprocal_dvd_X_pow_sub_one {m : ℕ} [NeZero m] {f : F[X]}
    (hf : f ∣ X ^ m - 1) : monicReciprocal f ∣ X ^ m - 1 := by
  have hf0 : f.eval 0 ≠ 0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hf
  obtain ⟨g, hg⟩ := hf
  have hrev : f.reverse ∣ X ^ m - 1 := TauCeti.reverse_dvd_X_pow_sub_one hg.symm
  rw [monicReciprocal_def]
  exact ((Units.mk0 (f.eval 0)⁻¹ (inv_ne_zero hf0)).map C.toMonoidHom).isUnit.mul_left_dvd.mpr hrev

/-- The polynomial substitution `f(X^{m - 1})` used throughout the paper (`a_r(x^{m-1})`). -/
@[expose] def polyInvSubst (m : ℕ) (f : F[X]) : F[X] :=
  f.comp (X ^ (m - 1))

/-- Definitional unfolding of `polyInvSubst`. -/
theorem polyInvSubst_def (m : ℕ) (f : F[X]) :
    polyInvSubst m f = f.comp (X ^ (m - 1)) := rfl

@[simp]
theorem polyInvSubst_zero (m : ℕ) : polyInvSubst m (0 : F[X]) = 0 := by
  simp [polyInvSubst]

@[simp]
theorem polyInvSubst_one (m : ℕ) : polyInvSubst m (1 : F[X]) = 1 := by
  simp [polyInvSubst]

@[simp]
theorem polyInvSubst_C (m : ℕ) (a : F) : polyInvSubst m (C a) = C a := by
  simp [polyInvSubst]

@[simp]
theorem polyInvSubst_X (m : ℕ) : polyInvSubst m (X : F[X]) = X ^ (m - 1) := by
  simp [polyInvSubst]

@[simp]
theorem polyInvSubst_add (m : ℕ) (f g : F[X]) :
    polyInvSubst m (f + g) = polyInvSubst m f + polyInvSubst m g :=
  add_comp

@[simp]
theorem polyInvSubst_sub (m : ℕ) (f g : F[X]) :
    polyInvSubst m (f - g) = polyInvSubst m f - polyInvSubst m g :=
  sub_comp

@[simp]
theorem polyInvSubst_neg (m : ℕ) (f : F[X]) :
    polyInvSubst m (-f) = -polyInvSubst m f :=
  neg_comp

@[simp]
theorem polyInvSubst_mul (m : ℕ) (f g : F[X]) :
    polyInvSubst m (f * g) = polyInvSubst m f * polyInvSubst m g := by
  simp [polyInvSubst, mul_comp]

@[simp]
theorem polyInvSubst_pow (m : ℕ) (f : F[X]) (k : ℕ) :
    polyInvSubst m (f ^ k) = (polyInvSubst m f) ^ k := by
  simp [polyInvSubst, pow_comp]

/-- In `Rm F m` (`m ≠ 0`), `toRm m (X * X ^ (m - 1)) = 1`. -/
theorem toRm_X_mul_X_pow_sub_one {m : ℕ} [NeZero m] :
    toRm m (X * X ^ (m - 1) : F[X]) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos m), toRm_X_pow_self]

/-- For `1 ≤ k ≤ m`, `toRm m (polyInvSubst m (X ^ k)) = toRm m (X ^ (m - k))`. -/
theorem toRm_polyInvSubst_X_pow {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    toRm m (polyInvSubst m (X ^ k : F[X])) = toRm m (X ^ (m - k) : F[X]) := by
  have hm1 : 1 ≤ m := le_trans hk1 hkm
  have hexp : (m - 1) * k = (m - k) + m * (k - 1) := by
    zify [hk1, hkm, hm1]
    ring
  rw [polyInvSubst_pow, polyInvSubst_X, ← pow_mul, hexp, pow_add, pow_mul, map_mul,
    map_pow (toRm m) (X ^ m : F[X]), toRm_X_pow_self, one_pow, mul_one]

/-- In `Rm F m` (`m ≠ 0`), `polyInvSubst m` is an involution modulo `X ^ m - 1`:
`toRm m (polyInvSubst m (polyInvSubst m f)) = toRm m f`. -/
theorem toRm_polyInvSubst_polyInvSubst {m : ℕ} [NeZero m] (f : F[X]) :
    toRm m (polyInvSubst m (polyInvSubst m f)) = toRm m f := by
  rw [polyInvSubst, polyInvSubst, comp_assoc, pow_comp, X_comp, ← pow_mul]
  have hX : toRm m (X ^ ((m - 1) * (m - 1)) : F[X]) = toRm m X := by
    cases m with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m' =>
      cases m' with
      | zero =>
        simp only [Nat.add_sub_cancel, zero_mul, pow_zero]
        have h1 : toRm 1 (X : F[X]) = toRm 1 (1 : F[X]) := by
          rw [toRm_eq_iff_dvd_sub]; simp
        rw [h1]
      | succ m'' =>
        rw [toRm_X_pow_mod]
        have hmod : (m'' + 1) * (m'' + 1) % (m'' + 2) = 1 := by
          rw [show (m'' + 1) * (m'' + 1) = 1 + m'' * (m'' + 2) by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.add_sub_cancel, hmod, pow_one]
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, map_add, map_add, hp, hq]
  | monomial k a =>
    rw [monomial_comp, map_mul, map_pow (toRm m) (X ^ ((m - 1) * (m - 1)) : F[X]), hX,
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow]

/-- If `X ^ m - 1 ∣ f - g`, then `X ^ m - 1 ∣ polyInvSubst m f - polyInvSubst m g`. -/
theorem dvd_polyInvSubst_sub_of_dvd_sub {m : ℕ} {f g : F[X]} (h : (X ^ m - 1 : F[X]) ∣ f - g) :
    (X ^ m - 1 : F[X]) ∣ polyInvSubst m f - polyInvSubst m g := by
  obtain ⟨q, hq⟩ := h
  have hdvd : (X ^ m - 1 : F[X]) ∣ (X ^ (m - 1)) ^ m - 1 := by
    rw [← pow_mul, mul_comm (m - 1) m, pow_mul]
    simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ m : F[X]) 1 (m - 1)
  have hcomp : polyInvSubst m f - polyInvSubst m g =
      ((X ^ (m - 1)) ^ m - 1) * polyInvSubst m q := by
    rw [← polyInvSubst_sub, hq, polyInvSubst_mul, polyInvSubst, sub_comp, pow_comp, X_comp,
      one_comp]
  rw [hcomp]
  exact dvd_mul_of_dvd_left hdvd _

private lemma reverse_eq_sum_range (f : F[X]) :
    f.reverse = ∑ k ∈ Finset.range (f.natDegree + 1), monomial (f.natDegree - k) (f.coeff k) := by
  ext n
  rw [coeff_reverse]
  change f.coeff (revAt f.natDegree n) =
    Polynomial.lcoeff F n
      (∑ k ∈ Finset.range (f.natDegree + 1), monomial (f.natDegree - k) (f.coeff k))
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_monomial]
  by_cases hn : n ≤ f.natDegree
  · rw [revAt_le hn, Finset.sum_eq_single (f.natDegree - n)]
    · have : f.natDegree - (f.natDegree - n) = n := by omega
      simp [this]
    · intro k hk hne
      have : f.natDegree - k ≠ n := by
        rw [Finset.mem_range_succ_iff] at hk
        omega
      simp [this]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_range_succ_iff]
      omega
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hn), coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hn),
      Finset.sum_eq_zero]
    intro k _
    have : f.natDegree - k ≠ n := by omega
    simp [this]

/-- For `f ∈ F[X]` (`m ≠ 0`), `toRm m (X ^ f.natDegree * polyInvSubst m f) = toRm m f.reverse`. -/
theorem toRm_X_pow_mul_polyInvSubst_eq_reverse {m : ℕ} [NeZero m] (f : F[X]) :
    toRm m (X ^ f.natDegree * polyInvSubst m f) = toRm m f.reverse := by
  have hXinv : ∀ k ≤ f.natDegree,
      toRm m (X ^ f.natDegree * (X ^ (m - 1)) ^ k : F[X]) =
        toRm m (X ^ (f.natDegree - k) : F[X]) := by
    intro k hk
    have hsplit : X ^ f.natDegree * (X ^ (m - 1)) ^ k =
        (X ^ (f.natDegree - k) : F[X]) * (X * X ^ (m - 1)) ^ k := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    rw [hsplit, map_mul, map_pow (toRm m) (X * X ^ (m - 1) : F[X]), toRm_X_mul_X_pow_sub_one,
      one_pow, mul_one]
  have hpoly :
      polyInvSubst m f =
        ∑ k ∈ Finset.range (f.natDegree + 1),
          (monomial k (f.coeff k)).comp (X ^ (m - 1)) := by
    rw [polyInvSubst]
    conv_lhs => arg 1; rw [f.as_sum_range]
    rw [Polynomial.sum_comp]
  rw [hpoly, Finset.mul_sum, map_sum, reverse_eq_sum_range f, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  rw [monomial_comp, ← mul_assoc, mul_comm (X ^ f.natDegree) (C (f.coeff k)), mul_assoc,
    map_mul, hXinv k hk, ← C_mul_X_pow_eq_monomial, map_mul]

/-- If `g ∣ X ^ m - 1` (`m ≠ 0`), then `monicReciprocal g ∣ polyInvSubst m g`. -/
theorem monicReciprocal_dvd_polyInvSubst_of_dvd_X_pow_sub_one {m : ℕ} [NeZero m] {g : F[X]}
    (hg : g ∣ X ^ m - 1) : monicReciprocal g ∣ polyInvSubst m g := by
  have hg0 : g.eval 0 ≠ 0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
  have hrev_dvd : g.reverse ∣ X ^ m - 1 := by
    obtain ⟨h, hh⟩ := hg
    exact TauCeti.reverse_dvd_X_pow_sub_one hh.symm
  have htoRm := toRm_X_pow_mul_polyInvSubst_eq_reverse (m := m) g
  rw [toRm_eq_iff_dvd_sub] at htoRm
  have hdvd_prod : g.reverse ∣ X ^ g.natDegree * polyInvSubst m g := by
    have h1 : g.reverse ∣ (X ^ g.natDegree * polyInvSubst m g - g.reverse) + g.reverse :=
      dvd_add (dvd_trans hrev_dvd htoRm) dvd_rfl
    simpa using h1
  have hcop : IsCoprime g.reverse (X ^ g.natDegree) := by
    have hrev0 : g.reverse.eval 0 ≠ 0 :=
      TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hrev_dvd
    have hcopX : IsCoprime g.reverse X := by
      have hdvdX : X ∣ g.reverse - C (g.reverse.eval 0) := by
        simpa using (dvd_iff_isRoot (p := g.reverse - C (g.reverse.eval 0)) (a := (0 : F))).mpr
          (by simp)
      obtain ⟨q, hq⟩ := hdvdX
      refine ⟨C (g.reverse.eval 0)⁻¹, -(C (g.reverse.eval 0)⁻¹ * q), ?_⟩
      calc
        C (g.reverse.eval 0)⁻¹ * g.reverse + -(C (g.reverse.eval 0)⁻¹ * q) * X =
            C (g.reverse.eval 0)⁻¹ * (g.reverse - X * q) := by ring
        _ = C (g.reverse.eval 0)⁻¹ * C (g.reverse.eval 0) := by
          congr 1; rw [← hq]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hrev0, map_one]
    exact hcopX.pow_right
  have hdvd : g.reverse ∣ polyInvSubst m g := hcop.dvd_of_dvd_mul_left hdvd_prod
  rw [monicReciprocal_def]
  exact ((Units.mk0 (g.eval 0)⁻¹ (inv_ne_zero hg0)).map C.toMonoidHom).isUnit.mul_left_dvd.mpr hdvd

variable (F) in
/-- The constant-term `F`-linear functional `c₀ : Rm F m →ₗ[F] F` extracting the `0`-th coordinate
of `(TauCeti.cyclicQuotLinearEquiv F m).symm`. -/
@[expose] def rmCoeffZero (m : ℕ) [NeZero m] : Rm F m →ₗ[F] F :=
  (LinearMap.proj (⟨0, NeZero.pos m⟩ : Fin m)).comp
    (TauCeti.cyclicQuotLinearEquiv F m).symm.toLinearMap

/-- Evaluation of `rmCoeffZero` on `toRm m f`. -/
theorem rmCoeffZero_toRm {m : ℕ} [NeZero m] (f : F[X]) :
    rmCoeffZero F m (toRm m f) = (f %ₘ (X ^ m - 1)).coeff 0 := rfl

/-- On monomials `X ^ k`, `rmCoeffZero F m (toRm m (X ^ k))` equals `1` if `k % m = 0` and `0`
otherwise. -/
theorem rmCoeffZero_toRm_X_pow {m : ℕ} [NeZero m] (k : ℕ) :
    rmCoeffZero F m (toRm m (X ^ k : F[X])) = if k % m = 0 then 1 else 0 := by
  have hpos : 0 < m := NeZero.pos m
  rw [toRm_X_pow_mod, rmCoeffZero_toRm]
  have hmon : (X ^ m - 1 : F[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne m)
  have hdeg : (X ^ (k % m) : F[X]).degree < (X ^ m - 1 : F[X]).degree := by
    rw [degree_X_pow, ← C_1, degree_X_pow_sub_C hpos]
    exact Nat.cast_lt.mpr (Nat.mod_lt k hpos)
  rw [(modByMonic_eq_self_iff hmon).mpr hdeg, coeff_X_pow]
  simp only [eq_comm]

private lemma mod_add_sub_one_mul_eq_zero_iff {m : ℕ} [NeZero m] (i j : Fin m) :
    (i.1 + (m - 1) * j.1) % m = 0 ↔ i = j := by
  have hpos : 0 < m := NeZero.pos m
  have hsum : i.1 + (m - 1) * j.1 + j.1 = i.1 + j.1 * m := by
    have : (m - 1) * j.1 + j.1 = m * j.1 := by
      calc
        (m - 1) * j.1 + j.1 = (m - 1 + 1) * j.1 := by ring
        _ = m * j.1 := by rw [Nat.sub_add_cancel hpos]
    linarith
  constructor
  · intro h
    have h1 : (i.1 + (m - 1) * j.1 + j.1) % m = j.1 := by
      rw [← Nat.mod_add_mod, h, zero_add, Nat.mod_eq_of_lt j.2]
    have h2 : (i.1 + (m - 1) * j.1 + j.1) % m = i.1 := by
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    exact Fin.ext (h2.symm.trans h1)
  · rintro rfl
    have : i.1 + (m - 1) * i.1 = i.1 * m := by linarith
    rw [this, Nat.mul_mod_left]

/-- For `i, j : Fin m`, `rmCoeffZero F m (toRm m (X ^ i.1 * (X ^ (m - 1)) ^ j.1))` is the Kronecker
delta `if i = j then 1 else 0`. -/
theorem rmCoeffZero_toRm_X_pow_mul_inv_pow {m : ℕ} [NeZero m] (i j : Fin m) :
    rmCoeffZero F m (toRm m (X ^ (i : ℕ) * (X ^ (m - 1)) ^ (j : ℕ) : F[X])) =
      if i = j then 1 else 0 := by
  rw [← pow_mul, ← pow_add, rmCoeffZero_toRm_X_pow]
  simp only [mod_add_sub_one_mul_eq_zero_iff]

/-- **Single-block Euclidean-to-`Rm` dot product identity**: for `u, v : Fin m → F`,
`rmCoeffZero F m (toRm m (codewordToPoly u * polyInvSubst m (codewordToPoly v))) = u ⬝ᵥ v`. -/
theorem rmCoeffZero_codewordToPoly_mul_polyInvSubst {m : ℕ} [NeZero m] (u v : Fin m → F) :
    rmCoeffZero F m
        (toRm m (TauCeti.codewordToPoly u * polyInvSubst m (TauCeti.codewordToPoly v))) =
      u ⬝ᵥ v := by
  change rmCoeffZero F m
    (toRm m ((∑ i : Fin m, monomial (i : ℕ) (u i)) *
      (∑ j : Fin m, monomial (j : ℕ) (v j)).comp (X ^ (m - 1)))) = ∑ i : Fin m, u i * v i
  rw [Polynomial.sum_comp, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum, map_sum]
  have hterm : ∀ j : Fin m,
      rmCoeffZero F m
          (toRm m (monomial (i : ℕ) (u i) * (monomial (j : ℕ) (v j)).comp (X ^ (m - 1)))) =
        if i = j then u i * v j else 0 := by
    intro j
    have hmon :
        toRm m (monomial (i : ℕ) (u i) * (monomial (j : ℕ) (v j)).comp (X ^ (m - 1))) =
          (u i * v j) • toRm m (X ^ (i : ℕ) * (X ^ (m - 1)) ^ (j : ℕ) : F[X]) := by
      rw [monomial_comp, ← C_mul_X_pow_eq_monomial, ← toRm_C_mul]
      congr 1
      rw [map_mul C]
      ring
    rw [hmon, map_smul, rmCoeffZero_toRm_X_pow_mul_inv_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  simp_rw [hterm]
  simp

/-- Multiplying `r : Rm F m` by `toRm m ((X ^ (m - 1)) ^ i.1)` and applying `rmCoeffZero` extracts
the `i`-th coordinate of `(TauCeti.cyclicQuotLinearEquiv F m).symm r`. -/
theorem rmCoeffZero_inv_pow_mul {m : ℕ} [NeZero m] (r : Rm F m) (i : Fin m) :
    rmCoeffZero F m (toRm m ((X ^ (m - 1)) ^ (i : ℕ) : F[X]) * r) =
      (TauCeti.cyclicQuotLinearEquiv F m).symm r i := by
  set u : Fin m → F := (TauCeti.cyclicQuotLinearEquiv F m).symm r
  have hr : r = toRm m (TauCeti.codewordToPoly u) :=
    ((TauCeti.cyclicQuotLinearEquiv F m).apply_symm_apply r).symm
  rw [hr, ← map_mul]
  change rmCoeffZero F m
    (toRm m ((X ^ (m - 1)) ^ (i : ℕ) * ∑ j : Fin m, monomial (j : ℕ) (u j))) = u i
  rw [Finset.mul_sum, map_sum, map_sum]
  have hterm : ∀ j : Fin m,
      rmCoeffZero F m (toRm m ((X ^ (m - 1)) ^ (i : ℕ) * monomial (j : ℕ) (u j))) =
        if j = i then u j else 0 := by
    intro j
    have hmon :
        toRm m ((X ^ (m - 1)) ^ (i : ℕ) * monomial (j : ℕ) (u j)) =
          u j • toRm m (X ^ (j : ℕ) * (X ^ (m - 1)) ^ (i : ℕ) : F[X]) := by
      rw [← C_mul_X_pow_eq_monomial, ← toRm_C_mul]
      congr 1
      ring
    rw [hmon, map_smul, rmCoeffZero_toRm_X_pow_mul_inv_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  simp_rw [hterm]
  simp

/-- **Nondegeneracy of `rmCoeffZero`**: an element `r : Rm F m` vanishes if and only if
`rmCoeffZero F m (toRm m f * r) = 0` for all polynomials `f ∈ F[X]`. -/
theorem forall_rmCoeffZero_toRm_mul_eq_zero_iff {m : ℕ} [NeZero m] (r : Rm F m) :
    (∀ f : F[X], rmCoeffZero F m (toRm m f * r) = 0) ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr f ↦ by simp [hr]⟩
  apply (TauCeti.cyclicQuotLinearEquiv F m).symm.injective
  rw [map_zero]
  ext i
  rw [← rmCoeffZero_inv_pow_mul r i]
  exact h ((X ^ (m - 1)) ^ (i : ℕ))

/-- **Array Euclidean dot product via `Rm F m`**: for two words `u, v : Fin m × Fin l → F` with
column polynomial representatives `a, b : Fin l → F[X]` (i.e. `qcPolyEquiv F m l u j = toRm m (a j)`
and `qcPolyEquiv F m l v j = toRm m (b j)`),
`u ⬝ᵥ v = rmCoeffZero F m (toRm m (∑ j : Fin l, a j * polyInvSubst m (b j)))`. -/
theorem dotProduct_eq_rmCoeffZero_sum {m l : ℕ} [NeZero m]
    (u v : Fin m × Fin l → F) (a b : Fin l → F[X])
    (ha : ∀ j : Fin l, qcPolyEquiv F m l u j = toRm m (a j))
    (hb : ∀ j : Fin l, qcPolyEquiv F m l v j = toRm m (b j)) :
    u ⬝ᵥ v = rmCoeffZero F m (toRm m (∑ j : Fin l, a j * polyInvSubst m (b j))) := by
  rw [dotProduct, Fintype.sum_prod_type_right, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (fun i : Fin m ↦ u (i, j)) ⬝ᵥ (fun i : Fin m ↦ v (i, j)) = _
  rw [← rmCoeffZero_codewordToPoly_mul_polyInvSubst]
  congr 1
  have ha' : toRm m (TauCeti.codewordToPoly (fun i : Fin m ↦ u (i, j))) = toRm m (a j) := ha j
  have hb' : toRm m (TauCeti.codewordToPoly (fun i : Fin m ↦ v (i, j))) = toRm m (b j) := hb j
  have hbinv :
      toRm m (polyInvSubst m (TauCeti.codewordToPoly (fun i : Fin m ↦ v (i, j)))) =
        toRm m (polyInvSubst m (b j)) := by
    rw [toRm_eq_iff_dvd_sub] at hb' ⊢
    exact dvd_polyInvSubst_sub_of_dvd_sub hb'
  rw [map_mul, map_mul, ha', hbinv]

/-- **Fundamental QC Orthogonality Criterion**: given `a, b : Fin l → F[X]`, let
`u = (qcPolyEquiv F m l).symm (fun j ↦ toRm m (a j))` and
`v = (qcPolyEquiv F m l).symm (fun j ↦ toRm m (b j))`. Then `v` is Euclidean-orthogonal to every
`Rm F m`-multiple `(qcPolyEquiv F m l).symm (toRm m f • qcPolyEquiv F m l u)` (`f ∈ F[X]`) if and
only if `X ^ m - 1` divides `∑ j : Fin l, a j * polyInvSubst m (b j)`. -/
theorem forall_dotProduct_smul_eq_zero_iff_dvd_sum {m l : ℕ} [NeZero m]
    (a b : Fin l → F[X]) :
    (∀ f : F[X],
      (qcPolyEquiv F m l).symm (fun j ↦ toRm m (f * a j)) ⬝ᵥ
        (qcPolyEquiv F m l).symm (fun j ↦ toRm m (b j)) = 0) ↔
      (X ^ m - 1 : F[X]) ∣ ∑ j : Fin l, a j * polyInvSubst m (b j) := by
  set u := (qcPolyEquiv F m l).symm (fun j ↦ toRm m (a j))
  set v := (qcPolyEquiv F m l).symm (fun j ↦ toRm m (b j))
  have hv : ∀ j : Fin l, qcPolyEquiv F m l v j = toRm m (b j) := fun j ↦
    congrFun ((qcPolyEquiv F m l).apply_symm_apply (fun j' ↦ toRm m (b j'))) j
  have hdot : ∀ f : F[X],
      (qcPolyEquiv F m l).symm (fun j ↦ toRm m (f * a j)) ⬝ᵥ v =
        rmCoeffZero F m (toRm m f * toRm m (∑ j : Fin l, a j * polyInvSubst m (b j))) := by
    intro f
    have huf : ∀ j : Fin l,
        qcPolyEquiv F m l ((qcPolyEquiv F m l).symm (fun j' ↦ toRm m (f * a j'))) j =
          toRm m (f * a j) := fun j ↦
      congrFun ((qcPolyEquiv F m l).apply_symm_apply _) j
    rw [dotProduct_eq_rmCoeffZero_sum _ v (fun j ↦ f * a j) b huf hv]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, map_mul]
  simp_rw [hdot]
  rw [forall_rmCoeffZero_toRm_mul_eq_zero_iff, toRm_eq_zero_iff_dvd]

end ReciprocalAndPairing

/-! ### 5. Ideal dimensions, annihilators, and `2 × 2` matrices over `Rm F m` -/

section RmLinearAlgebra

variable {F : Type*} [Field F] {m : ℕ}

/-- The monic greatest common divisor `normalize (EuclideanDomain.gcd p (X ^ m - 1))`. -/
@[expose] def gcdWithXMPowSubOne (m : ℕ) (p : F[X]) : F[X] :=
  let _ := Classical.decEq F
  normalize (EuclideanDomain.gcd p (X ^ m - 1))

/-- Definitional unfolding of `gcdWithXMPowSubOne`. -/
theorem gcdWithXMPowSubOne_def (m : ℕ) (p : F[X]) :
    gcdWithXMPowSubOne m p =
      (let _ := Classical.decEq F; normalize (EuclideanDomain.gcd p (X ^ m - 1))) := rfl

/-- `gcdWithXMPowSubOne m p` divides `p`. -/
theorem gcdWithXMPowSubOne_dvd_left (p : F[X]) :
    gcdWithXMPowSubOne m p ∣ p := by
  classical
  exact (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left p (X ^ m - 1))

/-- `gcdWithXMPowSubOne m p` divides `X ^ m - 1`. -/
theorem gcdWithXMPowSubOne_dvd_right (p : F[X]) :
    gcdWithXMPowSubOne m p ∣ (X ^ m - 1 : F[X]) := by
  classical
  exact (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right p (X ^ m - 1))

/-- `gcdWithXMPowSubOne m p` is monic (`m ≠ 0`). -/
theorem monic_gcdWithXMPowSubOne [NeZero m] (p : F[X]) :
    (gcdWithXMPowSubOne m p).Monic := by
  classical
  have hne : EuclideanDomain.gcd p (X ^ m - 1) ≠ 0 :=
    TauCeti.ne_zero_of_dvd_X_pow_sub_one (EuclideanDomain.gcd_dvd_right p (X ^ m - 1))
  exact Polynomial.monic_normalize hne

/-- Any common divisor of `p` and `X ^ m - 1` divides `gcdWithXMPowSubOne m p`. -/
theorem dvd_gcdWithXMPowSubOne {d p : F[X]} (hdp : d ∣ p) (hdm : d ∣ X ^ m - 1) :
    d ∣ gcdWithXMPowSubOne m p := by
  classical
  exact (EuclideanDomain.dvd_gcd hdp hdm).trans (normalize_associated _).symm.dvd

/-- If `g` is monic, `toRm m P = toRm m R`, `g ∣ R`, `g ∣ X ^ m - 1`, and
`s * R + t * (X ^ m - 1) = g`, then `gcdWithXMPowSubOne m P = g`. -/
theorem gcdWithXMPowSubOne_eq_of_toRm_eq_and_bezout [NeZero m] {P R g s t : F[X]}
    (hg : g.Monic) (hPR : toRm m P = toRm m R)
    (hgR : g ∣ R) (hgm : g ∣ X ^ m - 1)
    (hbez : s * R + t * (X ^ m - 1) = g) :
    gcdWithXMPowSubOne m P = g := by
  have hd_PR : (X ^ m - 1 : F[X]) ∣ P - R := toRm_eq_iff_dvd_sub.mp hPR
  have hgP : g ∣ P := by
    have := dvd_add (hgm.trans hd_PR) hgR
    simpa using this
  have hd1 : g ∣ gcdWithXMPowSubOne m P := dvd_gcdWithXMPowSubOne hgP hgm
  set u := gcdWithXMPowSubOne m P
  have huP : u ∣ P := gcdWithXMPowSubOne_dvd_left P
  have hum : u ∣ X ^ m - 1 := gcdWithXMPowSubOne_dvd_right P
  have huR : u ∣ R := by
    have := dvd_sub huP (hum.trans hd_PR)
    simpa using this
  have hd2 : u ∣ g := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right huR s) (dvd_mul_of_dvd_right hum t)
  exact Polynomial.eq_of_monic_of_associated (monic_gcdWithXMPowSubOne P) hg
    (associated_of_dvd_dvd hd2 hd1)

/-- For `f, p ∈ F[X]`, `X ^ m - 1 ∣ f * p` if and only if
`(X ^ m - 1) / gcdWithXMPowSubOne m p ∣ f`. -/
theorem X_pow_sub_one_dvd_mul_iff [NeZero m] (f p : F[X]) :
    (X ^ m - 1 : F[X]) ∣ f * p ↔ ((X ^ m - 1) / gcdWithXMPowSubOne m p) ∣ f := by
  classical
  set u := gcdWithXMPowSubOne m p
  have hu_mon : u.Monic := monic_gcdWithXMPowSubOne p
  have hu0 : u ≠ 0 := hu_mon.ne_zero
  have hu_p : u ∣ p := gcdWithXMPowSubOne_dvd_left p
  have hu_m : u ∣ X ^ m - 1 := gcdWithXMPowSubOne_dvd_right p
  set q := (X ^ m - 1) / u
  set p₀ := p / u
  have hqm : u * q = X ^ m - 1 := EuclideanDomain.mul_div_cancel' hu0 hu_m
  have hpu : u * p₀ = p := EuclideanDomain.mul_div_cancel' hu0 hu_p
  have hcop : IsCoprime q p₀ := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    have hd_u : u * EuclideanDomain.gcd q p₀ ∣ u := by
      refine dvd_gcdWithXMPowSubOne ?_ ?_
      · rw [← hpu]; exact mul_dvd_mul_left u (EuclideanDomain.gcd_dvd_right q p₀)
      · rw [← hqm]; exact mul_dvd_mul_left u (EuclideanDomain.gcd_dvd_left q p₀)
    have hd1 : EuclideanDomain.gcd q p₀ ∣ 1 := by
      rw [← mul_dvd_mul_iff_left hu0, mul_one]
      exact hd_u
    exact isUnit_iff_dvd_one.mpr hd1
  rw [← hqm, ← hpu, show f * (u * p₀) = u * (f * p₀) by ring, mul_dvd_mul_iff_left hu0]
  exact ⟨hcop.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h p₀⟩

/-- Right multiplication by `toRm m p` as an `F`-linear endomorphism of `Rm F m`. -/
@[expose] def rmMulRightLinearMap (m : ℕ) (p : F[X]) : Rm F m →ₗ[F] Rm F m where
  toFun r := r * toRm m p
  map_add' r₁ r₂ := add_mul r₁ r₂ (toRm m p)
  map_smul' c r := by
    change (c • r) * toRm m p = c • (r * toRm m p)
    exact smul_mul_assoc c r (toRm m p)

/-- In `Rm F m`, the annihilator `{r : Rm F m | r * toRm m p = 0}` equals
`Ideal.span {toRm m ((X ^ m - 1) / gcdWithXMPowSubOne m p)}`, and its `F`-dimension is
`(gcdWithXMPowSubOne m p).natDegree`. -/
theorem finrank_ker_rmMulRightLinearMap [NeZero m] (p : F[X]) :
    Module.finrank F (LinearMap.ker (rmMulRightLinearMap m p)) =
      (gcdWithXMPowSubOne m p).natDegree := by
  classical
  set u := gcdWithXMPowSubOne m p
  have hu_m : u ∣ X ^ m - 1 := gcdWithXMPowSubOne_dvd_right p
  have hu0 : u ≠ 0 := (monic_gcdWithXMPowSubOne p).ne_zero
  set q := (X ^ m - 1) / u
  have hqm : u * q = X ^ m - 1 := EuclideanDomain.mul_div_cancel' hu0 hu_m
  have hq_m : q ∣ X ^ m - 1 := ⟨u, by rw [← hqm, mul_comm]⟩
  have hq0 : q ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hq_m
  have hdeg : u.natDegree + q.natDegree = m := by
    rw [← natDegree_mul hu0 hq0, hqm, ← C_1, natDegree_X_pow_sub_C]
  have hker :
      LinearMap.ker (rmMulRightLinearMap m p) =
        (Ideal.span ({toRm m q} : Set (Rm F m))).restrictScalars F := by
    ext r
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    change toRm m f * toRm m p = 0 ↔
      toRm m f ∈ (Ideal.span ({toRm m q} : Set (Rm F m))).restrictScalars F
    rw [← map_mul, toRm_eq_zero_iff_dvd, X_pow_sub_one_dvd_mul_iff, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨toRm m k, by rw [hk, map_mul]⟩, fun ⟨s, hs⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective s
    change toRm m f = toRm m q * toRm m k at hs
    rw [← map_mul, toRm_eq_iff_dvd_sub] at hs
    have h1 : q ∣ (f - q * k) + q * k := dvd_add (dvd_trans hq_m hs) (dvd_mul_right q k)
    simpa using h1
  rw [hker]
  have hfin := TauCeti.finrank_ideal_span_mk_cyclicQuot (F := F) (n := m) hq_m
  change Module.finrank F ((Ideal.span ({toRm m q} : Set (Rm F m))).restrictScalars F) =
    m - q.natDegree at hfin
  rw [hfin]
  omega

/-- **General `2 × 2` Matrix Kernel Lemma over `Rm F m`**: for `a, b, c, d ∈ F[X]`, the
`Rm F m`-linear map `Rm F m × Rm F m → Rm F m × Rm F m` sending
`(r₁, r₂) ↦ (r₁ a + r₂ c, r₁ b + r₂ d)` has trivial kernel if and only if
`gcdWithXMPowSubOne m (a * d - b * c) = 1`. -/
theorem rmMatrix2x2_ker_eq_bot_iff [NeZero m] (a b c d : F[X]) :
    (∀ r₁ r₂ : Rm F m,
      r₁ * toRm m a + r₂ * toRm m c = 0 →
      r₁ * toRm m b + r₂ * toRm m d = 0 →
      r₁ = 0 ∧ r₂ = 0) ↔
    gcdWithXMPowSubOne m (a * d - b * c) = 1 := by
  classical
  set Δ := a * d - b * c
  set u := gcdWithXMPowSubOne m Δ
  have hu_mon : u.Monic := monic_gcdWithXMPowSubOne Δ
  have hu_m : u ∣ X ^ m - 1 := gcdWithXMPowSubOne_dvd_right Δ
  have hu_Δ : u ∣ Δ := gcdWithXMPowSubOne_dvd_left Δ
  constructor
  · intro hker
    by_contra hu1
    have hdeg_pos : 0 < u.natDegree := by
      by_contra h0
      have hdeg0 : u.natDegree = 0 := by omega
      exact hu1 (Polynomial.eq_one_of_monic_natDegree_zero hu_mon hdeg0)
    have hnu : ¬ IsUnit u :=
      fun hunit ↦ ne_of_gt hdeg_pos (Polynomial.natDegree_eq_zero_of_isUnit hunit)
    obtain ⟨p, hp_irr, hp_u⟩ := WfDvdMonoid.exists_irreducible_factor hnu hu_mon.ne_zero
    have hp_m : p ∣ X ^ m - 1 := dvd_trans hp_u hu_m
    have hp_Δ : p ∣ Δ := dvd_trans hp_u hu_Δ
    have hp0 : p ≠ 0 := hp_irr.ne_zero
    set q := (X ^ m - 1) / p
    have hpq : p * q = X ^ m - 1 := EuclideanDomain.mul_div_cancel' hp0 hp_m
    have hq_not_dvd : ∀ f : F[X], toRm m (q * f) = 0 ↔ p ∣ f := by
      intro f
      rw [toRm_eq_zero_iff_dvd, ← hpq, mul_comm p q, mul_dvd_mul_iff_left
        (TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨p, by rw [← hpq, mul_comm]⟩)]
    have hqΔ : toRm m (q * Δ) = 0 := (hq_not_dvd Δ).mpr hp_Δ
    by_cases hac : ¬ (p ∣ a ∧ p ∣ c)
    · have h1 : toRm m (-q * c) * toRm m a + toRm m (q * a) * toRm m c = 0 := by
        rw [← map_mul, ← map_mul, ← map_add]
        have : -q * c * a + q * a * c = 0 := by ring
        rw [this, map_zero]
      have h2 : toRm m (-q * c) * toRm m b + toRm m (q * a) * toRm m d = 0 := by
        rw [← map_mul, ← map_mul, ← map_add,
          show -q * c * b + q * a * d = q * Δ by dsimp [Δ]; ring, hqΔ]
      obtain ⟨hr1, hr2⟩ := hker _ _ h1 h2
      rw [show -q * c = q * (-c) by ring, hq_not_dvd, dvd_neg] at hr1
      rw [hq_not_dvd] at hr2
      exact hac ⟨hr2, hr1⟩
    · push Not at hac
      by_cases hbd : ¬ (p ∣ b ∧ p ∣ d)
      · have h1 : toRm m (q * d) * toRm m a + toRm m (-q * b) * toRm m c = 0 := by
          rw [← map_mul, ← map_mul, ← map_add,
            show q * d * a + -q * b * c = q * Δ by dsimp [Δ]; ring, hqΔ]
        have h2 : toRm m (q * d) * toRm m b + toRm m (-q * b) * toRm m d = 0 := by
          rw [← map_mul, ← map_mul, ← map_add]
          have : q * d * b + -q * b * d = 0 := by ring
          rw [this, map_zero]
        obtain ⟨hr1, hr2⟩ := hker _ _ h1 h2
        rw [hq_not_dvd] at hr1
        rw [show -q * b = q * (-b) by ring, hq_not_dvd, dvd_neg] at hr2
        exact hbd ⟨hr2, hr1⟩
      · push Not at hbd
        have h1 : toRm m q * toRm m a + 0 * toRm m c = 0 := by
          rw [zero_mul, add_zero, ← map_mul, (hq_not_dvd a).mpr hac.1]
        have h2 : toRm m q * toRm m b + 0 * toRm m d = 0 := by
          rw [zero_mul, add_zero, ← map_mul, (hq_not_dvd b).mpr hbd.1]
        obtain ⟨hr1, _⟩ := hker (toRm m q) 0 h1 h2
        have hp1 : p ∣ 1 := (hq_not_dvd 1).mp (by simpa using hr1)
        exact hp_irr.not_isUnit (isUnit_iff_dvd_one.mpr hp1)
  · intro hu1 r₁ r₂ h1 h2
    have hcop : IsCoprime Δ (X ^ m - 1) := by
      rw [← EuclideanDomain.gcd_isUnit_iff]
      have hu_unit : IsUnit u := by rw [hu1]; exact isUnit_one
      exact (normalize_associated _).isUnit_iff.mp hu_unit
    obtain ⟨s, t, hst⟩ := hcop
    have hunit : toRm m s * toRm m Δ = 1 := by
      have hmap := congrArg (toRm m) hst
      rw [map_add, map_mul, map_mul, (toRm_eq_zero_iff_dvd.mpr dvd_rfl), mul_zero, add_zero,
        map_one] at hmap
      exact hmap
    have hr1Δ : r₁ * toRm m Δ = 0 := by
      have hsub : r₁ * toRm m Δ = (r₁ * toRm m a + r₂ * toRm m c) * toRm m d -
          (r₁ * toRm m b + r₂ * toRm m d) * toRm m c := by
        dsimp [Δ]; simp only [map_sub, map_mul]; ring
      rw [hsub, h1, h2, zero_mul, zero_mul, sub_self]
    have hr2Δ : r₂ * toRm m Δ = 0 := by
      have hsub : r₂ * toRm m Δ = (r₁ * toRm m b + r₂ * toRm m d) * toRm m a -
          (r₁ * toRm m a + r₂ * toRm m c) * toRm m b := by
        dsimp [Δ]; simp only [map_sub, map_mul]; ring
      rw [hsub, h1, h2, zero_mul, zero_mul, sub_self]
    refine ⟨?_, ?_⟩
    · rw [← mul_one r₁, ← hunit, ← mul_assoc, mul_comm r₁ (toRm m s), mul_assoc, hr1Δ, mul_zero]
    · rw [← mul_one r₂, ← hunit, ← mul_assoc, mul_comm r₂ (toRm m s), mul_assoc, hr2Δ, mul_zero]

end RmLinearAlgebra

/-! ### 6. Self-reciprocal irreducible degree parity and CRT constituent formulas (Eqs. (4)–(9)) -/

section SelfReciprocalAndConstituents

variable {F : Type*} [Field F]

/-- Any monic self-reciprocal polynomial `u ∈ F[X]` satisfies `u(0) ^ 2 = 1`. -/
theorem eval_zero_sq_eq_one_of_isSelfReciprocal {u : F[X]} (hmon : u.Monic)
    (hsr : IsSelfReciprocal u) (hu0 : u.eval 0 ≠ 0) :
    (u.eval 0) ^ 2 = 1 := by
  have heq : C (u.eval 0)⁻¹ * u.reverse = u := hsr
  have hev := congrArg (eval 0) heq
  rw [eval_mul, eval_C, ← coeff_zero_eq_eval_zero u.reverse, coeff_reverse, revAt_zero,
    ← leadingCoeff, hmon.leadingCoeff, mul_one] at hev
  calc
    (u.eval 0) ^ 2 = u.eval 0 * u.eval 0 := sq (u.eval 0)
    _ = (u.eval 0)⁻¹ * u.eval 0 := congrArg (· * u.eval 0) hev.symm
    _ = 1 := inv_mul_cancel₀ hu0

/-- **Odd-degree self-reciprocal root theorem (Section 2, p. 3 & Theorem 3.7 proof)**: every monic
self-reciprocal polynomial `u ∈ F[X]` of odd `natDegree` with `u(0) ≠ 0` has `1` or `-1` as a root
(`u.eval 1 = 0 ∨ u.eval (-1) = 0`), equivalently `X - 1 ∣ u ∨ X + 1 ∣ u`. -/
theorem eval_one_eq_zero_or_eval_neg_one_eq_zero_of_isSelfReciprocal_of_odd
    {u : F[X]} (hmon : u.Monic) (hsr : IsSelfReciprocal u) (hu0 : u.eval 0 ≠ 0)
    (hodd : Odd u.natDegree) :
    u.eval 1 = 0 ∨ u.eval (-1) = 0 := by
  have hsq : (u.eval 0) ^ 2 = 1 := eval_zero_sq_eq_one_of_isSelfReciprocal hmon hsr hu0
  have hrev_eq : u.reverse = C (u.eval 0) * u := by
    calc
      u.reverse = C (u.eval 0) * (C (u.eval 0)⁻¹ * u.reverse) := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu0, map_one, one_mul]
      _ = C (u.eval 0) * u := by rw [← monicReciprocal_def, hsr]
  have hpair_sum : ∀ g : ℕ → F, ∀ r : ℕ,
      ∑ x ∈ Finset.range (2 * r + 1 + 1), g x =
        ∑ x ∈ Finset.range (r + 1), (g x + g (2 * r + 1 - x)) := by
    intro g r
    rw [show 2 * r + 1 + 1 = (r + 1) + (r + 1) by omega, Finset.sum_range_add,
      ← Finset.sum_range_reflect (fun x ↦ g (r + 1 + x)) (r + 1), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    rw [show r + 1 + (r + 1 - 1 - x) = 2 * r + 1 - x by omega]
  obtain ⟨r, hr⟩ := hodd
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · right
    have hcoeff : ∀ k ≤ 2 * r + 1, u.coeff (2 * r + 1 - k) = u.coeff k := by
      intro k hk
      have hkc := congrArg (fun p : F[X] ↦ p.coeff k) hrev_eq
      rw [h1, map_one, one_mul, coeff_reverse, hr, revAt_le hk] at hkc
      exact hkc
    rw [u.as_sum_range, hr, ← coe_evalRingHom, map_sum]
    simp_rw [coe_evalRingHom, eval_monomial]
    rw [hpair_sum (fun x ↦ u.coeff x * (-1 : F) ^ x) r]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hle : x ≤ 2 * r + 1 := by omega
    have hpow : (-1 : F) ^ (2 * r + 1 - x) = -((-1 : F) ^ x) := by
      have hsum_exp : (2 * r + 1 - x) + x = 2 * r + 1 := by omega
      have hmul : (-1 : F) ^ (2 * r + 1 - x) * (-1 : F) ^ x = -1 := by
        rw [← pow_add, hsum_exp, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      have hx2 : (-1 : F) ^ x * (-1 : F) ^ x = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : F) ^ (2 * r + 1 - x) =
            ((-1 : F) ^ (2 * r + 1 - x) * (-1 : F) ^ x) * (-1 : F) ^ x := by
          rw [mul_assoc, hx2, mul_one]
        _ = -((-1 : F) ^ x) := by rw [hmul, neg_one_mul]
    rw [hcoeff x hle, hpow, mul_neg, add_neg_cancel]
  · left
    have hcoeff : ∀ k ≤ 2 * r + 1, u.coeff (2 * r + 1 - k) = -u.coeff k := by
      intro k hk
      have hkc := congrArg (fun p : F[X] ↦ p.coeff k) hrev_eq
      rw [hm1, map_neg, map_one, neg_one_mul, coeff_neg, coeff_reverse, hr, revAt_le hk] at hkc
      exact hkc
    rw [u.as_sum_range, hr, ← coe_evalRingHom, map_sum]
    simp_rw [coe_evalRingHom, eval_monomial, one_pow, mul_one]
    rw [hpair_sum u.coeff r]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    rw [hcoeff x (by omega), add_neg_cancel]

/-- **Even-degree theorem for self-reciprocal irreducible polynomials (Section 2, p. 3)**: any monic
irreducible self-reciprocal polynomial `g ∈ F[X]` with `g(0) ≠ 0` that is neither `X - 1` nor
`X + 1` has even degree (`Even g.natDegree`). -/
theorem even_natDegree_of_irreducible_of_isSelfReciprocal
    {g : F[X]} (hmon : g.Monic) (hirr : Irreducible g) (hsr : IsSelfReciprocal g)
    (hg0 : g.eval 0 ≠ 0) (hne1 : g ≠ X - 1) (hne2 : g ≠ X + 1) :
    Even g.natDegree := by
  by_contra hnot_even
  have hodd : Odd g.natDegree := Nat.not_even_iff_odd.mp hnot_even
  rcases eval_one_eq_zero_or_eval_neg_one_eq_zero_of_isSelfReciprocal_of_odd hmon hsr hg0 hodd with
    hroot1 | hroot2
  · have hdvd : X - C (1 : F) ∣ g := dvd_iff_isRoot.mpr hroot1
    rw [map_one] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hdeg_q : q.natDegree = 0 := by
      rcases hirr.isUnit_or_isUnit hq with hu | hq_unit
      · exfalso
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [← C_1, natDegree_X_sub_C] at this
        omega
      · exact Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hq_mon : q = 1 := by
      have hlc := congrArg leadingCoeff hq
      rw [hmon.leadingCoeff, leadingCoeff_mul, ← C_1, (monic_X_sub_C (1 : F)).leadingCoeff,
        one_mul] at hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q]
      simpa [Polynomial.leadingCoeff, hdeg_q] using congrArg C hlc.symm
    rw [hq_mon, mul_one] at hq
    exact hne1 hq
  · have hdvd : X - C (-1 : F) ∣ g := dvd_iff_isRoot.mpr hroot2
    rw [map_neg, map_one, sub_neg_eq_add] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have h1_mon : (X + 1 : F[X]).Monic := by
      simpa [sub_neg_eq_add] using monic_X_sub_C (-1 : F)
    have h1_deg : (X + 1 : F[X]).natDegree = 1 := by
      simp
    have hdeg_q : q.natDegree = 0 := by
      rcases hirr.isUnit_or_isUnit hq with hu | hq_unit
      · exfalso
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · exact Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hq_mon : q = 1 := by
      have hlc := congrArg leadingCoeff hq
      rw [hmon.leadingCoeff, leadingCoeff_mul, h1_mon.leadingCoeff, one_mul] at hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q]
      simpa [Polynomial.leadingCoeff, hdeg_q] using congrArg C hlc.symm
    rw [hq_mon, mul_one] at hq
    exact hne2 hq

/-- **Constituent LCP Characterization (Equation (8), Carlet et al. Theorem
3.1)**: in a direct-sum decomposition of ambient `F`-modules into finite families of constituent
spaces `(E_i)` and `(H'_j × H''_j)`, a pair of decomposed codes is complementary (`IsCompl`) in
every constituent if and only if each constituent pair is complementary. -/
theorem isCompl_pi_constituents_iff {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (C D : ∀ i, Submodule F (V i)) :
    IsCompl (Submodule.pi Set.univ C) (Submodule.pi Set.univ D) ↔
      ∀ i, IsCompl (C i) (D i) := by
  classical
  simp_rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  constructor
  · intro ⟨hdisj, hcodisj⟩ i
    refine ⟨fun x hx ↦ ?_, fun x _ ↦ ?_⟩
    · have hm : Pi.single i x ∈ Submodule.pi Set.univ C ⊓ Submodule.pi Set.univ D :=
        ⟨fun j _ ↦ by rcases eq_or_ne j i with rfl | hne <;> simp_all,
         fun j _ ↦ by rcases eq_or_ne j i with rfl | hne <;> simp_all⟩
      have hb := hdisj hm; rw [Submodule.mem_bot] at hb ⊢; simpa using congrFun hb i
    · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hcodisj (Submodule.mem_top :
        Pi.single i x ∈ ⊤))
      exact Submodule.mem_sup.mpr ⟨y i, hy i trivial, z i, hz i trivial,
        by simpa using congrFun hyz i⟩
  · refine fun h ↦ ⟨fun x hx ↦ ?_, fun x _ ↦ ?_⟩
    · rw [Submodule.mem_bot]; ext i
      have hi : x i ∈ (⊥ : Submodule F (V i)) := (h i).1 ⟨hx.1 i trivial, hx.2 i trivial⟩
      rwa [Submodule.mem_bot] at hi
    · have hdec : ∀ i, ∃ y ∈ C i, ∃ z ∈ D i, y + z = x i :=
        fun i ↦ Submodule.mem_sup.mp ((h i).2 Submodule.mem_top)
      choose y hy z hz hyz using hdec
      exact Submodule.mem_sup.mpr ⟨y, fun i _ ↦ hy i, z, fun i _ ↦ hz i, funext hyz⟩

/-- **Constituent Hull Dimension Formula (Equation (7)) and LCD Constituent
Criterion (Equation (9))**: given constituent degree weights
`deg_g : Fin s → ℕ` and `deg_h : Fin t → ℕ` and constituent hull/intersection dimensions
`hh : Fin s → ℕ`, `d₁ d₂ : Fin t → ℕ`, the total weighted hull dimension
`∑ i : Fin s, deg_g i * hh i + ∑ j : Fin t, deg_h j * (d₁ j + d₂ j)` vanishes if and only if
every positive-degree constituent has `hh i = 0`, `d₁ j = 0`, and `d₂ j = 0`. -/
theorem constituentHullDimSum_eq_zero_iff {s t : ℕ}
    (deg_g : Fin s → ℕ) (deg_h : Fin t → ℕ)
    (hh : Fin s → ℕ) (d₁ d₂ : Fin t → ℕ)
    (hdeg_g : ∀ i, 0 < deg_g i) (hdeg_h : ∀ j, 0 < deg_h j) :
    (∑ i : Fin s, deg_g i * hh i + ∑ j : Fin t, deg_h j * (d₁ j + d₂ j) = 0) ↔
      (∀ i : Fin s, hh i = 0) ∧ (∀ j : Fin t, d₁ j = 0 ∧ d₂ j = 0) := by
  rw [Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun h i ↦ (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (ne_of_gt (hdeg_g i)),
      fun h i _ ↦ by simp [h i]⟩
  · exact ⟨fun h j ↦ Nat.add_eq_zero_iff.mp
        ((mul_eq_zero.mp (h j (Finset.mem_univ j))).resolve_left (ne_of_gt (hdeg_h j))),
      fun h j _ ↦ by simp [(h j).1, (h j).2]⟩

end SelfReciprocalAndConstituents

/-! ### 7. Ling–Solé CRT decomposition of `IsQCCode` (Equations (4)–(9), `main.tex:224–254`) -/

section LingSoleCRT

variable {F : Type*} [Field F]

private lemma reverse_reverse_of_eval_zero_ne_zero {f : F[X]} (hf0 : f.eval 0 ≠ 0) :
    f.reverse.reverse = f := by
  have hntd : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr
    (Or.inr (by simpa [coeff_zero_eq_eval_zero] using hf0))
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, hntd, Nat.sub_zero]
  ext n; rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_reverse, Polynomial.revAt_invol]

/-- If `f` is monic and divides `X ^ m - 1` (`m ≠ 0`), then
`monicReciprocal (monicReciprocal f) = f`. -/
theorem monicReciprocal_monicReciprocal_of_dvd_X_pow_sub_one {m : ℕ} [NeZero m] {f : F[X]}
    (hmon : f.Monic) (hf : f ∣ X ^ m - 1) :
    monicReciprocal (monicReciprocal f) = f := by
  have hf0 : f.eval 0 ≠ 0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hf
  have hrev0 : f.reverse.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]; exact hmon.leadingCoeff
  have hmrev0 : (monicReciprocal f).eval 0 = (f.eval 0)⁻¹ := by
    rw [monicReciprocal_def, eval_mul, eval_C, hrev0, mul_one]
  have hrev_inv : (monicReciprocal f).reverse = C (f.eval 0)⁻¹ * f := by
    rw [monicReciprocal_def, Polynomial.reverse_mul_of_domain, Polynomial.reverse_C,
      reverse_reverse_of_eval_zero_ne_zero hf0]
  rw [monicReciprocal_def, hmrev0, inv_inv, hrev_inv, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hf0, map_one, one_mul]

/-- If `f` is monic, irreducible, and divides `X ^ m - 1` (`m ≠ 0`), then `monicReciprocal f`
is also irreducible. -/
theorem irreducible_monicReciprocal_of_dvd_X_pow_sub_one {m : ℕ} [NeZero m] {f : F[X]}
    (hmon : f.Monic) (hirr : Irreducible f) (hf : f ∣ X ^ m - 1) :
    Irreducible (monicReciprocal f) := by
  have hf0 : f.eval 0 ≠ 0 := TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hf
  have hdvd_rec : monicReciprocal f ∣ X ^ m - 1 := monicReciprocal_dvd_X_pow_sub_one hf
  have hxm_ne : (X ^ m - 1 : F[X]) ≠ 0 := by
    rw [← C_1]; exact (monic_X_pow_sub_C (1 : F) (NeZero.ne m)).ne_zero
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_monicReciprocal_of_dvd_X_pow_sub_one hf] at hdeg
    exact hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; rfl))
  · have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hxm_ne ((dvd_mul_right a b).trans (hab ▸ hdvd_rec))
    have hb0 : b ≠ 0 := ne_zero_of_dvd_ne_zero hxm_ne ((dvd_mul_left b a).trans (hab ▸ hdvd_rec))
    have hrev_f : (monicReciprocal f).reverse = C (f.eval 0)⁻¹ * f := by
      rw [monicReciprocal_def, Polynomial.reverse_mul_of_domain, Polynomial.reverse_C,
        reverse_reverse_of_eval_zero_ne_zero hf0]
    have hf_dvd : f ∣ a.reverse * b.reverse := by
      rw [← Polynomial.reverse_mul_of_domain, ← hab, hrev_f]; exact dvd_mul_left f _
    have hdeg_sum : a.natDegree + b.natDegree = f.natDegree := by
      rw [← natDegree_monicReciprocal_of_dvd_X_pow_sub_one hf, hab, natDegree_mul ha0 hb0]
    have hfp : 0 < f.natDegree := hirr.natDegree_pos
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).dvd_or_dvd hf_dvd with h | h
    · have hle := (Polynomial.natDegree_le_of_dvd h (mt Polynomial.reverse_eq_zero.mp ha0)).trans
        a.reverse_natDegree_le
      right; rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0]
      simp [show b.natDegree = 0 by omega]
    · have hle := (Polynomial.natDegree_le_of_dvd h (mt Polynomial.reverse_eq_zero.mp hb0)).trans
        b.reverse_natDegree_le
      left; rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0]
      simp [show a.natDegree = 0 by omega]

/-- **Equation (4) (`main.tex:225–229`)**: under `(m : F) ≠ 0` (`gcd(m, q) = 1`), `X ^ m - 1`
factors into `s` distinct self-reciprocal monic irreducible polynomials `g_i` and `t` reciprocal
pairs `(h_j, h_j^*)` of distinct monic irreducible polynomials, with all `s + 2t` factors pairwise
distinct and pairwise coprime. -/
theorem exists_selfReciprocal_reciprocalPair_prod_eq_X_pow_sub_one
    (m : ℕ) [NeZero m] (hm : (m : F) ≠ 0) :
    ∃ (s t : ℕ) (g : Fin s → F[X]) (h : Fin t → F[X]),
      (∀ i, (g i).Monic ∧ Irreducible (g i) ∧ IsSelfReciprocal (g i)) ∧
      (∀ j, (h j).Monic ∧ Irreducible (h j) ∧ ¬ IsSelfReciprocal (h j)) ∧
      Function.Injective (Sum.elim g (Sum.elim h fun j ↦ monicReciprocal (h j))) ∧
      Pairwise (Function.onFun IsCoprime
        (Sum.elim g (Sum.elim h fun j ↦ monicReciprocal (h j)))) ∧
      (∏ i : Fin s, g i) * ∏ j : Fin t, (h j * monicReciprocal (h j)) = X ^ m - 1 := by
  classical
  obtain ⟨N, f, _, hinj, hmon, hirr, _, hprod⟩ :=
    InformationTheory.exists_monic_irreducible_prod_eq_X_pow_sub_C (F := F) hm one_ne_zero
  rw [C_1] at hprod
  have hdvd : ∀ k : Fin N, f k ∣ X ^ m - 1 := fun k ↦ InformationTheory.dvd_of_prod_eq hprod k
  have hrec_mem : ∀ k : Fin N, ∃ k' : Fin N, f k' = monicReciprocal (f k) := fun k ↦ by
    have hm_rec := monic_monicReciprocal_of_dvd_X_pow_sub_one (hdvd k)
    have hi_rec := irreducible_monicReciprocal_of_dvd_X_pow_sub_one (hmon k) (hirr k) (hdvd k)
    have hp_rec := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi_rec
    have hprod_dvd : ∀ s : Finset (Fin N), monicReciprocal (f k) ∣ ∏ i ∈ s, f i →
        ∃ i ∈ s, monicReciprocal (f k) ∣ f i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro hd; exact absurd (isUnit_iff_dvd_one.mpr hd) hp_rec.not_isUnit
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]; intro hd
        rcases hp_rec.dvd_or_dvd hd with hda | hds
        · exact ⟨a, Finset.mem_insert_self a s, hda⟩
        · obtain ⟨i, hi, hdi⟩ := ih hds; exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩
    obtain ⟨k', _, hk'⟩ :=
      hprod_dvd Finset.univ (hprod ▸ monicReciprocal_dvd_X_pow_sub_one (hdvd k))
    refine ⟨k', (eq_of_monic_of_associated hm_rec (hmon k')
      (hi_rec.associated_of_dvd (hirr k') hk')).symm⟩
  choose σ hσ using hrec_mem
  have hσ_invol : Function.Involutive σ := fun k ↦ hinj (by
    rw [hσ, hσ, monicReciprocal_monicReciprocal_of_dvd_X_pow_sub_one (hmon k) (hdvd k)])
  have hσ_inj : Function.Injective σ := hσ_invol.injective
  let S_sr := Finset.univ.filter fun k ↦ σ k = k
  let S_pair := Finset.univ.filter fun k ↦ k < σ k
  let S_pair' := S_pair.image σ
  have hdisj1 : Disjoint S_sr S_pair :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h2 h1.symm
  have hdisj2 : Disjoint S_sr S_pair' := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
    exact ne_of_lt (Finset.mem_filter.mp ha).2
      (by simpa [hσ_invol a] using (Finset.mem_filter.mp h1).2)
  have hdisj3 : Disjoint S_pair S_pair' := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
    exact lt_asymm (by simpa [hσ_invol a] using (Finset.mem_filter.mp h1).2)
      (Finset.mem_filter.mp ha).2
  have huniv : Finset.univ = S_sr ∪ (S_pair ∪ S_pair') := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      true_and, true_iff, S_sr, S_pair, S_pair']
    rcases lt_trichotomy k (σ k) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr ⟨σ k, by rwa [hσ_invol], hσ_invol k⟩)
  let e_sr := (Finset.equivFin S_sr).symm
  let e_pair := (Finset.equivFin S_pair).symm
  let g : Fin S_sr.card → F[X] := fun i ↦ f (e_sr i).1
  let h : Fin S_pair.card → F[X] := fun j ↦ f (e_pair j).1
  let idxAll : Fin S_sr.card ⊕ Fin S_pair.card ⊕ Fin S_pair.card → Fin N :=
    Sum.elim (fun i ↦ (e_sr i).1) (Sum.elim (fun j ↦ (e_pair j).1) (fun j ↦ σ (e_pair j).1))
  have hidx_inj : Function.Injective idxAll := by
    rintro (i | j | j) (i' | j' | j') hxy <;> dsimp [idxAll] at hxy
    · exact congrArg Sum.inl (e_sr.injective (Subtype.ext hxy))
    · exact absurd (hxy ▸ (e_pair j').2) (Finset.disjoint_left.mp hdisj1 (e_sr i).2)
    · exact absurd (hxy ▸ Finset.mem_image_of_mem σ (e_pair j').2)
        (Finset.disjoint_left.mp hdisj2 (e_sr i).2)
    · exact absurd (hxy.symm ▸ (e_pair j).2) (Finset.disjoint_left.mp hdisj1 (e_sr i').2)
    · exact congrArg (Sum.inr ∘ Sum.inl) (e_pair.injective (Subtype.ext hxy))
    · exact absurd (hxy ▸ Finset.mem_image_of_mem σ (e_pair j').2)
        (Finset.disjoint_left.mp hdisj3 (e_pair j).2)
    · exact absurd (hxy.symm ▸ Finset.mem_image_of_mem σ (e_pair j).2)
        (Finset.disjoint_left.mp hdisj2 (e_sr i').2)
    · exact absurd (hxy.symm ▸ Finset.mem_image_of_mem σ (e_pair j).2)
        (Finset.disjoint_left.mp hdisj3 (e_pair j').2)
    · exact congrArg (Sum.inr ∘ Sum.inr) (e_pair.injective (Subtype.ext (hσ_inj hxy)))
  have hfam_eq : Sum.elim g (Sum.elim h fun j ↦ monicReciprocal (h j)) = f ∘ idxAll := by
    ext x; rcases x with i | j | j <;> simp [g, h, idxAll, hσ]
  have hfam_inj := hfam_eq ▸ hinj.comp hidx_inj
  have hprod_sr : ∏ i : Fin S_sr.card, g i = ∏ k ∈ S_sr, f k :=
    (Fintype.prod_equiv e_sr (fun i ↦ f (e_sr i).1) (fun k ↦ f k.1) fun _ ↦ rfl).trans
      (Finset.prod_coe_sort S_sr f)
  have hprod_pair : ∏ j : Fin S_pair.card, h j = ∏ k ∈ S_pair, f k :=
    (Fintype.prod_equiv e_pair (fun j ↦ f (e_pair j).1) (fun k ↦ f k.1) fun _ ↦ rfl).trans
      (Finset.prod_coe_sort S_pair f)
  have hprod_pair' : ∏ j : Fin S_pair.card, monicReciprocal (h j) = ∏ k ∈ S_pair', f k := by
    rw [show ∏ j : Fin S_pair.card, monicReciprocal (h j) =
        ∏ j : Fin S_pair.card, f (σ (e_pair j).1)
        from Finset.prod_congr rfl fun j _ ↦ (hσ _).symm]
    exact (Fintype.prod_equiv e_pair (fun j ↦ f (σ (e_pair j).1)) (fun k ↦ f (σ k.1))
      fun _ ↦ rfl).trans ((Finset.prod_coe_sort S_pair (fun k ↦ f (σ k))).trans
        (Finset.prod_image (fun a _ b _ hab ↦ hσ_inj hab)).symm)
  refine ⟨S_sr.card, S_pair.card, g, h,
    fun i ↦ ⟨hmon _, hirr _,
      by rw [isSelfReciprocal_def, ← hσ, (Finset.mem_filter.mp (e_sr i).2).2]⟩,
    fun j ↦ ⟨hmon _, hirr _, fun hsr ↦ ne_of_lt (Finset.mem_filter.mp (e_pair j).2).2
      (hinj (by rwa [isSelfReciprocal_def, ← hσ] at hsr)).symm⟩,
    hfam_inj, InformationTheory.pairwise_isCoprime_of_monic_irreducible hfam_inj
      (fun x ↦ hfam_eq ▸ hmon (idxAll x)) (fun x ↦ hfam_eq ▸ hirr (idxAll x)), ?_⟩
  rw [Finset.prod_mul_distrib, hprod_sr, hprod_pair, hprod_pair', ← Finset.prod_union hdisj3,
    ← Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj1, hdisj2⟩), ← huniv, hprod]

/-- The `Rm F m`-submodule of `Fin l → Rm F m` corresponding to an `l`-QC code `C` (`m ≠ 0`). -/
def qcSubmoduleOfCode {m l : ℕ} [NeZero m] {C : TauCeti.LinearCode F (Fin m × Fin l)}
    (hC : IsQCCode C) : Submodule (Rm F m) (Fin l → Rm F m) where
  carrier := C.map (qcPolyEquiv F m l).toLinearMap
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' r w hw := by
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hw
    exact Submodule.mem_map.mpr ⟨(qcPolyEquiv F m l).symm (r • qcPolyEquiv F m l c),
      (isQCCode_iff_forall_toRm_smul_mem.mp hC) r c hc, (qcPolyEquiv F m l).apply_symm_apply _⟩

/-- Membership in `qcSubmoduleOfCode hC`. -/
@[simp]
theorem mem_qcSubmoduleOfCode_iff {m l : ℕ} [NeZero m]
    {C : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) (w : Fin l → Rm F m) :
    w ∈ qcSubmoduleOfCode hC ↔ (qcPolyEquiv F m l).symm w ∈ C := by
  change w ∈ C.map (qcPolyEquiv F m l).toLinearMap ↔ _; rw [Submodule.mem_map]
  exact ⟨by rintro ⟨c, hc, rfl⟩; simpa using hc,
    fun hw ↦ ⟨_, hw, (qcPolyEquiv F m l).apply_symm_apply w⟩⟩

/-- The **constituent** of an `l`-QC code `C` at a factor `p ∣ X ^ m - 1` (`main.tex:236–239`). -/
def qcConstituent {m l : ℕ} [NeZero m] {C : TauCeti.LinearCode F (Fin m × Fin l)}
    (hC : IsQCCode C) {p : F[X]} (hp : p ∣ X ^ m - 1) :
    Submodule (F[X] ⧸ Ideal.span ({p} : Set F[X]))
      (Fin l → F[X] ⧸ Ideal.span ({p} : Set F[X])) :=
  InformationTheory.qtConstituent hp (qcSubmoduleOfCode hC)

/-- **Equation (5) (`main.tex:236–238`)**: CRT decomposition of an `l`-QC code `C` as an
`F`-linear isomorphism onto the product of its constituents `(f k) ∣ X ^ m - 1`. -/
def qcCodeEquivPiConstituent {ι : Type*} [Fintype ι] {m l : ℕ} [NeZero m]
    {f : ι → F[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ k, f k = X ^ m - 1)
    {C : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) :
    C ≃ₗ[F] ((k : ι) →
      (qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod k)).restrictScalars F) :=
  ((qcPolyEquiv F m l).submoduleMap C).trans ((LinearEquiv.ofEq _ _ (by ext w; rfl)).trans
    (InformationTheory.qtSubmoduleEquivPiConstituent hf_cop hf_prod (qcSubmoduleOfCode hC)))

/-- Dimension decomposition of an `l`-QC code `C` into its irreducible constituents
(`main.tex:236–246`). -/
theorem finrank_qcCode_eq_sum_natDegree_mul {ι : Type*} [Fintype ι] {m l : ℕ} [NeZero m]
    {f : ι → F[X]} (hirr : ∀ k, Irreducible (f k))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ k, f k = X ^ m - 1)
    {C : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) :
    Module.finrank F C = ∑ k : ι, (f k).natDegree *
      Module.finrank (F[X] ⧸ Ideal.span ({f k} : Set F[X]))
        (qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod k)) := by
  classical
  have _ : ∀ k : ι, Module.Finite F ((qcConstituent hC
      (InformationTheory.dvd_of_prod_eq hf_prod k)).restrictScalars F) := fun k ↦ by
    have _ := InformationTheory.finiteDimensional_quotient_span_of_irreducible (hirr k)
    change Module.Finite F (Submodule.restrictScalars F _)
    infer_instance
  rw [(qcCodeEquivPiConstituent hf_cop hf_prod hC).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun k _ ↦
    InformationTheory.finrank_restrictScalars_eq_natDegree_mul_of_irreducible (hirr k) _

/-- `polyInvSubst m` is an involution modulo any factor `p ∣ X ^ m - 1`. -/
theorem polyInvSubst_comp_sub_self_dvd (m : ℕ) [NeZero m] {p : F[X]}
    (hp : p ∣ X ^ m - 1) (q : F[X]) : p ∣ polyInvSubst m (polyInvSubst m q) - q :=
  dvd_trans hp (by rw [← toRm_eq_zero_iff_dvd, map_sub, toRm_polyInvSubst_polyInvSubst, sub_self])

/-- The `F`-algebra homomorphism `(F[X] ⧸ Ideal.span {p}) →ₐ[F] (F[X] ⧸ Ideal.span {q})`
induced by `x ↦ x ^ (m - 1)` when `q ∣ polyInvSubst m p`. -/
@[expose] def polyInvSubstAlgHom (m : ℕ) {p q : F[X]} (hpq : q ∣ polyInvSubst m p) :
    (F[X] ⧸ Ideal.span ({p} : Set F[X])) →ₐ[F] (F[X] ⧸ Ideal.span ({q} : Set F[X])) :=
  Ideal.Quotient.liftₐ (Ideal.span ({p} : Set F[X]))
    ((Ideal.Quotient.mkₐ F (Ideal.span ({q} : Set F[X]))).comp
      (Polynomial.aeval (X ^ (m - 1) : F[X])))
    fun r hr ↦ by
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hr
      have h0 : Ideal.Quotient.mk (Ideal.span ({q} : Set F[X])) (polyInvSubst m p) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hpq)
      change Ideal.Quotient.mk (Ideal.span ({q} : Set F[X])) (polyInvSubst m (p * u)) = 0
      rw [polyInvSubst_mul, map_mul, h0, zero_mul]

/-- The `F`-algebra involution on `Rm F m` induced by `polyInvSubst m` (`x ↦ x^{m-1}`). -/
@[expose] def rmInv (m : ℕ) [NeZero m] : Rm F m ≃ₐ[F] Rm F m :=
  have hdvd : (X ^ m - 1 : F[X]) ∣ polyInvSubst m (X ^ m - 1 : F[X]) := by
    rw [← toRm_eq_zero_iff_dvd, polyInvSubst_sub, polyInvSubst_pow, polyInvSubst_X,
      polyInvSubst_one, map_sub, map_pow, map_one, ← map_pow, ← pow_mul, mul_comm, pow_mul,
      map_pow, toRm_X_pow_self, one_pow, sub_self]
  let φ := polyInvSubstAlgHom m hdvd
  have hinv : ∀ x : Rm F m, φ (φ x) = x := fun x ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq.mpr
      (Ideal.mem_span_singleton.mpr (polyInvSubst_comp_sub_self_dvd m dvd_rfl r))
  { toFun := φ, invFun := φ, left_inv := hinv, right_inv := hinv
    map_mul' := map_mul φ, map_add' := map_add φ, commutes' := φ.commutes }

@[simp]
theorem rmInv_toRm {m : ℕ} [NeZero m] (p : F[X]) :
    rmInv m (toRm m p) = toRm m (polyInvSubst m p) := rfl

/-- For a monic factor `p ∣ X ^ m - 1` (`m ≠ 0`), `polyInvSubst m` induces an `F`-algebra
isomorphism `(F[X] ⧸ Ideal.span {p}) ≃ₐ[F] (F[X] ⧸ Ideal.span {monicReciprocal p})`. -/
@[expose] def qcFactorInvEquiv {m : ℕ} [NeZero m] {p : F[X]} (hmon : p.Monic) (hp : p ∣ X ^ m - 1) :
    (F[X] ⧸ Ideal.span ({p} : Set F[X])) ≃ₐ[F]
      (F[X] ⧸ Ideal.span ({monicReciprocal p} : Set F[X])) :=
  have hp_rec := monicReciprocal_dvd_X_pow_sub_one hp
  have h1 := monicReciprocal_dvd_polyInvSubst_of_dvd_X_pow_sub_one hp
  have h2 : p ∣ polyInvSubst m (monicReciprocal p) := by
    have h := monicReciprocal_dvd_polyInvSubst_of_dvd_X_pow_sub_one hp_rec
    rwa [monicReciprocal_monicReciprocal_of_dvd_X_pow_sub_one hmon hp] at h
  let φ := polyInvSubstAlgHom m h1
  let ψ := polyInvSubstAlgHom m h2
  { toFun := φ, invFun := ψ
    left_inv := fun x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq.mpr
        (Ideal.mem_span_singleton.mpr (polyInvSubst_comp_sub_self_dvd m hp r))
    right_inv := fun x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq.mpr
        (Ideal.mem_span_singleton.mpr (polyInvSubst_comp_sub_self_dvd m hp_rec r))
    map_mul' := map_mul φ, map_add' := map_add φ, commutes' := φ.commutes }

@[simp]
theorem qcFactorInvEquiv_mk {m : ℕ} [NeZero m] {p : F[X]} (hmon : p.Monic) (hp : p ∣ X ^ m - 1)
    (q : F[X]) :
    qcFactorInvEquiv hmon hp (Ideal.Quotient.mk (Ideal.span ({p} : Set F[X])) q) =
      Ideal.Quotient.mk (Ideal.span ({monicReciprocal p} : Set F[X])) (polyInvSubst m q) := rfl

/-- When `g` is monic, self-reciprocal, and divides `X ^ m - 1`, `qcFactorInvEquiv` gives an
involutive `F`-algebra automorphism `σ_g` of `F[X] ⧸ Ideal.span {g}` (`x ↦ x^{m-1}`). -/
def qcSelfRecipAut {m : ℕ} [NeZero m] {g : F[X]} (hmon : g.Monic) (hg : g ∣ X ^ m - 1)
    (hsr : IsSelfReciprocal g) :
    (F[X] ⧸ Ideal.span ({g} : Set F[X])) ≃ₐ[F] (F[X] ⧸ Ideal.span ({g} : Set F[X])) :=
  (qcFactorInvEquiv hmon hg).trans (Ideal.quotientEquivAlgOfEq F (by rw [hsr]))

@[simp]
theorem qcSelfRecipAut_mk {m : ℕ} [NeZero m] {g : F[X]} (hmon : g.Monic) (hg : g ∣ X ^ m - 1)
    (hsr : IsSelfReciprocal g) (q : F[X]) :
    qcSelfRecipAut hmon hg hsr (Ideal.Quotient.mk (Ideal.span ({g} : Set F[X])) q) =
      Ideal.Quotient.mk (Ideal.span ({g} : Set F[X])) (polyInvSubst m q) := by
  simp [qcSelfRecipAut]

theorem qcSelfRecipAut_involutive {m : ℕ} [NeZero m] {g : F[X]} (hmon : g.Monic)
    (hg : g ∣ X ^ m - 1) (hsr : IsSelfReciprocal g) :
    Function.Involutive (qcSelfRecipAut hmon hg hsr) := fun x ↦ by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [qcSelfRecipAut_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact polyInvSubst_comp_sub_self_dvd m hg q

/-- Transporting a submodule along a ring equivalence `τ : K₁ ≃+* K₂` coordinatewise on
`Fin l → K₁`. -/
def mapSubmoduleRingEquiv {K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂]
    (τ : K₁ ≃+* K₂) {l : ℕ} (U : Submodule K₁ (Fin l → K₁)) : Submodule K₂ (Fin l → K₂) where
  carrier := (fun v j ↦ τ (v j)) '' (U : Set (Fin l → K₁))
  zero_mem' := ⟨0, U.zero_mem, funext fun _ ↦ map_zero τ⟩
  add_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact
    ⟨u + v, U.add_mem hu hv, funext fun _ ↦ map_add τ _ _⟩
  smul_mem' c _ := by rintro ⟨v, hv, rfl⟩; exact
    ⟨τ.symm c • v, U.smul_mem (τ.symm c) hv, funext fun j ↦ by simp [map_mul]⟩

@[simp]
theorem mem_mapSubmoduleRingEquiv {K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂]
    (τ : K₁ ≃+* K₂) {l : ℕ} {U : Submodule K₁ (Fin l → K₁)} {w : Fin l → K₂} :
    w ∈ mapSubmoduleRingEquiv τ U ↔ (fun j ↦ τ.symm (w j)) ∈ U := by
  change w ∈ (fun v j ↦ τ (v j)) '' (U : Set (Fin l → K₁)) ↔ _
  exact ⟨by rintro ⟨v, hv, rfl⟩; simpa using hv,
    fun hw ↦ ⟨fun j ↦ τ.symm (w j), hw, funext fun j ↦ τ.apply_symm_apply (w j)⟩⟩

/-- `mapSubmoduleRingEquiv τ U` has the same dimension over `K₂` as `U` over `K₁`. -/
theorem finrank_mapSubmoduleRingEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (τ : K₁ ≃+* K₂) {l : ℕ} (U : Submodule K₁ (Fin l → K₁)) :
    Module.finrank K₂ (mapSubmoduleRingEquiv τ U) = Module.finrank K₁ U := by
  let b := Module.finBasis K₁ U
  let v : Fin (Module.finrank K₁ U) → mapSubmoduleRingEquiv τ U :=
    fun i ↦ ⟨fun j ↦ τ ((b i).1 j), ⟨(b i).1, (b i).2, rfl⟩⟩
  have hv_ind : LinearIndependent K₂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsum : (∑ a, τ.symm (c a) • b a) = 0 := by
      ext j; simpa [v, map_sum, map_mul, τ.symm_apply_apply] using
        congrArg (fun x : mapSubmoduleRingEquiv τ U ↦ τ.symm (x.1 j)) hc
    simpa using congrArg τ ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ hsum i)
  have hv_span : ⊤ ≤ Submodule.span K₂ (Set.range v) := by
    rintro ⟨w, ⟨u, hu, rfl⟩⟩ _
    have hmem : (∑ i, τ (b.repr ⟨u, hu⟩ i) • v i) ∈ Submodule.span K₂ (Set.range v) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    convert hmem using 1; ext j
    have hj := congrArg (fun x : U ↦ τ (x.1 j)) (b.sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul] at hj ⊢; exact hj.symm
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hv_ind hv_span), Fintype.card_fin]

private lemma mem_qcSubmoduleOfCode_euclideanDual_iff {m l : ℕ} [NeZero m]
    {C : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) (v : Fin l → Rm F m) :
    v ∈ qcSubmoduleOfCode hC.euclideanDual ↔
      ∀ u ∈ qcSubmoduleOfCode hC, ∑ j : Fin l, u j * rmInv m (v j) = 0 := by
  rw [mem_qcSubmoduleOfCode_iff, Submodule.mem_euclideanDual]
  constructor
  · intro hv u hu; rw [mem_qcSubmoduleOfCode_iff] at hu
    have hu' : ∀ j, ∃ p, toRm m p = u j := fun j ↦ Ideal.Quotient.mk_surjective (u j)
    have hv' : ∀ j, ∃ q, toRm m q = v j := fun j ↦ Ideal.Quotient.mk_surjective (v j)
    choose a ha using hu'; choose b hb using hv'
    have hdot : ∀ g : F[X], (qcPolyEquiv F m l).symm (fun j ↦ toRm m (g * a j)) ⬝ᵥ
        (qcPolyEquiv F m l).symm (fun j ↦ toRm m (b j)) = 0 := fun g ↦ by
      rw [show (fun j ↦ toRm m (g * a j)) = toRm m g • u from funext fun j ↦ by simp [ha j],
        show (fun j ↦ toRm m (b j)) = v from funext hb]
      simpa only [(qcPolyEquiv F m l).apply_symm_apply] using
        hv _ ((isQCCode_iff_forall_toRm_smul_mem.mp hC) (toRm m g) _ hu)
    have hdvd := (forall_dotProduct_smul_eq_zero_iff_dvd_sum a b).mp hdot
    rw [← toRm_eq_zero_iff_dvd, map_sum] at hdvd
    simpa only [map_mul, ha, hb, ← rmInv_toRm] using hdvd
  · intro hsum c hc
    have hc' : ∀ j, ∃ p, toRm m p = qcPolyEquiv F m l c j :=
      fun j ↦ Ideal.Quotient.mk_surjective (qcPolyEquiv F m l c j)
    have hv' : ∀ j, ∃ q, toRm m q = v j := fun j ↦ Ideal.Quotient.mk_surjective (v j)
    choose a ha using hc'; choose b hb using hv'
    have hdvd : (X ^ m - 1 : F[X]) ∣ ∑ j : Fin l, a j * polyInvSubst m (b j) := by
      rw [← toRm_eq_zero_iff_dvd, map_sum]
      simpa only [map_mul, ha, hb, ← rmInv_toRm] using
        hsum (qcPolyEquiv F m l c) ((mem_qcSubmoduleOfCode_iff hC _).mpr (by simpa using hc))
    have hdot := (forall_dotProduct_smul_eq_zero_iff_dvd_sum a b).mpr hdvd 1
    have h1a : (qcPolyEquiv F m l).symm (fun j ↦ toRm m (1 * a j)) = c := by
      apply (qcPolyEquiv F m l).injective
      rw [(qcPolyEquiv F m l).apply_symm_apply]; ext j; simp [ha j]
    rwa [h1a, show (fun j ↦ toRm m (b j)) = v from funext hb] at hdot

/-- **Equation (6) (`main.tex:240–242`, general form)**: constituent of `C.euclideanDual` at `f k`
equals the transported Euclidean dual of the `(σ k)`-th constituent along `qcFactorInvEquiv`. -/
theorem qcConstituent_euclideanDual_eq {ι : Type*} [Fintype ι] {m l : ℕ} [NeZero m]
    {f : ι → F[X]} (hf_mon : ∀ k, (f k).Monic) (hirr : ∀ k, Irreducible (f k))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ k, f k = X ^ m - 1)
    (σ : Equiv.Perm ι) (hσ : ∀ k, f (σ k) = monicReciprocal (f k))
    {C : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) (k : ι) :
    qcConstituent hC.euclideanDual (InformationTheory.dvd_of_prod_eq hf_prod k) =
      mapSubmoduleRingEquiv
        ((qcFactorInvEquiv (hf_mon (σ k)) (InformationTheory.dvd_of_prod_eq hf_prod (σ k))).trans
          (Ideal.quotientEquivAlgOfEq F (by
            rw [hσ k, monicReciprocal_monicReciprocal_of_dvd_X_pow_sub_one (hf_mon k)
              (InformationTheory.dvd_of_prod_eq hf_prod k)]))).toRingEquiv
        (qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod (σ k))).euclideanDual := by
  classical
  let e_k := (qcFactorInvEquiv (hf_mon (σ k))
    (InformationTheory.dvd_of_prod_eq hf_prod (σ k))).trans (Ideal.quotientEquivAlgOfEq F (by
      rw [hσ k, monicReciprocal_monicReciprocal_of_dvd_X_pow_sub_one (hf_mon k)
        (InformationTheory.dvd_of_prod_eq hf_prod k)]))
  have hσ_invol : Function.Involutive σ := fun a ↦ by
    by_contra ha
    have hrec : f (σ (σ a)) = f a := by
      rw [hσ, hσ, monicReciprocal_monicReciprocal_of_dvd_X_pow_sub_one (hf_mon a)
        (InformationTheory.dvd_of_prod_eq hf_prod a)]
    have hcop := hf_cop ha; rw [Function.onFun, hrec] at hcop
    exact (hirr a).not_isUnit (hcop.isUnit_of_dvd' dvd_rfl dvd_rfl)
  have hcrt_rmInv : ∀ (r : Rm F m) (a : ι),
      InformationTheory.polyQuotCRTEquiv hf_cop hf_prod (rmInv m r) (σ a) =
        ((qcFactorInvEquiv (hf_mon a) (InformationTheory.dvd_of_prod_eq hf_prod a)).trans
          (Ideal.quotientEquivAlgOfEq F (by rw [hσ a])))
          (InformationTheory.polyQuotCRTEquiv hf_cop hf_prod r a) := fun r a ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hmk : ∀ q : F[X], (Ideal.Quotient.mk (Ideal.span ({X ^ m - 1} : Set F[X])) q : Rm F m) =
        toRm m q := fun _ ↦ rfl
    rw [hmk p, rmInv_toRm, ← hmk p, ← hmk (polyInvSubst m p),
      InformationTheory.polyQuotCRTEquiv_mk_apply, InformationTheory.polyQuotCRTEquiv_mk_apply]
    simp [qcFactorInvEquiv_mk]
  have he_symm : ∀ x : F[X] ⧸ Ideal.span ({f k} : Set F[X]),
      e_k.toRingEquiv.symm x =
        ((qcFactorInvEquiv (hf_mon k) (InformationTheory.dvd_of_prod_eq hf_prod k)).trans
          (Ideal.quotientEquivAlgOfEq F (by rw [hσ k]))) x := fun x ↦ by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply e_k.injective; change e_k (e_k.symm _) = _; rw [e_k.apply_symm_apply]
    simp only [e_k, AlgEquiv.trans_apply, qcFactorInvEquiv_mk, Ideal.quotientEquivAlgOfEq_mk]
    rw [eq_comm]; exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      (polyInvSubst_comp_sub_self_dvd m (InformationTheory.dvd_of_prod_eq hf_prod k) q))
  change _ = mapSubmoduleRingEquiv e_k.toRingEquiv _
  ext w
  rw [qcConstituent, InformationTheory.mem_qtConstituent_iff_crt hf_cop hf_prod,
    mem_mapSubmoduleRingEquiv, Submodule.mem_euclideanDual]
  constructor
  · rintro ⟨v, hv, rfl⟩ y hy
    rw [qcConstituent, InformationTheory.mem_qtConstituent_iff_crt hf_cop hf_prod] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hcrt := congrArg (fun z ↦ InformationTheory.polyQuotCRTEquiv hf_cop hf_prod z (σ k))
      ((mem_qcSubmoduleOfCode_euclideanDual_iff hC v).mp hv u hu)
    simp only [map_sum, map_mul, map_zero, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply,
      hcrt_rmInv, ← he_symm] at hcrt
    simpa only [dotProduct, InformationTheory.qtCRTModLinearEquiv_apply] using hcrt
  · intro hw
    let y₀ : (a : ι) → Fin l → F[X] ⧸ Ideal.span ({f a} : Set F[X]) := Pi.single k w
    let v := (InformationTheory.qtCRTModLinearEquiv hf_cop hf_prod l).symm y₀
    refine ⟨v, (mem_qcSubmoduleOfCode_euclideanDual_iff hC v).mpr fun u hu ↦ ?_, by simp [v, y₀]⟩
    apply (InformationTheory.polyQuotCRTEquiv hf_cop hf_prod).injective; ext a
    simp only [map_sum, map_mul, map_zero, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply]
    have hvj : ∀ b j, InformationTheory.polyQuotCRTEquiv hf_cop hf_prod (v j) b = y₀ b j :=
      fun b j ↦ by simp [v]
    by_cases ha : a = σ k
    · subst ha
      have ha_eq : ∀ j : Fin l,
          InformationTheory.polyQuotCRTEquiv hf_cop hf_prod (rmInv m (v j)) (σ k) =
            e_k.toRingEquiv.symm (w j) := fun j ↦ by
        rw [hcrt_rmInv (v j) k, hvj k j, ← he_symm]; simp [y₀]
      have hu_mem : InformationTheory.qtCRTModLinearEquiv hf_cop hf_prod l u (σ k) ∈
          qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod (σ k)) :=
        (InformationTheory.mem_qtConstituent_iff_crt hf_cop hf_prod).mpr ⟨u, hu, rfl⟩
      simp_rw [ha_eq]
      simpa only [dotProduct, InformationTheory.qtCRTModLinearEquiv_apply] using hw _ hu_mem
    · have ha_ne : ∀ j : Fin l,
          InformationTheory.polyQuotCRTEquiv hf_cop hf_prod (rmInv m (v j)) a = 0 := fun j ↦ by
        rw [← hσ_invol a, hcrt_rmInv (v j) (σ a), hvj (σ a) j]
        dsimp [y₀]; rw [Pi.single_eq_of_ne (fun h ↦ ha (by rw [← h, hσ_invol]))]; simp
      simp [ha_ne]

/-- **Equation (6) (`main.tex:240–242`, self-reciprocal constituent)**: at a self-reciprocal factor
`g`, the dual constituent equals `(qcSelfRecipAut hmon hg hsr).toRingEquiv.galoisDual` of `C_g`. -/
theorem qcConstituent_euclideanDual_selfReciprocal_eq {ι : Type*} [Fintype ι] {m l : ℕ}
    [NeZero m] {f : ι → F[X]} (hf_mon : ∀ k, (f k).Monic) (hirr : ∀ k, Irreducible (f k))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ k, f k = X ^ m - 1)
    (σ : Equiv.Perm ι) (hσ : ∀ k, f (σ k) = monicReciprocal (f k))
    {C : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) {k : ι} (hk : σ k = k) :
    qcConstituent hC.euclideanDual (InformationTheory.dvd_of_prod_eq hf_prod k) =
      (qcSelfRecipAut (hf_mon k) (InformationTheory.dvd_of_prod_eq hf_prod k)
        (by rw [isSelfReciprocal_def, ← hσ k, hk])).toRingEquiv.galoisDual
        (qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod k)) := by
  rw [qcConstituent_euclideanDual_eq hf_mon hirr hf_cop hf_prod σ hσ hC k]
  let e_k := (qcFactorInvEquiv (hf_mon (σ k))
    (InformationTheory.dvd_of_prod_eq hf_prod (σ k))).trans (Ideal.quotientEquivAlgOfEq F (by
      rw [hσ k, monicReciprocal_monicReciprocal_of_dvd_X_pow_sub_one (hf_mon k)
        (InformationTheory.dvd_of_prod_eq hf_prod k)]))
  let φ := qcSelfRecipAut (hf_mon k) (InformationTheory.dvd_of_prod_eq hf_prod k)
    (by rw [isSelfReciprocal_def, ← hσ k, hk])
  let ιk : (F[X] ⧸ Ideal.span ({f (σ k)} : Set F[X])) ≃ₐ[F]
      (F[X] ⧸ Ideal.span ({f k} : Set F[X])) := Ideal.quotientEquivAlgOfEq F (by rw [hk])
  have hcongr : ∀ x : F[X] ⧸ Ideal.span ({f k} : Set F[X]), ιk (e_k.toRingEquiv.symm x) = φ x := by
    intro x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have he_eq : e_k.toRingEquiv.symm (Ideal.Quotient.mk (Ideal.span ({f k} : Set F[X])) q) =
        ιk.symm (φ (Ideal.Quotient.mk (Ideal.span ({f k} : Set F[X])) q)) := by
      apply e_k.injective; change e_k (e_k.symm _) = _; rw [e_k.apply_symm_apply]
      simp only [e_k, φ, ιk, AlgEquiv.trans_apply, qcSelfRecipAut_mk,
        Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk, qcFactorInvEquiv_mk]
      rw [eq_comm]; exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
        (polyInvSubst_comp_sub_self_dvd m (InformationTheory.dvd_of_prod_eq hf_prod k) q))
    rw [he_eq, ιk.apply_symm_apply]
  have hcast_iff : ∀ u : Fin l → F[X] ⧸ Ideal.span ({f k} : Set F[X]),
      u ∈ qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod k) ↔
        (fun j ↦ ιk.symm (u j)) ∈
          qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod (σ k)) := fun u ↦ by
    simp only [qcConstituent, InformationTheory.mem_qtConstituent_iff_crt hf_cop hf_prod]
    constructor <;> rintro ⟨v, hv, hvu⟩ <;> refine ⟨v, hv, funext fun j ↦ ?_⟩
    · rw [← congrArg (fun z ↦ ιk.symm (z j)) hvu]
      simp only [ιk, InformationTheory.qtCRTModLinearEquiv_apply,
        InformationTheory.polyQuotCRTEquiv_eq_factor]
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (v j); rw [← hq]; simp
    · have hj := congrArg (fun z ↦ ιk (z j)) hvu; rw [ιk.apply_symm_apply] at hj; rw [← hj]
      simp only [ιk, InformationTheory.qtCRTModLinearEquiv_apply,
        InformationTheory.polyQuotCRTEquiv_eq_factor]
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (v j); rw [← hq]; simp
  change mapSubmoduleRingEquiv e_k.toRingEquiv _ = φ.toRingEquiv.galoisDual _
  ext w
  rw [mem_mapSubmoduleRingEquiv, Submodule.mem_euclideanDual, RingEquiv.mem_galoisDual]
  constructor
  · intro hw u hu
    have h0 := congrArg ιk (hw _ ((hcast_iff u).mp hu))
    simp only [dotProduct, map_sum, map_mul, map_zero, ιk.apply_symm_apply] at h0
    simp_rw [hcongr] at h0; exact h0
  · intro hw y hy
    have hy' := (hcast_iff (fun j ↦ ιk (y j))).mpr (by simpa using hy)
    have hsymm : ∀ x, ιk.symm (φ x) = e_k.toRingEquiv.symm x :=
      fun x ↦ by rw [← hcongr x, ιk.symm_apply_apply]
    simpa [dotProduct, map_sum, map_mul, map_zero, hsymm] using congrArg ιk.symm (hw _ hy')

/-- **Equations (7) & (9) (`main.tex:244–254`, general constituent hull dimension)**:
`C.hullDim = ∑ k, (f k).natDegree * dim_{K k} (C_k ⊓ (C.euclideanDual)_k)`. -/
theorem hullDim_isQCCode_eq_sum_constituent {ι : Type*} [Fintype ι] {m l : ℕ} [NeZero m]
    {f : ι → F[X]} (hirr : ∀ k, Irreducible (f k))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ k, f k = X ^ m - 1)
    {C : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) :
    C.hullDim = ∑ k : ι, (f k).natDegree *
      Module.finrank (F[X] ⧸ Ideal.span ({f k} : Set F[X]))
        ↥(qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod k) ⊓
          qcConstituent hC.euclideanDual (InformationTheory.dvd_of_prod_eq hf_prod k)) := by
  have hqc_hull : IsQCCode C.euclideanHull :=
    isQCCode_iff.mpr fun c hc ↦ Submodule.mem_euclideanHull.mpr
      ⟨isQCCode_iff.mp hC c (Submodule.mem_euclideanHull.mp hc).1,
        isQCCode_iff.mp hC.euclideanDual c (Submodule.mem_euclideanHull.mp hc).2⟩
  have hsub_hull : qcSubmoduleOfCode hqc_hull =
      qcSubmoduleOfCode hC ⊓ qcSubmoduleOfCode hC.euclideanDual := by
    ext w; simp [mem_qcSubmoduleOfCode_iff, Submodule.mem_euclideanHull]
  have hconst_hull : ∀ k : ι,
      qcConstituent hqc_hull (InformationTheory.dvd_of_prod_eq hf_prod k) =
        qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod k) ⊓
          qcConstituent hC.euclideanDual (InformationTheory.dvd_of_prod_eq hf_prod k) := fun k ↦ by
    rw [qcConstituent, hsub_hull, InformationTheory.qtConstituent_inf_of_crt hf_cop hf_prod]; rfl
  rw [Submodule.hullDim_def]; change Module.finrank F C.euclideanHull = _
  rw [finrank_qcCode_eq_sum_natDegree_mul hirr hf_cop hf_prod hqc_hull]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hconst_hull k]

/-- **Equation (8) (`main.tex:248–250`)**: two `l`-QC codes `C, D` form an LCP (`IsLCP C D`) if
and only if every pair of corresponding CRT constituents `(C_k, D_k)` is complementary. -/
theorem isLCP_isQCCode_iff_forall_qcConstituent {ι : Type*} [Fintype ι] {m l : ℕ} [NeZero m]
    {f : ι → F[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ k, f k = X ^ m - 1)
    {C D : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) (hD : IsQCCode D) :
    IsLCP C D ↔ ∀ k : ι, IsCompl (qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod k))
        (qcConstituent hD (InformationTheory.dvd_of_prod_eq hf_prod k)) := by
  rw [isLCP_def]
  have h1 : IsCompl C D ↔ IsCompl (qcSubmoduleOfCode hC) (qcSubmoduleOfCode hD) := by
    rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff]
    constructor <;> rintro ⟨hi, hs⟩ <;> refine ⟨?_, ?_⟩
    · ext w; simp only [Submodule.mem_inf, mem_qcSubmoduleOfCode_iff, Submodule.mem_bot]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, by rintro rfl; simp⟩
      have hm : (qcPolyEquiv F m l).symm w ∈ C ⊓ D := ⟨h1, h2⟩
      rw [hi, Submodule.mem_bot] at hm; simpa using congrArg (qcPolyEquiv F m l) hm
    · rw [eq_top_iff]; intro w _
      obtain ⟨c, hc, d, hd, hcd⟩ :=
        Submodule.mem_sup.mp (hs ▸ Submodule.mem_top : (qcPolyEquiv F m l).symm w ∈ C ⊔ D)
      exact Submodule.mem_sup.mpr ⟨qcPolyEquiv F m l c, (mem_qcSubmoduleOfCode_iff hC _).mpr
        (by simpa using hc), qcPolyEquiv F m l d, (mem_qcSubmoduleOfCode_iff hD _).mpr
        (by simpa using hd), by rw [← map_add, hcd, (qcPolyEquiv F m l).apply_symm_apply]⟩
    · ext c; simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨hc, hd⟩ ↦ ?_, by rintro rfl; simp⟩
      have hm : qcPolyEquiv F m l c ∈ qcSubmoduleOfCode hC ⊓ qcSubmoduleOfCode hD := by
        simp [mem_qcSubmoduleOfCode_iff, hc, hd]
      rw [hi, Submodule.mem_bot] at hm; simpa using congrArg (qcPolyEquiv F m l).symm hm
    · rw [eq_top_iff]; intro c _
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
        (hs ▸ Submodule.mem_top : qcPolyEquiv F m l c ∈ qcSubmoduleOfCode hC ⊔ qcSubmoduleOfCode hD)
      exact Submodule.mem_sup.mpr ⟨(qcPolyEquiv F m l).symm u,
        (mem_qcSubmoduleOfCode_iff hC u).mp hu, (qcPolyEquiv F m l).symm v,
        (mem_qcSubmoduleOfCode_iff hD v).mp hv,
        by rw [← map_add, huv, (qcPolyEquiv F m l).symm_apply_apply]⟩
  exact h1.trans (InformationTheory.isCompl_iff_forall_qtConstituent hf_cop hf_prod
    (qcSubmoduleOfCode hC) (qcSubmoduleOfCode hD))

/-- **Equation (9) (`main.tex:252–254`)**: an `l`-QC code `C` is LCD (`C.IsLCD`) if and only if
every constituent intersection `C_k ⊓ (C.euclideanDual)_k` is trivial (`⊥`). -/
theorem isLCD_isQCCode_iff_forall_qcConstituent {ι : Type*} [Fintype ι] {m l : ℕ} [NeZero m]
    {f : ι → F[X]} (hirr : ∀ k, Irreducible (f k))
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ k, f k = X ^ m - 1)
    {C : TauCeti.LinearCode F (Fin m × Fin l)} (hC : IsQCCode C) :
    C.IsLCD ↔ ∀ k : ι, qcConstituent hC (InformationTheory.dvd_of_prod_eq hf_prod k) ⊓
        qcConstituent hC.euclideanDual (InformationTheory.dvd_of_prod_eq hf_prod k) = ⊥ := by
  rw [Submodule.isLCD_iff_hullDim_eq_zero,
    hullDim_isQCCode_eq_sum_constituent hirr hf_cop hf_prod hC, Finset.sum_eq_zero_iff]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩ <;>
    (have _ := InformationTheory.isMaximal_span_singleton_of_irreducible (hirr k);
     let : Field (F[X] ⧸ Ideal.span ({f k} : Set F[X])) :=
       Ideal.Quotient.field (Ideal.span ({f k} : Set F[X])))
  · exact Submodule.finrank_eq_zero.mp ((mul_eq_zero.mp (h k (Finset.mem_univ k))).resolve_left
      (ne_of_gt (hirr k).natDegree_pos))
  · rw [h k, finrank_bot, mul_zero]

end LingSoleCRT

end Papers.arxiv_2307_05449
