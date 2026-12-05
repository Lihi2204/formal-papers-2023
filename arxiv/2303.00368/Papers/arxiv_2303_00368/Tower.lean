module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00368.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import PaperLib.RingTheory.Groebner.MinimalBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Algebraic Structure of Radical Towers

This module develops the Gröbner-basis, freeness, lifting, and algebraic field-extension theory
of `RadicalTower m`:

- Defining polynomials `Eᵢ = Δᵢ^{eᵢ} - gᵢ` form a reduced monic Gröbner basis for `towerLex m`
  (`isGroebnerBasis_E`, `isReducedGroebnerBasis_E`), with standard monomials
  `{c | ∀ i, c (.delta i) < eᵢ}` (`standardMonomials_ideal_eq`).
- Via `splitPolyEquiv m : ℂ[t, Δ] ≃ₐ[ℂ] (ℂ[t])[Δ]` and `deltaLex m`, `splitIdeal` has a monic
  Gröbner basis over `ℂ[t]` (`isGroebnerBasis_splitE`), making the quotient free over `ℂ[t]`
  (`splitQuotientBasis`), giving `T.ideal ∩ ℂ[t] = 0` (`ideal_comap_liftTPoly_eq_bot`),
  non-zero-divisibility of nonzero `ℂ[t]` modulo `T.ideal` (`mem_ideal_of_liftTPoly_mul_mem`),
  and `𝔭 ∩ ℂ[t] = 0` for every minimal prime `𝔭` of `T.ideal`
  (`comap_liftTPoly_eq_bot_of_mem_minimalPrimes`).
- Every element of `ℂ(t)(δ)` inside a field extension `L / ℂ(t)` satisfying the tower equations
  lies in `ℂ(t)[δ]` (`mem_algebraAdjoin_of_mem_intermediateField`, Remark `rem:estructura`).
- Monicity of `Eᵢ` lifts any point of `V(I(AP) ∩ ℂ[t, x])` to `AP`
  (`exists_lift_AP_of_mem_comap_t_x`).

## Main declarations

* `Papers.«arxiv-2303.00368».RadicalTower.isGroebnerBasis_E`,
  `Papers.«arxiv-2303.00368».RadicalTower.isReducedGroebnerBasis_E`,
  `Papers.«arxiv-2303.00368».RadicalTower.standardMonomials_ideal_eq`.
* `Papers.«arxiv-2303.00368».RadicalTower.splitPolyEquiv`,
  `Papers.«arxiv-2303.00368».RadicalTower.deltaLex`,
  `Papers.«arxiv-2303.00368».RadicalTower.splitQuotientEquiv`,
  `Papers.«arxiv-2303.00368».RadicalTower.splitQuotientBasis`,
  `Papers.«arxiv-2303.00368».RadicalTower.ideal_comap_liftTPoly_eq_bot`,
  `Papers.«arxiv-2303.00368».RadicalTower.comap_liftTPoly_eq_bot_of_mem_minimalPrimes`.
* `Papers.«arxiv-2303.00368».RadicalTower.isAlgebraic_of_tower`,
  `Papers.«arxiv-2303.00368».RadicalTower.mem_algebraAdjoin_of_mem_intermediateField`.
* `Papers.«arxiv-2303.00368».RadicalParam.exists_lift_AP_of_mem_comap_t_x`.

## Source correspondence

* Section 2 (`\label{sec:previos}`): Gröbner property of `E₁, …, E_m` (`isGroebnerBasis_E`),
  `\label{rem:estructura}` (`mem_algebraAdjoin_of_mem_intermediateField`).
* Section 3 (`\label{sec-suff}`): lifting `(t₀, x₀)` to `(t₀, δ, x₀) ∈ AP` via monic `Eᵢ`
  (`exists_lift_AP_of_mem_comap_t_x`).
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial
open scoped MonomialOrder

public section

namespace RadicalTower

variable {m : ℕ} (T : RadicalTower m)

/-! ### 1. Reduced Gröbner basis and standard monomials for `towerLex m` -/

/-- Every monomial in `T.g i` is strictly below `Δᵢ^{eᵢ}` under `towerLex m`. -/
theorem mem_support_g_lt_single (i : Fin m) {d : TowerVar m →₀ ℕ} (hd : d ∈ (T.g i).support) :
    d ≺[towerLex m] Finsupp.single (.delta i) (T.e i) := by
  have hd_le (j : Fin m) (hij : i ≤ j) : d (.delta j) = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (T.g_vars i j hij).le d hd)
  have hi0 : d (.delta i) = 0 := hd_le i le_rfl
  rw [towerLex_lt_iff, Finsupp.equivMapDomain_single]
  refine ⟨⟨m - 1 - i.1, by omega⟩, fun k hk ↦ ?_, ?_⟩
  · have hk1 : k.1 < m - 1 - i.1 := hk
    set jVal := m - 1 - k.1
    have hj : jVal < m := by omega
    have hij : i ≤ ⟨jVal, hj⟩ := Fin.mk_le_mk.2 (by omega)
    have hkj : (TowerVar.toFinEquiv m) (.delta ⟨jVal, hj⟩) = k := by
      rw [TowerVar.toFinEquiv_delta]
      exact Fin.ext (by dsimp only [jVal]; omega)
    have hks : (TowerVar.toFinEquiv m).symm k = .delta ⟨jVal, hj⟩ :=
      (TowerVar.toFinEquiv m).symm_apply_eq.mpr hkj.symm
    have hkne : k ≠ ⟨m - 1 - i.1, by omega⟩ := Fin.ne_of_val_ne (by omega)
    simp [Finsupp.equivMapDomain_apply, hks, hd_le ⟨jVal, hj⟩ hij, hkne]
  · have hks : (TowerVar.toFinEquiv m).symm ⟨m - 1 - i.1, by omega⟩ = .delta i :=
      (TowerVar.toFinEquiv m).symm_apply_eq.mpr (TowerVar.toFinEquiv_delta m i).symm
    simpa [Finsupp.equivMapDomain_apply, hks, hi0] using T.e_pos i

theorem degree_g_lt_single (i : Fin m) :
    (towerLex m).degree (T.g i) ≺[towerLex m] Finsupp.single (.delta i) (T.e i) :=
  T.mem_support_g_lt_single i ((towerLex m).degree_mem_support (T.g_ne_zero i))

@[simp]
theorem degree_E (i : Fin m) :
    (towerLex m).degree (T.E i) = Finsupp.single (.delta i) (T.e i) := by
  have h1 : (towerLex m).degree (X (.delta i) ^ T.e i : MvPolynomial (TowerVar m) ℂ) =
      Finsupp.single (.delta i) (T.e i) := by
    rw [(towerLex m).degree_pow, (towerLex m).degree_X, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hlt : (towerLex m).degree (-T.g i) ≺[towerLex m]
      (towerLex m).degree (X (.delta i) ^ T.e i : MvPolynomial (TowerVar m) ℂ) := by
    rw [MonomialOrder.degree_neg, h1]
    exact T.degree_g_lt_single i
  rw [E_def, sub_eq_add_neg, (towerLex m).degree_add_of_lt hlt, h1]

theorem E_ne_zero (i : Fin m) : T.E i ≠ 0 := by
  intro h0
  have hd := congrArg (fun p ↦ ((towerLex m).degree p) (.delta i)) h0
  rw [T.degree_E i, Finsupp.single_eq_same, MonomialOrder.degree_zero, Finsupp.zero_apply] at hd
  exact (T.e_pos i).ne' hd

theorem monic_E (i : Fin m) : (towerLex m).Monic (T.E i) := by
  have h1 : (towerLex m).degree (X (.delta i) ^ T.e i : MvPolynomial (TowerVar m) ℂ) =
      Finsupp.single (.delta i) (T.e i) := by
    rw [(towerLex m).degree_pow, (towerLex m).degree_X, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hlt : (towerLex m).degree (-T.g i) ≺[towerLex m]
      (towerLex m).degree (X (.delta i) ^ T.e i : MvPolynomial (TowerVar m) ℂ) := by
    rw [MonomialOrder.degree_neg, h1]
    exact T.degree_g_lt_single i
  rw [E_def, sub_eq_add_neg]
  exact ((towerLex m).monic_X.pow).add_of_lt hlt

@[simp]
theorem leadingCoeff_E (i : Fin m) : (towerLex m).leadingCoeff (T.E i) = 1 :=
  T.monic_E i

/-- `{E₀, …, E_{m-1}}` is a Gröbner basis of `T.ideal` for `towerLex m` by Buchberger's first
criterion (`MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support`). -/
theorem isGroebnerBasis_E :
    (towerLex m).IsGroebnerBasis (Set.range T.E) T.ideal := by
  refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support ?_ ?_
  · rintro _ ⟨i, rfl⟩ _
    rw [T.leadingCoeff_E i]
    exact isUnit_one
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg T.E h)
    rw [T.degree_E i, T.degree_E j, Finsupp.support_single _ (T.e_pos i).ne',
      Finsupp.support_single _ (T.e_pos j).ne', Finset.disjoint_singleton]
    exact fun h ↦ hij (TowerVar.delta.inj h)

/-- `{E₀, …, E_{m-1}}` is the reduced monic Gröbner basis of `T.ideal` for `towerLex m`. -/
theorem isReducedGroebnerBasis_E :
    (towerLex m).IsReducedGroebnerBasis (Set.range T.E) T.ideal := by
  refine ⟨T.isGroebnerBasis_E, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact T.E_ne_zero i
  · rintro _ ⟨i, rfl⟩; exact T.monic_E i
  · rintro _ ⟨i, rfl⟩ c hc _ ⟨j, rfl⟩ hji hle
    have hij : j ≠ i := fun h ↦ hji (congrArg T.E h)
    rw [T.degree_E j] at hle
    have hcle : T.e j ≤ c (.delta j) := by
      simpa using hle (.delta j)
    rw [E_def, sub_eq_add_neg] at hc
    rcases Finset.mem_union.mp (support_add hc) with hcX | hcG
    · rw [X_pow_eq_monomial, support_monomial, ite_eq_right one_ne_zero,
        Finset.mem_singleton] at hcX
      subst hcX
      have h0 : (Finsupp.single (.delta i) (T.e i) : TowerVar m →₀ ℕ) (.delta j) = 0 :=
        Finsupp.single_eq_of_ne fun h ↦ hij (TowerVar.delta.inj h)
      rw [h0] at hcle
      exact (T.e_pos j).not_ge hcle
    · rw [support_neg] at hcG
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hdeg := T.g_deg_lt i j hlt
        have hcdeg : c (.delta j) < T.e j :=
          (degreeOf_lt_iff (T.e_pos j)).mp hdeg c hcG
        exact absurd hcle hcdeg.not_ge
      · have hdeg := T.g_vars i j hgt.le
        have h0 : c (.delta j) = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp hdeg.le) c hcG)
        rw [h0] at hcle
        exact (T.e_pos j).not_ge hcle

/-- The standard monomials of `T.ideal` under `towerLex m` are precisely the exponents with
`c (.delta i) < T.e i` for all `i : Fin m`. -/
@[simp]
theorem standardMonomials_ideal_eq :
    (towerLex m).standardMonomials T.ideal =
      {c : TowerVar m →₀ ℕ | ∀ i : Fin m, c (.delta i) < T.e i} := by
  ext c
  rw [T.isGroebnerBasis_E.mem_standardMonomials_iff]
  constructor
  · intro hc i
    by_contra! hle
    refine hc (T.E i) ⟨i, rfl⟩ (T.E_ne_zero i) ?_
    rw [T.degree_E i]
    intro v
    by_cases hv : v = .delta i
    · subst hv; simpa using hle
    · simp [hv]
  · rintro hc _ ⟨i, rfl⟩ _ hle
    rw [T.degree_E i] at hle
    exact (hc i).not_ge (by simpa using hle (.delta i))

theorem mem_restrictSupport_standardMonomials_iff {r : MvPolynomial (TowerVar m) ℂ} :
    r ∈ MvPolynomial.restrictSupport ℂ ((towerLex m).standardMonomials T.ideal) ↔
      ∀ i : Fin m, r.degreeOf (.delta i) < T.e i := by
  rw [MvPolynomial.mem_restrictSupport_iff, standardMonomials_ideal_eq]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro h i
    exact (degreeOf_lt_iff (T.e_pos i)).mpr fun c hc ↦ h c hc i
  · intro h c hc i
    exact (degreeOf_lt_iff (T.e_pos i)).mp (h i) c hc

theorem mem_range_liftTPoly_iff {f : MvPolynomial (TowerVar m) ℂ} :
    f ∈ Set.range (liftTPoly m) ↔ ∀ i : Fin m, f.degreeOf (.delta i) = 0 := by
  refine ⟨?_, fun hf ↦ ⟨toTPoly m f, ?_⟩⟩
  · rintro ⟨p, rfl⟩ i
    exact degreeOf_delta_liftTPoly m i p
  · conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdi : ∀ i : Fin m, d (.delta i) = 0 := fun i ↦
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (hf i).le d hd)
    have hdeq : d = Finsupp.single (.t : TowerVar m) (d .t) := by
      ext v
      cases v with
      | t => simp
      | delta i => simp [hdi i]
    rw [hdeq, ← C_mul_X_pow_eq_monomial]
    simp [map_mul, map_pow]

/-! ### 2. Splitting `ℂ[t, Δ]` over `ℂ[t]`, freeness, and minimal primes -/

/-- Bijection `Option (Fin m) ≃ TowerVar m` identifying `none` with `t` and `some i` with `Δᵢ`. -/
@[expose]
def optionFinEquivTowerVar (m : ℕ) : Option (Fin m) ≃ TowerVar m where
  toFun o := Option.elim o .t .delta
  invFun
    | .t => none
    | .delta i => some i
  left_inv o := by cases o <;> rfl
  right_inv v := by cases v <;> rfl

@[simp]
theorem optionFinEquivTowerVar_none (m : ℕ) :
    optionFinEquivTowerVar m none = .t := rfl

@[simp]
theorem optionFinEquivTowerVar_some (m : ℕ) (i : Fin m) :
    optionFinEquivTowerVar m (some i) = .delta i := rfl

@[simp]
theorem optionFinEquivTowerVar_symm_t (m : ℕ) :
    (optionFinEquivTowerVar m).symm .t = none := rfl

@[simp]
theorem optionFinEquivTowerVar_symm_delta (m : ℕ) (i : Fin m) :
    (optionFinEquivTowerVar m).symm (.delta i) = some i := rfl

/-- Canonical `ℂ`-algebra isomorphism `ℂ[t, Δ] ≃ₐ[ℂ] (ℂ[t])[Δ]`. -/
noncomputable def splitPolyEquiv (m : ℕ) :
    MvPolynomial (TowerVar m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) (Polynomial ℂ) :=
  (renameEquiv ℂ (optionFinEquivTowerVar m).symm).trans (optionEquivRight ℂ (Fin m))

@[simp]
theorem splitPolyEquiv_C (m : ℕ) (c : ℂ) :
    splitPolyEquiv m (C c) = C (Polynomial.C c) := by
  simp [splitPolyEquiv]

@[simp]
theorem splitPolyEquiv_X_t (m : ℕ) :
    splitPolyEquiv m (X (.t : TowerVar m)) = C Polynomial.X := by
  simp [splitPolyEquiv]

@[simp]
theorem splitPolyEquiv_X_delta (m : ℕ) (i : Fin m) :
    splitPolyEquiv m (X (.delta i : TowerVar m)) = X i := by
  simp [splitPolyEquiv]

@[simp]
theorem splitPolyEquiv_liftTPoly (m : ℕ) (p : Polynomial ℂ) :
    splitPolyEquiv m (liftTPoly m p) = C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftTPoly_C, liftTPoly_X,
      map_mul, map_pow, splitPolyEquiv_C, splitPolyEquiv_X_t, ← map_pow, ← map_mul]

@[simp]
theorem splitPolyEquiv_symm_C (m : ℕ) (p : Polynomial ℂ) :
    (splitPolyEquiv m).symm (C p) = liftTPoly m p :=
  (splitPolyEquiv m).injective (by simp)

@[simp]
theorem splitPolyEquiv_symm_X (m : ℕ) (i : Fin m) :
    (splitPolyEquiv m).symm (X i) = X (.delta i : TowerVar m) :=
  (splitPolyEquiv m).injective (by simp)

private noncomputable def expandExp (m : ℕ) (d : Fin m →₀ ℕ) (k : ℕ) : TowerVar m →₀ ℕ :=
  Finsupp.single .t k + d.mapDomain .delta

private lemma expandExp_t (m : ℕ) (d : Fin m →₀ ℕ) (k : ℕ) :
    expandExp m d k .t = k := by
  simp [expandExp, Finsupp.mapDomain_of_notMem_range]

private lemma expandExp_delta (m : ℕ) (d : Fin m →₀ ℕ) (k : ℕ) (i : Fin m) :
    expandExp m d k (.delta i) = d i := by
  rw [expandExp, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add,
    Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ TowerVar.delta.inj h)]

private lemma eq_expandExp_self (m : ℕ) (c : TowerVar m →₀ ℕ) :
    c = expandExp m (c.comapDomain .delta fun _ _ _ _ h ↦ TowerVar.delta.inj h) (c .t) := by
  ext v
  cases v with
  | t => rw [expandExp_t]
  | delta i => rw [expandExp_delta]; rfl

private lemma coeff_coeff_splitPolyEquiv (m : ℕ) (d : Fin m →₀ ℕ) (k : ℕ)
    (f : MvPolynomial (TowerVar m) ℂ) :
    ((splitPolyEquiv m f).coeff d).coeff k = f.coeff (expandExp m d k) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [hp, hq]
  | monomial c a =>
    have hsplit : splitPolyEquiv m (monomial c a) =
        monomial (c.comapDomain .delta fun _ _ _ _ h ↦ TowerVar.delta.inj h)
          (Polynomial.monomial (c .t) a) := by
      nth_rw 1 [eq_expandExp_self m c]
      rw [expandExp, ← one_mul a, ← monomial_mul_monomial]
      have h1 : (monomial (Finsupp.single (.t : TowerVar m) (c .t)) (1 : ℂ)) =
          X (.t : TowerVar m) ^ (c .t) := by
        simp [X_pow_eq_monomial]
      have h2 : (monomial ((c.comapDomain .delta fun _ _ _ _ h ↦ TowerVar.delta.inj h).mapDomain
          .delta) a : MvPolynomial (TowerVar m) ℂ) =
          C a * (c.comapDomain .delta fun _ _ _ _ h ↦ TowerVar.delta.inj h).prod
            fun j n ↦ X (.delta j) ^ n := by
        rw [monomial_eq,
          Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      rw [h1, h2, map_mul, map_mul, map_pow, splitPolyEquiv_X_t, splitPolyEquiv_C,
        map_finsuppProd]
      simp only [map_pow, splitPolyEquiv_X_delta]
      rw [one_mul, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq, map_mul, map_pow]
      ring
    rw [hsplit, coeff_monomial]
    by_cases hcd : c.comapDomain .delta (fun _ _ _ _ h ↦ TowerVar.delta.inj h) = d
    · simp only [hcd, ↓reduceIte, Polynomial.coeff_monomial, coeff_monomial]
      by_cases hkt : c .t = k <;> by_cases hce : c = expandExp m d k
      · simp [hce, expandExp_t]
      · exfalso; apply hce
        rw [eq_expandExp_self m c, hcd, hkt]
      · exfalso; apply hkt
        rw [hce, expandExp_t]
      · simp [hkt, hce]
    · simp only [hcd, ↓reduceIte, Polynomial.coeff_zero, coeff_monomial]
      rw [ite_eq_right]
      intro hce
      apply hcd
      ext i
      change c (.delta i) = d i
      rw [hce, expandExp_delta]

theorem degreeOf_splitPolyEquiv (m : ℕ) (f : MvPolynomial (TowerVar m) ℂ) (i : Fin m) :
    (splitPolyEquiv m f).degreeOf i = f.degreeOf (.delta i) := by
  classical
  refine le_antisymm (degreeOf_le_iff.2 fun d hd ↦ ?_) (degreeOf_le_iff.2 fun c hc ↦ ?_)
  · rw [mem_support_iff] at hd
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hd
    rw [Polynomial.mem_support_iff, coeff_coeff_splitPolyEquiv] at hk
    simpa [expandExp_delta] using le_degreeOf_of_mem_support (.delta i) (mem_support_iff.2 hk)
  · set d := c.comapDomain .delta fun _ _ _ _ h ↦ TowerVar.delta.inj h
    have hd : (splitPolyEquiv m f).coeff d ≠ 0 := by
      intro h0
      have hk := congrArg (fun p : Polynomial ℂ ↦ p.coeff (c .t)) h0
      rw [Polynomial.coeff_zero, coeff_coeff_splitPolyEquiv, ← eq_expandExp_self m c] at hk
      exact mem_support_iff.1 hc hk
    exact le_degreeOf_of_mem_support i (mem_support_iff.2 hd)

/-- Elimination lexicographical monomial order `Δ_{m-1} > … > Δ₀` on `(ℂ[t])[Δ]`. -/
noncomputable def deltaLex (m : ℕ) : MonomialOrder (Fin m) where
  syn := Lex (Fin m →₀ ℕ)
  toSyn := (Finsupp.domCongr (Fin.revPerm : Fin m ≃ Fin m)).trans
    { toEquiv := toLex, map_add' := toLex_add }
  toSyn_monotone a b hab := by
    change toLex (a.equivMapDomain Fin.revPerm) ≤ toLex (b.equivMapDomain Fin.revPerm)
    exact Finsupp.toLex_monotone fun k ↦ by
      simpa [Finsupp.equivMapDomain_apply] using hab _

theorem deltaLex_lt_iff {m : ℕ} {a b : Fin m →₀ ℕ} :
    a ≺[deltaLex m] b ↔
      toLex (a.equivMapDomain Fin.revPerm) < toLex (b.equivMapDomain Fin.revPerm) :=
  Iff.rfl

/-- `Eᵢ` viewed in `(ℂ[t])[Δ]`. -/
noncomputable def splitE (i : Fin m) : MvPolynomial (Fin m) (Polynomial ℂ) :=
  splitPolyEquiv m (T.E i)

theorem splitE_def (i : Fin m) : T.splitE i = splitPolyEquiv m (T.E i) := by rfl

/-- `T.ideal` transported along `splitPolyEquiv m` to `(ℂ[t])[Δ]`. -/
noncomputable def splitIdeal : Ideal (MvPolynomial (Fin m) (Polynomial ℂ)) :=
  T.ideal.map (splitPolyEquiv m).toRingHom

theorem splitIdeal_def : T.splitIdeal = T.ideal.map (splitPolyEquiv m).toRingHom := by rfl

theorem splitIdeal_eq_span : T.splitIdeal = Ideal.span (Set.range T.splitE) := by
  rw [splitIdeal, ideal_def, Ideal.map_span, ← Set.range_comp]
  rfl

theorem degree_splitG_lt_single (i : Fin m) {d : Fin m →₀ ℕ}
    (hd : d ∈ (splitPolyEquiv m (T.g i)).support) :
    d ≺[deltaLex m] Finsupp.single i (T.e i) := by
  have hd_le (j : Fin m) (hij : i ≤ j) : d j = 0 := by
    have hdeg : (splitPolyEquiv m (T.g i)).degreeOf j = 0 := by
      rw [degreeOf_splitPolyEquiv]
      exact T.g_vars i j hij
    exact Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp hdeg.le) d hd)
  rw [deltaLex_lt_iff, Finsupp.equivMapDomain_single]
  refine ⟨Fin.revPerm i, fun k hk ↦ ?_, ?_⟩
  · have hij : i ≤ Fin.rev k := by
      have hk1 : k.1 < (Fin.rev i).1 := hk
      rw [Fin.val_rev] at hk1
      exact Fin.mk_le_mk.2 (by omega)
    have hne : Fin.revPerm i ≠ k := (Fin.ne_of_lt hk).symm
    have hrev : Fin.revPerm.symm k = Fin.rev k := rfl
    simp only [ofLex_toLex, Finsupp.equivMapDomain_apply, Finsupp.single_apply, hrev, hd_le _ hij]
    rw [ite_eq_right hne]
  · simp [Finsupp.equivMapDomain_apply, hd_le i le_rfl, T.e_pos i]

@[simp]
theorem degree_splitE (i : Fin m) :
    (deltaLex m).degree (T.splitE i) = Finsupp.single i (T.e i) := by
  have hg_ne : splitPolyEquiv m (T.g i) ≠ 0 :=
    mt (map_eq_zero_iff _ (splitPolyEquiv m).injective).mp (T.g_ne_zero i)
  have hlt : (deltaLex m).degree (-(splitPolyEquiv m (T.g i))) ≺[deltaLex m]
      (deltaLex m).degree (X i ^ T.e i : MvPolynomial (Fin m) (Polynomial ℂ)) := by
    rw [MonomialOrder.degree_neg, (deltaLex m).degree_pow, (deltaLex m).degree_X,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    exact T.degree_splitG_lt_single i ((deltaLex m).degree_mem_support hg_ne)
  have hsplit : T.splitE i = X i ^ T.e i - splitPolyEquiv m (T.g i) := by
    rw [splitE, E_def, map_sub, map_pow, splitPolyEquiv_X_delta]
  rw [hsplit, sub_eq_add_neg, (deltaLex m).degree_add_of_lt hlt,
    (deltaLex m).degree_pow, (deltaLex m).degree_X, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem monic_splitE (i : Fin m) : (deltaLex m).Monic (T.splitE i) := by
  have hg_ne : splitPolyEquiv m (T.g i) ≠ 0 :=
    mt (map_eq_zero_iff _ (splitPolyEquiv m).injective).mp (T.g_ne_zero i)
  have hlt : (deltaLex m).degree (-(splitPolyEquiv m (T.g i))) ≺[deltaLex m]
      (deltaLex m).degree (X i ^ T.e i : MvPolynomial (Fin m) (Polynomial ℂ)) := by
    rw [MonomialOrder.degree_neg, (deltaLex m).degree_pow, (deltaLex m).degree_X,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    exact T.degree_splitG_lt_single i ((deltaLex m).degree_mem_support hg_ne)
  have hsplit : T.splitE i = X i ^ T.e i - splitPolyEquiv m (T.g i) := by
    rw [splitE, E_def, map_sub, map_pow, splitPolyEquiv_X_delta]
  rw [hsplit, sub_eq_add_neg]
  exact ((deltaLex m).monic_X.pow).add_of_lt hlt

@[simp]
theorem leadingCoeff_splitE (i : Fin m) : (deltaLex m).leadingCoeff (T.splitE i) = 1 :=
  T.monic_splitE i

/-- `{splitE 0, …, splitE (m-1)}` is a monic Gröbner basis of `T.splitIdeal` over `ℂ[t]`. -/
theorem isGroebnerBasis_splitE :
    (deltaLex m).IsGroebnerBasis (Set.range T.splitE) T.splitIdeal := by
  rw [splitIdeal_eq_span]
  refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support ?_ ?_
  · rintro _ ⟨i, rfl⟩ _
    rw [T.leadingCoeff_splitE i]
    exact isUnit_one
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (congrArg T.splitE h)
    rw [T.degree_splitE i, T.degree_splitE j, Finsupp.support_single _ (T.e_pos i).ne',
      Finsupp.support_single _ (T.e_pos j).ne', Finset.disjoint_singleton]
    exact hij

/-- Standard monomials of `T.splitIdeal` over `ℂ[t]`: exponents `d` with `d i < T.e i`. -/
@[simp]
theorem standardMonomials_splitIdeal_eq :
    (deltaLex m).standardMonomials T.splitIdeal =
      {d : Fin m →₀ ℕ | ∀ i : Fin m, d i < T.e i} := by
  ext d
  rw [T.isGroebnerBasis_splitE.mem_standardMonomials_iff]
  constructor
  · intro hd i
    by_contra! hle
    refine hd (T.splitE i) ⟨i, rfl⟩ (T.monic_splitE i |>.ne_zero) ?_
    rw [T.degree_splitE i]
    intro k
    by_cases hk : k = i
    · subst hk; simpa using hle
    · simp [hk]
  · rintro hd _ ⟨i, rfl⟩ _ hle
    rw [T.degree_splitE i] at hle
    exact (hd i).not_ge (by simpa using hle i)

/-- Ring isomorphism between `ℂ[t, Δ] / T.ideal` and `(ℂ[t])[Δ] / T.splitIdeal`. -/
noncomputable def splitQuotientEquiv :
    (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal) ≃+*
      (MvPolynomial (Fin m) (Polynomial ℂ) ⧸ T.splitIdeal) :=
  Ideal.quotientEquiv T.ideal T.splitIdeal (splitPolyEquiv m).toRingEquiv rfl

@[simp]
theorem splitQuotientEquiv_mk (f : MvPolynomial (TowerVar m) ℂ) :
    T.splitQuotientEquiv (Ideal.Quotient.mk T.ideal f) =
      Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv m f) := by rfl

/-- Standard monomial `ℂ[t]`-basis of `(ℂ[t])[Δ] ⧸ T.splitIdeal`. -/
noncomputable def splitQuotientBasis :
    Module.Basis ((deltaLex m).standardMonomials T.splitIdeal) (Polynomial ℂ)
      (MvPolynomial (Fin m) (Polynomial ℂ) ⧸ T.splitIdeal) :=
  T.isGroebnerBasis_splitE.basisQuotient <| by
    rintro _ ⟨i, rfl⟩ _
    rw [T.leadingCoeff_splitE i]
    exact isUnit_one

theorem ideal_comap_liftTPoly_eq_bot :
    T.ideal.comap (liftTPoly m).toRingHom = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
  have hmem : (C p : MvPolynomial (Fin m) (Polynomial ℂ)) ∈ T.splitIdeal := by
    rw [← splitPolyEquiv_liftTPoly m p]
    exact Ideal.mem_map_of_mem _ hp
  have hsupp : (C p : MvPolynomial (Fin m) (Polynomial ℂ)) ∈
      MvPolynomial.restrictSupport (Polynomial ℂ)
        ((deltaLex m).standardMonomials T.splitIdeal) := by
    rw [MvPolynomial.mem_restrictSupport_iff, T.standardMonomials_splitIdeal_eq]
    intro d hd
    have hd0 : d = 0 := by
      rw [Finset.mem_coe, mem_support_iff, coeff_C] at hd
      by_contra hne
      simp [Ne.symm hne] at hd
    subst hd0
    intro i
    simpa using T.e_pos i
  have h0 : (C p : MvPolynomial (Fin m) (Polynomial ℂ)) = 0 :=
    Submodule.disjoint_def.1
      (MonomialOrder.disjoint_restrictSupport_standardMonomials (deltaLex m) T.splitIdeal)
      _ hsupp hmem
  exact C_eq_zero.mp h0

theorem quotient_mk_liftTPoly_injective :
    Function.Injective ((Ideal.Quotient.mk T.ideal).comp (liftTPoly m).toRingHom) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Ideal.Quotient.eq_zero_iff_mem] at hp
  have hmem : p ∈ T.ideal.comap (liftTPoly m).toRingHom := hp
  rwa [T.ideal_comap_liftTPoly_eq_bot, Ideal.mem_bot] at hmem

/-- Every nonzero `p ∈ ℂ[t]` is a non-zero-divisor modulo `T.ideal`. -/
theorem mem_ideal_of_liftTPoly_mul_mem {p : Polynomial ℂ} (hp : p ≠ 0)
    {f : MvPolynomial (TowerVar m) ℂ} (hf : liftTPoly m p * f ∈ T.ideal) :
    f ∈ T.ideal := by
  have hmem : C p * splitPolyEquiv m f ∈ T.splitIdeal := by
    rw [← splitPolyEquiv_liftTPoly m p, ← map_mul]
    exact Ideal.mem_map_of_mem _ hf
  have hsmul : p • Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv m f) = 0 := by
    change Ideal.Quotient.mk T.splitIdeal (p • splitPolyEquiv m f) = 0
    rw [← MvPolynomial.C_mul', Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have hzero : Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv m f) = 0 := by
    apply T.splitQuotientBasis.repr.injective
    refine Finsupp.ext fun c ↦ ?_
    have hc := congrArg (fun x ↦ T.splitQuotientBasis.repr x c) hsmul
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_zero,
      Finsupp.zero_apply] at hc
    simpa using (mul_eq_zero.mp hc).resolve_left hp
  rw [Ideal.Quotient.eq_zero_iff_mem] at hzero
  obtain ⟨y, hy, hyf⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (splitPolyEquiv m).surjective).1 hzero
  exact (splitPolyEquiv m).injective hyf ▸ hy

/-- Every minimal prime of `T.ideal` contracts to `⊥` in `ℂ[t]`. -/
theorem comap_liftTPoly_eq_bot_of_mem_minimalPrimes
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes) :
    𝔭.comap (liftTPoly m).toRingHom = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
  by_contra hp0
  obtain ⟨y, hyI, hpy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes h𝔭 hp
  exact hyI (T.mem_ideal_of_liftTPoly_mul_mem hp0 hpy)

/-! ### 3. Algebraic elements and field vs polynomial subalgebra (`rem:estructura`) -/

/-- Ring evaluation `ℂ[t, Δ] →+* L` into a `ℂ(t)`-extension `L` sending `t ↦ RatFunc.X` and
`Δᵢ ↦ δᵢ`. -/
noncomputable def evalTowerRatFunc (L : Type*) [Field L] [Algebra (RatFunc ℂ) L]
    (δ : Fin m → L) : MvPolynomial (TowerVar m) ℂ →+* L :=
  eval₂Hom ((algebraMap (RatFunc ℂ) L).comp (RatFunc.C : ℂ →+* RatFunc ℂ))
    (TowerVar.elim (algebraMap (RatFunc ℂ) L RatFunc.X) δ)

@[simp]
theorem evalTowerRatFunc_C (L : Type*) [Field L] [Algebra (RatFunc ℂ) L]
    (δ : Fin m → L) (c : ℂ) :
    evalTowerRatFunc L δ (C c) = algebraMap (RatFunc ℂ) L (RatFunc.C c) := by
  simp [evalTowerRatFunc]

@[simp]
theorem evalTowerRatFunc_X_t (L : Type*) [Field L] [Algebra (RatFunc ℂ) L] (δ : Fin m → L) :
    evalTowerRatFunc L δ (X (.t : TowerVar m)) = algebraMap (RatFunc ℂ) L RatFunc.X := by
  simp [evalTowerRatFunc]

@[simp]
theorem evalTowerRatFunc_X_delta (L : Type*) [Field L] [Algebra (RatFunc ℂ) L]
    (δ : Fin m → L) (i : Fin m) :
    evalTowerRatFunc L δ (X (.delta i : TowerVar m)) = δ i := by
  simp [evalTowerRatFunc]

private lemma isAlgebraic_of_tower_aux (L : Type*) [Field L] [Algebra (RatFunc ℂ) L]
    {δ : Fin m → L} (hδ : ∀ i : Fin m, evalTowerRatFunc L δ (T.E i) = 0) :
    ∀ n : ℕ, ∀ i : Fin m, i.1 < n → IsAlgebraic (RatFunc ℂ) (δ i)
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    let S : Set L := {x | ∃ j : Fin m, j < i ∧ x = δ j}
    let A : Subalgebra (RatFunc ℂ) L := Algebra.adjoin (RatFunc ℂ) S
    have hS_int : ∀ x ∈ S, IsIntegral (RatFunc ℂ) x := by
      rintro x ⟨j, hji, rfl⟩
      exact isAlgebraic_iff_isIntegral.1
        (isAlgebraic_of_tower_aux L hδ n j (Nat.lt_of_lt_of_le hji (Nat.lt_succ_iff.1 hi)))
    have hIntA : Algebra.IsIntegral (RatFunc ℂ) A := Algebra.IsIntegral.adjoin hS_int
    have hg_mem : evalTowerRatFunc L δ (T.g i) ∈ A := by
      rw [(T.g i).as_sum, map_sum]
      refine sum_mem fun d hd ↦ ?_
      rw [evalTowerRatFunc, coe_eval₂Hom, eval₂_monomial, RingHom.comp_apply]
      refine mul_mem (Subalgebra.algebraMap_mem A (RatFunc.C ((T.g i).coeff d))) ?_
      refine prod_mem fun v hv ↦ pow_mem ?_ _
      cases v with
      | t => exact Subalgebra.algebraMap_mem A RatFunc.X
      | delta j =>
        have hij : ¬ i ≤ j := by
          intro hle
          have h0 := Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp (T.g_vars i j hle).le) d hd)
          exact (Finsupp.mem_support_iff.mp hv) h0
        exact Algebra.subset_adjoin ⟨j, lt_of_not_ge hij, rfl⟩
    let gA : A := ⟨evalTowerRatFunc L δ (T.g i), hg_mem⟩
    have hpow : δ i ^ T.e i = (gA : L) := by
      have h0 := hδ i
      rw [E_def, map_sub, map_pow, evalTowerRatFunc_X_delta] at h0
      exact sub_eq_zero.mp h0
    have hint_step : IsIntegral A (δ i) := by
      refine ⟨Polynomial.X ^ T.e i - Polynomial.C gA,
        Polynomial.monic_X_pow_sub_C gA (T.e_pos i).ne', ?_⟩
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, gA, hpow]
    exact isAlgebraic_iff_isIntegral.2 (isIntegral_trans (δ i) hint_step)

/-- Each radical generator `δᵢ` of a solution of `T.E` over `ℂ(t)` is algebraic over `ℂ(t)`. -/
theorem isAlgebraic_of_tower (L : Type*) [Field L] [Algebra (RatFunc ℂ) L]
    {δ : Fin m → L} (hδ : ∀ i : Fin m, evalTowerRatFunc L δ (T.E i) = 0) (i : Fin m) :
    IsAlgebraic (RatFunc ℂ) (δ i) :=
  T.isAlgebraic_of_tower_aux L hδ m i i.2

/-- Remark `\label{rem:estructura}`: every rational function in `ℂ(t)(δ)` equals a polynomial in
`ℂ(t)[δ]`, unconditionally (for every solution of `T.E` in any field extension `L / ℂ(t)`). -/
theorem mem_algebraAdjoin_of_mem_intermediateField {L : Type*} [Field L]
    [Algebra (RatFunc ℂ) L] {δ : Fin m → L}
    (hδ : ∀ i : Fin m, evalTowerRatFunc L δ (T.E i) = 0) {x : L}
    (hx : x ∈ IntermediateField.adjoin (RatFunc ℂ) (Set.range δ)) :
    x ∈ Algebra.adjoin (RatFunc ℂ) (Set.range δ) := by
  have hS : ∀ y ∈ Set.range δ, IsAlgebraic (RatFunc ℂ) y := by
    rintro _ ⟨i, rfl⟩
    exact T.isAlgebraic_of_tower L hδ i
  have hsub := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hS
  rwa [← hsub]

/-- Every element of `ℂ(t)(δ)` is the evaluation at `δ` of some multivariate polynomial in
`(ℂ[t] / ⟨⟩) = ℂ(t)[Δ]`. -/
theorem exists_mvPolynomial_aeval_eq_of_mem_intermediateField {L : Type*} [Field L]
    [Algebra (RatFunc ℂ) L] {δ : Fin m → L}
    (hδ : ∀ i : Fin m, evalTowerRatFunc L δ (T.E i) = 0) {x : L}
    (hx : x ∈ IntermediateField.adjoin (RatFunc ℂ) (Set.range δ)) :
    ∃ Q : MvPolynomial (Fin m) (RatFunc ℂ), aeval δ Q = x := by
  have hxA := T.mem_algebraAdjoin_of_mem_intermediateField hδ hx
  have hrange : Algebra.adjoin (RatFunc ℂ) (Set.range δ) =
      (aeval (R := RatFunc ℂ) δ).range := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, aeval_X δ i⟩
    · rintro _ ⟨Q, rfl⟩
      change aeval (R := RatFunc ℂ) δ Q ∈ Algebra.adjoin (RatFunc ℂ) (Set.range δ)
      induction Q using MvPolynomial.induction_on with
      | C r =>
        rw [aeval_C]
        exact Subalgebra.algebraMap_mem (Algebra.adjoin (RatFunc ℂ) (Set.range δ)) r
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, aeval_X]
        exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  rw [hrange, AlgHom.mem_range] at hxA
  exact hxA

/-! ### 4. Lifting `V(I(AP) ∩ ℂ[t, x])` to `AP` via monic `Eᵢ` -/

/-- Variable injection `(t, x) ↪ (t, Δ, x)`. -/
@[expose]
def apTXVar (m n : ℕ) : Option (Fin n) → APVar m n
  | none => Sum.inl .t
  | some j => Sum.inr j

/-- `Exists` version of the Extension Theorem for any finite base variable set `τ` and monic
step polynomial in `X none`. -/
theorem exists_mem_zeroLocus_option_of_monic {τ : Type*} [Finite τ]
    {I : Ideal (MvPolynomial (Option τ) ℂ)} {a : τ → ℂ}
    (ha : a ∈ MvPolynomial.zeroLocus ℂ (I.comap (rename Option.some)))
    {f : MvPolynomial (Option τ) ℂ} (hfI : f ∈ I)
    (hmon : (optionEquivLeft ℂ τ f).Monic) :
    ∃ a₀ : ℂ, Option.elim' a₀ a ∈ MvPolynomial.zeroLocus ℂ I := by
  classical
  let : Fintype τ := Fintype.ofFinite τ
  let e : τ ≃ Fin (Fintype.card τ) := Fintype.equivFin τ
  let e' : Option τ ≃ Option (Fin (Fintype.card τ)) := Equiv.optionCongr e
  let φ : MvPolynomial (Option τ) ℂ ≃ₐ[ℂ] MvPolynomial (Option (Fin (Fintype.card τ))) ℂ :=
    renameEquiv ℂ e'
  let I' : Ideal (MvPolynomial (Option (Fin (Fintype.card τ))) ℂ) := I.map φ.toRingHom
  let a' : Fin (Fintype.card τ) → ℂ := a ∘ e.symm
  have hren_some (g : MvPolynomial (Fin (Fintype.card τ)) ℂ) :
      φ.symm (rename Option.some g) = rename Option.some (rename e.symm g) := by
    change rename e'.symm (rename Option.some g) = _
    rw [rename_rename, rename_rename]
    rfl
  have ha' : a' ∈ MvPolynomial.zeroLocus ℂ (I'.comap (rename Option.some)) := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro g hg
    rw [Ideal.mem_comap] at hg
    change rename Option.some g ∈ I.map φ.toRingHom at hg
    rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective] at hg
    obtain ⟨h, hhI, hh⟩ := hg
    have hme : rename e.symm g ∈ I.comap (rename Option.some) := by
      rw [Ideal.mem_comap]
      change rename Option.some (rename e.symm g) ∈ I
      have hh' : φ h = rename Option.some g := hh
      have hh'' := congrArg φ.symm hh'
      rw [φ.symm_apply_apply] at hh''
      rw [← hren_some, ← hh'']
      exact hhI
    have h0 := (MvPolynomial.mem_zeroLocus_iff.1 ha) _ hme
    simpa [a', aeval_rename, Function.comp_def] using h0
  have hmap : optionEquivLeft ℂ (Fin (Fintype.card τ)) (rename e' f) =
      (optionEquivLeft ℂ τ f).map (rename e).toRingHom := by
    have hL : (Polynomial.mapRingHom (rename e).toRingHom).comp
        (optionEquivLeft ℂ τ).toRingHom =
        (optionEquivLeft ℂ (Fin (Fintype.card τ))).toRingHom.comp (rename e').toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [Polynomial.map_C]
      · rintro (_ | x) <;> simp [Polynomial.map_X, Polynomial.map_C, e']
    exact (RingHom.congr_fun hL f).symm
  have hmon' : (optionEquivLeft ℂ (Fin (Fintype.card τ)) (rename e' f)).Monic := by
    rw [hmap]
    exact hmon.map _
  have hfI' : rename e' f ∈ I' := Ideal.mem_map_of_mem φ.toRingHom hfI
  have hlead : aeval a' (optionEquivLeft ℂ (Fin (Fintype.card τ)) (rename e' f)).leadingCoeff ≠
      0 := by
    rw [hmon'.leadingCoeff, map_one]
    exact one_ne_zero
  obtain ⟨a₀, ha₀⟩ := RadicalParam.exists_mem_zeroLocus_extension ha' hfI' hlead
  refine ⟨a₀, MvPolynomial.mem_zeroLocus_iff.2 fun q hq ↦ ?_⟩
  have hq' := (MvPolynomial.mem_zeroLocus_iff.1 ha₀) _ (Ideal.mem_map_of_mem φ.toRingHom hq)
  change aeval (Option.elim' a₀ a') (rename e' q) = 0 at hq'
  rw [aeval_rename] at hq'
  have hfun : Option.elim' a₀ a' ∘ e' = Option.elim' a₀ a := by
    ext (_ | x) <;> simp [a', e']
  rwa [hfun] at hq'

end RadicalTower

namespace RadicalParam

variable {m n : ℕ} {T : RadicalTower m}

private def stageToTowerVar {k m : ℕ} (hk : k ≤ m) : TowerVar k → TowerVar m
  | .t => .t
  | .delta i => .delta ⟨i.1, i.2.trans_le hk⟩

private lemma stageToTowerVar_injective {k m : ℕ} (hk : k ≤ m) :
    Function.Injective (stageToTowerVar hk) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · cases h
  · cases h
  · simp only [stageToTowerVar, TowerVar.delta.injEq, Fin.ext_iff] at h ⊢
    exact h

private def stageToAP {k m n : ℕ} (hk : k ≤ m) : TowerVar k ⊕ Fin n → APVar m n :=
  Sum.map (stageToTowerVar hk) id

private def stepEquiv (k n : ℕ) : Option (TowerVar k ⊕ Fin n) ≃ TowerVar (k + 1) ⊕ Fin n where
  toFun
    | none => Sum.inl (.delta ⟨k, Nat.lt_succ_self k⟩)
    | some (Sum.inl .t) => Sum.inl .t
    | some (Sum.inl (.delta i)) => Sum.inl (.delta i.castSucc)
    | some (Sum.inr j) => Sum.inr j
  invFun
    | Sum.inl .t => some (Sum.inl .t)
    | Sum.inl (.delta i) =>
      if hi : i.1 < k then some (Sum.inl (.delta ⟨i.1, hi⟩)) else none
    | Sum.inr j => some (Sum.inr j)
  left_inv
    | none => by simp
    | some (Sum.inl .t) => rfl
    | some (Sum.inl (.delta i)) => by simp [i.2]
    | some (Sum.inr j) => rfl
  right_inv
    | Sum.inl .t => rfl
    | Sum.inl (.delta i) => by
      by_cases hi : i.1 < k
      · simp [hi]
      · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.1 = k by have := i.2; omega)
        simp [hik]
    | Sum.inr j => rfl

private lemma mem_range_rename_stageToTowerVar {k m : ℕ} (hk : k ≤ m)
    {f : MvPolynomial (TowerVar m) ℂ} (hf : ∀ j : Fin m, k ≤ j.1 → f.degreeOf (.delta j) = 0) :
    f ∈ Set.range (rename (R := ℂ) (stageToTowerVar hk)) := by
  classical
  let proj (d : TowerVar m →₀ ℕ) : TowerVar k →₀ ℕ :=
    d.comapDomain (stageToTowerVar hk) (stageToTowerVar_injective hk).injOn
  refine ⟨∑ d ∈ f.support, monomial (proj d) (f.coeff d), ?_⟩
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [rename_monomial]
  refine congrArg (fun e ↦ monomial e (f.coeff d)) ?_
  ext v
  cases v with
  | t =>
    change (Finsupp.mapDomain (stageToTowerVar hk) (proj d)) (stageToTowerVar hk .t) = d .t
    rw [Finsupp.mapDomain_apply_of_injective (stageToTowerVar_injective hk)]
    rfl
  | delta j =>
    by_cases hjk : j.1 < k
    · have hj : stageToTowerVar hk (.delta ⟨j.1, hjk⟩) = .delta j := rfl
      rw [← hj, Finsupp.mapDomain_apply_of_injective (stageToTowerVar_injective hk)]
      rfl
    · have h0 : d (.delta j) = 0 :=
        Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (hf j (Nat.le_of_not_lt hjk)).le d hd)
      rw [h0, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨_ | i, hi⟩
      · cases hi
      · simp only [stageToTowerVar, TowerVar.delta.injEq, Fin.ext_iff] at hi
        exact hjk (hi ▸ i.2)

private lemma exists_lift_AP_stage (P : RadicalParam T n) {t₀ : ℂ} {x₀ : Fin n → ℂ}
    (h0 : ∃ y : TowerVar 0 ⊕ Fin n → ℂ,
      y (Sum.inl .t) = t₀ ∧ (∀ j : Fin n, y (Sum.inr j) = x₀ j) ∧
      y ∈ MvPolynomial.zeroLocus ℂ
        ((MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (stageToAP (Nat.zero_le m))))) :
    ∀ k : ℕ, (hk : k ≤ m) →
      ∃ y : TowerVar k ⊕ Fin n → ℂ,
        y (Sum.inl .t) = t₀ ∧ (∀ j : Fin n, y (Sum.inr j) = x₀ j) ∧
        y ∈ MvPolynomial.zeroLocus ℂ
          ((MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (stageToAP hk)))
  | 0, _ => h0
  | k + 1, hk1 => by
    have hk : k ≤ m := Nat.le_of_succ_le hk1
    obtain ⟨xk, hxk_t, hxk_x, hxk⟩ := exists_lift_AP_stage P h0 k hk
    have hcomap : stageToAP hk1 ∘ ⇑(stepEquiv k n) ∘ Option.some = stageToAP hk := by
      ext ((_ | i) | j) <;> simp [stageToAP, stepEquiv, stageToTowerVar]
    let I_opt : Ideal (MvPolynomial (Option (TowerVar k ⊕ Fin n)) ℂ) :=
      (MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (stageToAP hk1 ∘ ⇑(stepEquiv k n)))
    have hxk_opt : xk ∈ MvPolynomial.zeroLocus ℂ (I_opt.comap (rename Option.some)) := by
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro g hg
      rw [Ideal.mem_comap] at hg
      have hg' : rename Option.some g ∈
          (MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (stageToAP hk1 ∘ ⇑(stepEquiv k n))) :=
        hg
      rw [Ideal.mem_comap] at hg'
      change rename (stageToAP hk1 ∘ ⇑(stepEquiv k n)) (rename Option.some g) ∈ _ at hg'
      rw [rename_rename, Function.comp_assoc, hcomap] at hg'
      exact (MvPolynomial.mem_zeroLocus_iff.1 hxk) _ hg'
    have hg_range : T.g ⟨k, hk1⟩ ∈ Set.range (rename (R := ℂ) (stageToTowerVar hk)) :=
      mem_range_rename_stageToTowerVar hk fun j hj ↦
        T.g_vars ⟨k, hk1⟩ j (Fin.mk_le_mk.2 hj)
    obtain ⟨gk, hgk⟩ := hg_range
    let f_opt : MvPolynomial (Option (TowerVar k ⊕ Fin n)) ℂ :=
      X none ^ T.e ⟨k, hk1⟩ - rename Option.some (rename Sum.inl gk)
    have hf_step : rename (⇑(stepEquiv k n)) f_opt =
        rename Sum.inl (X (.delta ⟨k, Nat.lt_succ_self k⟩) ^ T.e ⟨k, hk1⟩ -
          rename (stageToTowerVar (Nat.le_succ k)) gk) := by
      have hcomm1 : ⇑(stepEquiv k n) ∘ Option.some ∘ Sum.inl =
          Sum.inl ∘ stageToTowerVar (Nat.le_succ k) := by
        ext (_ | i) <;> rfl
      change rename (⇑(stepEquiv k n))
          (X none ^ T.e ⟨k, hk1⟩ - rename Option.some (rename Sum.inl gk)) = _
      rw [map_sub, map_pow, rename_X, rename_rename, rename_rename, Function.comp_assoc, hcomm1]
      conv_rhs => rw [map_sub, map_pow, rename_X, rename_rename]
      rfl
    have hf_AP : rename (stageToAP hk1 ∘ ⇑(stepEquiv k n)) f_opt ∈
        MvPolynomial.vanishingIdeal ℂ P.AP := by
      rw [← rename_rename ⇑(stepEquiv k n) (stageToAP hk1), hf_step, rename_rename]
      have hcomm2 : stageToAP (n := n) hk1 ∘ Sum.inl = Sum.inl ∘ stageToTowerVar hk1 := by
        ext (_ | i) <;> rfl
      have hcomm3 : stageToTowerVar hk1 ∘ stageToTowerVar (Nat.le_succ k) =
          stageToTowerVar hk := by
        ext (_ | i) <;> rfl
      rw [hcomm2, ← rename_rename, map_sub, map_pow, rename_X, rename_rename, hcomm3, hgk]
      change rename Sum.inl (T.E ⟨k, hk1⟩) ∈ MvPolynomial.vanishingIdeal ℂ P.AP
      rw [vanishingIdeal_AP_eq_comap, Ideal.mem_comap, rename_rename]
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro pt hpt
      rw [aeval_rename]
      exact ((P.mem_DP_iff pt).1 hpt).2.1 ⟨k, hk1⟩
    have hfI : f_opt ∈ I_opt := hf_AP
    have hmon : (optionEquivLeft ℂ (TowerVar k ⊕ Fin n) f_opt).Monic := by
      rw [map_sub, map_pow, optionEquivLeft_X_none]
      have hC : optionEquivLeft ℂ (TowerVar k ⊕ Fin n) (rename Option.some (rename Sum.inl gk)) =
          Polynomial.C (rename Sum.inl gk) := by
        change (optionEquivLeft ℂ _).toRingHom.comp (rename Option.some).toRingHom
            (rename Sum.inl gk) = Polynomial.C (rename Sum.inl gk)
        have hcomp : (optionEquivLeft ℂ (TowerVar k ⊕ Fin n)).toRingHom.comp
            (rename Option.some).toRingHom =
            Polynomial.C.comp (RingHom.id _) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [optionEquivLeft_C]
          · intro v; simp [optionEquivLeft_X_some]
        exact RingHom.congr_fun hcomp (rename Sum.inl gk)
      rw [hC]
      exact Polynomial.monic_X_pow_sub_C _ (T.e_pos ⟨k, hk1⟩).ne'
    have : Finite (TowerVar k ⊕ Fin n) := inferInstance
    obtain ⟨δk, hδk⟩ := RadicalTower.exists_mem_zeroLocus_option_of_monic hxk_opt hfI hmon
    refine ⟨Option.elim' δk xk ∘ (stepEquiv k n).symm, ?_, ?_, ?_⟩
    · simpa [stepEquiv] using hxk_t
    · intro j
      simpa [stepEquiv] using hxk_x j
    · rw [MvPolynomial.mem_zeroLocus_iff]
      intro g hg
      rw [Ideal.mem_comap] at hg
      have hg' : rename (stepEquiv k n).symm g ∈ I_opt := by
        rw [Ideal.mem_comap]
        change rename (stageToAP hk1 ∘ ⇑(stepEquiv k n)) (rename (stepEquiv k n).symm g) ∈ _
        rw [rename_rename]
        simpa [Function.comp_def] using hg
      have h0' := (MvPolynomial.mem_zeroLocus_iff.1 hδk) _ hg'
      simpa [aeval_rename, Function.comp_def] using h0'

/-- Lifting from `V(I(AP) ∩ ℂ[t, x])` to `AP` (Section `\label{sec-suff}`): because each
`Eᵢ = Δᵢ^{eᵢ} - gᵢ` is monic in `Δᵢ` and vanishes on `AP`, every `(t₀, x₀) ∈ V(I(AP) ∩ ℂ[t, x])`
lifts to some `(t₀, δ, x₀) ∈ AP`. -/
theorem exists_lift_AP_of_mem_comap_t_x (P : RadicalParam T n) {t₀ : ℂ} {x : Fin n → ℂ}
    (htx : Option.elim' t₀ x ∈
      MvPolynomial.zeroLocus ℂ
        ((MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (RadicalTower.apTXVar m n)))) :
    ∃ δ : Fin m → ℂ, Sum.elim (TowerVar.elim t₀ δ) x ∈ P.AP := by
  let e0 : TowerVar 0 ⊕ Fin n ≃ Option (Fin n) :=
    { toFun := Sum.elim (fun _ ↦ none) some
      invFun := Option.elim' (Sum.inl (TowerVar.t : TowerVar 0)) Sum.inr
      left_inv := by
        rintro ((_ | i) | j)
        · rfl
        · exact i.elim0
        · rfl
      right_inv := by rintro (_ | j) <;> rfl }
  have hcomm0 : RadicalTower.apTXVar m n ∘ e0 = stageToAP (Nat.zero_le m) := by
    ext ((_ | i) | j)
    · rfl
    · exact i.elim0
    · rfl
  have h0 : Option.elim' t₀ x ∘ e0 ∈ MvPolynomial.zeroLocus ℂ
      ((MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (stageToAP (Nat.zero_le m)))) := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro g hg
    rw [Ideal.mem_comap] at hg
    have hg' : rename e0 g ∈ (MvPolynomial.vanishingIdeal ℂ P.AP).comap
        (rename (RadicalTower.apTXVar m n)) := by
      rw [Ideal.mem_comap]
      rw [rename_rename, hcomm0]
      exact hg
    simpa [aeval_rename] using (MvPolynomial.mem_zeroLocus_iff.1 htx) _ hg'
  obtain ⟨xm, hxm_t, hxm_x, hxm⟩ :=
    exists_lift_AP_stage P ⟨_, rfl, fun j ↦ rfl, h0⟩ m le_rfl
  have hxm' : xm ∈ P.AP := by
    rw [P.AP_eq_zeroLocus_comap, ← P.vanishingIdeal_AP_eq_comap, MvPolynomial.mem_zeroLocus_iff]
    intro g hg
    have hid : stageToAP (m := m) (n := n) le_rfl = id := by
      ext ((_ | i) | j) <;> rfl
    have hg' : g ∈ (MvPolynomial.vanishingIdeal ℂ P.AP).comap
        (rename (stageToAP (m := m) (n := n) le_rfl)) := by
      simpa [hid] using hg
    exact (MvPolynomial.mem_zeroLocus_iff.1 hxm) _ hg'
  refine ⟨fun i ↦ xm (Sum.inl (.delta i)), ?_⟩
  have hxeq : Sum.elim (TowerVar.elim t₀ fun i ↦ xm (Sum.inl (.delta i))) x = xm := by
    ext ((_ | i) | j)
    · exact hxm_t.symm
    · rfl
    · exact (hxm_x j).symm
  rwa [hxeq]

end RadicalParam

end

end Papers.arxiv_2303_00368
