module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Separable
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Real Nonvanishing, Projective Homogenization, and Primitive-Element Clearing

This module establishes the polynomial nonvanishing and denominator-clearing infrastructure used in
Section 4 of Sebastian Eterović and Adele Padgett, *Some equations involving the gamma function*,
`arXiv:2310.01658` (`transAMS.tex`), under standard Lean axioms:

1. **Real-point nonvanishing**: `Papers.«arxiv-2310.01658».exists_real_ge_one_eval_ne_zero`,
   producing real points in $[1, \infty)^\sigma$ at which any nonzero complex multivariate
   polynomial is nonzero.
2. **Projective homogenization at infinity**:
   `Papers.«arxiv-2310.01658».exists_homog_poly_at_infinity`, homogenizing a nonzero polynomial in
   $n + 1$ variables with respect to the last variable so that the boundary specialization at
   $t = 0$ remains nonzero.
3. **Denominator clearing and primitive-element divisibility**:
   `Papers.«arxiv-2310.01658».exists_clear_denom_poly` and
   `Papers.«arxiv-2310.01658».exists_primitive_clearing_abstract`, clearing denominators of the
   minimal polynomial, coordinate rational expressions, reciprocals, and defining-ideal generators
   of a finite separable extension over the fraction field of an integral domain.

## Main declarations

- `Papers.«arxiv-2310.01658».exists_real_ge_one_eval_ne_zero`
- `Papers.«arxiv-2310.01658».exists_homog_poly_at_infinity`
- `Papers.«arxiv-2310.01658».exists_clear_denom_poly`
- `Papers.«arxiv-2310.01658».exists_primitive_clearing_abstract`

## Source correspondence

In `transAMS.tex`:
- Section 4.1, choice of projective chart direction $\mathbf{c}$ with $c_i \ge 1$ avoiding the
  ramification/pole locus at infinity (lines 975–995): `exists_real_ge_one_eval_ne_zero` and
  `exists_homog_poly_at_infinity`.
- Section 4, algebraic-function system reduction (lines 940–952): `exists_clear_denom_poly` and
  `exists_primitive_clearing_abstract`.

-/

public section

namespace Papers.arxiv_2310_01658

open Complex MvPolynomial Polynomial Set

/-! ### 1. Real Nonvanishing and Homogeneous Top-Degree Specialization at Infinity -/

section Nonvanishing

/-- Over $\mathbb{C}$, any nonzero multivariate polynomial has a nonvanishing point whose
coordinates are real numbers $\ge 1$. -/
theorem exists_real_ge_one_eval_ne_zero {σ : Type*}
    {f : MvPolynomial σ ℂ} (hf : f ≠ 0) :
    ∃ a : σ → ℝ, (∀ i, 1 ≤ a i) ∧ MvPolynomial.eval (fun i ↦ (a i : ℂ)) f ≠ 0 := by
  by_contra h
  push Not at h
  let s : σ → Set ℂ := fun _ ↦ (fun r : ℝ ↦ (r : ℂ)) '' Set.Ici (1 : ℝ)
  have hs_inf : ∀ i : σ, (s i).Infinite := fun _ ↦
    (Set.Ici_infinite (1 : ℝ)).image Complex.ofReal_injective.injOn
  have hzero : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x f = 0 := by
    intro x hx
    choose a ha1 haeq using fun i ↦ hx i (Set.mem_univ i)
    have hx_eq : x = fun i ↦ (a i : ℂ) := funext fun i ↦ (haeq i).symm
    rw [hx_eq]
    exact h a ha1
  exact hf (MvPolynomial.funext_set (p := f) (q := 0) s hs_inf (by simpa using hzero))

/-- Given a nonzero multivariate polynomial $f \in \mathbb{C}[X_1, \dots, X_{n+1}]$, homogenizing
in the last variable via $t^{\deg f} f(u_1 / t, \dots, u_n / t, 1 / t)$ produces a polynomial
$P(u, t)$ whose specialization at $t = 0$ is a nonzero polynomial in $u \in \mathbb{C}^n$. -/
theorem exists_homog_poly_at_infinity {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℂ) (hf : f ≠ 0) :
    ∃ (deg : ℕ) (P : MvPolynomial (Option (Fin n)) ℂ),
      (MvPolynomial.eval₂ (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)
        (Option.elim' 0 MvPolynomial.X) P ≠ 0) ∧
      ∀ (u : Fin n → ℂ) (t : ℂ), t ≠ 0 →
        MvPolynomial.eval (Fin.lastCases t⁻¹ (fun k ↦ u k * t⁻¹)) f =
          t⁻¹ ^ deg * MvPolynomial.eval (Option.elim' t u) P := by
  classical
  let deg : ℕ := f.totalDegree
  let mCoeff : (Fin (n + 1) →₀ ℕ) → MvPolynomial (Option (Fin n)) ℂ := fun d ↦
    MvPolynomial.C (f.coeff d) *
      MvPolynomial.X none ^ (deg - d.sum fun _ e ↦ e) *
      ∏ k : Fin n, MvPolynomial.X (some k) ^ d k.castSucc
  let P : MvPolynomial (Option (Fin n)) ℂ := ∑ d ∈ f.support, mCoeff d
  refine ⟨deg, P, ?_, ?_⟩
  · have hex : ∃ d₀ ∈ f.support, (d₀.sum fun _ e ↦ e) = deg := by
      have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
      obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image f.support (fun d ↦ d.sum fun _ e ↦ e) hne
      exact ⟨d₀, hd₀, le_antisymm (MvPolynomial.le_totalDegree hd₀)
        (Finset.sup_le fun d hd ↦ hmax d hd)⟩
    obtain ⟨d₀, hd₀, hd₀_deg⟩ := hex
    let ev0 : MvPolynomial (Option (Fin n)) ℂ →+* MvPolynomial (Fin n) ℂ :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 0 MvPolynomial.X)
    intro hg0
    let e₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k ↦ d₀ k.castSucc)
    have hcoeff0 : (ev0 P).coeff e₀ = 0 := by
      have hev0 : ev0 P = 0 := hg0
      simp [hev0]
    have hg_eq : ev0 P = ∑ d ∈ f.support,
        if (d.sum fun _ e ↦ e) = deg then
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun k ↦ d k.castSucc)) (f.coeff d)
        else 0 := by
      simp only [ev0, P, mCoeff, map_sum, map_mul, map_pow, map_prod,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
        Option.elim'_none, Option.elim'_some]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hle : (d.sum fun _ e ↦ e) ≤ deg := MvPolynomial.le_totalDegree hd
      by_cases hdeg : (d.sum fun _ e ↦ e) = deg
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hdeg), hdeg, Nat.sub_self, pow_zero, mul_one,
          MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp [Finsupp.equivFunOnFinite]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hdeg)]
        have hpos : deg - (d.sum fun _ e ↦ e) ≠ 0 := by omega
        rw [zero_pow hpos, mul_zero, zero_mul]
    rw [hg_eq, MvPolynomial.coeff_sum] at hcoeff0
    have hsum_single : (∑ d ∈ f.support,
        (if (d.sum fun _ e ↦ e) = deg then
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun k ↦ d k.castSucc)) (f.coeff d)
        else 0).coeff e₀) = f.coeff d₀ := by
      rw [Finset.sum_eq_single d₀]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hd₀_deg), MvPolynomial.coeff_monomial,
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · intro d hd hne
        by_cases hdeg : (d.sum fun _ e ↦ e) = deg
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hdeg), MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso
            apply hne
            ext j
            refine Fin.lastCases ?_ ?_ j
            · have hsum_eq : (d.sum fun _ e ↦ e) = (d₀.sum fun _ e ↦ e) := hdeg.trans hd₀_deg.symm
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
                Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_eq
              have hcast : ∀ k : Fin n, d k.castSucc = d₀ k.castSucc := fun k ↦ by
                simpa [e₀, Finsupp.equivFunOnFinite] using DFunLike.congr_fun heq k
              have hsum_cast : ∑ k : Fin n, d k.castSucc = ∑ k : Fin n, d₀ k.castSucc :=
                Finset.sum_congr rfl fun k _ ↦ hcast k
              omega
            · intro k
              simpa [e₀, Finsupp.equivFunOnFinite] using DFunLike.congr_fun heq k
          · rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hdeg)]; simp
      · intro hnot; exact absurd hd₀ hnot
    rw [hsum_single] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hd₀) hcoeff0
  · intro u t ht
    rw [MvPolynomial.eval_eq']
    simp only [P, mCoeff, map_sum, map_mul, map_pow, map_prod, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Option.elim'_none, Option.elim'_some, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hle : (d.sum fun _ e ↦ e) ≤ deg := MvPolynomial.le_totalDegree hd
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_pow, Finset.prod_mul_distrib]
    have hsum_d : (d.sum fun _ e ↦ e) = (∑ k : Fin n, d k.castSucc) + d (Fin.last n) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc]
    have hpow_t : t⁻¹ ^ deg * t ^ (deg - (d.sum fun _ e ↦ e)) =
        (t⁻¹ ^ ∑ k : Fin n, d k.castSucc) * t⁻¹ ^ d (Fin.last n) := by
      rw [← pow_add, ← hsum_d]
      have h1 : t⁻¹ ^ deg = t⁻¹ ^ (d.sum fun _ e ↦ e) * t⁻¹ ^ (deg - (d.sum fun _ e ↦ e)) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [h1, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one]
    rw [← Finset.prod_pow_eq_pow_sum] at hpow_t
    calc f.coeff d *
            ((∏ k : Fin n, u k ^ d k.castSucc) * (∏ k : Fin n, (t⁻¹) ^ d k.castSucc) *
              (t⁻¹) ^ d (Fin.last n))
        = f.coeff d *
            ((∏ k : Fin n, u k ^ d k.castSucc) *
              ((∏ k : Fin n, (t⁻¹) ^ d k.castSucc) * (t⁻¹) ^ d (Fin.last n))) := by ring
      _ = f.coeff d *
            ((∏ k : Fin n, u k ^ d k.castSucc) *
              (t⁻¹ ^ deg * t ^ (deg - (d.sum fun _ e ↦ e)))) := by rw [← hpow_t]
      _ = t⁻¹ ^ deg *
            (f.coeff d * t ^ (deg - (d.sum fun _ e ↦ e)) *
              ∏ k : Fin n, u k ^ d k.castSucc) := by ring

end Nonvanishing

/-! ### 2. Denominator Clearing and Primitive-Element Divisibility Over a Domain -/

section ClearingDenominators

/-- Clearing denominators of a univariate polynomial $p \in L[W]$ when every coefficient of $p$
lies in the fraction field of an integral domain $A$ embedded via an injective ring homomorphism
$\varphi : A \to L$. -/
theorem exists_clear_denom_poly {A L : Type*} [CommRing A] [IsDomain A] [Field L]
    (φ : A →+* L) (hφ : Function.Injective φ)
    (hfrac : ∀ α : L, ∃ num den : A, den ≠ 0 ∧ α = φ num / φ den)
    (p : Polynomial L) :
    ∃ (c : A) (q : Polynomial A), c ≠ 0 ∧ q.map φ = Polynomial.C (φ c) * p := by
  classical
  choose num den hden hα using hfrac
  let s := p.support
  let c : A := ∏ k ∈ s, den (p.coeff k)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden (p.coeff k)
  let q : Polynomial A := ∑ k ∈ s,
    Polynomial.monomial k (num (p.coeff k) * ∏ j ∈ s.erase k, den (p.coeff j))
  refine ⟨c, q, hc, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hcoeff_q : q.coeff k =
      ∑ b ∈ s, (Polynomial.monomial b
        (num (p.coeff b) * ∏ j ∈ s.erase b, den (p.coeff j))).coeff k :=
    map_sum (Polynomial.lcoeff A k) _ s
  rw [hcoeff_q, map_sum]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, map_mul, map_prod]
      have hc_eq : φ c = φ (den (p.coeff k)) * ∏ j ∈ s.erase k, φ (den (p.coeff j)) := by
        simp only [c, map_prod]
        rw [← Finset.mul_prod_erase s _ hk]
      have hden0 : φ (den (p.coeff k)) ≠ 0 := (map_ne_zero_iff φ hφ).mpr (hden (p.coeff k))
      rw [hc_eq]
      calc φ (num (p.coeff k)) * ∏ j ∈ s.erase k, φ (den (p.coeff j))
          = (φ (den (p.coeff k)) * (φ (num (p.coeff k)) / φ (den (p.coeff k)))) *
              ∏ j ∈ s.erase k, φ (den (p.coeff j)) := by rw [mul_div_cancel₀ _ hden0]
        _ = (φ (den (p.coeff k)) * ∏ j ∈ s.erase k, φ (den (p.coeff j))) * p.coeff k := by
              rw [← hα (p.coeff k)]; ring
    · intro b _ hbk
      simp [Polynomial.coeff_monomial, hbk]
    · intro hnot; exact absurd hk hnot
  · have hpk : p.coeff k = 0 := by simpa [s, Polynomial.mem_support_iff] using hk
    rw [hpk, mul_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbk : b ≠ k := fun heq ↦ hk (heq ▸ hb)
    simp [Polynomial.coeff_monomial, hbk]

/-- Given a finite separable extension $K / L$ in characteristic zero, an integral domain $A$
embedded via `mapTL : A →+* L` with fraction field $L$, nonzero elements
$y : \mathrm{Fin}\,n \to K$, base elements `xVars : Fin n → A`, and a finite set of polynomials
$G \subseteq \mathbb{C}[X_1, \dots, X_n, Y_1, \dots, Y_n]$ vanishing at $(\mathrm{mapTL} \circ
\mathrm{xVars}, y)$, constructs a cleared primitive-element minimal polynomial $M_T \in A[W]$ of
degree $\ge 1$ with nonzero leading coefficient, constant coefficient, and discriminant, together
with rational coordinate numerators/denominators, reciprocal witnesses, and $M_T$-divisibility
identities for all cleared generators in $G$. -/
theorem exists_primitive_clearing_abstract {n : ℕ} {A L K : Type*}
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Field L] [Field K]
    [Algebra L K] [FiniteDimensional L K] [CharZero L]
    (mapTL : A →+* L) (hmapTL_inj : Function.Injective mapTL)
    (hL_frac : ∀ α : L, ∃ p q : A, q ≠ 0 ∧ α = mapTL p / mapTL q)
    (xVars : Fin n → A) (y : Fin n → K) (hy_ne : ∀ i, y i ≠ 0)
    (G : Finset (MvPolynomial (Fin n ⊕ Fin n) ℂ))
    (hG_zero : ∀ g ∈ G,
      MvPolynomial.eval₂ ((algebraMap L K).comp (mapTL.comp (algebraMap ℂ A)))
        (Sum.elim (fun i ↦ algebraMap L K (mapTL (xVars i))) y) g = 0) :
    ∃ (MT : Polynomial A)
      (NT QT : Fin n → Polynomial A)
      (DT HT ST : Fin n → A)
      (WT : Fin n → Polynomial A)
      (SG : G → A)
      (UG : G → Polynomial A),
      1 ≤ MT.natDegree ∧
      MT.leadingCoeff ≠ 0 ∧
      MT.coeff 0 ≠ 0 ∧
      MT.discr ≠ 0 ∧
      (∀ i, DT i ≠ 0) ∧
      (∀ i, HT i ≠ 0) ∧
      (∀ i, ST i ≠ 0) ∧
      (∀ g : G, SG g ≠ 0) ∧
      (∀ i, Polynomial.C (ST i) * (NT i * QT i - Polynomial.C (DT i * HT i)) = MT * WT i) ∧
      (∀ g : G,
        let Dall : A := ∏ i : Fin n, DT i
        let kdeg : ℕ := g.1.totalDegree
        let gCleared : Polynomial A :=
          ∑ d ∈ g.1.support,
            Polynomial.C (algebraMap ℂ A (g.1.coeff d) *
              Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) *
              (∏ i : Fin n, (xVars i) ^ d (Sum.inl i)) *
              (∏ i : Fin n, (∏ j ∈ Finset.univ.erase i, DT j) ^ d (Sum.inr i))) *
            (∏ i : Fin n, (NT i) ^ d (Sum.inr i))
        Polynomial.C (SG g) * gCleared = MT * (Polynomial.C (Dall ^ kdeg) * UG g)) := by
  classical
  have : Algebra.IsIntegral L K := Algebra.IsIntegral.of_finite L K
  have : Algebra.IsSeparable L K := Algebra.IsSeparable.of_integral L K
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element L K
  let θ : K := if θ₀ = 0 then 1 else θ₀
  have hθ_ne : θ ≠ 0 := by by_cases h0 : θ₀ = 0 <;> simp [θ, h0]
  have hθ_int : IsIntegral L θ := Algebra.IsIntegral.isIntegral θ
  have hθ_alg : IsAlgebraic L θ := isAlgebraic_iff_isIntegral.mpr hθ_int
  have hθ_prim : IntermediateField.adjoin L {θ} = ⊤ := by
    by_cases h0 : θ₀ = 0
    · simp only [θ, h0, ite_true]
      have hbot : IntermediateField.adjoin L {(0 : K)} = ⊥ :=
        eq_bot_iff.mpr (IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact zero_mem _))
      have htop : (⊥ : IntermediateField L K) = ⊤ := hbot.symm.trans (h0 ▸ hθ₀)
      exact eq_top_iff.mpr (htop ▸ bot_le)
    · simp only [θ, h0, ite_false]; exact hθ₀
  let μ : Polynomial L := minpoly L θ
  have hμ_irred : Irreducible μ := minpoly.irreducible hθ_int
  have hμ_monic : μ.Monic := minpoly.monic hθ_int
  have hμ_sep : μ.Separable := hμ_irred.separable
  have hμ_deg : 1 ≤ μ.natDegree := minpoly.natDegree_pos hθ_int
  have hμ_coeff0 : μ.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h0
    have heval : Polynomial.aeval θ μ = 0 := minpoly.aeval L θ
    rw [hr, map_mul, Polynomial.aeval_X] at heval
    have hr0 : Polynomial.aeval θ r = 0 := (mul_eq_zero.mp heval).resolve_left hθ_ne
    have hμdvd : μ ∣ r := minpoly.dvd L θ hr0
    have hr_ne : r ≠ 0 := fun hr_z ↦ hμ_monic.ne_zero (by rw [hr, hr_z, mul_zero])
    have hdeg_le : μ.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hμdvd hr_ne
    have hdeg_eq : μ.natDegree = r.natDegree + 1 := by rw [hr, Polynomial.natDegree_X_mul hr_ne]
    omega
  obtain ⟨cM, MT, hcM, hMT_map⟩ := exists_clear_denom_poly mapTL hmapTL_inj hL_frac μ
  have hcM_L : mapTL cM ≠ 0 := (map_ne_zero_iff mapTL hmapTL_inj).mpr hcM
  have hMT_deg : MT.natDegree = μ.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hmapTL_inj, hMT_map,
      Polynomial.natDegree_C_mul hcM_L]
  have hMT_lc : MT.leadingCoeff ≠ 0 := by
    intro h0
    have := congrArg Polynomial.leadingCoeff hMT_map
    rw [Polynomial.leadingCoeff_map_of_injective hmapTL_inj, h0, map_zero,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hμ_monic.leadingCoeff, mul_one] at this
    exact hcM_L this.symm
  have hMT_c0 : MT.coeff 0 ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial L ↦ p.coeff 0) hMT_map
    rw [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul] at this
    exact (mul_ne_zero hcM_L hμ_coeff0) this.symm
  have hMT_discr : MT.discr ≠ 0 := by
    have hsep : (MT.map mapTL).Separable :=
      hMT_map ▸ hμ_sep.unit_mul (Polynomial.isUnit_C.mpr hcM_L.isUnit)
    have hlc_ne : mapTL MT.leadingCoeff ≠ 0 := (map_ne_zero_iff mapTL hmapTL_inj).mpr hMT_lc
    have hd_ne : mapTL MT.discr ≠ 0 :=
      (MT.separable_map_iff_map_discr_ne_zero mapTL hlc_ne).mp hsep
    exact fun h0 ↦ hd_ne (by rw [h0, map_zero])
  have hmem_alg : ∀ z : K, ∃ p : Polynomial L, Polynomial.aeval θ p = z := fun z ↦ by
    have hz : z ∈ (Algebra.adjoin L {θ} : Subalgebra L K) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_alg, hθ_prim]; trivial
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hz
  choose pY hpY using fun i : Fin n ↦ hmem_alg (y i)
  choose pInv hpInv using fun i : Fin n ↦ hmem_alg (y i)⁻¹
  choose DT NT hDT hNT_map using fun i : Fin n ↦
    exists_clear_denom_poly mapTL hmapTL_inj hL_frac (pY i)
  choose HT QT hHT hQT_map using fun i : Fin n ↦
    exists_clear_denom_poly mapTL hmapTL_inj hL_frac (pInv i)
  have hInvRel : ∀ i : Fin n, ∃ (ST : A) (WT : Polynomial A), ST ≠ 0 ∧
      Polynomial.C ST * (NT i * QT i - Polynomial.C (DT i * HT i)) = MT * WT := by
    intro i
    have hvan : Polynomial.aeval θ (pY i * pInv i - 1) = 0 := by
      simp [map_sub, map_mul, hpY i, hpInv i, mul_inv_cancel₀ (hy_ne i)]
    obtain ⟨r, hr⟩ := minpoly.dvd L θ hvan
    obtain ⟨cR, RT, hcR, hRT_map⟩ := exists_clear_denom_poly mapTL hmapTL_inj hL_frac r
    refine ⟨cM * cR, Polynomial.C (DT i * HT i) * RT, mul_ne_zero hcM hcR, ?_⟩
    apply Polynomial.map_injective mapTL hmapTL_inj
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, hNT_map, hQT_map,
      hMT_map, hRT_map, map_mul]
    have hhr : μ * r = pY i * pInv i - 1 := hr.symm
    calc Polynomial.C (mapTL cM) * Polynomial.C (mapTL cR) *
            (Polynomial.C (mapTL (DT i)) * pY i * (Polynomial.C (mapTL (HT i)) * pInv i) -
              Polynomial.C (mapTL (DT i)) * Polynomial.C (mapTL (HT i)))
        = Polynomial.C (mapTL cM) * Polynomial.C (mapTL cR) *
            Polynomial.C (mapTL (DT i)) * Polynomial.C (mapTL (HT i)) *
            (pY i * pInv i - 1) := by ring
      _ = Polynomial.C (mapTL cM) * Polynomial.C (mapTL cR) *
            Polynomial.C (mapTL (DT i)) * Polynomial.C (mapTL (HT i)) * (μ * r) := by rw [hhr]
      _ = Polynomial.C (mapTL cM) * μ *
            (Polynomial.C (mapTL (DT i)) * Polynomial.C (mapTL (HT i)) *
              (Polynomial.C (mapTL cR) * r)) := by ring
  choose ST WT hST hST_eq using hInvRel
  have hGenDiv : ∀ g ∈ G, ∃ (SG : A) (UG : Polynomial A), SG ≠ 0 ∧
      Polynomial.C (mapTL SG) *
        (MvPolynomial.eval₂ (Polynomial.C.comp (mapTL.comp (algebraMap ℂ A)))
          (Sum.elim (fun i ↦ Polynomial.C (mapTL (xVars i))) (fun i ↦ pY i)) g) =
        (MT * UG).map mapTL := by
    intro g hg
    let pG : Polynomial L :=
      MvPolynomial.eval₂ (Polynomial.C.comp (mapTL.comp (algebraMap ℂ A)))
        (Sum.elim (fun i ↦ Polynomial.C (mapTL (xVars i))) (fun i ↦ pY i)) g
    have hpG_eval : Polynomial.aeval θ pG = 0 := by
      have hcomp := MvPolynomial.hom_eval₂ g
        (Polynomial.C.comp (mapTL.comp (algebraMap ℂ A)))
        (Polynomial.aeval (R := L) θ).toRingHom
        (Sum.elim (fun i ↦ Polynomial.C (mapTL (xVars i))) (fun i ↦ pY i))
      have h1 : Polynomial.aeval θ pG = _ := hcomp
      rw [h1]
      convert hG_zero g hg using 2
      · ext c; simp
      · ext (i | i)
        · simp
        · simp [hpY i]
    obtain ⟨r, hr⟩ := minpoly.dvd L θ hpG_eval
    obtain ⟨cR, RT, hcR, hRT_map⟩ := exists_clear_denom_poly mapTL hmapTL_inj hL_frac r
    refine ⟨cM * cR, RT, mul_ne_zero hcM hcR, ?_⟩
    simp only [Polynomial.map_mul, hMT_map, hRT_map, map_mul]
    have hhr : μ * r = pG := hr.symm
    change Polynomial.C (mapTL cM) * Polynomial.C (mapTL cR) * pG = _
    rw [← hhr]; ring
  choose SG UG hSG hSG_eq using fun g : G ↦ hGenDiv g.1 g.2
  refine ⟨MT, NT, QT, DT, HT, ST, WT, SG, UG, by omega,
    hMT_lc, hMT_c0, hMT_discr, hDT, hHT, hST, hSG, hST_eq, fun g' ↦ ?_⟩
  let g := g'.1
  let Dall : A := ∏ i : Fin n, DT i
  let kdeg : ℕ := g.totalDegree
  let gCleared : Polynomial A :=
    ∑ d ∈ g.support,
      Polynomial.C (algebraMap ℂ A (g.coeff d) *
        Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) *
        (∏ i : Fin n, (xVars i) ^ d (Sum.inl i)) *
        (∏ i : Fin n, (∏ j ∈ Finset.univ.erase i, DT j) ^ d (Sum.inr i))) *
      (∏ i : Fin n, (NT i) ^ d (Sum.inr i))
  have hgCleared_map : gCleared.map mapTL =
      Polynomial.C (mapTL Dall ^ kdeg) *
        MvPolynomial.eval₂ (Polynomial.C.comp (mapTL.comp (algebraMap ℂ A)))
          (Sum.elim (fun i ↦ Polynomial.C (mapTL (xVars i))) (fun i ↦ pY i)) g := by
    have hLHS : gCleared.map mapTL =
        ∑ d ∈ g.support,
          Polynomial.C (mapTL (algebraMap ℂ A (g.coeff d)) *
            mapTL Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) *
            (∏ i : Fin n, mapTL (xVars i) ^ d (Sum.inl i)) *
            (∏ i : Fin n, (∏ j ∈ Finset.univ.erase i, mapTL (DT j)) ^ d (Sum.inr i))) *
          (∏ i : Fin n, (Polynomial.C (mapTL (DT i)) * pY i) ^ d (Sum.inr i)) := by
      simp only [gCleared, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_prod, Polynomial.map_pow, map_mul, map_pow, map_prod, hNT_map]
    rw [hLHS, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hle_tot : (d.sum fun _ e ↦ e) ≤ kdeg := MvPolynomial.le_totalDegree hd
    have hsum_d : (d.sum fun _ e ↦ e) =
        (∑ i : Fin n, d (Sum.inl i)) + (∑ i : Fin n, d (Sum.inr i)) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    have hle_inr : ∑ i : Fin n, d (Sum.inr i) ≤ kdeg := by omega
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, RingHom.comp_apply, mul_pow, Finset.prod_mul_distrib,
      ← Polynomial.C_pow, ← map_prod Polynomial.C]
    have hD_prod_i : ∀ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, mapTL (DT j)) * mapTL (DT i) = mapTL Dall := fun i ↦ by
      simp only [Dall, map_prod, mul_comm _ (mapTL (DT i))]
      exact Finset.mul_prod_erase Finset.univ (fun j ↦ mapTL (DT j)) (Finset.mem_univ i)
    have hD_rhs : (∏ i : Fin n, (∏ j ∈ Finset.univ.erase i, mapTL (DT j)) ^ d (Sum.inr i)) *
        (∏ i : Fin n, mapTL (DT i) ^ d (Sum.inr i)) =
        mapTL Dall ^ ∑ i : Fin n, d (Sum.inr i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← mul_pow, hD_prod_i i]
    have hpow_add : mapTL Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) *
        mapTL Dall ^ ∑ i : Fin n, d (Sum.inr i) = mapTL Dall ^ kdeg := by
      rw [← pow_add, Nat.sub_add_cancel hle_inr]
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul,
      ← Polynomial.C_mul]
    congr 1
    apply congrArg Polynomial.C
    linear_combination
      mapTL (algebraMap ℂ A (g.coeff d)) * (∏ i : Fin n, mapTL (xVars i) ^ d (Sum.inl i)) *
        (mapTL Dall ^ (kdeg - ∑ i : Fin n, d (Sum.inr i)) * hD_rhs + hpow_add)
  change Polynomial.C (SG g') * gCleared = MT * (Polynomial.C (Dall ^ kdeg) * UG g')
  apply Polynomial.map_injective mapTL hmapTL_inj
  rw [Polynomial.map_mul, Polynomial.map_C, hgCleared_map,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow mapTL Dall kdeg]
  have hspec_g := hSG_eq g'
  rw [Polynomial.map_mul] at hspec_g
  linear_combination Polynomial.C (mapTL Dall ^ kdeg) * hspec_g

end ClearingDenominators

end Papers.arxiv_2310_01658
