module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Rubinstein, "On Cayley algorithm for
   double partition", arXiv:2310.00538, https://arxiv.org/abs/2310.00538. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00538.PartialFraction
public import Papers.arxiv_2310_00538.ZeroColumns

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.GCD.Basic

/-!
# Compact Cayley Reduction, Row-Swap Duality, and Zero-Column Difference Formula

This module formalizes the compact Cayley reduction theorem, mixed
Cayley/generalized column reduction, row-swap duality,
zero-row column elimination, and the alternative difference formula for a
zero-column contribution from Boris Rubinstein,
*On Cayley algorithm for double partition* (`arXiv:2310.00538`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2310_00538.generalTerm_eq_cayleyTerm_of_coprime`: column-wise collapse
  $\bar{W}^2_i(\mathbf{s}) = W^2_i(\mathbf{s})$ when $\gcd(b_i, \beta_i) = 1$, $\beta_i > 0$,
  and $\beta_i < \rho + 2$ (–).
- `Papers.arxiv_2310_00538.doublePartition_eq_sum_cayleyTerm`: **Compact Cayley Reduction
  Theorem** $W(\mathbf{s}, \mathbf{D}) = \sum_{i=1}^m W^2_i(\mathbf{s})$.
- `Papers.arxiv_2310_00538.doublePartition_eq_mixed_sum`: mixed reduction splitting columns
  into compact Cayley terms $W^2_i(\mathbf{s})$ and generalized terms $\bar{W}^2_j(\mathbf{s})$.
- `Papers.arxiv_2310_00538.swapRows`, `Papers.arxiv_2310_00538.swapVec`,
  `Papers.arxiv_2310_00538.doublePartition_swapRows`,
  `Papers.arxiv_2310_00538.doublePartition_eq_sum_cayleyTerm_swap`: row-exchange duality
  $W(\mathbf{s}, \mathbf{D}) = \sum_{i=1}^m W(-L_i, -\mathbf{d}_i)$.
- `Papers.arxiv_2310_00538.doublePartition_drop_beta_zero_col`,
  `Papers.arxiv_2310_00538.doublePartition_single_zero_col`,
  `Papers.arxiv_2310_00538.doublePartition_swapRows_of_b_zero`,
  `Papers.arxiv_2310_00538.generalTerm_eq_sum_diff_of_b_zero`: dropping columns with
  $\beta_{i_0} = 0$ and the alternative difference formula
  $\bar{W}^2_{i_0}(\mathbf{s}) = \sum_{j \ne i_0} [W(-L_j, -\mathbf{d}_j) - W(L_j, \mathbf{d}_j)]$
  (, , –).

## Source correspondence

Cites `main.tex` (`arXiv:2310.00538`):
- Section 2 (, , ,
  –): `generalTerm_eq_cayleyTerm_of_coprime`,
  `doublePartition_eq_sum_cayleyTerm`, `swapRows`, `swapVec`, `doublePartition_swapRows`,
  `doublePartition_eq_sum_cayleyTerm_swap`.
- Section 3.3–3.4: `doublePartition_eq_mixed_sum`.
- Section 4.1 & 4.5 (, ,
  –): `doublePartition_drop_beta_zero_col`,
  `doublePartition_single_zero_col`, `doublePartition_swapRows_of_b_zero`,
  `generalTerm_eq_sum_diff_of_b_zero`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_00538

open scoped Matrix

/-! ### Section 2: Compact Cayley Collapse and Reduction Theorem -/

section CompactCayleyReduction

private theorem cayleyNumPoly_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    cayleyNumPoly D i =
      Polynomial.C (cayleyPiInv D i) *
        ∑ jy ∈ Finset.range (D 1 i), Polynomial.C (cayleyNumCoeffPoly D i jy) * Polynomial.X ^ jy :=
  rfl

private theorem coeffShiftX_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (K : {j : Fin m // j ≠ i} → ℕ) :
    coeffShiftX D i K =
      (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ)) -
        (D 0 i : ℤ) * (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ) :=
  rfl

private theorem cayleyPi_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    cayleyPi D i = ∏ j : {j : Fin m // j ≠ i}, oneSubLaurent (cayleyGenVec D i j) :=
  rfl

private theorem cayleyPiInv_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    cayleyPiInv D i = ∏ j : {j : Fin m // j ≠ i}, invOneSubLaurent (cayleyGenVec D i j) :=
  rfl

private theorem cayleyTerm_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) (i : Fin m) :
    cayleyTerm D s i = signedScalarPartition (cayleyGenVec D i) (cayleyTarget D s i) :=
  rfl

private def scaleAddHom (k : ℕ) : ℤ →+ ℤ where
  toFun n := (k : ℤ) * n
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

private theorem scaleAddHom_strictMono {k : ℕ} (hk : 0 < k) : StrictMono (scaleAddHom k) :=
  fun _ _ hab ↦ mul_lt_mul_of_pos_left hab (Nat.cast_pos.mpr hk)

private noncomputable def laurentScaleHom {k : ℕ} (hk : 0 < k) :
    LaurentSeries ℤ →+* LaurentSeries ℤ :=
  HahnSeries.embDomainRingHom (scaleAddHom k) (scaleAddHom_strictMono hk).injective
    (fun _ _ ↦ (scaleAddHom_strictMono hk).le_iff_le)

private theorem laurentScaleHom_coeff_mul {k : ℕ} (hk : 0 < k) (f : LaurentSeries ℤ) (n : ℤ) :
    (laurentScaleHom hk f).coeff ((k : ℤ) * n) = f.coeff n :=
  HahnSeries.embDomain_coeff

private theorem laurentScaleHom_coeff_eq_zero_of_not_dvd {k : ℕ} (hk : 0 < k)
    (f : LaurentSeries ℤ) {m : ℤ} (hm : ¬ ((k : ℤ) ∣ m)) :
    (laurentScaleHom hk f).coeff m = 0 := by
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨n, hn⟩
  exact hm ⟨n, hn.symm⟩

private theorem laurentScaleHom_laurentMonomial {k : ℕ} (hk : 0 < k) (d : ℤ) :
    laurentScaleHom hk (laurentMonomial d) = laurentMonomial ((k : ℤ) * d) := by
  ext m
  by_cases hdvd : (k : ℤ) ∣ m
  · rcases hdvd with ⟨n, rfl⟩
    rw [laurentScaleHom_coeff_mul, coeff_laurentMonomial, coeff_laurentMonomial]
    have hiff : (k : ℤ) * n = (k : ℤ) * d ↔ n = d :=
      mul_eq_mul_left_iff.trans (or_iff_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)))
    split_ifs with h1 h2 <;> simp_all
  · rw [laurentScaleHom_coeff_eq_zero_of_not_dvd hk _ hdvd, coeff_laurentMonomial,
      ite_eq_right_iff.mpr fun h ↦ absurd ⟨d, h⟩ hdvd]

private theorem laurentScaleHom_invOneSubLaurent {k : ℕ} (hk : 0 < k) {d : ℤ} (hd : d ≠ 0) :
    laurentScaleHom hk (invOneSubLaurent d) = invOneSubLaurent ((k : ℤ) * d) := by
  have hkd : (k : ℤ) * d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) hd
  have h1 : laurentScaleHom hk (oneSubLaurent d) * laurentScaleHom hk (invOneSubLaurent d) = 1 := by
    rw [← map_mul, oneSubLaurent_mul_invOneSubLaurent hd, map_one]
  have h2 : laurentScaleHom hk (oneSubLaurent d) = oneSubLaurent ((k : ℤ) * d) := by
    rw [oneSubLaurent_def, oneSubLaurent_def, map_sub, map_one, laurentScaleHom_laurentMonomial]
  rw [h2] at h1
  calc
    laurentScaleHom hk (invOneSubLaurent d)
      = (invOneSubLaurent ((k : ℤ) * d) * oneSubLaurent ((k : ℤ) * d)) *
          laurentScaleHom hk (invOneSubLaurent d) := by
        rw [invOneSubLaurent_mul_oneSubLaurent hkd, one_mul]
    _ = invOneSubLaurent ((k : ℤ) * d) *
          (oneSubLaurent ((k : ℤ) * d) * laurentScaleHom hk (invOneSubLaurent d)) := by
        rw [mul_assoc]
    _ = invOneSubLaurent ((k : ℤ) * d) := by rw [h1, mul_one]

private theorem powerSeries_map_colFactorPS_scale {b β : ℕ} (hβ : 0 < β) :
    PowerSeries.map (laurentScaleHom hβ) (colFactorPS b β) = colFactorPS (β * b) β := by
  ext n
  rw [PowerSeries.coeff_map, coeff_colFactorPS_of_pos hβ n, coeff_colFactorPS_of_pos hβ n]
  by_cases hdvd : β ∣ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, ite_eq_left_iff.mpr fun h ↦ absurd hdvd h,
      laurentScaleHom_laurentMonomial]
    congr 1
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, ite_eq_right_iff.mpr fun h ↦ absurd h hdvd,
      map_zero]

private theorem one_sub_mul_geom_sum_ring {R : Type*} [Ring R] (z : R) (n : ℕ) :
    (1 - z) * ∑ u ∈ Finset.range n, z ^ u = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ', sub_mul, one_mul, sub_add_sub_cancel]

private theorem colFactorPS_eq_scaled_mul_geom {b β : ℕ} (hβ : 0 < β) :
    colFactorPS b 1 =
      colFactorPS (β * b) β *
        ∑ u ∈ Finset.range β,
          PowerSeries.C (laurentMonomial ((u : ℤ) * (b : ℤ))) * PowerSeries.X ^ u := by
  let w : PowerSeries (LaurentSeries ℤ) := PowerSeries.C (laurentMonomial (b : ℤ)) * PowerSeries.X
  have hw_pow : w ^ β =
      PowerSeries.C (laurentMonomial ((β * b : ℕ) : ℤ)) * PowerSeries.X ^ β := by
    dsimp only [w]
    rw [mul_pow, ← map_pow, laurentMonomial_pow, Nat.cast_mul]
  have h1 : (1 - w) * colFactorPS b 1 = 1 := by
    have h := oneSubColFactorPS_mul_colFactorPS (b := b) (β := 1) (Or.inr Nat.zero_lt_one)
    simpa [w] using h
  have h2 : (1 - w ^ β) * colFactorPS (β * b) β = 1 := by
    rw [hw_pow]
    exact oneSubColFactorPS_mul_colFactorPS (b := β * b) (β := β) (Or.inr hβ)
  have hgeom : (1 - w) * ∑ u ∈ Finset.range β, w ^ u = 1 - w ^ β :=
    one_sub_mul_geom_sum_ring w β
  have hsum_eq :
      (∑ u ∈ Finset.range β,
        PowerSeries.C (laurentMonomial ((u : ℤ) * (b : ℤ))) * PowerSeries.X ^ u) =
      ∑ u ∈ Finset.range β, w ^ u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [w]
    rw [mul_pow, ← map_pow, laurentMonomial_pow]
  rw [hsum_eq]
  calc
    colFactorPS b 1
      = (colFactorPS (β * b) β * (1 - w ^ β)) * colFactorPS b 1 := by
        rw [mul_comm (colFactorPS (β * b) β), h2, one_mul]
    _ = (colFactorPS (β * b) β * ((1 - w) * ∑ u ∈ Finset.range β, w ^ u)) * colFactorPS b 1 := by
        rw [hgeom]
    _ = (colFactorPS (β * b) β * ∑ u ∈ Finset.range β, w ^ u) * ((1 - w) * colFactorPS b 1) := by
        ring
    _ = colFactorPS (β * b) β * ∑ u ∈ Finset.range β, w ^ u := by
        rw [h1, mul_one]

private theorem coeff_poly_colFactorPS_of_coprime (P : Polynomial (LaurentSeries ℤ))
    {b β : ℕ} (hβ : 0 < β) (hcop : Nat.Coprime b β) (hdeg : P.natDegree < β)
    (r : ℤ) (ρ : ℕ) (hbound : (β : ℤ) < (ρ : ℤ) + 2) :
    (((P : PowerSeries (LaurentSeries ℤ)) * colFactorPS b β).coeff ρ).coeff r =
      ((Polynomial.map (laurentScaleHom hβ) P).eval (laurentMonomial (-(b : ℤ)))).coeff
        ((β : ℤ) * r - (b : ℤ) * (ρ : ℤ)) := by
  have hbound_nat : β < ρ + 2 := by omega
  let f := laurentScaleHom hβ
  let A_scaled : Polynomial (LaurentSeries ℤ) := Polynomial.map f P
  have hstep1 :
      (((P : PowerSeries (LaurentSeries ℤ)) * colFactorPS b β).coeff ρ).coeff r =
        (((A_scaled : PowerSeries (LaurentSeries ℤ)) * colFactorPS (β * b) β).coeff ρ).coeff
          ((β : ℤ) * r) := by
    rw [← laurentScaleHom_coeff_mul hβ]
    change (f (((P : PowerSeries (LaurentSeries ℤ)) * colFactorPS b β).coeff ρ)).coeff
        ((β : ℤ) * r) = _
    rw [← PowerSeries.coeff_map, map_mul, ← powerSeries_map_colFactorPS_scale hβ]
    congr 3
    ext n
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.coeff_map]
  have hstep2 :
      (((A_scaled : PowerSeries (LaurentSeries ℤ)) * colFactorPS (β * b) β).coeff ρ).coeff
          ((β : ℤ) * r) =
        (((A_scaled : PowerSeries (LaurentSeries ℤ)) * colFactorPS b 1).coeff ρ).coeff
          ((β : ℤ) * r) := by
    rw [colFactorPS_eq_scaled_mul_geom hβ, ← mul_assoc, Finset.mul_sum, map_sum,
      HahnSeries.coeff_sum, Finset.sum_eq_single 0]
    · simp [laurentMonomial_zero]
    · intro u hu hu0
      have hu_lt : u < β := Finset.mem_range.mp hu
      have hnot_dvd : ¬ ((β : ℤ) ∣ (u : ℤ) * (b : ℤ)) := by
        intro hdvd
        have hdvd_nat : β ∣ u * b := Int.ofNat_dvd.mp (by exact_mod_cast hdvd)
        have hdvd_u : β ∣ u := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
        exact hu0 (Nat.eq_zero_of_dvd_of_lt hdvd_u hu_lt)
      let G : PowerSeries (LaurentSeries ℤ) :=
        (A_scaled : PowerSeries (LaurentSeries ℤ)) * colFactorPS (β * b) β
      have hG_scale : ∀ q : ℕ, ∃ g : LaurentSeries ℤ, G.coeff q = f g := by
        intro q
        have hG_eq : G = PowerSeries.map f
            ((P : PowerSeries (LaurentSeries ℤ)) * colFactorPS b β) := by
          dsimp only [G, A_scaled]
          rw [map_mul, ← powerSeries_map_colFactorPS_scale hβ]
          congr 1
          ext n
          rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
            Polynomial.coeff_map]
        rw [hG_eq, PowerSeries.coeff_map]
        exact ⟨_, rfl⟩
      by_cases hu_le : u ≤ ρ
      · have hρ_split : ρ = (ρ - u) + u := (Nat.sub_add_cancel hu_le).symm
        have hcoeff_u :
            (G * (PowerSeries.C (laurentMonomial ((u : ℤ) * (b : ℤ))) *
              PowerSeries.X ^ u)).coeff ρ =
              G.coeff (ρ - u) * laurentMonomial ((u : ℤ) * (b : ℤ)) := by
          have hassoc :
              G * (PowerSeries.C (laurentMonomial ((u : ℤ) * (b : ℤ))) * PowerSeries.X ^ u) =
                PowerSeries.X ^ u *
                  (G * PowerSeries.C (laurentMonomial ((u : ℤ) * (b : ℤ)))) := by
            ring
          rw [hassoc]
          conv_lhs => rw [hρ_split]
          rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mul_C]
        rw [hcoeff_u, coeff_mul_laurentMonomial]
        obtain ⟨g, hg⟩ := hG_scale (ρ - u)
        rw [hg]
        refine laurentScaleHom_coeff_eq_zero_of_not_dvd hβ g ?_
        rintro ⟨k, hk⟩
        apply hnot_dvd
        refine ⟨r - k, ?_⟩
        linarith
      · have hzero_ps :
            (G * (PowerSeries.C (laurentMonomial ((u : ℤ) * (b : ℤ))) *
              PowerSeries.X ^ u)).coeff ρ = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun pq hpq ↦ ?_
          have hpq' : pq.1 + pq.2 = ρ := by simpa using hpq
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, mul_zero]
        rw [hzero_ps, HahnSeries.coeff_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hβ) hnot
  let y0 : LaurentSeries ℤ := laurentMonomial (-(b : ℤ))
  let monicLin : Polynomial (LaurentSeries ℤ) := Polynomial.X - Polynomial.C y0
  have hmonic : monicLin.Monic := Polynomial.monic_X_sub_C y0
  let Q0 : Polynomial (LaurentSeries ℤ) := A_scaled /ₘ monicLin
  let Q : Polynomial (LaurentSeries ℤ) := Q0 * Polynomial.C (-laurentMonomial (-(b : ℤ)))
  have hdiv_poly :
      A_scaled =
        Q * (1 - Polynomial.C (laurentMonomial (b : ℤ)) * Polynomial.X) +
          Polynomial.C (A_scaled.eval y0) := by
    have hrem : A_scaled %ₘ monicLin = Polynomial.C (A_scaled.eval y0) :=
      Polynomial.modByMonic_X_sub_C_eq_C_eval A_scaled y0
    have hdm : A_scaled = monicLin * Q0 + Polynomial.C (A_scaled.eval y0) := by
      have h := (Polynomial.modByMonic_add_div A_scaled monicLin).symm
      rwa [hrem, add_comm] at h
    have hlin :
        monicLin =
          Polynomial.C (-laurentMonomial (-(b : ℤ))) *
            (1 - Polynomial.C (laurentMonomial (b : ℤ)) * Polynomial.X) := by
      dsimp only [monicLin, y0]
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, laurentMonomial_neg_mul,
        map_neg Polynomial.C 1, Polynomial.C_1, sub_eq_add_neg, Polynomial.C_neg]
      ring
    conv_lhs => rw [hdm, hlin]
    dsimp only [Q]
    ring
  have hQ_coeff : ((Q : PowerSeries (LaurentSeries ℤ)).coeff ρ) = 0 := by
    rw [Polynomial.coeff_coe]
    by_cases hQ0 : Q0 = 0
    · simp [Q, hQ0]
    · have hA_deg : A_scaled.natDegree < β :=
        lt_of_le_of_lt Polynomial.natDegree_map_le hdeg
      have hdeg_mul : (monicLin * Q0).natDegree = 1 + Q0.natDegree := by
        rw [Polynomial.natDegree_mul'
          (by rw [hmonic.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0),
          Polynomial.natDegree_X_sub_C]
      have hdeg_le : (monicLin * Q0).natDegree ≤ A_scaled.natDegree := by
        have hdm := Polynomial.modByMonic_add_div A_scaled monicLin
        have hrem_deg : (A_scaled %ₘ monicLin).natDegree ≤ 0 := by
          rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.natDegree_C]
        have hlt_rem : (A_scaled %ₘ monicLin).natDegree < (monicLin * Q0).natDegree := by
          rw [hdeg_mul]; omega
        rw [← hdm, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_rem]
      have hQ_deg : Q.natDegree ≤ Q0.natDegree := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hstep3 :
      (((A_scaled : PowerSeries (LaurentSeries ℤ)) * colFactorPS b 1).coeff ρ).coeff
          ((β : ℤ) * r) =
        (A_scaled.eval y0).coeff ((β : ℤ) * r - (b : ℤ) * (ρ : ℤ)) := by
    have hps_eq :
        (A_scaled : PowerSeries (LaurentSeries ℤ)) * colFactorPS b 1 =
          (Q : PowerSeries (LaurentSeries ℤ)) +
            PowerSeries.C (A_scaled.eval y0) * colFactorPS b 1 := by
      conv_lhs => rw [hdiv_poly]
      rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, add_mul, mul_assoc]
      congr 1
      have h1 :
          ((1 - Polynomial.C (laurentMonomial (b : ℤ)) * Polynomial.X :
            Polynomial (LaurentSeries ℤ)) : PowerSeries (LaurentSeries ℤ)) *
            colFactorPS b 1 = 1 := by
        have h := oneSubColFactorPS_mul_colFactorPS (b := b) (β := 1) (Or.inr Nat.zero_lt_one)
        simpa using h
      rw [h1, mul_one]
    rw [hps_eq, map_add, hQ_coeff, zero_add, PowerSeries.coeff_C_mul,
      coeff_colFactorPS_of_pos Nat.zero_lt_one ρ,
      ite_eq_left_iff.mpr fun h ↦ absurd (one_dvd ρ) h, Nat.div_one,
      coeff_mul_laurentMonomial]
    congr 1
    ring
  rw [hstep1, hstep2, hstep3]

private theorem coeff_eval_scaled_cayleyNumPoly {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) {i : Fin m} (hβ : 0 < D 1 i) :
    (Polynomial.map (laurentScaleHom hβ) (cayleyNumPoly D i)).eval
        (laurentMonomial (-(D 0 i : ℤ))) =
      cayleyPiInv D i := by
  let bi : ℤ := (D 0 i : ℤ)
  let βi : ℕ := D 1 i
  let f := laurentScaleHom hβ
  let y0 : LaurentSeries ℤ := laurentMonomial (-bi)
  let box := Fintype.piFinset fun _ : {j : Fin m // j ≠ i} ↦ Finset.range βi
  have heval_sum :
      (Polynomial.map f (cayleyNumPoly D i)).eval y0 =
        f (cayleyPiInv D i) *
          ∑ K ∈ box, laurentMonomial (∑ j, (K j : ℤ) * cayleyGenVec D i j) := by
    rw [cayleyNumPoly_def, Polynomial.map_mul, Polynomial.map_C,
      sum_cayleyNumCoeffPoly_eq_box D hβ, Polynomial.map_sum, Polynomial.eval_mul,
      Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, laurentScaleHom_laurentMonomial]
    dsimp only [y0]
    rw [laurentMonomial_pow, ← laurentMonomial_add]
    congr 1
    have hdiv_mod : (∑ j, K j * D 1 j.1) =
        βi * ((∑ j, K j * D 1 j.1) / βi) + (∑ j, K j * D 1 j.1) % βi :=
      (Nat.div_add_mod _ _).symm
    have hdiv_mod_z : (∑ j, (K j : ℤ) * (D 1 j.1 : ℤ)) =
        (βi : ℤ) * (((∑ j, K j * D 1 j.1) / βi : ℕ) : ℤ) +
          (((∑ j, K j * D 1 j.1) % βi : ℕ) : ℤ) := by
      exact_mod_cast hdiv_mod
    have hexp : (βi : ℤ) * coeffShiftX D i K +
        (((∑ j, K j * D 1 j.1) % βi : ℕ) : ℤ) * (-bi) =
        ∑ j, (K j : ℤ) * cayleyGenVec D i j := by
      rw [coeffShiftX_def]
      dsimp only [bi, βi]
      simp_rw [cayleyGenVec_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have h1 : ∑ j : {j : Fin m // j ≠ i}, (βi : ℤ) * ((K j : ℤ) * (D 0 j.1 : ℤ)) =
          ∑ j : {j : Fin m // j ≠ i}, (K j : ℤ) * ((D 0 j.1 : ℤ) * (D 1 i : ℤ)) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [βi]; ring
      have h2 : ∑ j : {j : Fin m // j ≠ i}, (K j : ℤ) * ((D 0 i : ℤ) * (D 1 j.1 : ℤ)) =
          (D 0 i : ℤ) * ∑ j : {j : Fin m // j ≠ i}, (K j : ℤ) * (D 1 j.1 : ℤ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]
      dsimp only [βi] at hdiv_mod_z
      have h0 : (∑ j : {j : Fin m // j ≠ i}, (K j : ℤ) * ((D 0 j.1 : ℤ) * (D 1 i : ℤ))) =
          ∑ x : {j : Fin m // j ≠ i}, (K x : ℤ) * ((D 0 x.1 : ℤ) * (D 1 i : ℤ)) := rfl
      rw [h0, hdiv_mod_z]
      ring
    exact hexp
  have hprod_box :
      (∑ K ∈ box, laurentMonomial (∑ j, (K j : ℤ) * cayleyGenVec D i j)) =
        ∏ j : {j : Fin m // j ≠ i},
          ∑ k ∈ Finset.range βi, (laurentMonomial (cayleyGenVec D i j)) ^ k := by
    have hterm_eq : ∀ K : {j : Fin m // j ≠ i} → ℕ,
        laurentMonomial (∑ j, (K j : ℤ) * cayleyGenVec D i j) =
          ∏ j : {j : Fin m // j ≠ i}, (laurentMonomial (cayleyGenVec D i j)) ^ (K j) := by
      intro K
      induction (Finset.univ : Finset {j : Fin m // j ≠ i}) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj, laurentMonomial_add,
          ← laurentMonomial_pow, ih]
    simp_rw [hterm_eq]
    exact (Finset.prod_univ_sum (fun j ↦ Finset.range βi)
      (fun j k ↦ (laurentMonomial (cayleyGenVec D i j)) ^ k)).symm
  have hpi_mul :
      cayleyPi D i * ∑ K ∈ box, laurentMonomial (∑ j, (K j : ℤ) * cayleyGenVec D i j) =
        f (cayleyPi D i) := by
    rw [hprod_box, cayleyPi_def, ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [oneSubLaurent_def, one_sub_mul_geom_sum_ring, laurentMonomial_pow]
    dsimp only [f, βi]
    rw [map_sub, map_one, laurentScaleHom_laurentMonomial]
  have hf_inv : f (cayleyPi D i) * f (cayleyPiInv D i) = 1 := by
    rw [← map_mul, cayleyPi_mul_cayleyPiInv hnc i, map_one]
  calc
    (Polynomial.map f (cayleyNumPoly D i)).eval y0
      = f (cayleyPiInv D i) *
          ∑ K ∈ box, laurentMonomial (∑ j, (K j : ℤ) * cayleyGenVec D i j) := heval_sum
    _ = (cayleyPiInv D i * cayleyPi D i) *
          (f (cayleyPiInv D i) *
            ∑ K ∈ box, laurentMonomial (∑ j, (K j : ℤ) * cayleyGenVec D i j)) := by
        rw [cayleyPiInv_mul_cayleyPi hnc i, one_mul]
    _ = cayleyPiInv D i *
          ((cayleyPi D i * ∑ K ∈ box, laurentMonomial (∑ j, (K j : ℤ) * cayleyGenVec D i j)) *
            f (cayleyPiInv D i)) := by ring
    _ = cayleyPiInv D i * ((f (cayleyPi D i) * f (cayleyPiInv D i))) := by rw [hpi_mul]
    _ = cayleyPiInv D i := by rw [hf_inv, mul_one]

/-- **Compact Cayley column-collapse lemma** (, ,
–): when the columns of `D` are pairwise noncollinear and
column `i` satisfies $0 < \beta_i$, $\gcd(b_i, \beta_i) = 1$, $0 \le \rho$, and
$\beta_i < \rho + 2$, the generalized contribution $\bar{W}^2_i(\mathbf{s})$ collapses to the
single classical Cayley term $W^2_i(\mathbf{s}) = W(r\beta_i - b_i\rho, \mathbf{d}_i)$. -/
theorem generalTerm_eq_cayleyTerm_of_coprime {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) {i : Fin m} (hβ : 0 < D 1 i)
    (hcop : Nat.Coprime (D 0 i) (D 1 i)) {s : Fin 2 → ℤ} (hρ : 0 ≤ s 1)
    (hbound : (D 1 i : ℤ) < s 1 + 2) :
    generalTerm D s i = cayleyTerm D s i := by
  let ρ : ℕ := (s 1).toNat
  have hρ_cast : (ρ : ℤ) = s 1 := Int.toNat_of_nonneg hρ
  have hdeg : (cayleyNumPoly D i).natDegree < D 1 i := by
    rw [cayleyNumPoly_def]
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hβ, fun jy hjy ↦ ?_⟩
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    exact Finset.mem_range.mp hjy
  have hbound' : (D 1 i : ℤ) < (ρ : ℤ) + 2 := by omega
  rw [← coeff_cayleyTermPS_eq_generalTerm hnc hβ hρ,
    coeff_poly_colFactorPS_of_coprime (cayleyNumPoly D i) hβ hcop hdeg (s 0) ρ hbound',
    coeff_eval_scaled_cayleyNumPoly hnc hβ, coeff_cayleyPiInv hnc i, cayleyTerm_def]
  congr 1
  rw [cayleyTarget_eq, ← hρ_cast]
  ring

/-- **Compact Cayley Reduction Theorem**: for $m \ge 1$,
when `IsCayleyApplicable D s` holds and $0 \le \rho$, the double partition function reduces to a
sum of $m$ single scalar partition terms:
$$W(\mathbf{s}, \mathbf{D}) = \sum_{i=1}^m W^2_i(\mathbf{s}) =
\sum_{i=1}^m W(L_i, \mathbf{d}_i).$$ -/
theorem doublePartition_eq_sum_cayleyTerm {m : ℕ} (hm : 1 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    {s : Fin 2 → ℤ} (happ : IsCayleyApplicable D s) (hρ : 0 ≤ s 1) :
    (doublePartition D s : ℤ) = ∑ i : Fin m, cayleyTerm D s i := by
  rcases happ with ⟨hnc, hcol⟩
  rw [doublePartition_eq_sum_generalTerm hm hnc (fun i ↦ (hcol i).2.1) hρ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact generalTerm_eq_cayleyTerm_of_coprime hnc (hcol i).2.1 (hcol i).2.2.1 hρ (hcol i).2.2.2

/-- **Mixed Cayley and Generalized Double Partition Reduction Theorem** (,
lines 979–982): for $m \ge 1$, pairwise noncollinear columns with $\beta_i > 0$, $0 \le \rho$, and
any subset `S` of columns satisfying $\gcd(b_i, \beta_i) = 1$ and $\beta_i < \rho + 2$,
$$W(\mathbf{s}, \mathbf{D}) = \sum_{i \in S} W^2_i(\mathbf{s}) +
\sum_{j \notin S} \bar{W}^2_j(\mathbf{s}).$$ -/
theorem doublePartition_eq_mixed_sum {m : ℕ} (hm : 1 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) (hβ : ∀ i, 0 < D 1 i) {s : Fin 2 → ℤ} (hρ : 0 ≤ s 1)
    (S : Finset (Fin m))
    (hS : ∀ i ∈ S, Nat.Coprime (D 0 i) (D 1 i) ∧ (D 1 i : ℤ) < s 1 + 2) :
    (doublePartition D s : ℤ) =
      (∑ i ∈ S, cayleyTerm D s i) + (∑ i ∈ Finset.univ \ S, generalTerm D s i) := by
  rw [doublePartition_eq_sum_generalTerm hm hnc hβ hρ,
    ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact generalTerm_eq_cayleyTerm_of_coprime hnc (hβ i) (hS i hi).1 hρ (hS i hi).2

end CompactCayleyReduction

/-! ### Section 2.3 & Section 4.5: Row-Swap Duality and Zero-Column Difference Formula -/

section RowSwapDuality

/-- Exchange the two rows of a $2 \times m$ generator matrix. -/
def swapRows {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) : Matrix (Fin 2) (Fin m) ℕ :=
  ![D 1, D 0]

/-- Entry evaluation of `swapRows`. -/
@[simp]
theorem swapRows_apply {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (r : Fin 2) (i : Fin m) :
    swapRows D r i = if r = 0 then D 1 i else D 0 i := by
  fin_cases r <;> rfl

/-- Exchange the two coordinates of a target vector $\mathbf{s} = (r, \rho)^T$. -/
def swapVec (s : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![s 1, s 0]

/-- Entry evaluation of `swapVec`. -/
@[simp]
theorem swapVec_apply (s : Fin 2 → ℤ) (r : Fin 2) :
    swapVec s r = if r = 0 then s 1 else s 0 := by
  fin_cases r <;> rfl

/-- Exchanging both rows of `D` and coordinates of `s` preserves `doublePartition`. -/
theorem doublePartition_swapRows {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) :
    doublePartition (swapRows D) (swapVec s) = doublePartition D s := by
  rw [doublePartition_def, doublePartition_def, vectorPartition_def, vectorPartition_def]
  congr 1
  ext x
  simp only [mem_vectorPartitionSet_iff]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · fin_cases r
    · simpa using h 1
    · simpa using h 0
  · fin_cases r
    · simpa using h 1
    · simpa using h 0

/-- Exchanging rows negates the Cayley reduced target $L_i$. -/
theorem cayleyTarget_swapRows {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) (i : Fin m) :
    cayleyTarget (swapRows D) (swapVec s) i = -cayleyTarget D s i := by
  simp only [cayleyTarget_eq, swapRows_apply, swapVec_apply, ↓reduceIte, one_ne_zero]
  ring

/-- Exchanging rows negates the Cayley reduced generator vector $\mathbf{d}_i$. -/
theorem cayleyGenVec_swapRows {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (j : {j : Fin m // j ≠ i}) :
    cayleyGenVec (swapRows D) i j = -cayleyGenVec D i j := by
  simp only [cayleyGenVec_apply, swapRows_apply, ↓reduceIte, one_ne_zero]
  ring

/-- Exchanging rows preserves pairwise noncollinearity of columns. -/
theorem isPairwiseNoncollinear_swapRows {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) :
    IsPairwiseNoncollinear (swapRows D) := by
  intro i j
  rw [cayleyGenVec_swapRows]
  exact neg_ne_zero.mpr (hnc i j)

/-- Exchanging rows transforms $W^2_i(\mathbf{s})$ into $W(-L_i, -\mathbf{d}_i)$. -/
theorem cayleyTerm_swapRows {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) (i : Fin m) :
    cayleyTerm (swapRows D) (swapVec s) i =
      signedScalarPartition (fun j ↦ -cayleyGenVec D i j) (-cayleyTarget D s i) := by
  rw [cayleyTerm_def, cayleyTarget_swapRows]
  congr 1
  ext j
  exact cayleyGenVec_swapRows D i j

/-- **Dual row-elimination Cayley Reduction Theorem**: eliminating the
first row instead of the second yields
$$W(\mathbf{s}, \mathbf{D}) = \sum_{i=1}^m W(-L_i, -\mathbf{d}_i).$$ -/
theorem doublePartition_eq_sum_cayleyTerm_swap {m : ℕ} (hm : 1 ≤ m)
    {D : Matrix (Fin 2) (Fin m) ℕ} (hnc : IsPairwiseNoncollinear D)
    (hcol : ∀ i : Fin m, 0 < D 0 i ∧ 0 < D 1 i ∧ Nat.Coprime (D 0 i) (D 1 i))
    {s : Fin 2 → ℤ} (hr : 0 ≤ s 0) (hbound : ∀ i : Fin m, (D 0 i : ℤ) < s 0 + 2) :
    (doublePartition D s : ℤ) =
      ∑ i : Fin m, signedScalarPartition (fun j ↦ -cayleyGenVec D i j) (-cayleyTarget D s i) := by
  have happ : IsCayleyApplicable (swapRows D) (swapVec s) := by
    refine ⟨isPairwiseNoncollinear_swapRows hnc, fun i ↦ ?_⟩
    simp only [swapRows_apply, swapVec_apply, ↓reduceIte, one_ne_zero]
    exact ⟨(hcol i).2.1, (hcol i).1, (hcol i).2.2.symm, hbound i⟩
  have hs1 : 0 ≤ swapVec s 1 := by simp [hr]
  rw [← doublePartition_swapRows D s, doublePartition_eq_sum_cayleyTerm hm happ hs1]
  refine Finset.sum_congr rfl fun i _ ↦ cayleyTerm_swapRows D s i

/-- **Dropping a zero-second-row column in double partition reduction**: for $m \ge 2$, when
column `i₀` has $b_{i_0} > 0$ and $\beta_{i_0} = 0$,
and all other columns $j \ne i_0$ satisfy $\beta_j > 0$, $\gcd(b_j, \beta_j) = 1$, and
$\beta_j < \rho + 2$, column `i₀` drops out completely:
$$W(\mathbf{s}, \mathbf{D}) = \sum_{j \ne i_0} W(L_j, \mathbf{d}_j).$$ -/
theorem doublePartition_drop_beta_zero_col {m : ℕ} (hm : 2 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) {i₀ : Fin m} (hb0 : 0 < D 0 i₀) (hβ0 : D 1 i₀ = 0)
    {s : Fin 2 → ℤ} (hρ : 0 ≤ s 1)
    (hother : ∀ j : Fin m, j ≠ i₀ →
      0 < D 1 j ∧ Nat.Coprime (D 0 j) (D 1 j) ∧ (D 1 j : ℤ) < s 1 + 2) :
    (doublePartition D s : ℤ) =
      ∑ j ∈ Finset.univ.erase i₀, cayleyTerm D s j := by
  let e := skipColEquiv i₀
  let D' : Matrix (Fin 2) (Fin (m - 1)) ℕ := fun r k ↦ D r (e k).1
  have hm1 : 1 ≤ m - 1 := by omega
  have hnc' : IsPairwiseNoncollinear D' := fun k1 ⟨k2, hk⟩ ↦
    hnc (e k1).1 ⟨(e k2).1, fun h ↦ hk (e.injective (Subtype.ext h))⟩
  have hβ' : ∀ k : Fin (m - 1), 0 < D' 1 k := fun k ↦ (hother (e k).1 (e k).2).1
  have hcol_all : ∀ j : Fin m, 0 < D 0 j ∨ 0 < D 1 j := fun j ↦
    if hj : j = i₀ then Or.inl (hj ▸ hb0) else Or.inr (hother j hj).1
  let ρ : ℕ := (s 1).toNat
  have hρ_cast : (ρ : ℤ) = s 1 := Int.toNat_of_nonneg hρ
  have hs_eq : s = ![s 0, (ρ : ℤ)] := by
    ext r; fin_cases r <;> simp [hρ_cast]
  have hgf_split :
      doublePartitionGF D =
        PowerSeries.C (invOneSubLaurent (D 0 i₀ : ℤ)) * doublePartitionGF D' := by
    rw [doublePartitionGF_def, doublePartitionGF_def,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ colFactorPS (D 0 j) (D 1 j))
        (Finset.mem_univ i₀), hβ0]
    congr 1
    symm
    refine Finset.prod_bij (fun (k : Fin (m - 1)) _ ↦ (e k).1)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨(e k).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun j hj ↦ ⟨e.symm ⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  have hgf_sum :
      doublePartitionGF D =
        ∑ k : Fin (m - 1),
          ((Polynomial.C (invOneSubLaurent (D 0 i₀ : ℤ)) * cayleyNumPoly D' k :
            Polynomial (LaurentSeries ℤ)) : PowerSeries (LaurentSeries ℤ)) *
            colFactorPS (D' 0 k) (D' 1 k) := by
    rw [hgf_split, doublePartitionGF_eq_sum_cayleyTermPS hm1 hnc' hβ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc]
  have hsum_erase :
      (∑ k : Fin (m - 1), cayleyTerm D s (e k).1) =
        ∑ j ∈ Finset.univ.erase i₀, cayleyTerm D s j := by
    refine Finset.sum_bij (M := ℤ) (s := Finset.univ) (t := Finset.univ.erase i₀)
      (fun (k : Fin (m - 1)) _ ↦ (e k).1)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨(e k).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun j hj ↦ ⟨e.symm ⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  conv_lhs => rw [hs_eq]
  rw [← coeff_doublePartitionGF hcol_all (s 0) ρ, hgf_sum, map_sum, HahnSeries.coeff_sum,
    ← hsum_erase]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_prop := hother (e k).1 (e k).2
  have hdeg : (Polynomial.C (invOneSubLaurent (D 0 i₀ : ℤ)) * cayleyNumPoly D' k).natDegree <
      D' 1 k := by
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [cayleyNumPoly_def]
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hk_prop.1, fun jy hjy ↦ ?_⟩
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    exact Finset.mem_range.mp hjy
  have hbound' : (D' 1 k : ℤ) < (ρ : ℤ) + 2 := by
    dsimp only [D']; omega
  rw [coeff_poly_colFactorPS_of_coprime _ hk_prop.1 hk_prop.2.1 hdeg (s 0) ρ hbound',
    Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    coeff_eval_scaled_cayleyNumPoly hnc' hk_prop.1,
    laurentScaleHom_invOneSubLaurent hk_prop.1 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb0))]
  have hpi_eq :
      invOneSubLaurent ((D' 1 k : ℤ) * (D 0 i₀ : ℤ)) * cayleyPiInv D' k =
        cayleyPiInv D (e k).1 := by
    let j0 : {j : Fin m // j ≠ (e k).1} := ⟨i₀, (e k).2.symm⟩
    have hd_j0 : cayleyGenVec D (e k).1 j0 = (D' 1 k : ℤ) * (D 0 i₀ : ℤ) := by
      rw [cayleyGenVec_apply]
      dsimp only [j0, D']
      rw [hβ0]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      ring
    rw [cayleyPiInv_def, cayleyPiInv_def,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ invOneSubLaurent (cayleyGenVec D (e k).1 j))
        (Finset.mem_univ j0), hd_j0]
    congr 1
    let emb : {l : Fin (m - 1) // l ≠ k} → {j : Fin m // j ≠ (e k).1} := fun l ↦
      ⟨(e l.1).1, fun h ↦ l.2 (e.injective (Subtype.ext h))⟩
    refine Finset.prod_bij (M := LaurentSeries ℤ) (s := Finset.univ) (t := Finset.univ.erase j0)
      (fun l _ ↦ emb l)
      (fun l _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ (e l.1).2 (Subtype.ext_iff.mp h), Finset.mem_univ _⟩)
      (fun a _ b _ (h : emb a = emb b) ↦ by
        dsimp only [emb] at h
        have h' : (e a.1).1 = (e b.1).1 :=
          congrArg (Subtype.val : {j : Fin m // j ≠ (e k).1} → Fin m) h
        exact Subtype.ext (e.injective (Subtype.ext h')))
      (fun j hj ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hj_ne_j0, _⟩ := Finset.mem_erase.mp hj
    have hj_ne_i0 : j.1 ≠ i₀ := fun h ↦ hj_ne_j0 (Subtype.ext h)
    refine ⟨⟨e.symm ⟨j.1, hj_ne_i0⟩, fun h ↦ j.2 (by
      have h1 := congrArg (fun x ↦ (e x).1) h
      simpa using h1)⟩, Finset.mem_univ _, ?_⟩
    ext
    simp [emb]
  rw [hpi_eq, coeff_cayleyPiInv hnc (e k).1, cayleyTerm_def]
  congr 1
  rw [cayleyTarget_eq, ← hρ_cast]
  ring

/-- **Single-zero-column hybrid reduction**: when column `i₀` has
$b_{i_0} = 0$ and $\beta_{i_0} > 0$, while all other columns satisfy $\beta_j > 0$,
$\gcd(b_j, \beta_j) = 1$, and $\beta_j < \rho + 2$,
$$W(\mathbf{s}, \mathbf{D}) = \bar{W}^2_{i_0}(\mathbf{s}) +
\sum_{j \ne i_0} W(L_j, \mathbf{d}_j).$$ -/
theorem doublePartition_single_zero_col {m : ℕ} (hm : 1 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) {i₀ : Fin m} (_hb0 : D 0 i₀ = 0) (hβ0 : 0 < D 1 i₀)
    {s : Fin 2 → ℤ} (hρ : 0 ≤ s 1)
    (hother : ∀ j : Fin m, j ≠ i₀ →
      0 < D 1 j ∧ Nat.Coprime (D 0 j) (D 1 j) ∧ (D 1 j : ℤ) < s 1 + 2) :
    (doublePartition D s : ℤ) =
      generalTerm D s i₀ + ∑ j ∈ Finset.univ.erase i₀, cayleyTerm D s j := by
  have hβ : ∀ j : Fin m, 0 < D 1 j := fun j ↦
    if hj : j = i₀ then hj ▸ hβ0 else (hother j hj).1
  have hS : ∀ j ∈ Finset.univ.erase i₀,
      Nat.Coprime (D 0 j) (D 1 j) ∧ (D 1 j : ℤ) < s 1 + 2 := by
    intro j hj
    have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    exact ⟨(hother j hj_ne).2.1, (hother j hj_ne).2.2⟩
  rw [doublePartition_eq_mixed_sum hm hnc hβ hρ (Finset.univ.erase i₀) hS]
  have hsdiff : Finset.univ \ Finset.univ.erase i₀ = {i₀} := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and,
      Finset.mem_singleton, not_and]
    exact ⟨fun h ↦ Classical.byContradiction fun hne ↦ h hne trivial, fun h hne _ ↦ absurd h hne⟩
  rw [hsdiff, Finset.sum_singleton, add_comm]

/-- **First-row elimination with a zero column**: for $m \ge 2$, when
column `i₀` has $b_{i_0} = 0$ and $\beta_{i_0} > 0$, while all other columns satisfy $b_j > 0$,
$\gcd(b_j, \beta_j) = 1$, and $b_j < r + 2$, eliminating the first row drops column `i₀` and gives
$$W(\mathbf{s}, \mathbf{D}) = \sum_{j \ne i_0} W(-L_j, -\mathbf{d}_j).$$ -/
theorem doublePartition_swapRows_of_b_zero {m : ℕ} (hm : 2 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) {i₀ : Fin m} (hb0 : D 0 i₀ = 0) (hβ0 : 0 < D 1 i₀)
    {s : Fin 2 → ℤ} (hr : 0 ≤ s 0)
    (hother : ∀ j : Fin m, j ≠ i₀ →
      0 < D 0 j ∧ Nat.Coprime (D 0 j) (D 1 j) ∧ (D 0 j : ℤ) < s 0 + 2) :
    (doublePartition D s : ℤ) =
      ∑ j ∈ Finset.univ.erase i₀,
        signedScalarPartition (fun k ↦ -cayleyGenVec D j k) (-cayleyTarget D s j) := by
  have hnc' : IsPairwiseNoncollinear (swapRows D) := isPairwiseNoncollinear_swapRows hnc
  have hb0' : 0 < swapRows D 0 i₀ := by simp [hβ0]
  have hβ0' : swapRows D 1 i₀ = 0 := by simp [hb0]
  have hs1' : 0 ≤ swapVec s 1 := by simp [hr]
  have hother' : ∀ j : Fin m, j ≠ i₀ →
      0 < swapRows D 1 j ∧ Nat.Coprime (swapRows D 0 j) (swapRows D 1 j) ∧
        (swapRows D 1 j : ℤ) < swapVec s 1 + 2 := by
    intro j hj
    simp only [swapRows_apply, swapVec_apply, ↓reduceIte, one_ne_zero]
    exact ⟨(hother j hj).1, (hother j hj).2.1.symm, (hother j hj).2.2⟩
  rw [← doublePartition_swapRows D s,
    doublePartition_drop_beta_zero_col hm hnc' hb0' hβ0' hs1' hother']
  refine Finset.sum_congr rfl fun j _ ↦ cayleyTerm_swapRows D s j

/-- **Alternative expression for zero-column contribution**: comparing second-row and first-row
elimination expresses the zero-column
contribution $\bar{W}^2_{i_0}(\mathbf{s})$ as a difference of complementary scalar partitions:
$$\bar{W}^2_{i_0}(\mathbf{s}) = \sum_{j \ne i_0}
\big[W(-L_j, -\mathbf{d}_j) - W(L_j, \mathbf{d}_j)\big].$$ -/
theorem generalTerm_eq_sum_diff_of_b_zero {m : ℕ} (hm : 2 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) {i₀ : Fin m} (hb0 : D 0 i₀ = 0) (hβ0 : 0 < D 1 i₀)
    {s : Fin 2 → ℤ} (hr : 0 ≤ s 0) (hρ : 0 ≤ s 1)
    (hother : ∀ j : Fin m, j ≠ i₀ →
      0 < D 0 j ∧ 0 < D 1 j ∧ Nat.Coprime (D 0 j) (D 1 j) ∧
        (D 0 j : ℤ) < s 0 + 2 ∧ (D 1 j : ℤ) < s 1 + 2) :
    generalTerm D s i₀ =
      ∑ j ∈ Finset.univ.erase i₀,
        (signedScalarPartition (fun k ↦ -cayleyGenVec D j k) (-cayleyTarget D s j) -
          cayleyTerm D s j) := by
  have h1 := doublePartition_single_zero_col (by omega : 1 ≤ m) hnc hb0 hβ0 hρ
    (fun j hj ↦ ⟨(hother j hj).2.1, (hother j hj).2.2.1, (hother j hj).2.2.2.2⟩)
  have h2 := doublePartition_swapRows_of_b_zero hm hnc hb0 hβ0 hr
    (fun j hj ↦ ⟨(hother j hj).1, (hother j hj).2.2.1, (hother j hj).2.2.2.1⟩)
  rw [Finset.sum_sub_distrib]
  linarith

end RowSwapDuality

end Papers.arxiv_2310_00538
