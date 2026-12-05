module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Chatzakos, Gergely Harcos, Ikuya
   Kaneko, "The Prime Geodesic Theorem in Arithmetic Progressions", arXiv:2309.04186 (v1),
   https://arxiv.org/abs/2309.04186v1 (DOI: https://doi.org/10.1093/imrn/rnae198). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_04186.ElementaryEstimates
public import Papers.arxiv_2309_04186.SmoothedApproximation

/-!
# Prime-Power Geodesic Pieces and $p$-Adic Reductions for `arXiv:2309.04186`

Exact algebraic and $p$-adic reductions of Section 3 of `arXiv:2309.04186` relating
$\Psi_\Gamma(x; p, a)$ to $\Psi_\Gamma^\star(x; p^k, r)$ for an odd prime $p \ge 3$:
non-ramified reductions (`\left(\frac{a^2 - 4}{p}\right) = \pm 1`), ramified piece partition
`psiGammaPiece`, odd/even valuation piece evaluations, split Legendre counts, and geometric series.

## Main declarations

- `psiGamma_eq_mul_psiGammaStar_of_legendre_one`, `psiGamma_eq_mul_psiGammaStar_of_legendre_neg_one`
- `psiGamma_modEq_congr`, `psiGammaPiece`, `psiGammaPiece_def`, `psiGamma_eq_sum_psiGammaPiece`
- `psiGammaPiece_odd_eq`, `psiGammaPiece_even_eq`, `union_filter_legendreSym_two_mul`,
  `card_filter_legendreSym_two_mul_eq_one`, `card_filter_legendreSym_two_mul_eq_neg_one`
- `odd_ramified_coeff_eq`, `even_ramified_coeff_eq`, `sum_ramified_coeff_Icc`,
  `abs_sum_ramified_coeff_sub_le`, `tsum_ramified_coeff_eq`

## Source correspondence

- arXiv:2309.04186v1: Section 3 (lines 326--373), Eqs. (3.1), (3.2).
-/

public section

namespace Papers.arxiv_2309_04186

open Finset
open TauCeti.Multiquadratic

/-! ### Section 1: Legendre Symbol and Fundamental Discriminant Character Bridge -/

private lemma fundChar_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) :
    (fundamentalDiscriminantChar D hD p : ℤ) = legendreSym p D := by
  have hp_odd : Odd p :=
    Nat.odd_iff.mpr ((Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega))
  rw [show (p : ZMod D.natAbs) = ((p : ℤ) : ZMod D.natAbs) from (Int.cast_natCast p).symm,
    fundamentalDiscriminantChar_natCast_eq_jacobiSym hD hp_odd, jacobiSym.legendreSym.to_jacobiSym]

private lemma legendreSym_mul_sq_of_not_dvd {p : ℕ} [Fact p.Prime] (A : ℤ) {c : ℕ}
    (hc : ¬ p ∣ c) : legendreSym p (A * (c : ℤ) ^ 2) = legendreSym p A := by
  have hc0 : ((c : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact hc
  rw [legendreSym.mul, legendreSym.sq_one' p hc0, mul_one]

private lemma legendreSym_congr_modEq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ)]) : legendreSym p a = legendreSym p b := by
  rw [legendreSym.mod p a, legendreSym.mod p b, h]

private lemma discr_sq_sub_four_decomp {t : ℕ} (ht : 3 ≤ t) :
    let δ : ℤ := (t : ℤ) ^ 2 - 4
    1 < fundDiscr δ ∧ Int.IsFundamentalDiscr (fundDiscr δ) ∧ 1 ≤ conductor δ ∧
      δ = fundDiscr δ * (conductor δ : ℤ) ^ 2 :=
  let hpos := sq_sub_four_pos ht; let hmod := sq_sub_four_emod_four t
  let hnsq := not_isSquare_sq_sub_four ht
  ⟨one_lt_fundDiscr hpos hmod hnsq, isFundamentalDiscr_fundDiscr hpos hmod hnsq,
    one_le_conductor hpos hmod hnsq, fundDiscr_mul_conductor_sq hpos hmod hnsq⟩

private lemma zagierLSeries_one_re_mul_of_complex {p : ℕ} {δ : ℤ} {c : ℝ}
    (h : zagierLSeries 1 δ = (c : ℂ) * zagierLSeriesRemoved p 1 δ) :
    (zagierLSeries 1 δ).re = c * (zagierLSeriesRemoved p 1 δ).re := by
  have hr := congrArg Complex.re h; rwa [Complex.re_ofReal_mul] at hr

/-! ### Section 2: Non-Ramified Cases (`a ≢ ±2 (mod p)`) -/

private lemma nonramified_char_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {a : ℤ}
    (hne0 : legendreSym p (a ^ 2 - 4) ≠ 0) {t : ℕ} (ht : 3 ≤ t)
    (htmod : (t : ℤ) ≡ a [ZMOD (p : ℤ)]) :
    let δ : ℤ := (t : ℤ) ^ 2 - 4
    let hD := (discr_sq_sub_four_decomp ht).2.1
    ¬ p ∣ conductor δ ∧
      (fundamentalDiscriminantChar (fundDiscr δ) hD p : ℤ) = legendreSym p (a ^ 2 - 4) := by
  intro δ hD; obtain ⟨_, _, _, hδ⟩ := discr_sq_sub_four_decomp ht
  have hleg_eq := legendreSym_congr_modEq (p := p) ((htmod.pow 2).sub_right 4)
  have hndvd_δ : ¬ (p : ℤ) ∣ δ := fun hdvd ↦ hne0 <| by
    rw [← hleg_eq, (legendreSym.eq_zero_iff p δ).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd δ p).mpr hdvd)]
  have hndvd_l : ¬ p ∣ conductor δ := fun hdvd ↦ hndvd_δ <| by
    change (p : ℤ) ∣ (t : ℤ) ^ 2 - 4; rw [hδ]
    exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hdvd) (by decide)) _
  refine ⟨hndvd_l, ?_⟩
  rw [fundChar_eq_legendreSym hp3 hD, ← hleg_eq]
  conv_rhs => rw [show (t : ℤ) ^ 2 - 4 = fundDiscr δ * (conductor δ : ℤ) ^ 2 from hδ]
  rw [legendreSym_mul_sq_of_not_dvd _ hndvd_l]

private lemma psiGamma_eq_mul_psiGammaStar_aux {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a sgn : ℤ} (hsgn : sgn ≠ 0) (hleg : legendreSym p (a ^ 2 - 4) = sgn)
    {c x : ℝ} (hx : 1 ≤ x)
    (hL : ∀ (D : ℤ) (_ : 1 < D) (hD : Int.IsFundamentalDiscr D) (l : ℕ) (_ : 1 ≤ l)
      (δ : ℤ) (_ : δ = D * (l : ℤ) ^ 2), ¬ p ∣ l →
      (fundamentalDiscriminantChar D hD p : ℤ) = sgn →
      zagierLSeries 1 δ = (c : ℂ) * zagierLSeriesRemoved p 1 δ) :
    psiGamma x p a = c * psiGammaStar x p 1 a := by
  rw [psiGamma_eq_sum_zagierLSeries hx p a, psiGammaStar_def, mul_comm c, mul_assoc]
  congr 1; simp only [pow_one]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  obtain ⟨hD1, hD, hl, hδ⟩ := discr_sq_sub_four_decomp ht3
  obtain ⟨hndvd, hχ⟩ := nonramified_char_eq hp3 (hleg ▸ hsgn) ht3 (Finset.mem_filter.mp ht).2
  rw [zagierLSeries_one_re_mul_of_complex (hL _ hD1 hD _ hl _ hδ hndvd (hχ.trans hleg))]; ring

/-- Non-ramified reduction for `((a^2 - 4) / p) = 1`:
`psiGamma x p a = (p / (p - 1)) * psiGammaStar x p 1 a`. -/
theorem psiGamma_eq_mul_psiGammaStar_of_legendre_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a : ℤ} (hleg : legendreSym p (a ^ 2 - 4) = 1) {x : ℝ} (hx : 1 ≤ x) :
    psiGamma x p a = ((p : ℝ) / ((p : ℝ) - 1)) * psiGammaStar x p 1 a :=
  psiGamma_eq_mul_psiGammaStar_aux hp3 one_ne_zero hleg hx fun _ hD1 hD _ hl _ hδ hndvd hχ ↦ by
    have hz := zagierLSeries_one_eq_of_not_dvd_of_eq_one Fact.out hD1 hD hl hδ hndvd hχ
    rwa [show ((p : ℂ) / ((p : ℂ) - 1)) = (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) by
      push_cast; rfl] at hz

/-- Non-ramified reduction for `((a^2 - 4) / p) = -1`:
`psiGamma x p a = (p / (p + 1)) * psiGammaStar x p 1 a`. -/
theorem psiGamma_eq_mul_psiGammaStar_of_legendre_neg_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a : ℤ} (hleg : legendreSym p (a ^ 2 - 4) = -1) {x : ℝ} (hx : 1 ≤ x) :
    psiGamma x p a = ((p : ℝ) / ((p : ℝ) + 1)) * psiGammaStar x p 1 a :=
  psiGamma_eq_mul_psiGammaStar_aux hp3 (by decide) hleg hx fun _ hD1 hD _ hl _ hδ hndvd hχ ↦ by
    have hz := zagierLSeries_one_eq_of_not_dvd_of_eq_neg_one Fact.out hD1 hD hl hδ hndvd hχ
    rwa [show ((p : ℂ) / ((p : ℂ) + 1)) = (((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) by
      push_cast; rfl] at hz

/-! ### Section 3: Ramified Decomposition into $p$-Adic Valuation Pieces -/

/-- Congruence invariance of `psiGamma x p a` in `a (mod p)`. -/
theorem psiGamma_modEq_congr {x : ℝ} {p : ℕ} {a b : ℤ} (hab : a ≡ b [ZMOD (p : ℤ)]) :
    psiGamma x p a = psiGamma x p b := by
  by_cases hx : 1 ≤ x
  · rw [psiGamma_eq_sum_zagierLSeries hx p a, psiGamma_eq_sum_zagierLSeries hx p b]
    congr 2; ext t; simp only [Finset.mem_filter]
    exact ⟨fun ⟨ht, hta⟩ ↦ ⟨ht, hta.trans hab⟩, fun ⟨ht, htb⟩ ↦ ⟨ht, htb.trans hab.symm⟩⟩
  · simp only [psiGamma_eq_zero_of_lt_one (not_le.mp hx)]

/-- The $k$-th $p$-adic valuation piece $\Psi_\Gamma(x; p, a_0; k)$ restricting
traces $t \in [3, \lfloor X \rfloor]$ to $v_p(t - a_0) = k$. -/
@[expose] noncomputable def psiGammaPiece (x : ℝ) (p : ℕ) (a₀ : ℤ) (k : ℕ) : ℝ :=
  let X := Real.sqrt x + 1 / Real.sqrt x
  2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter
        (fun t : ℕ ↦ ((t : ℤ) - a₀).natAbs.factorization p = k),
    Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeries 1 ((t : ℤ) ^ 2 - 4)).re

/-- Definitional unfolding of `psiGammaPiece`. -/
lemma psiGammaPiece_def (x : ℝ) (p : ℕ) (a₀ : ℤ) (k : ℕ) :
    psiGammaPiece x p a₀ k =
      let X := Real.sqrt x + 1 / Real.sqrt x
      2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter
            (fun t : ℕ ↦ ((t : ℤ) - a₀).natAbs.factorization p = k),
        Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeries 1 ((t : ℤ) ^ 2 - 4)).re := rfl

private lemma sum_Icc_odd_even (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (f (2 * n - 1) + f (2 * n)) = ∑ k ∈ Finset.Icc 1 (2 * N), f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, show 2 * (N + 1) - 1 = 2 * N + 1 by omega,
      show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]; ring

/-- Partition of `psiGamma x p a₀` into odd and even `p`-adic valuation pieces `psiGammaPiece`
for `1 ≤ n ≤ N`, valid whenever `⌊√x + 1/√x⌋₊ + 2 < p ^ (2 * N + 1)`. -/
theorem psiGamma_eq_sum_psiGammaPiece {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) {x : ℝ} (hx : 1 ≤ x) {N : ℕ}
    (hN : ⌊Real.sqrt x + 1 / Real.sqrt x⌋₊ + 2 < p ^ (2 * N + 1)) :
    psiGamma x p a₀ =
      ∑ n ∈ Finset.Icc 1 N,
        (psiGammaPiece x p a₀ (2 * n - 1) + psiGammaPiece x p a₀ (2 * n)) := by
  rw [psiGamma_eq_sum_zagierLSeries hx p a₀]; set X := Real.sqrt x + 1 / Real.sqrt x
  let g : ℕ → ℝ := fun t ↦ Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeries 1 ((t : ℤ) ^ 2 - 4)).re
  let v : ℕ → ℕ := fun t ↦ ((t : ℤ) - a₀).natAbs.factorization p
  have hrhs :
      ∑ n ∈ Finset.Icc 1 N, (psiGammaPiece x p a₀ (2 * n - 1) + psiGammaPiece x p a₀ (2 * n)) =
        2 * ∑ k ∈ Finset.Icc 1 (2 * N),
          ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ v t = k), g t := by
    simp only [psiGammaPiece_def]
    change ∑ n ∈ Finset.Icc 1 N,
        (2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ v t = 2 * n - 1), g t +
          2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ v t = 2 * n), g t) = _
    rw [sum_Icc_odd_even (fun k ↦ 2 * ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t ↦ v t = k), g t),
      ← Finset.mul_sum]
  have hsub :
      (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ a₀ [ZMOD (p : ℤ)]) =
        (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ v t ∈ Finset.Icc 1 (2 * N)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; refine and_congr_right fun ht ↦ ?_
    have hpos : 0 < (t : ℤ) - a₀ := by rcases ha₀ with rfl | rfl <;> omega
    have hv_pos : 0 < ((t : ℤ) - a₀).natAbs := by omega
    have hv_cast : (((t : ℤ) - a₀).natAbs : ℤ) = (t : ℤ) - a₀ := Int.natAbs_of_nonneg hpos.le
    have hfac_lt : v t < 2 * N + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp
      (lt_of_le_of_lt (Nat.le_of_dvd hv_pos (Nat.ordProj_dvd _ p))
        (lt_of_le_of_lt (by rcases ha₀ with rfl | rfl <;> omega) hN))
    have hmod_iff : (t : ℤ) ≡ a₀ [ZMOD (p : ℤ)] ↔ 1 ≤ v t := by
      rw [Int.modEq_comm, Int.modEq_iff_dvd, ← hv_cast, Int.natCast_dvd_natCast,
        hp.dvd_iff_one_le_factorization hv_pos.ne']
    exact ⟨fun h ↦ ⟨hmod_iff.mp h, by omega⟩, fun ⟨h1, _⟩ ↦ hmod_iff.mpr h1⟩
  rw [hrhs]; congr 1
  rw [hsub, ← Finset.sum_fiberwise_of_maps_to (g := v)
    (t := Finset.Icc 1 (2 * N)) (fun _ ht ↦ (Finset.mem_filter.mp ht).2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; congr 1; ext t; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨ht, _⟩, hvk⟩ ↦ ⟨ht, hvk⟩, fun ⟨ht, hvk⟩ ↦ ⟨⟨ht, hvk ▸ hk⟩, hvk⟩⟩

/-! ### Section 4: Odd and Even Valuation Piece Reductions -/

private lemma factorization_eq_iff_exists_modEq {p k : ℕ} (hp : p.Prime)
    {a₀ : ℤ} {t : ℕ} (ht_pos : 0 < (t : ℤ) - a₀) :
    ((t : ℤ) - a₀).natAbs.factorization p = k ↔
      ∃ m ∈ Finset.Icc 1 (p - 1),
        (t : ℤ) ≡ a₀ + (m : ℤ) * (p : ℤ) ^ k [ZMOD (p ^ (k + 1) : ℤ)] := by
  have hn : ((t : ℤ) - a₀).natAbs ≠ 0 := by omega
  have hcast : (((t : ℤ) - a₀).natAbs : ℤ) = (t : ℤ) - a₀ := Int.natAbs_of_nonneg ht_pos.le
  rw [show ((t : ℤ) - a₀).natAbs.factorization p = k ↔
        p ^ k ∣ ((t : ℤ) - a₀).natAbs ∧ ¬ p ^ (k + 1) ∣ ((t : ℤ) - a₀).natAbs by
      rw [hp.pow_dvd_iff_le_factorization hn, hp.pow_dvd_iff_le_factorization hn]; omega]
  constructor
  · rintro ⟨⟨r, hr⟩, hndvd⟩
    have hr_ndvd : ¬ p ∣ r := fun ⟨q, hq⟩ ↦ hndvd ⟨q, by rw [hr, hq, pow_succ]; ring⟩
    refine ⟨r % p, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦
      hr_ndvd (Nat.dvd_of_mod_eq_zero h0), by have := Nat.mod_lt r hp.pos; omega⟩, ?_⟩
    have hnZ : (t : ℤ) - a₀ = (p : ℤ) ^ k * (r : ℤ) := by rw [← hcast, hr]; push_cast; ring
    have hrZ : (r : ℤ) = (p : ℤ) * ((r / p : ℕ) : ℤ) + ((r % p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod r p).symm
    rw [Int.modEq_comm, Int.modEq_iff_dvd]
    exact ⟨((r / p : ℕ) : ℤ), by rw [pow_succ]; linear_combination hnZ + (p : ℤ) ^ k * hrZ⟩
  · rintro ⟨m, hm, hmod⟩; rw [Finset.mem_Icc] at hm
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hsub : (t : ℤ) - a₀ = (p : ℤ) ^ k * ((p : ℤ) * q + (m : ℤ)) := by
      rw [pow_succ] at hq; linarith
    refine ⟨by rw [← Int.natCast_dvd_natCast, hcast]; exact ⟨_, by push_cast; exact hsub⟩,
      fun hpk1 ↦ ?_⟩
    rw [← Int.natCast_dvd_natCast, hcast] at hpk1; obtain ⟨u, hu⟩ := hpk1; push_cast at hu
    have heq := mul_left_cancel₀ (pow_pos (Int.natCast_pos.mpr hp.pos) k).ne'
      (by rw [← hsub, hu, pow_succ]; ring :
        (p : ℤ) ^ k * ((p : ℤ) * q + (m : ℤ)) = (p : ℤ) ^ k * ((p : ℤ) * u))
    have := Nat.le_of_dvd hm.1 (Int.natCast_dvd_natCast.mp ⟨u - q, by linarith⟩); omega

private lemma sum_filter_factorization_eq {p k : ℕ} (hp : p.Prime)
    {a₀ : ℤ} (ha₀ : a₀ ≤ 2) (X : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ (Finset.Icc 3 X).filter
        (fun t : ℕ ↦ ((t : ℤ) - a₀).natAbs.factorization p = k), f t =
      ∑ m ∈ Finset.Icc 1 (p - 1),
        ∑ t ∈ (Finset.Icc 3 X).filter
          (fun t : ℕ ↦ (t : ℤ) ≡ a₀ + (m : ℤ) * (p : ℤ) ^ k [ZMOD (p ^ (k + 1) : ℤ)]), f t := by
  classical
  let S : ℕ → Finset ℕ := fun m ↦ (Finset.Icc 3 X).filter
    (fun t : ℕ ↦ (t : ℤ) ≡ a₀ + (m : ℤ) * (p : ℤ) ^ k [ZMOD (p ^ (k + 1) : ℤ)])
  have hunion :
      (Finset.Icc 3 X).filter (fun t : ℕ ↦ ((t : ℤ) - a₀).natAbs.factorization p = k) =
        (Finset.Icc 1 (p - 1)).biUnion S := by
    ext t; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, S]
    refine ⟨fun ⟨ht, hfac⟩ ↦ ?_, fun ⟨m, hm, ht, hmod⟩ ↦ ?_⟩
    · obtain ⟨m, hm, hmod⟩ := (factorization_eq_iff_exists_modEq hp (by omega)).mp hfac
      exact ⟨m, Finset.mem_Icc.mp hm, ht, hmod⟩
    · exact ⟨ht, (factorization_eq_iff_exists_modEq hp (by omega)).mpr
        ⟨m, Finset.mem_Icc.mpr hm, hmod⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (p - 1) : Set ℕ) S := by
    intro m₁ hm₁ m₂ hm₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [S, Finset.mem_filter] at ht₁ ht₂
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (ht₁.2.symm.trans ht₂.2)
    obtain ⟨r, hr⟩ : (p : ℤ) ∣ (m₂ : ℤ) - (m₁ : ℤ) :=
      ⟨q, mul_left_cancel₀ (pow_pos (Int.natCast_pos.mpr hp.pos) k).ne'
        (by rw [pow_succ] at hq; linarith)⟩
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hpr : (p : ℤ) ≤ |(p : ℤ) * r| := by
        rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hp.pos)]
        exact le_mul_of_one_le_right (Int.natCast_nonneg p) (Int.one_le_abs hr_ne)
      have hlt : |(m₂ : ℤ) - (m₁ : ℤ)| < (p : ℤ) := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      linarith [hr ▸ hpr]
    rw [hr0, mul_zero] at hr; exact hne (by omega)
  rw [hunion, Finset.sum_biUnion hdisj]

private lemma sq_sub_four_factorization_eq {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) {t : ℕ} (ht : 3 ≤ t) (hk : 1 ≤ k)
    (hfac : ((t : ℤ) - a₀).natAbs.factorization p = k) :
    (fundDiscr ((t : ℤ) ^ 2 - 4)).natAbs.factorization p +
        2 * (conductor ((t : ℤ) ^ 2 - 4)).factorization p = k := by
  have hsub_pos : 0 < (t : ℤ) - a₀ := by rcases ha₀ with rfl | rfl <;> omega
  have hadd_pos : 0 < (t : ℤ) + a₀ := by rcases ha₀ with rfl | rfl <;> omega
  have ha4 : a₀ ^ 2 = 4 := by rcases ha₀ with rfl | rfl <;> norm_num
  have hprod : ((t : ℤ) ^ 2 - 4).natAbs = ((t : ℤ) - a₀).natAbs * ((t : ℤ) + a₀).natAbs := by
    rw [← Int.natAbs_mul]; congr 1; linear_combination ha4
  have hp_dvd_sub : p ∣ ((t : ℤ) - a₀).natAbs :=
    (hp.dvd_iff_one_le_factorization (by omega)).mpr (hfac ▸ hk)
  have hp_ndvd_add : ¬ p ∣ ((t : ℤ) + a₀).natAbs := fun hdvd ↦ by
    have hZ4 : (p : ℤ) ∣ 2 * a₀ := by
      simpa [show ((t : ℤ) + a₀) - ((t : ℤ) - a₀) = 2 * a₀ by ring] using
        dvd_sub (Int.natCast_dvd.mpr hdvd) (Int.natCast_dvd.mpr hp_dvd_sub)
    have hp4 : p ∣ 2 ^ 2 := by
      rw [← Int.natCast_dvd_natCast]
      rcases ha₀ with rfl | rfl <;> [exact hZ4; simpa using dvd_neg.mpr hZ4]
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hp4); omega
  have hfac_δ : ((t : ℤ) ^ 2 - 4).natAbs.factorization p = k := by
    rw [hprod, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hfac,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_add, add_zero]
  obtain ⟨_, _, _, hδ⟩ := discr_sq_sub_four_decomp ht
  have hnat : ((t : ℤ) ^ 2 - 4).natAbs =
      (fundDiscr ((t : ℤ) ^ 2 - 4)).natAbs * conductor ((t : ℤ) ^ 2 - 4) ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hδ
  rw [← hfac_δ, hnat, Nat.factorization_mul (Int.natAbs_ne_zero.mpr (by linarith))
    (pow_ne_zero 2 (by omega)), Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

private lemma sum_range_inv_pow_eq {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((p : ℝ) ^ j)⁻¹ = (1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpn0 : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hp0
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (p : ℝ)⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hgeom := geom_sum_eq hp1 n; simp only [inv_pow] at hgeom
  rw [hgeom, zpow_neg, zpow_natCast,
    div_eq_div_iff (sub_ne_zero.mpr hp1) (sub_ne_zero.mpr hp1.symm)]
  field_simp [hp0, hpn0]; ring

private lemma zagierLSeries_one_re_of_val_eq {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {t : ℕ} (ht3 : 3 ≤ t) {χ : ℤ}
    (hl_fac : (conductor ((t : ℤ) ^ 2 - 4)).factorization p = n)
    (hχ : (fundamentalDiscriminantChar (fundDiscr ((t : ℤ) ^ 2 - 4))
      (discr_sq_sub_four_decomp ht3).2.1 p : ℤ) = χ) :
    (zagierLSeries 1 ((t : ℤ) ^ 2 - 4)).re =
      ((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
          (p : ℝ) ^ (-(n : ℤ)) / (1 - (χ : ℝ) * (p : ℝ)⁻¹)) *
        (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re := by
  obtain ⟨hD1, hD, hl, hδ⟩ := discr_sq_sub_four_decomp ht3
  have hz := zagierLSeries_one_eq_mul_zagierLSeriesRemoved hp hD1 hD hl hδ
  have hχC : ((fundamentalDiscriminantChar (fundDiscr ((t : ℤ) ^ 2 - 4)) hD).ringHomComp
      (Int.castRingHom ℂ) p) = (χ : ℂ) := by simp [hχ]
  rw [hχC, hl_fac] at hz
  have hcoefC : ((∑ j ∈ Finset.range n, ((p : ℂ) ^ j)⁻¹) +
        ((p : ℂ) ^ n)⁻¹ * (1 - (χ : ℂ) / (p : ℂ))⁻¹) =
      (((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
        (p : ℝ) ^ (-(n : ℤ)) / (1 - (χ : ℝ) * (p : ℝ)⁻¹) : ℝ) : ℂ) := by
    rw [← sum_range_inv_pow_eq (by omega) n]; push_cast
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  rw [hcoefC] at hz; exact zagierLSeries_one_re_mul_of_complex hz

private lemma sum_filter_modEq_psiGammaStar {p k : ℕ} (S : Finset ℕ) (x c : ℝ) (a₀ : ℤ)
    (hc : ∀ m ∈ S, ∀ t ∈ (Finset.Icc 3 ⌊Real.sqrt x + 1 / Real.sqrt x⌋₊).filter
        (fun t : ℕ ↦ (t : ℤ) ≡ a₀ + (m : ℤ) * (p : ℤ) ^ k [ZMOD (p ^ (k + 1) : ℤ)]),
        (zagierLSeries 1 ((t : ℤ) ^ 2 - 4)).re =
          c * (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re) :
    2 * ∑ m ∈ S, ∑ t ∈ (Finset.Icc 3 ⌊Real.sqrt x + 1 / Real.sqrt x⌋₊).filter
        (fun t : ℕ ↦ (t : ℤ) ≡ a₀ + (m : ℤ) * (p : ℤ) ^ k [ZMOD (p ^ (k + 1) : ℤ)]),
        Real.sqrt ((t : ℝ) ^ 2 - 4) * (zagierLSeries 1 ((t : ℤ) ^ 2 - 4)).re =
      c * ∑ m ∈ S, psiGammaStar x p (k + 1) (a₀ + (m : ℤ) * (p : ℤ) ^ k) := by
  simp only [psiGammaStar_def]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [hc m hm t ht]; ring

/-- Odd valuation piece reduction (arXiv:2309.04186v1, Section 3):
`psiGammaPiece x p a₀ (2 * n - 1)` equals `((1 - p^(-n)) / (1 - p⁻¹))` times the sum of
`psiGammaStar x p (2 * n) (a₀ + m * p^(2 * n - 1))` over `1 ≤ m ≤ p - 1`. -/
theorem psiGammaPiece_odd_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    psiGammaPiece x p a₀ (2 * n - 1) =
      ((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹)) *
        ∑ m ∈ Finset.Icc 1 (p - 1),
          psiGammaStar x p (2 * n) (a₀ + (m : ℤ) * (p : ℤ) ^ (2 * n - 1)) := by
  have ha₀_le : a₀ ≤ 2 := by rcases ha₀ with rfl | rfl <;> omega
  have hk_succ : (2 * n - 1) + 1 = 2 * n := by omega
  rw [psiGammaPiece_def]; dsimp only; rw [sum_filter_factorization_eq hp ha₀_le]
  rw [show 2 * n = (2 * n - 1) + 1 from hk_succ.symm]
  refine sum_filter_modEq_psiGammaStar (Finset.Icc 1 (p - 1)) x _ a₀ fun m hm t ht ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at ht
  have ht_pos : 0 < (t : ℤ) - a₀ := by rcases ha₀ with rfl | rfl <;> omega
  have hfac := (factorization_eq_iff_exists_modEq hp (k := 2 * n - 1) ht_pos).mpr
    ⟨m, hm, hk_succ ▸ ht.2⟩
  obtain ⟨_, hD, _, _⟩ := discr_sq_sub_four_decomp ht.1.1
  have hval := sq_sub_four_factorization_eq hp hp3 ha₀ ht.1.1 (by omega) hfac
  have hD_le := fundDiscr_odd_fac_le_one hD (by linarith) hp (by omega)
  have hp_dvd_D : (p : ℤ) ∣ fundDiscr ((t : ℤ) ^ 2 - 4) := Int.natCast_dvd.mpr
    ((hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr (by linarith))).mpr (by omega))
  have hχ0 : fundamentalDiscriminantChar (fundDiscr ((t : ℤ) ^ 2 - 4)) hD p = 0 := by
    have : Fact p.Prime := ⟨hp⟩; rw [fundChar_eq_legendreSym hp3 hD]
    exact (legendreSym.eq_zero_iff p _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_D)
  rw [zagierLSeries_one_re_of_val_eq hp hp3 ht.1.1 (n := n - 1) (χ := 0) (by omega) (by simp [hχ0])]
  congr 1
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3]
  have h1p : 1 - (p : ℝ)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
  rw [show (-(n - 1 : ℕ) : ℤ) = 1 - (n : ℤ) by omega,
    show (-(n : ℤ)) = 1 - (n : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hp0, zpow_neg_one,
    Int.cast_zero, zero_mul, sub_zero, div_one]
  field_simp [hp0, hp1, h1p]; ring

/-! ### Section 5: Even Valuation Pieces and Split Legendre Counting -/

private lemma sum_Icc_legendreSym_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ m ∈ Finset.Icc 1 (p - 1), legendreSym p (m : ℤ) = 0 := by
  have hp : p.Prime := Fact.out
  have hzero : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 :=
    quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hbij :
      ∑ m ∈ Finset.Icc 1 (p - 1), legendreSym p (m : ℤ) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) x := by
    refine Finset.sum_bij (fun m _ ↦ (m : ZMod p)) ?_ ?_ ?_ (fun m _ ↦ by simp [legendreSym])
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact Finset.mem_erase.mpr
        ⟨fun h0 ↦ by have := Nat.le_of_dvd hm.1 ((ZMod.natCast_eq_zero_iff m p).mp h0); omega,
          Finset.mem_univ _⟩
    · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    · intro x hx; rw [Finset.mem_erase] at hx
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦
        hx.1 (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
      exact ⟨x.val, Finset.mem_Icc.mpr ⟨hx_pos, by have := ZMod.val_lt x; omega⟩,
        ZMod.natCast_zmod_val x⟩
  have hsplit := Finset.add_sum_erase Finset.univ (quadraticChar (ZMod p))
    (Finset.mem_univ (0 : ZMod p))
  rw [hzero, quadraticChar_zero, zero_add] at hsplit; rw [hbij, hsplit]

private lemma two_mul_a₀_mul_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) {m : ℕ} (hm : m ∈ Finset.Icc 1 (p - 1)) :
    ((2 * a₀ * (m : ℤ) : ℤ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out; rw [Finset.mem_Icc] at hm
  have ha0 : ((2 * a₀ : ℤ) : ZMod p) ≠ 0 := fun h ↦ by
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have hp4 : p ∣ 2 ^ 2 := by
      rw [← Int.natCast_dvd_natCast]
      rcases ha₀ with rfl | rfl <;> [exact hdvd; simpa using dvd_neg.mpr hdvd]
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hp4); omega
  have hm0 : ((m : ℤ) : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd hm.1 (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h))
    omega
  rw [Int.cast_mul]; exact mul_ne_zero ha0 hm0

/-- Every `m ∈ [1, p - 1]` satisfies `legendreSym p (2 * a₀ * m) = 1` or `-1`. -/
theorem union_filter_legendreSym_two_mul {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) :
    (Finset.Icc 1 (p - 1)).filter (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = 1) ∪
      (Finset.Icc 1 (p - 1)).filter (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = -1) =
        Finset.Icc 1 (p - 1) := by
  ext m; simp only [Finset.mem_union, Finset.mem_filter]
  refine ⟨by rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm, fun hm ↦ ?_⟩
  rcases legendreSym.eq_one_or_neg_one p (two_mul_a₀_mul_ne_zero_zmod hp3 ha₀ hm) with h | h
  · exact Or.inl ⟨hm, h⟩
  · exact Or.inr ⟨hm, h⟩

private lemma card_filter_legendreSym_two_mul_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) :
    ((Finset.Icc 1 (p - 1)).filter
        (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = 1)).card = (p - 1) / 2 ∧
      ((Finset.Icc 1 (p - 1)).filter
        (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = -1)).card = (p - 1) / 2 := by
  let S_pos := (Finset.Icc 1 (p - 1)).filter (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = 1)
  let S_neg := (Finset.Icc 1 (p - 1)).filter (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = -1)
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hcard_sum : S_pos.card + S_neg.card = p - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, union_filter_legendreSym_two_mul hp3 ha₀,
      Nat.card_Icc]; omega
  have hsum_zero : ∑ m ∈ Finset.Icc 1 (p - 1), legendreSym p (2 * a₀ * (m : ℤ)) = 0 := by
    simp_rw [legendreSym.mul]; rw [← Finset.mul_sum, sum_Icc_legendreSym_eq_zero hp3, mul_zero]
  have hsum_diff :
      ∑ m ∈ Finset.Icc 1 (p - 1), legendreSym p (2 * a₀ * (m : ℤ)) =
        (S_pos.card : ℤ) - (S_neg.card : ℤ) := by
    conv_lhs => rw [← union_filter_legendreSym_two_mul hp3 ha₀]
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl fun m hm ↦ (Finset.mem_filter.mp hm).2,
      Finset.sum_congr rfl fun m hm ↦ (Finset.mem_filter.mp hm).2]; simp; ring
  change S_pos.card = (p - 1) / 2 ∧ S_neg.card = (p - 1) / 2; exact ⟨by omega, by omega⟩

/-- Half of `m ∈ [1, p - 1]` satisfy `legendreSym p (2 * a₀ * m) = 1`. -/
theorem card_filter_legendreSym_two_mul_eq_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) :
    ((Finset.Icc 1 (p - 1)).filter
        (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = 1)).card = (p - 1) / 2 :=
  (card_filter_legendreSym_two_mul_eq hp3 ha₀).1

/-- Half of `m ∈ [1, p - 1]` satisfy `legendreSym p (2 * a₀ * m) = -1`. -/
theorem card_filter_legendreSym_two_mul_eq_neg_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) :
    ((Finset.Icc 1 (p - 1)).filter
        (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = -1)).card = (p - 1) / 2 :=
  (card_filter_legendreSym_two_mul_eq hp3 ha₀).2

private lemma even_piece_term_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) {n : ℕ} (hn : 1 ≤ n) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (p - 1)) {t : ℕ} (ht3 : 3 ≤ t)
    (htmod : (t : ℤ) ≡ a₀ + (m : ℤ) * (p : ℤ) ^ (2 * n) [ZMOD (p ^ (2 * n + 1) : ℤ)]) :
    (zagierLSeries 1 ((t : ℤ) ^ 2 - 4)).re =
      ((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
          (p : ℝ) ^ (-(n : ℤ)) / (1 - (legendreSym p (2 * a₀ * (m : ℤ)) : ℝ) * (p : ℝ)⁻¹)) *
        (zagierLSeriesRemoved p 1 ((t : ℤ) ^ 2 - 4)).re := by
  have hp : p.Prime := Fact.out
  have ht_pos : 0 < (t : ℤ) - a₀ := by rcases ha₀ with rfl | rfl <;> omega
  have hfac := (factorization_eq_iff_exists_modEq hp ht_pos).mpr ⟨m, hm, htmod⟩
  obtain ⟨_, hD, _, hδ⟩ := discr_sq_sub_four_decomp ht3
  have hval := sq_sub_four_factorization_eq hp hp3 ha₀ ht3 (by omega) hfac
  have hD_le := fundDiscr_odd_fac_le_one hD (by linarith) hp (by omega)
  have hl_fac : (conductor ((t : ℤ) ^ 2 - 4)).factorization p = n := by omega
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp htmod.symm
  set r : ℤ := (p : ℤ) * q + (m : ℤ)
  have ht_eq : (t : ℤ) = a₀ + (p : ℤ) ^ (2 * n) * r := by
    rw [pow_succ] at hq; dsimp only [r]; linear_combination hq
  have ha4 : a₀ ^ 2 = 4 := by rcases ha₀ with rfl | rfl <;> norm_num
  have hδ_fac : (t : ℤ) ^ 2 - 4 =
      (p : ℤ) ^ (2 * n) * (2 * a₀ * r + (p : ℤ) ^ (2 * n) * r ^ 2) := by rw [ht_eq, ← ha4]; ring
  set c_l : ℕ := conductor ((t : ℤ) ^ 2 - 4) / p ^ n
  have hl_eq : conductor ((t : ℤ) ^ 2 - 4) = p ^ n * c_l :=
    (Nat.mul_div_cancel' (hl_fac ▸ Nat.ordProj_dvd _ p)).symm
  have hndvd_cl : ¬ p ∣ c_l := by
    dsimp only [c_l]; rw [← hl_fac]; exact Nat.not_dvd_ordCompl hp (by omega)
  have hδ_cl : (t : ℤ) ^ 2 - 4 =
      (p : ℤ) ^ (2 * n) * (fundDiscr ((t : ℤ) ^ 2 - 4) * (c_l : ℤ) ^ 2) := by
    conv_lhs => rw [hδ, hl_eq]
    push_cast; rw [pow_mul]; ring
  have hDcl_eq := mul_left_cancel₀ (pow_ne_zero (2 * n) (Int.natCast_ne_zero.mpr hp.ne_zero))
    (hδ_cl.symm.trans hδ_fac)
  have hmod_D :
      fundDiscr ((t : ℤ) ^ 2 - 4) * (c_l : ℤ) ^ 2 ≡ 2 * a₀ * (m : ℤ) [ZMOD (p : ℤ)] := by
    rw [hDcl_eq, Int.modEq_iff_dvd]
    obtain ⟨u, hu⟩ : (p : ℤ) ∣ (p : ℤ) ^ (2 * n) := dvd_pow_self (p : ℤ) (by omega)
    exact ⟨-(2 * a₀ * q + u * r ^ 2), by dsimp only [r]; rw [hu]; ring⟩
  exact zagierLSeries_one_re_of_val_eq hp hp3 ht3 hl_fac (by
    rw [fundChar_eq_legendreSym hp3 hD, ← legendreSym_mul_sq_of_not_dvd _ hndvd_cl,
      legendreSym_congr_modEq hmod_D])

/-- Even valuation piece reduction (arXiv:2309.04186v1, Section 3):
splits `psiGammaPiece x p a₀ (2 * n)` into the `legendreSym = 1` and `legendreSym = -1` sums
of `psiGammaStar x p (2 * n + 1)`. -/
theorem psiGammaPiece_even_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a₀ : ℤ} (ha₀ : a₀ = 2 ∨ a₀ = -2) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    psiGammaPiece x p a₀ (2 * n) =
      ((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
          (p : ℝ) ^ (-(n : ℤ)) / (1 - (p : ℝ)⁻¹)) *
        (∑ m ∈ (Finset.Icc 1 (p - 1)).filter
            (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = 1),
          psiGammaStar x p (2 * n + 1) (a₀ + (m : ℤ) * (p : ℤ) ^ (2 * n))) +
      ((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
          (p : ℝ) ^ (-(n : ℤ)) / (1 + (p : ℝ)⁻¹)) *
        (∑ m ∈ (Finset.Icc 1 (p - 1)).filter
            (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = -1),
          psiGammaStar x p (2 * n + 1) (a₀ + (m : ℤ) * (p : ℤ) ^ (2 * n))) := by
  have hp : p.Prime := Fact.out; have ha₀_le : a₀ ≤ 2 := by rcases ha₀ with rfl | rfl <;> omega
  let S_pos := (Finset.Icc 1 (p - 1)).filter (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = 1)
  let S_neg := (Finset.Icc 1 (p - 1)).filter (fun m : ℕ ↦ legendreSym p (2 * a₀ * (m : ℤ)) = -1)
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  rw [psiGammaPiece_def]; dsimp only; rw [sum_filter_factorization_eq hp ha₀_le]
  conv_lhs => rw [← union_filter_legendreSym_two_mul hp3 ha₀, Finset.sum_union hdisj, mul_add]
  congr 1
  · refine sum_filter_modEq_psiGammaStar S_pos x _ a₀ fun m hm t ht ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hev := even_piece_term_eq hp3 ha₀ hn (Finset.mem_filter.mp hm).1 ht.1.1 ht.2
    rwa [(Finset.mem_filter.mp hm).2, Int.cast_one, one_mul] at hev
  · refine sum_filter_modEq_psiGammaStar S_neg x _ a₀ fun m hm t ht ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hev := even_piece_term_eq hp3 ha₀ hn (Finset.mem_filter.mp hm).1 ht.1.1 ht.2
    rw [(Finset.mem_filter.mp hm).2, Int.cast_neg, Int.cast_one] at hev
    simpa [sub_eq_add_neg, neg_mul, one_mul] using hev

/-! ### Section 6: Coefficient Simplifications and Geometric Series (Section 3) -/

/-- Exact algebraic simplification for the odd ramified piece main-term coefficient
(`\label{eq6}`). -/
theorem odd_ramified_coeff_eq {p : ℕ} (hp3 : 3 ≤ p) (n : ℕ) :
    ((p : ℝ) - 1) / (p : ℝ) ^ (2 * n) * ((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹)) =
      (p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp1' : 1 - (p : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ (by linarith)))
  rw [show (1 - (2 * n : ℤ)) = 1 + (-(2 * (n : ℤ))) by ring,
    show (1 - (3 * n : ℤ)) = 1 + (-(3 * (n : ℤ))) by ring,
    zpow_add₀ hp0, zpow_add₀ hp0, zpow_one, zpow_neg, zpow_neg, zpow_neg,
    show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
    show (3 * (n : ℤ)) = ((3 * n : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, zpow_natCast, zpow_natCast,
    show (p : ℝ) ^ (3 * n) = (p : ℝ) ^ (2 * n) * (p : ℝ) ^ n by rw [← pow_add]; ring_nf]
  field_simp [hp0, hp1, hp1']

/-- Exact algebraic simplification for the even ramified piece main-term coefficient
(`\label{eq7}`). -/
theorem even_ramified_coeff_eq {p : ℕ} (hp3 : 3 ≤ p) (n : ℕ) :
    ((p : ℝ) - 1) / (2 * (p : ℝ) ^ (2 * n + 1)) *
        (((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
            (p : ℝ) ^ (-(n : ℤ)) / (1 - (p : ℝ)⁻¹)) +
          ((1 - (p : ℝ) ^ (-(n : ℤ))) / (1 - (p : ℝ)⁻¹) +
            (p : ℝ) ^ (-(n : ℤ)) / (1 + (p : ℝ)⁻¹))) =
      (p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1m : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp1p : (p : ℝ) + 1 ≠ 0 := by linarith
  have h1m : 1 - (p : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ (by linarith)))
  have h1p : 1 + (p : ℝ)⁻¹ ≠ 0 := by positivity
  rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast,
    show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
    show (3 * n : ℤ) = ((3 * n : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, zpow_natCast,
    show (p : ℝ) ^ (2 * n + 1) = (p : ℝ) ^ (2 * n) * (p : ℝ) by rw [pow_succ],
    show (p : ℝ) ^ (3 * n) = (p : ℝ) ^ (2 * n) * (p : ℝ) ^ n by rw [← pow_add]; ring_nf]
  field_simp [hp0, hp1m, hp1p, h1m, h1p]; ring

/-- Exact closed-form partial sum for the ramified geometric series
(arXiv:2309.04186v1, Section 3). -/
theorem sum_ramified_coeff_Icc {p : ℕ} (hp3 : 3 ≤ p) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        (((p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ))) +
          ((p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1))) =
      (p : ℝ) / ((p : ℝ) ^ 2 - 1) - (p : ℝ) ^ (-(2 * N : ℤ)) / ((p : ℝ) - 1) +
        (p : ℝ) ^ (-(3 * N : ℤ)) / ((p : ℝ) ^ 2 - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1m : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp1p : (p : ℝ) + 1 ≠ 0 := by linarith
  have hp2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]
    simp only [mul_zero, CharP.cast_eq_zero, neg_zero, zpow_zero]; field_simp [hp1m, hp2]; ring
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih,
      show (1 - (2 * ((N + 1 : ℕ) : ℤ))) = 1 + (-(2 * (N : ℤ))) + (-2 : ℤ) by push_cast; ring,
      show (1 - (3 * ((N + 1 : ℕ) : ℤ))) = 1 + (-(3 * (N : ℤ))) + (-3 : ℤ) by push_cast; ring,
      show (-(2 * ((N + 1 : ℕ) : ℤ))) = (-(2 * (N : ℤ))) + (-2 : ℤ) by push_cast; ring,
      show (-(3 * ((N + 1 : ℕ) : ℤ))) = (-(3 * (N : ℤ))) + (-3 : ℤ) by push_cast; ring,
      zpow_add₀ hp0, zpow_add₀ hp0, zpow_add₀ hp0, zpow_add₀ hp0,
      zpow_add₀ hp0, zpow_add₀ hp0, zpow_one,
      show (p : ℝ) ^ (-2 : ℤ) = ((p : ℝ) ^ 2)⁻¹ by norm_num [zpow_neg],
      show (p : ℝ) ^ (-3 : ℤ) = ((p : ℝ) ^ 3)⁻¹ by norm_num [zpow_neg]]
    field_simp [hp0, hp1m, hp1p, hp2]; ring

/-- Finite-truncation error bound for the ramified geometric series:
the partial sum over `1 ≤ n ≤ N` differs from `p / (p^2 - 1)` by at most `p^(-2N)`. -/
theorem abs_sum_ramified_coeff_sub_le {p : ℕ} (hp3 : 3 ≤ p) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N,
        (((p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ))) +
          ((p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1))) -
      (p : ℝ) / ((p : ℝ) ^ 2 - 1)| ≤ (p : ℝ) ^ (-(2 * N : ℤ)) := by
  rw [sum_ramified_coeff_Icc hp3 N]
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hpow_le : (p : ℝ) ^ (-(3 * N : ℤ)) ≤ (p : ℝ) ^ (-(2 * N : ℤ)) := by
    rw [zpow_neg, zpow_neg,
      show (3 * N : ℤ) = ((3 * N : ℕ) : ℤ) by push_cast; ring,
      show (2 * N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have hterm2_le : (p : ℝ) ^ (-(3 * N : ℤ)) / ((p : ℝ) ^ 2 - 1) ≤
      (p : ℝ) ^ (-(2 * N : ℤ)) / ((p : ℝ) - 1) :=
    div_le_div₀ (by positivity) hpow_le (by linarith) (by nlinarith)
  rw [show ((p : ℝ) / ((p : ℝ) ^ 2 - 1) - (p : ℝ) ^ (-(2 * N : ℤ)) / ((p : ℝ) - 1) +
        (p : ℝ) ^ (-(3 * N : ℤ)) / ((p : ℝ) ^ 2 - 1)) - (p : ℝ) / ((p : ℝ) ^ 2 - 1) =
      -((p : ℝ) ^ (-(2 * N : ℤ)) / ((p : ℝ) - 1) -
        (p : ℝ) ^ (-(3 * N : ℤ)) / ((p : ℝ) ^ 2 - 1)) by ring,
    abs_neg, abs_of_nonneg (sub_nonneg.mpr hterm2_le)]
  exact (sub_le_self _ (div_nonneg (by positivity) (by nlinarith))).trans
    (div_le_self (by positivity) (by linarith))

/-- Infinite geometric series evaluation (arXiv:2309.04186v1, Section 3):
`∑' n ≥ 1, (p^(1 - 2n) - p^(1 - 3n) + p^(-2n) - p^(-3n) / (p + 1)) = p / (p^2 - 1)`. -/
theorem tsum_ramified_coeff_eq {p : ℕ} (hp3 : 3 ≤ p) :
    ∑' n : ℕ, (if 1 ≤ n then
        ((p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ))) +
          ((p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1))
      else 0) = (p : ℝ) / ((p : ℝ) ^ 2 - 1) := by
  let f : ℕ → ℝ := fun n ↦ if 1 ≤ n then
    ((p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ))) +
      ((p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1)) else 0
  have hp_ge : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hinv_lt : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hinv_nn : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
  have h_part : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), f n =
      ∑ n ∈ Finset.Icc 1 N,
        (((p : ℝ) ^ (1 - (2 * n : ℤ)) - (p : ℝ) ^ (1 - (3 * n : ℤ))) +
          ((p : ℝ) ^ (-(2 * n : ℤ)) - (p : ℝ) ^ (-(3 * n : ℤ)) / ((p : ℝ) + 1))) := by
    intro N; induction N with
    | zero => simp [f]
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]; simp [f]
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]; split_ifs with hn1
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
      have h1 := zpow_le_zpow_right₀ hp1 (by omega : 1 - (3 * n : ℤ) ≤ 1 - (2 * n : ℤ))
      have h2 := (div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (p : ℝ) + 1)).trans
        (zpow_le_zpow_right₀ hp1 (by omega : -(3 * n : ℤ) ≤ -(2 * n : ℤ)))
      linarith
    · rfl
  have h_tend : Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) Filter.atTop
      (nhds ((p : ℝ) / ((p : ℝ) ^ 2 - 1))) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt)) ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩; rw [Real.dist_eq, h_part N]
    have hpow : (p : ℝ) ^ (-(2 * N : ℤ)) = (((p : ℝ) ^ 2)⁻¹) ^ N := by
      rw [zpow_neg, show (2 * N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_pow, ← pow_mul, mul_comm]
    have hN₀' := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hinv_nn N)] at hN₀'
    exact (abs_sum_ramified_coeff_sub_le hp3 N).trans_lt (hpow ▸ hN₀')
  exact (hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mpr h_tend |>.tsum_eq

end Papers.arxiv_2309_04186
