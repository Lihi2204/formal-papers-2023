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
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.PowerSeries.Cartier

import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Exponential Multisection, `p`-Integrality, and Mod-`p` Reduction

Formalization (under standard Lean axioms) of the $p$-multisection of the exponential and
Artin–Hasse series, the cyclotomic multisection identity $e_p(X)\,\mathrm{AH}(X^p)^{1/p} =
\sum_{p \mid k} u_k X^k$, $p$-adic integrality of $e_p(X)\,\mathrm{AH}(X^p)^{1/p}$ and
$e_p(X)\,e_p(-X)$ for odd primes $p$, and the general mod-$p$ reduction bridge for Marina
Avitabile and Sandro Mattarei, *The Artin-Hasse series and Laguerre polynomials modulo a prime*,
`arXiv:2308.14736`.

## Main declarations

* **Power-series multisection & Cartier API**: `map_cartier_powerSeries`, `expPMultisectionQ`,
  `expPMultisectionQ_eq_expand`, `expPMultisectionQ_eq_expand_cartier`,
  `rescale_neg_one_expPMultisectionQ_eq_expand`, `artinHasseMultisectionQ`,
  `artinHasseMultisectionQ_eq_expand_cartier`.
* **Cyclotomic series multisection**: `sum_rescale_isPrimitiveRoot`,
  `map_expPMultisectionQ_eq_inv_smul_sum_rescale`, `expPMultisectionQ_mul_artinHasseTailExpQ`,
  `expPMultisectionQ_mul_rescale_neg_one`.
* **$p$-adic integrality and mod-$p$ reduction**: `padicArtinHasseMultisection`,
  `map_algebraMap_padicArtinHasseMultisection`, `map_toZMod_padicArtinHasseMultisection`,
  `map_toZMod_padicArtinHasseMultisection_mul_rescale_neg_one`,
  `map_algebraMap_padicArtinHasseMultisection_eq_exp_mul_tailExp`,
  `map_algebraMap_padicArtinHasseMultisection_mul_rescale_neg_one`,
  `norm_padic_le_one_and_toZMod_of_map_eq`,
  `norm_coeff_expPMultisectionQ_mul_artinHasseTailExpQ_padic_le_one`,
  `not_dvd_coeff_expPMultisectionQ_mul_artinHasseTailExpQ_den`,
  `toZMod_expPMultisectionQ_mul_artinHasseTailExpQ`,
  `norm_coeff_expPMultisectionQ_mul_rescale_neg_one_padic_le_one`,
  `not_dvd_coeff_expPMultisectionQ_mul_rescale_neg_one_den`,
  `toZMod_expPMultisectionQ_mul_rescale_neg_one`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Proposition 3 (lines 235–249) and Section 3 (lines 457–502): series multisection
    `e_p(X) = (1/p) ∑_{ω^p = 1} exp(ωX)`, factorization
    `e_p(X) AH(X^p)^{1/p} = ∑_{p ∣ k} u_k X^k`, odd-prime simplification
    `e_p(X) e_p(-X) = (∑_{p ∣ k} u_k X^k)(∑_{p ∣ k} u_k (-X)^k)`, $p$-integrality in `ℤ_[p]⟦X⟧`,
    and mod-$p$ reduction.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2308_14736

/-! ### Multisection Series and Cartier API -/

/-- `PowerSeries.map` commutes with `PowerSeries.cartier`. -/
theorem map_cartier_powerSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (q r : ℕ) (F : PowerSeries R) :
    PowerSeries.map f (PowerSeries.cartier R q r F) =
      PowerSeries.cartier S q r (PowerSeries.map f F) := by
  ext n; simp

/-- The $p$-multisection of the exponential series,
$e_p(X) = \sum_{p \mid k} X^k / k! \in \mathbb{Q}⟦X⟧$. -/
noncomputable def expPMultisectionQ (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if p ∣ k then (k ! : ℚ)⁻¹ else 0

/-- Definitional unfolding of `expPMultisectionQ`. -/
theorem expPMultisectionQ_def (p : ℕ) :
    expPMultisectionQ p = PowerSeries.mk fun k ↦ if p ∣ k then (k ! : ℚ)⁻¹ else 0 := by
  rfl

/-- Coefficient formula for `expPMultisectionQ`. -/
@[simp, grind =]
theorem coeff_expPMultisectionQ (p k : ℕ) :
    (expPMultisectionQ p).coeff k = if p ∣ k then (k ! : ℚ)⁻¹ else 0 := by
  rw [expPMultisectionQ_def, PowerSeries.coeff_mk]

/-- Constant term of `expPMultisectionQ` is `1`. -/
@[simp]
theorem constantCoeff_expPMultisectionQ (p : ℕ) : (expPMultisectionQ p).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expPMultisectionQ]
  simp

/-- Expansion representation `e_p(X) = ∑_{s=0}^∞ X^{sp} / (sp)!`. -/
theorem expPMultisectionQ_eq_expand {p : ℕ} (hp : p ≠ 0) :
    expPMultisectionQ p = PowerSeries.expand p hp (PowerSeries.mk fun s ↦ ((s * p)! : ℚ)⁻¹) := by
  ext k; rw [coeff_expPMultisectionQ, PowerSeries.coeff_expand]
  split_ifs with h
  · rw [PowerSeries.coeff_mk, Nat.div_mul_cancel h]
  · rfl

/-- Expansion representation `e_p(X)` via the residue-zero Cartier component of `exp ℚ`. -/
theorem expPMultisectionQ_eq_expand_cartier {p : ℕ} (hp : p ≠ 0) :
    expPMultisectionQ p =
      PowerSeries.expand p hp (PowerSeries.cartier ℚ p 0 (PowerSeries.exp ℚ)) := by
  rw [expPMultisectionQ_eq_expand hp]
  congr 1
  ext s
  simp [mul_comm]

/-- Expansion representation `e_p(-X) = ∑_{r=0}^∞ (-X)^{rp} / (rp)!`. -/
theorem rescale_neg_one_expPMultisectionQ_eq_expand {p : ℕ} (hp : p ≠ 0) :
    PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p) =
      PowerSeries.expand p hp (PowerSeries.mk fun r ↦ (-1 : ℚ) ^ (r * p) / ((r * p)! : ℚ)) := by
  ext k; rw [PowerSeries.coeff_rescale, coeff_expPMultisectionQ, PowerSeries.coeff_expand]
  split_ifs with h
  · rw [PowerSeries.coeff_mk, Nat.div_mul_cancel h, div_eq_mul_inv]
  · simp

/-- The $p$-multisection of the Artin–Hasse series,
$\sum_{p \mid k} u_k X^k \in \mathbb{Q}⟦X⟧$. -/
noncomputable def artinHasseMultisectionQ (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if p ∣ k then Dwork.artinHasseCoeff p k else 0

/-- Definitional unfolding of `artinHasseMultisectionQ`. -/
theorem artinHasseMultisectionQ_def (p : ℕ) :
    artinHasseMultisectionQ p =
      PowerSeries.mk fun k ↦ if p ∣ k then Dwork.artinHasseCoeff p k else 0 := by
  rfl

/-- Coefficient formula for `artinHasseMultisectionQ`. -/
@[simp, grind =]
theorem coeff_artinHasseMultisectionQ (p k : ℕ) :
    (artinHasseMultisectionQ p).coeff k = if p ∣ k then Dwork.artinHasseCoeff p k else 0 := by
  rw [artinHasseMultisectionQ_def, PowerSeries.coeff_mk]

/-- Constant term of `artinHasseMultisectionQ` is `1`. -/
@[simp]
theorem constantCoeff_artinHasseMultisectionQ (p : ℕ) :
    (artinHasseMultisectionQ p).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_artinHasseMultisectionQ]
  simp

/-- Expansion representation `artinHasseMultisectionQ p` via the residue-zero Cartier component
of `Dwork.artinHasseSeries p`. -/
theorem artinHasseMultisectionQ_eq_expand_cartier {p : ℕ} (hp : p ≠ 0) :
    artinHasseMultisectionQ p =
      PowerSeries.expand p hp (PowerSeries.cartier ℚ p 0 (Dwork.artinHasseSeries p)) := by
  ext k; rw [coeff_artinHasseMultisectionQ, PowerSeries.coeff_expand]
  split_ifs with h
  · rw [PowerSeries.coeff_cartier, add_zero, Dwork.coeff_artinHasseSeries, Nat.mul_div_cancel' h]
  · rfl

/-! ### Cyclotomic Series Multisection Identity -/

/-- General multisection by a primitive `p`-th root of unity `ζ` in a `ℚ`-algebra field `K`:
`∑ a : Fin p, rescale (ζ ^ a) (map ι f) = p • map ι (expand p (cartier ℚ p 0 f))`. -/
theorem sum_rescale_isPrimitiveRoot {p : ℕ} (hp : p ≠ 0) {K : Type*} [Field K] [Algebra ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (f : PowerSeries ℚ) :
    ∑ a : Fin p, PowerSeries.rescale (ζ ^ (a : ℕ)) (PowerSeries.map (algebraMap ℚ K) f) =
      (p : K) • PowerSeries.map (algebraMap ℚ K)
        (PowerSeries.expand p hp (PowerSeries.cartier ℚ p 0 f)) := by
  ext k
  rw [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_map, PowerSeries.coeff_expand]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map, ← pow_mul, ← Finset.sum_mul]
  rw [show (∑ a : Fin p, ζ ^ ((a : ℕ) * k)) = ∑ a : Fin p, (ζ ^ k) ^ (a : ℕ) from
    Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, pow_mul]]
  rw [hζ.sum_pow_pow_eq k, smul_eq_mul]
  split_ifs with hk
  · rw [PowerSeries.coeff_cartier, add_zero, Nat.mul_div_cancel' hk]
  · simp

/-- Cyclotomic expression for `e_p(X)`:
`e_p(X) = (1/p) ∑_{a < p} exp(ζ^a X)` over any `ℚ`-algebra field containing a primitive `p`-th
root of unity (`G_x_.tex`, Section 3). -/
theorem map_expPMultisectionQ_eq_inv_smul_sum_rescale {p : ℕ} (hp : p ≠ 0)
    {K : Type*} [Field K] [Algebra ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    PowerSeries.map (algebraMap ℚ K) (expPMultisectionQ p) =
      (p : K)⁻¹ • ∑ a : Fin p, PowerSeries.rescale (ζ ^ (a : ℕ)) (PowerSeries.exp K) := by
  have hpK : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ K), ← map_zero (algebraMap ℚ K)]
    exact (RingHom.injective (algebraMap ℚ K)).ne (Nat.cast_ne_zero.mpr hp)
  have hsum := sum_rescale_isPrimitiveRoot hp hζ (PowerSeries.exp ℚ)
  rw [PowerSeries.map_exp, ← expPMultisectionQ_eq_expand_cartier hp] at hsum
  rw [hsum, smul_smul, inv_mul_cancel₀ hpK, one_smul]

/-- **Multisection product identity**: `e_p(X) * AH(X^p)^{1/p} = ∑_{p ∣ k} u_k X^k` in `ℚ⟦X⟧`
(`G_x_.tex`, Section 3). -/
theorem expPMultisectionQ_mul_artinHasseTailExpQ (p : ℕ) [hp : Fact p.Prime] :
    expPMultisectionQ p * artinHasseTailExpQ p = artinHasseMultisectionQ p := by
  let ι : ℚ →+* CyclotomicField p ℚ := algebraMap ℚ (CyclotomicField p ℚ)
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ :=
    (CyclotomicField.isCyclotomicExtension p ℚ).exists_isPrimitiveRoot
      (Set.mem_singleton p) hp.out.ne_zero
  have htail : ∀ a : Fin p,
      PowerSeries.rescale (ζ ^ (a : ℕ)) (PowerSeries.map ι (artinHasseTailExpQ p)) =
        PowerSeries.map ι (artinHasseTailExpQ p) := by
    intro a
    rw [artinHasseTailExpQ_eq_expand hp.out.one_lt, PowerSeries.map_expand,
      PowerSeries.rescale_expand]
    have hpow : (ζ ^ (a : ℕ)) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hpow, PowerSeries.rescale_one, RingHom.id_apply]
  have hsum :
      ∑ a : Fin p, PowerSeries.rescale (ζ ^ (a : ℕ))
          (PowerSeries.map ι (Dwork.artinHasseSeries p)) =
        (∑ a : Fin p, PowerSeries.rescale (ζ ^ (a : ℕ))
          (PowerSeries.map ι (PowerSeries.exp ℚ))) *
          PowerSeries.map ι (artinHasseTailExpQ p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [artinHasseSeries_eq_exp_mul_tailExp hp.out.one_lt, map_mul, map_mul, htail a]
  rw [sum_rescale_isPrimitiveRoot hp.out.ne_zero hζ (Dwork.artinHasseSeries p),
    sum_rescale_isPrimitiveRoot hp.out.ne_zero hζ (PowerSeries.exp ℚ),
    ← artinHasseMultisectionQ_eq_expand_cartier hp.out.ne_zero,
    ← expPMultisectionQ_eq_expand_cartier hp.out.ne_zero,
    smul_mul_assoc, ← map_mul] at hsum
  have hpK : (p : CyclotomicField p ℚ) ≠ 0 := by
    rw [← map_natCast ι, ← map_zero ι]
    exact ι.injective.ne (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hmap : PowerSeries.map ι (artinHasseMultisectionQ p) =
      PowerSeries.map ι (expPMultisectionQ p * artinHasseTailExpQ p) :=
    smul_right_injective (PowerSeries (CyclotomicField p ℚ)) hpK hsum
  ext k
  have hk := congrArg (PowerSeries.coeff k) hmap
  simp only [PowerSeries.coeff_map] at hk
  exact (ι.injective hk).symm

/-- **Odd-prime simplification**: for an odd prime `p` (`p ≠ 2`),
`e_p(X) * e_p(-X) = (∑_{p ∣ k} u_k X^k) * (∑_{p ∣ k} u_k (-X)^k)` in `ℚ⟦X⟧`
(`G_x_.tex`, Section 3). -/
theorem expPMultisectionQ_mul_rescale_neg_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    expPMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p) =
      artinHasseMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (artinHasseMultisectionQ p) := by
  have hpos := expPMultisectionQ_mul_artinHasseTailExpQ p
  have hneg := congrArg (PowerSeries.rescale (-1 : ℚ)) hpos
  rw [map_mul] at hneg
  have hmul := congrArg₂ (· * ·) hpos hneg
  have htail := artinHasseTailExpQ_mul_rescale_neg_one (hp.out.odd_of_ne_two hp2) hp.out.one_lt
  calc
    expPMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p)
        = (expPMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p)) *
            (artinHasseTailExpQ p * PowerSeries.rescale (-1 : ℚ) (artinHasseTailExpQ p)) := by
          rw [htail, mul_one]
    _ = (expPMultisectionQ p * artinHasseTailExpQ p) *
          (PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p) *
            PowerSeries.rescale (-1 : ℚ) (artinHasseTailExpQ p)) := by ring
    _ = artinHasseMultisectionQ p *
          PowerSeries.rescale (-1 : ℚ) (artinHasseMultisectionQ p) := hmul

/-! ### $p$-Adic Integrality and Mod-$p$ Reduction -/

/-- The $p$-adic integer multisection series
$\sum_{n=0}^\infty u_{np} X^{np} \in \mathbb{Z}_p⟦X⟧$. -/
noncomputable def padicArtinHasseMultisection (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries ℤ_[p] :=
  PowerSeries.expand p hp.out.ne_zero (PowerSeries.cartier ℤ_[p] p 0 (padicArtinHasseSeries p))

/-- Definitional unfolding of `padicArtinHasseMultisection`. -/
theorem padicArtinHasseMultisection_def (p : ℕ) [hp : Fact p.Prime] :
    padicArtinHasseMultisection p =
      PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.cartier ℤ_[p] p 0 (padicArtinHasseSeries p)) := by
  rfl

/-- Coefficient formula for `padicArtinHasseMultisection`. -/
@[simp, grind =]
theorem coeff_padicArtinHasseMultisection (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (padicArtinHasseMultisection p).coeff k =
      if p ∣ k then padicArtinHasseCoeff p k else 0 := by
  rw [padicArtinHasseMultisection_def, PowerSeries.coeff_expand]
  split_ifs with h
  · rw [PowerSeries.coeff_cartier, add_zero, coeff_padicArtinHasseSeries, Nat.mul_div_cancel' h]
  · rfl

/-- Constant term of `padicArtinHasseMultisection` is `1`. -/
@[simp]
theorem constantCoeff_padicArtinHasseMultisection (p : ℕ) [Fact p.Prime] :
    (padicArtinHasseMultisection p).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_padicArtinHasseMultisection]
  simp

/-- Mapping `padicArtinHasseMultisection p` to `ℚ_[p]⟦X⟧` agrees with
`artinHasseMultisectionQ p`. -/
theorem map_algebraMap_padicArtinHasseMultisection (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (padicArtinHasseMultisection p) =
      PowerSeries.map (algebraMap ℚ ℚ_[p]) (artinHasseMultisectionQ p) := by
  rw [padicArtinHasseMultisection_def, artinHasseMultisectionQ_eq_expand_cartier hp.out.ne_zero,
    PowerSeries.map_expand, PowerSeries.map_expand, map_cartier_powerSeries,
    map_cartier_powerSeries, map_algebraMap_padicArtinHasseSeries]

/-- Reduction of `padicArtinHasseMultisection p` modulo `p` equals
`expand p (cartier (ZMod p) p 0 (artinHasseMod p))`. -/
theorem map_toZMod_padicArtinHasseMultisection (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (padicArtinHasseMultisection p) =
      PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p)) := by
  rw [padicArtinHasseMultisection_def, PowerSeries.map_expand, map_cartier_powerSeries,
    ← artinHasseMod_def]

/-- Reduction of `padicArtinHasseMultisection p * rescale (-1) (padicArtinHasseMultisection p)`
modulo `p`. -/
theorem map_toZMod_padicArtinHasseMultisection_mul_rescale_neg_one (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
        (padicArtinHasseMultisection p *
          PowerSeries.rescale (-1 : ℤ_[p]) (padicArtinHasseMultisection p)) =
      PowerSeries.expand p hp.out.ne_zero (PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p)) *
        PowerSeries.rescale (-1 : ZMod p)
          (PowerSeries.expand p hp.out.ne_zero
            (PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p))) := by
  rw [map_mul, map_rescale_powerSeries, map_neg, map_one, map_toZMod_padicArtinHasseMultisection]

/-- Mapping `padicArtinHasseMultisection p` to `ℚ_[p]⟦X⟧` equals
`expPMultisectionQ p * artinHasseTailExpQ p`. -/
theorem map_algebraMap_padicArtinHasseMultisection_eq_exp_mul_tailExp (p : ℕ) [Fact p.Prime] :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (padicArtinHasseMultisection p) =
      PowerSeries.map (algebraMap ℚ ℚ_[p]) (expPMultisectionQ p * artinHasseTailExpQ p) := by
  rw [expPMultisectionQ_mul_artinHasseTailExpQ, map_algebraMap_padicArtinHasseMultisection]

/-- For an odd prime `p`, `padicArtinHasseMultisection p * rescale (-1) (...)` maps in `ℚ_[p]⟦X⟧`
to `expPMultisectionQ p * rescale (-1) (expPMultisectionQ p)`. -/
theorem map_algebraMap_padicArtinHasseMultisection_mul_rescale_neg_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
        (padicArtinHasseMultisection p *
          PowerSeries.rescale (-1 : ℤ_[p]) (padicArtinHasseMultisection p)) =
      PowerSeries.map (algebraMap ℚ ℚ_[p])
        (expPMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p)) := by
  rw [expPMultisectionQ_mul_rescale_neg_one hp2, map_mul, map_mul, map_rescale_powerSeries,
    map_rescale_powerSeries, map_neg, map_one, map_neg, map_one,
    map_algebraMap_padicArtinHasseMultisection]

/-- General $p$-adic integrality and mod-$p$ reduction bridge: if a series `f : PowerSeries ℤ_[p]`
and a rational series `g : PowerSeries ℚ` have the same image in `PowerSeries ℚ_[p]`, then every
coefficient `g.coeff n` is $p$-integral (`‖(g.coeff n : ℚ_[p])‖ ≤ 1`, `¬ p ∣ (g.coeff n).den`),
and its mod-$p$ reduction `num * den⁻¹` equals `PadicInt.toZMod (f.coeff n)`. -/
theorem norm_padic_le_one_and_toZMod_of_map_eq {p : ℕ} [Fact p.Prime]
    {f : PowerSeries ℤ_[p]} {g : PowerSeries ℚ}
    (hfg : PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) f =
      PowerSeries.map (algebraMap ℚ ℚ_[p]) g) (n : ℕ) :
    ‖(g.coeff n : ℚ_[p])‖ ≤ 1 ∧ ¬ p ∣ (g.coeff n).den ∧
      PadicInt.toZMod (f.coeff n) =
        ((g.coeff n).num : ZMod p) * ((g.coeff n).den : ZMod p)⁻¹ := by
  have hcoeff := congrArg (PowerSeries.coeff n) hfg
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PadicInt.algebraMap_apply] at hcoeff
  have hcoe : ((f.coeff n : ℤ_[p]) : ℚ_[p]) = (g.coeff n : ℚ_[p]) := by simpa using hcoeff
  have hnorm : ‖(g.coeff n : ℚ_[p])‖ ≤ 1 := by
    rw [← hcoe, PadicInt.norm_coe]
    exact PadicInt.norm_le_one (f.coeff n)
  have hden : ¬ p ∣ (g.coeff n).den := not_dvd_den_of_padicNorm_le_one hnorm
  have hlift : f.coeff n = Padic.lift (g.coeff n : ℚ_[p]) hnorm := by
    apply PadicInt.ext
    rw [PadicInt.coe_lift, hcoe]
  refine ⟨hnorm, hden, ?_⟩
  rw [hlift]
  exact toZMod_lift_ratCast hnorm

/-- Every coefficient of `expPMultisectionQ p * artinHasseTailExpQ p` has $p$-adic norm `≤ 1`. -/
theorem norm_coeff_expPMultisectionQ_mul_artinHasseTailExpQ_padic_le_one (p : ℕ) [Fact p.Prime]
    (n : ℕ) :
    ‖((expPMultisectionQ p * artinHasseTailExpQ p).coeff n : ℚ_[p])‖ ≤ 1 :=
  (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisection_eq_exp_mul_tailExp p) n).1

/-- Every coefficient of `expPMultisectionQ p * artinHasseTailExpQ p` has denominator coprime
to `p`. -/
theorem not_dvd_coeff_expPMultisectionQ_mul_artinHasseTailExpQ_den (p : ℕ) [Fact p.Prime]
    (n : ℕ) :
    ¬ p ∣ ((expPMultisectionQ p * artinHasseTailExpQ p).coeff n).den :=
  (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisection_eq_exp_mul_tailExp p) n).2.1

/-- Mod-$p$ reduction of `expPMultisectionQ p * artinHasseTailExpQ p` agrees coefficientwise with
`expand p (cartier (ZMod p) p 0 (artinHasseMod p))` (`G_x_.tex`, Section 3). -/
theorem toZMod_expPMultisectionQ_mul_artinHasseTailExpQ (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (((expPMultisectionQ p * artinHasseTailExpQ p).coeff n).num : ZMod p) *
        (((expPMultisectionQ p * artinHasseTailExpQ p).coeff n).den : ZMod p)⁻¹ =
      (PowerSeries.expand p hp.out.ne_zero
        (PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p))).coeff n := by
  have h := (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisection_eq_exp_mul_tailExp p) n).2.2
  rw [← h, ← map_toZMod_padicArtinHasseMultisection p, PowerSeries.coeff_map]

/-- For an odd prime `p`, every coefficient of `e_p(X) * e_p(-X)` has $p$-adic norm `≤ 1`. -/
theorem norm_coeff_expPMultisectionQ_mul_rescale_neg_one_padic_le_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (n : ℕ) :
    ‖((expPMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p)).coeff n :
      ℚ_[p])‖ ≤ 1 :=
  (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisection_mul_rescale_neg_one hp2) n).1

/-- For an odd prime `p`, every coefficient of `e_p(X) * e_p(-X)` has denominator coprime
to `p`. -/
theorem not_dvd_coeff_expPMultisectionQ_mul_rescale_neg_one_den {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (n : ℕ) :
    ¬ p ∣ ((expPMultisectionQ p *
      PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p)).coeff n).den :=
  (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisection_mul_rescale_neg_one hp2) n).2.1

/-- For an odd prime `p`, the mod-$p$ reduction of `e_p(X) * e_p(-X)` agrees coefficientwise with
`expand p (cartier (ZMod p) p 0 (artinHasseMod p)) * rescale (-1) (...)` (`G_x_.tex`,
Section 3). -/
theorem toZMod_expPMultisectionQ_mul_rescale_neg_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) :
    (((expPMultisectionQ p * PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p)).coeff n).num :
          ZMod p) *
        (((expPMultisectionQ p *
            PowerSeries.rescale (-1 : ℚ) (expPMultisectionQ p)).coeff n).den : ZMod p)⁻¹ =
      (PowerSeries.expand p hp.out.ne_zero (PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p)) *
          PowerSeries.rescale (-1 : ZMod p)
            (PowerSeries.expand p hp.out.ne_zero
              (PowerSeries.cartier (ZMod p) p 0 (artinHasseMod p)))).coeff n := by
  have h := (norm_padic_le_one_and_toZMod_of_map_eq
    (map_algebraMap_padicArtinHasseMultisection_mul_rescale_neg_one hp2) n).2.2
  rw [← h, ← map_toZMod_padicArtinHasseMultisection_mul_rescale_neg_one p, PowerSeries.coeff_map]

end Papers.arxiv_2308_14736
