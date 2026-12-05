module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjeev Kumar, Jitender Singh, "On a factorization result of Stefanescu--II", arXiv:2308.03046
(v1), https://arxiv.org/abs/2308.03046v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2308.03046/README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2308_03046.Defs

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Localization of the Integers at a Prime and Polynomial Reduction Bridges

Discrete-valuation infrastructure for the prime localization $\mathbb{Z}_{(p)}$, its embedding
into $\mathbb{Q}$, explicit $p$-adic valuation computations on integer coefficients, and Gauss's
lemma / $\mathbb{F}_p$-reduction irreducibility bridges used by the paper's worked examples and
counterexamples.

## Main declarations

- `ZLocalDVR.intPrimeIdeal`, `ZLocalDVR.ZLocal`, `ZLocalDVR.instIsPrimeIntPrimeIdeal`,
  `ZLocalDVR.instIsDiscreteValuationRingZLocal`
- `ZLocalDVR.algebraMap_p_irreducible`, `ZLocalDVR.dvrIntAddVal_algebraMap_p`,
  `ZLocalDVR.isUnit_algebraMap_of_not_dvd`, `ZLocalDVR.dvrIntAddVal_algebraMap_pow_mul`
- `ZLocalDVR.zLocalToRat`, `ZLocalDVR.zLocalToRat_injective`,
  `ZLocalDVR.isPrimitive_map_zLocal_of_not_dvd_coeff`
- `ZLocalDVR.irreducible_int_of_irreducible_zmod`,
  `ZLocalDVR.exists_mul_eq_of_map_rat_eq_mul`,
  `ZLocalDVR.exists_mul_eq_of_map_zLocal_eq_mul`,
  `ZLocalDVR.irreducible_zLocal_iff_irreducible_rat`

## Source correspondence

- Supporting localization and reduction bridges for `Article-II-SKJS-2023v1.tex`, Examples 1–2
  (lines 126–152) and formalization notes counterexamples.
-/

public section

open Polynomial

open scoped nonZeroDivisors

namespace Papers.arxiv_2308_03046

namespace ZLocalDVR

/-- The principal ideal `(p)` in `ℤ`. -/
def intPrimeIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

/-- Definitional unfolding of `intPrimeIdeal`. -/
theorem intPrimeIdeal_def (p : ℕ) : intPrimeIdeal p = Ideal.span {(p : ℤ)} := (rfl)

/-- For a prime `p`, the ideal `(p)` in `ℤ` is prime. -/
instance instIsPrimeIntPrimeIdeal (p : ℕ) [Fact p.Prime] : (intPrimeIdeal p).IsPrime := by
  have hp : Nat.Prime p := Fact.out
  have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rw [intPrimeIdeal_def, Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)]
  exact hpz

/-- For a prime `p`, the ideal `(p)` in `ℤ` is nonzero. -/
theorem intPrimeIdeal_ne_bot (p : ℕ) [Fact p.Prime] : intPrimeIdeal p ≠ ⊥ := by
  have hp : Nat.Prime p := Fact.out
  rw [intPrimeIdeal_def, ne_eq, Ideal.span_singleton_eq_bot]
  exact Int.natCast_ne_zero.mpr hp.ne_zero

/-- The localization $\mathbb{Z}_{(p)}$ of $\mathbb{Z}$ at the prime ideal `(p)`. -/
abbrev ZLocal (p : ℕ) [Fact p.Prime] := Localization.AtPrime (intPrimeIdeal p)

/-- Localization of `ℤ` at `(p)` is a discrete valuation ring when `p` is prime. -/
instance instIsDiscreteValuationRingZLocal (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing (ZLocal p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    (intPrimeIdeal_ne_bot p) (ZLocal p)

/-- The image of `p` is a uniformizer (hence irreducible) in $\mathbb{Z}_{(p)}$. -/
theorem algebraMap_p_irreducible (p : ℕ) [Fact p.Prime] :
    Irreducible (algebraMap ℤ (ZLocal p) p) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
    ← Localization.AtPrime.map_eq_maximalIdeal]
  change Ideal.map (algebraMap ℤ (ZLocal p)) (Ideal.span {(p : ℤ)}) =
    Ideal.span {algebraMap ℤ (ZLocal p) p}
  rw [Ideal.map_span, Set.image_singleton]

/-- Under `dvrIntAddVal (ZLocal p)`, the image of `p` has valuation `1`. -/
theorem dvrIntAddVal_algebraMap_p (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing.dvrIntAddVal (ZLocal p) (algebraMap ℤ (ZLocal p) p) = 1 :=
  IsDiscreteValuationRing.dvrIntAddVal_uniformizer (algebraMap_p_irreducible p)

/-- Any integer not divisible by `p` maps to a unit in $\mathbb{Z}_{(p)}$. -/
theorem isUnit_algebraMap_of_not_dvd (p : ℕ) [Fact p.Prime] {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    IsUnit (algebraMap ℤ (ZLocal p) u) := by
  have hmem : u ∈ (intPrimeIdeal p).primeCompl := by
    intro h
    rw [intPrimeIdeal_def, SetLike.mem_coe, Ideal.mem_span_singleton] at h
    exact hu h
  exact IsLocalization.map_units (ZLocal p) ⟨u, hmem⟩

/-- Any integer `u` with `0 < u` and `u < p` maps to a unit in $\mathbb{Z}_{(p)}$. -/
theorem isUnit_algebraMap_of_pos_lt (p : ℕ) [Fact p.Prime] {u : ℤ} (hu0 : 0 < u) (hup : u < p) :
    IsUnit (algebraMap ℤ (ZLocal p) u) :=
  isUnit_algebraMap_of_not_dvd p fun h ↦ by
    have hle : (p : ℤ) ≤ u := Int.le_of_dvd hu0 h
    omega

/-- Under `dvrIntAddVal (ZLocal p)`, an integer of the form `p ^ k * u` with `¬ p ∣ u` has
valuation `k`. -/
theorem dvrIntAddVal_algebraMap_pow_mul (p : ℕ) [Fact p.Prime] (k : ℕ) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) :
    IsDiscreteValuationRing.dvrIntAddVal (ZLocal p)
      (algebraMap ℤ (ZLocal p) ((p : ℤ) ^ k * u)) = (k : ℤ) := by
  have hunit := isUnit_algebraMap_of_not_dvd p hu
  rw [map_mul, map_pow, AddValuation.map_mul, AddValuation.map_pow, dvrIntAddVal_algebraMap_p p,
    IsDiscreteValuationRing.dvrIntAddVal_eq_zero_iff.mpr hunit, add_zero, nsmul_one]
  norm_cast

private lemma primeCompl_units_rat (p : ℕ) [Fact p.Prime] :
    ∀ y : (intPrimeIdeal p).primeCompl, IsUnit (algebraMap ℤ ℚ y) := by
  rintro ⟨y, hy⟩
  refine IsUnit.mk0 _ ?_
  intro h0
  have hy0 : y = 0 := Int.cast_eq_zero.mp h0
  apply hy
  rw [hy0]
  exact (intPrimeIdeal p).zero_mem

/-- Canonical embedding $\mathbb{Z}_{(p)} \hookrightarrow \mathbb{Q}$. -/
noncomputable def zLocalToRat (p : ℕ) [Fact p.Prime] : ZLocal p →+* ℚ :=
  IsLocalization.lift (primeCompl_units_rat p)

/-- On elements coming from `ℤ`, `zLocalToRat p` agrees with the integer cast into `ℚ`. -/
-- Not tagged `@[simp]` because `eq_intCast` + `map_intCast` already normalize the LHS.
theorem zLocalToRat_algebraMap (p : ℕ) [Fact p.Prime] (z : ℤ) :
    zLocalToRat p (algebraMap ℤ (ZLocal p) z) = (z : ℚ) := by
  change IsLocalization.lift (primeCompl_units_rat p) (algebraMap ℤ (ZLocal p) z) = (z : ℚ)
  rw [IsLocalization.lift_eq]
  rfl

/-- `zLocalToRat p` is injective. -/
theorem zLocalToRat_injective (p : ℕ) [Fact p.Prime] : Function.Injective (zLocalToRat p) := by
  intro x y hxy
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (intPrimeIdeal p).primeCompl x
  obtain ⟨⟨a', b'⟩, rfl⟩ := IsLocalization.mk'_surjective (intPrimeIdeal p).primeCompl y
  dsimp only at hxy ⊢
  have hb_ne : (b.1 : ℤ) ≠ 0 :=
    nonZeroDivisors.ne_zero ((intPrimeIdeal p).primeCompl_le_nonZeroDivisors b.2)
  have hb'_ne : (b'.1 : ℤ) ≠ 0 :=
    nonZeroDivisors.ne_zero ((intPrimeIdeal p).primeCompl_le_nonZeroDivisors b'.2)
  have hb_q : (b.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
  have hb'_q : (b'.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb'_ne
  have hmk1 : zLocalToRat p (IsLocalization.mk' (ZLocal p) a b) = (a : ℚ) / (b.1 : ℚ) := by
    have h := congrArg (zLocalToRat p) (IsLocalization.mk'_spec' (ZLocal p) a b)
    rw [map_mul, zLocalToRat_algebraMap, zLocalToRat_algebraMap] at h
    exact (eq_div_iff hb_q).mpr ((mul_comm _ _).trans h)
  have hmk2 : zLocalToRat p (IsLocalization.mk' (ZLocal p) a' b') = (a' : ℚ) / (b'.1 : ℚ) := by
    have h := congrArg (zLocalToRat p) (IsLocalization.mk'_spec' (ZLocal p) a' b')
    rw [map_mul, zLocalToRat_algebraMap, zLocalToRat_algebraMap] at h
    exact (eq_div_iff hb'_q).mpr ((mul_comm _ _).trans h)
  rw [hmk1, hmk2] at hxy
  have hq : (a : ℚ) * (b'.1 : ℚ) = (a' : ℚ) * (b.1 : ℚ) :=
    (div_eq_div_iff hb_q hb'_q).mp hxy
  have hz : a * b'.1 = a' * b.1 := by exact_mod_cast hq
  exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm (b'.1 : ℤ) a, hz, mul_comm a' (b.1 : ℤ)])

/-- `zLocalToRat p` exhibits `ℚ` as the fraction field of $\mathbb{Z}_{(p)}$. -/
theorem isFractionRing_zLocal_rat (p : ℕ) [Fact p.Prime] :
    let : Algebra (ZLocal p) ℚ := RingHom.toAlgebra (zLocalToRat p)
    IsFractionRing (ZLocal p) ℚ := by
  let : Algebra (ZLocal p) ℚ := RingHom.toAlgebra (zLocalToRat p)
  have hinj := zLocalToRat_injective p
  refine
    { map_units := fun y ↦ IsUnit.mk0 _ ((map_ne_zero_iff (zLocalToRat p) hinj).mpr
        (nonZeroDivisors.ne_zero y.2))
      surj := fun z ↦ by
        refine ⟨⟨algebraMap ℤ (ZLocal p) z.num,
          ⟨algebraMap ℤ (ZLocal p) (z.den : ℤ), ?_⟩⟩, ?_⟩
        · rw [mem_nonZeroDivisors_iff_ne_zero]
          have hden : (z.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr z.den_nz
          exact (map_ne_zero_iff (algebraMap ℤ (ZLocal p))
            (IsLocalization.injective (ZLocal p)
              (intPrimeIdeal p).primeCompl_le_nonZeroDivisors)).mpr hden
        · change z * zLocalToRat p (algebraMap ℤ (ZLocal p) (z.den : ℤ)) =
            zLocalToRat p (algebraMap ℤ (ZLocal p) z.num)
          rw [zLocalToRat_algebraMap, zLocalToRat_algebraMap]
          exact Rat.mul_den_eq_num z
      exists_of_eq := fun {x y} h ↦ ⟨1, by simpa using hinj h⟩ }

/-- Mapping an integer polynomial through $\mathbb{Z}_{(p)} \hookrightarrow \mathbb{Q}$ agrees
with mapping directly to $\mathbb{Q}[X]$. -/
theorem map_zLocalToRat_eq_map_intCast (p : ℕ) [Fact p.Prime] (f : ℤ[X]) :
    (f.map (algebraMap ℤ (ZLocal p))).map (zLocalToRat p) = f.map (Int.castRingHom ℚ) := by
  rw [Polynomial.map_map]
  congr 1
  ext z
  simp

/-- If an integer polynomial has a coefficient not divisible by `p`, then its image in
$\mathbb{Z}_{(p)}[X]$ is primitive. -/
theorem isPrimitive_map_zLocal_of_not_dvd_coeff (p : ℕ) [Fact p.Prime] {f : ℤ[X]} {i : ℕ}
    (hi : ¬ (p : ℤ) ∣ f.coeff i) :
    (f.map (algebraMap ℤ (ZLocal p))).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have hri := hr i
  rw [coeff_map] at hri
  exact isUnit_of_dvd_unit hri (isUnit_algebraMap_of_not_dvd p hi)

/-- A primitive integer polynomial whose reduction modulo a prime `q` retains the same degree and
is irreducible in $\mathbb{F}_q[X]$ is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_int_of_irreducible_zmod {q : ℕ} [Fact q.Prime] {f : ℤ[X]}
    (hfprim : f.IsPrimitive) (hlead : ¬ (q : ℤ) ∣ f.leadingCoeff)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod q)))) : Irreducible f := by
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hlead0 : φ f.leadingCoeff ≠ 0 := by
    intro h0
    apply hlead
    simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using h0
  have hdeg_map : (f.map φ).natDegree = f.natDegree :=
    natDegree_map_eq_iff.mpr (.inl hlead0)
  refine ⟨fun hu ↦ hirr.not_isUnit (hu.map (mapRingHom φ)), fun a b hab ↦ ?_⟩
  have hmap : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hf0 : f ≠ 0 := hfprim.ne_zero
  have ha0 : a ≠ 0 := fun h ↦ hf0 (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h ↦ hf0 (by simp [hab, h])
  have hfmap0 : f.map φ ≠ 0 := hirr.ne_zero
  have hamap0 : a.map φ ≠ 0 := fun h ↦ hfmap0 (by simp [hmap, h])
  have hbmap0 : b.map φ ≠ 0 := fun h ↦ hfmap0 (by simp [hmap, h])
  have hdeg_f : f.natDegree = a.natDegree + b.natDegree := by
    rw [hab, natDegree_mul ha0 hb0]
  have hdeg_m : (f.map φ).natDegree = (a.map φ).natDegree + (b.map φ).natDegree := by
    rw [hmap, natDegree_mul hamap0 hbmap0]
  have ha_le : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
  have hb_le : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
  have ha_eq : (a.map φ).natDegree = a.natDegree := by omega
  have hb_eq : (b.map φ).natDegree = b.natDegree := by omega
  rcases hirr.isUnit_or_isUnit hmap with hua | hub
  · left
    have ha_deg0 : a.natDegree = 0 := ha_eq.symm.trans (natDegree_eq_zero_of_isUnit hua)
    have ha_eqC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero ha_deg0
    have hdvd : C (a.coeff 0) ∣ f := ⟨b, by conv_lhs => rw [hab, ha_eqC]⟩
    exact ha_eqC ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hfprim) _ hdvd)
  · right
    have hb_deg0 : b.natDegree = 0 := hb_eq.symm.trans (natDegree_eq_zero_of_isUnit hub)
    have hb_eqC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hb_deg0
    have hdvd : C (b.coeff 0) ∣ f := ⟨a, by conv_lhs => rw [hab, mul_comm, hb_eqC]⟩
    exact hb_eqC ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hfprim) _ hdvd)

/-- Helper combining degree-`≤ 3` rootlessness over $\mathbb{F}_q$ with Gauss-style lifting to
$\mathbb{Z}[X]$. -/
theorem irreducible_int_of_degree_le_three_zmod {q : ℕ} [Fact q.Prime] {f : ℤ[X]}
    (hfprim : f.IsPrimitive) (hlead : ¬ (q : ℤ) ∣ f.leadingCoeff)
    (hdeg : (f.map (Int.castRingHom (ZMod q))).natDegree ∈ Finset.Icc 1 3)
    (hnot : ∀ x : ZMod q, ¬ (f.map (Int.castRingHom (ZMod q))).IsRoot x) : Irreducible f :=
  irreducible_int_of_irreducible_zmod hfprim hlead
    (irreducible_of_degree_le_three_of_not_isRoot hdeg hnot)

/-- Any factorization of `f.map (Int.castRingHom ℚ)` over $\mathbb{Q}[X]$ for a nonzero integer
polynomial `f` lifts to a factorization of `f` in $\mathbb{Z}[X]$ with the same factor degrees. -/
theorem exists_mul_eq_of_map_rat_eq_mul {f : ℤ[X]} (hf : f ≠ 0) {g_q h_q : ℚ[X]}
    (hg : g_q ≠ 0) (hh : h_q ≠ 0) (hmul : f.map (Int.castRingHom ℚ) = g_q * h_q) :
    ∃ g h : ℤ[X], f = g * h ∧ g.natDegree = g_q.natDegree ∧ h.natDegree = h_q.natDegree := by
  obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec ℤ⁰ g_q
  let gn : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ g_q
  have hgn0 : gn ≠ 0 := by
    intro h0
    have hc0' : (c : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hc0
    have h1 : (c : ℚ) • g_q = 0 := by
      have : gn.map (algebraMap ℤ ℚ) = c • g_q := hc
      simpa [h0] using this.symm
    rcases smul_eq_zero.mp h1 with hcq | hg0
    · exact hc0' (Int.cast_eq_zero.mp hcq)
    · exact hg hg0
  let g : ℤ[X] := gn.primPart
  have hgprim : g.IsPrimitive := gn.isPrimitive_primPart
  have hg0 : g ≠ 0 := gn.primPart_ne_zero
  have hcont_ne : gn.content ≠ 0 := content_eq_zero_iff.not.mpr hgn0
  have hc_eq_mul : gn.map (Int.castRingHom ℚ) = C (c : ℚ) * g_q := by
    change gn.map (algebraMap ℤ ℚ) = C (c : ℚ) * g_q
    rw [hc, ← IsScalarTower.algebraMap_smul ℚ c g_q, smul_eq_C_mul]
    rfl
  have hgn_deg : gn.natDegree = g_q.natDegree := by
    have hmap_deg : (gn.map (Int.castRingHom ℚ)).natDegree = gn.natDegree :=
      natDegree_map_eq_of_injective Int.cast_injective gn
    rw [← hmap_deg, hc_eq_mul, natDegree_C_mul]
    exact mt Int.cast_eq_zero.mp (nonZeroDivisors.ne_zero hc0)
  have hg_deg : g.natDegree = g_q.natDegree := by
    have hgn_eq : gn = C gn.content * g := gn.eq_C_content_mul_primPart
    have h1 : gn.natDegree = g.natDegree := by
      conv_lhs => rw [hgn_eq]
      exact natDegree_C_mul hcont_ne
    exact h1.symm.trans hgn_deg
  have hg_dvd_rat : g.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    have hc_ne : ((c : ℤ) : ℚ) ≠ 0 := mt Int.cast_eq_zero.mp (nonZeroDivisors.ne_zero hc0)
    have hmul_q : C (gn.content : ℚ) * g.map (Int.castRingHom ℚ) = C (c : ℚ) * g_q := by
      have h1 : (C gn.content * g).map (Int.castRingHom ℚ) = gn.map (Int.castRingHom ℚ) := by
        rw [← gn.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, map_C] at h1
      exact h1.trans hc_eq_mul
    have hg_eq : g_q = C ((c : ℚ)⁻¹ * (gn.content : ℚ)) * g.map (Int.castRingHom ℚ) := by
      have hmul_inv := congrArg (C (c : ℚ)⁻¹ * ·) hmul_q
      have hL : C (c : ℚ)⁻¹ * (C (gn.content : ℚ) * g.map (Int.castRingHom ℚ)) =
          C ((c : ℚ)⁻¹ * (gn.content : ℚ)) * g.map (Int.castRingHom ℚ) := by
        rw [← mul_assoc, ← map_mul]
      have hR : C (c : ℚ)⁻¹ * (C (c : ℚ) * g_q) = g_q := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
      exact ((hL.symm.trans hmul_inv).trans hR).symm
    refine ⟨C ((c : ℚ)⁻¹ * (gn.content : ℚ)) * h_q, ?_⟩
    rw [hmul, hg_eq]
    ring
  obtain ⟨h, hh_eq⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g f hgprim).mpr hg_dvd_rat
  have hh0 : h ≠ 0 := fun h0 ↦ hf (by simp [hh_eq, h0])
  have hf_deg : f.natDegree = g.natDegree + h.natDegree := by
    rw [hh_eq, natDegree_mul hg0 hh0]
  have hf_rat_deg : (f.map (Int.castRingHom ℚ)).natDegree = g_q.natDegree + h_q.natDegree := by
    rw [hmul, natDegree_mul hg hh]
  have hf_map_deg : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hh_deg : h.natDegree = h_q.natDegree := by omega
  exact ⟨g, h, hh_eq, hg_deg, hh_deg⟩

/-- Any factorization of `f.map (algebraMap ℤ (ZLocal p))` over $\mathbb{Z}_{(p)}[X]$ for a
nonzero integer polynomial `f` lifts to a factorization of `f` in $\mathbb{Z}[X]$ with the same
factor degrees. -/
theorem exists_mul_eq_of_map_zLocal_eq_mul (p : ℕ) [Fact p.Prime] {f : ℤ[X]} (hf : f ≠ 0)
    {g_l h_l : (ZLocal p)[X]} (hg : g_l ≠ 0) (hh : h_l ≠ 0)
    (hmul : f.map (algebraMap ℤ (ZLocal p)) = g_l * h_l) :
    ∃ g h : ℤ[X], f = g * h ∧ g.natDegree = g_l.natDegree ∧ h.natDegree = h_l.natDegree := by
  have hinj := zLocalToRat_injective p
  have hmul_q : f.map (Int.castRingHom ℚ) =
      g_l.map (zLocalToRat p) * h_l.map (zLocalToRat p) := by
    rw [← map_zLocalToRat_eq_map_intCast p f, hmul, Polynomial.map_mul]
  have hg_q : g_l.map (zLocalToRat p) ≠ 0 := by
    intro h0
    apply hg
    exact (Polynomial.map_eq_zero_iff hinj).mp h0
  have hh_q : h_l.map (zLocalToRat p) ≠ 0 := by
    intro h0
    apply hh
    exact (Polynomial.map_eq_zero_iff hinj).mp h0
  obtain ⟨g, h, hfg, hdg, hdh⟩ := exists_mul_eq_of_map_rat_eq_mul hf hg_q hh_q hmul_q
  have hdg_l : (g_l.map (zLocalToRat p)).natDegree = g_l.natDegree :=
    natDegree_map_eq_of_injective hinj g_l
  have hdh_l : (h_l.map (zLocalToRat p)).natDegree = h_l.natDegree :=
    natDegree_map_eq_of_injective hinj h_l
  exact ⟨g, h, hfg, hdg.trans hdg_l, hdh.trans hdh_l⟩

/-- Gauss's lemma for $\mathbb{Z}_{(p)}$: a primitive polynomial in $\mathbb{Z}_{(p)}[X]$ is
irreducible iff its image in $\mathbb{Q}[X]$ is irreducible. -/
theorem irreducible_zLocal_iff_irreducible_rat (p : ℕ) [Fact p.Prime] {f : (ZLocal p)[X]}
    (hfprim : f.IsPrimitive) : Irreducible f ↔ Irreducible (f.map (zLocalToRat p)) := by
  let : Algebra (ZLocal p) ℚ := RingHom.toAlgebra (zLocalToRat p)
  have : IsFractionRing (ZLocal p) ℚ := isFractionRing_zLocal_rat p
  exact hfprim.irreducible_iff_irreducible_map_fraction_map

/-- For an integer polynomial `f` whose image in $\mathbb{Z}_{(p)}[X]$ is primitive, irreducibility
in $\mathbb{Z}_{(p)}[X]$ implies irreducibility in $\mathbb{Q}[X]$; when `f` is also primitive
in $\mathbb{Z}[X]$, it is equivalent to irreducibility in $\mathbb{Z}[X]$. -/
theorem irreducible_int_iff_irreducible_zLocal (p : ℕ) [Fact p.Prime] {f : ℤ[X]}
    (hfprim_int : f.IsPrimitive) (hfprim_loc : (f.map (algebraMap ℤ (ZLocal p))).IsPrimitive) :
    Irreducible f ↔ Irreducible (f.map (algebraMap ℤ (ZLocal p))) := by
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfprim_int,
    irreducible_zLocal_iff_irreducible_rat p hfprim_loc, map_zLocalToRat_eq_map_intCast p f]

end ZLocalDVR

end Papers.arxiv_2308_03046
