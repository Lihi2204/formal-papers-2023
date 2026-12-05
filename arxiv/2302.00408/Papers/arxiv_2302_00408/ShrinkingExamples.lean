module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Covering shrinking
   polynomials by quasi progressions", arXiv:2302.00408, https://arxiv.org/abs/2302.00408, DOI:
   https://doi.org/10.1007/s11139-024-00997-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00408/README.md.
-/

public import Papers.arxiv_2302_00408.ShrinkingDefs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.Consistency
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Shrinking Polynomial Examples and Value-Set Bounds (`arXiv:2302.00408`)

This module formalizes the Section 3 shrinking-polynomial examples, the Dirichlet prime-density
bridge in arithmetic progressions $p \equiv 1 \pmod d$, the value-set asymptotic
$|f_N| \sim (N / \mathrm{lc}(f))^{1/d}$, and the singleton covering upper bound for
Norbert Hegyvári, *Covering shrinking polynomials by quasi progressions* (`arXiv:2302.00408`,
`main.tex`).

## Main declarations

- **Dirichlet prime density (Section 3)**:
  - `isEtaDensePrimeSet_primes_modEq_one`
- **Power polynomials $X^n$ ($n \ge 2$) (Section 3)**:
  - `card_modPrimeValueSet_X_pow_le`
  - `isEtaMuShrinkingPoly_X_pow_two`
  - `isEtaMuShrinkingPoly_X_pow`
  - `isShrinkingPoly_X_pow`
- **Cubic polynomial $X^3 + X$ (Section 3)**:
  - `card_modPrimeValueSet_X_cubed_add_X_le`
  - `isEtaMuShrinkingPoly_X_cubed_add_X`
  - `isShrinkingPoly_X_cubed_add_X`
- **Polynomial value-set asymptotics and singleton cover upper bound (Section 3)**:
  - `exists_card_natValueSetUpTo_bounds`
  - `exists_quasiProgPolyCoverCost_upper_singleton`

## Source correspondence

- `main.tex` Section 3 (line 229):
  `isEtaDensePrimeSet_primes_modEq_one`, `card_modPrimeValueSet_X_pow_le`,
  `isEtaMuShrinkingPoly_X_pow_two`, `isEtaMuShrinkingPoly_X_pow`,
  `isShrinkingPoly_X_pow`.
- `main.tex` Section 3 (lines 229–230):
  `card_modPrimeValueSet_X_cubed_add_X_le`,
  `isEtaMuShrinkingPoly_X_cubed_add_X`, `isShrinkingPoly_X_cubed_add_X`.
- `main.tex` Section 3 (lines 247, 294):
  `exists_card_natValueSetUpTo_bounds`,
  `exists_quasiProgPolyCoverCost_upper_singleton`.

## Formalization Notes

- For `Polynomial.X ^ 3 + Polynomial.X`, `main.tex` lines 229–230 cite the asymptotic residue
  count $2p/3 + O(\sqrt{p}\log p)$ from McCann–Williams; here an elementary fiber-counting
  argument via the conic $z^2 + 3x^2 = -4$ over $\mathbb{F}_p$ proves the explicit upper bound
  $|f(\mathbb{F}_p)| \le \lfloor 2p/3 \rfloor + 2$ for all primes $p \ge 5$, which directly yields
  the $(1/2, 3/4)$-shrinking property.
- For `exists_card_natValueSetUpTo_bounds` and
  `exists_quasiProgPolyCoverCost_upper_singleton` (`main.tex` lines 247, 294), the
  asymptotic $|f_N| \sim (N / \mathrm{lc}(f))^{1/d}$ and singleton bound $O(N^{2/d})$ assume
  positive leading coefficient $0 < \mathrm{lc}(f)$ and positive degree $1 \le \deg f$, ensuring
  $f(\mathbb{N})$ is eventually positive and strictly increasing.
-/

@[expose] public section

namespace Papers.arxiv_2302_00408

open Polynomial
open IsDedekindDomain NumberField Filter
open scoped NumberField

private lemma absNorm_asIdeal_eq_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  rw [← Ideal.absNorm_map_of_ringEquiv (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← Rat.HeightOneSpectrum.span_natGenerator, Ideal.absNorm_span_singleton]
  simp

private lemma absNorm_primesEquiv_symm {p : ℕ} (hp : p.Prime) :
    Ideal.absNorm
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩).asIdeal = p := by
  rw [absNorm_asIdeal_eq_natGenerator]
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

private lemma primeCount_modEq_one_eq_card (d x : ℕ) :
    TauCeti.primeCount ℚ
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        (Ideal.absNorm 𝔭.asIdeal : ZMod d) = ((1 : (ZMod d)ˣ) : ZMod d)} (x : ℝ) =
      ((@Finset.filter ℕ (· ∈ {p : ℕ | p.Prime ∧ p ≡ 1 [MOD d]})
        (Classical.decPred _) (Finset.Icc 1 x)).card : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card]
  norm_cast
  refine Finset.card_bij (fun v _ ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_ofPred_eq, Finset.mem_Icc] at hv ⊢
    have hv_norm : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v : ℕ) =
        Ideal.absNorm v.asIdeal := (absNorm_asIdeal_eq_natGenerator v).symm
    have hp := (Rat.HeightOneSpectrum.primesEquiv v).2
    refine ⟨⟨hp.one_le, by exact_mod_cast hv_norm ▸ hv.1⟩, hp, ?_⟩
    rw [hv_norm]; exact (ZMod.natCast_eq_natCast_iff _ 1 d).mp (by simpa using hv.2)
  · simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.2.1⟩
    have habs : Ideal.absNorm v.asIdeal = p := absNorm_primesEquiv_symm hp.2.1
    refine ⟨v, ?_, congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.2.1⟩)⟩
    simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_ofPred_eq]
    refine ⟨by exact_mod_cast habs ▸ hp.1.2, ?_⟩
    rw [habs]; simpa using (ZMod.natCast_eq_natCast_iff p 1 d).mpr hp.2.2

private lemma primeCount_univ_eq_primeCounting (x : ℕ) :
    TauCeti.primeCount ℚ
      (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) (x : ℝ) = (Nat.primeCounting x : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card, ← Nat.primesLE_card_eq_primeCounting]
  norm_cast
  refine Finset.card_bij (fun v _ ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_univ, and_true,
      Nat.mem_primesLE] at hv ⊢
    exact ⟨by exact_mod_cast (absNorm_asIdeal_eq_natGenerator v).symm ▸ hv,
      (Rat.HeightOneSpectrum.primesEquiv v).2⟩
  · rw [Nat.mem_primesLE] at hp
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.2⟩
    refine ⟨v, ?_, congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.2⟩)⟩
    simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_univ, and_true]
    exact_mod_cast (absNorm_primesEquiv_symm hp.2) ▸ hp.1

/-- **Dirichlet's prime density in $p \equiv 1 \pmod d$**: for $d \ge 1$ and
$0 < \eta < 1 / \varphi(d)$, the primes $p \equiv 1 \pmod d$ form an $\eta$-dense prime set. -/
theorem isEtaDensePrimeSet_primes_modEq_one {d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1 / (d.totient : ℝ)) :
    IsEtaDensePrimeSet η {p : ℕ | p.Prime ∧ p ≡ 1 [MOD d]} := by
  have hne : NeZero d := ⟨by omega⟩
  have instCyc : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  have hgal : IsGalois ℚ (CyclotomicField d ℚ) :=
    IsCyclotomicExtension.isGalois {d} ℚ (CyclotomicField d ℚ)
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      (Ideal.absNorm 𝔭.asIdeal : ZMod d) = ((1 : (ZMod d)ˣ) : ZMod d)}
  let σ : CyclotomicField d ℚ ≃ₐ[ℚ] CyclotomicField d ℚ :=
    (IsCyclotomicExtension.Rat.galEquivZMod d (CyclotomicField d ℚ)).symm 1
  have hfin : (symmDiff S (Chebotarev.frobeniusPrimeSet ℚ (CyclotomicField d ℚ)
      (ConjClasses.mk σ))).Finite := by
    rw [symmDiff_comm]
    exact Chebotarev.finite_symmDiff_frobeniusPrimeSet_galEquivZMod_symm
      (CyclotomicField d ℚ) d 1
  have hσ : σ = 1 := map_one _
  have hC_card : Nat.card (ConjClasses.mk σ).carrier = 1 := by
    rw [hσ, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨⟨1, ConjClasses.mem_carrier_mk⟩⟩⟩
    have ha := isConj_one_left.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp a.2))
    have hb := isConj_one_left.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp b.2))
    exact ha.trans hb.symm
  have hG_card : Nat.card (CyclotomicField d ℚ ≃ₐ[ℚ] CyclotomicField d ℚ) = d.totient := by
    rw [Nat.card_congr
      (IsCyclotomicExtension.Rat.galEquivZMod d (CyclotomicField d ℚ)).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hdens : NumberField.Set.HasNaturalDensity S (1 / (d.totient : ℝ)) := by
    rw [Chebotarev.hasNaturalDensity_iff_of_finite_symmDiff_frobeniusPrimeSet hfin,
      hC_card, hG_card, Nat.cast_one]
  have htend : Tendsto
      (fun x : ℕ ↦ ((@Finset.filter ℕ (· ∈ {p : ℕ | p.Prime ∧ p ≡ 1 [MOD d]})
          (Classical.decPred _) (Finset.Icc 1 x)).card : ℝ) / (Nat.primeCounting x : ℝ))
      atTop (nhds (1 / (d.totient : ℝ))) := by
    refine ((NumberField.Set.hasNaturalDensity_def.mp hdens).comp
      tendsto_natCast_atTop_atTop).congr fun x ↦ ?_
    simp only [Function.comp_apply]
    rw [primeCount_modEq_one_eq_card d x, primeCount_univ_eq_primeCounting x]
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 htend).1 η hη₁)
  rw [isEtaDensePrimeSet_def]
  refine ⟨hη₀, fun _ hp ↦ hp.1, max x₀ 2, fun x hx ↦ ?_⟩
  have hpi_pos : 0 < (Nat.primeCounting x : ℝ) := by
    have h2 : 2 ∈ Nat.primesLE x :=
      Nat.mem_primesLE.mpr ⟨(le_max_right x₀ 2).trans hx, Nat.prime_two⟩
    exact_mod_cast Nat.primesLE_card_eq_primeCounting x ▸ Finset.card_pos.mpr ⟨2, h2⟩
  exact (lt_div_iff₀ hpi_pos).mp (hx₀ x ((le_max_left x₀ 2).trans hx))



private lemma one_add_pred_div_two_cast_le {p : ℕ} (hp : 1 ≤ p) :
    ((1 + (p - 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) / 2 + 1 / 2 := by
  have hdiv : (((p - 1) / 2 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self (p - 1) 2
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- For prime $p$, prime $q \mid n$, and $p \equiv 1 \pmod q$, the value set of $X^n$ modulo $p$
has cardinality at most $1 + (p - 1) / q$. -/
theorem card_modPrimeValueSet_X_pow_le {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqn : q ∣ n) (hpq : p ≡ 1 [MOD q]) :
    (modPrimeValueSet (Polynomial.X ^ n : ℤ[X]) p).card ≤ 1 + (p - 1) / q := by
  classical
  have hpfact : Fact p.Prime := ⟨hp⟩
  have hqfact : Fact q.Prime := ⟨hq⟩
  have hq_dvd : q ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    exact (Nat.modEq_iff_dvd' hp.one_le).mp hpq.symm
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card q hq_dvd
  let H : Subgroup (ZMod p)ˣ := Subgroup.zpowers ζ
  have hH_card : Nat.card H = q := by rw [Nat.card_zpowers, hζ]
  have hζn : ζ ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (hζ ▸ hqn)
  let powHom : (ZMod p)ˣ →* (ZMod p)ˣ :=
    { toFun := fun u ↦ u ^ n
      map_one' := one_pow n
      map_mul' := fun a b ↦ mul_pow a b n }
  have hH_le : H ≤ powHom.ker := by
    intro u hu
    rw [MonoidHom.mem_ker]
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    change (ζ ^ k) ^ n = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζn, one_zpow]
  let liftPow : (ZMod p)ˣ ⧸ H →* (ZMod p)ˣ := QuotientGroup.lift H powHom hH_le
  let imQuot : Finset (ZMod p) :=
    (Finset.univ : Finset ((ZMod p)ˣ ⧸ H)).image (fun g ↦ (liftPow g : ZMod p))
  have hsub : modPrimeValueSet (Polynomial.X ^ n : ℤ[X]) p ⊆
      insert ((0 : ZMod p) ^ n) imQuot := fun y hy ↦ by
    rw [mem_modPrimeValueSet] at hy
    obtain ⟨_, x, rfl⟩ := hy
    have heval : (Polynomial.X ^ n : ℤ[X]).eval₂ (Int.castRingHom (ZMod p)) x = x ^ n := by simp
    rw [heval]
    by_cases hx : x = 0
    · subst hx; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      let u : (ZMod p)ˣ := Units.mk0 x hx
      refine ⟨(u : (ZMod p)ˣ ⧸ H), Finset.mem_univ _, ?_⟩
      rw [QuotientGroup.lift_mk]; simp [powHom, u]
  have hquot_card : Fintype.card ((ZMod p)ˣ ⧸ H) = (p - 1) / q := by
    have hlag := Subgroup.card_mul_index H
    rw [hH_card, mul_comm, Subgroup.index_eq_card] at hlag
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp] at hlag
    exact Nat.eq_div_of_mul_eq_left hq.ne_zero hlag
  calc
    (modPrimeValueSet (Polynomial.X ^ n : ℤ[X]) p).card
        ≤ (insert ((0 : ZMod p) ^ n) imQuot).card := Finset.card_le_card hsub
    _ ≤ imQuot.card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset ((ZMod p)ˣ ⧸ H)).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = 1 + (p - 1) / q := by rw [Finset.card_univ, hquot_card, add_comm]

/-- For any $0 < \eta < 1$ and $\mu > 1/2$, $X^2$ is $(\eta, \mu)$-shrinking. -/
theorem isEtaMuShrinkingPoly_X_pow_two {η μ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hμ : 1 / 2 < μ) :
    IsEtaMuShrinkingPoly η μ (Polynomial.X ^ 2 : ℤ[X]) := by
  rw [isEtaMuShrinkingPoly_iff]
  refine ⟨{p : ℕ | p.Prime}, isEtaDensePrimeSet_primes hη₀ hη₁, ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (2 * μ - 1))
  refine ⟨max K 3, fun p hp hp_ge ↦ ?_⟩
  have hp3 : 3 ≤ p := (le_max_right K 3).trans hp_ge
  have hp_mod : p ≡ 1 [MOD 2] := by
    rw [Nat.ModEq]
    have hodd : p % 2 ≠ 0 := fun h ↦ by
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
    omega
  have hle_real : ((modPrimeValueSet (Polynomial.X ^ 2 : ℤ[X]) p).card : ℝ) ≤ (p : ℝ) / 2 + 1 / 2 :=
    (Nat.cast_le.mpr (card_modPrimeValueSet_X_pow_le hp Nat.prime_two dvd_rfl hp_mod)).trans
      (one_add_pred_div_two_cast_le hp.one_le)
  have hK_lt : (1 : ℝ) < (2 * μ - 1) * (p : ℝ) := by
    have hlt : 1 / (2 * μ - 1) < (p : ℝ) :=
      hK.trans_le (by exact_mod_cast (le_max_left K 3).trans hp_ge)
    rwa [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * μ - 1), mul_comm] at hlt
  linarith

/-- For any prime divisor $q \mid n$, $X^n$ is $(\frac{1}{2\varphi(q)}, \frac{2}{3})$-shrinking. -/
theorem isEtaMuShrinkingPoly_X_pow {n q : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    IsEtaMuShrinkingPoly (1 / (2 * (q.totient : ℝ))) (2 / 3) (Polynomial.X ^ n : ℤ[X]) := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hη₀ : 0 < 1 / (2 * (q.totient : ℝ)) := by positivity
  have hη₁ : 1 / (2 * (q.totient : ℝ)) < 1 / (q.totient : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) htot_pos]; linarith
  rw [isEtaMuShrinkingPoly_iff]
  refine ⟨{p : ℕ | p.Prime ∧ p ≡ 1 [MOD q]},
    isEtaDensePrimeSet_primes_modEq_one hq.one_le hη₀ hη₁, 5, fun p hp hp5 ↦ ?_⟩
  have hle_real : ((modPrimeValueSet (Polynomial.X ^ n : ℤ[X]) p).card : ℝ) ≤
      (p : ℝ) / 2 + 1 / 2 :=
    (Nat.cast_le.mpr ((card_modPrimeValueSet_X_pow_le hp.1 hq hqn hp.2).trans
      (Nat.add_le_add_left (Nat.div_le_div_left hq.two_le (by omega)) 1))).trans
      (one_add_pred_div_two_cast_le hp.1.one_le)
  have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  linarith

/-- Every power polynomial $X^n$ with $n \ge 2$ is shrinking. -/
theorem isShrinkingPoly_X_pow {n : ℕ} (hn : 2 ≤ n) :
    IsShrinkingPoly (Polynomial.X ^ n : ℤ[X]) := by
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact (isEtaMuShrinkingPoly_X_pow hq hqn).isShrinkingPoly (by norm_num)

/-! ### Cubic example: $X^3 + X$ -/

private lemma zmod_prime_ge_five_ne_zero {p : ℕ} (hp5 : 5 ≤ p)
    (c : ℕ) (hc0 : 0 < c) (hc : c < 5) : (c : ZMod p) ≠ 0 := by
  intro h
  have hle : p ≤ c := Nat.le_of_dvd hc0 ((ZMod.natCast_eq_zero_iff c p).mp h)
  omega

private lemma card_filter_poly_roots_le {α : Type*} [CommRing α] [IsDomain α]
    (s : Finset α) (P : Polynomial α) [DecidablePred (fun x ↦ P.eval x = 0)]
    (hP : P ≠ 0) {n : ℕ} (hdeg : P.natDegree ≤ n) :
    (s.filter (fun x ↦ P.eval x = 0)).card ≤ n := by
  classical
  have hsub : s.filter (fun x ↦ P.eval x = 0) ⊆ P.roots.toFinset := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact hx.2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))

private lemma conic_point_exists {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ z₀ x₀ : ZMod p, z₀ ^ 2 + 3 * x₀ ^ 2 = -4 := by
  have hpfact : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := zmod_prime_ge_five_ne_zero hp5 3 (by omega) (by omega)
  have huniv : (Finset.univ : Finset (ZMod p)).card = p := by rw [Finset.card_univ, ZMod.card p]
  let sqSet : Finset (ZMod p) := Finset.univ.image (fun z : ZMod p ↦ z ^ 2)
  let rhsSet : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ -4 - 3 * x ^ 2)
  have hfib_zero : (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = 0)).card = 1 := by
    have heq : Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = 0) = {0} := by ext z; simp
    rw [heq, Finset.card_singleton]
  have hfib_le : ∀ w : ZMod p, (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = w)).card ≤ 2 := by
    intro w
    let P : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C w
    have hdeg : P.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree = 2 := by simp
      exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by simp [h1] : (Polynomial.C w : Polynomial (ZMod p)).natDegree < _)).trans h1
    have hne : P ≠ 0 := fun h ↦ by simp [h] at hdeg
    simpa [P, sub_eq_zero] using card_filter_poly_roots_le Finset.univ P hne hdeg.le
  have hp_sum : p = ∑ w ∈ sqSet, (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = w)).card := by
    calc
      p = (Finset.univ : Finset (ZMod p)).card := huniv.symm
      _ = ∑ w ∈ sqSet, (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = w)).card :=
          Finset.card_eq_sum_card_fiberwise
            (fun z _ ↦ Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)
  have h0_mem : (0 : ZMod p) ∈ sqSet := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hsq_bound : p + 1 ≤ 2 * sqSet.card := by
    have hsplit := Finset.add_sum_erase sqSet
      (fun w ↦ (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = w)).card) h0_mem
    have hrest : ∑ w ∈ sqSet.erase 0, (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = w)).card ≤
        2 * (sqSet.erase 0).card := by
      simpa [mul_comm] using
        (Finset.sum_le_sum fun w _ ↦ hfib_le w :
          ∑ w ∈ sqSet.erase 0, (Finset.univ.filter (fun z : ZMod p ↦ z ^ 2 = w)).card ≤
            ∑ _w ∈ sqSet.erase 0, 2)
    have herase : (sqSet.erase 0).card + 1 = sqSet.card := Finset.card_erase_add_one h0_mem
    omega
  have hrhs_card : rhsSet.card = sqSet.card := by
    have heq : rhsSet = sqSet.image (fun w ↦ -4 - 3 * w) := by ext y; simp [rhsSet, sqSet]
    rw [heq, Finset.card_image_of_injective]
    exact fun a b hab ↦ mul_left_cancel₀ h3 (by linear_combination -hab)
  have hinter : 0 < (sqSet ∩ rhsSet).card := by
    have hunion : (sqSet ∪ rhsSet).card ≤ p := (Finset.card_le_univ _).trans_eq (ZMod.card p)
    have hci := Finset.card_union_add_card_inter sqSet rhsSet
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter
  obtain ⟨z₀, _, hz₀⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
  obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
  exact ⟨z₀, x₀, by rw [hz₀, ← hx₀]; ring⟩

private lemma conic_param_mem {p : ℕ} [Fact p.Prime] (z₀ x₀ t : ZMod p) (ht : t ^ 2 + 3 ≠ 0)
    (hconic : z₀ ^ 2 + 3 * x₀ ^ 2 = -4) :
    (z₀ - 2 * t * (t * z₀ + 3 * x₀) / (t ^ 2 + 3)) ^ 2 +
      3 * (x₀ - 2 * (t * z₀ + 3 * x₀) / (t ^ 2 + 3)) ^ 2 = -4 := by
  have hcalc : (z₀ - 2 * t * (t * z₀ + 3 * x₀) / (t ^ 2 + 3)) ^ 2 +
      3 * (x₀ - 2 * (t * z₀ + 3 * x₀) / (t ^ 2 + 3)) ^ 2 = z₀ ^ 2 + 3 * x₀ ^ 2 := by
    field_simp [ht]; ring
  rw [hcalc, hconic]

private lemma conic_slope_eq {p : ℕ} [Fact p.Prime] (z₀ x₀ t : ZMod p) (ht : t ^ 2 + 3 ≠ 0) :
    (z₀ - 2 * t * (t * z₀ + 3 * x₀) / (t ^ 2 + 3)) - z₀ =
      t * ((x₀ - 2 * (t * z₀ + 3 * x₀) / (t ^ 2 + 3)) - x₀) := by
  field_simp [ht]; ring

private lemma card_conic_ge_pred {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp5 : 5 ≤ p) :
    p - 1 ≤ ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun q ↦ q.1 ^ 2 + 3 * q.2 ^ 2 = -4)).card := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_prime_ge_five_ne_zero hp5 2 (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_prime_ge_five_ne_zero hp5 3 (by omega) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := zmod_prime_ge_five_ne_zero hp5 4 (by omega) (by omega)
  have huniv : (Finset.univ : Finset (ZMod p)).card = p := by rw [Finset.card_univ, ZMod.card p]
  obtain ⟨z₀, x₀, hconic₀⟩ := conic_point_exists hp hp5
  let C := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q ↦ q.1 ^ 2 + 3 * q.2 ^ 2 = -4)
  let T := (Finset.univ : Finset (ZMod p)).filter (fun t ↦ t ^ 2 + 3 ≠ 0)
  have hT_card : p - 2 ≤ T.card := by
    let P : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C 3
    have hdeg : P.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree = 2 := by simp
      exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by simp [h1] : (Polynomial.C (3 : ZMod p)).natDegree < _)).trans h1
    have hbad_le : ((Finset.univ : Finset (ZMod p)).filter (fun t ↦ t ^ 2 + 3 = 0)).card ≤ 2 := by
      simpa [P] using card_filter_poly_roots_le Finset.univ P (fun h ↦ by simp [h] at hdeg) hdeg.le
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun t : ZMod p ↦ t ^ 2 + 3 ≠ 0)
    rw [huniv] at hpart
    have heq : Finset.univ.filter (fun t : ZMod p ↦ ¬t ^ 2 + 3 ≠ 0) =
        Finset.univ.filter (fun t : ZMod p ↦ t ^ 2 + 3 = 0) := by ext; simp
    rw [heq] at hpart
    change T.card + _ = p at hpart
    omega
  let xFn : ZMod p → ZMod p := fun t ↦ x₀ - 2 * (t * z₀ + 3 * x₀) / (t ^ 2 + 3)
  let zFn : ZMod p → ZMod p := fun t ↦ z₀ - 2 * t * (t * z₀ + 3 * x₀) / (t ^ 2 + 3)
  let φ : ZMod p → ZMod p × ZMod p := fun t ↦ (zFn t, xFn t)
  have hx₀_ne : z₀ = 0 → x₀ ≠ 0 := fun hz hx ↦ by
    rw [hz, hx] at hconic₀; exact h4 (by linear_combination hconic₀)
  have htz_of_xEq : ∀ t, t ^ 2 + 3 ≠ 0 → xFn t = x₀ → t * z₀ + 3 * x₀ = 0 := fun t ht hx ↦ by
    have hnum0 : 2 * (t * z₀ + 3 * x₀) / (t ^ 2 + 3) = 0 := by
      have h1 : x₀ - 2 * (t * z₀ + 3 * x₀) / (t ^ 2 + 3) = x₀ := hx
      linear_combination -h1
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hnum0).resolve_right ht)).resolve_left h2
  have hφ_ne : ∀ t ∈ T, φ t ≠ (-z₀, x₀) := fun t ht hEq ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have htz := htz_of_xEq t ht (congrArg Prod.snd hEq)
    have hz0' : zFn t = z₀ := by simp [zFn, mul_assoc, htz]
    have hz0 : z₀ = 0 := (mul_eq_zero.mp
      (by linear_combination hz0'.symm.trans (congrArg Prod.fst hEq) : 2 * z₀ = 0)).resolve_left h2
    exact hx₀_ne hz0 ((mul_eq_zero.mp (by simpa [hz0] using htz)).resolve_left h3)
  have hφ_inj : Set.InjOn φ (T : Set (ZMod p)) := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hx_eq : xFn t₁ = xFn t₂ := congrArg Prod.snd hEq
    have hz_eq : zFn t₁ = zFn t₂ := congrArg Prod.fst hEq
    by_cases h1 : xFn t₁ = x₀
    · have htz1 := htz_of_xEq t₁ ht₁ h1
      have htz2 := htz_of_xEq t₂ ht₂ (hx_eq.symm.trans h1)
      have hz₀_ne : z₀ ≠ 0 := fun hz ↦
        hx₀_ne hz ((mul_eq_zero.mp (by simpa [hz] using htz1)).resolve_left h3)
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination htz1 - htz2 : (t₁ - t₂) * z₀ = 0)).resolve_right hz₀_ne)
    · have hslope1 : zFn t₁ - z₀ = t₁ * (xFn t₁ - x₀) := conic_slope_eq z₀ x₀ t₁ ht₁
      have hslope2 : zFn t₂ - z₀ = t₂ * (xFn t₂ - x₀) := conic_slope_eq z₀ x₀ t₂ ht₂
      rw [hz_eq, hx_eq] at hslope1
      have hsub : (t₁ - t₂) * (xFn t₂ - x₀) = 0 := by
        rw [sub_mul, hslope1.symm.trans hslope2, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (hx_eq ▸ h1)))
  have hsub_ins : insert (-z₀, x₀) (T.image φ) ⊆ C := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; simpa [neg_sq] using hconic₀
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq'
      simp only [T, C, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact conic_param_mem z₀ x₀ t ht hconic₀
  have hnot_mem : (-z₀, x₀) ∉ T.image φ := fun hmem ↦
    let ⟨t, ht, hEq⟩ := Finset.mem_image.mp hmem; hφ_ne t ht hEq
  have hcard_ins : (insert (-z₀, x₀) (T.image φ)).card = T.card + 1 := by
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn hφ_inj]
  exact le_trans (by omega : p - 1 ≤ T.card + 1) (hcard_ins ▸ Finset.card_le_card hsub_ins)

private lemma card_fiber_X_cubed_add_X_bounds {p : ℕ} [Fact p.Prime] (y : ZMod p)
    (hy : y ∈ modPrimeValueSet (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]) p) :
    1 ≤ (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 + x = y)).card ∧
      (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 + x = y)).card ≤ 3 := by
  rw [mem_modPrimeValueSet] at hy
  obtain ⟨_, x₀, hx₀⟩ := hy
  have h1 : 1 ≤ (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 + x = y)).card :=
    Finset.card_pos.mpr
      ⟨x₀, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simpa using hx₀⟩
  let P : Polynomial (ZMod p) := Polynomial.X ^ 3 + Polynomial.X - Polynomial.C y
  have hdeg_le : P.natDegree ≤ 3 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
  have hcoeff3 : P.coeff 3 = 1 := by
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X_of_ne_one (by decide : 3 ≠ 1),
      Polynomial.coeff_C_of_ne_zero (by decide : 3 ≠ 0)]
  have h3le : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 + x = y)).card ≤ 3 := by
    simpa [P, sub_eq_zero] using
      card_filter_poly_roots_le Finset.univ P (fun h ↦ by simp [h] at hcoeff3) hdeg_le
  exact ⟨h1, h3le⟩

private lemma card_Soff_X_cubed_add_X_ge {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp5 : 5 ≤ p) :
    p - 3 ≤ ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun q ↦ q.1 ≠ q.2 ∧ q.1 ^ 3 + q.1 = q.2 ^ 3 + q.2)).card := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_prime_ge_five_ne_zero hp5 2 (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := zmod_prime_ge_five_ne_zero hp5 3 (by omega) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := zmod_prime_ge_five_ne_zero hp5 4 (by omega) (by omega)
  let Soff : Finset (ZMod p × ZMod p) :=
    (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun q ↦ q.1 ≠ q.2 ∧ q.1 ^ 3 + q.1 = q.2 ^ 3 + q.2)
  let C : Finset (ZMod p × ZMod p) :=
    (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q ↦ q.1 ^ 2 + 3 * q.2 ^ 2 = -4)
  let B : Finset (ZMod p × ZMod p) := C.filter (fun q ↦ q.1 ≠ 3 * q.2)
  have hSoff_eq_B : Soff.card = B.card := by
    refine Finset.card_bij (fun q _ ↦ (2 * q.2 + q.1, q.1)) ?_ ?_ ?_
    · rintro ⟨x₁, x₂⟩ hq
      simp only [Soff, B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨?_, fun heq ↦ hq.1 (sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination heq : 2 * (x₂ - x₁) = 0)).resolve_left h2)).symm⟩
      have hprod : (x₁ - x₂) * ((2 * x₂ + x₁) ^ 2 + 3 * x₁ ^ 2 + 4) = 0 := by
        calc
          (x₁ - x₂) * ((2 * x₂ + x₁) ^ 2 + 3 * x₁ ^ 2 + 4)
              = 4 * ((x₁ ^ 3 + x₁) - (x₂ ^ 3 + x₂)) := by ring
          _ = 0 := by rw [hq.2, sub_self, mul_zero]
      linear_combination (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hq.1)
    · rintro ⟨x₁, x₂⟩ _ ⟨y₁, y₂⟩ _ heq
      have hfst : 2 * x₂ + x₁ = 2 * y₂ + y₁ := congrArg Prod.fst heq
      have hsnd : x₁ = y₁ := congrArg Prod.snd heq
      subst hsnd
      have hx2 : x₂ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination hfst : 2 * (x₂ - y₂) = 0)).resolve_left h2)
      subst hx2; rfl
    · rintro ⟨z, x⟩ hq
      simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(x, (z - x) / 2), ?_, by ext <;> simp [mul_div_cancel₀ _ h2]⟩
      simp only [Soff, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun heq ↦ hq.2 ?_, ?_⟩
      · have hzx : z - x = 2 * x := by
          have h := congrArg (fun t ↦ 2 * t) heq.symm
          rwa [mul_div_cancel₀ _ h2] at h
        linear_combination hzx
      have hdiff : 4 * ((x ^ 3 + x) - (((z - x) / 2) ^ 3 + (z - x) / 2)) = 0 := by
        have h1 : 4 * ((x ^ 3 + x) - (((z - x) / 2) ^ 3 + (z - x) / 2)) =
            (x - (z - x) / 2) * (z ^ 2 + 3 * x ^ 2 + 4) := by field_simp [h2]; ring
        rw [h1, hq.1]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h4)
  have hdiag_le : (C.filter (fun q ↦ q.1 = 3 * q.2)).card ≤ 2 := by
    let P : Polynomial (ZMod p) := Polynomial.C 3 * Polynomial.X ^ 2 + 1
    have hdeg_le : P.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    have hcoeff2 : P.coeff 2 = 3 := by simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hne : P ≠ 0 := fun h ↦ by simp [h] at hcoeff2; exact h3 hcoeff2.symm
    have hinj : Set.InjOn (fun q : ZMod p × ZMod p ↦ q.2)
        ((C.filter (fun q ↦ q.1 = 3 * q.2) : Finset (ZMod p × ZMod p)) :
          Set (ZMod p × ZMod p)) := fun ⟨z₁, x₁⟩ h₁ ⟨z₂, x₂⟩ h₂ hxeq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      dsimp at hxeq; ext <;> [rw [h₁.2, h₂.2, hxeq]; exact hxeq]
    have hsub : (C.filter (fun q ↦ q.1 = 3 * q.2)).image (fun q ↦ q.2) ⊆
        Finset.univ.filter (fun x : ZMod p ↦ P.eval x = 0) := fun x hx ↦ by
      obtain ⟨⟨z, x'⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h12 : 4 * (3 * x' ^ 2 + 1) = 0 := by
        calc
          4 * (3 * x' ^ 2 + 1) = (3 * x') ^ 2 + 3 * x' ^ 2 + 4 := by ring
          _ = z ^ 2 + 3 * x' ^ 2 + 4 := by rw [← hmem.2]
          _ = 0 := by rw [hmem.1]; ring
      simpa [P] using (mul_eq_zero.mp h12).resolve_left h4
    calc
      (C.filter (fun q ↦ q.1 = 3 * q.2)).card
          = ((C.filter (fun q ↦ q.1 = 3 * q.2)).image (fun q ↦ q.2)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (fun x : ZMod p ↦ P.eval x = 0)).card := Finset.card_le_card hsub
      _ ≤ 2 := card_filter_poly_roots_le Finset.univ P hne hdeg_le
  have hC_split : C.card = B.card + (C.filter (fun q ↦ q.1 = 3 * q.2)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := C) (p := fun q ↦ q.1 ≠ 3 * q.2)
    simpa [B, not_ne_iff] using h.symm
  have hC_ge : p - 1 ≤ C.card := card_conic_ge_pred hp hp5
  change p - 3 ≤ Soff.card; omega

/-- For any prime $p \ge 5$, $|(X^3 + X)(\mathbb{F}_p)| \le \lfloor 2p/3 \rfloor + 2$. -/
theorem card_modPrimeValueSet_X_cubed_add_X_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (modPrimeValueSet (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]) p).card ≤ 2 * p / 3 + 2 := by
  classical
  have hpfact : Fact p.Prime := ⟨hp⟩
  have huniv : (Finset.univ : Finset (ZMod p)).card = p := by rw [Finset.card_univ, ZMod.card p]
  let V := modPrimeValueSet (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]) p
  let F : ZMod p → Finset (ZMod p) := fun y ↦ Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 + x = y)
  have heval : ∀ x : ZMod p,
      (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]).eval₂ (Int.castRingHom (ZMod p)) x = x ^ 3 + x :=
    fun x ↦ by simp
  have hfib_sum : ∑ y ∈ V, (F y).card = p := by
    calc
      ∑ y ∈ V, (F y).card = (Finset.univ : Finset (ZMod p)).card :=
        (Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod p ↦ x ^ 3 + x) fun x _ ↦
          mem_modPrimeValueSet.mpr ⟨hp.pos, x, heval x⟩).symm
      _ = p := huniv
  let Soff : Finset (ZMod p × ZMod p) :=
    (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun q ↦ q.1 ≠ q.2 ∧ q.1 ^ 3 + q.1 = q.2 ^ 3 + q.2)
  have hoff_sum : ∑ y ∈ V, ((F y).card * (F y).card - (F y).card) = Soff.card := by
    rw [Finset.sum_congr rfl fun y _ ↦ (Finset.offDiag_card (F y)).symm]
    have hdisj : (V : Set (ZMod p)).PairwiseDisjoint (fun y ↦ (F y).offDiag) := by
      intro y₁ _ y₂ _ hne
      change Disjoint (F y₁).offDiag (F y₂).offDiag
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      simp only [Finset.mem_offDiag, F, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      exact hne (hq₁.1.symm.trans hq₂.1)
    have hbi : V.biUnion (fun y ↦ (F y).offDiag) = Soff := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_offDiag, F, Finset.mem_filter, Finset.mem_univ,
        true_and, Soff]
      exact ⟨fun ⟨_, _, hy1, hy2, hne⟩ ↦ ⟨hne, hy1.trans hy2.symm⟩,
        fun ⟨hne, heq⟩ ↦ ⟨q.1 ^ 3 + q.1,
          mem_modPrimeValueSet.mpr ⟨hp.pos, q.1, heval q.1⟩, rfl, heq.symm, hne⟩⟩
    rw [← hbi, Finset.card_biUnion hdisj]
  have hpt : ∀ y ∈ V, 3 + ((F y).card * (F y).card - (F y).card) ≤ 3 * (F y).card := by
    intro y hy
    obtain ⟨h1, h3'⟩ := card_fiber_X_cubed_add_X_bounds y hy
    set k := (F y).card
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with hk | hk | hk <;> simp [hk]
  have hV_ineq : 3 * V.card + Soff.card ≤ 3 * p := by
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 3,
      ← Finset.mul_sum] at hsum
    rw [hfib_sum, hoff_sum] at hsum
    exact hsum
  have hSoff_ge : p - 3 ≤ Soff.card := card_Soff_X_cubed_add_X_ge hp hp5
  have h3V : 3 * V.card ≤ 2 * p + 3 := by omega
  change V.card ≤ 2 * p / 3 + 2
  omega

/-- The polynomial $X^3 + X$ is $(1/2, 3/4)$-shrinking. -/
theorem isEtaMuShrinkingPoly_X_cubed_add_X :
    IsEtaMuShrinkingPoly (1 / 2) (3 / 4) (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]) := by
  rw [isEtaMuShrinkingPoly_iff]
  refine ⟨{p : ℕ | p.Prime}, isEtaDensePrimeSet_primes (by norm_num) (by norm_num),
    25, fun p hp hp25 ↦ ?_⟩
  have hdiv : ((2 * p / 3 : ℕ) : ℝ) ≤ 2 * (p : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; exact_mod_cast Nat.div_mul_le_self (2 * p) 3
  have hle_real : ((modPrimeValueSet (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]) p).card : ℝ) ≤
      2 * (p : ℝ) / 3 + 2 := by
    have h1 : ((2 * p / 3 + 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) / 3 + 2 := by
      rw [Nat.cast_add, Nat.cast_ofNat]; linarith
    exact (Nat.cast_le.mpr (card_modPrimeValueSet_X_cubed_add_X_le hp (by omega))).trans h1
  have hp25r : (25 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp25
  linarith

/-- The polynomial $X^3 + X$ is shrinking. -/
theorem isShrinkingPoly_X_cubed_add_X :
    IsShrinkingPoly (Polynomial.X ^ 3 + Polynomial.X : ℤ[X]) :=
  isEtaMuShrinkingPoly_X_cubed_add_X.isShrinkingPoly (by norm_num)

/-! ### Value-set asymptotics and singleton cover upper bound -/

private lemma abs_eval_sub_leading_le (f : ℤ[X]) {x : ℕ} (hx : 1 ≤ x) :
    |f.eval (x : ℤ) - f.leadingCoeff * (x : ℤ) ^ f.natDegree| ≤
      ((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℤ) *
        (x : ℤ) ^ (f.natDegree - 1) := by
  set d := f.natDegree
  have hsum : f.eval (x : ℤ) =
      f.leadingCoeff * (x : ℤ) ^ d + ∑ i ∈ Finset.range d, f.coeff i * (x : ℤ) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ,
      ← Polynomial.leadingCoeff]; ring
  rw [hsum, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hpow : (x : ℤ) ^ i ≤ (x : ℤ) ^ (d - 1) :=
    pow_le_pow_right₀ (by exact_mod_cast hx) (Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg x) i)]
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

private lemma eval_pos_of_ge (f : ℤ[X]) (hfdeg : 1 ≤ f.natDegree) (hflead : 0 < f.leadingCoeff)
    {x : ℕ}
    (hx : (∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs) * f.natDegree + 1 ≤ x) :
    (1 : ℤ) ≤ f.eval (x : ℤ) := by
  set d := f.natDegree
  set B := ∑ i ∈ Finset.range d, (f.coeff i).natAbs
  have ha1 : (1 : ℤ) ≤ f.leadingCoeff := hflead
  have hBd : B ≤ B * d := Nat.le_mul_of_pos_right B hfdeg
  have hBx : (B : ℤ) + 1 ≤ (x : ℤ) := by omega
  have hlow : f.leadingCoeff * (x : ℤ) ^ d - (B : ℤ) * (x : ℤ) ^ (d - 1) ≤ f.eval (x : ℤ) := by
    linarith [(abs_le.mp (abs_eval_sub_leading_le f (by omega : 1 ≤ x))).1]
  have hx_pow : (x : ℤ) ^ d = (x : ℤ) * (x : ℤ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hfdeg, pow_add, pow_one, mul_comm]
  have haxB : (1 : ℤ) ≤ f.leadingCoeff * (x : ℤ) - (B : ℤ) := by nlinarith
  have hx_pow_ge : (1 : ℤ) ≤ (x : ℤ) ^ (d - 1) := one_le_pow₀ (by omega : (1 : ℤ) ≤ x)
  nlinarith

private lemma int_pow_sub_pow_le {x y d i : ℕ} (hxy : x < y) (hy : 1 ≤ y) (hi : i < d)
    (hd : 2 ≤ d) :
    (y : ℤ) ^ i - (x : ℤ) ^ i ≤ ((y : ℤ) - (x : ℤ)) * (d : ℤ) * (y : ℤ) ^ (d - 2) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [pow_zero, sub_self]
    exact mul_nonneg (mul_nonneg (by omega) (Nat.cast_nonneg d)) (by positivity)
  · have hgeom : ((y : ℤ) - (x : ℤ)) *
        ∑ j ∈ Finset.range i, (y : ℤ) ^ j * (x : ℤ) ^ (i - 1 - j) = (y : ℤ) ^ i - (x : ℤ) ^ i :=
      (Commute.all (y : ℤ) (x : ℤ)).mul_geom_sum₂ i
    have hxy_int : (x : ℤ) ≤ (y : ℤ) := by exact_mod_cast hxy.le
    have hsum : ∑ j ∈ Finset.range i, (y : ℤ) ^ j * (x : ℤ) ^ (i - 1 - j) ≤
        (d : ℤ) * (y : ℤ) ^ (d - 2) := by
      have hterm : ∀ j ∈ Finset.range i,
          (y : ℤ) ^ j * (x : ℤ) ^ (i - 1 - j) ≤ (y : ℤ) ^ (d - 2) := fun j hj ↦ by
        have hj_lt : j < i := Finset.mem_range.mp hj
        calc
          (y : ℤ) ^ j * (x : ℤ) ^ (i - 1 - j) ≤ (y : ℤ) ^ j * (y : ℤ) ^ (i - 1 - j) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxy_int _) (by positivity)
          _ = (y : ℤ) ^ (i - 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ ≤ (y : ℤ) ^ (d - 2) := pow_le_pow_right₀ (by omega) (by omega)
      calc
        ∑ j ∈ Finset.range i, (y : ℤ) ^ j * (x : ℤ) ^ (i - 1 - j)
            ≤ ∑ _j ∈ Finset.range i, (y : ℤ) ^ (d - 2) := Finset.sum_le_sum hterm
        _ = (i : ℤ) * (y : ℤ) ^ (d - 2) := by simp
        _ ≤ (d : ℤ) * (y : ℤ) ^ (d - 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (by positivity)
    rw [← hgeom, mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (by omega)

private lemma eval_strictMono_of_ge (f : ℤ[X]) (hfdeg : 1 ≤ f.natDegree)
    (hflead : 0 < f.leadingCoeff) {x y : ℕ} (hxy : x < y)
    (hy : (∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs) * f.natDegree + 1 ≤ y) :
    f.eval (x : ℤ) < f.eval (y : ℤ) := by
  set d := f.natDegree
  set B := ∑ i ∈ Finset.range d, (f.coeff i).natAbs
  have ha1 : (1 : ℤ) ≤ f.leadingCoeff := hflead
  have hy0 : (0 : ℤ) < (y : ℤ) := by omega
  have hdyx : (0 : ℤ) < (y : ℤ) - (x : ℤ) := by omega
  have hsum_eval : ∀ z : ℕ, f.eval (z : ℤ) =
      f.leadingCoeff * (z : ℤ) ^ d + ∑ i ∈ Finset.range d, f.coeff i * (z : ℤ) ^ i := fun z ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ,
      ← Polynomial.leadingCoeff]; ring
  have hdiff : f.eval (y : ℤ) - f.eval (x : ℤ) =
      f.leadingCoeff * ((y : ℤ) ^ d - (x : ℤ) ^ d) +
        ∑ i ∈ Finset.range d, f.coeff i * ((y : ℤ) ^ i - (x : ℤ) ^ i) := by
    rw [hsum_eval y, hsum_eval x, add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpow_d : ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 1) ≤ (y : ℤ) ^ d - (x : ℤ) ^ d := by
    rw [← (Commute.all (y : ℤ) (x : ℤ)).mul_geom_sum₂ d]
    refine mul_le_mul_of_nonneg_left ?_ hdyx.le
    simpa using Finset.single_le_sum (f := fun j ↦ (y : ℤ) ^ j * (x : ℤ) ^ (d - 1 - j))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : d - 1 < d))
  have hmain : ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 1) ≤
      f.leadingCoeff * ((y : ℤ) ^ d - (x : ℤ) ^ d) := by
    have hge0 : (0 : ℤ) ≤ ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 1) := by positivity
    calc
      ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 1) ≤ 1 * ((y : ℤ) ^ d - (x : ℤ) ^ d) := by
          simpa using hpow_d
      _ ≤ f.leadingCoeff * ((y : ℤ) ^ d - (x : ℤ) ^ d) :=
          mul_le_mul_of_nonneg_right ha1 (hge0.trans hpow_d)
  rcases Nat.eq_or_lt_of_le hfdeg with hd1 | hd2
  · have hrem : ∑ i ∈ Finset.range d, f.coeff i * ((y : ℤ) ^ i - (x : ℤ) ^ i) = 0 := by
      simp [d, ← hd1]
    have hpos : (0 : ℤ) < ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 1) :=
      mul_pos hdyx (pow_pos hy0 _)
    linarith [hdiff, hrem, hmain]
  · have hrem_abs : |∑ i ∈ Finset.range d, f.coeff i * ((y : ℤ) ^ i - (x : ℤ) ^ i)| ≤
        (B : ℤ) * (d : ℤ) * ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_eq : (B : ℤ) * (d : ℤ) * ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 2) =
          ∑ i ∈ Finset.range d,
            ((f.coeff i).natAbs : ℤ) * (((y : ℤ) - (x : ℤ)) * (d : ℤ) * (y : ℤ) ^ (d - 2)) := by
        simp only [B, Nat.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hnonneg : (0 : ℤ) ≤ (y : ℤ) ^ i - (x : ℤ) ^ i := by
        have hxy_int : (x : ℤ) ≤ (y : ℤ) := by exact_mod_cast hxy.le
        exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hxy_int i)
      rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_left
        (int_pow_sub_pow_le hxy (by omega) (Finset.mem_range.mp hi) hd2) (by positivity)
    have hBd_lt : (B : ℤ) * (d : ℤ) < (y : ℤ) := by exact_mod_cast (by omega : B * d < y)
    have hy_pow_split : (y : ℤ) ^ (d - 1) = (y : ℤ) * (y : ℤ) ^ (d - 2) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
    have hgap : (B : ℤ) * (d : ℤ) * ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 2) <
        ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 1) := by
      rw [hy_pow_split]
      have hpos_mul : (0 : ℤ) < ((y : ℤ) - (x : ℤ)) * (y : ℤ) ^ (d - 2) :=
        mul_pos hdyx (pow_pos hy0 _)
      nlinarith
    linarith [hdiff, hmain, (abs_le.mp hrem_abs).1, hgap]

private lemma rpow_inv_pow {y : ℝ} (hy : 0 ≤ y) {d : ℕ} (hd : 1 ≤ d) :
    (y ^ (1 / (d : ℝ))) ^ d = y := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [← Real.rpow_natCast (y ^ (1 / (d : ℝ))) d, ← Real.rpow_mul hy,
    one_div_mul_cancel hd_pos.ne', Real.rpow_one]

private lemma abs_eval_sub_leading_real_le (f : ℤ[X]) {x : ℕ} (hx : 1 ≤ x) :
    |((f.eval (x : ℤ) : ℤ) : ℝ) - (f.leadingCoeff : ℝ) * (x : ℝ) ^ f.natDegree| ≤
      ((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℝ) *
        (x : ℝ) ^ (f.natDegree - 1) := by
  have hz : ((|f.eval (x : ℤ) - f.leadingCoeff * (x : ℤ) ^ f.natDegree| : ℤ) : ℝ) ≤
      ((((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℤ) *
        (x : ℤ) ^ (f.natDegree - 1) : ℤ) : ℝ) :=
    Int.cast_le.mpr (abs_eval_sub_leading_le f hx)
  rwa [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast] at hz

private lemma rpow_inv_ge_of_pow_le {a K : ℝ} {d N : ℕ} (ha : 0 < a) (hK : 0 ≤ K) (hd : 1 ≤ d)
    (hN : a * K ^ d ≤ (N : ℝ)) : K ≤ ((N : ℝ) / a) ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpow : K ^ d ≤ (N : ℝ) / a := (le_div_iff₀ ha).mpr (by linarith [hN])
  have hr := Real.rpow_le_rpow (pow_nonneg hK d) hpow (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
  rw [← Real.rpow_natCast K d, ← Real.rpow_mul hK, mul_one_div_cancel hd_pos.ne',
    Real.rpow_one] at hr
  exact hr

private lemma eval_upper_pt_le (f : ℤ[X]) (hfdeg : 1 ≤ f.natDegree) (hflead : 0 < f.leadingCoeff)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {N x : ℕ} (hx : 1 ≤ x)
    (hM1 : ((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℝ) ≤
      (f.leadingCoeff : ℝ) * (1 - (1 - γ) ^ f.natDegree) *
        (((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ))))
    (hxle : (x : ℝ) ≤ (1 - γ) * ((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ))) :
    ((f.eval (x : ℤ) : ℤ) : ℝ) ≤ (N : ℝ) := by
  set d := f.natDegree
  set a : ℝ := (f.leadingCoeff : ℝ)
  set B : ℕ := ∑ i ∈ Finset.range d, (f.coeff i).natAbs
  set M : ℝ := ((N : ℝ) / a) ^ (1 / (d : ℝ))
  have ha_pos : 0 < a := Int.cast_pos.mpr hflead
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hM_pow : M ^ d = (N : ℝ) / a := rpow_inv_pow (by positivity) hfdeg
  have habs_r : ((f.eval (x : ℤ) : ℤ) : ℝ) ≤ a * (x : ℝ) ^ d + (B : ℝ) * (x : ℝ) ^ (d - 1) := by
    linarith [(abs_le.mp (abs_eval_sub_leading_real_le f hx)).2]
  have hx_le_M : (x : ℝ) ≤ M := by nlinarith
  have hM_pow_split : M ^ d = M * M ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hfdeg, pow_add, pow_one, mul_comm]
  have hBM : (B : ℝ) * M ^ (d - 1) ≤ a * (1 - (1 - γ) ^ d) * M ^ d := by
    rw [hM_pow_split]
    calc
      (B : ℝ) * M ^ (d - 1) ≤ (a * (1 - (1 - γ) ^ d) * M) * M ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hM1 (pow_nonneg hM_nonneg _)
      _ = a * (1 - (1 - γ) ^ d) * (M * M ^ (d - 1)) := by ring
  calc
    ((f.eval (x : ℤ) : ℤ) : ℝ) ≤ a * (x : ℝ) ^ d + (B : ℝ) * (x : ℝ) ^ (d - 1) := habs_r
    _ ≤ a * ((1 - γ) * M) ^ d + (B : ℝ) * M ^ (d - 1) := by
          have h1 : (x : ℝ) ^ d ≤ ((1 - γ) * M) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg x) hxle d
          have h2 : (x : ℝ) ^ (d - 1) ≤ M ^ (d - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg x) hx_le_M (d - 1)
          gcongr
    _ ≤ a * ((1 - γ) ^ d * M ^ d) + a * (1 - (1 - γ) ^ d) * M ^ d := by
          rw [mul_pow]; linarith [hBM]
    _ = (N : ℝ) := by rw [show a * ((1 - γ) ^ d * M ^ d) + a * (1 - (1 - γ) ^ d) * M ^ d =
          a * M ^ d by ring, hM_pow]; field_simp [ha_pos.ne']

private lemma eval_lower_of_ge (f : ℤ[X]) (hfdeg : 1 ≤ f.natDegree) (hflead : 0 < f.leadingCoeff)
    {γ : ℝ} (hγ0 : 0 < γ) {X₁_nat x : ℕ}
    (hX₁ : ((∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs : ℕ) : ℝ) /
      ((f.leadingCoeff : ℝ) * (1 - 1 / (1 + γ) ^ f.natDegree)) < (X₁_nat : ℝ))
    (hx : max X₁_nat 1 ≤ x) :
    ((f.leadingCoeff : ℝ) / (1 + γ) ^ f.natDegree) * (x : ℝ) ^ f.natDegree ≤
      ((f.eval (x : ℤ) : ℤ) : ℝ) := by
  set d := f.natDegree
  set a : ℝ := (f.leadingCoeff : ℝ)
  set B : ℕ := ∑ i ∈ Finset.range d, (f.coeff i).natAbs
  have ha_pos : 0 < a := Int.cast_pos.mpr hflead
  have hd_ne : d ≠ 0 := by omega
  have h1pγ_pow_gt : 1 < (1 + γ) ^ d := one_lt_pow₀ (by linarith) hd_ne
  have hden_pos : 0 < a * (1 - 1 / (1 + γ) ^ d) := by
    have h1 : 1 / (1 + γ) ^ d < 1 := (div_lt_one (by positivity)).mpr h1pγ_pow_gt; positivity
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx_gt : (B : ℝ) / (a * (1 - 1 / (1 + γ) ^ d)) < (x : ℝ) :=
    hX₁.trans_le (by exact_mod_cast (le_max_left _ _).trans hx)
  have hBx : (B : ℝ) < (x : ℝ) * (a * (1 - 1 / (1 + γ) ^ d)) := (div_lt_iff₀ hden_pos).mp hx_gt
  have hlow : a * (x : ℝ) ^ d - (B : ℝ) * (x : ℝ) ^ (d - 1) ≤ ((f.eval (x : ℤ) : ℤ) : ℝ) := by
    linarith [(abs_le.mp (abs_eval_sub_leading_real_le f hx1)).1]
  have hx_pow : (x : ℝ) ^ d = (x : ℝ) * (x : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hfdeg, pow_add, pow_one, mul_comm]
  have hax : (a / (1 + γ) ^ d) * (x : ℝ) ≤ a * (x : ℝ) - (B : ℝ) := by
    have : (B : ℝ) ≤ (a - a / (1 + γ) ^ d) * (x : ℝ) := by
      have heq : a * (1 - 1 / (1 + γ) ^ d) = a - a / (1 + γ) ^ d := by ring
      nlinarith [hBx, heq]
    linarith
  calc
    (a / (1 + γ) ^ d) * (x : ℝ) ^ d
        = ((a / (1 + γ) ^ d) * (x : ℝ)) * (x : ℝ) ^ (d - 1) := by rw [hx_pow]; ring
    _ ≤ (a * (x : ℝ) - (B : ℝ)) * (x : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hax (by positivity)
    _ = a * (x : ℝ) ^ d - (B : ℝ) * (x : ℝ) ^ (d - 1) := by rw [hx_pow]; ring
    _ ≤ ((f.eval (x : ℤ) : ℤ) : ℝ) := hlow

/-- **Polynomial value-set asymptotic**: for $f \in \mathbb{Z}[X]$ of degree $d \ge 1$ and
positive leading coefficient $a > 0$, $|f_N| = (1 + o(1)) (N / a)^{1/d}$. -/
theorem exists_card_natValueSetUpTo_bounds (f : ℤ[X]) (hfdeg : 1 ≤ f.natDegree)
    (hflead : 0 < f.leadingCoeff) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 - ε) * ((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ)) ≤
          ((natValueSetUpTo f N).card : ℝ) ∧
        ((natValueSetUpTo f N).card : ℝ) ≤
          (1 + ε) * ((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ)) := by
  intro ε hε
  set d := f.natDegree
  set a : ℝ := (f.leadingCoeff : ℝ)
  have ha_pos : 0 < a := Int.cast_pos.mpr hflead
  have hd_ne : d ≠ 0 := by omega
  let B : ℕ := ∑ i ∈ Finset.range d, (f.coeff i).natAbs
  let X₀ : ℕ := B * d + 1
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  let γ : ℝ := δ / 2
  have hγ_eq : γ = δ / 2 := rfl
  have hγ_pos : 0 < γ := half_pos hδ_pos
  have hγ_le : γ ≤ 1 / 4 := by rw [hγ_eq]; linarith
  have h1mγ_pos : 0 < 1 - γ := by linarith
  have h1pγ_pos : 0 < 1 + γ := by linarith
  have h1mγ_pow_lt : (1 - γ) ^ d < 1 := pow_lt_one₀ h1mγ_pos.le (by linarith) hd_ne
  obtain ⟨X₁_nat, hX₁_nat⟩ := exists_nat_gt ((B : ℝ) / (a * (1 - 1 / (1 + γ) ^ d)))
  let X₁ : ℕ := max X₁_nat 1
  let Kmax : ℝ := max (max ((B : ℝ) / (a * (1 - (1 - γ) ^ d))) ((X₀ : ℝ) / γ))
    (max ((X₁ : ℝ) / (1 + γ)) (1 / γ))
  have hKmax_nonneg : 0 ≤ Kmax :=
    le_trans (by positivity : (0 : ℝ) ≤ 1 / γ) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (a * Kmax ^ d)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  let M : ℝ := ((N : ℝ) / a) ^ (1 / (d : ℝ))
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hM_pow : M ^ d = (N : ℝ) / a := rpow_inv_pow (by positivity) hfdeg
  have hKmax_le_M : Kmax ≤ M := rpow_inv_ge_of_pow_le ha_pos hKmax_nonneg hfdeg
    (hN₀.trans (by exact_mod_cast (le_max_left N₀ 1).trans hN))
  have hM1 : (B : ℝ) ≤ a * (1 - (1 - γ) ^ d) * M := by
    have hpos_c : 0 < a * (1 - (1 - γ) ^ d) := by
      have : 0 < 1 - (1 - γ) ^ d := sub_pos.mpr h1mγ_pow_lt; positivity
    exact ((div_le_iff₀ hpos_c).mp (((le_max_left _ ((X₀ : ℝ) / γ)).trans
      (le_max_left _ _)).trans hKmax_le_M)).trans_eq (by ring)
  have hM2 : (X₀ : ℝ) ≤ γ * M := by
    have h := ((le_max_right ((B : ℝ) / (a * (1 - (1 - γ) ^ d))) _).trans
      (le_max_left _ _)).trans hKmax_le_M
    rwa [div_le_iff₀ hγ_pos, mul_comm] at h
  have hM3 : (X₁ : ℝ) ≤ (1 + γ) * M := by
    have h := ((le_max_left _ (1 / γ)).trans (le_max_right _ _)).trans hKmax_le_M
    rwa [div_le_iff₀ h1pγ_pos, mul_comm] at h
  have hM4 : (1 : ℝ) ≤ γ * M := by
    have h := ((le_max_right ((X₁ : ℝ) / (1 + γ)) _).trans (le_max_right _ _)).trans hKmax_le_M
    rwa [div_le_iff₀ hγ_pos, mul_comm] at h
  let g : ℕ → ℕ := fun x ↦ (f.eval (x : ℤ)).toNat
  refine ⟨?_, ?_⟩
  · let U := Finset.Icc X₀ ⌊(1 - γ) * M⌋₊
    have hsub : U.image g ⊆ natValueSetUpTo f N := fun n hn ↦ by
      obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hn; rw [Finset.mem_Icc] at hxU
      have hx1 : (1 : ℤ) ≤ f.eval (x : ℤ) := eval_pos_of_ge f hfdeg hflead hxU.1
      have hxN : f.eval (x : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast eval_upper_pt_le f hfdeg hflead hγ_pos.le (by omega) hM1
          ((Nat.cast_le.mpr hxU.2).trans (Nat.floor_le (mul_nonneg h1mγ_pos.le hM_nonneg)))
      rw [mem_natValueSetUpTo]; dsimp [g]; exact ⟨by omega, by omega, x, by omega⟩
    have hinj : Set.InjOn g (U : Set ℕ) := fun x hx y hy heq ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
      have hx1 := eval_pos_of_ge f hfdeg hflead hx.1
      have hy1 := eval_pos_of_ge f hfdeg hflead hy.1
      have hfeq : f.eval (x : ℤ) = f.eval (y : ℤ) := by dsimp [g] at heq; omega
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd hfeq (eval_strictMono_of_ge f hfdeg hflead hlt hy.1).ne
      · rfl
      · exact absurd hfeq.symm (eval_strictMono_of_ge f hfdeg hflead hgt hx.1).ne
    have hX₀_le : X₀ ≤ ⌊(1 - γ) * M⌋₊ :=
      Nat.le_floor (hM2.trans (mul_le_mul_of_nonneg_right (by linarith) hM_nonneg))
    have hU_real : (1 - γ) * M - (X₀ : ℝ) ≤ ((U.image g).card : ℝ) := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.cast_sub (by omega),
        Nat.cast_add ⌊(1 - γ) * M⌋₊ 1, Nat.cast_one]
      linarith [Nat.lt_floor_add_one ((1 - γ) * M)]
    have hδγ : (1 - δ) * M ≤ (1 - γ) * M - (X₀ : ℝ) := by
      have : (1 - γ) * M - (1 - δ) * M = γ * M := by rw [hγ_eq]; ring
      linarith [hM2]
    exact (mul_le_mul_of_nonneg_right (by linarith) hM_nonneg).trans
      (hδγ.trans (hU_real.trans (by exact_mod_cast Finset.card_le_card hsub)))
  · have hsub : natValueSetUpTo f N ⊆ (Finset.range (⌊(1 + γ) * M⌋₊ + 1)).image g := fun n hn ↦ by
      rw [mem_natValueSetUpTo] at hn
      obtain ⟨hn1, hnN, x, hx_eq⟩ := hn
      refine Finset.mem_image.mpr
        ⟨x, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), by dsimp [g]; omega⟩
      by_cases hxX₁ : X₁ ≤ x
      · have h1 : (a / (1 + γ) ^ d) * (x : ℝ) ^ d ≤ (N : ℝ) :=
          (eval_lower_of_ge f hfdeg hflead hγ_pos hX₁_nat hxX₁).trans
            (by exact_mod_cast (show f.eval (x : ℤ) ≤ (N : ℤ) by omega))
        have hpow_le : (x : ℝ) ^ d ≤ ((1 + γ) * M) ^ d := by
          have h2 := (le_div_iff₀' (by positivity : 0 < a / (1 + γ) ^ d)).mpr h1
          rw [mul_pow, hM_pow]; convert h2 using 1; field_simp [ha_pos.ne']
        exact Nat.le_floor
          (le_of_pow_le_pow_left₀ hd_ne (mul_nonneg h1pγ_pos.le hM_nonneg) hpow_le)
      · exact (lt_of_not_ge hxX₁).le.trans (Nat.le_floor hM3)
    have hcard_le : ((natValueSetUpTo f N).card : ℝ) ≤ ((⌊(1 + γ) * M⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (Finset.card_range _).le)
    have hfloor_le : ((⌊(1 + γ) * M⌋₊ + 1 : ℕ) : ℝ) ≤ (1 + γ) * M + 1 := by
      rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le (mul_nonneg h1pγ_pos.le hM_nonneg)]
    have h1_le_δ : (1 + γ) * M + 1 ≤ (1 + δ) * M := by
      have : (1 + δ) * M - (1 + γ) * M = γ * M := by rw [hγ_eq]; ring
      linarith [hM4]
    exact hcard_le.trans (hfloor_le.trans
      (h1_le_δ.trans (mul_le_mul_of_nonneg_right (by linarith) hM_nonneg)))

/-- **Singleton covering upper bound**: for $f \in \mathbb{Z}[X]$ of degree $d \ge 1$ and
positive leading coefficient, $H_{A, d}(f_N) \le C N^{2/d}$ for all sufficiently large $N$. -/
theorem exists_quasiProgPolyCoverCost_upper_singleton (f : ℤ[X]) (A : ℝ)
    (hfdeg : 1 ≤ f.natDegree) (hflead : 0 < f.leadingCoeff) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (quasiProgPolyCoverCost A f N : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / f.natDegree) := by
  obtain ⟨N₀, hN₀⟩ := exists_card_natValueSetUpTo_bounds f hfdeg hflead 1 one_pos
  refine ⟨4, by norm_num, max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hd_pos : (0 : ℝ) < (f.natDegree : ℝ) := by exact_mod_cast hfdeg
  have ha1 : (1 : ℝ) ≤ (f.leadingCoeff : ℝ) := by exact_mod_cast (hflead : (1 : ℤ) ≤ f.leadingCoeff)
  rcases (natValueSetUpTo f N).eq_empty_or_nonempty with hemp | hne
  · rw [quasiProgPolyCoverCost_eq_one_of_empty A f hN1 hemp, Nat.cast_one]
    linarith [Real.one_le_rpow (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)
      (by positivity : (0 : ℝ) ≤ 2 / f.natDegree)]
  · have hcast : (quasiProgPolyCoverCost A f N : ℝ) ≤ ((natValueSetUpTo f N).card : ℝ) ^ 2 := by
      exact_mod_cast quasiProgPolyCoverCost_le_sq_card A f hne
    have hcard_sq : ((natValueSetUpTo f N).card : ℝ) ^ 2 ≤
        4 * (((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ))) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hN₀ N ((le_max_left N₀ 1).trans hN)).2 2
      linarith [hsq]
    have hrpow_mono : ((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ)) ≤
        (N : ℝ) ^ (1 / (f.natDegree : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (div_le_self (Nat.cast_nonneg N) ha1) (by positivity)
    have hrpow_sq : ((N : ℝ) ^ (1 / (f.natDegree : ℝ))) ^ 2 =
        (N : ℝ) ^ ((2 : ℝ) / f.natDegree) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / (f.natDegree : ℝ))) 2,
        ← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; ring
    calc
      (quasiProgPolyCoverCost A f N : ℝ)
          ≤ 4 * (((N : ℝ) / f.leadingCoeff) ^ (1 / (f.natDegree : ℝ))) ^ 2 :=
            hcast.trans hcard_sq
      _ ≤ 4 * ((N : ℝ) ^ (1 / (f.natDegree : ℝ))) ^ 2 := by gcongr
      _ = 4 * (N : ℝ) ^ ((2 : ℝ) / f.natDegree) := by rw [hrpow_sq]

end Papers.arxiv_2302_00408
