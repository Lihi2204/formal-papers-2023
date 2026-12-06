module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $$\ell $$-torsion in class groups", arXiv:2309.07204,
   https://arxiv.org/abs/2309.07204, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07204.Basic
public import TauCeti.RingTheory.Localization.DenIdeal

import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Polynomial.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FieldNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Minimal Polynomial Properties for Relative Degree-One Power Generators

This module formalizes Subsection 4.2 (`\label{lMinimal}`, Lemma 4.7) of Koymans and Thorner,
*Bounds for moments of $\ell$-torsion in class groups*
(`TorsionV7.tex`).

## Main declarations

- `Papers.arxiv_2309_07204.valuation_of_spanSingleton_eq_prime_div_pow`:
  exact adic valuation at every height-one prime of $\mathcal{O}_K$ for an element $\alpha \in K$
  generating $(\mathfrak{P}_1 \mathfrak{P}_2^{-1})^\ell$ with $\mathfrak{P}_1 \ne \mathfrak{P}_2$.
- `Papers.arxiv_2309_07204.adjoin_eq_top_of_spanSingleton_eq_relDegOne_pow`:
  primitivity $K = k(\alpha)$ and $\deg f_\alpha = [K : k]$ for distinct
  $\mathfrak{P}_1, \mathfrak{P}_2 \in \mathcal{P}_{K/k}^{(1)}$ and $\ell \ge 1$.
- `Papers.arxiv_2309_07204.mulHeight₁_coeff_minpoly_le`:
  explicit coefficient height bound
  $H_k(a_i) \le 2^{[K:k][k:\mathbb{Q}]} H_K(\alpha)$ for every coefficient $a_i$ of `minpoly k α`.
- `Papers.arxiv_2309_07204.spanSingleton_coeff_zero_minpoly_eq_pow`:
  constant-term ideal factorization
  $a_0 \mathcal{O}_k = (\mathfrak{p}_1 \mathfrak{p}_2^{-1})^\ell$ where
  $\mathfrak{p}_i = \mathfrak{P}_i \cap \mathcal{O}_k$.
- `Papers.arxiv_2309_07204.valuation_coeff_minpoly_le_one_of_ne_under` and
  `Papers.arxiv_2309_07204.pow_under_le_denIdeal_coeff_minpoly`:
  non-archimedean integrality of all coefficients of `minpoly k α` away from
  $\mathfrak{p}_2 = \mathfrak{P}_2 \cap \mathcal{O}_k$, and the sharp denominator containment
  $\mathfrak{p}_2^\ell \subseteq \mathrm{denIdeal}_k(a_i)$ via the decomposition group of a prime
  above $\mathfrak{P}_2$ in the Galois closure.
- `Papers.arxiv_2309_07204.minpoly_properties_of_relDegOne_pow`:
  bundled statement of Lemma 4.7 (`\label{lMinimal}`).

## Source correspondence

- `TorsionV7.tex`, Section 4.2, Lemma 4.7 (`\label{lMinimal}`,
  lines 491–514):
  `adjoin_eq_top_of_spanSingleton_eq_relDegOne_pow`, `mulHeight₁_coeff_minpoly_le`,
  `spanSingleton_coeff_zero_minpoly_eq_pow`, `valuation_coeff_minpoly_le_one_of_ne_under`,
  `pow_under_le_denIdeal_coeff_minpoly`, `minpoly_properties_of_relDegOne_pow`.

## Formalization notes

None in Lemma 4.7 (`\label{lMinimal}`). For the denominator divisibility needed in Lemma 4.1
(line 525), we sharpen part (d) to $\mathfrak{p}_2^\ell \subseteq \mathrm{denIdeal}_k(a_i)$ by
observing that $e(\mathfrak{P}_2/\mathfrak{p}_2) = f(\mathfrak{P}_2/\mathfrak{p}_2) = 1$ forces
the decomposition group of a prime $w_0 \mid \mathfrak{P}_2$ in the Galois closure $L/k$ to lie in
$\mathrm{Gal}(L/K)$, so $\alpha$ is the unique conjugate of $\alpha$ over $k$ with a pole at
$w_0$.
-/

public section

open Height Ideal IsDedekindDomain Module NumberField Polynomial
open scoped NumberField Pointwise WithZero nonZeroDivisors

namespace Papers.arxiv_2309_07204

/-! ### 1. Minimal polynomial properties (`\label{lMinimal}`, Lemma 4.7) -/

section MinimalPolynomial

/-- An element `α : K` generating `(𝔓₁ * 𝔓₂⁻¹) ^ ℓ` is nonzero. -/
private lemma ne_zero_of_spanSingleton_eq_prime_div_pow {K : Type*} [Field K] [NumberField K]
    {ℓ : ℕ} {α : K} {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ) :
    α ≠ 0 := by
  rintro rfl
  rw [map_zero] at hα
  have h1 : (𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₁.ne_bot
  have h2 : ((𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K))⁻¹ ≠ 0 :=
    inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₂.ne_bot)
  exact pow_ne_zero ℓ (mul_ne_zero h1 h2) hα.symm

/-- Exact adic valuation of `α : K` when `α 𝓞 K = (𝔓₁ * 𝔓₂⁻¹) ^ ℓ` for distinct `𝔓₁ ≠ 𝔓₂`. -/
theorem valuation_of_spanSingleton_eq_prime_div_pow {K : Type*} [Field K] [NumberField K]
    {ℓ : ℕ} {α : K} {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)} (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ)
    (w : HeightOneSpectrum (𝓞 K)) :
    (w = 𝔓₁ → w.valuation K α = WithZero.exp (-(ℓ : ℤ))) ∧
    (w = 𝔓₂ → w.valuation K α = WithZero.exp (ℓ : ℤ)) ∧
    (w ≠ 𝔓₁ → w ≠ 𝔓₂ → w.valuation K α = 1) := by
  classical
  have hα0 : α ≠ 0 := ne_zero_of_spanSingleton_eq_prime_div_pow hα
  have hval0 : w.valuation K α ≠ 0 := (Valuation.ne_zero_iff _).mpr hα0
  have h1ne : (𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₁.ne_bot
  have h2ne : (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr 𝔓₂.ne_bot
  have hcount_prime : ∀ q : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K w (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) =
        if w = q then 1 else 0 := fun q ↦ by
    rw [FractionalIdeal.count_coeIdeal K w q.ne_bot]
    by_cases hw : w = q
    · subst hw
      simp [Associates.count_self (Associates.irreducible_mk.mpr w.prime.irreducible)]
    · simp only [hw, ↓reduceIte]
      have hne_a : Associates.mk w.asIdeal ≠ Associates.mk q.asIdeal := fun heq ↦
        hw (HeightOneSpectrum.ext
          (associated_iff_eq.mp (Associates.mk_eq_mk_iff_associated.mp heq)))
      rw [Associates.count_eq_zero_of_ne (Associates.irreducible_mk.mpr w.prime.irreducible)
        (Associates.irreducible_mk.mpr q.prime.irreducible) hne_a]
      rfl
  have hcount : FractionalIdeal.count K w (FractionalIdeal.spanSingleton (𝓞 K)⁰ α) =
      (ℓ : ℤ) * ((if w = 𝔓₁ then (1 : ℤ) else 0) - (if w = 𝔓₂ then 1 else 0)) := by
    rw [hα, FractionalIdeal.count_pow K w ℓ,
      FractionalIdeal.count_mul K w h1ne (inv_ne_zero h2ne),
      FractionalIdeal.count_inv K w, hcount_prime 𝔓₁, hcount_prime 𝔓₂]
    ring
  have hlog := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K w (Units.mk0 α hα0)
  rw [coe_toPrincipalIdeal, Units.val_mk0, hcount] at hlog
  have hlog_eq : WithZero.log (w.valuation K α) =
      -((ℓ : ℤ) * ((if w = 𝔓₁ then (1 : ℤ) else 0) - (if w = 𝔓₂ then 1 else 0))) := by
    omega
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · subst h1
    rw [← WithZero.exp_log hval0, hlog_eq]
    simp [hne]
  · subst h2
    rw [← WithZero.exp_log hval0, hlog_eq]
    simp [hne.symm]
  · rw [← WithZero.exp_log hval0, hlog_eq]
    simp [h1, h2]

/-- Pulling back a height-one prime along a Galois automorphism `σ : L ≃ₐ[k] L` and transporting
its adic valuation. -/
private lemma exists_smul_heightOneSpectrum_valuation {k L : Type*} [Field k] [Field L]
    [NumberField L] [Algebra k L] (σ : L ≃ₐ[k] L) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 L),
      w.asIdeal = σ • w'.asIdeal ∧ w'.asIdeal = σ⁻¹ • w.asIdeal ∧
      ∀ x : L, w.valuation L (σ x) = w'.valuation L x := by
  let e : 𝓞 L ≃+* 𝓞 L := MulSemiringAction.toRingEquiv (L ≃ₐ[k] L) (𝓞 L) σ
  have hmap_inv : σ⁻¹ • w.asIdeal = Ideal.map e.symm.toRingHom w.asIdeal := by
    rw [Ideal.pointwise_smul_def]
    rfl
  have hprime : (σ⁻¹ • w.asIdeal).IsPrime := by
    rw [hmap_inv]
    exact Ideal.map_isPrime_of_equiv e.symm
  have hne_bot : σ⁻¹ • w.asIdeal ≠ ⊥ := by
    intro hbot
    apply w.ne_bot
    have h1 := congrArg (Ideal.map e.toRingHom) (hmap_inv.symm.trans hbot)
    simp only [Ideal.map_map, Ideal.map_bot] at h1
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id (𝓞 L) := by
      ext x; simp
    rw [hcomp, Ideal.map_id] at h1
    exact h1
  let w' : HeightOneSpectrum (𝓞 L) := ⟨σ⁻¹ • w.asIdeal, hprime, hne_bot⟩
  have hsmul : w.asIdeal = σ • w'.asIdeal := by
    change w.asIdeal = σ • (σ⁻¹ • w.asIdeal)
    simp
  have hw_map : w.asIdeal = Ideal.map e w'.asIdeal := by
    rw [hsmul, Ideal.pointwise_smul_def]
    rfl
  have hσ : (IsFractionRing.ringEquivOfRingEquiv e : L ≃+* L) = σ.toRingEquiv := by
    apply RingEquiv.toRingHom_injective
    refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 L)) (S := L) (RingHom.ext fun r ↦ ?_)
    simp [e]
  refine ⟨w', hsmul, rfl, fun x ↦ ?_⟩
  rw [← HeightOneSpectrum.valuation_ringEquivOfRingEquiv (K := L) (K' := L) e hw_map x,
    hσ, AlgEquiv.coe_toRingEquiv]

/-- In a Galois extension `L / k`, any two elements of `L` with the same minimal polynomial over
`k` lie in the same `Gal(L / k)`-orbit. -/
private lemma exists_algEquiv_apply_eq_of_minpoly_eq {k L : Type*} [Field k] [Field L]
    [Algebra k L] [Normal k L] {x y : L} (hx : IsIntegral k x) (hy : IsIntegral k y)
    (hmin : minpoly k x = minpoly k y) :
    ∃ σ : L ≃ₐ[k] L, σ x = y := by
  let pbx := IntermediateField.adjoin.powerBasis hx
  let pby := IntermediateField.adjoin.powerBasis hy
  have hmin_pb : minpoly k pbx.gen = minpoly k pby.gen := by
    have h1 : minpoly k pbx.gen = minpoly k x := by
      have := minpoly.algHom_eq (IntermediateField.adjoin k {x}).val
        (IntermediateField.adjoin k {x}).val.injective pbx.gen
      simpa [pbx] using this.symm
    have h2 : minpoly k pby.gen = minpoly k y := by
      have := minpoly.algHom_eq (IntermediateField.adjoin k {y}).val
        (IntermediateField.adjoin k {y}).val.injective pby.gen
      simpa [pby] using this.symm
    rw [h1, h2, hmin]
  let e : IntermediateField.adjoin k {x} ≃ₐ[k] IntermediateField.adjoin k {y} :=
    pbx.equivOfMinpoly pby hmin_pb
  refine ⟨e.liftNormal L, ?_⟩
  have hlift := AlgEquiv.liftNormal_commutes e L pbx.gen
  have hgen : e pbx.gen = pby.gen := pbx.equivOfMinpoly_gen pby hmin_pb
  rw [hgen] at hlift
  simpa [pbx, pby] using hlift

/-- **Lemma 4.7(a) (`\label{lMinimal}`)**: If `α : K` generates `(𝔓₁ * 𝔓₂⁻¹) ^ ℓ` for distinct
relative degree-one primes `𝔓₁, 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K` and `1 ≤ ℓ`, then
`K = k(α)` and `(minpoly k α).natDegree = Module.finrank k K`. -/
theorem adjoin_eq_top_of_spanSingleton_eq_relDegOne_pow {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α : K}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (h𝔓₁ : 𝔓₁ ∈ NumberField.relDegOnePrimeSet k K)
    (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ) :
    IntermediateField.adjoin k {α} = ⊤ ∧ (minpoly k α).natDegree = Module.finrank k K := by
  classical
  let K' : IntermediateField k K := IntermediateField.adjoin k {α}
  have _ : NumberField K' := NumberField.of_module_finite k K'
  have _ : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsScalarTower ℚ k K' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsScalarTower ℚ K' K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsScalarTower (𝓞 k) (𝓞 K') (𝓞 K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      apply RingOfIntegers.ext
      change (algebraMap k K (x : k) : K) = algebraMap K' K (algebraMap k K' (x : k))
      rw [← IsScalarTower.algebraMap_apply k K' K]
  have hK'top : K' = ⊤ := by
    by_contra hne_top
    have hfr_gt : 1 < Module.finrank K' K := by
      have hpos : 0 < Module.finrank K' K := Module.finrank_pos
      have hne1 : Module.finrank K' K ≠ 1 := by
        intro h1
        have hfr_eq : Module.finrank k K' = Module.finrank k K := by
          have hmul := Module.finrank_mul_finrank k K' K
          rw [h1, mul_one] at hmul
          exact hmul
        have htop_le : (⊤ : IntermediateField k K) ≤ K' := by
          have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (f := K'.val.toLinearMap) hfr_eq).mp K'.val.injective
          intro x _
          obtain ⟨y, hy⟩ := hsurj x
          exact hy ▸ y.2
        exact hne_top (top_le_iff.mp htop_le)
      omega
    let 𝔮_id : Ideal (𝓞 K') := 𝔓₁.asIdeal.under (𝓞 K')
    have h𝔮_prime : 𝔮_id.IsPrime := Ideal.IsPrime.under (𝓞 K') 𝔓₁.asIdeal
    have h𝔮_ne_bot : 𝔮_id ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot 𝔓₁.ne_bot
    let q : HeightOneSpectrum (𝓞 K') := ⟨𝔮_id, h𝔮_prime, h𝔮_ne_bot⟩
    have _ : 𝔓₁.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
    have h𝔓₁_rel := NumberField.mem_relDegOnePrimeSet_iff.mp h𝔓₁
    have he1 : 𝔓₁.asIdeal.ramificationIdx (𝓞 K') = 1 := by
      have hmul := Ideal.ramificationIdx_tower (R := 𝓞 k) q.asIdeal 𝔓₁.asIdeal
      rw [h𝔓₁_rel.1] at hmul
      exact (mul_eq_one.mp hmul.symm).2
    have hf1 : 𝔓₁.asIdeal.inertiaDeg (𝓞 K') = 1 := by
      have hmul := Ideal.inertiaDeg_tower (R := 𝓞 k) q.asIdeal 𝔓₁.asIdeal
      rw [h𝔓₁_rel.2] at hmul
      exact (mul_eq_one.mp hmul.symm).2
    let _ : Fintype (q.asIdeal.primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver q.asIdeal).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 K') (S := 𝓞 K) (p := q.asIdeal)
    have hfin_eq : Module.finrank (𝓞 K') (𝓞 K) = Module.finrank K' K :=
      (IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K).symm
    rw [hfin_eq] at hsum
    let P₁ : q.asIdeal.primesOver (𝓞 K) := ⟨𝔓₁.asIdeal, 𝔓₁.isPrime, ⟨rfl⟩⟩
    have hex_other : ∃ P : q.asIdeal.primesOver (𝓞 K), P ≠ P₁ := by
      by_contra hno
      push Not at hno
      have huniv : (Finset.univ : Finset (q.asIdeal.primesOver (𝓞 K))) = {P₁} := by
        ext P
        simp [hno P]
      rw [huniv, Finset.sum_singleton] at hsum
      change 𝔓₁.asIdeal.ramificationIdx (𝓞 K') * 𝔓₁.asIdeal.inertiaDeg (𝓞 K') =
        Module.finrank K' K at hsum
      rw [he1, hf1, mul_one] at hsum
      omega
    obtain ⟨⟨P, hP_prime, hP_over⟩, hP_ne⟩ := hex_other
    have hP_ne_id : P ≠ 𝔓₁.asIdeal := fun h ↦ hP_ne (Subtype.ext h)
    have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot P
    let 𝔓 : HeightOneSpectrum (𝓞 K) := ⟨P, hP_prime, hP_ne_bot⟩
    have h𝔓_ne : 𝔓 ≠ 𝔓₁ := fun h ↦ hP_ne_id (congrArg HeightOneSpectrum.asIdeal h)
    let α' : K' := ⟨α, IntermediateField.mem_adjoin_simple_self k α⟩
    have hα'_val : algebraMap K' K α' = α := rfl
    have hv1 : 𝔓₁.valuation K α = WithZero.exp (-(ℓ : ℤ)) :=
      (valuation_of_spanSingleton_eq_prime_div_pow hne hα 𝔓₁).1 rfl
    have hq_val : q.valuation K' α' < 1 := by
      have hlo := HeightOneSpectrum.valuation_liesOver K q 𝔓₁ α'
      rw [he1, pow_one, hα'_val, hv1] at hlo
      rw [hlo]
      exact WithZero.exp_lt_exp.mpr (by omega : -(ℓ : ℤ) < 0)
    have h𝔓_val_lt : 𝔓.valuation K α < 1 := by
      have hlo := HeightOneSpectrum.valuation_liesOver K q 𝔓 α'
      rw [hα'_val] at hlo
      rw [← hlo]
      have he_pos : 0 < 𝔓.asIdeal.ramificationIdx (𝓞 K') :=
        Ideal.ramificationIdx_pos_of_isDedekindDomain' 𝔓.asIdeal q.ne_bot
      exact pow_lt_one₀ zero_le hq_val he_pos.ne'
    have h𝔓_val_ge : 1 ≤ 𝔓.valuation K α := by
      have hval := valuation_of_spanSingleton_eq_prime_div_pow hne hα 𝔓
      by_cases h2 : 𝔓 = 𝔓₂
      · rw [hval.2.1 h2]
        exact WithZero.exp_le_exp.mpr (by omega : (0 : ℤ) ≤ (ℓ : ℤ))
      · rw [hval.2.2 h𝔓_ne h2]
    exact not_lt_of_ge h𝔓_val_ge h𝔓_val_lt
  refine ⟨hK'top, ?_⟩
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hfr := IntermediateField.adjoin.finrank hα_int
  change Module.finrank k K' = (minpoly k α).natDegree at hfr
  rw [hK'top] at hfr
  rw [← hfr]
  exact (IntermediateField.topEquiv (F := k) (E := K)).toLinearEquiv.finrank_eq

/-- Induction bound on the polynomial height of a product of monic linear factors. -/
private lemma mulHeight_prod_X_sub_C_le {L : Type*} [Field L] [NumberField L]
    (s : Multiset L) :
    (s.map (fun r : L ↦ X - C r)).prod.mulHeight ≤
      ((2 : ℝ) ^ Module.finrank ℚ L) ^ s.card * (s.map Height.mulHeight₁).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
      Multiset.map_cons, Multiset.prod_cons]
    have hmul := Polynomial.mulHeight_mul_le (X - C r) (t.map (fun x : L ↦ X - C x)).prod
    rw [Polynomial.mulHeight_X_sub_C, NumberField.totalWeight_eq_finrank] at hmul
    have hdeg :
        (min (X - C r).natDegree (t.map (fun x : L ↦ X - C x)).prod.natDegree + 1 : ℕ) ≤ 2 := by
      have : (X - C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
      omega
    have hdeg_pow : ((min (X - C r).natDegree
        (t.map (fun x : L ↦ X - C x)).prod.natDegree + 1 : ℕ) : ℝ) ^ Module.finrank ℚ L ≤
        (2 : ℝ) ^ Module.finrank ℚ L := by
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdeg) _
    calc ((X - C r) * (t.map (fun x : L ↦ X - C x)).prod).mulHeight
        ≤ ((min (X - C r).natDegree
            (t.map (fun x : L ↦ X - C x)).prod.natDegree + 1 : ℕ) : ℝ) ^ Module.finrank ℚ L *
            Height.mulHeight₁ r * (t.map (fun x : L ↦ X - C x)).prod.mulHeight := hmul
      _ ≤ (2 : ℝ) ^ Module.finrank ℚ L * Height.mulHeight₁ r *
            (((2 : ℝ) ^ Module.finrank ℚ L) ^ t.card * (t.map Height.mulHeight₁).prod) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hdeg_pow (Height.mulHeight₁_nonneg r))
            ih (Polynomial.mulHeight_pos _).le (by positivity)
      _ = ((2 : ℝ) ^ Module.finrank ℚ L * ((2 : ℝ) ^ Module.finrank ℚ L) ^ t.card) *
            (Height.mulHeight₁ r * (t.map Height.mulHeight₁).prod) := by ring

/-- **Lemma 4.7(b) (`\label{lMinimal}`)**: If `K = k(α)`, then every coefficient of `minpoly k α`
satisfies
`Height.mulHeight₁ ((minpoly k α).coeff i) ≤ 2 ^ ([K : k] * [k : ℚ]) * Height.mulHeight₁ α`. -/
theorem mulHeight₁_coeff_minpoly_le {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {α : K}
    (hgen : IntermediateField.adjoin k {α} = ⊤) (i : ℕ) :
    Height.mulHeight₁ ((minpoly k α).coeff i) ≤
      (2 : ℝ) ^ (Module.finrank k K * Module.finrank ℚ k) * Height.mulHeight₁ α := by
  classical
  let f : k[X] := minpoly k α
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hf_monic : f.Monic := minpoly.monic hα_int
  have hf_deg : f.natDegree = Module.finrank k K := by
    have hfr := IntermediateField.adjoin.finrank hα_int
    rw [hgen] at hfr
    exact hfr.symm.trans (IntermediateField.topEquiv (F := k) (E := K)).toLinearEquiv.finrank_eq
  let L := IntermediateField.normalClosure k K (AlgebraicClosure K)
  have _ : FiniteDimensional k L := inferInstance
  have _ : NumberField L := NumberField.of_module_finite k L
  have _ : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsGalois k L := ⟨⟩
  have hmin_αL : minpoly k (algebraMap K L α) = f :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom k K L) (algebraMap K L).injective α
  have hsplits : (f.map (algebraMap k L)).Splits := by
    have h := (inferInstance : Normal k L).splits (algebraMap K L α)
    rwa [hmin_αL] at h
  have hfL_eq : f.map (algebraMap k L) =
      ((f.map (algebraMap k L)).roots.map (fun r : L ↦ X - C r)).prod := by
    have h := hsplits.eq_prod_roots
    rw [(hf_monic.map (algebraMap k L)).leadingCoeff, map_one, one_mul] at h
    exact h
  have hroots_card : (f.map (algebraMap k L)).roots.card = Module.finrank k K := by
    rw [← hf_deg, ← Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective]
    exact hsplits.natDegree_eq_card_roots.symm
  have hroot_ht : ∀ r ∈ (f.map (algebraMap k L)).roots,
      Height.mulHeight₁ r = Height.mulHeight₁ α ^ Module.finrank K L := by
    intro r hr
    have hr_root : Polynomial.aeval r f = 0 := by
      have h0 := (Polynomial.mem_roots ((hf_monic.map (algebraMap k L)).ne_zero)).mp hr
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at h0
    have hmin_r : minpoly k r = f :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hα_int) hr_root hf_monic).symm
    obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_minpoly_eq
      (Algebra.IsIntegral.isIntegral (algebraMap K L α))
      (Algebra.IsIntegral.isIntegral r) (hmin_αL.trans hmin_r.symm)
    rw [← hσ, ← AlgEquiv.coe_toRingEquiv, NumberField.mulHeight₁_ringEquiv σ.toRingEquiv,
      NumberField.mulHeight₁_algebraMap]
  have hprod_roots : ((f.map (algebraMap k L)).roots.map Height.mulHeight₁).prod =
      Height.mulHeight₁ α ^ Module.finrank k L := by
    have hmap_eq : (f.map (algebraMap k L)).roots.map Height.mulHeight₁ =
        Multiset.replicate (Module.finrank k K) (Height.mulHeight₁ α ^ Module.finrank K L) := by
      rw [← hroots_card]
      exact Multiset.eq_replicate.mpr ⟨by simp, fun y hy ↦ by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        exact hroot_ht r hr⟩
    rw [hmap_eq, Multiset.prod_replicate, ← pow_mul, mul_comm, Module.finrank_mul_finrank k K L]
  have hmap_ht : (f.map (algebraMap k L)).mulHeight = f.mulHeight ^ Module.finrank k L := by
    have hdeg_lt : (f.map (algebraMap k L)).natDegree < f.natDegree + 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective]
      exact Nat.lt_succ_self _
    rw [Polynomial.mulHeight_eq_coeff_of_natDegree_lt _ hdeg_lt,
      Polynomial.mulHeight_eq_coeff_of_natDegree_lt f (Nat.lt_succ_self _)]
    have hfun : (fun j : Fin (f.natDegree + 1) ↦ (f.map (algebraMap k L)).coeff j) =
        algebraMap k L ∘ (fun j : Fin (f.natDegree + 1) ↦ f.coeff j) := by
      ext j
      simp [Polynomial.coeff_map]
    rw [hfun, NumberField.mulHeight_algebraMap]
  have hf_ht_pow : f.mulHeight ^ Module.finrank k L ≤
      ((2 : ℝ) ^ (Module.finrank k K * Module.finrank ℚ k) * Height.mulHeight₁ α) ^
        Module.finrank k L := by
    calc f.mulHeight ^ Module.finrank k L
        = (f.map (algebraMap k L)).mulHeight := hmap_ht.symm
      _ = ((f.map (algebraMap k L)).roots.map (fun r : L ↦ X - C r)).prod.mulHeight :=
          congrArg Polynomial.mulHeight hfL_eq
      _ ≤ ((2 : ℝ) ^ Module.finrank ℚ L) ^ (f.map (algebraMap k L)).roots.card *
            ((f.map (algebraMap k L)).roots.map Height.mulHeight₁).prod :=
          mulHeight_prod_X_sub_C_le _
      _ = ((2 : ℝ) ^ Module.finrank ℚ L) ^ Module.finrank k K *
            Height.mulHeight₁ α ^ Module.finrank k L := by
          rw [hroots_card, hprod_roots]
      _ = ((2 : ℝ) ^ (Module.finrank k K * Module.finrank ℚ k) * Height.mulHeight₁ α) ^
            Module.finrank k L := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← Module.finrank_mul_finrank ℚ k L]
          congr 2
          ring
  have hf_ht : f.mulHeight ≤
      (2 : ℝ) ^ (Module.finrank k K * Module.finrank ℚ k) * Height.mulHeight₁ α :=
    le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (by positivity) hf_ht_pow
  by_cases hi : i ≤ f.natDegree
  · have hcoeff_le : Height.mulHeight₁ (f.coeff i) ≤ f.mulHeight := by
      rw [Polynomial.mulHeight_eq_coeff_of_natDegree_lt f (Nat.lt_succ_self _),
        Height.mulHeight₁_eq_mulHeight]
      let r : Fin 2 → Fin (f.natDegree + 1) :=
        ![⟨i, Nat.lt_succ_of_le hi⟩, ⟨f.natDegree, Nat.lt_succ_self _⟩]
      have hcomp : ![f.coeff i, 1] = (fun j : Fin (f.natDegree + 1) ↦ f.coeff j) ∘ r := by
        ext j
        fin_cases j
        · simp [r]
        · simp [r, hf_monic.coeff_natDegree]
      rw [hcomp]
      exact Height.mulHeight_comp_le r _
    exact hcoeff_le.trans hf_ht
  · have h0 : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)
    rw [h0, Height.mulHeight₁_zero]
    exact (Polynomial.one_le_mulHeight f).trans hf_ht

/-- **Lemma 4.7(c) (`\label{lMinimal}`)**: Under the prime-quotient hypothesis
`α 𝓞 K = (𝔓₁ 𝔓₂⁻¹) ^ ℓ` with distinct `𝔓₁, 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K` and `1 ≤ ℓ`,
the constant term `(minpoly k α).coeff 0` generates the fractional ideal
`((𝔓₁ ∩ 𝓞 k) * (𝔓₂ ∩ 𝓞 k)⁻¹) ^ ℓ`. -/
theorem spanSingleton_coeff_zero_minpoly_eq_pow {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α : K}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (h𝔓₁ : 𝔓₁ ∈ NumberField.relDegOnePrimeSet k K)
    (h𝔓₂ : 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K)
    (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ) :
    FractionalIdeal.spanSingleton (𝓞 k)⁰ ((minpoly k α).coeff 0) =
      (((𝔓₁.asIdeal.under (𝓞 k) : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) *
        ((𝔓₂.asIdeal.under (𝓞 k) : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)⁻¹) ^ ℓ := by
  classical
  have hprim := adjoin_eq_top_of_spanSingleton_eq_relDegOne_pow hℓ h𝔓₁ hne hα
  have hα0 : α ≠ 0 := ne_zero_of_spanSingleton_eq_prime_div_pow hα
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hnorm_eq : Algebra.norm k α = (-1) ^ Module.finrank k K * (minpoly k α).coeff 0 := by
    let pb' : PowerBasis k (IntermediateField.adjoin k {α}) :=
      IntermediateField.adjoin.powerBasis hα_int
    let e : IntermediateField.adjoin k {α} ≃ₐ[k] K :=
      (IntermediateField.equivOfEq hprim.1).trans IntermediateField.topEquiv
    let pb : PowerBasis k K := pb'.map e
    have hgen : pb.gen = α := by
      change e pb'.gen = α
      rfl
    have hdim : pb.dim = Module.finrank k K := by
      rw [← hprim.2, ← hgen]
      exact pb.natDegree_minpoly.symm
    have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [hgen, hdim] at hnorm
    exact hnorm
  have hc0_eq : (minpoly k α).coeff 0 = (-1) ^ Module.finrank k K * Algebra.norm k α := by
    rw [hnorm_eq, ← mul_assoc, ← mul_pow]
    norm_num
  have hnorm0 : Algebra.norm k α ≠ 0 := by
    rwa [ne_eq, Algebra.norm_eq_zero_iff]
  let p₁_id : Ideal (𝓞 k) := 𝔓₁.asIdeal.under (𝓞 k)
  let p₂_id : Ideal (𝓞 k) := 𝔓₂.asIdeal.under (𝓞 k)
  let p₁ : HeightOneSpectrum (𝓞 k) :=
    ⟨p₁_id, Ideal.IsPrime.under (𝓞 k) 𝔓₁.asIdeal, mt Ideal.eq_bot_of_under_eq_bot 𝔓₁.ne_bot⟩
  let p₂ : HeightOneSpectrum (𝓞 k) :=
    ⟨p₂_id, Ideal.IsPrime.under (𝓞 k) 𝔓₂.asIdeal, mt Ideal.eq_bot_of_under_eq_bot 𝔓₂.ne_bot⟩
  have hp1ne : (p₁_id : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr p₁.ne_bot
  have hp2ne : (p₂_id : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr p₂.ne_bot
  have hspan_eq : FractionalIdeal.spanSingleton (𝓞 k)⁰ ((minpoly k α).coeff 0) =
      FractionalIdeal.spanSingleton (𝓞 k)⁰ (Algebra.norm k α) := by
    rw [hc0_eq, map_mul]
    have hneg1 : FractionalIdeal.spanSingleton (𝓞 k)⁰ (-1 : k) = 1 := by
      have hcast : (-1 : k) = algebraMap (𝓞 k) k (-1 : 𝓞 k) := by simp
      rw [hcast, ← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_neg,
        Ideal.span_singleton_one, FractionalIdeal.coeIdeal_top]
    have hpm : FractionalIdeal.spanSingleton (𝓞 k)⁰ ((-1 : k) ^ Module.finrank k K) = 1 := by
      rw [map_pow, hneg1, one_pow]
    rw [hpm, one_mul]
  rw [hspan_eq]
  let I : (FractionalIdeal (𝓞 k)⁰ k)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 k)⁰ (Algebra.norm k α))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hnorm0)
  let J : (FractionalIdeal (𝓞 k)⁰ k)ˣ :=
    Units.mk0 (((p₁_id : FractionalIdeal (𝓞 k)⁰ k) * (p₂_id : FractionalIdeal (𝓞 k)⁰ k)⁻¹) ^ ℓ)
      (pow_ne_zero ℓ (mul_ne_zero hp1ne (inv_ne_zero hp2ne)))
  suffices hIJ : I = J from congrArg Units.val hIJ
  refine FractionalIdeal.units_ext_count fun v ↦ ?_
  have hLHS : FractionalIdeal.count k v (I : FractionalIdeal (𝓞 k)⁰ k) =
      -WithZero.log (v.valuation k (Algebra.norm k α)) := by
    have h := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation k v
      (Units.mk0 (Algebra.norm k α) hnorm0)
    simpa [I, coe_toPrincipalIdeal] using h
  have hRHS : FractionalIdeal.count k v (J : FractionalIdeal (𝓞 k)⁰ k) =
      (ℓ : ℤ) * ((if v = p₁ then (1 : ℤ) else 0) - (if v = p₂ then 1 else 0)) := by
    change FractionalIdeal.count k v
      (((p₁.asIdeal : FractionalIdeal (𝓞 k)⁰ k) *
        (p₂.asIdeal : FractionalIdeal (𝓞 k)⁰ k)⁻¹) ^ ℓ) = _
    rw [FractionalIdeal.count_pow k v ℓ,
      FractionalIdeal.count_mul k v hp1ne (inv_ne_zero hp2ne),
      FractionalIdeal.count_inv k v]
    have hc : ∀ q : HeightOneSpectrum (𝓞 k),
        FractionalIdeal.count k v (q.asIdeal : FractionalIdeal (𝓞 k)⁰ k) =
          if v = q then 1 else 0 := fun q ↦ by
      rw [FractionalIdeal.count_coeIdeal k v q.ne_bot]
      by_cases hv : v = q
      · subst hv
        simp [Associates.count_self (Associates.irreducible_mk.mpr v.prime.irreducible)]
      · simp only [hv, ↓reduceIte]
        have hne_a : Associates.mk v.asIdeal ≠ Associates.mk q.asIdeal := fun heq ↦
          hv (HeightOneSpectrum.ext
            (associated_iff_eq.mp (Associates.mk_eq_mk_iff_associated.mp heq)))
        rw [Associates.count_eq_zero_of_ne (Associates.irreducible_mk.mpr v.prime.irreducible)
          (Associates.irreducible_mk.mpr q.prime.irreducible) hne_a]
        rfl
    rw [hc p₁, hc p₂]
    ring
  rw [hLHS, hRHS]
  have hfin_over : Finite {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal} := by
    have : Finite (v.asIdeal.primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver v.asIdeal).to_subtype
    exact Finite.of_injective
      (fun w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal} ↦
        (⟨w.1.asIdeal, w.1.isPrime, w.2⟩ : v.asIdeal.primesOver (𝓞 K)))
      (fun a b h ↦ Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h)))
  let _ : Fintype {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofFinite _
  have hval_norm := HeightOneSpectrum.valuation_norm (R := 𝓞 k) (K := k) (L := K) (B := 𝓞 K) v α
  have hprod_eval :
      (∏ w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal},
          w.1.valuation K α ^ w.1.asIdeal.inertiaDeg (𝓞 k)) =
        (if v = p₁ then WithZero.exp (-(ℓ : ℤ)) else 1) *
          (if v = p₂ then WithZero.exp (ℓ : ℤ) else 1) := by
    have hfactor : ∀ w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal},
        w.1.valuation K α ^ w.1.asIdeal.inertiaDeg (𝓞 k) =
          (if w.1 = 𝔓₁ then WithZero.exp (-(ℓ : ℤ)) else 1) *
            (if w.1 = 𝔓₂ then WithZero.exp (ℓ : ℤ) else 1) := by
      intro w
      have hv_w := valuation_of_spanSingleton_eq_prime_div_pow hne hα w.1
      by_cases h1 : w.1 = 𝔓₁
      · have hf1 : w.1.asIdeal.inertiaDeg (𝓞 k) = 1 :=
          h1 ▸ (NumberField.mem_relDegOnePrimeSet_iff.mp h𝔓₁).2
        rw [hv_w.1 h1, hf1, pow_one, h1]
        simp [hne]
      · by_cases h2 : w.1 = 𝔓₂
        · have hf2 : w.1.asIdeal.inertiaDeg (𝓞 k) = 1 :=
            h2 ▸ (NumberField.mem_relDegOnePrimeSet_iff.mp h𝔓₂).2
          rw [hv_w.2.1 h2, hf2, pow_one, h2]
          simp [hne.symm]
        · rw [hv_w.2.2 h1 h2, one_pow]
          simp [h1, h2]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    congr 1
    · by_cases hv1 : v = p₁
      · subst hv1
        have hlo1 : 𝔓₁.asIdeal.LiesOver p₁.asIdeal := ⟨rfl⟩
        simp only [↓reduceIte]
        rw [Finset.prod_eq_single ⟨𝔓₁, hlo1⟩]
        · simp
        · intro w _ hw
          have : w.1 ≠ 𝔓₁ := fun h ↦ hw (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hv1, ↓reduceIte]
        refine Finset.prod_eq_one fun w _ ↦ ?_
        have hw1 : w.1 ≠ 𝔓₁ := by
          intro h
          apply hv1
          apply HeightOneSpectrum.ext
          have := w.2.over
          rw [h] at this
          exact this
        simp [hw1]
    · by_cases hv2 : v = p₂
      · subst hv2
        have hlo2 : 𝔓₂.asIdeal.LiesOver p₂.asIdeal := ⟨rfl⟩
        simp only [↓reduceIte]
        rw [Finset.prod_eq_single ⟨𝔓₂, hlo2⟩]
        · simp
        · intro w _ hw
          have : w.1 ≠ 𝔓₂ := fun h ↦ hw (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hv2, ↓reduceIte]
        refine Finset.prod_eq_one fun w _ ↦ ?_
        have hw2 : w.1 ≠ 𝔓₂ := by
          intro h
          apply hv2
          apply HeightOneSpectrum.ext
          have := w.2.over
          rw [h] at this
          exact this
        simp [hw2]
  rw [hval_norm, hprod_eval]
  by_cases hv1 : v = p₁ <;> by_cases hv2 : v = p₂
  · simp [ite_eq_left hv1, ite_eq_left hv2, ← WithZero.exp_add]
  · simp [ite_eq_left hv1, ite_eq_right hv2]
  · simp [ite_eq_right hv1, ite_eq_left hv2]
  · simp [ite_eq_right hv1, ite_eq_right hv2]

/-- Every coefficient of a product of monic linear factors with non-positive-pole roots has
valuation at most `1`. -/
private lemma valuation_coeff_prod_X_sub_C_le_one {L : Type*} [Field L]
    (v : Valuation L ℤᵐ⁰) (s : Multiset L) (hs : ∀ r ∈ s, v r ≤ 1) (j : ℕ) :
    v ((s.map (fun r : L ↦ X - C r)).prod.coeff j) ≤ 1 := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | cons r t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hr : v r ≤ 1 := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ x ∈ t, v x ≤ 1 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    set g := (t.map (fun x : L ↦ X - C x)).prod
    have hcoeff : ((X - C r) * g).coeff j =
        (if j = 0 then 0 else g.coeff (j - 1)) - r * g.coeff j := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases j with
      | zero => simp
      | succ n => simp
    rw [hcoeff]
    refine Valuation.map_sub_le v ?_ ?_
    · split_ifs
      · simp
      · exact ih ht (j - 1)
    · rw [map_mul]
      exact mul_le_one' hr (ih ht j)

/-- Sharp valuation bound on every coefficient of `minpoly k α` at every height-one prime `v` of
`𝓞 k`, proved over an arbitrary Galois closure `L` of `K / k`. -/
private lemma valuation_coeff_minpoly_le_of_isGalois {k K L : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] [Field L] [NumberField L]
    [Algebra k L] [Algebra K L] [IsScalarTower k K L] [IsGalois k L]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α : K}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (h𝔓₂ : 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K)
    (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ)
    (i : ℕ) (v : HeightOneSpectrum (𝓞 k)) :
    v.valuation k ((minpoly k α).coeff i) ≤
      if v.asIdeal = 𝔓₂.asIdeal.under (𝓞 k) then WithZero.exp (ℓ : ℤ) else 1 := by
  classical
  have _ : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      apply RingOfIntegers.ext
      change (algebraMap k L (x : k) : L) = algebraMap K L (algebraMap k K (x : k))
      rw [← IsScalarTower.algebraMap_apply k K L]
  have _ : IsGalois K L := IsGalois.tower_top_of_isGalois k K L
  let f : k[X] := minpoly k α
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hf_monic : f.Monic := minpoly.monic hα_int
  let αL : L := algebraMap K L α
  have hmin_αL : minpoly k αL = f :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom k K L) (algebraMap K L).injective α
  have hsplits : (f.map (algebraMap k L)).Splits := by
    have h := (inferInstance : Normal k L).splits αL
    rwa [hmin_αL] at h
  have hfL_eq : f.map (algebraMap k L) =
      ((f.map (algebraMap k L)).roots.map (fun r : L ↦ X - C r)).prod := by
    have h := hsplits.eq_prod_roots
    rw [(hf_monic.map (algebraMap k L)).leadingCoeff, map_one, one_mul] at h
    exact h
  have hroot_orbit : ∀ r ∈ (f.map (algebraMap k L)).roots,
      ∃ σ : L ≃ₐ[k] L, σ αL = r := by
    intro r hr
    have hr_root : Polynomial.aeval r f = 0 := by
      have h0 := (Polynomial.mem_roots ((hf_monic.map (algebraMap k L)).ne_zero)).mp hr
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at h0
    have hmin_r : minpoly k r = f :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hα_int) hr_root hf_monic).symm
    exact exists_algEquiv_apply_eq_of_minpoly_eq
      (Algebra.IsIntegral.isIntegral αL) (Algebra.IsIntegral.isIntegral r)
      (hmin_αL.trans hmin_r.symm)
  by_cases hv : v.asIdeal = 𝔓₂.asIdeal.under (𝓞 k)
  · simp only [hv, ↓reduceIte]
    obtain ⟨Q₀, hQ₀_prime, hQ₀_over⟩ := (inferInstance : Nonempty (𝔓₂.asIdeal.primesOver (𝓞 L)))
    have hQ₀_ne_bot : Q₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔓₂.ne_bot Q₀
    let w₀ : HeightOneSpectrum (𝓞 L) := ⟨Q₀, hQ₀_prime, hQ₀_ne_bot⟩
    have _ : w₀.asIdeal.LiesOver 𝔓₂.asIdeal := hQ₀_over
    have _ : 𝔓₂.asIdeal.LiesOver v.asIdeal := ⟨hv⟩
    have _ : w₀.asIdeal.LiesOver v.asIdeal :=
      Ideal.LiesOver.trans w₀.asIdeal 𝔓₂.asIdeal v.asIdeal
    let E_K : IntermediateField k L := (IsScalarTower.toAlgHom k K L).fieldRange
    let H : Subgroup (L ≃ₐ[k] L) := E_K.fixingSubgroup
    have hfixed : IntermediateField.fixedField H = E_K :=
      IsGalois.fixedField_fixingSubgroup E_K
    let eKE : K ≃ₐ[k] IntermediateField.fixedField H :=
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k K L)).trans
        (IntermediateField.equivOfEq hfixed.symm)
    let fO : 𝓞 K ≃+* 𝓞 (IntermediateField.fixedField H) :=
      RingOfIntegers.mapRingEquiv eKE.toRingEquiv
    let eO : 𝓞 K ≃ₐ[𝓞 k] 𝓞 (IntermediateField.fixedField H) :=
      { fO with
        commutes' := fun x ↦ by
          apply RingOfIntegers.ext
          have hfO : ((fO (algebraMap (𝓞 k) (𝓞 K) x) : 𝓞 (IntermediateField.fixedField H)) :
              IntermediateField.fixedField H) = eKE ((algebraMap (𝓞 k) (𝓞 K) x : 𝓞 K) : K) :=
            RingOfIntegers.mapRingEquiv_apply eKE.toRingEquiv _
          change ((fO (algebraMap (𝓞 k) (𝓞 K) x) : 𝓞 (IntermediateField.fixedField H)) :
              IntermediateField.fixedField H) =
            ((algebraMap (𝓞 k) (𝓞 (IntermediateField.fixedField H)) x :
              𝓞 (IntermediateField.fixedField H)) : IntermediateField.fixedField H)
          rw [hfO]
          exact eKE.commutes (x : k) }
    have hunder_eq : w₀.asIdeal.under (𝓞 (IntermediateField.fixedField H)) =
        Ideal.map eO 𝔓₂.asIdeal := by
      have hring : (algebraMap (𝓞 (IntermediateField.fixedField H)) (𝓞 L)).comp
          eO.toAlgHom.toRingHom = algebraMap (𝓞 K) (𝓞 L) := by
        refine RingHom.ext fun x ↦ RingOfIntegers.ext ?_
        have hfO : ((eO x : 𝓞 (IntermediateField.fixedField H)) :
            IntermediateField.fixedField H) = eKE (x : K) :=
          RingOfIntegers.mapRingEquiv_apply eKE.toRingEquiv x
        change (((eO x : 𝓞 (IntermediateField.fixedField H)) :
          IntermediateField.fixedField H) : L) = algebraMap K L (x : K)
        rw [hfO]
        rfl
      have hcomap : Ideal.comap eO.toAlgHom.toRingHom
          (w₀.asIdeal.under (𝓞 (IntermediateField.fixedField H))) = 𝔓₂.asIdeal := by
        rw [Ideal.under_def, Ideal.comap_comap, hring]
        exact (hQ₀_over.over).symm
      rw [← hcomap]
      exact (Ideal.map_comap_of_surjective eO.toAlgHom.toRingHom eO.surjective _).symm
    have h𝔓₂_rel := NumberField.mem_relDegOnePrimeSet_iff.mp h𝔓₂
    have _ : (w₀.asIdeal.under (𝓞 (IntermediateField.fixedField H))).LiesOver v.asIdeal := by
      refine ⟨?_⟩
      rw [Ideal.under_under]
      exact (Ideal.LiesOver.over (P := w₀.asIdeal) (p := v.asIdeal))
    have heE :
        (w₀.asIdeal.under (𝓞 (IntermediateField.fixedField H))).ramificationIdx (𝓞 k) = 1 := by
      rw [hunder_eq, Ideal.ramificationIdx_map_algEquiv eO 𝔓₂.asIdeal, h𝔓₂_rel.1]
    have hfE : (w₀.asIdeal.under (𝓞 (IntermediateField.fixedField H))).inertiaDeg (𝓞 k) = 1 := by
      have _ : (Ideal.map eO 𝔓₂.asIdeal).IsPrime := Ideal.map_isPrime_of_equiv eO
      have hmap_ne_bot : Ideal.map eO 𝔓₂.asIdeal ≠ ⊥ := by
        intro hbot
        apply 𝔓₂.ne_bot
        have hsub : 𝔓₂.asIdeal ≤ ⊥ := by
          intro r hr
          have hr' : eO r ∈ (⊥ : Ideal (𝓞 (IntermediateField.fixedField H))) :=
            hbot ▸ Ideal.mem_map_of_mem eO hr
          rw [Ideal.mem_bot] at hr' ⊢
          exact eO.injective (hr'.trans (map_zero eO).symm)
        exact le_bot_iff.mp hsub
      have _ : 𝔓₂.asIdeal.IsMaximal := 𝔓₂.isMaximal
      have _ : (Ideal.map eO 𝔓₂.asIdeal).IsMaximal :=
        (Ideal.map_isPrime_of_equiv eO).isMaximal hmap_ne_bot
      have _ : v.asIdeal.IsMaximal := v.isMaximal
      have _ : (Ideal.map eO 𝔓₂.asIdeal).LiesOver v.asIdeal := by
        rw [← hunder_eq]
        infer_instance
      have hfin1 : 𝔓₂.asIdeal.inertiaDeg (𝓞 k) =
          Module.finrank (𝓞 k ⧸ v.asIdeal) (𝓞 K ⧸ 𝔓₂.asIdeal) :=
        Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal 𝔓₂.asIdeal
      have hfin2 : (Ideal.map eO 𝔓₂.asIdeal).inertiaDeg (𝓞 k) =
          Module.finrank (𝓞 k ⧸ v.asIdeal)
            (𝓞 (IntermediateField.fixedField H) ⧸ Ideal.map eO 𝔓₂.asIdeal) :=
        Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal (Ideal.map eO 𝔓₂.asIdeal)
      let eQ : (𝓞 K ⧸ 𝔓₂.asIdeal) ≃ₐ[𝓞 k ⧸ v.asIdeal]
          (𝓞 (IntermediateField.fixedField H) ⧸ Ideal.map eO 𝔓₂.asIdeal) := by
        let qf : (𝓞 K ⧸ 𝔓₂.asIdeal) →+*
            (𝓞 (IntermediateField.fixedField H) ⧸ Ideal.map eO 𝔓₂.asIdeal) :=
          Ideal.quotientMap (Ideal.map eO 𝔓₂.asIdeal) eO.toRingHom fun r hr ↦
            Ideal.mem_map_of_mem eO hr
        let qg : (𝓞 (IntermediateField.fixedField H) ⧸ Ideal.map eO 𝔓₂.asIdeal) →+*
            (𝓞 K ⧸ 𝔓₂.asIdeal) :=
          Ideal.quotientMap 𝔓₂.asIdeal eO.symm.toRingHom fun s hs ↦ by
            have hs' : eO (eO.symm s) ∈ Ideal.map eO 𝔓₂.asIdeal := by simpa using hs
            have hle : Ideal.comap eO.toRingHom (Ideal.map eO.toRingHom 𝔓₂.asIdeal) = 𝔓₂.asIdeal :=
              Ideal.comap_map_of_bijective eO.toRingHom eO.bijective
            change eO.symm s ∈ 𝔓₂.asIdeal
            rw [← hle]
            exact hs'
        have hgf : ∀ x, qg (qf x) = x := by
          intro x
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (eO.symm (eO r)) = Ideal.Quotient.mk _ r
          simp
        have hfg : ∀ y, qf (qg y) = y := by
          intro y
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (eO (eO.symm s)) = Ideal.Quotient.mk _ s
          simp
        let eRing : (𝓞 K ⧸ 𝔓₂.asIdeal) ≃+*
            (𝓞 (IntermediateField.fixedField H) ⧸ Ideal.map eO 𝔓₂.asIdeal) :=
          { toFun := qf
            invFun := qg
            left_inv := hgf
            right_inv := hfg
            map_mul' := qf.map_mul
            map_add' := qf.map_add }
        refine AlgEquiv.ofRingEquiv (f := eRing) fun c ↦ ?_
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        change Ideal.Quotient.mk _ (eO (algebraMap (𝓞 k) (𝓞 K) a)) =
          Ideal.Quotient.mk _ (algebraMap (𝓞 k) _ a)
        rw [eO.commutes a]
      rw [hunder_eq, hfin2, ← eQ.toLinearEquiv.finrank_eq, ← hfin1, h𝔓₂_rel.2]
    have hD_le_H : MulAction.stabilizer (L ≃ₐ[k] L) w₀.asIdeal ≤ H := by
      have hrel := Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex
        (K := k) (L := L) w₀.asIdeal H
      rw [heE, hfE, mul_one] at hrel
      exact Subgroup.relIndex_eq_one.mp hrel.symm
    have honly_αL : ∀ r ∈ (f.map (algebraMap k L)).roots,
        1 < w₀.valuation L r → r = αL := by
      intro r hr hrgt
      obtain ⟨σ, rfl⟩ := hroot_orbit r hr
      obtain ⟨w₁, hw₁_smul, hw₁_eq, hw₁_val⟩ := exists_smul_heightOneSpectrum_valuation σ w₀
      have hw₁_gt : 1 < w₁.valuation L αL := by
        rwa [← hw₁_val αL]
      let 𝔓' : HeightOneSpectrum (𝓞 K) :=
        ⟨w₁.asIdeal.under (𝓞 K), Ideal.IsPrime.under (𝓞 K) w₁.asIdeal,
          mt Ideal.eq_bot_of_under_eq_bot w₁.ne_bot⟩
      have _ : w₁.asIdeal.LiesOver 𝔓'.asIdeal := ⟨rfl⟩
      have h𝔓'_gt : 1 < 𝔓'.valuation K α := by
        have hlo := HeightOneSpectrum.valuation_liesOver L 𝔓' w₁ α
        rw [← hlo] at hw₁_gt
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (pow_le_one₀ zero_le hle) hw₁_gt
      have h𝔓'_eq : 𝔓' = 𝔓₂ := by
        by_contra hne2
        have hval := valuation_of_spanSingleton_eq_prime_div_pow hne hα 𝔓'
        have hle1 : 𝔓'.valuation K α ≤ 1 := by
          by_cases h1 : 𝔓' = 𝔓₁
          · rw [hval.1 h1]
            exact WithZero.exp_le_exp.mpr (by omega : -(ℓ : ℤ) ≤ 0)
          · rw [hval.2.2 h1 hne2]
        exact not_lt_of_ge hle1 h𝔓'_gt
      have _ : w₁.asIdeal.LiesOver 𝔓₂.asIdeal := by
        rw [← h𝔓'_eq]
        exact ⟨rfl⟩
      obtain ⟨τK, hτK⟩ := Ideal.exists_smul_eq_of_isGaloisGroup 𝔓₂.asIdeal w₁.asIdeal w₀.asIdeal
        (L ≃ₐ[K] L)
      let τ : L ≃ₐ[k] L := τK.restrictScalars k
      have hτH : τ ∈ H := by
        intro ⟨x, hx⟩
        obtain ⟨y, rfl⟩ := hx
        exact τK.commutes y
      have hstab : τ * σ⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[k] L) w₀.asIdeal := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← hw₁_eq]
        exact hτK
      have hprodH : τ * σ⁻¹ ∈ H := hD_le_H hstab
      have hσinvH : σ⁻¹ ∈ H := (H.mul_mem_cancel_left hτH).mp hprodH
      have hσH : σ ∈ H := inv_inv σ ▸ H.inv_mem hσinvH
      exact hσH ⟨αL, ⟨α, rfl⟩⟩
    have hαL_mem : αL ∈ (f.map (algebraMap k L)).roots := by
      refine (Polynomial.mem_roots ((hf_monic.map (algebraMap k L)).ne_zero)).mpr ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
        ← hmin_αL, minpoly.aeval]
    have hnodup : (f.map (algebraMap k L)).roots.Nodup :=
      Polynomial.nodup_roots ((minpoly.irreducible hα_int).separable.map)
    let t : Multiset L := (f.map (algebraMap k L)).roots.erase αL
    have hroots_eq : (f.map (algebraMap k L)).roots = αL ::ₘ t :=
      (Multiset.cons_erase hαL_mem).symm
    have ht_le : ∀ r ∈ t, w₀.valuation L r ≤ 1 := by
      intro r hr
      have hr_ne : r ≠ αL := fun h ↦ by
        subst h
        exact (Multiset.nodup_cons.mp (hroots_eq ▸ hnodup)).1 hr
      have hr_mem : r ∈ (f.map (algebraMap k L)).roots := Multiset.mem_of_mem_erase hr
      exact le_of_not_gt fun hgt ↦ hr_ne (honly_αL r hr_mem hgt)
    set g : L[X] := (t.map (fun r : L ↦ X - C r)).prod
    have hfg : f.map (algebraMap k L) = (X - C αL) * g := by
      rw [hfL_eq, hroots_eq, Multiset.map_cons, Multiset.prod_cons]
    have hw₀_αL : w₀.valuation L αL = WithZero.exp (ℓ : ℤ) ^ w₀.asIdeal.ramificationIdx (𝓞 K) := by
      have hlo := HeightOneSpectrum.valuation_liesOver L 𝔓₂ w₀ α
      rw [← hlo]
      congr 1
      exact (valuation_of_spanSingleton_eq_prime_div_pow hne hα 𝔓₂).2.1 rfl
    have hw₀_ge1 : 1 ≤ w₀.valuation L αL := by
      rw [hw₀_αL]
      exact one_le_pow₀ (WithZero.exp_le_exp.mpr (by omega : (0 : ℤ) ≤ (ℓ : ℤ)))
    have hw₀_coeff : w₀.valuation L (algebraMap k L (f.coeff i)) ≤ w₀.valuation L αL := by
      have hcoeff_eq : algebraMap k L (f.coeff i) = ((X - C αL) * g).coeff i := by
        rw [← hfg, Polynomial.coeff_map]
      rw [hcoeff_eq]
      have hsplit : ((X - C αL) * g).coeff i =
          (if i = 0 then 0 else g.coeff (i - 1)) - αL * g.coeff i := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases i with
        | zero => simp
        | succ n => simp
      rw [hsplit]
      refine Valuation.map_sub_le (w₀.valuation L) ?_ ?_
      · split_ifs
        · simp
        · exact (valuation_coeff_prod_X_sub_C_le_one (w₀.valuation L) t ht_le (i - 1)).trans hw₀_ge1
      · rw [map_mul]
        exact mul_le_of_le_one_right'
          (valuation_coeff_prod_X_sub_C_le_one (w₀.valuation L) t ht_le i)
    have he_eq : w₀.asIdeal.ramificationIdx (𝓞 k) = w₀.asIdeal.ramificationIdx (𝓞 K) := by
      have hmul := Ideal.ramificationIdx_tower (R := 𝓞 k) 𝔓₂.asIdeal w₀.asIdeal
      rw [h𝔓₂_rel.1, one_mul] at hmul
      exact hmul
    have hlo_v := HeightOneSpectrum.valuation_liesOver L v w₀ (f.coeff i)
    rw [← hlo_v, hw₀_αL, ← he_eq] at hw₀_coeff
    have he_pos : 0 < w₀.asIdeal.ramificationIdx (𝓞 k) :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain' w₀.asIdeal v.ne_bot
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge hw₀_coeff (pow_lt_pow_left₀ hgt zero_le he_pos.ne')
  · simp only [hv, ↓reduceIte]
    obtain ⟨Q, hQ_prime, hQ_over⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
    have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ_prime, hQ_ne_bot⟩
    have _ : w.asIdeal.LiesOver v.asIdeal := hQ_over
    have hroots_le : ∀ r ∈ (f.map (algebraMap k L)).roots, w.valuation L r ≤ 1 := by
      intro r hr
      obtain ⟨σ, rfl⟩ := hroot_orbit r hr
      obtain ⟨w₁, _, hw₁_eq, hw₁_val⟩ := exists_smul_heightOneSpectrum_valuation σ w
      rw [hw₁_val αL]
      let 𝔓' : HeightOneSpectrum (𝓞 K) :=
        ⟨w₁.asIdeal.under (𝓞 K), Ideal.IsPrime.under (𝓞 K) w₁.asIdeal,
          mt Ideal.eq_bot_of_under_eq_bot w₁.ne_bot⟩
      have _ : w₁.asIdeal.LiesOver 𝔓'.asIdeal := ⟨rfl⟩
      have h𝔓'_ne : 𝔓' ≠ 𝔓₂ := by
        intro heq
        apply hv
        have hw₁_over : w₁.asIdeal.under (𝓞 k) = v.asIdeal := by
          ext x
          change algebraMap (𝓞 k) (𝓞 L) x ∈ w₁.asIdeal ↔ x ∈ v.asIdeal
          rw [hw₁_eq, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
          have hfix : σ • algebraMap (𝓞 k) (𝓞 L) x = algebraMap (𝓞 k) (𝓞 L) x := by
            apply RingOfIntegers.ext
            change σ (algebraMap k L (x : k)) = algebraMap k L (x : k)
            exact σ.commutes (x : k)
          rw [hfix]
          have hover := hQ_over.over
          change algebraMap (𝓞 k) (𝓞 L) x ∈ w.asIdeal ↔ x ∈ v.asIdeal
          rw [hover]
          rfl
        have htower : 𝔓'.asIdeal.under (𝓞 k) = w₁.asIdeal.under (𝓞 k) := by
          rw [Ideal.under_under]
        rw [← hw₁_over, ← htower, heq]
      have h𝔓'_le : 𝔓'.valuation K α ≤ 1 := by
        have hval := valuation_of_spanSingleton_eq_prime_div_pow hne hα 𝔓'
        by_cases h1 : 𝔓' = 𝔓₁
        · rw [hval.1 h1]
          exact WithZero.exp_le_exp.mpr (by omega : -(ℓ : ℤ) ≤ 0)
        · rw [hval.2.2 h1 h𝔓'_ne]
      have hlo := HeightOneSpectrum.valuation_liesOver L 𝔓' w₁ α
      rw [← hlo]
      exact pow_le_one₀ zero_le h𝔓'_le
    have hw_coeff : w.valuation L (algebraMap k L (f.coeff i)) ≤ 1 := by
      have hcoeff_eq : algebraMap k L (f.coeff i) =
          ((f.map (algebraMap k L)).roots.map (fun r : L ↦ X - C r)).prod.coeff i := by
        rw [← hfL_eq, Polynomial.coeff_map]
      rw [hcoeff_eq]
      exact valuation_coeff_prod_X_sub_C_le_one (w.valuation L) _ hroots_le i
    have hlo_v := HeightOneSpectrum.valuation_liesOver L v w (f.coeff i)
    rw [← hlo_v] at hw_coeff
    have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 k) :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge hw_coeff (one_lt_pow₀ hgt he_pos.ne')

/-- Sharp valuation bound on every coefficient of `minpoly k α` at every height-one prime `v` of
`𝓞 k`. -/
private lemma valuation_coeff_minpoly_le {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α : K}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (h𝔓₂ : 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K)
    (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ)
    (i : ℕ) (v : HeightOneSpectrum (𝓞 k)) :
    v.valuation k ((minpoly k α).coeff i) ≤
      if v.asIdeal = 𝔓₂.asIdeal.under (𝓞 k) then WithZero.exp (ℓ : ℤ) else 1 := by
  let L := IntermediateField.normalClosure k K (AlgebraicClosure K)
  have _ : FiniteDimensional k L := inferInstance
  have _ : NumberField L := NumberField.of_module_finite k L
  have _ : IsGalois k L := ⟨⟩
  exact valuation_coeff_minpoly_le_of_isGalois (L := L) hℓ h𝔓₂ hne hα i v

/-- **Lemma 4.7(d)(i) (`\label{lMinimal}`)**: Every coefficient of `minpoly k α` is integral at
every finite place `v` of `𝓞 k` not lying below `𝔓₂`. -/
theorem valuation_coeff_minpoly_le_one_of_ne_under {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α : K}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (h𝔓₂ : 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K)
    (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ)
    (i : ℕ) {v : HeightOneSpectrum (𝓞 k)} (hv : v.asIdeal ≠ 𝔓₂.asIdeal.under (𝓞 k)) :
    v.valuation k ((minpoly k α).coeff i) ≤ 1 := by
  have h := valuation_coeff_minpoly_le hℓ h𝔓₂ hne hα i v
  simpa [hv] using h

/-- **Lemma 4.7(d)(ii) (`\label{lMinimal}` / denominator divisibility in Lemma 4.1)**: For every
coefficient `(minpoly k α).coeff i`, `(𝔓₂ ∩ 𝓞 k) ^ ℓ ≤ Algebra.denIdeal k ((minpoly k α).coeff i)`.
-/
theorem pow_under_le_denIdeal_coeff_minpoly {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α : K}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (h𝔓₂ : 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K)
    (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ)
    (i : ℕ) :
    (𝔓₂.asIdeal.under (𝓞 k)) ^ ℓ ≤ Algebra.denIdeal k ((minpoly k α).coeff i) := by
  intro r hr
  rw [Algebra.mem_denIdeal_iff]
  have hall : ∀ v : HeightOneSpectrum (𝓞 k),
      v.valuation k (algebraMap (𝓞 k) k r * (minpoly k α).coeff i) ≤ 1 := by
    intro v
    rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap]
    have hcoeff := valuation_coeff_minpoly_le hℓ h𝔓₂ hne hα i v
    by_cases hv : v.asIdeal = 𝔓₂.asIdeal.under (𝓞 k)
    · simp only [hv, ↓reduceIte] at hcoeff
      have hr_pow : r ∈ v.asIdeal ^ ℓ := hv ▸ hr
      have hr_val : v.intValuation r ≤ WithZero.exp (-(ℓ : ℤ)) :=
        (v.intValuation_le_pow_iff_mem r ℓ).mpr hr_pow
      calc v.intValuation r * v.valuation k ((minpoly k α).coeff i)
          ≤ WithZero.exp (-(ℓ : ℤ)) * WithZero.exp (ℓ : ℤ) :=
            mul_le_mul' hr_val hcoeff
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    · simp only [hv, ↓reduceIte] at hcoeff
      exact mul_le_one' (v.intValuation_le_one r) hcoeff
  obtain ⟨s, hs⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k _ hall
  exact ⟨s, hs.symm⟩

/-- **Bundled Lemma 4.7 (`\label{lMinimal}`)**: Combines primitivity, coefficient height bounds,
the constant-term `ℓ`-th power ideal factorization, integrality away from `𝔓₂ ∩ 𝓞 k`, and the
sharp denominator ideal containment `(𝔓₂ ∩ 𝓞 k) ^ ℓ ≤ Algebra.denIdeal k ((minpoly k α).coeff i)`.
-/
theorem minpoly_properties_of_relDegOne_pow {k K : Type*} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α : K}
    {𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 K)}
    (h𝔓₁ : 𝔓₁ ∈ NumberField.relDegOnePrimeSet k K)
    (h𝔓₂ : 𝔓₂ ∈ NumberField.relDegOnePrimeSet k K)
    (hne : 𝔓₁ ≠ 𝔓₂)
    (hα : FractionalIdeal.spanSingleton (𝓞 K)⁰ α =
      ((𝔓₁.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔓₂.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ ℓ) :
    IntermediateField.adjoin k {α} = ⊤ ∧
      (minpoly k α).natDegree = Module.finrank k K ∧
      (∀ i : ℕ, Height.mulHeight₁ ((minpoly k α).coeff i) ≤
        (2 : ℝ) ^ (Module.finrank k K * Module.finrank ℚ k) * Height.mulHeight₁ α) ∧
      FractionalIdeal.spanSingleton (𝓞 k)⁰ ((minpoly k α).coeff 0) =
        (((𝔓₁.asIdeal.under (𝓞 k) : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k) *
          ((𝔓₂.asIdeal.under (𝓞 k) : Ideal (𝓞 k)) : FractionalIdeal (𝓞 k)⁰ k)⁻¹) ^ ℓ ∧
      (∀ (i : ℕ) (v : HeightOneSpectrum (𝓞 k)),
        1 < v.valuation k ((minpoly k α).coeff i) → v.asIdeal = 𝔓₂.asIdeal.under (𝓞 k)) ∧
      (∀ i : ℕ, (𝔓₂.asIdeal.under (𝓞 k)) ^ ℓ ≤ Algebra.denIdeal k ((minpoly k α).coeff i)) := by
  have hprim := adjoin_eq_top_of_spanSingleton_eq_relDegOne_pow hℓ h𝔓₁ hne hα
  refine ⟨hprim.1, hprim.2, fun i ↦ mulHeight₁_coeff_minpoly_le hprim.1 i,
    spanSingleton_coeff_zero_minpoly_eq_pow hℓ h𝔓₁ h𝔓₂ hne hα,
    fun i v hgt ↦ by
      by_contra hne_v
      exact not_lt_of_ge (valuation_coeff_minpoly_le_one_of_ne_under hℓ h𝔓₂ hne hα i hne_v) hgt,
    fun i ↦ pow_under_le_denIdeal_coeff_minpoly hℓ h𝔓₂ hne hα i⟩

end MinimalPolynomial

end Papers.arxiv_2309_07204
