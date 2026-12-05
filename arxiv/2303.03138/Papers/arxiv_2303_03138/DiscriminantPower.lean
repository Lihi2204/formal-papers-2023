module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On power basis of a class of number fields", arXiv:2303.03138,
   https://arxiv.org/abs/2303.03138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03138.LocalRamification
public import Papers.arxiv_2303_03138.MainTheorems
public import Papers.arxiv_2303_03138.Preliminaries
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Wild

/-!
# Exact Prime-Power Discriminant Formula (Proposition 1.5 & Corollary 1.6)

This file formalizes Proposition 1.5 and Corollary 1.6 (repaired) of Jakhar, Kaur, and Kumar
(`arXiv:2303.03138`). For an algebraic number field `K = ℚ(θ)` defined by a root `θ` of an
irreducible quadrinomial `f(x) = x^n + a x^2 + b x + c ∈ ℤ[x]` (`n ≥ 3`, `b^2 = 4ac`), if a
prime `p` satisfies `p ∤ b` and `p ∣ d_K`, then `v_p(d_K) = 1`. Combining this with Theorem 1.1
and `D_f = [𝓞 K : ℤ[θ]]^2 d_K` yields an explicit prime-power factorization of `|d_K|`.

## Main results

* `Papers.«arxiv-2303.03138».padicValNat_discr_eq_one_of_not_dvd`: Proposition 1.5 (`v_p(|d_K|) = 1`
  when `p ∤ b` and `p ∣ d_K`).
* `Papers.«arxiv-2303.03138».natAbs_discr_eq_prod`: Corollary 1.6 (repaired, explicit prime
  factorization of `|d_K|` when all primes `p ∣ gcd(b, D_f)` satisfy `SatisfiesIndexCondition`).

## Source correspondence

* Proposition 1.5 (`\label{1.1p}`): `padicValNat_discr_eq_one_of_not_dvd`.
* Corollary 1.6 (`\label{1.1pc}`): `natAbs_discr_eq_prod`.

## Formalization notes

* `natAbs_discr_eq_prod` uses the repaired `SatisfiesIndexCondition` predicate from Theorem 1.1; the
  literal printed Corollary 1.6 statement is refuted by `printed_corollary1_6_false` in
  `ErrataCounterexamples.lean` and documented in `Papers/arxiv-2303.03138/README.md`.
-/

public section

open Polynomial IsDedekindDomain TauCeti.NumberField
open scoped AdicCompletionExtension ValuativeRel IsLocalRing NumberField

namespace Papers.arxiv_2303_03138

/-- **Proposition 1.5**: let `K = ℚ(θ)` be an algebraic number field defined by a root `θ` of an
irreducible quadrinomial `f(x) = x^n + a x^2 + b x + c ∈ ℤ[x]` of degree `n ≥ 3` with
`b^2 = 4ac`. If `p` is a prime such that `p ∤ b` and `p ∣ d_K`, then the exact power of `p`
dividing `d_K` is `1`. -/
theorem padicValNat_discr_eq_one_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    {p : ℕ} [Fact p.Prime] (hpb : ¬ (p : ℤ) ∣ b) (hpd : (p : ℤ) ∣ NumberField.discr K) :
    padicValNat p (NumberField.discr K).natAbs = 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp_prime.irreducible
  have hpD : (p : ℤ) ∣ (quadrinomial a b c n).discr := by
    rw [← hf, θ.discr_minpoly_eq_index_sq_mul_discr]
    exact dvd_mul_of_dvd_right hpd _
  obtain ⟨hp_ne2, _, _, u, hbar, _, hmon_hbar, hsep_hbar, hhbar_u, hfbar_fac⟩ :=
    quadrinomial_mod_prime_double_root_factor hn hb hpD hpb
  obtain ⟨v, hv_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let K_v : Type := v.adicCompletion ℚ
  have : SMulCommClass ℚ K_v K_v := SMulCommClass.symm _ _ _
  let W := {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal}
  have : Fintype W := Fintype.ofFinite W
  let f_int : 𝒪[K_v][X] := (quadrinomial a b c n).map (Int.castRingHom 𝒪[K_v])
  have hp_mem_v : (p : 𝓞 ℚ) ∈ v.asIdeal :=
    (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mpr hv_norm.dvd
  have hnot_unit_p : ¬ IsUnit (p : 𝒪[K_v]) := by
    rintro ⟨u, hu⟩
    let uinv : 𝒪[K_v] := ((u⁻¹ : (𝒪[K_v])ˣ) : 𝒪[K_v])
    have h1 :
        ValuativeRel.valuation K_v (uinv : K_v) * ValuativeRel.valuation K_v (p : K_v) = 1 := by
      rw [← map_mul]
      have hup : (uinv : K_v) * (p : K_v) = 1 := by
        have h1'' : (uinv : 𝒪[K_v]) * (p : 𝒪[K_v]) = 1 := by
          simpa [uinv] using (congrArg (fun x => uinv * x) hu).symm
        exact (congrArg (algebraMap 𝒪[K_v] K_v) h1'').trans (map_one _)
      rw [hup, map_one]
    have hle1 : ValuativeRel.valuation K_v (uinv : K_v) ≤ 1 := uinv.2
    have hlt_int : v.intValuation (p : 𝓞 ℚ) < 1 :=
      (v.intValuation_lt_one_iff_mem (p : 𝓞 ℚ)).mpr hp_mem_v
    have hlt1 : ValuativeRel.valuation K_v (p : K_v) < 1 := by
      rw [(ValuativeRel.isEquiv (ValuativeRel.valuation K_v) Valued.v).lt_one_iff_lt_one]
      have hp_alg : (p : v.adicCompletion ℚ) = algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (p : 𝓞 ℚ) :=
        (map_natCast (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ)) p).symm
      rw [hp_alg]
      simpa using
        ((HeightOneSpectrum.valuedAdicCompletion_eq_valuation v (p : 𝓞 ℚ)).trans
          (HeightOneSpectrum.valuation_of_algebraMap v (p : 𝓞 ℚ))).trans_lt hlt_int
    have hmul_le :
        ValuativeRel.valuation K_v (uinv : K_v) * ValuativeRel.valuation K_v (p : K_v) ≤
          1 * ValuativeRel.valuation K_v (p : K_v) :=
      mul_le_mul' hle1 le_rfl
    rw [one_mul] at hmul_le
    exact not_lt_of_ge (h1 ▸ hmul_le) hlt1
  have hrc_p : ringChar 𝓀[K_v] = p :=
    ((Nat.dvd_prime hp).mp
      (not_not.mp
        ((IsLocalRing.isUnit_natCast_iff_not_dvd (R := 𝒪[K_v])).not.mp hnot_unit_p))).resolve_left
      CharP.ringChar_ne_one
  have : CharP 𝓀[K_v] p := hrc_p ▸ ringChar.charP 𝓀[K_v]
  let φ_v : ZMod p →+* 𝓀[K_v] := ZMod.castHom (dvd_refl p) 𝓀[K_v]
  have hf_res_v : f_int.map (IsLocalRing.residue 𝒪[K_v]) =
      (X - C (φ_v u)) ^ 2 * (hbar.map φ_v) := by
    have hmap : f_int.map (IsLocalRing.residue 𝒪[K_v]) =
        ((quadrinomial a b c n).map (Int.castRingHom (ZMod p))).map φ_v := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      ext m
      simp [φ_v]
    rw [hmap, hfbar_fac, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
  have hθ_root : aeval (θ.1 : K) ((quadrinomial a b c n).map (Int.castRingHom K)) = 0 := by
    have h0 := congrArg (algebraMap (𝓞 K) K) (minpoly.aeval ℤ θ.1)
    rw [map_zero, hf, aeval_def, Polynomial.hom_eval₂] at h0
    have hcomp : (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) = Int.castRingHom K :=
      RingHom.ext fun _ => by simp
    rw [hcomp, Polynomial.eval₂_eq_eval_map] at h0
    simpa [aeval_def] using h0
  have haeval_Lw : ∀ w : W,
      aeval (algebraMap K (w.1.adicCompletion K) (θ.1 : K))
        (f_int.map (algebraMap 𝒪[K_v] (w.1.adicCompletion K))) = 0 := by
    intro w
    have hmap_eq : f_int.map (algebraMap 𝒪[K_v] (w.1.adicCompletion K)) =
        (quadrinomial a b c n).map (Int.castRingHom (w.1.adicCompletion K)) := by
      rw [Polynomial.map_map]
      congr 1
      ext m
      simp
    rw [hmap_eq]
    have hcomm := congrArg (algebraMap K (w.1.adicCompletion K)) hθ_root
    rw [map_zero] at hcomm
    convert hcomm using 1
    simp [aeval_def]
  have hb_w_mem : ∀ w : W, algebraMap K (w.1.adicCompletion K) (θ.1 : K) ∈
      𝒪[w.1.adicCompletion K] := by
    intro w
    rw [TauCeti.integerRing_eq_integralClosure K_v (w.1.adicCompletion K)]
    refine ⟨f_int, (monic_quadrinomial a b c hn).map _, ?_⟩
    have h0 := haeval_Lw w
    simpa [aeval_def, Polynomial.eval₂_map] using h0
  let b_w : ∀ w : W, 𝒪[w.1.adicCompletion K] := fun w => ⟨_, hb_w_mem w⟩
  let f_w : ∀ w : W, 𝒪[w.1.adicCompletion K][X] := fun w =>
    f_int.map (algebraMap 𝒪[K_v] 𝒪[w.1.adicCompletion K])
  have haeval_bw : ∀ w : W, aeval (b_w w) (f_w w) = 0 := by
    intro w
    apply FaithfulSMul.algebraMap_injective 𝒪[w.1.adicCompletion K] (w.1.adicCompletion K)
    rw [map_zero, aeval_def, Polynomial.hom_eval₂]
    have hcomp :
        ((algebraMap 𝒪[w.1.adicCompletion K] (w.1.adicCompletion K)).comp
            (algebraMap 𝒪[w.1.adicCompletion K] 𝒪[w.1.adicCompletion K])).comp
          (algebraMap 𝒪[K_v] 𝒪[w.1.adicCompletion K]) =
        algebraMap 𝒪[K_v] (w.1.adicCompletion K) :=
      RingHom.ext fun x => by
        simp only [RingHom.comp_apply]
        exact RingHom.congr_fun TauCeti.algebraMap_comp_algebraMap_integerRing x
    dsimp only [f_w]
    rw [Polynomial.eval₂_map, hcomp, Polynomial.eval₂_eq_eval_map]
    exact haeval_Lw w
  have hunram_of_ne : ∀ w : W,
      IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) ≠
        algebraMap 𝓀[K_v] 𝓀[w.1.adicCompletion K] (φ_v u) →
      w.1.asIdeal.ramificationIdx ℤ = 1 := fun w hne =>
    ramificationIdx_eq_one_of_residue_ne θ n hsep_hbar v φ_v hf_res_v w (b_w w) rfl
      (haeval_bw w) hne
  let W_ram : Finset W := Finset.univ.filter fun w =>
    IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) =
      algebraMap 𝓀[K_v] 𝓀[w.1.adicCompletion K] (φ_v u)
  have hsum_ram_le2 :
      ∑ w ∈ W_ram, w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ ≤ 2 :=
    sum_ramification_mul_inertia_le_two θ hn hf hhbar_u v φ_v hf_res_v b_w (fun _ => rfl)
      haeval_bw W_ram fun w hw => (Finset.mem_filter.mp hw).2
  have he_le2 : ∀ w : W, w.1.asIdeal.ramificationIdx ℤ ≤ 2 := by
    intro w
    by_cases hw : w ∈ W_ram
    · have hle := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw).trans hsum_ram_le2
      have hf_pos : 1 ≤ w.1.asIdeal.inertiaDeg ℤ := by
        rw [← Ideal.inertiaDeg_ringOfIntegers_rat_eq_int,
          ← HeightOneSpectrum.finrank_residueField_adicCompletion (K := ℚ) (L := K) v w.1]
        exact Module.finrank_pos
      nlinarith
    · rw [hunram_of_ne w (fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩))]
      omega
  have hv_over : Ideal.span {(p : ℤ)} = v.asIdeal.under ℤ :=
    Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.under ℤ v.asIdeal).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_v))
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hv_over⟩
  have hprimes_eq : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) = v.asIdeal.primesOver (𝓞 K) :=
    (Ideal.primesOver_under_ringOfIntegers_rat_eq
      (p := Ideal.span {(p : ℤ)}) (S := 𝓞 K) v.asIdeal).symm
  have htame : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), ¬ p ∣ P.ramificationIdx ℤ := by
    intro P hP hdiv
    rw [hprimes_eq] at hP
    let w : W := (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 K) v).symm ⟨P, hP⟩
    have hw_as : w.1.asIdeal = P := by simp [w]
    have he_pos : 1 ≤ w.1.asIdeal.ramificationIdx ℤ := by
      have hram_rat : w.1.asIdeal.ramificationIdx (𝓞 ℚ) = w.1.asIdeal.ramificationIdx ℤ :=
        Ideal.ramificationIdx_ringOfIntegers_rat_eq_int w.1.asIdeal
      have h0 : w.1.asIdeal.ramificationIdx ℤ ≠ 0 := by
        rw [← hram_rat,
          ← HeightOneSpectrum.ramificationIndex_adicCompletion (K := ℚ) (L := K) v w.1]
        exact TauCeti.ramificationIndex_pos.ne'
      omega
    have he2 : w.1.asIdeal.ramificationIdx ℤ ≤ 2 := he_le2 w
    rw [hw_as] at he_pos he2
    have hp_le : p ≤ P.ramificationIdx ℤ := Nat.le_of_dvd (by omega) hdiv
    have hp_two : 2 ≤ p := hp.two_le
    omega
  rw [padicValNat_discr_eq_sum_tame K p htame]
  let equivW := HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 K) v
  have hsum_eq :
      ∑ P ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
        P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1) =
      ∑ w : W, w.1.asIdeal.inertiaDeg ℤ * (w.1.asIdeal.ramificationIdx ℤ - 1) := by
    simp_rw [hprimes_eq]
    refine Finset.sum_bij
      (fun P hP => equivW.symm ⟨P, Set.mem_toFinset.mp hP⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun P₁ hP₁ P₂ hP₂ heq => by
        have h1 := congrArg (fun w : W => w.1.asIdeal) heq
        simpa [equivW] using h1)
      (fun w _ => ⟨(equivW w).1, Set.mem_toFinset.mpr (equivW w).2, by
        have hsub : (⟨(equivW w).1, (equivW w).2⟩ : v.asIdeal.primesOver (𝓞 K)) = equivW w :=
          Subtype.coe_eta _ _
        rw [hsub, equivW.symm_apply_apply]⟩)
      (fun P hP => by simp [equivW])
  rw [hsum_eq]
  have hsum_le1 :
      ∑ w : W, w.1.asIdeal.inertiaDeg ℤ * (w.1.asIdeal.ramificationIdx ℤ - 1) ≤ 1 := by
    have hsplit_sum :
        ∑ w : W, w.1.asIdeal.inertiaDeg ℤ * (w.1.asIdeal.ramificationIdx ℤ - 1) =
        ∑ w ∈ W_ram, w.1.asIdeal.inertiaDeg ℤ * (w.1.asIdeal.ramificationIdx ℤ - 1) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ W_ram) fun w _ hw => ?_
      rw [hunram_of_ne w (fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩))]
      simp
    rw [hsplit_sum]
    have h2mul :
        2 * ∑ w ∈ W_ram, w.1.asIdeal.inertiaDeg ℤ * (w.1.asIdeal.ramificationIdx ℤ - 1) ≤
          ∑ w ∈ W_ram, w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have he2 := he_le2 w
      interval_cases h_e : w.1.asIdeal.ramificationIdx ℤ <;> omega
    have hle2 := h2mul.trans hsum_ram_le2
    omega
  have hsum_ge1 :
      1 ≤ ∑ w : W, w.1.asIdeal.inertiaDeg ℤ * (w.1.asIdeal.ramificationIdx ℤ - 1) := by
    rw [← hsum_eq, ← padicValNat_discr_eq_sum_tame K p htame]
    have hne0 : padicValNat p (NumberField.discr K).natAbs ≠ 0 := by
      rw [Nat.padicValNat_def, ← Nat.one_le_iff_ne_zero,
        ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one
          (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)), pow_one]
      exact Int.natCast_dvd.mp hpd
    omega
  omega

/-- **Corollary 1.6 (repaired)**: let `K = ℚ(θ)` be generated by a root `θ` of an irreducible
quadrinomial `f(x) = x^n + a x^2 + b x + c ∈ ℤ[x]` (`n ≥ 3`, `b^2 = 4ac`). Suppose every prime `p`
dividing `gcd(b, D_f)` satisfies `SatisfiesIndexCondition a b c n p`. Then
`|d_K| = (∏_{p ∣ gcd(b, D_f)} p^{v_p(D_f)}) * (∏_{p ∣ D_f, p ∤ b} p^{v_p(D_f) mod 2})`. -/
theorem natAbs_discr_eq_prod {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    (hcond : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b →
      (p : ℤ) ∣ (quadrinomial a b c n).discr → SatisfiesIndexCondition a b c n p) :
    (NumberField.discr K).natAbs =
      (∏ p ∈ (quadrinomial a b c n).discr.natAbs.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ b),
        p ^ padicValNat p (quadrinomial a b c n).discr.natAbs) *
      (∏ p ∈ (quadrinomial a b c n).discr.natAbs.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ b),
        p ^ (padicValNat p (quadrinomial a b c n).discr.natAbs % 2)) := by
  set D : ℕ := (quadrinomial a b c n).discr.natAbs
  have hD_rel : D = θ.index ^ 2 * (NumberField.discr K).natAbs := by
    have hrel := congrArg Int.natAbs θ.discr_minpoly_eq_index_sq_mul_discr
    rw [hf, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hrel
    exact hrel
  have hd_ne0 : (NumberField.discr K).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
  have hD_ne0 : D ≠ 0 := by
    rw [hD_rel]
    exact mul_ne_zero (pow_ne_zero 2 θ.index_pos.ne') hd_ne0
  have hRHS_ne0 :
      (∏ p ∈ D.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ b), p ^ padicValNat p D) *
      (∏ p ∈ D.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ b),
        p ^ (padicValNat p D % 2)) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
      (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    · exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
    · exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  apply Nat.factorization_inj hd_ne0 hRHS_ne0
  ext p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    have : Fact p.Prime := ⟨hp⟩
    have hval_D : multiplicity p D =
        2 * multiplicity p θ.index + multiplicity p (NumberField.discr K).natAbs := by
      rw [hD_rel, Nat.multiplicity_mul (pow_ne_zero 2 θ.index_pos.ne') hd_ne0,
        Nat.multiplicity_pow θ.index 2]
    have hmult_finset : ∀ (S : Finset ℕ) (g : ℕ → ℕ),
        (∀ q ∈ S, g q ≠ 0) → multiplicity p (∏ q ∈ S, g q) = ∑ q ∈ S, multiplicity p (g q) := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp [multiplicity_eq_zero_of_not_dvd hp.not_dvd_one]
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          Nat.multiplicity_mul (hg a (Finset.mem_insert_self a S))
            (Finset.prod_ne_zero_iff.mpr fun q hq => hg q (Finset.mem_insert_of_mem hq)),
          ih fun q hq => hg q (Finset.mem_insert_of_mem hq)]
    have hmult_self : multiplicity p p = 1 :=
      (Nat.factorization_def p hp).symm.trans (Nat.Prime.factorization_self hp)
    have hmult_other : ∀ {q : ℕ}, q.Prime → q ≠ p → ∀ k : ℕ, multiplicity p (q ^ k) = 0 := by
      intro q hq hne k
      rw [Nat.multiplicity_pow q k]
      have h0 : multiplicity p q = 0 :=
        multiplicity_eq_zero_of_not_dvd fun h =>
          hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
      rw [h0, mul_zero]
    have hval_RHS :
        multiplicity p
          ((∏ q ∈ D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b), q ^ padicValNat q D) *
           (∏ q ∈ D.primeFactors.filter (fun q : ℕ => ¬ (q : ℤ) ∣ b),
              q ^ (padicValNat q D % 2))) =
        if p ∈ D.primeFactors then
          if (p : ℤ) ∣ b then multiplicity p D else multiplicity p D % 2
        else 0 := by
      rw [Nat.multiplicity_mul
        (Finset.prod_ne_zero_iff.mpr fun q hq =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun q hq =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero),
        hmult_finset _ _ fun q hq =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero,
        hmult_finset _ _ fun q hq =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero]
      by_cases hpD : p ∈ D.primeFactors
      · by_cases hpb : (p : ℤ) ∣ b
        · have hp_mem1 : p ∈ D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b) :=
            Finset.mem_filter.mpr ⟨hpD, hpb⟩
          rw [Finset.sum_eq_single p, Finset.sum_eq_zero, add_zero,
            Nat.multiplicity_pow p _, hmult_self, mul_one, Nat.padicValNat_def]
          · simp only [hpD, hpb, ↓reduceIte]
          · intro q hq
            have hne : q ≠ p := fun h => (Finset.mem_filter.mp hq).2 (h ▸ hpb)
            exact hmult_other (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hne _
          · intro q hq hne
            exact hmult_other (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hne _
          · intro hnot
            exact absurd hp_mem1 hnot
        · have hp_mem2 : p ∈ D.primeFactors.filter (fun q : ℕ => ¬ (q : ℤ) ∣ b) :=
            Finset.mem_filter.mpr ⟨hpD, hpb⟩
          rw [Finset.sum_eq_zero, Finset.sum_eq_single p, zero_add,
            Nat.multiplicity_pow p _, hmult_self, mul_one, Nat.padicValNat_def]
          · simp only [hpD, hpb, ↓reduceIte]
          · intro q hq hne
            exact hmult_other (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hne _
          · intro hnot
            exact absurd hp_mem2 hnot
          · intro q hq
            have hne : q ≠ p := fun h => hpb (h ▸ (Finset.mem_filter.mp hq).2)
            exact hmult_other (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hne _
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
        · simp only [hpD, ↓reduceIte]
        · intro q hq
          have hne : q ≠ p := fun h => hpD (h ▸ (Finset.mem_filter.mp hq).1)
          exact hmult_other (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hne _
        · intro q hq
          have hne : q ≠ p := fun h => hpD (h ▸ (Finset.mem_filter.mp hq).1)
          exact hmult_other (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hne _
    rw [hval_RHS]
    by_cases hpD_mem : p ∈ D.primeFactors
    · simp only [hpD_mem, ↓reduceIte]
      have hpD_int : (p : ℤ) ∣ (quadrinomial a b c n).discr :=
        Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hpD_mem)
      by_cases hpb : (p : ℤ) ∣ b
      · simp only [hpb, ↓reduceIte]
        have hndvd_ind : ¬ p ∣ θ.index :=
          (not_dvd_index_iff_conditions θ hn hb hf hpD_int).mpr (hcond p hp hpb hpD_int)
        have hind_val : multiplicity p θ.index = 0 :=
          multiplicity_eq_zero_of_not_dvd hndvd_ind
        omega
      · simp only [hpb, ↓reduceIte]
        by_cases hpd : (p : ℤ) ∣ NumberField.discr K
        · have hd1 : multiplicity p (NumberField.discr K).natAbs = 1 := by
            have h1 := padicValNat_discr_eq_one_of_not_dvd θ hn hb hf hpb hpd
            rwa [Nat.padicValNat_def] at h1
          omega
        · have hndvd_abs : ¬ p ∣ (NumberField.discr K).natAbs :=
            fun h => hpd (Int.ofNat_dvd_left.mpr h)
          have hd0 : multiplicity p (NumberField.discr K).natAbs = 0 :=
            multiplicity_eq_zero_of_not_dvd hndvd_abs
          omega
    · simp only [hpD_mem, ↓reduceIte]
      have hndvd_D : ¬ p ∣ D := fun h => hpD_mem (Nat.mem_primeFactors.mpr ⟨hp, h, hD_ne0⟩)
      have hndvd_d : ¬ p ∣ (NumberField.discr K).natAbs :=
        fun h => hndvd_D (hD_rel ▸ dvd_mul_of_dvd_right h _)
      exact multiplicity_eq_zero_of_not_dvd hndvd_d
  · have hnot1 : p ∉ (NumberField.discr K).natAbs.primeFactors :=
      fun h => hp (Nat.prime_of_mem_primeFactors h)
    have hnot2 : p ∉
        ((∏ q ∈ D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b), q ^ padicValNat q D) *
         (∏ q ∈ D.primeFactors.filter (fun q : ℕ => ¬ (q : ℤ) ∣ b),
            q ^ (padicValNat q D % 2))).primeFactors :=
      fun h => hp (Nat.prime_of_mem_primeFactors h)
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot1 hnot2
    rw [hnot1, hnot2]

end Papers.arxiv_2303_03138
