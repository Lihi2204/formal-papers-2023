module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "A Brief Introduction To
   Splitting Of Primes Over Number Fields", arXiv:2307.12175 (v1),
   https://arxiv.org/abs/2307.12175v1, DOI: https://doi.org/10.33140/JMTCM.02.09.02. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Papers.arxiv_2307_12175.SplittingDensity
public import TauCeti.RingTheory.DedekindDomain.KummerDedekind

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.Integer
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification

/-!
# Applications of Splitting Polar Density

This file formalizes the remaining corollaries of Section 4.3 (`cor2`, `cor3`, `cor4`) of
`arXiv:2307.12175v1` under standard Lean axioms.

## Main declarations

- `hasPolarDensity_iff_of_symmDiff_finite`: invariance of polar density under finite symmetric
  differences of prime sets.
- `splitsModPrimes` and `hasPolarDensity_splitsModPrimes`: Corollary 4.3.2, showing
  that for a monic polynomial `f ∈ (𝓞 K)[X]` irreducible over `K` with splitting field `L / K`,
  the set of height-one primes `𝔭` of `𝓞 K` modulo which `f` splits into linear factors has
  polar density `1 / [L : K]`.
- `primesCongruentSubgroup` and `hasPolarDensity_primesCongruentSubgroup`: Corollary 4.3.3,
  showing that for a subgroup `H ≤ (ZMod m)ˣ`, the set of rational primes `p`
  with `(p mod m) ∈ H` has polar density `Nat.card H / Nat.totient m`.
- `splitsCompletelyPrimes_sup`, `normal_eq_of_splitsCompletelyPrimes_eq`, and
  `le_iff_splitsCompletelyPrimes_subset`: Corollary 4.3.4, establishing the
  unique characterization of normal extensions `E / K` by `splitsCompletelyPrimes K E` and the
  inclusion-reversing correspondence `E ↔ splitsCompletelyPrimes K E`.
-/

@[expose] public section

namespace Papers.arxiv_2307_12175

open Complex Filter Finset IntermediateField IsDedekindDomain Module NumberField Polynomial Set
open UniqueFactorizationMonoid
open scoped nonZeroDivisors NumberField symmDiff

section FiniteInvariance

variable {K : Type*} [Field K] [NumberField K]

private lemma finite_partialDedekindZeta_analyticOnNhd_ne_zero
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    AnalyticOnNhd ℂ (partialDedekindZeta S) {s : ℂ | 0 < s.re} ∧
    ∀ s : ℂ, 0 < s.re → partialDedekindZeta S s ≠ 0 := by
  classical
  let F : ℂ → ℂ := fun s ↦ ∏ P ∈ hS.toFinset, eulerFactor P s
  have hF_an : AnalyticOnNhd ℂ F {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs
    dsimp only [F]
    generalize hS.toFinset = T
    refine Finset.induction_on T ?_ ?_
    · simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) s)
    · intro P T₀ hPT ih
      simp only [Finset.prod_insert hPT]
      refine AnalyticAt.mul ?_ ih
      refine AnalyticAt.inv ?_ (by
        by_contra h0
        exact inv_one_sub_absNorm_cpow_neg_ne_zero P hs (by rw [eulerFactor_def, h0, inv_zero]))
      have hpos : 0 < Ideal.absNorm P.asIdeal :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
      have ha : (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have hcpow : AnalyticAt ℂ (fun z : ℂ ↦ (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) s :=
        ((analyticAt_const.mul analyticAt_id.neg).cexp).congr
          (Filter.Eventually.of_forall fun z ↦ (Complex.cpow_def_of_ne_zero ha (-z)).symm)
      exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) s).sub hcpow
  have heq : Set.EqOn F (partialDedekindZeta S) {s : ℂ | 0 < s.re} := fun s _ ↦
    (partialDedekindZeta_finite hS s).symm
  have hopen : IsOpen {s : ℂ | 0 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine ⟨hF_an.congr hopen heq, fun s hs ↦ ?_⟩
  rw [partialDedekindZeta_finite hS s]
  exact Finset.prod_ne_zero_iff.mpr fun P _ ↦ inv_one_sub_absNorm_cpow_neg_ne_zero P hs

/-- Polar density is invariant under finite symmetric differences of sets of height-one primes. -/
theorem hasPolarDensity_iff_of_symmDiff_finite
    {𝒜 ℬ : Set (HeightOneSpectrum (𝓞 K))} (hdiff : (𝒜 ∆ ℬ).Finite) (d : ℚ) :
    HasPolarDensity 𝒜 d ↔ HasPolarDensity ℬ d := by
  have hstep : ∀ {X Y : Set (HeightOneSpectrum (𝓞 K))},
      (X ∆ Y).Finite → HasPolarDensity X d → HasPolarDensity Y d := by
    intro X Y hXY ⟨n, m, U, F, hn, hU, h1U, hM, hF, hord, hd⟩
    have hfin₁ : (X \ Y).Finite := hXY.subset fun P hP ↦ Set.mem_symmDiff.mpr (Or.inl hP)
    have hfin₂ : (Y \ X).Finite := hXY.subset fun P hP ↦ Set.mem_symmDiff.mpr (Or.inr hP)
    obtain ⟨hE₁_an, hE₁_ne⟩ := finite_partialDedekindZeta_analyticOnNhd_ne_zero hfin₁
    obtain ⟨hE₂_an, hE₂_ne⟩ := finite_partialDedekindZeta_analyticOnNhd_ne_zero hfin₂
    let H : Set ℂ := {s : ℂ | 0 < s.re}
    have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
    let ratio : ℂ → ℂ := fun s ↦ (partialDedekindZeta (Y \ X) s / partialDedekindZeta (X \ Y) s) ^ n
    have hratio_an : AnalyticOnNhd ℂ ratio H :=
      (hE₂_an.div hE₁_an hE₁_ne).pow n
    have hratio1_ne : ratio 1 ≠ 0 :=
      pow_ne_zero n (div_ne_zero (hE₂_ne 1 (by norm_num)) (hE₁_ne 1 (by norm_num)))
    let G : ℂ → ℂ := fun s ↦ F s * ratio s
    have hMG : MeromorphicOn G (U ∩ H) :=
      fun s hs ↦ (hM s hs.1).mul (hratio_an s hs.2).meromorphicAt
    refine ⟨n, m, U ∩ H, G, hn, hU.inter hH, ⟨h1U, by norm_num [H]⟩, hMG, ?_, ?_, hd⟩
    · intro s ⟨hsU, _⟩ hsre
      have hX_split : partialDedekindZeta X s =
          partialDedekindZeta (X ∩ Y) s * partialDedekindZeta (X \ Y) s := by
        rw [← partialDedekindZeta_union_of_disjoint disjoint_inf_sdiff hsre,
          Set.inter_union_sdiff]
      have hY_split : partialDedekindZeta Y s =
          partialDedekindZeta (X ∩ Y) s * partialDedekindZeta (Y \ X) s := by
        have hdisjY : Disjoint (X ∩ Y) (Y \ X) :=
          Set.disjoint_left.mpr fun P (h1 : P ∈ X ∩ Y) (h2 : P ∈ Y \ X) ↦ h2.2 h1.1
        rw [← partialDedekindZeta_union_of_disjoint hdisjY hsre]
        congr 1
        ext P
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
        tauto
      have hE₁0 : partialDedekindZeta (X \ Y) s ≠ 0 := hE₁_ne s (by linarith)
      have hYX : partialDedekindZeta Y s =
          partialDedekindZeta X s *
            (partialDedekindZeta (Y \ X) s / partialDedekindZeta (X \ Y) s) := by
        rw [hX_split, hY_split]
        field_simp [hE₁0]
      dsimp only [G, ratio]
      rw [hF s hsU hsre, hYX, mul_pow]
    · have h1_an : AnalyticAt ℂ ratio 1 := hratio_an 1 (by norm_num [H])
      change meromorphicOrderAt (F * ratio) 1 = -↑m
      simp [meromorphicOrderAt_mul (hM 1 h1U) h1_an.meromorphicAt, hord,
        h1_an.meromorphicOrderAt_eq, h1_an.analyticOrderAt_eq_zero.mpr hratio1_ne]
  exact ⟨hstep hdiff, hstep (symmDiff_comm 𝒜 ℬ ▸ hdiff)⟩

end FiniteInvariance

/-! ### Corollary 4.3.2: Kummer–Dedekind splitting of a polynomial modulo primes -/

section KummerDedekindDensity

variable (K : Type*) [Field K] [NumberField K]

/-- The set of height-one primes `𝔭` of `𝓞 K` modulo which a polynomial `f ∈ (𝓞 K)[X]` splits
into linear factors over the residue field `𝓞 K ⧸ 𝔭`. -/
def splitsModPrimes (f : (𝓞 K)[X]) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | (f.map (Ideal.Quotient.mk 𝔭.asIdeal)).Splits}

variable {K}

private lemma normalClosure_adjoin_root_eq_top
    {p : K[X]} (hp_irr : Irreducible p)
    {L : Type*} [Field L] [Algebra K L] [p.IsSplittingField K L]
    {α : L} (hα : Polynomial.aeval α p = 0) :
    IntermediateField.normalClosure K K⟮α⟯ L = ⊤ := by
  have : Normal K L := Normal.of_isSplittingField p
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_irr.ne_zero
  have hmon : (C p.leadingCoeff⁻¹ * p).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hirr' : Irreducible (C p.leadingCoeff⁻¹ * p) :=
    ((associated_unit_mul_left p (C p.leadingCoeff⁻¹)
      (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero hlc)))).symm).irreducible hp_irr
  have hmin_eq : ∀ γ : L, Polynomial.aeval γ p = 0 → minpoly K γ = C p.leadingCoeff⁻¹ * p := by
    intro γ hγ
    have hroot' : Polynomial.aeval γ (C p.leadingCoeff⁻¹ * p) = 0 := by
      simp only [map_mul, Polynomial.aeval_C, hγ, mul_zero]
    exact (minpoly.eq_of_irreducible_of_monic hirr' hroot' hmon).symm
  have hint_of_root : ∀ γ : L, Polynomial.aeval γ p = 0 → IsIntegral K γ := fun γ hγ ↦
    ⟨C p.leadingCoeff⁻¹ * p, hmon, by
      change Polynomial.aeval γ (C p.leadingCoeff⁻¹ * p) = 0
      rw [map_mul, Polynomial.aeval_C, hγ, mul_zero]⟩
  have hmin_α : minpoly K α = C p.leadingCoeff⁻¹ * p := hmin_eq α hα
  have hint_α : IsIntegral K α := hint_of_root α hα
  rw [eq_top_iff,
    ← ((isSplittingField_iff_intermediateField (p := p) (K := K) (L := L)).mp
      (inferInstance : p.IsSplittingField K L)).2,
    IntermediateField.adjoin_le_iff]
  intro β hβ
  rw [Polynomial.mem_rootSet] at hβ
  have hint_β : IsIntegral K β := hint_of_root β hβ.2
  have hmin_β : minpoly K β = C p.leadingCoeff⁻¹ * p := hmin_eq β hβ.2
  have hmin_eq_αβ : minpoly K α = minpoly K β := hmin_α.trans hmin_β.symm
  have h_root_eq :
      ∀ {q₁ q₂ : K[X]} (_ : q₁ = q₂),
        ∃ φ : AdjoinRoot q₁ ≃ₐ[K] AdjoinRoot q₂, φ (AdjoinRoot.root q₁) = AdjoinRoot.root q₂ := by
    rintro q₁ _ rfl
    exact ⟨AlgEquiv.refl, rfl⟩
  obtain ⟨e_mid, he_mid⟩ := h_root_eq hmin_eq_αβ
  let e : K⟮α⟯ ≃ₐ[K] K⟮β⟯ :=
    (IntermediateField.adjoinRootEquivAdjoin K hint_α).symm.trans
      (e_mid.trans (IntermediateField.adjoinRootEquivAdjoin K hint_β))
  let σ : L ≃ₐ[K] L := e.liftNormal L
  have hσα : σ α = β := by
    have hcomm := AlgEquiv.liftNormal_commutes e L (AdjoinSimple.gen K α)
    have he_gen : e (AdjoinSimple.gen K α) = AdjoinSimple.gen K β := by
      dsimp only [e]
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply,
        IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, he_mid,
        IntermediateField.adjoinRootEquivAdjoin_apply_root]
    rw [he_gen] at hcomm
    exact hcomm
  have hle : K⟮α⟯.map (σ : L →ₐ[K] L) ≤ IntermediateField.normalClosure K K⟮α⟯ L := by
    rw [IntermediateField.normalClosure_def'']
    exact le_iSup (fun τ : L ≃ₐ[K] L ↦ K⟮α⟯.map (τ : L →ₐ[K] L)) σ
  apply hle
  exact ⟨α, IntermediateField.mem_adjoin_simple_self K α, hσα⟩

private lemma exists_nonzero_mem_conductor_comap
    {E : Type*} [Field E] [NumberField E] [Algebra K E]
    (x : 𝓞 E) (hgen : Algebra.adjoin K {(x : E)} = ⊤) :
    ∃ c : 𝓞 K, c ≠ 0 ∧ c ∈ (conductor (𝓞 K) x).comap (algebraMap (𝓞 K) (𝓞 E)) := by
  classical
  let S : Finset (𝓞 E) := (Module.Finite.fg_top (R := 𝓞 K) (M := 𝓞 E)).choose
  have hS : Submodule.span (𝓞 K) (S : Set (𝓞 E)) = ⊤ :=
    (Module.Finite.fg_top (R := 𝓞 K) (M := 𝓞 E)).choose_spec
  have hx_mem : ∀ y : 𝓞 E, (y : E) ∈ Algebra.adjoin K {(x : E)} := fun _ ↦ by
    rw [hgen]; trivial
  have hcoeff : ∀ y : 𝓞 E, ∃ p : K[X], Polynomial.aeval (x : E) p = (y : E) := by
    intro y
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
    exact hx_mem y
  let allCoeffs : Finset K := S.biUnion fun y ↦
    let p := (hcoeff y).choose
    p.support.image p.coeff
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) allCoeffs (fun z : K ↦ z)
  refine ⟨(b : 𝓞 K), mem_nonZeroDivisors_iff_ne_zero.mp b.2, ?_⟩
  rw [Ideal.mem_comap, mem_conductor_iff]
  intro y
  have hy_span : y ∈ Submodule.span (𝓞 K) (S : Set (𝓞 E)) := by
    rw [hS]; trivial
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Subalgebra.add_mem _ hu hv)
    (fun r u _ hu ↦ by
      rw [Algebra.smul_def, ← mul_assoc, mul_comm (algebraMap (𝓞 K) (𝓞 E) (b : 𝓞 K)),
        mul_assoc, ← Algebra.smul_def]
      exact Subalgebra.smul_mem _ hu r) hy_span
  let p : K[X] := (hcoeff z).choose
  have hp_eq : Polynomial.aeval (x : E) p = (z : E) := (hcoeff z).choose_spec
  have hp_int : ∀ i ∈ p.support,
      IsLocalization.IsInteger (𝓞 K) (((b : 𝓞 K) : K) * p.coeff i) := by
    intro i hi
    have hmem : p.coeff i ∈ allCoeffs :=
      Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem _ hi⟩
    simpa [Algebra.smul_def] using hb (p.coeff i) hmem
  let p₀ : (𝓞 K)[X] :=
    ∑ i ∈ p.support.attach, Polynomial.monomial i.1 (hp_int i.1 i.2).choose
  have hp₀_map : p₀.map (algebraMap (𝓞 K) K) = Polynomial.C (((b : 𝓞 K) : K)) * p := by
    have hsum : ∀ T : Finset p.support,
        (∑ i ∈ T, Polynomial.monomial i.1 (hp_int i.1 i.2).choose).map (algebraMap (𝓞 K) K) =
          ∑ i ∈ T, Polynomial.monomial i.1 (((b : 𝓞 K) : K) * p.coeff i.1) := by
      intro T
      refine Finset.induction_on T (by simp) ?_
      intro a T₀ ha ih
      simp only [Finset.sum_insert ha, Polynomial.map_add, Polynomial.map_monomial,
        (hp_int a.1 a.2).choose_spec, ih]
    dsimp only [p₀]
    rw [hsum, Finset.sum_attach p.support fun i ↦
      Polynomial.monomial i (((b : 𝓞 K) : K) * p.coeff i)]
    have hmul_sum : Polynomial.C (((b : 𝓞 K) : K)) * p =
        ∑ i ∈ p.support, Polynomial.monomial i (((b : 𝓞 K) : K) * p.coeff i) := by
      conv_lhs => arg 2; rw [p.as_sum_support]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Polynomial.C_mul_monomial
    exact hmul_sum.symm
  have haeval_eq : algebraMap (𝓞 K) (𝓞 E) (b : 𝓞 K) * z = Polynomial.aeval x p₀ := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 E) E)
    rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 K) K E,
      ← Polynomial.aeval_algebraMap_apply (A := 𝓞 E) (B := E) x p₀,
      ← Polynomial.aeval_map_algebraMap (R := 𝓞 K) (A := K) (B := E)]
    have hxE : algebraMap (𝓞 E) E x = (x : E) := rfl
    have hzE : algebraMap (𝓞 E) E z = (z : E) := rfl
    rw [hxE, hzE, hp₀_map, map_mul, Polynomial.aeval_C, hp_eq]
  rw [haeval_eq, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p₀, rfl⟩

private lemma exists_nonzero_bezout_derivative
    {f : (𝓞 K)[X]} (hf_irr : Irreducible (f.map (algebraMap (𝓞 K) K))) :
    ∃ (c : 𝓞 K) (A₀ B₀ : (𝓞 K)[X]),
      c ≠ 0 ∧ A₀ * f + B₀ * Polynomial.derivative f = Polynomial.C c := by
  classical
  let fK : K[X] := f.map (algebraMap (𝓞 K) K)
  have hsep : fK.Separable := Irreducible.separable hf_irr
  obtain ⟨A, B, hAB⟩ := (hsep : IsCoprime fK (Polynomial.derivative fK))
  let supp : Finset K := A.support.image A.coeff ∪ B.support.image B.coeff
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) supp (fun z : K ↦ z)
  have hA_int : ∀ i ∈ A.support,
      IsLocalization.IsInteger (𝓞 K) (((b : 𝓞 K) : K) * A.coeff i) := by
    intro i hi
    have hmem : A.coeff i ∈ supp :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    simpa [Algebra.smul_def] using hb (A.coeff i) hmem
  have hB_int : ∀ i ∈ B.support,
      IsLocalization.IsInteger (𝓞 K) (((b : 𝓞 K) : K) * B.coeff i) := by
    intro i hi
    have hmem : B.coeff i ∈ supp :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    simpa [Algebra.smul_def] using hb (B.coeff i) hmem
  let A₀ : (𝓞 K)[X] :=
    ∑ i ∈ A.support.attach, Polynomial.monomial i.1 (hA_int i.1 i.2).choose
  let B₀ : (𝓞 K)[X] :=
    ∑ i ∈ B.support.attach, Polynomial.monomial i.1 (hB_int i.1 i.2).choose
  have hA₀_map : A₀.map (algebraMap (𝓞 K) K) = Polynomial.C (((b : 𝓞 K) : K)) * A := by
    have hsum : ∀ T : Finset A.support,
        (∑ i ∈ T, Polynomial.monomial i.1 (hA_int i.1 i.2).choose).map (algebraMap (𝓞 K) K) =
          ∑ i ∈ T, Polynomial.monomial i.1 (((b : 𝓞 K) : K) * A.coeff i.1) := by
      intro T
      refine Finset.induction_on T (by simp) ?_
      intro a T₀ ha ih
      simp only [Finset.sum_insert ha, Polynomial.map_add, Polynomial.map_monomial,
        (hA_int a.1 a.2).choose_spec, ih]
    dsimp only [A₀]
    rw [hsum, Finset.sum_attach A.support fun i ↦
      Polynomial.monomial i (((b : 𝓞 K) : K) * A.coeff i)]
    have hmul_sum : Polynomial.C (((b : 𝓞 K) : K)) * A =
        ∑ i ∈ A.support, Polynomial.monomial i (((b : 𝓞 K) : K) * A.coeff i) := by
      conv_lhs => arg 2; rw [A.as_sum_support]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Polynomial.C_mul_monomial
    exact hmul_sum.symm
  have hB₀_map : B₀.map (algebraMap (𝓞 K) K) = Polynomial.C (((b : 𝓞 K) : K)) * B := by
    have hsum : ∀ T : Finset B.support,
        (∑ i ∈ T, Polynomial.monomial i.1 (hB_int i.1 i.2).choose).map (algebraMap (𝓞 K) K) =
          ∑ i ∈ T, Polynomial.monomial i.1 (((b : 𝓞 K) : K) * B.coeff i.1) := by
      intro T
      refine Finset.induction_on T (by simp) ?_
      intro a T₀ ha ih
      simp only [Finset.sum_insert ha, Polynomial.map_add, Polynomial.map_monomial,
        (hB_int a.1 a.2).choose_spec, ih]
    dsimp only [B₀]
    rw [hsum, Finset.sum_attach B.support fun i ↦
      Polynomial.monomial i (((b : 𝓞 K) : K) * B.coeff i)]
    have hmul_sum : Polynomial.C (((b : 𝓞 K) : K)) * B =
        ∑ i ∈ B.support, Polynomial.monomial i (((b : 𝓞 K) : K) * B.coeff i) := by
      conv_lhs => arg 2; rw [B.as_sum_support]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Polynomial.C_mul_monomial
    exact hmul_sum.symm
  refine ⟨(b : 𝓞 K), A₀, B₀, mem_nonZeroDivisors_iff_ne_zero.mp b.2, ?_⟩
  apply Polynomial.map_injective (algebraMap (𝓞 K) K)
    (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA₀_map, hB₀_map]
  rw [← Polynomial.derivative_map]
  change Polynomial.C (((b : 𝓞 K) : K)) * A * fK +
      Polynomial.C (((b : 𝓞 K) : K)) * B * Polynomial.derivative fK =
    Polynomial.C (((b : 𝓞 K) : K))
  calc
    Polynomial.C (((b : 𝓞 K) : K)) * A * fK +
        Polynomial.C (((b : 𝓞 K) : K)) * B * Polynomial.derivative fK
      = Polynomial.C (((b : 𝓞 K) : K)) * (A * fK + B * Polynomial.derivative fK) := by ring
    _ = Polynomial.C (((b : 𝓞 K) : K)) * 1 := by rw [hAB]
    _ = Polynomial.C (((b : 𝓞 K) : K)) := mul_one _

private lemma splits_of_natDegree_le_one'
    {k : Type*} [Field k] {d : k[X]} (hd : d.natDegree ≤ 1) :
    d.Splits := by
  have heq : d = Polynomial.C (d.coeff 1) * Polynomial.X + Polynomial.C (d.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hd
  by_cases hc : d.coeff 1 = 0
  · rw [heq, hc, map_zero, zero_mul, zero_add]
    exact Polynomial.Splits.C _
  · have hlin : d = Polynomial.C (d.coeff 1) *
        (Polynomial.X - Polynomial.C (-d.coeff 0 / d.coeff 1)) := by
      calc
        d = Polynomial.C (d.coeff 1) * Polynomial.X + Polynomial.C (d.coeff 0) := heq
        _ = Polynomial.C (d.coeff 1) *
              (Polynomial.X - Polynomial.C (-d.coeff 0 / d.coeff 1)) := by
            rw [mul_sub, ← map_mul, mul_div_cancel₀ (-d.coeff 0) hc, map_neg, sub_neg_eq_add]
    rw [hlin]
    exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)

private lemma splits_iff_forall_normalizedFactors_natDegree_eq_one
    {k : Type*} [Field k] [NormalizationMonoid k[X]] {g : k[X]} (hg : g ≠ 0) :
    g.Splits ↔ ∀ d ∈ normalizedFactors g, d.natDegree = 1 := by
  constructor
  · intro hsplits d hd
    have hirr : Irreducible d := irreducible_of_normalized_factor d hd
    have hdvd : d ∣ g := dvd_of_mem_normalizedFactors hd
    exact (hsplits.of_dvd hg hdvd).natDegree_eq_one_of_irreducible hirr
  · intro hdeg
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hg
    rw [← hu]
    have hprod_splits : ∀ s : Multiset k[X],
        (∀ d ∈ s, d.natDegree = 1) → s.prod.Splits := by
      intro s
      refine Multiset.induction_on s ?_ ?_
      · intro _
        exact Polynomial.Splits.one
      · intro d s ih hs
        rw [Multiset.prod_cons]
        exact (splits_of_natDegree_le_one'
          (by rw [hs d (Multiset.mem_cons_self d s)])).mul
          (ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq))
    have hu_splits : (u : k[X]).Splits :=
      splits_of_natDegree_le_one'
        (by rw [Polynomial.natDegree_eq_zero_of_isUnit u.isUnit]; omega)
    exact (hprod_splits (normalizedFactors g) hdeg).mul hu_splits

/-- **Corollary 4.3.2**: let `f ∈ (𝓞 K)[X]` be a monic polynomial whose image
over `K` is irreducible, and let `L / K` be a splitting field of `f`. Then the set of height-one
primes `𝔭` of `𝓞 K` modulo which `f` splits into linear factors has polar density `1 / [L : K]`. -/
theorem hasPolarDensity_splitsModPrimes
    (f : (𝓞 K)[X]) (hf_monic : f.Monic)
    (hf_irr : Irreducible (f.map (algebraMap (𝓞 K) K)))
    (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [Polynomial.IsSplittingField K L (f.map (algebraMap (𝓞 K) K))] :
    HasPolarDensity (splitsModPrimes K f) (1 / (Module.finrank K L : ℚ)) := by
  classical
  let fK : K[X] := f.map (algebraMap (𝓞 K) K)
  have hfK_splits : (fK.map (algebraMap K L)).Splits :=
    Polynomial.IsSplittingField.splits L fK
  have hfK_deg : (fK.map (algebraMap K L)).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact hf_irr.degree_pos.ne'
  obtain ⟨α, hα_root⟩ := Polynomial.Splits.exists_eval_eq_zero hfK_splits hfK_deg
  have hα_aeval : Polynomial.aeval α fK = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hα_root
  have hnorm_top : IntermediateField.normalClosure K K⟮α⟯ L = ⊤ :=
    normalClosure_adjoin_root_eq_top hf_irr hα_aeval
  let E : IntermediateField K L := K⟮α⟯
  let αE : E := AdjoinSimple.gen K α
  have hα_int_K : IsIntegral (𝓞 K) α :=
    ⟨f, hf_monic, by
      dsimp only [fK] at hα_aeval
      rwa [Polynomial.aeval_map_algebraMap] at hα_aeval⟩
  have hα_int_Z : IsIntegral ℤ α :=
    isIntegral_trans (R := ℤ) (A := 𝓞 K) (B := L) α hα_int_K
  let x : 𝓞 E :=
    ⟨αE, isIntegral_algebraMap_iff.mp hα_int_Z⟩
  have hx_int : IsIntegral (𝓞 K) x := by
    refine ⟨f, hf_monic, ?_⟩
    apply (FaithfulSMul.algebraMap_injective (𝓞 E) E)
    apply (algebraMap E L).injective
    have h1 : algebraMap E L (algebraMap (𝓞 E) E x) = α := rfl
    change algebraMap E L (algebraMap (𝓞 E) E (Polynomial.aeval x f)) = 0
    rw [← Polynomial.aeval_algebraMap_apply (A := 𝓞 E) (B := E) x f,
      ← Polynomial.aeval_map_algebraMap (R := 𝓞 K) (A := K) (B := E),
      ← Polynomial.aeval_algebraMap_apply (A := E) (B := L) (algebraMap (𝓞 E) E x)
        (f.map (algebraMap (𝓞 K) K)), h1]
    exact hα_aeval
  have hmin_x : minpoly (𝓞 K) x = f := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K)
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions (K := K) (L := E) hx_int]
    have hroot_x : Polynomial.aeval (algebraMap (𝓞 E) E x) fK = 0 := by
      apply (algebraMap E L).injective
      have h1 : algebraMap E L (algebraMap (𝓞 E) E x) = α := rfl
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, h1]
      exact hα_aeval
    exact (minpoly.eq_of_irreducible_of_monic hf_irr hroot_x
      (hf_monic.map (algebraMap (𝓞 K) K))).symm
  have hx_gen : Algebra.adjoin K {(x : E)} = ⊤ := by
    have h1 : (x : E) = AdjoinSimple.gen K α := rfl
    rw [h1, eq_top_iff]
    intro y _
    have hy_sub : (y : L) ∈ (K⟮α⟯).toSubalgebra := y.2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite K α), Algebra.adjoin_singleton_eq_range_aeval] at hy_sub
    obtain ⟨p, hp⟩ := hy_sub
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨p, ?_⟩
    apply (algebraMap E L).injective
    change algebraMap E L (Polynomial.aeval (AdjoinSimple.gen K α) p) = (y : L)
    rw [← Polynomial.aeval_algebraMap_apply]
    exact hp
  obtain ⟨c₁, hc₁0, hc₁_cond⟩ := exists_nonzero_mem_conductor_comap x hx_gen
  obtain ⟨c₂, A₀, B₀, hc₂0, hbezout⟩ := exists_nonzero_bezout_derivative hf_irr
  let bad : Set (HeightOneSpectrum (𝓞 K)) :=
    {𝔭 | c₁ ∈ 𝔭.asIdeal ∨ c₂ ∈ 𝔭.asIdeal}
  have hbad_fin : bad.Finite := by
    have h1 : {𝔭 : HeightOneSpectrum (𝓞 K) | c₁ ∈ 𝔭.asIdeal}.Finite := by
      have hspan1 : Ideal.span {c₁} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hc₁0
      refine (Ideal.finite_factors hspan1).subset fun 𝔭 h𝔭 ↦ ?_
      rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
      exact h𝔭
    have h2 : {𝔭 : HeightOneSpectrum (𝓞 K) | c₂ ∈ 𝔭.asIdeal}.Finite := by
      have hspan2 : Ideal.span {c₂} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hc₂0
      refine (Ideal.finite_factors hspan2).subset fun 𝔭 h𝔭 ↦ ?_
      rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
      exact h𝔭
    exact h1.union h2
  have hsymm_sub : (splitsCompletelyPrimes K E ∆ splitsModPrimes K f) ⊆ bad := by
    intro 𝔭 h𝔭
    by_contra hnot_bad
    have hc₁_not : c₁ ∉ 𝔭.asIdeal := fun h ↦ hnot_bad (Or.inl h)
    have hc₂_not : c₂ ∉ 𝔭.asIdeal := fun h ↦ hnot_bad (Or.inr h)
    have hcond_cop : (conductor (𝓞 K) x).comap (algebraMap (𝓞 K) (𝓞 E)) ⊔ 𝔭.asIdeal = ⊤ := by
      by_contra hne_top
      have heq := 𝔭.isMaximal.eq_of_le hne_top le_sup_right
      exact hc₁_not (heq ▸ Ideal.mem_sup_left hc₁_cond)
    let mk := Ideal.Quotient.mk 𝔭.asIdeal
    let : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
    let fbar : (𝓞 K ⧸ 𝔭.asIdeal)[X] := f.map mk
    have hfbar_monic : fbar.Monic := hf_monic.map mk
    have hfbar_ne0 : fbar ≠ 0 := hfbar_monic.ne_zero
    have hfbar_sqf : Squarefree fbar := by
      have hmap_bez := congrArg (Polynomial.map mk) hbezout
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap_bez
      have hmkc₂ : mk c₂ ≠ 0 := by
        rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
        exact hc₂_not
      have hcop_bar : IsCoprime fbar (Polynomial.derivative fbar) := by
        refine ⟨Polynomial.C (mk c₂)⁻¹ * A₀.map mk, Polynomial.C (mk c₂)⁻¹ * B₀.map mk, ?_⟩
        have hcalc :
            Polynomial.C (mk c₂)⁻¹ * A₀.map mk * fbar +
              Polynomial.C (mk c₂)⁻¹ * B₀.map mk * Polynomial.derivative fbar =
            Polynomial.C (mk c₂)⁻¹ *
              (Polynomial.map mk A₀ * Polynomial.map mk f +
                Polynomial.map mk B₀ * Polynomial.map mk (Polynomial.derivative f)) := by
          dsimp only [fbar]
          rw [Polynomial.derivative_map]
          ring
        rw [hcalc, hmap_bez, ← Polynomial.C_mul, inv_mul_cancel₀ hmkc₂, Polynomial.C_1]
      exact Polynomial.Separable.squarefree hcop_bar
    let eqKD := TauCeti.KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk
      (R := 𝓞 K) (S := 𝓞 E) (x := x) (p := 𝔭.asIdeal)
      𝔭.isMaximal 𝔭.ne_bot hcond_cop hx_int
    have hfmin_eq : (minpoly (𝓞 K) x).map mk = fbar :=
      congrArg (Polynomial.map mk) hmin_x
    have hiff_split : 𝔭 ∈ splitsCompletelyPrimes K E ↔ 𝔭 ∈ splitsModPrimes K f := by
      rw [mem_splitsCompletelyPrimes_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one,
        splitsModPrimes, Set.mem_ofPred_eq]
      change (∀ Q ∈ 𝔭.asIdeal.primesOver (𝓞 E),
        Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1) ↔ fbar.Splits
      rw [splits_iff_forall_normalizedFactors_natDegree_eq_one hfbar_ne0]
      constructor
      · intro hall d hd
        have hd_min : d ∈ normalizedFactors ((minpoly (𝓞 K) x).map mk) :=
          hfmin_eq.symm ▸ hd
        let Q := eqKD.symm ⟨d, hd_min⟩
        have hQ_in : (Q : Ideal (𝓞 E)) ∈ 𝔭.asIdeal.primesOver (𝓞 E) := Q.2
        have hinert :=
          TauCeti.KummerDedekind.inertiaDeg_primesOverEquivNormalizedFactorsMinPolyMk_symm_apply
            𝔭.isMaximal 𝔭.ne_bot hcond_cop hx_int hd_min
        rw [← hinert]
        exact (hall Q.1 hQ_in).2
      · intro hdeg Q hQ
        let d := eqKD ⟨Q, hQ⟩
        have hd_fbar : d.1 ∈ normalizedFactors fbar := by
          rw [← hfmin_eq]
          exact d.2
        have hsymm_eq : eqKD.symm d = ⟨Q, hQ⟩ := eqKD.symm_apply_apply ⟨Q, hQ⟩
        have hinert :=
          TauCeti.KummerDedekind.inertiaDeg_primesOverEquivNormalizedFactorsMinPolyMk_symm_apply
            𝔭.isMaximal 𝔭.ne_bot hcond_cop hx_int d.2
        have hram :=
        TauCeti.KummerDedekind.ramificationIdx_primesOverEquivNormalizedFactorsMinPolyMk_symm_apply
            𝔭.isMaximal 𝔭.ne_bot hcond_cop hx_int d.2
        rw [hsymm_eq] at hinert hram
        have hmult : multiplicity d.1 ((minpoly (𝓞 K) x).map mk) = 1 := by
          rw [congrArg (multiplicity d.1) hfmin_eq]
          have hirr_d : Irreducible d.1 :=
            irreducible_of_normalized_factor d.1 hd_fbar
          have hdvd_d : d.1 ∣ fbar := dvd_of_mem_normalizedFactors hd_fbar
          have hnot_sq : ¬ (d.1 * d.1 ∣ fbar) := fun hsq ↦
            hirr_d.not_isUnit (hfbar_sqf d.1 hsq)
          have hfin_m : FiniteMultiplicity d.1 fbar :=
            FiniteMultiplicity.of_not_isUnit hirr_d.not_isUnit hfbar_ne0
          have hlt2 : multiplicity d.1 fbar < 2 := by
            by_contra hge2
            push Not at hge2
            have hpow2 : d.1 ^ 2 ∣ fbar :=
              (hfin_m.pow_dvd_iff_le_multiplicity).mpr hge2
            exact hnot_sq (by simpa [sq] using hpow2)
          have hge1 : 1 ≤ multiplicity d.1 fbar :=
            (hfin_m.pow_dvd_iff_le_multiplicity).mp (by simpa using hdvd_d)
          omega
        refine ⟨?_, ?_⟩
        · rw [hram, hmult]
        · rw [hinert, hdeg d.1 hd_fbar]
    rw [Set.mem_symmDiff] at h𝔭
    rcases h𝔭 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff_split.mp h1)
    · exact h2 (hiff_split.mpr h1)
  have hsymm_fin : (splitsCompletelyPrimes K E ∆ splitsModPrimes K f).Finite :=
    hbad_fin.subset hsymm_sub
  have : Normal K L := Normal.of_isSplittingField (f.map (algebraMap (𝓞 K) K))
  have : IsGalois K L := {}
  exact (hasPolarDensity_iff_of_symmDiff_finite hsymm_fin _).mp
    (hasPolarDensity_splitsCompletelyPrimes_of_isNormalClosure hnorm_top)

end KummerDedekindDensity

/-! ### Corollary 4.3.3: Primes in arithmetic progressions modulo `m` -/

section CyclotomicCongruenceDensity

/-- The set of height-one primes `𝔭` of `𝓞 ℚ` whose residue class modulo `m` lies in a given
subgroup `H ≤ (ZMod m)ˣ`. -/
def primesCongruentSubgroup (m : ℕ) (H : Subgroup (ZMod m)ˣ) :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 | ∃ a ∈ H, (Ideal.absNorm 𝔭.asIdeal : ZMod m) = a}

private theorem hasPolarDensity_primesCongruentSubgroup_of_cyclotomic
    (m : ℕ) [NeZero m] (H : Subgroup (ZMod m)ˣ)
    (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {m} ℚ F] [IsGalois ℚ F] :
    HasPolarDensity (primesCongruentSubgroup m H) ((Nat.card H : ℚ) / (Nat.totient m : ℚ)) := by
  let e : (F ≃ₐ[ℚ] F) ≃* (ZMod m)ˣ := IsCyclotomicExtension.Rat.galEquivZMod m F
  let H_gal : Subgroup (F ≃ₐ[ℚ] F) := H.comap e.toMonoidHom
  let L : IntermediateField ℚ F := IntermediateField.fixedField H_gal
  have : H_gal.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    have hcomm : g * n * g⁻¹ = n := by
      apply e.injective
      simp [mul_comm]
    rwa [hcomm]
  have hcard_H : Nat.card H_gal = Nat.card H := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun g ↦ ⟨e g.1, g.2⟩
        invFun := fun a ↦ ⟨e.symm a.1, by simp [H_gal, a.2]⟩
        left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1)
        right_inv := fun a ↦ Subtype.ext (e.apply_symm_apply a.1) }
  have hfin_L : Module.finrank L F = Nat.card H := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcard_H]
  have hfin_F : Module.finrank ℚ F = Nat.totient m :=
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  have hdeg_rel : (1 : ℚ) / (Module.finrank ℚ L : ℚ) = (Nat.card H : ℚ) / (Nat.totient m : ℚ) := by
    have hmul : Module.finrank ℚ L * Module.finrank L F = Module.finrank ℚ F :=
      Module.finrank_mul_finrank ℚ L F
    rw [hfin_L, hfin_F] at hmul
    have hL_pos : (Module.finrank ℚ L : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := L)).ne'
    have htot_pos : (Nat.totient m : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
    have hmul_q : (Module.finrank ℚ L : ℚ) * (Nat.card H : ℚ) = (Nat.totient m : ℚ) := by
      exact_mod_cast hmul
    rw [div_eq_div_iff hL_pos htot_pos, one_mul, mul_comm, hmul_q]
  have hd_L : HasPolarDensity (splitsCompletelyPrimes ℚ L)
      ((Nat.card H : ℚ) / (Nat.totient m : ℚ)) := by
    rw [← hdeg_rel]
    exact hasPolarDensity_splitsCompletelyPrimes_of_normal
  let bad : Set (HeightOneSpectrum (𝓞 ℚ)) := {𝔭 | (m : 𝓞 ℚ) ∈ 𝔭.asIdeal}
  have hbad_fin : bad.Finite := by
    have hm0 : Ideal.span {(m : 𝓞 ℚ)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr (NeZero.ne m)
    refine (Ideal.finite_factors hm0).subset fun 𝔭 h𝔭 ↦ ?_
    rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
    exact h𝔭
  have hsymm_sub : (splitsCompletelyPrimes ℚ L ∆ primesCongruentSubgroup m H) ⊆ bad := by
    intro 𝔭 h𝔭
    by_contra hm
    have hcop : Nat.Coprime (Ideal.absNorm 𝔭.asIdeal) m := by
      have hprime_N : (Ideal.absNorm 𝔭.asIdeal).Prime := by
        let eZ : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
        let J : Ideal ℤ := Ideal.map eZ 𝔭.asIdeal
        have hJ_prime : J.IsPrime := Ideal.map_isPrime_of_equiv eZ
        have hJ_ne_bot : J ≠ ⊥ := by
          intro hbot
          apply 𝔭.ne_bot
          ext x
          simp only [Ideal.mem_bot]
          constructor
          · intro hx
            have hxJ : eZ x ∈ J := Ideal.mem_map_of_mem eZ hx
            rw [hbot, Ideal.mem_bot] at hxJ
            exact eZ.injective (hxJ.trans (map_zero eZ).symm)
          · rintro rfl
            exact 𝔭.asIdeal.zero_mem
        have hgen_ne0 : Submodule.IsPrincipal.generator J ≠ 0 := fun h0 ↦
          hJ_ne_bot (by rw [← Ideal.span_singleton_generator J, h0, Ideal.span_singleton_zero])
        have hgen_prime : Prime (Submodule.IsPrincipal.generator J) := by
          rw [← Ideal.span_singleton_prime hgen_ne0, Ideal.span_singleton_generator]
          exact hJ_prime
        have hnat_prime : (Submodule.IsPrincipal.generator J).natAbs.Prime :=
          Int.prime_iff_natAbs_prime.mp hgen_prime
        have habs_eq : Ideal.absNorm 𝔭.asIdeal =
            (Submodule.IsPrincipal.generator J).natAbs := by
          rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
          let eQuot : (𝓞 ℚ ⧸ 𝔭.asIdeal) ≃+* (ℤ ⧸ J) :=
            Ideal.quotientEquiv 𝔭.asIdeal J eZ rfl
          rw [Nat.card_congr eQuot.toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
          conv_lhs => rw [← Ideal.span_singleton_generator J, Ideal.absNorm_span_singleton]
          simp [Algebra.norm_self]
        rwa [habs_eq]
      refine hprime_N.coprime_iff_not_dvd.mpr fun hdvd ↦ hm ?_
      have heq_norm : (Ideal.absNorm 𝔭.asIdeal : 𝓞 ℚ) ∈ 𝔭.asIdeal := by
        have : (Ideal.absNorm 𝔭.asIdeal : ℤ) ∈ 𝔭.asIdeal.under ℤ :=
          Ideal.absNorm_mem 𝔭.asIdeal
        simpa using Ideal.mem_comap.mp this
      obtain ⟨k, hk⟩ := hdvd
      have hcast : (m : 𝓞 ℚ) =
          (Ideal.absNorm 𝔭.asIdeal : 𝓞 ℚ) * (k : 𝓞 ℚ) := by
        exact_mod_cast hk
      dsimp only [bad]
      rw [Set.mem_ofPred_eq, hcast]
      exact 𝔭.asIdeal.mul_mem_right _ heq_norm
    let a : (ZMod m)ˣ := ZMod.unitOfCoprime (Ideal.absNorm 𝔭.asIdeal) hcop
    have ha_coe : (a : ZMod m) = (Ideal.absNorm 𝔭.asIdeal : ZMod m) :=
      ZMod.coe_unitOfCoprime _ hcop
    have hfrob_F : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ F
        (ConjClasses.mk (e.symm a)) :=
      (NumberField.Chebotarev.mem_frobeniusPrimeSet_galEquivZMod_symm_iff F m hm a).mpr ha_coe.symm
    have hfrob_L : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L
        (ConjClasses.map (AlgEquiv.restrictNormalHom L) (ConjClasses.mk (e.symm a))) :=
      NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom
        (ConjClasses.mk (e.symm a)) hfrob_F
    have hiff_cong : 𝔭 ∈ splitsCompletelyPrimes ℚ L ↔ 𝔭 ∈ primesCongruentSubgroup m H := by
      rw [mem_splitsCompletelyPrimes_iff,
        ← Set.mem_ofPred_eq (p := fun Q : HeightOneSpectrum (𝓞 ℚ) ↦
          (Q.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank ℚ L),
        ← NumberField.Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank]
      constructor
      · intro h1
        have hclass_eq :
            ConjClasses.map (AlgEquiv.restrictNormalHom L) (ConjClasses.mk (e.symm a)) = 1 := by
          by_contra hne
          exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne)
            hfrob_L h1
        have hres1 : AlgEquiv.restrictNormalHom L (e.symm a) = 1 := by
          rw [ConjClasses.map_mk] at hclass_eq
          have hclass_eq' :
              ConjClasses.mk (AlgEquiv.restrictNormalHom L (e.symm a)) = ConjClasses.mk 1 :=
            hclass_eq
          rw [ConjClasses.mk_eq_mk_iff_isConj] at hclass_eq'
          exact isConj_one_left.mp hclass_eq'
        have hmem_fix : e.symm a ∈ L.fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]
          intro x hx
          have hpt := AlgEquiv.ext_iff.mp hres1 ⟨x, hx⟩
          simpa [AlgEquiv.restrictNormalHom_apply] using congrArg Subtype.val hpt
        rw [IntermediateField.fixingSubgroup_fixedField] at hmem_fix
        have haH : a ∈ H := by
          simpa [H_gal] using hmem_fix
        exact ⟨a, haH, ha_coe.symm⟩
      · rintro ⟨b, hbH, hb_eq⟩
        have hab : a = b := Units.ext (ha_coe.trans hb_eq)
        subst hab
        have hmem_gal : e.symm a ∈ H_gal := by
          simp [H_gal, hbH]
        rw [← IntermediateField.fixingSubgroup_fixedField H_gal] at hmem_gal
        have hres1 : AlgEquiv.restrictNormalHom L (e.symm a) = 1 := by
          ext ⟨x, hx⟩
          rw [AlgEquiv.restrictNormalHom_apply L (e.symm a) ⟨x, hx⟩]
          exact (IntermediateField.mem_fixingSubgroup_iff L (e.symm a)).mp hmem_gal x hx
        have hclass_eq :
            ConjClasses.map (AlgEquiv.restrictNormalHom L) (ConjClasses.mk (e.symm a)) = 1 := by
          rw [ConjClasses.map_mk, hres1]
          rfl
        rwa [← hclass_eq]
    rw [Set.mem_symmDiff] at h𝔭
    rcases h𝔭 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff_cong.mp h1)
    · exact h2 (hiff_cong.mpr h1)
  have hsymm_fin : (splitsCompletelyPrimes ℚ L ∆ primesCongruentSubgroup m H).Finite :=
    hbad_fin.subset hsymm_sub
  exact (hasPolarDensity_iff_of_symmDiff_finite hsymm_fin _).mp hd_L

/-- **Corollary 4.3.3**: for any positive integer `m` (`[NeZero m]`) and any
subgroup `H ≤ (ZMod m)ˣ`, the set of rational primes `p` whose congruence class modulo `m` lies in
`H` has polar density `Nat.card H / Nat.totient m`. -/
theorem hasPolarDensity_primesCongruentSubgroup (m : ℕ) [NeZero m] (H : Subgroup (ZMod m)ˣ) :
    HasPolarDensity (primesCongruentSubgroup m H) ((Nat.card H : ℚ) / (Nat.totient m : ℚ)) := by
  let : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hgal : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  exact @hasPolarDensity_primesCongruentSubgroup_of_cyclotomic m _ H
    (CyclotomicField m ℚ) _ _ inferInstance hgal

end CyclotomicCongruenceDensity

/-! ### Corollary 4.3.4: Galois characterization of normal extensions by split primes -/

section GaloisCorrespondence

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma normal_sup_intermediateField
    (E₁ E₂ : IntermediateField K M) [Normal K E₁] [Normal K E₂] :
    Normal K ↥(E₁ ⊔ E₂) := by
  have hsup_eq : E₁ ⊔ E₂ = ⨆ b : Bool, cond b E₁ E₂ := by
    simp [iSup_bool_eq]
  let : ∀ b : Bool, Normal K ↥(cond b E₁ E₂) := by
    rintro (_ | _) <;> dsimp [cond] <;> infer_instance
  rw [hsup_eq]
  exact IntermediateField.normal_iSup K M (fun b : Bool ↦ cond b E₁ E₂)

/-- Complete splitting in a compositum of intermediate fields equals the intersection of the
completely split prime sets. -/
theorem splitsCompletelyPrimes_sup (E₁ E₂ : IntermediateField K M) :
    splitsCompletelyPrimes K ↥(E₁ ⊔ E₂) =
      splitsCompletelyPrimes K E₁ ∩ splitsCompletelyPrimes K E₂ := by
  ext 𝔭
  exact Ideal.ncard_primesOver_sup_eq_finrank_iff 𝔭.asIdeal E₁ E₂

/-- **Corollary 4.3.4 (`\label{cor4}`, uniqueness)**: two finite normal intermediate fields
`E₁, E₂` of `M / K` with the same set of completely split primes are equal. -/
theorem normal_eq_of_splitsCompletelyPrimes_eq
    (E₁ E₂ : IntermediateField K M) [Normal K E₁] [Normal K E₂]
    (heq : splitsCompletelyPrimes K E₁ = splitsCompletelyPrimes K E₂) :
    E₁ = E₂ := by
  have hsup_set : splitsCompletelyPrimes K ↥(E₁ ⊔ E₂) = splitsCompletelyPrimes K E₁ := by
    rw [splitsCompletelyPrimes_sup, heq, Set.inter_self]
  have : Normal K ↥(E₁ ⊔ E₂) := normal_sup_intermediateField E₁ E₂
  have hd_sup : HasPolarDensity (splitsCompletelyPrimes K ↥(E₁ ⊔ E₂))
      (1 / (Module.finrank K ↥(E₁ ⊔ E₂) : ℚ)) :=
    hasPolarDensity_splitsCompletelyPrimes_of_normal
  have hd_E₁ : HasPolarDensity (splitsCompletelyPrimes K E₁)
      (1 / (Module.finrank K E₁ : ℚ)) :=
    hasPolarDensity_splitsCompletelyPrimes_of_normal
  have hd_E₂ : HasPolarDensity (splitsCompletelyPrimes K E₂)
      (1 / (Module.finrank K E₂ : ℚ)) :=
    hasPolarDensity_splitsCompletelyPrimes_of_normal
  rw [hsup_set] at hd_sup
  have hdens₁ : (1 : ℚ) / (Module.finrank K ↥(E₁ ⊔ E₂) : ℚ) =
      (1 : ℚ) / (Module.finrank K E₁ : ℚ) :=
    hasPolarDensity_unique hd_sup hd_E₁
  have hdens₂ : (1 : ℚ) / (Module.finrank K ↥(E₁ ⊔ E₂) : ℚ) =
      (1 : ℚ) / (Module.finrank K E₂ : ℚ) :=
    hasPolarDensity_unique (heq ▸ hd_sup) hd_E₂
  have hfin₁ : Module.finrank K E₁ = Module.finrank K ↥(E₁ ⊔ E₂) := by
    have h1 : ((Module.finrank K ↥(E₁ ⊔ E₂) : ℚ))⁻¹ = ((Module.finrank K E₁ : ℚ))⁻¹ := by
      simpa [one_div] using hdens₁
    exact_mod_cast (inv_inj.mp h1).symm
  have hfin₂ : Module.finrank K E₂ = Module.finrank K ↥(E₁ ⊔ E₂) := by
    have h2 : ((Module.finrank K ↥(E₁ ⊔ E₂) : ℚ))⁻¹ = ((Module.finrank K E₂ : ℚ))⁻¹ := by
      simpa [one_div] using hdens₂
    exact_mod_cast (inv_inj.mp h2).symm
  have hE₁_eq : E₁ = E₁ ⊔ E₂ :=
    IntermediateField.eq_of_le_of_finrank_eq le_sup_left hfin₁
  have hE₂_eq : E₂ = E₁ ⊔ E₂ :=
    IntermediateField.eq_of_le_of_finrank_eq le_sup_right hfin₂
  exact hE₁_eq.trans hE₂_eq.symm

/-- **Corollary 4.3.4 (`\label{cor4}`, inclusion-reversing correspondence)**: for finite normal
intermediate fields `E₁, E₂` of `M / K`, `E₁ ≤ E₂` if and only if
`splitsCompletelyPrimes K E₂ ⊆ splitsCompletelyPrimes K E₁`. -/
theorem le_iff_splitsCompletelyPrimes_subset
    (E₁ E₂ : IntermediateField K M) [Normal K E₁] [Normal K E₂] :
    E₁ ≤ E₂ ↔ splitsCompletelyPrimes K E₂ ⊆ splitsCompletelyPrimes K E₁ := by
  constructor
  · intro hle 𝔭 h𝔭
    have hsup : E₁ ⊔ E₂ = E₂ := sup_of_le_right hle
    have hmem_sup : 𝔭 ∈ splitsCompletelyPrimes K ↥(E₁ ⊔ E₂) := by
      rwa [hsup]
    rw [splitsCompletelyPrimes_sup] at hmem_sup
    exact hmem_sup.1
  · intro hsub
    have : Normal K ↥(E₁ ⊔ E₂) := normal_sup_intermediateField E₁ E₂
    have hsup_eq : splitsCompletelyPrimes K ↥(E₁ ⊔ E₂) = splitsCompletelyPrimes K E₂ := by
      rw [splitsCompletelyPrimes_sup]
      exact Set.inter_eq_right.mpr hsub
    have hfield_eq : E₁ ⊔ E₂ = E₂ :=
      normal_eq_of_splitsCompletelyPrimes_eq (E₁ ⊔ E₂) E₂ hsup_eq
    exact sup_eq_right.mp hfield_eq

end GaloisCorrespondence

end Papers.arxiv_2307_12175
