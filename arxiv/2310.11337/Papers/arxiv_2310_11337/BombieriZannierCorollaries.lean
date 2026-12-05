module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Widmer, "On the Northcott property
   for infinite extensions", arXiv:2310.11337, https://arxiv.org/abs/2310.11337, DOI:
   https://doi.org/10.2140/ent.2023.2.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11337.BombieriZannierTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Remark 1 Compositum Proof, Corollaries of Bombieri–Zannier, and Joint Non-Vacuity Witness

This module formalizes the alternative compositum proof in Remark 1, the Section 1 radical and
finite-exponent abelian Galois corollaries, and a concrete joint non-vacuity witness from Martin
Widmer's *"On the Northcott property for infinite extensions"* (`arXiv:2310.11337v1`, Sections 1
and 3):

1. **Remark 1 alternative compositum proof** (`NforAb_rev.tex`, L709–719): decomposition
   $M = E_1 \cdots E_r$ with $[E_i : K] \le d!$, divisibilities
   $\mathfrak{p}^{[M : E]} \mid D_{M/K}$ and $\mathfrak{p}^{[M : E]} \mid N_{T/K}(D_{M/T})$,
   Widmer invariant bound $\gamma(M / K) \ge p_M^{1 / ([K : \mathbb{Q}] d! e)}$, and
   `hasPropertyN_boundedAbelianCompositum_via_remark_one`.
2. **Corollaries (`\label{cor: BoZa}` and Checcoli–Dill criterion)** (`NforAb_rev.tex`, L403–407,
   L428–429): Property (N) for $\mathbb{Q}(1^{1/d}, 2^{1/d}, 3^{1/d}, \dots)$ and for abelian
   Galois extensions of number fields whose Galois group has finite exponent.
3. **Intended-domain joint witness**: $K = \mathbb{Q}(\sqrt{2})$, $d = 3$ in `AlgebraicClosure ℚ`.

## Main declarations

* `Papers.«arxiv-2310.11337».exists_iSup_eq_top_finrank_le_factorial`,
  `Papers.«arxiv-2310.11337».exists_mem_ramifiedSupport_of_iSup_eq_top`,
  `Papers.«arxiv-2310.11337».pow_finrank_dvd_relDiscr_of_mem_ramifiedSupport`,
  `Papers.«arxiv-2310.11337».pow_finrank_dvd_relNorm_relDiscr_commonInertiaFixedField`,
  `Papers.«arxiv-2310.11337».widmerDiscrInvariant_ge_of_remark_one`,
  `Papers.«arxiv-2310.11337».hasPropertyN_boundedAbelianCompositum_via_remark_one`.
* `Papers.«arxiv-2310.11337».adjoin_dth_roots_nat_le_boundedAbelianCompositum`,
  `Papers.«arxiv-2310.11337».hasPropertyN_adjoin_all_dth_roots_nat`,
  `Papers.«arxiv-2310.11337».hasPropertyN_adjoin_dth_roots_posNat`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_isAbelianGalois_of_hasBoundedExponent`,
  `Papers.«arxiv-2310.11337».hasPropertyN_univ_of_isAbelianGalois_of_exponentExists`,
  `Papers.«arxiv-2310.11337».bombieriZannier_quadratic_cubic_witness`.

## Source correspondence

* `NforAb_rev.tex` (`arXiv:2310.11337v1`): Section 1
  (`\label{cor: BoZa}`, L403–407; L428–429) and Section 3 (Remark 1, L709–719).
-/

public section

open Filter IntermediateField IsDedekindDomain Module NumberField Polynomial
open scoped NumberField Polynomial

namespace Papers.arxiv_2310_11337

/-! ### 1. Remark 1: Alternative Bounded-Degree Compositum Proof (`NforAb_rev.tex`, L709–719) -/

section RemarkOneCompositum

/-- **Bounded-degree cyclic-quotient compositum decomposition (`NforAb_rev.tex`, L652–654,
L710)**: `M = E_1 ⋯ E_r` with `[E_i : K] ≤ d!`. -/
theorem exists_iSup_eq_top_finrank_le_factorial
    {K M : Type*} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M]
    [IsAbelianGalois K M] {d : ℕ} (hexp : Monoid.HasBoundedExponent Gal(M/K) d.factorial) :
    ∃ (n : ℕ) (E : Fin n → IntermediateField K M),
      (∀ i, Module.finrank K (E i) ≤ d.factorial) ∧ (⨆ i : Fin n, E i) = ⊤ := by
  obtain ⟨ι, hfin, H, _, _, hH_idx, hH_inf⟩ :=
    Group.exists_cyclic_iInf_eq_bot_of_isMulCommutative_of_hasBoundedExponent hexp
  let _ : Fintype ι := hfin
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i ↦ fixedField (H (eqv.symm i)), fun i ↦ ?_, ?_⟩
  · rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]; exact hH_idx (eqv.symm i)
  · have hfix : (⨆ i : Fin (Fintype.card ι), fixedField (H (eqv.symm i))).fixingSubgroup = ⊥ := by
      rw [← le_bot_iff, ← hH_inf]
      exact le_iInf fun j ↦ by
        have hle := le_iSup (fun i : Fin (Fintype.card ι) ↦ fixedField (H (eqv.symm i))) (eqv j)
        simpa [fixingSubgroup_fixedField] using fixingSubgroup_le hle
    rw [← IsGalois.fixedField_fixingSubgroup
      (⨆ i : Fin (Fintype.card ι), fixedField (H (eqv.symm i))), hfix, fixedField_bot]

private lemma notMem_ramifiedSupport_congr
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {F E : IntermediateField K M} (hFE : F = E) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (let _ : NumberField F := NumberField.of_module_finite K F;
      𝔭 ∉ TauCeti.NumberField.ramifiedSupport K F) ↔
    (let _ : NumberField E := NumberField.of_module_finite K E;
      𝔭 ∉ TauCeti.NumberField.ramifiedSupport K E) := by
  subst hFE; rfl

/-- **Ramification in at least one compositum factor (`NforAb_rev.tex`, L711)**. -/
theorem exists_mem_ramifiedSupport_of_iSup_eq_top
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsGalois K M] {ι : Type*} (E : ι → IntermediateField K M) (htop : (⨆ i : ι, E i) = ⊤)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport K M) :
    ∃ i : ι, let _ : NumberField (E i) := NumberField.of_module_finite K (E i)
      𝔭 ∈ TauCeti.NumberField.ramifiedSupport K (E i) := by
  by_contra hall; push Not at hall
  obtain ⟨⟨P, hP_pr, hP_lies⟩, hP_gt⟩ :=
    TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mp h𝔭
  dsimp only at hP_gt
  have hI_le : ∀ i : ι, P.inertia Gal(M/K) ≤ (E i).fixingSubgroup := fun i ↦ by
    let H := (E i).fixingSubgroup
    have hunram_H := (notMem_ramifiedSupport_congr (IsGalois.fixedField_fixingSubgroup (E i))
      𝔭).mpr (hall i)
    let _ : NumberField ↥(fixedField H) := NumberField.of_module_finite K ↥(fixedField H)
    rw [← Ideal.ramificationIdx_under_fixedField_eq_one_iff P H]
    have hPH_lies : (P.under (𝓞 ↥(fixedField H))).LiesOver 𝔭.asIdeal := ⟨by
      simp only [Ideal.under_def, Ideal.comap_comap,
        ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 ↥(fixedField H)) (𝓞 M)]
      exact hP_lies.over⟩
    by_contra hne1; have := Ideal.ramificationIdx_pos (𝓞 K) (P.under (𝓞 ↥(fixedField H)))
    exact hunram_H (TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mpr
      ⟨⟨P.under (𝓞 ↥(fixedField H)), hP_pr.comap _, hPH_lies⟩, by dsimp only; omega⟩)
  have htop_le : (⊤ : IntermediateField K M) ≤ fixedField (⨅ i : ι, (E i).fixingSubgroup) := by
    rw [← htop]
    exact iSup_le fun i x hx ↦ (mem_fixedField_iff _ x).mpr fun σ hσ ↦
      Subgroup.mem_iInf.mp hσ i ⟨x, hx⟩
  have hinf_bot : (⨅ i : ι, (E i).fixingSubgroup) = ⊥ := by
    rw [← le_bot_iff, ← IntermediateField.fixingSubgroup_top (F := K) (E := M),
      ← fixingSubgroup_fixedField (⨅ i : ι, (E i).fixingSubgroup)]
    exact fixingSubgroup_le htop_le
  have hI_bot : P.inertia Gal(M/K) = ⊥ := le_bot_iff.mp ((le_iInf hI_le).trans hinf_bot.le)
  have hcard : P.ramificationIdx (𝓞 K) = 1 := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(M/K) P, hI_bot, Subgroup.card_bot]
  omega

/-- **Tower discriminant power divisibility (`NforAb_rev.tex`, L712)**: `𝔭^{[M : E]} ∣ D_{M/K}`. -/
theorem pow_finrank_dvd_relDiscr_of_mem_ramifiedSupport
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (E : IntermediateField K M) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : let _ : NumberField E := NumberField.of_module_finite K E;
      𝔭 ∈ TauCeti.NumberField.ramifiedSupport K E) :
    𝔭.asIdeal ^ Module.finrank E M ∣ TauCeti.relDiscr (𝓞 K) (𝓞 M) := by
  let _ : NumberField E := NumberField.of_module_finite K E
  rw [TauCeti.NumberField.relDiscr_tower (K := K) (L := E) (M := M)]
  exact (pow_dvd_pow_of_dvd (TauCeti.NumberField.mem_ramifiedSupport.mp h𝔭) _).trans
    (dvd_mul_right _ _)

/-- **Inertia-tower elimination of `D_{T/K}` (`NforAb_rev.tex`, L713–714)**:
`𝔭^{[M : E]} ∣ N_{T/K}(D_{M/T})`. -/
theorem pow_finrank_dvd_relNorm_relDiscr_commonInertiaFixedField
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] (E : IntermediateField K M) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : let _ : NumberField E := NumberField.of_module_finite K E;
      𝔭 ∈ TauCeti.NumberField.ramifiedSupport K E) :
    let T := commonInertiaFixedField M 𝔭
    let _ : NumberField T := NumberField.of_module_finite K T
    𝔭.asIdeal ^ Module.finrank E M ∣ Ideal.relNorm (𝓞 K) (TauCeti.relDiscr (𝓞 T) (𝓞 M)) := by
  dsimp only
  let T := commonInertiaFixedField M 𝔭
  let _ : NumberField T := NumberField.of_module_finite K T
  have hdvd_MK := pow_finrank_dvd_relDiscr_of_mem_ramifiedSupport E h𝔭
  rw [TauCeti.NumberField.relDiscr_tower (K := K) (L := T) (M := M)] at hdvd_MK
  have hndvd_TK : ¬ 𝔭.asIdeal ∣ TauCeti.relDiscr (𝓞 K) (𝓞 T) :=
    TauCeti.NumberField.mem_ramifiedSupport.not.mp (ramificationIdxIn_commonInertiaFixedField 𝔭).2
  have hcop : IsCoprime 𝔭.asIdeal (TauCeti.relDiscr (𝓞 K) (𝓞 T)) := by
    rw [Ideal.isCoprime_iff_sup_eq]; by_contra hne
    exact hndvd_TK (Ideal.dvd_iff_le.mpr (le_sup_right.trans (𝔭.isMaximal.eq_of_le hne
      le_sup_left).symm.le))
  exact hcop.pow.dvd_of_dvd_mul_left hdvd_MK

/-- **Remark 1 Widmer invariant bound (`NforAb_rev.tex`, L714–715)**: for `M ≤ K^{(d)}_{ab}` and
unramified `p ∈ ramifiedPrimes M`, `γ(M / K) ≥ p ^ (1 / ([K : ℚ] * d! * e))`. -/
theorem widmerDiscrInvariant_ge_of_remark_one
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {d : ℕ} {M : IntermediateField K Ω} [FiniteDimensional K M]
    (hM : M ≤ boundedAbelianCompositum K Ω d)
    {p : ℕ} (hpM : let _ : NumberField M := NumberField.of_module_finite K M;
      p ∈ NumberField.ramifiedPrimes M)
    (hpK : ¬ (p : ℤ) ∣ NumberField.discr K) :
    let _ : NumberField M := NumberField.of_module_finite K M
    ∃ 𝔭 ∈ primesOverNat K p, 𝔭 ∈ TauCeti.NumberField.ramifiedSupport K M ∧
      (p : ℝ) ^ ((1 : ℝ) / ((Module.finrank ℚ K : ℝ) * (d.factorial : ℝ) *
        (𝔭.asIdeal.ramificationIdxIn (𝓞 M) : ℝ))) ≤ widmerDiscrInvariant M := by
  dsimp only
  let _ : NumberField M := NumberField.of_module_finite K M
  have hp : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hpM
  have : IsAbelianGalois K M := isAbelianGalois_of_le_boundedAbelianCompositum hM
  obtain ⟨𝔭, h𝔭_p, h𝔭_ram⟩ := exists_ramifiedSupport_of_ramifiedPrime_of_not_dvd_discr hpM hpK
  obtain ⟨n, E, hE_deg, hE_top⟩ := exists_iSup_eq_top_finrank_le_factorial
    (hasBoundedExponent_galoisGroup_of_le_boundedAbelianCompositum hM)
  obtain ⟨i, h𝔭_Ei⟩ := exists_mem_ramifiedSupport_of_iSup_eq_top E hE_top h𝔭_ram
  refine ⟨𝔭, h𝔭_p, h𝔭_ram, ?_⟩
  let T := commonInertiaFixedField M 𝔭
  let _ : NumberField T := NumberField.of_module_finite K T
  let e := 𝔭.asIdeal.ramificationIdxIn (𝓞 M)
  have hdvd_nat := map_dvd Ideal.absNorm
    (pow_finrank_dvd_relNorm_relDiscr_commonInertiaFixedField (E i) h𝔭_Ei)
  rw [map_pow, Ideal.absNorm_relNorm] at hdvd_nat
  have hp_le_abs : p ≤ Ideal.absNorm 𝔭.asIdeal :=
    (absNorm_eq_pow_inertiaDegNat h𝔭_p).symm ▸ Nat.le_self_pow (inertiaDegNat_pos h𝔭_p).ne' p
  have hdiscr_pos : 0 < Ideal.absNorm (TauCeti.relDiscr (𝓞 T) (𝓞 M)) :=
    Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr TauCeti.relDiscr_ne_bot)
  have hnat_le : (p : ℝ) ^ (Module.finrank (E i) M : ℝ) ≤
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 T) (𝓞 M)) : ℝ) := by
    rw [Real.rpow_natCast, ← Nat.cast_pow]
    exact_mod_cast (Nat.pow_le_pow_left hp_le_abs _).trans (Nat.le_of_dvd hdiscr_pos hdvd_nat)
  have hga_ge := widmerDiscrInvariant_ge_of_subfield M T
  rw [finrank_commonInertiaFixedField_top 𝔭] at hga_ge
  have hrpow := Real.rpow_le_rpow (by positivity) hnat_le
    (by positivity : 0 ≤ (1 : ℝ) / ((Module.finrank ℚ M : ℝ) * (e : ℝ)))
  rw [← Real.rpow_mul (Nat.cast_nonneg p)] at hrpow
  have hexp_le : (1 : ℝ) / ((Module.finrank ℚ K : ℝ) * (d.factorial : ℝ) * (e : ℝ)) ≤
      (Module.finrank (E i) M : ℝ) * ((1 : ℝ) / ((Module.finrank ℚ M : ℝ) * (e : ℝ))) := by
    have hQM : Module.finrank ℚ M =
        Module.finrank ℚ K * Module.finrank K (E i) * Module.finrank (E i) M := by
      rw [Module.finrank_mul_finrank ℚ K (E i), Module.finrank_mul_finrank ℚ (E i) M]
    have hEM_ne : (Module.finrank (E i) M : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := E i) (M := M)).ne'
    have := Module.finrank_pos (R := ℚ) (M := K); have := Module.finrank_pos (R := K) (M := E i)
    have : 0 < e := Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (G := Gal(M/K)))
    have : (Module.finrank K (E i) : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast hE_deg i
    rw [show (Module.finrank (E i) M : ℝ) * ((1 : ℝ) / ((Module.finrank ℚ M : ℝ) * (e : ℝ))) =
        (1 : ℝ) / ((Module.finrank ℚ K : ℝ) * (Module.finrank K (E i) : ℝ) * (e : ℝ)) by
      rw [hQM, Nat.cast_mul, Nat.cast_mul]; field_simp [hEM_ne]]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hexp_le).trans
    (hrpow.trans hga_ge)

/-- **Alternative proof of Theorem `\ref{thm: 1}` via Remark 1 (`NforAb_rev.tex`, L709–719)**:
for any number field `K`, characteristic-zero extension `Ω / K`, and `d : ℕ`, `K^{(d)}_{ab}`
satisfies Property (N). -/
theorem hasPropertyN_boundedAbelianCompositum_via_remark_one
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] (d : ℕ) :
    Field.HasPropertyN (boundedAbelianCompositum K Ω d : Set Ω) := by
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hAC : Field.HasPropertyN
      (boundedAbelianCompositum K (AlgebraicClosure K) d : Set (AlgebraicClosure K)) := by
    refine hasPropertyN_of_tendsto_widmerDiscrInvariant
      (boundedAbelianCompositum K (AlgebraicClosure K) d) ?_
    let pFun : {M : IntermediateField K (AlgebraicClosure K) //
        FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K (AlgebraicClosure K) d} → ℕ :=
      fun M ↦
        have : NumberField M.1 := have := M.2.1; NumberField.of_module_finite K M.1
        largestRamifiedPrime M.1
    have hp_tend : Tendsto pFun Filter.cofinite Filter.atTop :=
      tendsto_largestRamifiedPrime_cofinite_atTop d
    have hc : (0 : ℝ) <
        (1 : ℝ) / ((Module.finrank ℚ K : ℝ) * (d.factorial : ℝ) * (d.factorial : ℝ)) := by
      have := Nat.factorial_pos d; have := Module.finrank_pos (R := ℚ) (M := K); positivity
    refine Filter.tendsto_atTop_mono' Filter.cofinite ?_
      ((tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop.comp hp_tend))
    filter_upwards [hp_tend.eventually_gt_atTop ((NumberField.discr K).natAbs + d)] with M hp_gt
    let _ : FiniteDimensional K M.1 := M.2.1
    let _ : NumberField M.1 := NumberField.of_module_finite K M.1
    have : IsAbelianGalois K M.1 := isAbelianGalois_of_le_boundedAbelianCompositum M.2.2
    obtain ⟨hp_mem, hp, hp_ndvd, he_fac⟩ := largestRamifiedPrime_gt_properties M.2.2 hp_gt
    obtain ⟨𝔭, h𝔭_p, _, hga⟩ := widmerDiscrInvariant_ge_of_remark_one M.2.2 hp_mem hp_ndvd
    have : 0 < 𝔭.asIdeal.ramificationIdxIn (𝓞 M.1) :=
      Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (G := Gal(M.1/K)))
    have := Module.finrank_pos (R := ℚ) (M := K); have := Nat.factorial_pos d
    have : (𝔭.asIdeal.ramificationIdxIn (𝓞 M.1) : ℝ) ≤ (d.factorial : ℝ) :=
      by exact_mod_cast he_fac 𝔭 h𝔭_p
    dsimp only [Function.comp_apply, pFun]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
      (one_div_le_one_div_of_le (by positivity) (by gcongr))).trans hga
  let L := boundedAbelianCompositum K Ω d
  have : IsGalois K L := (isAbelianGalois_boundedAbelianCompositum (k := K) (Ω := Ω) d).toIsGalois
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have hφ_sub : φ '' (Set.univ : Set L) ⊆
      (boundedAbelianCompositum K (AlgebraicClosure K) d : Set (AlgebraicClosure K)) := by
    rintro _ ⟨x, -, rfl⟩
    let B : IntermediateField K L := (boundedAbelianCompositum K (AlgebraicClosure K) d).comap φ
    have hle : boundedAbelianCompositum K Ω d ≤ B.map L.val := by
      rw [boundedAbelianCompositum_def]; refine sSup_le fun E ⟨hEab, hEfin, hEdeg⟩ z hz ↦ ?_
      have : IsAbelianGalois K E := hEab; have : FiniteDimensional K E := hEfin
      let ψ : E →ₐ[K] AlgebraicClosure K :=
        φ.comp (IntermediateField.inclusion (le_boundedAbelianCompositum E hEdeg))
      let eψ : E ≃ₐ[K] ψ.fieldRange := AlgEquiv.ofInjectiveField ψ
      have : IsAbelianGalois K ψ.fieldRange := IsAbelianGalois.of_algHom eψ.symm.toAlgHom
      have : FiniteDimensional K ψ.fieldRange := eψ.toLinearEquiv.finiteDimensional
      exact ⟨⟨z, le_boundedAbelianCompositum E hEdeg hz⟩,
        le_boundedAbelianCompositum ψ.fieldRange (eψ.symm.toLinearEquiv.finrank_eq.trans_le hEdeg)
          ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    obtain ⟨w, hwB, hwz⟩ := hle x.2
    exact (Subtype.ext hwz : w = x) ▸ hwB
  exact (Field.hasPropertyN_intermediateField_iff (L.restrictScalars ℚ)).mpr
    ((Field.hasPropertyN_image_iff φ.toRingHom Set.univ).mp (hAC.subset hφ_sub))

end RemarkOneCompositum

/-! ### 2. Section 1 Corollaries: `(\ref{cor: BoZa})` and Finite-Exponent Abelian Extensions -/

section Corollaries

private lemma kummer_mem_boundedAbelianCompositum
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {d : ℕ} (hd : 1 ≤ d) {ζ : K} (hζ : IsPrimitiveRoot ζ d)
    {r : Ω} {c : K} (hr : r ^ d = algebraMap K Ω c) :
    r ∈ boundedAbelianCompositum K Ω d := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · exact (boundedAbelianCompositum K Ω d).zero_mem
  have hd_pos : 0 < d := by omega
  let P : K[X] := Polynomial.X ^ d - Polynomial.C c
  have hr_root : Polynomial.aeval r P = 0 := by simp [P, hr]
  have hr_int : IsIntegral K r := ⟨P, Polynomial.monic_X_pow_sub_C c hd_pos.ne', hr_root⟩
  let E : IntermediateField K Ω := K⟮r⟯
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hr_int
  have hmin_dvd : minpoly K r ∣ P := minpoly.dvd K r hr_root
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hd_pos c
  have hP_deg : P.natDegree = d := Polynomial.natDegree_X_pow_sub_C (n := d) (a := c)
  have hdeg : Module.finrank K E ≤ d := (IntermediateField.adjoin.finrank hr_int).trans_le
    ((Polynomial.natDegree_le_of_dvd hmin_dvd hP_ne).trans hP_deg.le)
  let ζE : E := algebraMap K E ζ
  let rE : E := ⟨r, mem_adjoin_simple_self K r⟩
  have hrE0 : rE ≠ 0 := fun h ↦ hr0 (congrArg Subtype.val h)
  have hrE_pow : rE ^ d = algebraMap K E c := Subtype.ext hr
  have hζE : IsPrimitiveRoot ζE d := hζ.map_of_injective (algebraMap K E).injective
  let Q : E[X] := P.map (algebraMap K E)
  let Sr : Finset E := (Finset.range d).image (fun k ↦ ζE ^ k * rE)
  have hSr_card : Sr.card = d :=
    (Finset.card_image_of_injOn (hζE.injOn_pow_mul hrE0)).trans (Finset.card_range d)
  have hQ_ne : Q ≠ 0 := Polynomial.map_ne_zero hP_ne
  have hQ_deg : Q.natDegree = d :=
    (Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective _).trans hP_deg
  have hQ_roots : Q.roots = Sr.val := by
    have hle : Sr.val ≤ Q.roots := Multiset.le_iff_count.mpr fun w ↦ by
      by_cases hw : w ∈ Sr
      · rw [Multiset.count_eq_one_of_mem Sr.nodup hw]
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
        refine Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr ?_)
        rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        simp [Q, P, mul_pow, pow_right_comm, hζE.pow_eq_one, hrE_pow]
      · rw [Multiset.count_eq_zero_of_notMem hw]; exact Nat.zero_le _
    exact (Multiset.eq_of_le_of_card_le hle
      ((Polynomial.card_roots' Q).trans (hQ_deg.trans hSr_card.symm).le)).symm
  have hQ_spl : Q.Splits := by
    rw [Polynomial.splits_iff_card_roots, hQ_roots]; exact hSr_card.trans hQ_deg.symm
  have hmin_spl : ((minpoly K r).map (algebraMap K E)).Splits :=
    hQ_spl.of_dvd hQ_ne (Polynomial.map_dvd (algebraMap K E) hmin_dvd)
  have hrE_top : K⟮rE⟯ = (⊤ : IntermediateField K E) := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy, hyx⟩ : (x : Ω) ∈ (K⟮rE⟯).map E.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; exact x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  have hsplit : (minpoly K r).IsSplittingField K E := by
    have hmin_eq : minpoly K rE = minpoly K r := (minpoly.algHom_eq E.val E.val.injective rE).symm
    refine isSplittingField_iff_intermediateField.mpr ⟨hmin_spl, eq_top_iff.mpr ?_⟩
    rw [← hrE_top, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin K _
      (Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hr_int, hmin_eq ▸ minpoly.aeval K rE⟩)
  have : Normal K E := Normal.of_isSplittingField (minpoly K r)
  have : IsGalois K E := ⟨⟩
  have hmem_Sr : ∀ σ : Gal(E/K), ∃ k, σ rE = ζE ^ k * rE := fun σ ↦ by
    have hmem : σ rE ∈ Sr := by
      change σ rE ∈ Sr.val
      rw [← hQ_roots, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      have hσ_pow : (σ rE) ^ d = algebraMap K E c := by rw [← map_pow, hrE_pow, σ.commutes]
      simp [Q, P, hσ_pow]
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact ⟨k, hk.symm⟩
  have hfix : ∀ (n : ℕ) (ρ : Gal(E/K)), ρ (ζE ^ n) = ζE ^ n := fun n ρ ↦ by
    rw [← map_pow, ρ.commutes, map_pow]
  have : IsMulCommutative Gal(E/K) := .of_comm fun σ τ ↦ by
    obtain ⟨k, hk⟩ := hmem_Sr τ; obtain ⟨m, hm⟩ := hmem_Sr σ
    have hστ : (σ * τ) rE = (τ * σ) rE := by
      change σ (τ rE) = τ (σ rE)
      rw [hk, map_mul, hfix, hm, map_mul, hfix, hk]; ring
    have hcomp : (σ * τ).toAlgHom.comp (K⟮rE⟯).val = (τ * σ).toAlgHom.comp (K⟮rE⟯).val :=
      IntermediateField.adjoin_algHom_ext K fun _ hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hστ
    exact AlgEquiv.ext fun x ↦
      AlgHom.congr_fun hcomp ⟨x, hrE_top.symm ▸ IntermediateField.mem_top⟩
  have : IsAbelianGalois K E := {}
  exact le_boundedAbelianCompositum E hdeg (mem_adjoin_simple_self K r)

/-- **Kummer inclusion for `(\ref{cor: BoZa})` (`NforAb_rev.tex`, L403–406)**: over `K = ℚ(ζ_d)`
(`d ≥ 1`), `ℚ(1^{1/d}, 2^{1/d}, 3^{1/d}, ...) ⊆ K^{(d)}_{ab}`. -/
theorem adjoin_dth_roots_nat_le_boundedAbelianCompositum
    {Ω : Type*} [Field Ω] [CharZero Ω] {d : ℕ} (hd : 1 ≤ d) {ζ : Ω} (hζ : IsPrimitiveRoot ζ d) :
    IntermediateField.adjoin ℚ {r : Ω | ∃ n : ℕ, r ^ d = (n : Ω)} ≤
      (boundedAbelianCompositum ℚ⟮ζ⟯ Ω d).restrictScalars ℚ := by
  have hζK : IsPrimitiveRoot (⟨ζ, mem_adjoin_simple_self ℚ ζ⟩ : ℚ⟮ζ⟯) d :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  exact IntermediateField.adjoin_le_iff.mpr fun _ ⟨n, hr⟩ ↦
    kummer_mem_boundedAbelianCompositum hd hζK (c := (n : ℚ⟮ζ⟯)) (by simpa using hr)

/-- **Corollary `(\ref{cor: BoZa})` (`NforAb_rev.tex`, L403–407, all `d`-th roots form)**. -/
theorem hasPropertyN_adjoin_all_dth_roots_nat
    (Ω : Type*) [Field Ω] [CharZero Ω] {d : ℕ} (hd : 1 ≤ d) :
    Field.HasPropertyN (IntermediateField.adjoin ℚ {r : Ω | ∃ n : ℕ, r ^ d = (n : Ω)} : Set Ω) := by
  let Ωbar := AlgebraicClosure ℚ
  have hd_pos : 0 < d := by omega
  have hdeg_cyc : (Polynomial.cyclotomic d Ωbar).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero d Ωbar),
      Polynomial.natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hd_pos).ne'
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic d Ωbar) hdeg_cyc
  have : NeZero (d : Ωbar) := ⟨Nat.cast_ne_zero.mpr hd_pos.ne'⟩
  have hζ : IsPrimitiveRoot ζ d := (Polynomial.isRoot_cyclotomic_iff (n := d)).mp hζ_root
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional
    (IsIntegral.of_pow hd_pos (hζ.pow_eq_one ▸ isIntegral_one))
  let _ : NumberField ℚ⟮ζ⟯ := {}
  have hbar : Field.HasPropertyN
      (IntermediateField.adjoin ℚ {r : Ωbar | ∃ n : ℕ, r ^ d = (n : Ωbar)} : Set Ωbar) :=
    (hasPropertyN_boundedAbelianCompositum (K := ℚ⟮ζ⟯) (Ω := Ωbar) d).subset
      (adjoin_dth_roots_nat_le_boundedAbelianCompositum hd hζ)
  let L : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {r : Ω | ∃ n : ℕ, r ^ d = (n : Ω)}
  have : Algebra.IsAlgebraic ℚ L := IntermediateField.isAlgebraic_adjoin fun r ⟨n, hr⟩ ↦
    ⟨Polynomial.X ^ d - Polynomial.C (n : ℚ), Polynomial.monic_X_pow_sub_C _ hd_pos.ne',
      by simp [hr]⟩
  let φ : L →ₐ[ℚ] Ωbar := IsAlgClosed.lift
  have hφ_sub : φ '' (Set.univ : Set L) ⊆
      (IntermediateField.adjoin ℚ {r : Ωbar | ∃ n : ℕ, r ^ d = (n : Ωbar)} : Set Ωbar) := by
    rintro _ ⟨x, -, rfl⟩
    let B := (IntermediateField.adjoin ℚ {r : Ωbar | ∃ n : ℕ, r ^ d = (n : Ωbar)}).comap φ
    have hle : L ≤ B.map L.val := IntermediateField.adjoin_le_iff.mpr fun r ⟨n, hr⟩ ↦ by
      have hrL : r ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨n, hr⟩
      refine ⟨⟨r, hrL⟩, IntermediateField.subset_adjoin ℚ _ ⟨n, ?_⟩, rfl⟩
      change (φ ⟨r, hrL⟩) ^ d = (n : Ωbar)
      rw [← map_pow, (Subtype.ext hr : (⟨r, hrL⟩ : L) ^ d = (n : L)), map_natCast]
    obtain ⟨w, hwB, hwz⟩ := hle x.2
    exact (Subtype.ext hwz : w = x) ▸ hwB
  exact (Field.hasPropertyN_intermediateField_iff L).mpr
    ((Field.hasPropertyN_image_iff φ.toRingHom Set.univ).mp (hbar.subset hφ_sub))

/-- **Corollary `(\ref{cor: BoZa})` (`NforAb_rev.tex`, L403–407, sequence form)**: for `d ≥ 1` and
any `r : ℕ → Ω` with `(r n) ^ d = n + 1`, `ℚ(1^{1/d}, 2^{1/d}, 3^{1/d}, ...)` has Property (N). -/
theorem hasPropertyN_adjoin_dth_roots_posNat
    {Ω : Type*} [Field Ω] [CharZero Ω] {d : ℕ} (hd : 1 ≤ d)
    (r : ℕ → Ω) (hr : ∀ n : ℕ, (r n) ^ d = ((n + 1 : ℕ) : Ω)) :
    Field.HasPropertyN (IntermediateField.adjoin ℚ (Set.range r) : Set Ω) :=
  (hasPropertyN_adjoin_all_dth_roots_nat Ω hd).subset
    (IntermediateField.adjoin_le_iff.mpr fun _ ⟨n, h⟩ ↦
      h ▸ IntermediateField.subset_adjoin ℚ _ ⟨n + 1, hr n⟩)

/-- **Checcoli–Dill finite-exponent Galois criterion (`NforAb_rev.tex`, L428–429,
`IntermediateField` form)**. -/
theorem hasPropertyN_of_isAbelianGalois_of_hasBoundedExponent
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (F : IntermediateField K Ω) [IsAbelianGalois K F] {e : ℕ}
    (he : Monoid.HasBoundedExponent Gal(F/K) e) :
    Field.HasPropertyN (F : Set Ω) := by
  obtain ⟨d, _, hFd⟩ :=
    (checcoli_zannier_boundedAbelianCompositum_iff F).mp ⟨inferInstance, e, he⟩
  exact (hasPropertyN_boundedAbelianCompositum d).subset hFd

/-- **Checcoli–Dill finite-exponent Galois criterion (`NforAb_rev.tex`, L428–429, field-extension
form)**. -/
theorem hasPropertyN_univ_of_isAbelianGalois_of_exponentExists
    {K L : Type*} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
    [IsAbelianGalois K L] (hexp : Monoid.ExponentExists Gal(L/K)) :
    Field.HasPropertyN (Set.univ : Set L) := by
  obtain ⟨e, he⟩ := (Monoid.exists_hasBoundedExponent_iff (G := Gal(L/K))).mpr hexp
  let F : IntermediateField K L := ⊤
  let eqv : F ≃ₐ[K] L := IntermediateField.topEquiv
  have : IsAbelianGalois K F := IsAbelianGalois.of_algHom eqv.toAlgHom
  simpa [F] using hasPropertyN_of_isAbelianGalois_of_hasBoundedExponent F
    ((Monoid.HasBoundedExponent.congr (AlgEquiv.autCongr eqv)).mpr he)

end Corollaries

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness (`K = ℚ(√2)`, `d = 3`) -/

section NonVacuityWitness

/-- **Intended-domain joint witness on `(K = ℚ(√2), Ω = AlgebraicClosure ℚ, d = 3)`**:
exhibits `K = ℚ(√2)` (`[K : ℚ] = 2 > 1`) in `AlgebraicClosure ℚ` for which `K^{(3)}_{ab}` has
infinite degree over `K` and `ℚ`, satisfies `liminf γ(M / K) = ∞`, and satisfies Property (N). -/
theorem bombieriZannier_quadratic_cubic_witness :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧
      1 < Module.finrank ℚ K ∧
      ¬ FiniteDimensional K (boundedAbelianCompositum K (AlgebraicClosure ℚ) 3) ∧
      ¬ FiniteDimensional ℚ (boundedAbelianCompositum K (AlgebraicClosure ℚ) 3) ∧
      Filter.liminf
        (fun M : {M : IntermediateField K (AlgebraicClosure ℚ) //
            FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K (AlgebraicClosure ℚ) 3} ↦
          (let _ := M.2.1; (widmerDiscrInvariant M.1 : EReal)))
        Filter.cofinite = ⊤ ∧
      Field.HasPropertyN
        (boundedAbelianCompositum K (AlgebraicClosure ℚ) 3 : Set (AlgebraicClosure ℚ)) := by
  let Ω := AlgebraicClosure ℚ
  have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C (2 : Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero (by decide) _)]; simp
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (2 : Ω)) hdeg2
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr_root
  let K : IntermediateField ℚ Ω := ℚ⟮r⟯
  have hr_aeval : Polynomial.aeval r (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0 := by
    simp [hr_root]
  have hr_int : IsIntegral ℚ r := ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ),
    Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide), hr_aeval⟩
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hr_int
  let _ : NumberField K := {}
  have hr_not_rat : r ∉ (⊥ : IntermediateField ℚ Ω) := by
    rintro ⟨q, hq⟩
    have hq2 : q ^ 2 = 2 := (algebraMap ℚ Ω).injective (by simpa [← hq] using hr_root)
    have hint : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      have hmul := congrArg (fun x : ℚ ↦ x * (q.den : ℚ) ^ 2) hq2
      rwa [← mul_pow, Rat.mul_den_eq_num] at hmul
    have hz : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hint
    obtain ⟨m, hm⟩ := Prime.dvd_of_dvd_pow Int.prime_two ⟨(q.den : ℤ) ^ 2, hz⟩
    have hev_n : 2 ∣ q.num.natAbs := Int.natCast_dvd.mp ⟨m, hm⟩
    have hz_d : (2 : ℤ) ∣ (q.den : ℤ) ^ 2 :=
      ⟨m ^ 2, by rw [hm] at hz; linarith [show (2 * m) ^ 2 = 4 * m ^ 2 by ring]⟩
    have hev_d : 2 ∣ q.den := Int.natCast_dvd_natCast.mp (Prime.dvd_of_dvd_pow Int.prime_two hz_d)
    exact absurd (Nat.dvd_gcd hev_n hev_d) (by rw [q.reduced]; decide)
  have hle2 : (minpoly ℚ r).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ r hr_aeval)
      (Polynomial.X_pow_sub_C_ne_zero (by decide) _)).trans (by compute_degree!)
  have hgt1 : 1 < (minpoly ℚ r).natDegree := by
    by_contra hle1
    have h1 : Module.finrank ℚ K = 1 := (IntermediateField.adjoin.finrank hr_int).trans
      (le_antisymm (not_lt.mp hle1) (minpoly.natDegree_pos hr_int))
    exact hr_not_rat ((IntermediateField.finrank_eq_one_iff.mp h1) ▸ mem_adjoin_simple_self ℚ r)
  have hfinK : Module.finrank ℚ K = 2 := by rw [IntermediateField.adjoin.finrank hr_int]; omega
  have hinf := not_finiteDimensional_boundedAbelianCompositum (K := K) (Ω := Ω) (d := 3) (by decide)
  exact ⟨K, ‹_›, hfinK, by rw [hfinK]; decide, hinf.1, hinf.2,
    liminf_widmerDiscrInvariant_boundedAbelianCompositum_eq_top (by decide),
    hasPropertyN_boundedAbelianCompositum 3⟩

end NonVacuityWitness

end Papers.arxiv_2310_11337
