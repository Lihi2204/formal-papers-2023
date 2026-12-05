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

public import PaperLib.NumberTheory.NumberField.NormValuation
public import Papers.arxiv_2310_11337.RamificationBasic
public import Papers.arxiv_2310_11337.WidmerCriterion
public import TauCeti.NumberTheory.NumberField.Discriminant.Relative

import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Widmer's Proof of Bombieri–Zannier's Theorem

This module formalizes Widmer's proof of Bombieri and Zannier's Theorem 1 (`\label{thm: 1}`) from
Martin Widmer's *"On the Northcott property for infinite extensions"* (`arXiv:2310.11337v1`,
Sections 1 and 3, `NforAb_rev.tex`, L399–402, L689–707):

1. **Common inertia fixed field (`commonInertiaFixedField`)**: in a finite abelian extension
   $M / K$, all prime ideals $\mathfrak{P}_i \mid \mathfrak{p}$ share the same inertia fixed field
   $T_i = T$, with $[M : T] = e$ and $\mathfrak{p}$ unramified in $T$.
2. **Dedekind different divisibility and relative discriminant norm bound**:
   $(\mathfrak{p}_1 \cdots \mathfrak{p}_g)^{e - 1} \mid D_{M/T}$ and
   $p^{[M : K] / 2} \le N_{T/\mathbb{Q}}(D_{M/T})$.
3. **Widmer invariant growth and Property (N) for $K^{(d)}_{ab}$ and $K^{(2)}$**:
   $\gamma(M / K) \ge p_M^{1 / (2 e [K : \mathbb{Q}])}$, $\liminf \gamma(M / K) = \infty$,
   `Field.HasPropertyN` for $K^{(d)}_{ab}$ and $K^{(2)}$, `Field.BombieriZannierQuestionFor K 2`,
   and `Field.BombieriZannierQuestion 2`.

Remark 1 (`NforAb_rev.tex`, L709–719), Corollary `\label{cor: BoZa}`, the Checcoli–Dill
bounded-exponent abelian Galois criterion, and the joint witness $K = \mathbb{Q}(\sqrt{2})$,
$d = 3$ are formalized in `Papers.«arxiv-2310.11337».BombieriZannierCorollaries`.

## Main declarations

* `Papers.«arxiv-2310.11337».commonInertiaFixedField`,
  `Papers.«arxiv-2310.11337».prod_primesOver_pow_sub_one_dvd_relDiscr_commonInertiaFixedField`,
  `Papers.«arxiv-2310.11337».rpow_half_finrank_le_absNorm_relDiscr_commonInertiaFixedField`,
  `Papers.«arxiv-2310.11337».widmerDiscrInvariant_ge_of_unramified_ramifiedPrime`,
  `Papers.«arxiv-2310.11337».widmerDiscrInvariant_ge_largestRamifiedPrime`,
  `Papers.«arxiv-2310.11337».tendsto_widmerDiscrInvariant_boundedAbelianCompositum`,
  `Papers.«arxiv-2310.11337».liminf_widmerDiscrInvariant_boundedAbelianCompositum_eq_top`,
  `Papers.«arxiv-2310.11337».hasPropertyN_boundedAbelianCompositum`,
  `Papers.«arxiv-2310.11337».hasPropertyN_boundedDegreeCompositum_two`,
  `Papers.«arxiv-2310.11337».bombieriZannierQuestionFor_two`,
  `Papers.«arxiv-2310.11337».bombieriZannierQuestion_two`.

## Source correspondence

* `NforAb_rev.tex` (`arXiv:2310.11337v1`): Section 1
  (`\label{thm: 1}`, L399–402) and Section 3 (L689–707).
-/

public section

open Filter IntermediateField IsDedekindDomain Module NumberField
open scoped NumberField

namespace Papers.arxiv_2310_11337

/-! ### Common Inertia Fixed Field and Widmer's Proof of Theorem `\ref{thm: 1}` -/

section WidmerProofOfBombieriZannier

/-- Supremum of inertia subgroups in `Gal(M/K)` of prime ideals of `𝓞 M` over `𝔭` (L702). -/
def commonInertiaSubgroup {K : Type*} [Field K] (M : Type*) [Field M] [Algebra K M]
    (𝔭 : HeightOneSpectrum (𝓞 K)) : Subgroup Gal(M/K) :=
  ⨆ P : 𝔭.asIdeal.primesOver (𝓞 M), (P : Ideal (𝓞 M)).inertia Gal(M/K)

/-- Unfolding lemma for `commonInertiaSubgroup`. -/
theorem commonInertiaSubgroup_def {K : Type*} [Field K] (M : Type*) [Field M] [Algebra K M]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    commonInertiaSubgroup M 𝔭 =
      ⨆ P : 𝔭.asIdeal.primesOver (𝓞 M), (P : Ideal (𝓞 M)).inertia Gal(M/K) := by
  rw [commonInertiaSubgroup]

/-- Common inertia fixed field `T` (`NforAb_rev.tex`, L697, L702) in `M / K` attached to `𝔭`. -/
noncomputable def commonInertiaFixedField {K : Type*} [Field K] (M : Type*) [Field M] [Algebra K M]
    (𝔭 : HeightOneSpectrum (𝓞 K)) : IntermediateField K M :=
  IntermediateField.fixedField (commonInertiaSubgroup M 𝔭)

/-- Unfolding lemma for `commonInertiaFixedField`. -/
theorem commonInertiaFixedField_def {K : Type*} [Field K] (M : Type*) [Field M] [Algebra K M]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    commonInertiaFixedField M 𝔭 = IntermediateField.fixedField (commonInertiaSubgroup M 𝔭) := by
  rw [commonInertiaFixedField]

/-- Every prime ideal `P` of `𝓞 M` over `𝔭` has inertia subgroup `commonInertiaSubgroup M 𝔭`. -/
theorem inertia_eq_commonInertiaSubgroup
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] (𝔭 : HeightOneSpectrum (𝓞 K))
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal] :
    P.inertia Gal(M/K) = commonInertiaSubgroup M 𝔭 := by
  rw [commonInertiaSubgroup_def]
  refine le_antisymm (le_iSup (fun Q : 𝔭.asIdeal.primesOver (𝓞 M) ↦
      (Q : Ideal (𝓞 M)).inertia Gal(M/K)) ⟨P, ‹_›, ‹_›⟩) (iSup_le fun Q ↦ ?_)
  have := Q.2.1; have := Q.2.2
  exact (Ideal.inertia_eq_of_liesOver 𝔭.asIdeal (Q : Ideal (𝓞 M)) P Gal(M/K)).le

/-- All inertia fixed fields `T_i` over `𝔭` coincide with `commonInertiaFixedField M 𝔭` (L702). -/
theorem fixedField_inertia_eq_commonInertiaFixedField
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] (𝔭 : HeightOneSpectrum (𝓞 K))
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal] :
    IntermediateField.fixedField (P.inertia Gal(M/K)) = commonInertiaFixedField M 𝔭 := by
  rw [commonInertiaFixedField_def, inertia_eq_commonInertiaSubgroup 𝔭 P]

/-- `[M : T] = e`, where `T = commonInertiaFixedField M 𝔭` (`NforAb_rev.tex`, L700). -/
theorem finrank_commonInertiaFixedField_top
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Module.finrank (commonInertiaFixedField M 𝔭) M = 𝔭.asIdeal.ramificationIdxIn (𝓞 M) := by
  obtain ⟨B, hB⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 M) 𝔭
  have : B.asIdeal.LiesOver 𝔭.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hB.symm⟩
  rw [commonInertiaFixedField_def, ← inertia_eq_commonInertiaSubgroup 𝔭 B.asIdeal,
    IntermediateField.finrank_fixedField_eq_card,
    Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(M/K) B.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭.asIdeal B.asIdeal Gal(M/K)]

/-- `𝔭` has ramification index `1` in `T = commonInertiaFixedField M 𝔭` and does not belong to
`ramifiedSupport K T` (`NforAb_rev.tex`, L698). -/
theorem ramificationIdxIn_commonInertiaFixedField
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    let T := commonInertiaFixedField M 𝔭
    let _ : NumberField T := NumberField.of_module_finite K T
    𝔭.asIdeal.ramificationIdxIn (𝓞 T) = 1 ∧ 𝔭 ∉ TauCeti.NumberField.ramifiedSupport K T := by
  dsimp only
  let T := commonInertiaFixedField M 𝔭
  let _ : NumberField T := NumberField.of_module_finite K T
  have : IsAbelianGalois K T := IsAbelianGalois.of_algHom T.val
  obtain ⟨B, hB⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 M) 𝔭
  have hBM : B.asIdeal.LiesOver 𝔭.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hB.symm⟩
  have : (B.asIdeal.under (𝓞 T)).LiesOver 𝔭.asIdeal := ⟨by
    simp only [Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 T) (𝓞 M)]
    exact hBM.over⟩
  have he1 : 𝔭.asIdeal.ramificationIdxIn (𝓞 T) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭.asIdeal (B.asIdeal.under (𝓞 T)) Gal(T/K)]
    change (B.asIdeal.under (𝓞 ↥(fixedField (commonInertiaSubgroup M 𝔭)))).ramificationIdx (𝓞 K) = 1
    rw [Ideal.ramificationIdx_under_fixedField_eq_one_iff,
      inertia_eq_commonInertiaSubgroup 𝔭 B.asIdeal]
  refine ⟨he1, fun hmem ↦ ?_⟩
  obtain ⟨⟨Q, hQ_pr, hQ_lies⟩, hQ_gt⟩ := TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mp hmem
  have := hQ_pr; have := hQ_lies
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭.asIdeal Q Gal(T/K)] at he1
  dsimp only at hQ_gt; omega

/-- Ramification and residue-degree invariants along `K ⊆ T ⊆ M` (`NforAb_rev.tex`, L698–701):
`e(𝔭_T / 𝔭) = 1`, `e(P / 𝔭_T) = e`, `f(P / 𝔭_T) = 1`, `f(P / 𝔭) = f(𝔭_T / 𝔭)`, and `𝔭` is
unramified in `T`. -/
theorem unramified_and_totallyRamified_commonInertiaFixedField
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] (𝔭 : HeightOneSpectrum (𝓞 K))
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal] :
    let T := commonInertiaFixedField M 𝔭
    let _ : NumberField T := NumberField.of_module_finite K T
    (P.under (𝓞 T)).ramificationIdx (𝓞 K) = 1 ∧
      P.ramificationIdx (𝓞 T) = 𝔭.asIdeal.ramificationIdxIn (𝓞 M) ∧
      P.inertiaDeg (𝓞 T) = 1 ∧
      P.inertiaDeg (𝓞 K) = (P.under (𝓞 T)).inertiaDeg (𝓞 K) ∧
      𝔭 ∉ TauCeti.NumberField.ramifiedSupport K T := by
  let T := commonInertiaFixedField M 𝔭
  let _ : NumberField T := NumberField.of_module_finite K T
  have he_under : (P.under (𝓞 T)).ramificationIdx (𝓞 K) = 1 := by
    change (P.under (𝓞 ↥(fixedField (commonInertiaSubgroup M 𝔭)))).ramificationIdx (𝓞 K) = 1
    rw [Ideal.ramificationIdx_under_fixedField_eq_one_iff, inertia_eq_commonInertiaSubgroup 𝔭 P]
  have hP_e := (Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭.asIdeal P Gal(M/K)).symm
  have : P.LiesOver (P.under (𝓞 T)) := ⟨rfl⟩
  have : (P.under (𝓞 T)).LiesOver 𝔭.asIdeal := ⟨by
    simp only [Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 T) (𝓞 M)]
    exact ‹P.LiesOver 𝔭.asIdeal›.over⟩
  have he_top : P.ramificationIdx (𝓞 T) = 𝔭.asIdeal.ramificationIdxIn (𝓞 M) := by
    have ht := Ideal.ramificationIdx_tower (P.under (𝓞 T)) P (R := 𝓞 K)
    rw [hP_e, he_under, one_mul] at ht; exact ht.symm
  have hf_top : P.inertiaDeg (𝓞 T) = 1 := by
    have hmul := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (p := P.under (𝓞 T)) (B := 𝓞 M) (G := Gal(M/T))
    rw [IsGalois.card_aut_eq_finrank, finrank_commonInertiaFixedField_top 𝔭,
      Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 T)) P Gal(M/T), he_top,
      Ideal.inertiaDegIn_eq_inertiaDeg (P.under (𝓞 T)) P Gal(M/T)] at hmul
    have he_pos : 0 < 𝔭.asIdeal.ramificationIdxIn (𝓞 M) :=
      Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (G := Gal(M/K)))
    exact (_root_.mul_eq_one.mp (Nat.mul_right_cancel he_pos (by linarith [hmul] :
      ((P.under (𝓞 T)).primesOver (𝓞 M)).ncard * P.inertiaDeg (𝓞 T) *
        𝔭.asIdeal.ramificationIdxIn (𝓞 M) = 1 * 𝔭.asIdeal.ramificationIdxIn (𝓞 M)))).2
  have hf_eq : P.inertiaDeg (𝓞 K) = (P.under (𝓞 T)).inertiaDeg (𝓞 K) := by
    simpa [hf_top] using Ideal.inertiaDeg_tower (R := 𝓞 K) (S := 𝓞 T) (q := P.under (𝓞 T)) (r := P)
  exact ⟨he_under, he_top, hf_top, hf_eq, (ramificationIdxIn_commonInertiaFixedField 𝔭).2⟩

/-- **Dedekind different divisibility (`NforAb_rev.tex`, L701, L703)**:
`(𝔭_1 ⋯ 𝔭_g)^{e - 1} ∣ D_{M / T}` over `T = commonInertiaFixedField M 𝔭`. -/
theorem prod_primesOver_pow_sub_one_dvd_relDiscr_commonInertiaFixedField
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    let T := commonInertiaFixedField M 𝔭
    let _ : NumberField T := NumberField.of_module_finite K T
    (∏ 𝔮 ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 T), 𝔮) ^
      (𝔭.asIdeal.ramificationIdxIn (𝓞 M) - 1) ∣ TauCeti.relDiscr (𝓞 T) (𝓞 M) := by
  dsimp only
  let T := commonInertiaFixedField M 𝔭
  let _ : NumberField T := NumberField.of_module_finite K T
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime (fun 𝔮₁ h₁ 𝔮₂ h₂ hne ↦ ?_) (fun 𝔮 h𝔮 ↦ ?_)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot] at h₁ h₂
    exact (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne
      (h₁.1.isMaximal (Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot h₁))
      (h₂.1.isMaximal (Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot h₂)) hne)).pow
  · rw [IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot] at h𝔮
    have h𝔮_pr := h𝔮.1; have h𝔮_lies := h𝔮.2
    have h𝔮_ne := Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot h𝔮
    have : 𝔮.IsMaximal := h𝔮_pr.isMaximal h𝔮_ne
    obtain ⟨B, hB⟩ := HeightOneSpectrum.under_surjective (𝓞 T) (𝓞 M) ⟨𝔮, h𝔮_pr, h𝔮_ne⟩
    have : B.asIdeal.LiesOver 𝔮 := ⟨(congrArg HeightOneSpectrum.asIdeal hB).symm⟩
    have : B.asIdeal.LiesOver 𝔭.asIdeal := Ideal.LiesOver.trans B.asIdeal 𝔮 𝔭.asIdeal
    have hprops := unramified_and_totallyRamified_commonInertiaFixedField 𝔭 B.asIdeal
    have hdvd_map : B.asIdeal ^ 𝔭.asIdeal.ramificationIdxIn (𝓞 M) ∣
        𝔮.map (algebraMap (𝓞 T) (𝓞 M)) := by
      rw [Ideal.dvd_iff_le, ← hprops.2.1,
        ← Ideal.ramificationIdx'_eq_ramificationIdx 𝔮 B.asIdeal h𝔮_ne]
      exact Ideal.le_pow_ramificationIdx'
    have hdvd_norm := map_dvd (Ideal.relNorm (𝓞 T)) (pow_sub_one_dvd_differentIdeal_aux
      (A := 𝓞 T) (K := T) (L := M) (B := 𝓞 M) (p := 𝔮) B.asIdeal
      h𝔮_ne hdvd_map)
    have : B.asIdeal.IsMaximal := B.isPrime.isMaximal B.ne_bot
    rwa [← TauCeti.relDiscr_def, map_pow, Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 T) (S := 𝓞 M)
      (p := 𝔮) (P := B.asIdeal), hprops.2.2.1, pow_one] at hdvd_norm

/-- **Discriminant norm lower bound (`NforAb_rev.tex`, L703)**: if `𝔭` lies over `p` and ramifies
in `M / K`, then `p ^ ([M : K] / 2) ≤ N_{T/ℚ}(D_{M/T})` in `ℝ`. -/
theorem rpow_half_finrank_le_absNorm_relDiscr_commonInertiaFixedField
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] {p : ℕ} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭_p : 𝔭 ∈ primesOverNat K p) (h𝔭_ram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport K M) :
    let T := commonInertiaFixedField M 𝔭
    let _ : NumberField T := NumberField.of_module_finite K T
    (p : ℝ) ^ ((Module.finrank K M : ℝ) / 2) ≤
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 T) (𝓞 M)) : ℝ) := by
  dsimp only
  let T := commonInertiaFixedField M 𝔭
  let _ : NumberField T := NumberField.of_module_finite K T
  let e := 𝔭.asIdeal.ramificationIdxIn (𝓞 M)
  have hp : p.Prime := by
    by_contra hnp
    exact Finset.notMem_empty 𝔭 (primesOverNat_eq_empty_of_not_prime (F := K) hnp ▸ h𝔭_p)
  obtain ⟨⟨P₀, hP₀_pr, hP₀_lies⟩, hP₀_gt⟩ :=
    TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mp h𝔭_ram
  have he2 : 2 ≤ e := by
    have := Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭.asIdeal P₀ Gal(M/K)
    dsimp only at hP₀_gt; omega
  have : IsAbelianGalois K T := IsAbelianGalois.of_algHom T.val
  let S_T := IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 T)
  have hrelNorm_prod : Ideal.relNorm (𝓞 K) (∏ 𝔮 ∈ S_T, 𝔮) = 𝔭.asIdeal ^ Module.finrank K T := by
    have hcongr : ∀ 𝔮 ∈ S_T,
        Ideal.relNorm (𝓞 K) 𝔮 = 𝔭.asIdeal ^ 𝔭.asIdeal.inertiaDegIn (𝓞 T) := fun 𝔮 h𝔮 ↦ by
      rw [IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot] at h𝔮
      have h𝔮_pr := h𝔮.1; have h𝔮_lies := h𝔮.2
      have : 𝔮.IsMaximal := h𝔮_pr.isMaximal (Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot h𝔮)
      have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
      rw [Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 K) (S := 𝓞 T) (p := 𝔭.asIdeal) (P := 𝔮),
        ← Ideal.inertiaDegIn_eq_inertiaDeg 𝔭.asIdeal 𝔮 Gal(T/K)]
    rw [map_prod, Finset.prod_congr rfl hcongr, Finset.prod_const, ← pow_mul]; congr 1
    have hcard_eq : S_T.card = (𝔭.asIdeal.primesOver (𝓞 T)).ncard := by
      rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset 𝔭.ne_bot]
    have hgal := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (p := 𝔭.asIdeal) (B := 𝓞 T) (G := Gal(T/K))
    rw [(ramificationIdxIn_commonInertiaFixedField (M := M) 𝔭).1, one_mul,
      IsGalois.card_aut_eq_finrank, ← hcard_eq] at hgal
    linarith [hgal]
  have hdvd_nat := map_dvd Ideal.absNorm
    (prod_primesOver_pow_sub_one_dvd_relDiscr_commonInertiaFixedField (M := M) 𝔭)
  rw [map_pow, ← Ideal.absNorm_relNorm (R := 𝓞 K), hrelNorm_prod, map_pow, ← pow_mul] at hdvd_nat
  have hp_le_abs : p ≤ Ideal.absNorm 𝔭.asIdeal :=
    (absNorm_eq_pow_inertiaDegNat h𝔭_p).symm ▸ Nat.le_self_pow (inertiaDegNat_pos h𝔭_p).ne' p
  have hdiscr_pos : 0 < Ideal.absNorm (TauCeti.relDiscr (𝓞 T) (𝓞 M)) :=
    Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr TauCeti.relDiscr_ne_bot)
  have hnat_le := (Nat.pow_le_pow_left hp_le_abs _).trans (Nat.le_of_dvd hdiscr_pos hdvd_nat)
  have hexp_le : (Module.finrank K M : ℝ) / 2 ≤ ((Module.finrank K T * (e - 1) : ℕ) : ℝ) := by
    have hKM : Module.finrank K M = Module.finrank K T * e := by
      rw [← Module.finrank_mul_finrank K T M, finrank_commonInertiaFixedField_top 𝔭]
    have he_real : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he2
    have hKT_nonneg : (0 : ℝ) ≤ (Module.finrank K T : ℝ) := Nat.cast_nonneg _
    rw [hKM, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_one]; nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hexp_le).trans
    (by rw [Real.rpow_natCast]; exact_mod_cast hnat_le)

/-- Relative-discriminant lower bound on `widmerDiscrInvariant M` associated with an
intermediate field `T` of `M / K` (`NforAb_rev.tex`, L705). -/
theorem widmerDiscrInvariant_ge_of_subfield
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (M : IntermediateField K Ω) [FiniteDimensional K M] (T : IntermediateField K M) :
    let _ : NumberField M := NumberField.of_module_finite K M
    let _ : NumberField T := NumberField.of_module_finite K T
    (Ideal.absNorm (TauCeti.relDiscr (𝓞 T) (𝓞 M)) : ℝ) ^
        ((1 : ℝ) / ((Module.finrank ℚ M : ℝ) * (Module.finrank T M : ℝ))) ≤
      widmerDiscrInvariant M := by
  dsimp only
  let _ : NumberField M := NumberField.of_module_finite K M
  let _ : NumberField T := NumberField.of_module_finite K T
  let F : IntermediateField K Ω := T.map M.val
  let eF : T ≃ₐ[K] F := T.equivMap M.val
  have : FiniteDimensional K F := eF.toLinearEquiv.finiteDimensional
  let _ : NumberField F := NumberField.of_module_finite K F
  let _ : NumberField ↥(M ⊔ F) := NumberField.of_module_finite K ↥(M ⊔ F)
  let E := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
  let eMF_E : ↥(M ⊔ F) ≃+* ↥E :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let _ : NumberField ↥E := NumberField.of_ringEquiv ↥(M ⊔ F) ↥E eMF_E
  have hFM : F ≤ M := by rintro _ ⟨y, -, rfl⟩; exact y.2
  let eM_MF : M ≃ₐ[K] ↥(M ⊔ F) := (IntermediateField.equivOfEq (sup_eq_left.mpr hFM)).symm
  let eM_E : M ≃+* ↥E := eM_MF.toRingEquiv.trans eMF_E
  have hfin_MF : Module.finrank ℚ ↥(M ⊔ F) = Module.finrank ℚ M :=
    (eM_MF.restrictScalars ℚ).toLinearEquiv.symm.finrank_eq
  have hfin_FT : Module.finrank ℚ F = Module.finrank ℚ T :=
    (eF.restrictScalars ℚ).toLinearEquiv.symm.finrank_eq
  have hfin_EM : Module.finrank ℚ ↥E = Module.finrank ℚ M :=
    ({ toFun := eM_E, invFun := eM_E.symm, left_inv := eM_E.left_inv, right_inv := eM_E.right_inv,
       map_add' := eM_E.map_add', map_smul' := fun _ _ ↦ Subtype.ext rfl } :
      M ≃ₗ[ℚ] ↥E).symm.finrank_eq
  have hfin_FE : Module.finrank F ↥E = Module.finrank T M := by
    let _ : IsScalarTower ℚ F ↥E := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    let _ : Module.Free F ↥E := Module.Free.of_divisionRing F ↥E
    have h1 := Module.finrank_mul_finrank ℚ F ↥E
    rw [hfin_FT, hfin_EM, ← Module.finrank_mul_finrank ℚ T M] at h1
    exact Nat.mul_left_cancel (Module.finrank_pos (R := ℚ) (M := T)) h1
  have hnorm_eq : Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 ↥E)) =
      Ideal.absNorm (TauCeti.relDiscr (𝓞 T) (𝓞 M)) := by
    have ht1 := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr T M
    have ht2 := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F ↥E
    rw [← NumberField.discr_eq_discr_of_ringEquiv T eF.toRingEquiv,
      ← NumberField.discr_eq_discr_of_ringEquiv M eM_E, hfin_FE, ht1] at ht2
    exact (Nat.mul_left_cancel (pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero T)) _)
      ht2).symm
  have hle := widmerDiscrTerm_le_widmerDiscrInvariant M F
  rwa [widmerDiscrTerm_eq, hnorm_eq, hfin_MF, hfin_FE] at hle

/-- Every rational prime `p ∈ NumberField.ramifiedPrimes M` not dividing `NumberField.discr K` lies
below a prime ideal `𝔭 ∈ primesOverNat K p` in `ramifiedSupport K M`. -/
theorem exists_ramifiedSupport_of_ramifiedPrime_of_not_dvd_discr
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {p : ℕ} (hpM : p ∈ NumberField.ramifiedPrimes M) (hpK : ¬ (p : ℤ) ∣ NumberField.discr K) :
    ∃ 𝔭 ∈ primesOverNat K p, 𝔭 ∈ TauCeti.NumberField.ramifiedSupport K M := by
  have hp : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hpM
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_M : p ∣ (NumberField.discr M).natAbs :=
    Int.natCast_dvd.mp ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mp hpM)
  rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K M, hp.dvd_mul] at hp_dvd_M
  have hp_rel : p ^ 1 ∣ Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 M)) := by
    simpa using hp_dvd_M.resolve_left (mt hp.dvd_of_dvd_pow fun h ↦ hpK (Int.natCast_dvd.mpr h))
  let I := TauCeti.relDiscr (𝓞 K) (𝓞 M)
  have hI_ne : I ≠ ⊥ := TauCeti.relDiscr_ne_bot
  rw [multiplicity_dvd_iff_le (Ideal.absNorm_eq_zero_iff.not.mpr hI_ne), ← Nat.padicValNat_def,
    padicValNat_absNorm_eq_sum_inertiaDegNat p hI_ne] at hp_rel
  by_contra hall; push Not at hall
  have hsum0 : ∑ v ∈ primesOverNat K p,
      (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal * inertiaDegNat K p v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [Multiset.count_eq_zero.mpr fun hm ↦ TauCeti.NumberField.mem_ramifiedSupport.not.mp
        (hall v hv) (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm), zero_mul]
  omega

/-- **Widmer's invariant bound (`NforAb_rev.tex`, L705–706)**: if `p` ramifies in `M / K` and
`p ∤ discr K`, choosing `F = T` gives `γ(M / K) ≥ p^{1 / (2 e [K : ℚ])}`. -/
theorem widmerDiscrInvariant_ge_of_unramified_ramifiedPrime
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (M : IntermediateField K Ω) [FiniteDimensional K M] [IsAbelianGalois K M]
    {p : ℕ} (hpM : let _ : NumberField M := NumberField.of_module_finite K M;
      p ∈ NumberField.ramifiedPrimes M)
    (hpK : ¬ (p : ℤ) ∣ NumberField.discr K) :
    let _ : NumberField M := NumberField.of_module_finite K M
    ∃ 𝔭 ∈ primesOverNat K p, 𝔭 ∈ TauCeti.NumberField.ramifiedSupport K M ∧
      (p : ℝ) ^ ((1 : ℝ) / (2 * (𝔭.asIdeal.ramificationIdxIn (𝓞 M) : ℝ) *
        (Module.finrank ℚ K : ℝ))) ≤ widmerDiscrInvariant M := by
  dsimp only
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨𝔭, h𝔭_p, h𝔭_ram⟩ := exists_ramifiedSupport_of_ramifiedPrime_of_not_dvd_discr hpM hpK
  refine ⟨𝔭, h𝔭_p, h𝔭_ram, ?_⟩
  let T := commonInertiaFixedField M 𝔭
  let _ : NumberField T := NumberField.of_module_finite K T
  have hga_ge := widmerDiscrInvariant_ge_of_subfield M T
  rw [finrank_commonInertiaFixedField_top 𝔭] at hga_ge
  have hrpow := Real.rpow_le_rpow (by positivity)
    (rpow_half_finrank_le_absNorm_relDiscr_commonInertiaFixedField (M := M) h𝔭_p h𝔭_ram)
    (by positivity : 0 ≤ (1 : ℝ) / ((Module.finrank ℚ M : ℝ) *
      (𝔭.asIdeal.ramificationIdxIn (𝓞 M) : ℝ)))
  rw [← Real.rpow_mul (Nat.cast_nonneg p)] at hrpow
  refine le_trans (le_of_eq (congrArg _ ?_)) (hrpow.trans hga_ge)
  have hQK_ne : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hKM_ne : (Module.finrank K M : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := M)).ne'
  have he_ne : (𝔭.asIdeal.ramificationIdxIn (𝓞 M) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.ramificationIdxIn_ne_zero (G := Gal(M/K)))
  rw [← Module.finrank_mul_finrank ℚ K M, Nat.cast_mul]
  field_simp [hQK_ne, hKM_ne, he_ne]

/-- When `largestRamifiedPrime M > |discr K| + d` for `M ≤ boundedAbelianCompositum K Ω d`,
`largestRamifiedPrime M` is a ramified prime of `M` not dividing `discr K` whose primes above it in
`K` have ramification index at most `d!` in `M` (`NforAb_rev.tex`, L691–696). -/
theorem largestRamifiedPrime_gt_properties
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {d : ℕ} {M : IntermediateField K Ω} [FiniteDimensional K M]
    (hM : M ≤ boundedAbelianCompositum K Ω d)
    (hp_gt : let _ : NumberField M := NumberField.of_module_finite K M;
      (NumberField.discr K).natAbs + d < largestRamifiedPrime M) :
    let _ : NumberField M := NumberField.of_module_finite K M
    largestRamifiedPrime M ∈ NumberField.ramifiedPrimes M ∧
      (largestRamifiedPrime M).Prime ∧
      ¬ ((largestRamifiedPrime M : ℤ) ∣ NumberField.discr K) ∧
      ∀ 𝔭 ∈ primesOverNat K (largestRamifiedPrime M),
        𝔭.asIdeal.ramificationIdxIn (𝓞 M) ≤ d.factorial := by
  dsimp only
  let _ : NumberField M := NumberField.of_module_finite K M
  have : IsAbelianGalois K M := isAbelianGalois_of_le_boundedAbelianCompositum hM
  let p := largestRamifiedPrime M
  have hDK_pos : 0 < (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hp_mem : p ∈ NumberField.ramifiedPrimes M := by
    have hne : ((NumberField.finite_ramifiedPrimes (K := M)).toFinset).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : p = 0 := by simp [p, largestRamifiedPrime_def, hempty]
      omega
    obtain ⟨q, hq_mem, hq_eq⟩ :=
      Finset.exists_mem_eq_sup ((NumberField.finite_ramifiedPrimes (K := M)).toFinset) hne id
    have hpq : p = q := by simpa [p, largestRamifiedPrime_def] using hq_eq
    exact hpq ▸ (NumberField.finite_ramifiedPrimes (K := M)).mem_toFinset.mp hq_mem
  have hp : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hp_mem
  refine ⟨hp_mem, hp, fun hdvd ↦ by
    have := Nat.le_of_dvd hDK_pos (Int.natCast_dvd.mp hdvd); omega, fun 𝔭 h𝔭_p ↦ ?_⟩
  obtain ⟨B, hB⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 M) 𝔭
  have : B.asIdeal.LiesOver 𝔭.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hB.symm⟩
  have : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp h𝔭_p
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭.asIdeal B.asIdeal Gal(M/K)]
  exact Nat.le_of_dvd (Nat.factorial_pos d) (lem_basic_part_two hM hp (by omega) B
    (Ideal.LiesOver.trans B.asIdeal 𝔭.asIdeal (Ideal.span {(p : ℤ)})))

/-- **Widmer's invariant bound in terms of `largestRamifiedPrime M` (`NforAb_rev.tex`, L691,
L706)**: when `largestRamifiedPrime M > |D_{K/ℚ}| + d`, `γ(M / K) ≥ p_M ^ (1 / (2 d! [K : ℚ]))`. -/
theorem widmerDiscrInvariant_ge_largestRamifiedPrime
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] [Normal K Ω]
    {d : ℕ} {M : IntermediateField K Ω} [FiniteDimensional K M]
    (hM : M ≤ boundedAbelianCompositum K Ω d)
    (hp_gt : let _ : NumberField M := NumberField.of_module_finite K M;
      (NumberField.discr K).natAbs + d < largestRamifiedPrime M) :
    let _ : NumberField M := NumberField.of_module_finite K M
    (largestRamifiedPrime M : ℝ) ^
        ((1 : ℝ) / (2 * (d.factorial : ℝ) * (Module.finrank ℚ K : ℝ))) ≤
      widmerDiscrInvariant M := by
  dsimp only
  let _ : NumberField M := NumberField.of_module_finite K M
  have : IsAbelianGalois K M := isAbelianGalois_of_le_boundedAbelianCompositum hM
  obtain ⟨hp_mem, hp, hp_ndvd, he_fac⟩ := largestRamifiedPrime_gt_properties hM hp_gt
  obtain ⟨𝔭, h𝔭_p, _, hga⟩ := widmerDiscrInvariant_ge_of_unramified_ramifiedPrime M hp_mem hp_ndvd
  have : 0 < 𝔭.asIdeal.ramificationIdxIn (𝓞 M) :=
    Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (G := Gal(M/K)))
  have := Module.finrank_pos (R := ℚ) (M := K)
  have hexp_le : (1 : ℝ) / (2 * (d.factorial : ℝ) * (Module.finrank ℚ K : ℝ)) ≤
      (1 : ℝ) / (2 * (𝔭.asIdeal.ramificationIdxIn (𝓞 M) : ℝ) * (Module.finrank ℚ K : ℝ)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (𝔭.asIdeal.ramificationIdxIn (𝓞 M) : ℝ) ≤ (d.factorial : ℝ) :=
      by exact_mod_cast he_fac 𝔭 h𝔭_p
    gcongr
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hexp_le).trans hga

/-- **Divergence of Widmer's invariant along `K^{(d)}_{ab}` (`NforAb_rev.tex`, L706)**. -/
theorem tendsto_widmerDiscrInvariant_boundedAbelianCompositum
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] [Normal K Ω]
    (d : ℕ) :
    Tendsto (fun M : {M : IntermediateField K Ω //
        FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K Ω d} ↦
      let _ := M.2.1; widmerDiscrInvariant M.1) Filter.cofinite Filter.atTop := by
  let pFun : {M : IntermediateField K Ω //
      FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K Ω d} → ℕ := fun M ↦
    have : NumberField M.1 := have := M.2.1; NumberField.of_module_finite K M.1
    largestRamifiedPrime M.1
  have hp_tend : Tendsto pFun Filter.cofinite Filter.atTop :=
    tendsto_largestRamifiedPrime_cofinite_atTop d
  have hc : (0 : ℝ) < (1 : ℝ) / (2 * (d.factorial : ℝ) * (Module.finrank ℚ K : ℝ)) := by
    have := Nat.factorial_pos d; have := Module.finrank_pos (R := ℚ) (M := K); positivity
  refine Filter.tendsto_atTop_mono' Filter.cofinite ?_
    ((tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop.comp hp_tend))
  filter_upwards [hp_tend.eventually_gt_atTop ((NumberField.discr K).natAbs + d)] with M hM
  let _ : FiniteDimensional K M.1 := M.2.1
  exact widmerDiscrInvariant_ge_largestRamifiedPrime M.2.2 hM

/-- **`liminf = ∞` form of Widmer's invariant on `K^{(d)}_{ab}` (`NforAb_rev.tex`, L525, L706)**. -/
theorem liminf_widmerDiscrInvariant_boundedAbelianCompositum_eq_top
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω] {d : ℕ} (hd : 2 ≤ d) :
    Filter.liminf (fun M : {M : IntermediateField K Ω //
        FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K Ω d} ↦
      (let _ := M.2.1; (widmerDiscrInvariant M.1 : EReal))) Filter.cofinite = ⊤ := by
  have : Algebra.IsAlgebraic K Ω :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral.tower_top.isAlgebraic⟩
  have : Normal K Ω := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  have : (Filter.cofinite (α := {M : IntermediateField K Ω //
      FiniteDimensional K M ∧ M ≤ boundedAbelianCompositum K Ω d})).NeBot :=
    (cofinite_neBot_subfields_iff_not_finiteDimensional (boundedAbelianCompositum K Ω d)).mpr
      (not_finiteDimensional_boundedAbelianCompositum (K := K) (Ω := Ω) hd).1
  have htend := tendsto_widmerDiscrInvariant_boundedAbelianCompositum (K := K) (Ω := Ω) d
  refine top_unique ((Filter.le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr ?_)
  intro b hb; cases b with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
  | top => exact absurd hb (not_lt_of_ge le_top)
  | coe r => filter_upwards [htend.eventually_ge_atTop r] with M hM; exact EReal.coe_le_coe hM

/-- **Bombieri–Zannier Theorem 1 (`\label{thm: 1}`, `NforAb_rev.tex`, L399–401, L689–707)**:
for any number field `K` and `d : ℕ`, `K^{(d)}_{ab}` satisfies Property (N). -/
theorem hasPropertyN_boundedAbelianCompositum
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] (d : ℕ) :
    Field.HasPropertyN (boundedAbelianCompositum K Ω d : Set Ω) := by
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hAC : Field.HasPropertyN
      (boundedAbelianCompositum K (AlgebraicClosure K) d : Set (AlgebraicClosure K)) :=
    hasPropertyN_of_tendsto_widmerDiscrInvariant
      (boundedAbelianCompositum K (AlgebraicClosure K) d)
      (tendsto_widmerDiscrInvariant_boundedAbelianCompositum d)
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

/-- **Quadratic case of Bombieri–Zannier (`\label{thm: 1}`, `NforAb_rev.tex`, L401)**. -/
theorem hasPropertyN_boundedDegreeCompositum_two
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] :
    Field.HasPropertyN (boundedDegreeCompositum K Ω 2 : Set Ω) := by
  rw [boundedDegreeCompositum_two_eq_boundedAbelianCompositum_two]
  exact hasPropertyN_boundedAbelianCompositum 2

/-- **Affirmative answer to Bombieri–Zannier's Question for `d = 2` over any number field `K`**. -/
theorem bombieriZannierQuestionFor_two (K : Type*) [Field K] [NumberField K] :
    Field.BombieriZannierQuestionFor K 2 := by
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  rw [Field.bombieriZannierQuestionFor_def]; exact hasPropertyN_boundedDegreeCompositum_two

/-- **Affirmative answer to Bombieri–Zannier's Question (`\label{quest: 1}`) at `d = 2`**. -/
theorem bombieriZannierQuestion_two : Field.BombieriZannierQuestion 2 := by
  rw [Field.bombieriZannierQuestion_def]; exact bombieriZannierQuestionFor_two ℚ

end WidmerProofOfBombieriZannier

end Papers.arxiv_2310_11337
