module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Athaide, Emma Cardwell, Christina
   Thompson, "Class Number Formulas for Certain Biquadratic Fields", arXiv:2309.04066,
   https://arxiv.org/abs/2309.04066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

import TauCeti.Algebra.Squarefree
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Standing Algebraic Setup and Ring of Integers of the Real Quadratic Base

Formalization of the standing algebraic setup and integral basis $\mathcal{O}_F = \mathbb{Z}
[\theta_F]$ in Section 2.1 of Elizabeth Athaide, Emma Cardwell, and Christina Thompson,
*Class Number Formulas for Certain Biquadratic Fields* (arXiv:2309.04066v1).

## Main declarations

- `not_isSquare_ratCast`, `minpoly_gen_eq`, `finrank_rat_F_eq_two`, `isTotallyReal_F`,
  `discr_F_eq`, `finrank_F_K_eq_two`, `finrank_rat_K_eq_four`, `isTotallyComplex_K`,
  `isAbelianGalois_F_K`, `adjoin_pair_eq_top`, `isGalois_rat_K`, `aut_exponent_dvd_two_K`,
  `torsionOrder_K_eq_two`: degree, reality/complexity, Galois, and torsion invariants of $(F, K)$.
- `yK_notMem_range`, `minpoly_F_yK`, `norm_F_yK_eq`, `conjKF`, `conjKF_yK`, `conjKF_ne_one`,
  `conjKF_involutive`, `star_embedding_eq_embedding_conjKF`, `conjKF_eq_self_iff_mem_range`,
  `ringOfIntegersConjKF`, `coe_ringOfIntegersConjKF`: relative quadratic conjugation of $K / F$.
- `thetaF`, `thetaF_def`, `thetaF_eq_halfGen`, `thetaF_eq_gen`, `coe_thetaF`,
  `adjoin_thetaF_eq_top`, `trThetaF`, `trThetaF_def`, `normThetaF`, `normThetaF_def`, `trThetaF_eq`,
  `normThetaF_eq`, `thetaF_sq`, `minpoly_thetaF`, `basisThetaF`, `basisThetaF_apply`,
  `basisThetaF_zero`, `basisThetaF_one`: canonical integral generator $\theta_F$ and
  $\mathbb{Z}$-basis $\{1, \theta_F\}$ of $\mathcal{O}_F$.

## Source correspondence

- Standing setup and $\theta_F$ in Section 2.1 of
  `ATHAIDE_CARDWELL_THOMPSON.tex`.

## Formalization Notes

- Lines 71–74 omit the case $d \equiv 2 \pmod 4$ in the definition of $\theta_F$, which also uses
  $\theta_F = \sqrt{d}$; `thetaF` handles both $d \equiv 2, 3 \pmod 4$ uniformly via `d % 4 ≠ 1`.
-/

public section

namespace Papers.arxiv_2309_04066

open IntermediateField Polynomial NumberField Module
open scoped NumberField

/-! ### 1. Standing quadratic and biquadratic structure -/

section Structure

/-- A squarefree integer `d > 1` is not a rational square. -/
theorem not_isSquare_ratCast {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) :
    ¬ IsSquare ((d : ℤ) : ℚ) :=
  not_isSquare_intCast_of_squarefree_of_ne_one hdsf (by omega)

/-- The minimal polynomial of `θd` over `ℤ` is `X ^ 2 - C d`. -/
theorem minpoly_gen_eq {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) :
    minpoly ℤ θd = X ^ 2 - C d := by
  have hsq : (θd : F) ^ 2 = algebraMap ℤ F d := by simpa [eq_intCast] using hθd
  have hθeq : θd = NumberField.integralSqrt hsq := RingOfIntegers.ext (by simp)
  rw [hθeq]
  exact NumberField.minpoly_integralSqrt hsq (not_isSquare_ratCast hd1 hdsf)

/-- The base field `F` has degree `2` over `ℚ`. -/
theorem finrank_rat_F_eq_two {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    Module.finrank ℚ F = 2 :=
  NumberField.finrank_rat_eq_two (minpoly_gen_eq hd1 hdsf hθd) hFgen

/-- The real quadratic base field `F` is totally real. -/
theorem isTotallyReal_F {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    IsTotallyReal F :=
  NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg
    (minpoly_gen_eq hd1 hdsf hθd) hFgen (by omega)

/-- The signed discriminant of `F` equals `d` when `d ≡ 1 (mod 4)` and `4 * d` otherwise. -/
theorem discr_F_eq {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    NumberField.discr F = if d % 4 = 1 then d else 4 * d := by
  by_cases hd4 : d % 4 = 1
  · simp [hd4, NumberField.discr_eq_of_squarefree_of_mod_four_eq_one
      (minpoly_gen_eq hd1 hdsf hθd) hFgen hdsf hd4]
  · simp [hd4, NumberField.discr_eq_four_mul_of_mod_four_ne_one
      (minpoly_gen_eq hd1 hdsf hθd) hFgen hdsf hd4]

private lemma not_isSquare_neg_nat_of_isTotallyReal {F : Type*} [Field F] [NumberField F]
    (hreal : IsTotallyReal F) {p : ℕ} (hp : 0 < p) :
    ¬ IsSquare (-(p : F)) := by
  let _ := hreal
  rintro ⟨r, hr⟩
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  let φ : F →+* ℝ := NumberField.InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have hval := congrArg φ hr
  rw [map_neg, map_natCast, map_mul] at hval
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hsq : 0 ≤ φ r * φ r := mul_self_nonneg (φ r)
  linarith

/-- The biquadratic field `K` has relative degree `2` over `F`. -/
theorem finrank_F_K_eq_two {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    Module.finrank F K = 2 := by
  have hreal : IsTotallyReal F := isTotallyReal_F hd1 hdsf hθd hFgen
  have hnsq : ¬ IsSquare (-(p : F)) := not_isSquare_neg_nat_of_isTotallyReal hreal hp
  have hyKF : yK ^ 2 = algebraMap F K (-(p : F)) := by
    rw [hyK, map_neg, map_natCast]
  have hFK' : IntermediateField.adjoin F {yK} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra F {yK} hFK
  have hdeg := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hyKF hnsq
  rwa [hFK', IntermediateField.finrank_top'] at hdeg

/-- The biquadratic field `K` has absolute degree `4` over `ℚ`. -/
theorem finrank_rat_K_eq_four {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    Module.finrank ℚ K = 4 := by
  have h1 := finrank_rat_F_eq_two hd1 hdsf hθd hFgen
  have h2 := finrank_F_K_eq_two hd1 hdsf hθd hFgen hp hyK hFK
  have hmul := Module.finrank_mul_finrank ℚ F K
  rw [h1, h2] at hmul
  exact hmul.symm

/-- The biquadratic field `K` is totally complex. -/
theorem isTotallyComplex_K {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : 0 < p)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) :
    IsTotallyComplex K := by
  have hyQ : yK ^ 2 = algebraMap ℚ K (-(p : ℚ)) := by
    rw [hyK, map_neg, map_natCast]
  exact NumberField.isTotallyComplex_of_sq_ratCast_of_neg hyQ
    (by exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr hp))

/-- The extension `K / F` is abelian Galois of degree `2`. -/
theorem isAbelianGalois_F_K {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    IsAbelianGalois F K := by
  have : Algebra.IsQuadraticExtension F K :=
    ⟨finrank_F_K_eq_two hd1 hdsf hθd hFgen hp hyK hFK⟩
  exact IsAbelianGalois.of_isCyclic F K

/-- `θd` and `yK` generate `K` over `ℚ`. -/
theorem adjoin_pair_eq_top {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {θd : 𝓞 F} (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {yK : K} (hFK : Algebra.adjoin F {yK} = ⊤) :
    IntermediateField.adjoin ℚ {algebraMap F K (θd : F), yK} = ⊤ := by
  let M : IntermediateField ℚ K := IntermediateField.adjoin ℚ {algebraMap F K (θd : F), yK}
  have hθM : algebraMap F K (θd : F) ∈ M :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have hyM : yK ∈ M :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hF_mem : ∀ a : F, algebraMap F K a ∈ M := by
    intro a
    have ha : a ∈ Algebra.adjoin ℚ {(θd : F)} := by rw [hFgen]; exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact hθM
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply ℚ F K]
      exact M.algebraMap_mem r
    | add x y _ _ hx hy =>
      rw [map_add]
      exact M.add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact M.mul_mem hx hy
  rw [eq_top_iff]
  rintro z -
  have hz : z ∈ Algebra.adjoin F {yK} := by rw [hFK]; exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact hyM
  | algebraMap a => exact hF_mem a
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | mul x y _ _ hx hy => exact M.mul_mem hx hy

private lemma range_pair_eq_pair {K : Type*} (x y : K) :
    Set.range (![x, y] : Fin 2 → K) = {x, y} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The biquadratic field `K` is Galois over `ℚ`. -/
theorem isGalois_rat_K {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ} {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    IsGalois ℚ K := by
  let root : Fin 2 → K := ![algebraMap F K (θd : F), yK]
  let dvec : Fin 2 → ℚ := ![(d : ℚ), -(p : ℚ)]
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ K (dvec i) := by
    intro i
    fin_cases i
    · change (algebraMap F K (θd : F)) ^ 2 = algebraMap ℚ K (d : ℚ)
      rw [← map_pow, hθd]
      simp
    · change yK ^ 2 = algebraMap ℚ K (-(p : ℚ))
      rw [hyK, map_neg, map_natCast]
  have htop : IntermediateField.adjoin ℚ (Set.range root) = ⊤ := by
    rw [range_pair_eq_pair]
    exact adjoin_pair_eq_top hFgen hFK
  have : IsGalois ℚ (IntermediateField.adjoin ℚ (Set.range root)) :=
    TauCeti.Multiquadratic.isGalois hroot
  let eTop : IntermediateField.adjoin ℚ (Set.range root) ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  exact IsGalois.of_algEquiv eTop

/-- Every `ℚ`-automorphism of `K` has order dividing `2`. -/
theorem aut_exponent_dvd_two_K {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ} {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 := by
  let root : Fin 2 → K := ![algebraMap F K (θd : F), yK]
  let dvec : Fin 2 → ℚ := ![(d : ℚ), -(p : ℚ)]
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ K (dvec i) := by
    intro i
    fin_cases i
    · change (algebraMap F K (θd : F)) ^ 2 = algebraMap ℚ K (d : ℚ)
      rw [← map_pow, hθd]
      simp
    · change yK ^ 2 = algebraMap ℚ K (-(p : ℚ))
      rw [hyK, map_neg, map_natCast]
  have htop : IntermediateField.adjoin ℚ (Set.range root) = ⊤ := by
    rw [range_pair_eq_pair]
    exact adjoin_pair_eq_top hFgen hFK
  let eTop : IntermediateField.adjoin ℚ (Set.range root) ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  rw [← Monoid.exponent_eq_of_mulEquiv (AlgEquiv.autCongr eTop)]
  exact TauCeti.Multiquadratic.aut_exponent_dvd_two hroot

private lemma torsionOrder_adjoin_sq_neg_eq_two {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hm : m < -3) (hmsf : Squarefree m) {z : K}
    (hz : z ^ 2 = algebraMap ℚ K (m : ℚ)) :
    let _ : NumberField ℚ⟮z⟯ :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional
          (IsIntegral.of_pow two_pos (by rw [hz]; exact isIntegral_algebraMap)) }
    NumberField.Units.torsionOrder ℚ⟮z⟯ = 2 := by
  intro nfE
  have hnsq : ¬ IsSquare ((m : ℤ) : ℚ) := not_isSquare_of_neg (by exact_mod_cast (by omega : m < 0))
  have hzE : (IntermediateField.AdjoinSimple.gen ℚ z : ℚ⟮z⟯) ^ 2 =
      algebraMap ℤ ℚ⟮z⟯ m := by
    apply Subtype.ext
    simpa [IntermediateField.AdjoinSimple.coe_gen] using hz
  let θE : 𝓞 ℚ⟮z⟯ := NumberField.integralSqrt hzE
  have hminE : minpoly ℤ θE = X ^ 2 - C m := NumberField.minpoly_integralSqrt hzE hnsq
  have hdegE : Module.finrank ℚ ℚ⟮z⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hz hnsq
  have hres := TauCeti.NumberField.Units.torsionOrder_eq_of_minpoly_eq_X_sq_sub_C hdegE hminE hmsf
  have hm1 : m ≠ -1 := by omega
  have hm3 : m ≠ -3 := by omega
  simpa [hm1, hm3] using hres

/-- The torsion subgroup of `Kˣ` has order `2`, i.e., `μ(K) = {±1}`. -/
theorem torsionOrder_K_eq_two {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    NumberField.Units.torsionOrder K = 2 := by
  have : IsGalois ℚ K := isGalois_rat_K hθd hFgen hyK hFK
  have hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 := aut_exponent_dvd_two_K hθd hFgen hyK hFK
  rw [TauCeti.Multiquadratic.torsionOrder_eq_two_iff_forall_quadraticSubfields hexp]
  let x : K := algebraMap F K (θd : F)
  have hx : x ^ 2 = algebraMap ℚ K (d : ℚ) := by
    change (algebraMap F K (θd : F)) ^ 2 = algebraMap ℚ K (d : ℚ)
    rw [← map_pow, hθd]
    simp
  have hy : yK ^ 2 = algebraMap ℚ K (-(p : ℚ)) := by
    rw [hyK, map_neg, map_natCast]
  have ha : ¬ IsSquare (d : ℚ) := not_isSquare_ratCast hd1 hdsf
  have hb : ¬ IsSquare (-(p : ℚ)) :=
    not_isSquare_of_neg (by exact_mod_cast (by omega : -(p : ℤ) < 0))
  have hab : ¬ IsSquare ((d : ℚ) * -(p : ℚ)) :=
    not_isSquare_of_neg (mul_neg_of_pos_of_neg (by exact_mod_cast (by omega : 0 < d))
      (by exact_mod_cast (by omega : -(p : ℤ) < 0)))
  have htop : ℚ⟮x, yK⟯ = ⊤ := adjoin_pair_eq_top hFgen hFK
  obtain ⟨-, -, hmem_iff, -⟩ :=
    TauCeti.Multiquadratic.mem_quadraticSubfields_iff_of_adjoin_pair_eq_top hx hy ha hb hab htop
  have hp_ndvd : ¬ (p : ℤ) ∣ d := by
    intro hdvd
    rw [(legendreSym.eq_zero_iff p d).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hdvd)]
      at hpinert
    norm_num at hpinert
  have hsf_p : Squarefree (-(p : ℤ)) := (Int.prime_iff_natAbs_prime.mpr (by
    simpa using hp.out)).squarefree.neg
  have hcop : IsRelPrime d (p : ℤ) := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    exact (hp_int.coprime_iff_not_dvd.mpr hp_ndvd).isRelPrime.symm
  have hsf_dp : Squarefree (-d * (p : ℤ)) := by
    have hmul : Squarefree (d * (p : ℤ)) :=
      squarefree_mul_iff.mpr ⟨hcop, hdsf, (Int.prime_iff_natAbs_prime.mpr
        (by simpa using hp.out)).squarefree⟩
    simpa [neg_mul] using hmul.neg
  intro E hE
  rcases (hmem_iff E).mp hE with rfl | rfl | rfl
  · have hreal_sub : IsTotallyReal ℚ⟮x⟯ := by
      have : IsTotallyReal F := isTotallyReal_F hd1 hdsf hθd hFgen
      have hxQ : (IntermediateField.AdjoinSimple.gen ℚ x : ℚ⟮x⟯) ^ 2 =
          algebraMap ℤ ℚ⟮x⟯ d := by
        apply Subtype.ext
        simpa [IntermediateField.AdjoinSimple.coe_gen] using hx
      let θE : 𝓞 ℚ⟮x⟯ := NumberField.integralSqrt hxQ
      have hx_int : IsIntegral ℚ x :=
        IsIntegral.of_pow two_pos (by rw [hx]; exact isIntegral_algebraMap)
      exact NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg
        (NumberField.minpoly_integralSqrt hxQ ha)
        (by
          rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
          exact (IntermediateField.adjoin.powerBasis hx_int).adjoin_gen_eq_top)
        (by omega)
    exact TauCeti.Multiquadratic.torsionOrder_eq_two_of_isTotallyReal ℚ⟮x⟯
  · have h2 := torsionOrder_adjoin_sq_neg_eq_two (K := K) (m := -(p : ℤ))
      (by omega) hsf_p (by simpa using hy)
    convert h2
  · have hxy : (x * yK) ^ 2 = algebraMap ℚ K (((-d * (p : ℤ) : ℤ) : ℚ)) := by
      rw [mul_pow, hx, hy, ← map_mul]
      congr 1
      push_cast
      ring
    have h2 := torsionOrder_adjoin_sq_neg_eq_two (K := K) (m := -d * (p : ℤ))
      (by nlinarith) hsf_dp hxy
    convert h2

/-! ### Relative quadratic conjugation of `K / F` -/

/-- The generator `yK` does not lie in the base field `F`. -/
theorem yK_notMem_range {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K)) :
    yK ∉ Set.range (algebraMap F K) := by
  rintro ⟨a, ha⟩
  have hreal : IsTotallyReal F := isTotallyReal_F hd1 hdsf hθd hFgen
  apply not_isSquare_neg_nat_of_isTotallyReal hreal hp
  refine ⟨a, (algebraMap F K).injective ?_⟩
  rw [map_neg, map_natCast, map_mul, ← sq, ha, hyK]

/-- The minimal polynomial of `yK` over `F` is `X ^ 2 + C (p : F)`. -/
theorem minpoly_F_yK {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K)) :
    minpoly F yK = X ^ 2 + C (p : F) := by
  have hy_not : yK ∉ Set.range (algebraMap F K) := yK_notMem_range hd1 hdsf hθd hFgen hp hyK
  have hint : IsIntegral F yK :=
    IsIntegral.of_pow two_pos
      (by rw [hyK, ← map_natCast (algebraMap F K) p, ← map_neg]; exact isIntegral_algebraMap)
  have hmonic : (X ^ 2 + C (p : F) : F[X]).Monic := by
    simpa [sub_neg_eq_add] using monic_X_pow_sub_C (-(p : F)) two_ne_zero
  have haev : aeval yK (X ^ 2 + C (p : F)) = 0 := by
    simp [hyK]
  have h2le : 2 ≤ (minpoly F yK).natDegree := by
    have hpos := minpoly.natDegree_pos hint
    have hne1 : (minpoly F yK).natDegree ≠ 1 := fun h1 ↦ hy_not (minpoly.natDegree_eq_one_iff.mp h1)
    omega
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic
    (minpoly.dvd F yK haev) ?_).symm
  have hdeg : (X ^ 2 + C (p : F) : F[X]).natDegree = 2 := by compute_degree!
  rw [hdeg]
  exact h2le

private noncomputable def pbKF {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {p : ℕ} {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) : PowerBasis F K :=
  PowerBasis.ofAdjoinEqTop' (IsIntegral.of_pow two_pos
    (by rw [hyK, ← map_natCast (algebraMap F K) p, ← map_neg]; exact isIntegral_algebraMap)) hFK

private lemma pbKF_gen {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {p : ℕ} {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) : (pbKF hyK hFK).gen = yK :=
  PowerBasis.ofAdjoinEqTop'_gen _ hFK

/-- The relative norm of `yK` from `K` to `F` equals `p`. -/
theorem norm_F_yK_eq {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    Algebra.norm F yK = (p : F) := by
  let hpb := pbKF hyK hFK
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly hpb
  rw [pbKF_gen, minpoly_F_yK hd1 hdsf hθd hFgen hp hyK, ← hpb.finrank,
    finrank_F_K_eq_two hd1 hdsf hθd hFgen hp hyK hFK] at h
  simpa using h

private lemma adjoin_neg_yK_eq_top {F K : Type*} [Field F] [Field K] [Algebra F K] {yK : K}
    (hFK : Algebra.adjoin F {yK} = ⊤) : Algebra.adjoin F {-yK} = ⊤ := by
  rw [eq_top_iff, ← hFK, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  simpa using neg_mem (Algebra.self_mem_adjoin_singleton F (-yK))

private noncomputable def pbKFNeg {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {p : ℕ} {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) : PowerBasis F K :=
  PowerBasis.ofAdjoinEqTop' (IsIntegral.of_pow two_pos (by
    rw [neg_sq, hyK, ← map_natCast (algebraMap F K) p, ← map_neg]; exact isIntegral_algebraMap))
    (adjoin_neg_yK_eq_top hFK)

private lemma pbKFNeg_gen {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {p : ℕ} {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) : (pbKFNeg hyK hFK).gen = -yK :=
  PowerBasis.ofAdjoinEqTop'_gen _ (adjoin_neg_yK_eq_top hFK)

/-- The nontrivial `F`-automorphism `τ` of `K` sending `yK ↦ -yK`. -/
noncomputable def conjKF {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) : K ≃ₐ[F] K :=
  (pbKF hyK hFK).equivOfMinpoly (pbKFNeg hyK hFK) (by
    rw [pbKF_gen, pbKFNeg_gen, minpoly_F_yK hd1 hdsf hθd hFgen hp hyK,
      minpoly_F_yK hd1 hdsf hθd hFgen hp (by rw [neg_sq, hyK])])

/-- `conjKF` maps `yK` to `-yK`. -/
@[simp]
theorem conjKF_yK {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    conjKF hd1 hdsf hθd hFgen hp hyK hFK yK = -yK := by
  calc conjKF hd1 hdsf hθd hFgen hp hyK hFK yK
      = conjKF hd1 hdsf hθd hFgen hp hyK hFK (pbKF hyK hFK).gen :=
          congrArg _ (pbKF_gen hyK hFK).symm
    _ = (pbKFNeg hyK hFK).gen := PowerBasis.equivOfMinpoly_gen _ _ _
    _ = -yK := pbKFNeg_gen hyK hFK

/-- `conjKF` is not the identity automorphism of `K / F`. -/
theorem conjKF_ne_one {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    conjKF hd1 hdsf hθd hFgen hp hyK hFK ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun h yK
  rw [conjKF_yK, AlgEquiv.one_apply] at h1
  have hy0 : yK = 0 := by
    have h2 : (2 : K) * yK = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact yK_notMem_range hd1 hdsf hθd hFgen hp hyK ⟨0, by simp [hy0]⟩

/-- `conjKF` is an involution on `K`. -/
@[simp]
theorem conjKF_involutive {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    Function.Involutive (conjKF hd1 hdsf hθd hFgen hp hyK hFK) := by
  let τ := conjKF hd1 hdsf hθd hFgen hp hyK hFK
  have hext : τ.toAlgHom.comp τ.toAlgHom = AlgHom.id F K := by
    apply (pbKF hyK hFK).algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, pbKF_gen, AlgHom.id_apply]
    rw [conjKF_yK, map_neg, conjKF_yK, neg_neg]
  intro z
  exact AlgHom.congr_fun hext z

/-- Every complex embedding of `K` intertwines complex conjugation with `conjKF`. -/
theorem star_embedding_eq_embedding_conjKF {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (φ : K →+* ℂ) (x : K) :
    star (φ x) = φ (conjKF hd1 hdsf hθd hFgen hp hyK hFK x) := by
  have hreal : IsTotallyReal F := isTotallyReal_F hd1 hdsf hθd hFgen
  have hφF : ∀ a : F, star (φ (algebraMap F K a)) = φ (algebraMap F K a) := by
    intro a
    let ψ : F →+* ℂ := φ.comp (algebraMap F K)
    have hψ_real : NumberField.ComplexEmbedding.IsReal ψ :=
      (NumberField.InfinitePlace.isReal_mk_iff).mp (IsTotallyReal.isReal (InfinitePlace.mk ψ))
    exact congrArg (fun f : F →+* ℂ ↦ f a) (NumberField.ComplexEmbedding.isReal_iff.mp hψ_real)
  have hφy : star (φ yK) = -φ yK := by
    have hsq : φ yK ^ 2 = -(p : ℂ) := by rw [← map_pow, hyK, map_neg, map_natCast]
    have hre : (φ yK).re = 0 := by
      have him := congrArg Complex.im hsq
      have hreeq := congrArg Complex.re hsq
      simp only [sq, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.natCast_im,
        neg_zero, Complex.neg_re, Complex.natCast_re] at him hreeq
      have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      rcases mul_eq_zero.mp (by linarith : (φ yK).re * (φ yK).im = 0) with h | h
      · exact h
      · exfalso
        rw [h, mul_zero, sub_zero] at hreeq
        nlinarith [sq_nonneg (φ yK).re]
    exact Complex.ext (by simp [hre]) (by simp)
  have hx_mem : x ∈ Algebra.adjoin F {yK} := by rw [hFK]; exact Algebra.mem_top
  induction hx_mem using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz, conjKF_yK, map_neg]
    exact hφy
  | algebraMap a =>
    rw [AlgEquiv.commutes]
    exact hφF a
  | add u v _ _ hu hv =>
    rw [map_add, star_add, map_add, map_add, hu, hv]
  | mul u v _ _ hu hv =>
    rw [map_mul, star_mul', map_mul, map_mul, hu, hv]

/-- An element of `K` is fixed by `conjKF` if and only if it lies in the image of `F`. -/
theorem conjKF_eq_self_iff_mem_range {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (x : K) :
    conjKF hd1 hdsf hθd hFgen hp hyK hFK x = x ↔ x ∈ Set.range (algebraMap F K) := by
  have : Algebra.IsQuadraticExtension F K :=
    ⟨finrank_F_K_eq_two hd1 hdsf hθd hFgen hp hyK hFK⟩
  have hy_not : yK ∉ Set.range (algebraMap F K) := yK_notMem_range hd1 hdsf hθd hFgen hp hyK
  constructor
  · intro hfix
    obtain ⟨a, b, rfl⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F K hy_not x
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, conjKF_yK] at hfix
    have hzero : 2 * (algebraMap F K a * yK) = 0 := by linear_combination -hfix
    have hy0 : yK ≠ 0 := fun h0 ↦ hy_not ⟨0, by simp [h0]⟩
    have ha0 : a = 0 := (algebraMap F K).injective <| by
      have h1 := (mul_eq_zero.mp hzero).resolve_left two_ne_zero
      rw [map_zero]
      exact (mul_eq_zero.mp h1).resolve_right hy0
    exact ⟨b, by simp [ha0]⟩
  · rintro ⟨b, rfl⟩
    exact AlgEquiv.commutes _ b

/-- Restriction of `conjKF` to a ring automorphism of `𝓞 K`. -/
noncomputable def ringOfIntegersConjKF {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) : 𝓞 K ≃+* 𝓞 K :=
  RingOfIntegers.mapRingEquiv (conjKF hd1 hdsf hθd hFgen hp hyK hFK).toRingEquiv

/-- Coercing `ringOfIntegersConjKF x` to `K` equals `conjKF (x : K)`. -/
@[simp]
theorem coe_ringOfIntegersConjKF {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (x : 𝓞 K) :
    (ringOfIntegersConjKF hd1 hdsf hθd hFgen hp hyK hFK x : K) =
      conjKF hd1 hdsf hθd hFgen hp hyK hFK (x : K) := by
  rw [ringOfIntegersConjKF, RingOfIntegers.mapRingEquiv_apply, AlgEquiv.coe_toRingEquiv]

end Structure

/-! ### 2. Integral generator `thetaF` and `ℤ`-basis of `𝓞 F` -/

section ThetaF

/-- The canonical integral generator `θ_F ∈ 𝓞 F`: `(1 + √d) / 2` when `d ≡ 1 (mod 4)` and `√d`
otherwise (covering both `d ≡ 2, 3 (mod 4)`). -/
noncomputable def thetaF {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) : 𝓞 F :=
  if hd4 : d % 4 = 1 then NumberField.halfGen (minpoly_gen_eq hd1 hdsf hθd) hd4 else θd

/-- Definitional unfolding of `thetaF`. -/
theorem thetaF_def {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) :
    thetaF hd1 hdsf hθd =
      if hd4 : d % 4 = 1 then NumberField.halfGen (minpoly_gen_eq hd1 hdsf hθd) hd4 else θd :=
  (rfl)

/-- When `d % 4 = 1`, `thetaF` equals `NumberField.halfGen`. -/
theorem thetaF_eq_halfGen {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hd4 : d % 4 = 1) :
    thetaF hd1 hdsf hθd = NumberField.halfGen (minpoly_gen_eq hd1 hdsf hθd) hd4 := by
  rw [thetaF_def, dite_eq_left hd4]

/-- When `d % 4 ≠ 1`, `thetaF` equals `θd`. -/
theorem thetaF_eq_gen {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hd4 : d % 4 ≠ 1) :
    thetaF hd1 hdsf hθd = θd := by
  rw [thetaF_def, dite_eq_right hd4]

/-- Coercion of `thetaF` to `F`. -/
@[simp]
theorem coe_thetaF {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) :
    (thetaF hd1 hdsf hθd : F) = if d % 4 = 1 then (1 + (θd : F)) / 2 else (θd : F) := by
  by_cases hd4 : d % 4 = 1
  · rw [thetaF_eq_halfGen hd1 hdsf hθd hd4, NumberField.coe_halfGen, ite_eq_left hd4]
  · rw [thetaF_eq_gen hd1 hdsf hθd hd4, ite_eq_right hd4]

/-- The ring of integers `𝓞 F` equals `ℤ[θ_F]`. -/
theorem adjoin_thetaF_eq_top {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    Algebra.adjoin ℤ {thetaF hd1 hdsf hθd} = ⊤ := by
  by_cases hd4 : d % 4 = 1
  · rw [thetaF_eq_halfGen hd1 hdsf hθd hd4]
    exact NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one
      (minpoly_gen_eq hd1 hdsf hθd) hFgen hdsf hd4
  · rw [thetaF_eq_gen hd1 hdsf hθd hd4]
    exact NumberField.adjoin_gen_eq_top_of_mod_four_ne_one
      (minpoly_gen_eq hd1 hdsf hθd) hFgen hdsf hd4

/-- The integer trace of `thetaF` over `ℤ`. -/
noncomputable def trThetaF {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) : ℤ :=
  Algebra.trace ℤ (𝓞 F) (thetaF hd1 hdsf hθd)

/-- Definitional unfolding of `trThetaF`. -/
theorem trThetaF_def {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) :
    trThetaF hd1 hdsf hθd = Algebra.trace ℤ (𝓞 F) (thetaF hd1 hdsf hθd) :=
  (rfl)

/-- The integer norm of `thetaF` over `ℤ`. -/
noncomputable def normThetaF {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) : ℤ :=
  Algebra.norm ℤ (thetaF hd1 hdsf hθd)

/-- Definitional unfolding of `normThetaF`. -/
theorem normThetaF_def {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) :
    normThetaF hd1 hdsf hθd = Algebra.norm ℤ (thetaF hd1 hdsf hθd) :=
  (rfl)

/-- Closed formula for `trThetaF`: `1` if `d ≡ 1 (mod 4)` and `0` otherwise. -/
theorem trThetaF_eq {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    trThetaF hd1 hdsf hθd = if d % 4 = 1 then 1 else 0 := by
  have hdegF := finrank_rat_F_eq_two hd1 hdsf hθd hFgen
  have htr : (trThetaF hd1 hdsf hθd : ℚ) = Algebra.trace ℚ F (thetaF hd1 hdsf hθd : F) := by
    rw [trThetaF_def, Algebra.coe_trace_int]
  have htr_gen : Algebra.trace ℚ F (θd : F) = 0 :=
    NumberField.trace_gen_eq_zero (minpoly_gen_eq hd1 hdsf hθd)
  by_cases hd4 : d % 4 = 1
  · rw [ite_eq_left hd4]
    have hq : (trThetaF hd1 hdsf hθd : ℚ) = 1 := by
      rw [htr, coe_thetaF, ite_eq_left hd4,
        show (1 + (θd : F)) / 2 = algebraMap ℚ F (1 / 2) + (1 / 2 : ℚ) • (θd : F) by
          rw [Algebra.smul_def, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
          ring,
        map_add, Algebra.trace_algebraMap, LinearMap.map_smul, htr_gen, smul_zero, add_zero,
        hdegF]
      norm_num
    exact_mod_cast hq
  · rw [ite_eq_right hd4]
    have hq : (trThetaF hd1 hdsf hθd : ℚ) = 0 := by
      rw [htr, coe_thetaF, ite_eq_right hd4, htr_gen]
    exact_mod_cast hq

/-- Closed formula for `normThetaF`: `(1 - d) / 4` if `d ≡ 1 (mod 4)` and `-d` otherwise. -/
theorem normThetaF_eq {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    normThetaF hd1 hdsf hθd = if d % 4 = 1 then (1 - d) / 4 else -d := by
  have hnm : (normThetaF hd1 hdsf hθd : ℚ) = Algebra.norm ℚ (thetaF hd1 hdsf hθd : F) := by
    rw [normThetaF_def, Algebra.coe_norm_int]
  by_cases hd4 : d % 4 = 1
  · rw [ite_eq_left hd4]
    have hdiv : (1 - d) = 4 * ((1 - d) / 4) := by omega
    have hq : (normThetaF hd1 hdsf hθd : ℚ) = (((1 - d) / 4 : ℤ) : ℚ) := by
      rw [hnm, coe_thetaF, ite_eq_left hd4,
        show (1 + (θd : F)) / 2 = ((1 / 2 : ℚ) : F) + ((1 / 2 : ℚ) : F) * (θd : F) by
          push_cast; ring,
        NumberField.norm_add_mul_gen (minpoly_gen_eq hd1 hdsf hθd) hFgen]
      have hdivq : (1 - (d : ℚ)) = 4 * (((1 - d) / 4 : ℤ) : ℚ) := by exact_mod_cast hdiv
      linarith
    exact_mod_cast hq
  · rw [ite_eq_right hd4]
    have hq : (normThetaF hd1 hdsf hθd : ℚ) = ((-d : ℤ) : ℚ) := by
      rw [hnm, coe_thetaF, ite_eq_right hd4,
        show (θd : F) = ((0 : ℚ) : F) + ((1 : ℚ) : F) * (θd : F) by simp,
        NumberField.norm_add_mul_gen (minpoly_gen_eq hd1 hdsf hθd) hFgen]
      simp
    exact_mod_cast hq

/-- Quadratic equation satisfied by `thetaF`: `θ_F ^ 2 = Tr(θ_F) * θ_F - N(θ_F)`. -/
theorem thetaF_sq {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    thetaF hd1 hdsf hθd ^ 2 =
      algebraMap ℤ (𝓞 F) (trThetaF hd1 hdsf hθd) * thetaF hd1 hdsf hθd -
        algebraMap ℤ (𝓞 F) (normThetaF hd1 hdsf hθd) := by
  rw [trThetaF_eq hd1 hdsf hθd hFgen, normThetaF_eq hd1 hdsf hθd hFgen]
  apply RingOfIntegers.coe_injective
  by_cases hd4 : d % 4 = 1
  · rw [ite_eq_left hd4, ite_eq_left hd4]
    have hdiv : (1 - d) = 4 * ((1 - d) / 4) := by omega
    have hdivF : (1 - (d : F)) = 4 * (((1 - d) / 4 : ℤ) : F) := by exact_mod_cast hdiv
    rw [map_pow, map_sub, map_mul, ← RingOfIntegers.coe_eq_algebraMap, coe_thetaF,
      ite_eq_left hd4, ← IsScalarTower.algebraMap_apply ℤ (𝓞 F) F,
      ← IsScalarTower.algebraMap_apply ℤ (𝓞 F) F, eq_intCast]
    simp only [Int.cast_one, one_mul]
    field_simp
    linear_combination hθd - hdivF
  · rw [ite_eq_right hd4, ite_eq_right hd4]
    rw [map_pow, map_sub, map_mul, ← RingOfIntegers.coe_eq_algebraMap, coe_thetaF,
      ite_eq_right hd4, ← IsScalarTower.algebraMap_apply ℤ (𝓞 F) F,
      ← IsScalarTower.algebraMap_apply ℤ (𝓞 F) F, eq_intCast]
    simp [hθd]

/-- The minimal polynomial of `thetaF` over `ℤ` is `X ^ 2 - C trThetaF * X + C normThetaF`. -/
theorem minpoly_thetaF {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    minpoly ℤ (thetaF hd1 hdsf hθd) =
      X ^ 2 - C (trThetaF hd1 hdsf hθd) * X + C (normThetaF hd1 hdsf hθd) := by
  by_cases hd4 : d % 4 = 1
  · rw [thetaF_eq_halfGen hd1 hdsf hθd hd4, trThetaF_eq hd1 hdsf hθd hFgen,
      normThetaF_eq hd1 hdsf hθd hFgen, ite_eq_left hd4, ite_eq_left hd4,
      NumberField.minpoly_halfGen (minpoly_gen_eq hd1 hdsf hθd) hd4]
    simp
  · rw [thetaF_eq_gen hd1 hdsf hθd hd4, trThetaF_eq hd1 hdsf hθd hFgen,
      normThetaF_eq hd1 hdsf hθd hFgen, ite_eq_right hd4, ite_eq_right hd4,
      minpoly_gen_eq hd1 hdsf hθd]
    simp [sub_eq_add_neg]

private lemma thetaF_notMem_range {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) :
    (thetaF hd1 hdsf hθd : F) ∉ Set.range (algebraMap ℚ F) := by
  have hnot := NumberField.gen_notMem_range (minpoly_gen_eq hd1 hdsf hθd)
  rintro ⟨q, hq⟩
  apply hnot
  by_cases hd4 : d % 4 = 1
  · rw [coe_thetaF, ite_eq_left hd4] at hq
    refine ⟨2 * q - 1, ?_⟩
    simp only [map_sub, map_mul, map_ofNat, map_one]
    linear_combination 2 * hq
  · rw [coe_thetaF, ite_eq_right hd4] at hq
    exact ⟨q, hq⟩

private lemma linearIndependent_one_thetaF {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) :
    LinearIndependent ℤ ![1, thetaF hd1 hdsf hθd] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hg' : (g 0 : F) + (g 1 : F) * (thetaF hd1 hdsf hθd : F) = 0 := by
    have := congrArg (algebraMap (𝓞 F) F) hg
    simpa [Fin.sum_univ_two, zsmul_eq_mul] using this
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply thetaF_notMem_range hd1 hdsf hθd
    refine ⟨-(g 0 : ℚ) / (g 1 : ℚ), ?_⟩
    have h1F : (g 1 : F) ≠ 0 := Int.cast_ne_zero.mpr h1
    rw [eq_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast]
    have hlin : (-(g 0 : F)) = (thetaF hd1 hdsf hθd : F) * (g 1 : F) := by
      linear_combination -hg'
    exact (eq_div_of_mul_eq h1F hlin.symm).symm
  have hg0 : g 0 = 0 := by
    have h0F : (g 0 : F) = ((0 : ℤ) : F) := by simpa [hg1] using hg'
    exact Int.cast_injective h0F
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private lemma span_one_thetaF_eq_top {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    Submodule.span ℤ (Set.range ![1, thetaF hd1 hdsf hθd]) = ⊤ := by
  let θ := thetaF hd1 hdsf hθd
  let T := trThetaF hd1 hdsf hθd
  let N := normThetaF hd1 hdsf hθd
  have hsq : θ ^ 2 = algebraMap ℤ (𝓞 F) T * θ - algebraMap ℤ (𝓞 F) N :=
    thetaF_sq hd1 hdsf hθd hFgen
  let S : Subalgebra ℤ (𝓞 F) :=
    { carrier := Submodule.span ℤ (Set.range ![1, θ])
      mul_mem' := by
        intro x y hx hy
        rw [SetLike.mem_coe, range_pair_eq_pair] at hx hy ⊢
        obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hx
        obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hy
        have hmul : (a₁ • (1 : 𝓞 F) + b₁ • θ) * (a₂ • (1 : 𝓞 F) + b₂ • θ) =
            (a₁ * a₂ - b₁ * b₂ * N) • (1 : 𝓞 F) + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * T) • θ := by
          simp only [zsmul_eq_mul, mul_one, Int.cast_sub, Int.cast_add, Int.cast_mul,
            algebraMap_int_eq, eq_intCast] at hsq ⊢
          linear_combination (b₁ : 𝓞 F) * (b₂ : 𝓞 F) * hsq
        rw [hmul]
        exact add_mem
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      add_mem' := Submodule.add_mem _
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩) }
  have htop : (⊤ : Subalgebra ℤ (𝓞 F)) ≤ S := by
    rw [← adjoin_thetaF_eq_top hd1 hdsf hθd hFgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨1, rfl⟩
  exact eq_top_iff.mpr fun z _ ↦ htop Algebra.mem_top

/-- The integral `ℤ`-basis `{1, θ_F}` of `𝓞 F`. -/
noncomputable def basisThetaF {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    Module.Basis (Fin 2) ℤ (𝓞 F) :=
  Module.Basis.mk (linearIndependent_one_thetaF hd1 hdsf hθd)
    (span_one_thetaF_eq_top hd1 hdsf hθd hFgen).ge

/-- `basisThetaF` evaluates to `![1, θ_F]`. -/
@[simp]
theorem basisThetaF_apply {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (i : Fin 2) :
    basisThetaF hd1 hdsf hθd hFgen i = ![1, thetaF hd1 hdsf hθd] i := by
  rw [basisThetaF, Module.Basis.mk_apply]

/-- `basisThetaF 0 = 1`. -/
theorem basisThetaF_zero {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    basisThetaF hd1 hdsf hθd hFgen 0 = 1 := by
  simp

/-- `basisThetaF 1 = thetaF`. -/
theorem basisThetaF_one {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    basisThetaF hd1 hdsf hθd hFgen 1 = thetaF hd1 hdsf hθd := by
  simp

end ThetaF

end Papers.arxiv_2309_04066
