module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Prime Power Residue and
   Linear Coverings of Vector Space over $\mathbb{F}_{q}$", arXiv:2305.01856,
   https://arxiv.org/abs/2305.01856, DOI: https://doi.org/10.1016/j.ffa.2023.102199. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity
public import Papers.arxiv_2305_01856.Defs
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Papers.arxiv_2305_01856.Skalba
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Rank-One Chebotarev Density `1 / q` for `X ^ q - p₁`

This module formalizes the Section 1.4 Chebotarev density calculation showing that for any primes
`q` and `p₁`, the binomial `X ^ q - p₁` is irreducible over `ℚ` with nonzero discriminant, remains
irreducible modulo `p` on a set of height-one primes of natural and Dirichlet density `1 / q`
(equivalently, `p₁` is a `q`-th power nonresidue modulo `1 / q` of all primes), and hence
`{p₁ ^ j | 1 ≤ j < q}` fails to contain a `q`-th power modulo almost every prime.

## Main declarations

* `Papers.arxiv_2305_01856.irreducible_X_pow_sub_C_prime_rat`,
  `Papers.arxiv_2305_01856.discr_X_pow_sub_C_prime_ne_zero`: irreducibility over `ℚ` and
  nonvanishing integer discriminant of `X ^ q - p₁`.
* `Papers.arxiv_2305_01856.hasNaturalDensity_not_isPowResidueMod_prime`,
  `Papers.arxiv_2305_01856.hasDirichletDensity_not_isPowResidueMod_prime`,
  `Papers.arxiv_2305_01856.hasNaturalDensity_irreducible_X_pow_sub_C_prime`,
  `Papers.arxiv_2305_01856.hasDirichletDensity_irreducible_X_pow_sub_C_prime`: natural and
  Dirichlet density `1 / q` of primes modulo which `p₁` is not a `q`-th power residue and modulo
  which `X ^ q - p₁` remains irreducible.
* `Papers.arxiv_2305_01856.infinite_setOf_prime_not_isPowResidueMod_prime`,
  `Papers.arxiv_2305_01856.not_containsPowModAlmostAllPrimes_image_Ico_pow_prime`,
  `Papers.arxiv_2305_01856.not_almostEveryPrime_image_Ico_pow_prime`: infinitude of
  nonresidue primes and counterexample `{p₁, p₁ ^ 2, ..., p₁ ^ (q - 1)}` for rank `k = 1`.

## Source correspondence

* `elsarticle-template-num.tex`:
  - Section 1.4 (rank-one Chebotarev discussion preceding `\label{Mainresult2}`, line 213):
    `irreducible_X_pow_sub_C_prime_rat`, `discr_X_pow_sub_C_prime_ne_zero`,
    `hasNaturalDensity_not_isPowResidueMod_prime`, `hasDirichletDensity_not_isPowResidueMod_prime`,
    `hasNaturalDensity_irreducible_X_pow_sub_C_prime`,
    `hasDirichletDensity_irreducible_X_pow_sub_C_prime`,
    `infinite_setOf_prime_not_isPowResidueMod_prime`,
    `not_containsPowModAlmostAllPrimes_image_Ico_pow_prime`,
    `not_almostEveryPrime_image_Ico_pow_prime`.
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

open Polynomial
open scoped IntermediateField NumberField symmDiff
open IsDedekindDomain (HeightOneSpectrum)

/-! ### Rank-one Chebotarev density `1 / q` -/

/-- For any positive exponent `q` and prime `p₁`, the binomial `X ^ q - p₁` is irreducible over
`ℚ`. -/
theorem irreducible_X_pow_sub_C_prime_rat {q p₁ : ℕ} (hq : 0 < q) (hp₁ : p₁.Prime) :
    Irreducible ((X : ℚ[X]) ^ q - C (p₁ : ℚ)) := by
  rcases Rat.HeightOneSpectrum.exists_absNorm_eq hp₁ with ⟨v, hv⟩
  have hgen : Rat.HeightOneSpectrum.natGenerator v = p₁ := by
    rw [← Rat.HeightOneSpectrum.absNorm_asIdeal, hv]
  have hord : (v.valuation ℚ).ord (p₁ : ℚ) = 1 := by
    rw [← hgen, Valuation.ord_def, Rat.HeightOneSpectrum.valuation_natGenerator]
    simp
  exact (v.valuation ℚ).X_pow_sub_C_irreducible_of_gcd_ord_eq_one hq.ne'
    (by rw [hord, Int.gcd_one_right])

/-- For any positive exponent `q` and prime `p₁`, the monic integral binomial `X ^ q - p₁` has
nonzero discriminant. -/
theorem discr_X_pow_sub_C_prime_ne_zero {q p₁ : ℕ} (hq : 0 < q) (hp₁ : p₁.Prime) :
    ((X : ℤ[X]) ^ q - C (p₁ : ℤ)).discr ≠ 0 := by
  have hmon : ((X : ℤ[X]) ^ q - C (p₁ : ℤ)).Monic := monic_X_pow_sub_C (p₁ : ℤ) hq.ne'
  rw [hmon.discr_ne_zero_iff_separable_map ℚ]
  have hmap : ((X : ℤ[X]) ^ q - C (p₁ : ℤ)).map (algebraMap ℤ ℚ) =
      (X : ℚ[X]) ^ q - C (p₁ : ℚ) := by
    simp
  rw [hmap]
  exact (irreducible_X_pow_sub_C_prime_rat hq hp₁).separable

/-- Degree and primitive-root decomposition of the splitting field of `X ^ q - p₁` over `ℚ`:
there exist a root `α` and a primitive `q`-th root of unity `ζ` in the splitting field `M` such
that `[M : ℚ] = q * (q - 1)` and `[M : ℚ⟮ζ⟯] = q`. -/
private theorem exists_splittingField_X_pow_sub_C_prime_finrank {q p₁ : ℕ}
    (hq : q.Prime) (hp₁ : p₁.Prime) :
    let g : ℚ[X] := (((X : ℤ[X]) ^ q - C (p₁ : ℤ)).map (Int.castRingHom ℚ))
    ∃ (α ζ : g.SplittingField),
      α ∈ g.rootSet g.SplittingField ∧
      IsPrimitiveRoot ζ q ∧
      Module.finrank ℚ g.SplittingField = q * (q - 1) ∧
      Module.finrank ℚ⟮ζ⟯ g.SplittingField = q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  intro g
  have hg_eq : g = (X : ℚ[X]) ^ q - C (p₁ : ℚ) := by simp [g]
  have hg_irr : Irreducible g := hg_eq ▸ irreducible_X_pow_sub_C_prime_rat hq.pos hp₁
  have hg_sep : g.Separable := hg_irr.separable
  let M := g.SplittingField
  have hg_splits : (g.map (algebraMap ℚ M)).Splits := SplittingField.splits g
  have hcard_roots : Fintype.card (g.rootSet M) = q := by
    rw [card_rootSet_eq_natDegree hg_sep hg_splits, hg_eq, natDegree_X_pow_sub_C]
  have hroots_one_lt : 1 < Fintype.card (g.rootSet M) := hcard_roots ▸ hq.one_lt
  obtain ⟨α₀⟩ := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hroots_one_lt)
  rcases Fintype.exists_ne_of_one_lt_card hroots_one_lt α₀ with ⟨α₁, hα₁_ne⟩
  let α : M := α₀.1
  have hmem_rootSet : ∀ x : M, x ∈ g.rootSet M ↔ x ^ q = (p₁ : M) := fun x ↦ by
    have haeval : aeval x g = x ^ q - (p₁ : M) := by
      simpa using congrArg (aeval (R := ℚ) (A := M) x) hg_eq
    rw [mem_rootSet_of_ne hg_irr.ne_zero, haeval, sub_eq_zero]
  have hα_pow : α ^ q = (p₁ : M) := (hmem_rootSet α).mp α₀.2
  have hα₁_pow : (α₁ : M) ^ q = (p₁ : M) := (hmem_rootSet α₁).mp α₁.2
  have hp₁_M_ne : (p₁ : M) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne_zero
  have hα_ne : α ≠ 0 := fun h0 ↦ hp₁_M_ne (by simpa [h0, hq.ne_zero] using hα_pow.symm)
  let ζ : M := (α₁ : M) / α
  have hζ_pow : ζ ^ q = 1 := by dsimp [ζ]; rw [div_pow, hα₁_pow, hα_pow, div_self hp₁_M_ne]
  have hζ_ne_one : ζ ≠ 1 := fun h ↦ by
    dsimp [ζ] at h; rw [div_eq_iff hα_ne, one_mul] at h; exact hα₁_ne (Subtype.ext h)
  have hζ : IsPrimitiveRoot ζ q :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζ_pow hζ_ne_one)
  let K_α : IntermediateField ℚ M := ℚ⟮α⟯
  let K_ζ : IntermediateField ℚ M := ℚ⟮ζ⟯
  have hfin_α : Module.finrank ℚ K_α = q := by
    have hmin_α : minpoly ℚ α = g :=
      (minpoly.eq_of_irreducible_of_monic hg_irr (aeval_eq_zero_of_mem_rootSet α₀.2)
        (hg_eq ▸ monic_X_pow_sub_C _ hq.ne_zero)).symm
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin_α, hg_eq,
      natDegree_X_pow_sub_C]
  have hfin_ζ : Module.finrank ℚ K_ζ = q - 1 := by
    have hmin_ζ : minpoly ℚ ζ = cyclotomic q ℚ :=
      (minpoly.eq_of_irreducible_of_monic (cyclotomic.irreducible_rat hq.pos)
        (by
          rw [aeval_def, ← eval_map, Polynomial.map_cyclotomic]
          exact hζ.isRoot_cyclotomic hq.pos)
        (cyclotomic.monic q ℚ)).symm
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ), hmin_ζ,
      natDegree_cyclotomic, Nat.totient_prime hq]
  have hdvd_q : q ∣ Module.finrank ℚ M := by
    rw [← Module.finrank_mul_finrank ℚ K_α M, hfin_α]; exact dvd_mul_right q _
  have hdvd_q1 : q - 1 ∣ Module.finrank ℚ M := by
    rw [← Module.finrank_mul_finrank ℚ K_ζ M, hfin_ζ]; exact dvd_mul_right (q - 1) _
  have hcop : q.Coprime (q - 1) :=
    hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt) (Nat.sub_lt hq.pos zero_lt_one))
  have hfin_M_ge : q * (q - 1) ≤ Module.finrank ℚ M :=
    Nat.le_of_dvd Module.finrank_pos (hcop.mul_dvd_of_dvd_of_dvd hdvd_q hdvd_q1)
  have htop_Kζ_α : K_ζ⟮α⟯ = (⊤ : IntermediateField K_ζ M) := by
    let E : IntermediateField ℚ M := (K_ζ⟮α⟯).restrictScalars ℚ
    have hroots_sub : (g.rootSet M : Set M) ⊆ (E : Set M) := by
      intro x hx
      have hdiv_pow : (x / α) ^ q = 1 := by
        rw [div_pow, (hmem_rootSet x).mp hx, hα_pow, div_self hp₁_M_ne]
      rcases hζ.eq_pow_of_pow_eq_one hdiv_pow with ⟨k, _, hk⟩
      change x ∈ K_ζ⟮α⟯
      rw [show x = ζ ^ k * α by rw [hk, div_mul_cancel₀ _ hα_ne]]
      exact mul_mem
        (pow_mem ((K_ζ⟮α⟯).algebraMap_mem ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩) k)
        (IntermediateField.mem_adjoin_simple_self K_ζ α)
    have hE_top : E = ⊤ := IntermediateField.toSubalgebra_inj.mp
      (eq_top_iff.mpr ((SplittingField.adjoin_rootSet g).symm.trans_le
        (Algebra.adjoin_le hroots_sub)))
    ext y
    exact iff_of_true (by change y ∈ E; rw [hE_top]; trivial) trivial
  have hfin_Kζ_M_le : Module.finrank K_ζ M ≤ q := by
    rw [← IntermediateField.finrank_top', ← htop_Kζ_α,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
    have hdvd_min : minpoly K_ζ α ∣ (X : K_ζ[X]) ^ q - C (algebraMap ℚ K_ζ p₁) := by
      refine minpoly.dvd K_ζ α ?_
      rw [map_sub, aeval_X_pow, aeval_C, ← IsScalarTower.algebraMap_apply ℚ K_ζ M]
      simp [hα_pow]
    exact (natDegree_le_of_dvd hdvd_min (X_pow_sub_C_ne_zero hq.pos _)).trans_eq
      (natDegree_X_pow_sub_C _)
  have hfin_M_eq : Module.finrank ℚ M = q * (q - 1) := by
    refine le_antisymm ?_ hfin_M_ge
    rw [← Module.finrank_mul_finrank ℚ K_ζ M, hfin_ζ, mul_comm]
    exact Nat.mul_le_mul_right (q - 1) hfin_Kζ_M_le
  have hfin_Kζ_M : Module.finrank K_ζ M = q := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hq.one_lt) ?_
    calc
      (q - 1) * Module.finrank K_ζ M = Module.finrank ℚ K_ζ * Module.finrank K_ζ M := by
        rw [hfin_ζ]
      _ = Module.finrank ℚ M := Module.finrank_mul_finrank ℚ K_ζ M
      _ = (q - 1) * q := by rw [hfin_M_eq, mul_comm]
  exact ⟨α, ζ, α₀.2, hζ, hfin_M_eq, hfin_Kζ_M⟩

/-- Natural density `1 - 1 / q = (q - 1) / q` for `modRootPrimeSet` of `X ^ q - p₁`, hence natural
density `1 / q` for its complement. -/
private theorem hasNaturalDensity_compl_modRootPrimeSet_X_pow_sub_C_prime {q p₁ : ℕ}
    (hq : q.Prime) (hp₁ : p₁.Prime) :
    NumberField.Set.HasNaturalDensity
      (((X : ℤ[X]) ^ q - C (p₁ : ℤ)).modRootPrimeSet)ᶜ (1 / (q : ℝ)) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let f : ℤ[X] := (X : ℤ[X]) ^ q - C (p₁ : ℤ)
  have hf_mon : f.Monic := monic_X_pow_sub_C (p₁ : ℤ) hq.ne_zero
  have hf_disc : f.discr ≠ 0 := discr_X_pow_sub_C_prime_ne_zero hq.pos hp₁
  let g : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hg_eq : g = (X : ℚ[X]) ^ q - C (p₁ : ℚ) := by simp [g, f]
  have hg_irr : Irreducible g := hg_eq ▸ irreducible_X_pow_sub_C_prime_rat hq.pos hp₁
  let M := g.SplittingField
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field hg_irr.separable
  rcases exists_splittingField_X_pow_sub_C_prime_finrank hq hp₁ with
    ⟨α, ζ, hα_mem, hζ, hfin_M_eq, hfin_Kζ_M⟩
  let K_ζ : IntermediateField ℚ M := ℚ⟮ζ⟯
  have : IsGalois K_ζ M := IsGalois.tower_top_of_isGalois ℚ K_ζ M
  have hmem_rootSet : ∀ x : M, x ∈ g.rootSet M ↔ x ^ q = (p₁ : M) := fun x ↦ by
    have haeval : aeval x g = x ^ q - (p₁ : M) := by
      simpa using congrArg (aeval (R := ℚ) (A := M) x) hg_eq
    rw [mem_rootSet_of_ne hg_irr.ne_zero, haeval, sub_eq_zero]
  have hα_pow : α ^ q = (p₁ : M) := (hmem_rootSet α).mp hα_mem
  have hp₁_M_ne : (p₁ : M) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne_zero
  have hα_ne : α ≠ 0 := fun h0 ↦ hp₁_M_ne (by simpa [h0, hq.ne_zero] using hα_pow.symm)
  have hno_root_iff : ∀ σ : M ≃ₐ[ℚ] M,
      (¬ ∃ r : g.rootSet M, σ (r : M) = r) ↔ (σ ζ = ζ ∧ σ ≠ 1) := by
    intro σ
    constructor
    · intro hno
      refine ⟨?_, fun h1 ↦ hno ⟨⟨α, hα_mem⟩, by simp [h1]⟩⟩
      by_contra hσζ_ne
      have hσζ_pow : (σ ζ) ^ q = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      rcases hζ.eq_pow_of_pow_eq_one hσζ_pow with ⟨a, ha_lt, ha_eq⟩
      have ha_ne_one : (a : ZMod q) ≠ 1 := fun ha1 ↦ hσζ_ne <| by
        have ha_val : a = 1 := by
          have := congrArg ZMod.val ha1
          rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_one q] at this
        rw [← ha_eq, ha_val, pow_one]
      have hσα_div_pow : (σ α / α) ^ q = 1 := by
        rw [div_pow, ← map_pow, hα_pow, map_natCast, div_self hp₁_M_ne]
      rcases hζ.eq_pow_of_pow_eq_one hσα_div_pow with ⟨b, _, hb_eq⟩
      have hσα_eq : σ α = ζ ^ b * α := by rw [hb_eq, div_mul_cancel₀ _ hα_ne]
      have h1a_ne : (1 : ZMod q) - (a : ZMod q) ≠ 0 := sub_ne_zero.mpr ha_ne_one.symm
      let k : ZMod q := (1 - (a : ZMod q))⁻¹ * (b : ZMod q)
      have hk_eq : (a : ZMod q) * k + (b : ZMod q) = k := by
        have hmul := mul_inv_cancel₀ h1a_ne
        dsimp [k]; linear_combination -(b : ZMod q) * hmul
      let x : M := ζ ^ k.val * α
      have hx_mem : x ∈ g.rootSet M := by
        rw [hmem_rootSet]; dsimp [x]
        rw [mul_pow, ← pow_mul, mul_comm k.val q, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hα_pow]
      have hσx : σ x = x := by
        dsimp [x]
        rw [map_mul, map_pow, ← ha_eq, hσα_eq, ← pow_mul, ← mul_assoc, ← pow_add]
        have hmod : (a * k.val + b) % q = k.val := by
          have hcast : (((a * k.val + b : ℕ) : ZMod q)) = k := by
            push_cast; rw [ZMod.natCast_zmod_val, hk_eq]
          have hval := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast] at hval
        conv_lhs => rw [← Nat.div_add_mod (a * k.val + b) q]
        rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hmod]
      exact hno ⟨⟨x, hx_mem⟩, hσx⟩
    · rintro ⟨hσζ, hσ_ne_one⟩ ⟨⟨x, hx⟩, hσx⟩
      apply hσ_ne_one
      have hdiv_pow : (x / α) ^ q = 1 := by
        rw [div_pow, (hmem_rootSet x).mp hx, hα_pow, div_self hp₁_M_ne]
      rcases hζ.eq_pow_of_pow_eq_one hdiv_pow with ⟨k, _, hk⟩
      have hx_eq : x = ζ ^ k * α := by rw [hk, div_mul_cancel₀ _ hα_ne]
      have hσα : σ α = α := mul_left_cancel₀ (pow_ne_zero k (hζ.ne_zero hq.ne_zero)) <| by
        calc
          ζ ^ k * σ α = σ (ζ ^ k * α) := by rw [map_mul, map_pow, hσζ]
          _ = ζ ^ k * α := by rw [← hx_eq, hσx]
      have hfix_roots : Set.EqOn σ (AlgHom.id ℚ M) (g.rootSet M) := fun y hy ↦ by
        have hy_div : (y / α) ^ q = 1 := by
          rw [div_pow, (hmem_rootSet y).mp hy, hα_pow, div_self hp₁_M_ne]
        rcases hζ.eq_pow_of_pow_eq_one hy_div with ⟨m, _, hm⟩
        change σ y = y
        rw [show y = ζ ^ m * α by rw [hm, div_mul_cancel₀ _ hα_ne], map_mul, map_pow, hσζ, hσα]
      exact AlgEquiv.coe_toAlgHom_injective
        (AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet g) hfix_roots)
  let equivFixζ : {σ : M ≃ₐ[ℚ] M // σ ζ = ζ} ≃ (M ≃ₐ[K_ζ] M) :=
    { toFun := fun ⟨σ, hσζ⟩ ↦
        { σ.toRingEquiv with
          commutes' := fun y ↦ by
            have hy_alg : (y : M) ∈ Algebra.adjoin ℚ ({ζ} : Set M) := by
              rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
                (Algebra.IsIntegral.isIntegral ζ).isAlgebraic]
              exact y.2
            exact (Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hσζ) :
              Algebra.adjoin ℚ ({ζ} : Set M) ≤ AlgHom.equalizer σ.toAlgHom (AlgHom.id ℚ M)) hy_alg }
      invFun := fun τ ↦
        ⟨{ τ.toRingEquiv with commutes' := fun r ↦ τ.commutes (algebraMap ℚ K_ζ r) },
         τ.commutes ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  have hcard_fixζ : Fintype.card {σ : M ≃ₐ[ℚ] M // σ ζ = ζ} = q := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr equivFixζ, IsGalois.card_aut_eq_finrank,
      hfin_Kζ_M]
  have hcard_no_root : Fintype.card {σ : g.Gal // ¬ ∃ r : g.rootSet M, σ (r : M) = r} = q - 1 := by
    let e₀ : {σ : M ≃ₐ[ℚ] M // σ ζ = ζ} := ⟨1, rfl⟩
    have hequiv : {σ : g.Gal // ¬ ∃ r : g.rootSet M, σ (r : M) = r} ≃
        {x : {σ : M ≃ₐ[ℚ] M // σ ζ = ζ} // x ≠ e₀} :=
      (Equiv.subtypeEquivRight hno_root_iff).trans
        { toFun := fun ⟨σ, h1, h2⟩ ↦ ⟨⟨σ, h1⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
          invFun := fun ⟨⟨σ, h1⟩, h2⟩ ↦ ⟨σ, h1, fun h ↦ h2 (Subtype.ext h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hcompl := Fintype.card_subtype_compl (fun x : {σ : M ≃ₐ[ℚ] M // σ ζ = ζ} ↦ x = e₀)
    have heq_e₀ : Fintype.card {x : {σ : M ≃ₐ[ℚ] M // σ ζ = ζ} // x = e₀} = 1 :=
      Fintype.card_unique
    rw [Fintype.card_congr hequiv]
    rw [heq_e₀, hcard_fixζ] at hcompl
    change Fintype.card {x : {σ : M ≃ₐ[ℚ] M // σ ζ = ζ} // ¬ x = e₀} = q - 1
    omega
  have hcard_gal_nat : Nat.card g.Gal = q * (q - 1) := by
    change Nat.card (M ≃ₐ[ℚ] M) = q * (q - 1)
    rw [IsGalois.card_aut_eq_finrank, hfin_M_eq]
  have hcard_has_root :
      Nat.card {σ : g.Gal // ∃ r : g.rootSet M, σ (r : M) = r} = q * (q - 1) - (q - 1) := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_congr (Equiv.subtypeEquivRight fun σ : g.Gal ↦
        (not_not (a := ∃ r : g.rootSet M, σ (r : M) = r)).symm)]
    have hcompl := Fintype.card_subtype_compl (fun σ : g.Gal ↦ ¬ ∃ r : g.rootSet M, σ (r : M) = r)
    have hcard_gal : Fintype.card g.Gal = q * (q - 1) := by
      rwa [← Nat.card_eq_fintype_card]
    change Fintype.card {σ : g.Gal // ¬ ¬ ∃ r : g.rootSet M, σ (r : M) = r} =
      Fintype.card g.Gal - Fintype.card {σ : g.Gal // ¬ ∃ r : g.rootSet M, σ (r : M) = r} at hcompl
    rw [hcompl, hcard_gal, hcard_no_root]
  have hdens_root := f.hasNaturalDensity_modRootPrimeSet_splittingField hf_mon hf_disc
  change NumberField.Set.HasNaturalDensity f.modRootPrimeSet
    ((Nat.card {σ : g.Gal // ∃ α : g.rootSet M, σ (α : M) = α} : ℝ) /
      (Nat.card g.Gal : ℝ)) at hdens_root
  rw [hcard_has_root, hcard_gal_nat] at hdens_root
  have hdens_compl := hdens_root.compl
  have hval_eq :
      1 - ((q * (q - 1) - (q - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ) = 1 / (q : ℝ) := by
    have hle : q - 1 ≤ q * (q - 1) := Nat.le_mul_of_pos_left _ hq.pos
    have hq_real : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hq1_real : ((q - 1 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hq.one_lt).ne'
    rw [Nat.cast_sub hle, Nat.cast_mul]
    field_simp
    ring
  rwa [hval_eq] at hdens_compl

/-- For primes `q` and `p₁`, the set of height-one primes `𝔭` of `𝓞 ℚ` modulo which `p₁` is not a
`q`-th power residue has natural density `1 / q`. -/
theorem hasNaturalDensity_not_isPowResidueMod_prime {q p₁ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime) :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | ¬ IsPowResidueMod q (p₁ : ℤ) (Ideal.absNorm 𝔭.asIdeal)}
      (1 / (q : ℝ)) := by
  have hset :
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | ¬ IsPowResidueMod q (p₁ : ℤ) (Ideal.absNorm 𝔭.asIdeal)} =
        (((X : ℤ[X]) ^ q - C (p₁ : ℤ)).modRootPrimeSet)ᶜ := by
    ext 𝔭
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_modRootPrimeSet_iff_eval_eq_zero,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, map_natCast, Polynomial.map_natCast,
      eval_sub, eval_pow, eval_X, eval_natCast, sub_eq_zero, isPowResidueMod_iff, Int.cast_natCast]
  rw [hset]
  exact hasNaturalDensity_compl_modRootPrimeSet_X_pow_sub_C_prime hq hp₁

/-- For primes `q` and `p₁`, the set of height-one primes `𝔭` of `𝓞 ℚ` modulo which `p₁` is not a
`q`-th power residue has Dirichlet density `1 / q`. -/
theorem hasDirichletDensity_not_isPowResidueMod_prime {q p₁ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | ¬ IsPowResidueMod q (p₁ : ℤ) (Ideal.absNorm 𝔭.asIdeal)}
      (1 / (q : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_not_isPowResidueMod_prime hq hp₁)

/-- For primes `q` and `p₁`, the set of height-one primes `𝔭` of `𝓞 ℚ` modulo which `X ^ q - p₁`
remains irreducible has natural density `1 / q`. -/
theorem hasNaturalDensity_irreducible_X_pow_sub_C_prime {q p₁ : ℕ} (hq : q.Prime)
    (hp₁ : p₁.Prime) :
    NumberField.Set.HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Irreducible (((X : ℤ[X]) ^ q - C (p₁ : ℤ)).map
          (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
      (1 / (q : ℝ)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let S_irr : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 | Irreducible (((X : ℤ[X]) ^ q - C (p₁ : ℤ)).map
      (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
  let S_nonres : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 | ¬ IsPowResidueMod q (p₁ : ℤ) (Ideal.absNorm 𝔭.asIdeal)}
  let S_bad : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 | Ideal.absNorm 𝔭.asIdeal ∣ p₁}
  have hS_bad_fin : S_bad.Finite := finite_setOf_absNorm_dvd hp₁.ne_zero
  have hsymm : (S_irr ∆ S_nonres).Finite := by
    refine hS_bad_fin.subset fun 𝔭 h𝔭 ↦ ?_
    by_contra hnot_bad
    set p := Ideal.absNorm 𝔭.asIdeal
    have hp : p.Prime := Fact.out
    have hpp₁ : p ≠ p₁ := fun h ↦ hnot_bad (show p ∣ p₁ by rw [h])
    have hf_map : ((X : ℤ[X]) ^ q - C (p₁ : ℤ)).map (Int.castRingHom (ZMod p)) =
        (X : (ZMod p)[X]) ^ q - C (p₁ : ZMod p) := by
      simp
    have hiff : (𝔭 ∈ S_irr) ↔ (𝔭 ∈ S_nonres) := by
      dsimp [S_irr, S_nonres]
      rw [hf_map, isPowResidueMod_iff, Int.cast_natCast]
      constructor
      · rintro hirr ⟨x, hx⟩
        have hroot : ((X : (ZMod p)[X]) ^ q - C (p₁ : ZMod p)).IsRoot x := by
          simp [hx]
        rcases dvd_iff_isRoot.mpr hroot with ⟨r, hr⟩
        have hdeg : ((X : (ZMod p)[X]) ^ q - C (p₁ : ZMod p)).natDegree = q :=
          natDegree_X_pow_sub_C _
        rcases hirr.isUnit_or_isUnit hr with hu | hu
        · exact not_isUnit_X_sub_C x hu
        · have hr_ne : r ≠ 0 := by
            rintro rfl
            exact hirr.ne_zero (by rw [hr, mul_zero])
          have hr_deg : r.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
          rw [hr, natDegree_mul (X_sub_C_ne_zero x) hr_ne, natDegree_X_sub_C, hr_deg,
            add_zero] at hdeg
          exact hq.ne_one hdeg.symm
      · intro hno
        have hp_not_dvd_p₁ : ¬ p ∣ p₁ := fun hdvd ↦
          hpp₁ ((Nat.prime_dvd_prime_iff_eq hp hp₁).mp hdvd)
        have hp₁_ne : (p₁ : ZMod p) ≠ 0 :=
          (ZMod.natCast_eq_zero_iff p₁ p).not.mpr hp_not_dvd_p₁
        let u₁ : (ZMod p)ˣ := Units.mk0 (p₁ : ZMod p) hp₁_ne
        have hq_dvd : q ∣ p - 1 := by
          by_contra hndvd
          rcases exists_unit_pow_eq_of_not_dvd hp hq hndvd u₁ with ⟨v, hv⟩
          exact hno ⟨(v : ZMod p), by simpa [u₁] using congrArg Units.val hv⟩
        rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
        have hord_g : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp]
        have hp1_ne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
        have hdiv_ne : (p - 1) / q ≠ 0 :=
          (Nat.div_ne_zero_iff_of_dvd hq_dvd).mpr ⟨hp1_ne, hq.ne_zero⟩
        let ζ_u : (ZMod p)ˣ := g ^ ((p - 1) / q)
        have hord_ζ : orderOf ζ_u = q := by
          dsimp [ζ_u]
          rw [orderOf_pow' g hdiv_ne, hord_g,
            Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd), Nat.div_div_self hq_dvd hp1_ne]
        have hζ_p : IsPrimitiveRoot (ζ_u : ZMod p) q :=
          IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hord_ζ)
        refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ_p fun r hr hrq c hc ↦ ?_
        have hr_eq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
        exact hno ⟨c, hr_eq ▸ hc⟩
    rw [Set.mem_symmDiff] at h𝔭
    tauto
  exact (hasNaturalDensity_not_isPowResidueMod_prime hq hp₁).of_finite_symmDiff hsymm

/-- For primes `q` and `p₁`, the set of height-one primes `𝔭` of `𝓞 ℚ` modulo which `X ^ q - p₁`
remains irreducible has Dirichlet density `1 / q`. -/
theorem hasDirichletDensity_irreducible_X_pow_sub_C_prime {q p₁ : ℕ} (hq : q.Prime)
    (hp₁ : p₁.Prime) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        Irreducible (((X : ℤ[X]) ^ q - C (p₁ : ℤ)).map
          (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))))}
      (1 / (q : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_irreducible_X_pow_sub_C_prime hq hp₁)

/-- For primes `q` and `p₁`, infinitely many rational primes `p` have the property that `p₁` is not
a `q`-th power residue modulo `p`. -/
theorem infinite_setOf_prime_not_isPowResidueMod_prime {q p₁ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime) :
    {p : ℕ | p.Prime ∧ ¬ IsPowResidueMod q (p₁ : ℤ) p}.Infinite := by
  have hinf :
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        ¬ IsPowResidueMod q (p₁ : ℤ) (Ideal.absNorm 𝔭.asIdeal)}.Infinite :=
    (hasNaturalDensity_not_isPowResidueMod_prime hq hp₁).infinite
      (one_div_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero))
  refine (hinf.image absNorm_asIdeal_injective.injOn).mono ?_
  rintro _ ⟨𝔭, h𝔭, rfl⟩
  exact ⟨Fact.out, h𝔭⟩

/-- For primes `q` and `p₁`, the finite set `{p₁ ^ j | 1 ≤ j < q}` fails to contain a `q`-th power
modulo almost every prime. -/
theorem not_containsPowModAlmostAllPrimes_image_Ico_pow_prime {q p₁ : ℕ} (hq : q.Prime)
    (hp₁ : p₁.Prime) :
    ¬ ContainsPowModAlmostAllPrimes q ((Finset.Ico 1 q).image fun j : ℕ ↦ (p₁ : ℤ) ^ j) := by
  rw [containsPowModAlmostAllPrimes_iff]
  intro hfin
  have hinf :=
    (infinite_setOf_prime_not_isPowResidueMod_prime hq hp₁).sdiff (Set.finite_singleton p₁)
  refine hinf (hfin.subset fun p hp_mem ↦ ?_)
  rcases hp_mem with ⟨⟨hp, hnot_res⟩, hp_ne⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpp₁ : p ≠ p₁ := Set.mem_singleton_iff.not.mp hp_ne
  refine ⟨hp, fun hcontains ↦ hnot_res ?_⟩
  rcases containsPowModPrime_iff.mp hcontains with ⟨_, hb_mem, hb_res⟩
  rcases Finset.mem_image.mp hb_mem with ⟨j, hj_mem, rfl⟩
  rw [Finset.mem_Ico] at hj_mem
  rcases isPowResidueMod_iff.mp hb_res with ⟨x, hx⟩
  have hp_not_dvd : ¬ p ∣ p₁ := fun hdvd ↦ hpp₁ ((Nat.prime_dvd_prime_iff_eq hp hp₁).mp hdvd)
  have hp₁_ne : (p₁ : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff p₁ p).not.mpr hp_not_dvd
  have hx_pow_eq : x ^ q = (p₁ : ZMod p) ^ j := by simpa using hx
  have hx_ne : x ≠ 0 := by
    intro hx0
    exact pow_ne_zero j hp₁_ne (by simpa [hx0, hq.ne_zero] using hx_pow_eq.symm)
  let u₁ : (ZMod p)ˣ := Units.mk0 (p₁ : ZMod p) hp₁_ne
  let ux : (ZMod p)ˣ := Units.mk0 x hx_ne
  have hu_eq : ux ^ q = u₁ ^ j := Units.ext (by simpa [ux, u₁] using hx_pow_eq)
  have hcop : j.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj_mem.1 hj_mem.2)).symm
  have hbez : (j : ℤ) * j.gcdA q + (q : ℤ) * j.gcdB q = 1 := by
    have h := Nat.gcd_eq_gcd_ab j q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    linarith
  let w : (ZMod p)ˣ := ux ^ j.gcdA q * u₁ ^ j.gcdB q
  have hw_pow : w ^ q = u₁ := by
    dsimp [w]
    calc
      (ux ^ j.gcdA q * u₁ ^ j.gcdB q) ^ q =
          (ux ^ q) ^ j.gcdA q * (u₁ ^ j.gcdB q) ^ q := by
        rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (j.gcdA q), zpow_mul, zpow_natCast]
      _ = u₁ ^ ((j : ℤ) * j.gcdA q + (q : ℤ) * j.gcdB q) := by
        rw [hu_eq, ← zpow_natCast u₁ j, ← zpow_mul, ← zpow_natCast (u₁ ^ j.gcdB q) q,
          ← zpow_mul, mul_comm (j.gcdB q), ← zpow_add]
      _ = u₁ := by rw [hbez, zpow_one]
  rw [isPowResidueMod_iff]
  exact ⟨(w : ZMod p), by simpa [u₁] using congrArg Units.val hw_pow⟩

/-- For primes `q` and `p₁`, the finite set `{p₁ ^ j | 1 ≤ j < q}` fails to satisfy
`Nat.ContainsPowerResidueAlmostEveryPrime q`. -/
theorem not_almostEveryPrime_image_Ico_pow_prime {q p₁ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime) :
    ¬ Nat.ContainsPowerResidueAlmostEveryPrime q
      ((((Finset.Ico 1 q).image fun j : ℕ ↦ (p₁ : ℤ) ^ j) : Finset ℤ) : Set ℤ) := by
  have hne : ∀ b ∈ (Finset.Ico 1 q).image (fun j : ℕ ↦ (p₁ : ℤ) ^ j), b ≠ 0 := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp₁.ne_zero)
  rw [← containsPowModAlmostAllPrimes_iff_almostEveryPrime hq hne]
  exact not_containsPowModAlmostAllPrimes_image_Ico_pow_prime hq hp₁

end Papers.arxiv_2305_01856
