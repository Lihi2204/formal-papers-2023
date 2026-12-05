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

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Papers.arxiv_2310_11337.BombieriZannierKummerSetup

import PaperLib.NumberTheory.Height.PolyEval
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Trace.Basic
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Bombieri and Zannier's Original 2001 Proof of the Northcott Property for $K^{(d)}_{ab}$

This module completes Bombieri and Zannier's original 2001 proof that $K^{(d)}_{ab}$ satisfies the
Northcott property (**Property (N)**) from Section 3 of Martin Widmer's *"On the Northcott property
for infinite extensions"* (`arXiv:2310.11337v1`, `NforAb_rev.tex`, L756–778), building on
`Papers.«arxiv-2310.11337».BombieriZannierKummerSetup` independently of Proposition `\ref{prop:1}`:

1. **Inertia fixed field $U$, radical trace, and $p$-independent height upper bound**: $U = M^{I_M}$
   satisfies $[M : U] = e$, is unramified at $v$, and satisfies $M = U(\theta)$; expanding
   $\alpha = \sum_{j=0}^{e-1} \beta_j \theta^j$ gives $\mathrm{Tr}_{M/U}(\alpha \theta^{-j}) =
   e \beta_j$ and $H(\beta_j \theta^j) \le C(d, X)$.
2. **$w$-adic valuation, height lower bound, and ramified-prime cutoff**: for $1 \le j < e$ and
   $\beta_j \ne 0$, every $w \mid v$ has non-zero $w$-adic order on $\gamma_j = \beta_j \theta^j$,
   giving $H(\gamma_j) \ge p^{1 / (2 e [K : \mathbb{Q}])}$, forcing $p_{K(\alpha)} \le B(K, d, X)$
   and concluding Property (N) via Lemma `\label{lem: basic}` and Northcott.

## Main declarations

* `Papers.«arxiv-2310.11337».inertiaFixedField_unramified_and_adjoin_eq_top`,
  `Papers.«arxiv-2310.11337».trace_mul_zpow_neg_eq_mul_coeff`,
  `Papers.«arxiv-2310.11337».bzCoeffHeightBound`,
  `Papers.«arxiv-2310.11337».absMulHeight₁_mul_pow_le_bzCoeffHeightBound`,
  `Papers.«arxiv-2310.11337».valuation_log_coeff_and_gamma_ne_zero`,
  `Papers.«arxiv-2310.11337».rpow_prime_le_absMulHeight₁_of_forall_valuation_ne_one`,
  `Papers.«arxiv-2310.11337».bzPrimeCutoff`,
  `Papers.«arxiv-2310.11337».largestRamifiedPrime_adjoin_le_bzPrimeCutoff`,
  `Papers.«arxiv-2310.11337».hasPropertyN_boundedAbelianCompositum_bombieriZannier`,
  `Papers.«arxiv-2310.11337».hasPropertyN_boundedDegreeCompositum_two_bombieriZannier`.

## Source correspondence

* `NforAb_rev.tex` (`arXiv:2310.11337v1`): Theorem `\label{thm: 1}`
  (L399–402) and Section 3 (L729–778).
-/

public section

open Filter Height IntermediateField IsDedekindDomain Module NumberField Polynomial
open scoped NumberField Polynomial

namespace Papers.arxiv_2310_11337

/-! ### 1. Common Inertia Fixed Field $U$, Trace Formula, and $p$-Independent Height Bound -/

section InertiaFixedFieldAndTrace

/-- In an abelian Galois extension `M / K` where `p` is unramified in `K`, every prime `w` of
`𝓞 M` over `v ∈ primesOverNat K p` has ramification index `e > 0`, and `θ_M ∈ M` satisfies
`θ_M ^ e = (p : M)`, the common inertia fixed field `U = fixedField (w₀.asIdeal.inertia Gal(M/K))`
satisfies `[M : U] = e`, is unramified over `v` (and over `(p)`), and satisfies `U⟮θ_M⟯ = ⊤`. -/
theorem inertiaFixedField_unramified_and_adjoin_eq_top
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsAbelianGalois K M] {p : ℕ} (hp : p.Prime) (hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primesOverNat K p)
    {e : ℕ} (he : 0 < e) {θ_M : M} (hθ : θ_M ^ e = (p : M))
    (w₀ : HeightOneSpectrum (𝓞 M)) (hw₀ : w₀.asIdeal.LiesOver v.asIdeal)
    (hram : ∀ w : HeightOneSpectrum (𝓞 M),
      w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = e) :
    let I_M := w₀.asIdeal.inertia Gal(M/K)
    let U : IntermediateField K M := fixedField I_M
    let _ : NumberField U := NumberField.of_module_finite K U
    Module.finrank U M = e ∧
    (∀ u : HeightOneSpectrum (𝓞 U), u.asIdeal.LiesOver v.asIdeal →
      u.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ u.asIdeal.ramificationIdx ℤ = 1) ∧
    (∀ w : HeightOneSpectrum (𝓞 M),
      w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 U) = e) ∧
    Module.finrank U U⟮θ_M⟯ = e ∧ U⟮θ_M⟯ = (⊤ : IntermediateField U M) := by
  intro I_M U
  let _ : NumberField U := NumberField.of_module_finite K U
  have hdim_UM : Module.finrank U M = e :=
    (IntermediateField.finrank_fixedField_eq_card I_M).trans
      ((Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(M/K) w₀.asIdeal).trans (hram w₀ hw₀))
  have hv_unr_Z := ramificationIdx_int_eq_one_of_not_dvd_discr hp hp_dvd hv
  have hU_unr : ∀ u : HeightOneSpectrum (𝓞 U), u.asIdeal.LiesOver v.asIdeal →
      u.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ u.asIdeal.ramificationIdx ℤ = 1 := fun u hu ↦ by
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 U) (𝓞 M) u
    have hw_u : w.asIdeal.LiesOver u.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
    have hw_v : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w.asIdeal u.asIdeal v.asIdeal
    have h1 : u.asIdeal.ramificationIdx (𝓞 K) = 1 := by
      rw [hw_u.over, Ideal.ramificationIdx_under_fixedField_eq_one_iff]
      exact (inertia_eq_of_isAbelianGalois hw_v hw₀).le
    exact ⟨h1, by rw [Ideal.ramificationIdx_tower v.asIdeal u.asIdeal (R := ℤ),
      hv_unr_Z, h1, mul_one]⟩
  have hw_ram_U : ∀ w : HeightOneSpectrum (𝓞 M),
      w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 U) = e := fun w hw ↦ by
    have hu_v : (w.under (𝓞 U)).asIdeal.LiesOver v.asIdeal := under_liesOver_of_tower (E := U) hw
    have htower := Ideal.ramificationIdx_tower (w.under (𝓞 U)).asIdeal w.asIdeal (R := 𝓞 K)
    rw [hram w hw, (hU_unr _ hu_v).1, one_mul] at htower; exact htower.symm
  obtain ⟨u₀, hu₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 U) v
  have hu₀_v : u₀.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu₀.symm⟩
  have hv_p : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hv
  obtain ⟨_, hdeg_Uθ, _⟩ := finrank_and_ramificationIdx_of_unramified_at hp
    (mem_primesOverNat_iff.mpr (Ideal.LiesOver.trans u₀.asIdeal v.asIdeal (Ideal.span {(p : ℤ)})))
    (hU_unr u₀ hu₀_v).2 he hθ
  have hsub_top : U⟮θ_M⟯.toSubalgebra.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hdeg_Uθ.trans hdim_UM.symm)
  refine ⟨hdim_UM, hU_unr, hw_ram_U, hdeg_Uθ, ?_⟩
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ by
    change x ∈ U⟮θ_M⟯.toSubalgebra.toSubmodule; rw [hsub_top]; trivial⟩

/-- **Trace identity on the radical power basis `{1, θ_M, ..., θ_M^{e-1}}` of `M / U`**:
if `M / U` is Galois of degree `e > 0`, `U` contains a primitive `e`-th root of unity `ζ_U`,
`θ_M ^ e = algebraMap U M a` (`a ≠ 0`) with `U⟮θ_M⟯ = ⊤`, and
`x = ∑ i : Fin e, algebraMap U M (β i) * θ_M ^ (i : ℕ)`, then for every `j : Fin e`,
`Algebra.trace U M (x * θ_M ^ (-(j : ℤ))) = (e : U) * β j` and
`algebraMap U M ((e : U) * β j) = ∑ σ : Gal(M/U), σ (x * θ_M ^ (-(j : ℤ)))`. -/
theorem trace_mul_zpow_neg_eq_mul_coeff
    {U M : Type*} [Field U] [Field M] [Algebra U M] [FiniteDimensional U M]
    [IsGalois U M] {e : ℕ} (he : 0 < e) (hdim : Module.finrank U M = e)
    {ζ_U : U} (hζ : IsPrimitiveRoot ζ_U e) {a : U} (ha : a ≠ 0)
    {θ_M : M} (hθ_pow : θ_M ^ e = algebraMap U M a) (hUθ : U⟮θ_M⟯ = ⊤)
    (β : Fin e → U) {x : M} (hx : x = ∑ i : Fin e, algebraMap U M (β i) * θ_M ^ (i : ℕ))
    (j : Fin e) :
    Algebra.trace U M (x * θ_M ^ (-(j : ℤ))) = (e : U) * β j ∧
      algebraMap U M ((e : U) * β j) = ∑ σ : Gal(M/U), σ (x * θ_M ^ (-(j : ℤ))) := by
  have hθ_ne : θ_M ≠ 0 := fun h0 ↦ ha ((algebraMap U M).injective
    ((hθ_pow.symm.trans (by rw [h0, zero_pow he.ne'])).trans (map_zero _).symm))
  have hroot : aeval θ_M (X ^ e - C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hθ_pow, sub_self]
  have hθ_int : IsIntegral U θ_M := ⟨X ^ e - C a, monic_X_pow_sub_C a he.ne', hroot⟩
  have hmin_eq : minpoly U θ_M = X ^ e - C a :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ_int)
      (monic_X_pow_sub_C a he.ne') (minpoly.dvd U θ_M hroot)
      (by rw [natDegree_X_pow_sub_C, ← adjoin.finrank hθ_int, hUθ, finrank_top', hdim])).symm
  let pb : PowerBasis U M := (adjoin.powerBasis hθ_int).map
    ((IntermediateField.equivOfEq hUθ).trans IntermediateField.topEquiv)
  let y : M := algebraMap U M ζ_U * θ_M
  have hy_root : aeval y (minpoly U pb.gen) = 0 := by
    rw [show pb.gen = θ_M from rfl, hmin_eq, map_sub, map_pow, aeval_X, aeval_C, mul_pow,
      ← map_pow, hζ.pow_eq_one, map_one, one_mul, hθ_pow, sub_self]
  let φ : M →ₐ[U] M := pb.liftEquiv.symm ⟨y, hy_root⟩
  let τ : Gal(M/U) := AlgEquiv.ofBijective φ
    ⟨φ.injective, φ.toLinearMap.surjective_of_injective φ.injective⟩
  have hτ_θ : τ θ_M = algebraMap U M ζ_U * θ_M :=
    congrArg Subtype.val (pb.liftEquiv.apply_symm_apply ⟨y, hy_root⟩)
  have htrace_τ : ∀ z : M, Algebra.trace U M (τ z) = Algebra.trace U M z := fun z ↦
    (algebraMap U M).injective <| by
      rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
      exact Fintype.sum_equiv (Equiv.mulRight τ) (fun σ ↦ σ (τ z)) (fun σ ↦ σ z) fun _ ↦ rfl
  have htrace_zpow_zero : ∀ i : Fin e, i ≠ j →
      Algebra.trace U M (θ_M ^ (i : ℕ) * θ_M ^ (-(j : ℤ))) = 0 := fun i hij ↦ by
    let m : ℤ := (i : ℤ) - (j : ℤ)
    have hm_pow : θ_M ^ (i : ℕ) * θ_M ^ (-(j : ℤ)) = θ_M ^ m := by
      rw [← zpow_natCast θ_M (i : ℕ), ← zpow_add₀ hθ_ne, ← sub_eq_add_neg]
    have heq_tr : Algebra.trace U M (θ_M ^ m) = ζ_U ^ m * Algebra.trace U M (θ_M ^ m) := by
      calc Algebra.trace U M (θ_M ^ m) = Algebra.trace U M (τ (θ_M ^ m)) := (htrace_τ _).symm
        _ = Algebra.trace U M ((ζ_U ^ m) • (θ_M ^ m)) := by
            rw [map_zpow₀ τ, hτ_θ, mul_zpow, ← map_zpow₀ (algebraMap U M), Algebra.smul_def]
        _ = ζ_U ^ m * Algebra.trace U M (θ_M ^ m) := by rw [map_smul, smul_eq_mul]
    have hζ_ne1 : ζ_U ^ m ≠ 1 := fun h1 ↦ by
      have hi := i.2; have hj := j.2
      have hm0 := Nat.eq_zero_of_dvd_of_lt
        (Int.natCast_dvd.mp ((hζ.zpow_eq_one_iff_dvd m).mp h1)) (by dsimp [m]; omega)
      exact hij (Fin.ext (by dsimp [m] at hm0; omega))
    have hsub0 : (1 - ζ_U ^ m) * Algebra.trace U M (θ_M ^ m) = 0 := by linear_combination heq_tr
    rw [hm_pow]; exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hζ_ne1.symm)
  have htr : Algebra.trace U M (x * θ_M ^ (-(j : ℤ))) = (e : U) * β j := by
    rw [hx, Finset.sum_mul, map_sum]
    have hterm : ∀ i : Fin e,
        Algebra.trace U M (algebraMap U M (β i) * θ_M ^ (i : ℕ) * θ_M ^ (-(j : ℤ))) =
          if i = j then (e : U) * β j else 0 := fun i ↦ by
      rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
      split_ifs with hij
      · subst hij
        have h1 : θ_M ^ (i : ℕ) * θ_M ^ (-(i : ℤ)) = algebraMap U M 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hθ_ne, add_neg_cancel, zpow_zero, map_one]
        rw [h1, Algebra.trace_algebraMap, hdim, nsmul_eq_mul, mul_one, mul_comm]
      · rw [htrace_zpow_zero i hij, mul_zero]
    simp_rw [hterm]; simp
  exact ⟨htr, by rw [← htr, trace_eq_sum_automorphisms]⟩

/-- Explicit `p`-independent Bombieri–Zannier height bound `(d! : ℝ) ^ 2 * (max 1 X) ^ d!`. -/
noncomputable def bzCoeffHeightBound (d : ℕ) (X : ℝ) : ℝ :=
  (d.factorial : ℝ) ^ 2 * (max 1 X) ^ d.factorial

/-- Unfolding lemma for `bzCoeffHeightBound`. -/
theorem bzCoeffHeightBound_def (d : ℕ) (X : ℝ) :
    bzCoeffHeightBound d X = (d.factorial : ℝ) ^ 2 * (max 1 X) ^ d.factorial := by
  rw [bzCoeffHeightBound]

/-- **Bombieri–Zannier `p`-independent height upper bound on `γ_j = β_j θ^j`**:
under the radical trace setup over algebraic extensions of `ℚ` (`e ≤ d!`, `absMulHeight₁ x ≤ X`),
every term `γ_j = algebraMap U M (β j) * θ_M ^ (j : ℕ)` satisfies
`absMulHeight₁ γ_j ≤ bzCoeffHeightBound d X`. -/
theorem absMulHeight₁_mul_pow_le_bzCoeffHeightBound
    {U M : Type*} [Field U] [Field M] [CharZero M] [Algebra.IsAlgebraic ℚ M]
    [Algebra U M] [FiniteDimensional U M] [IsGalois U M]
    {d e : ℕ} (he : 0 < e) (he_le : e ≤ d.factorial) (hdim : Module.finrank U M = e)
    {ζ_U : U} (hζ : IsPrimitiveRoot ζ_U e) {a : U} (ha : a ≠ 0)
    {θ_M : M} (hθ_pow : θ_M ^ e = algebraMap U M a) (hUθ : U⟮θ_M⟯ = ⊤)
    (β : Fin e → U) {x : M} (hx : x = ∑ i : Fin e, algebraMap U M (β i) * θ_M ^ (i : ℕ))
    {X : ℝ} (hx_ht : absMulHeight₁ x ≤ X) (j : Fin e) :
    absMulHeight₁ (algebraMap U M (β j) * θ_M ^ (j : ℕ)) ≤ bzCoeffHeightBound d X := by
  classical
  have hθ_ne : θ_M ≠ 0 := fun h0 ↦ ha ((algebraMap U M).injective
    ((hθ_pow.symm.trans (by rw [h0, zero_pow he.ne'])).trans (map_zero _).symm))
  obtain ⟨_, hsum_tr⟩ := trace_mul_zpow_neg_eq_mul_coeff he hdim hζ ha hθ_pow hUθ β hx j
  let γ : M := algebraMap U M (β j) * θ_M ^ (j : ℕ)
  have hγ_eq : γ = (e : M)⁻¹ * ∑ σ : Gal(M/U), σ x * (θ_M / σ θ_M) ^ (j : ℕ) := by
    have hmul : (e : M) * γ = ∑ σ : Gal(M/U), σ x * (θ_M / σ θ_M) ^ (j : ℕ) := by
      calc (e : M) * γ = algebraMap U M ((e : U) * β j) * θ_M ^ (j : ℕ) := by
            simp only [γ, map_mul, map_natCast, mul_assoc]
        _ = ∑ σ : Gal(M/U), σ (x * θ_M ^ (-(j : ℤ))) * θ_M ^ (j : ℕ) := by
            rw [hsum_tr, Finset.sum_mul]
        _ = ∑ σ : Gal(M/U), σ x * (θ_M / σ θ_M) ^ (j : ℕ) := Finset.sum_congr rfl fun σ _ ↦ by
            rw [map_mul, zpow_neg, zpow_natCast, map_inv₀, map_pow, div_pow, div_eq_mul_inv,
              mul_assoc, mul_comm ((σ θ_M) ^ (j : ℕ))⁻¹ (θ_M ^ (j : ℕ))]
    rw [← hmul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr he.ne')]
  have hcard_gal : (Finset.univ : Finset Gal(M/U)).card = e := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdim]
  have hterm_log : ∀ σ : Gal(M/U),
      absLogHeight₁ (σ x * (θ_M / σ θ_M) ^ (j : ℕ)) ≤ Real.log (max 1 X) := fun σ ↦ by
    have hfin_ord : IsOfFinOrder ((θ_M / σ θ_M) ^ (j : ℕ)) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨e, he, by
        have hσθ_pow : (σ θ_M) ^ e = θ_M ^ e := by rw [← map_pow, hθ_pow, σ.commutes]
        rw [← pow_mul, mul_comm (j : ℕ) e, pow_mul, div_pow, hσθ_pow,
          div_self (pow_ne_zero e hθ_ne), one_pow]⟩
    have hrot_zero : absLogHeight₁ ((θ_M / σ θ_M) ^ (j : ℕ)) = 0 :=
      (absLogHeight₁_eq_zero_iff (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).mpr
        (Or.inr hfin_ord)
    have hσx_log : absLogHeight₁ (σ x) = absLogHeight₁ x :=
      absLogHeight₁_map σ.toRingEquiv.toRingHom x
    calc absLogHeight₁ (σ x * (θ_M / σ θ_M) ^ (j : ℕ))
        ≤ absLogHeight₁ (σ x) + absLogHeight₁ ((θ_M / σ θ_M) ^ (j : ℕ)) :=
          absLogHeight₁_mul_le_of_isAlgebraic _ _
      _ = Real.log (absMulHeight₁ x) := by rw [hσx_log, hrot_zero, add_zero, absLogHeight₁]
      _ ≤ Real.log (max 1 X) := Real.log_le_log (zero_lt_one.trans_le (one_le_absMulHeight₁ x))
          (hx_ht.trans (le_max_right 1 X))
  have hγ_log : absLogHeight₁ γ ≤
      2 * Real.log (d.factorial : ℝ) + (d.factorial : ℝ) * Real.log (max 1 X) := by
    have : NeZero e := ⟨he.ne'⟩
    have hinv_log : absLogHeight₁ ((e : M)⁻¹) = Real.log (e : ℝ) := by
      rw [absLogHeight₁_inv, absLogHeight₁_natCast]
    have hsum_log := absLogHeight₁_finsetSum_le (Finset.univ : Finset Gal(M/U))
      (x := fun σ ↦ σ x * (θ_M / σ θ_M) ^ (j : ℕ)) (fun _ _ ↦ Algebra.IsAlgebraic.isAlgebraic _)
    have hsum_bound : ∑ σ ∈ (Finset.univ : Finset Gal(M/U)),
        absLogHeight₁ (σ x * (θ_M / σ θ_M) ^ (j : ℕ)) ≤ (e : ℝ) * Real.log (max 1 X) :=
      (Finset.sum_le_sum fun σ _ ↦ hterm_log σ).trans
        (by rw [Finset.sum_const, hcard_gal, nsmul_eq_mul])
    have hsum_tot : absLogHeight₁ (∑ σ : Gal(M/U), σ x * (θ_M / σ θ_M) ^ (j : ℕ)) ≤
        Real.log (e : ℝ) + (e : ℝ) * Real.log (max 1 X) := by rw [hcard_gal] at hsum_log; linarith
    have hlog_e_le := Real.log_le_log (Nat.cast_pos.mpr he) (Nat.cast_le.mpr he_le)
    have hlog_max_nonneg := Real.log_nonneg (le_max_left 1 X)
    have he_cast_le : (e : ℝ) ≤ (d.factorial : ℝ) := Nat.cast_le.mpr he_le
    rw [hγ_eq]
    calc absLogHeight₁ ((e : M)⁻¹ * ∑ σ : Gal(M/U), σ x * (θ_M / σ θ_M) ^ (j : ℕ))
        ≤ absLogHeight₁ ((e : M)⁻¹) +
            absLogHeight₁ (∑ σ : Gal(M/U), σ x * (θ_M / σ θ_M) ^ (j : ℕ)) :=
          absLogHeight₁_mul_le_of_isAlgebraic _ _
      _ ≤ 2 * Real.log (e : ℝ) + (e : ℝ) * Real.log (max 1 X) := by rw [hinv_log]; linarith
      _ ≤ 2 * Real.log (d.factorial : ℝ) + (d.factorial : ℝ) * Real.log (max 1 X) := by gcongr
  have hexp := Real.exp_le_exp.mpr hγ_log
  have hdfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hmax_pos : (0 : ℝ) < max 1 X := zero_lt_one.trans_le (le_max_left 1 X)
  rwa [absLogHeight₁, Real.exp_log (zero_lt_one.trans_le (one_le_absMulHeight₁ γ)), Real.exp_add,
    show (2 : ℝ) * Real.log (d.factorial : ℝ) = Real.log ((d.factorial : ℝ) ^ 2) by
      rw [Real.log_pow, Nat.cast_ofNat],
    show (d.factorial : ℝ) * Real.log (max 1 X) = Real.log ((max 1 X) ^ d.factorial) by
      rw [Real.log_pow],
    Real.exp_log (pow_pos hdfac_pos 2), Real.exp_log (pow_pos hmax_pos d.factorial),
    ← bzCoeffHeightBound_def] at hexp

end InertiaFixedFieldAndTrace

/-! ### 2. Non-zero $w$-adic Order, Height Lower Bound, Prime Cutoff, and Property (N) -/

section ValuationLowerBoundAndMainTheorem

/-- For a prime `w` of `𝓞 M` over `(p)` with `e(w / w ∩ 𝓞 U) = e` and `(w ∩ 𝓞 U)` unramified over
`ℤ`, if `θ_M ^ e = (p : M)`, `b ∈ U` (`b ≠ 0`), and `1 ≤ j < e`, then the additive `w`-adic order
of `b` is a multiple of `e`, the additive `w`-adic order of `θ_M ^ j` is `j`, and
`γ_j = algebraMap U M b * θ_M ^ j` has non-zero `w`-adic valuation order
(`w.valuation M γ_j ≠ 1`). -/
theorem valuation_log_coeff_and_gamma_ne_zero
    {U M : Type*} [Field U] [NumberField U] [Field M] [NumberField M] [Algebra U M]
    {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 0 < e) {θ_M : M} (hθ : θ_M ^ e = (p : M))
    (w : HeightOneSpectrum (𝓞 M)) (hw_p : w ∈ primesOverNat M p)
    (hw_U : w.asIdeal.ramificationIdx (𝓞 U) = e)
    (hu_Z : (w.under (𝓞 U)).asIdeal.ramificationIdx ℤ = 1)
    {b : U} (hb : b ≠ 0) {j : Fin e} (hj : 1 ≤ (j : ℕ)) :
    (e : ℤ) ∣ WithZero.log (w.valuation M (algebraMap U M b)) ∧
    -WithZero.log (w.valuation M (θ_M ^ (j : ℕ))) = (j : ℤ) ∧
    WithZero.log (w.valuation M (algebraMap U M b * θ_M ^ (j : ℕ))) ≠ 0 ∧
    w.valuation M (algebraMap U M b * θ_M ^ (j : ℕ)) ≠ 1 := by
  have : IsScalarTower (𝓞 U) (𝓞 M) M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (𝓞 U) U M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.IsTorsionFree (𝓞 U) (𝓞 M) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun x y hxy ↦
      RingOfIntegers.ext ((algebraMap U M).injective (congrArg Subtype.val hxy))
  let u := w.under (𝓞 U)
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hval_b : w.valuation M (algebraMap U M b) = (u.valuation U b) ^ e := by
    rw [← hw_U, HeightOneSpectrum.valuation_liesOver M u w b]
  have hdvd_b : (e : ℤ) ∣ WithZero.log (w.valuation M (algebraMap U M b)) :=
    ⟨WithZero.log (u.valuation U b), by rw [hval_b, WithZero.log_pow, nsmul_eq_mul]⟩
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hw_p
  have hw_Z : w.asIdeal.ramificationIdx ℤ = e := by
    rw [Ideal.ramificationIdx_tower u.asIdeal w.asIdeal (R := ℤ), hu_Z, hw_U, one_mul]
  have hval_p : (w.valuation M θ_M) ^ e = WithZero.exp (-(e : ℤ)) := by
    rw [← map_pow, hθ, show (p : M) = algebraMap (𝓞 M) M (p : 𝓞 M) by simp,
      w.valuation_of_algebraMap, w.intValuation_natCast_eq_exp_neg_ramificationIdx (p := p), hw_Z]
  have hlog_θ : WithZero.log (w.valuation M θ_M) = -1 := by
    have hmul : (e : ℤ) * WithZero.log (w.valuation M θ_M) = -(e : ℤ) := by
      have := congrArg WithZero.log hval_p
      rwa [WithZero.log_pow, nsmul_eq_mul, WithZero.log_exp] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr he.ne') (by linarith)
  have hlog_θj : WithZero.log (w.valuation M (θ_M ^ (j : ℕ))) = -(j : ℤ) := by
    rw [map_pow, WithZero.log_pow, hlog_θ, nsmul_eq_mul, mul_neg_one]
  have hθ_ne : θ_M ≠ 0 := fun h0 ↦
    Nat.cast_ne_zero.mpr hp.ne_zero (by rw [← hθ, h0, zero_pow he.ne'])
  have hvb_ne0 : w.valuation M (algebraMap U M b) ≠ 0 :=
    (w.valuation M).ne_zero_iff.mpr ((map_ne_zero (algebraMap U M)).mpr hb)
  have hvθj_ne0 : w.valuation M (θ_M ^ (j : ℕ)) ≠ 0 :=
    (w.valuation M).ne_zero_iff.mpr (pow_ne_zero _ hθ_ne)
  have hlog_γ_ne : WithZero.log (w.valuation M (algebraMap U M b * θ_M ^ (j : ℕ))) ≠ 0 := by
    rw [map_mul, WithZero.log_mul hvb_ne0 hvθj_ne0, hlog_θj]
    obtain ⟨k, hk⟩ := hdvd_b
    rw [hk]
    intro h0
    have hdvd_j : e ∣ (j : ℕ) := Int.natCast_dvd_natCast.mp ⟨k, by linarith⟩
    exact absurd (Nat.le_of_dvd hj hdvd_j) (not_le.mpr j.2)
  exact ⟨hdvd_b, by linarith, hlog_γ_ne, fun h1 ↦ hlog_γ_ne (by rw [h1, WithZero.log_one])⟩

/-- **Local-global height lower bound**: if every prime `w` of `𝓞 M` over `v ∈ primesOverNat K p`
has `w.asIdeal.ramificationIdx (𝓞 K) = e` (`e > 0`) and `w.valuation M γ ≠ 1` (`γ ≠ 0`), then
`(p : ℝ) ^ (1 / (2 * (e : ℝ) * (Module.finrank ℚ K : ℝ))) ≤ absMulHeight₁ γ`. -/
theorem rpow_prime_le_absMulHeight₁_of_forall_valuation_ne_one
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ primesOverNat K p)
    {e : ℕ} (he : 0 < e)
    (hram : ∀ w : HeightOneSpectrum (𝓞 M),
      w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = e)
    {γ : M} (hγ : γ ≠ 0)
    (hval : ∀ w : HeightOneSpectrum (𝓞 M),
      w.asIdeal.LiesOver v.asIdeal → w.valuation M γ ≠ 1) :
    (p : ℝ) ^ (1 / (2 * (e : ℝ) * (Module.finrank ℚ K : ℝ))) ≤ absMulHeight₁ γ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hv_p : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hv
  let S_v : Finset (HeightOneSpectrum (𝓞 M)) :=
    (primesOverNat M p).filter fun w ↦ w.asIdeal.under (𝓞 K) = v.asIdeal
  have hmem_S : ∀ w : HeightOneSpectrum (𝓞 M), w ∈ S_v ↔ w.asIdeal.LiesOver v.asIdeal := fun w ↦
    ⟨fun hw ↦ ⟨(Finset.mem_filter.mp hw).2.symm⟩, fun hw ↦ Finset.mem_filter.mpr
      ⟨mem_primesOverNat_iff.mpr (Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)})),
        hw.over.symm⟩⟩
  have : Fintype (v.asIdeal.primesOver (𝓞 M)) :=
    (Algebra.QuasiFinite.finite_primesOver v.asIdeal).fintype
  let F : ℕ := ∑ w ∈ S_v, w.asIdeal.inertiaDeg (𝓞 K)
  have heF : e * F = Module.finrank K M := by
    rw [Finset.mul_sum]
    have hbij : ∑ w ∈ S_v, e * w.asIdeal.inertiaDeg (𝓞 K) =
        ∑ q : v.asIdeal.primesOver (𝓞 M), q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) := by
      refine Finset.sum_bij (fun w hw ↦ ⟨w.asIdeal, w.isPrime, (hmem_S w).mp hw⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h))
        (fun q _ ↦ ?_) (fun w hw ↦ by rw [hram w ((hmem_S w).mp hw)])
      have hne_bot : q.1 ≠ ⊥ := fun h0 ↦ v.ne_bot <| by
        rw [q.2.2.over, Ideal.under_def, h0]; ext z; simp
      exact ⟨⟨q.1, q.2.1, hne_bot⟩, (hmem_S _).mpr q.2.2, rfl⟩
    exact hbij.trans ((Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 M)).trans
      (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 M) M).symm)
  have hF_pos : 0 < F := Nat.pos_of_ne_zero fun h0 ↦
    (Module.finrank_pos (R := K) (M := M)).ne' (heF ▸ by rw [h0, mul_zero])
  let locF : M → HeightOneSpectrum (𝓞 M) → ℝ := fun x w ↦ max (FinitePlace.mk w x) 1
  have hprod_le : ∀ (T : Finset (HeightOneSpectrum (𝓞 M))) (x : M),
      ∏ w ∈ T, locF x w ≤ mulHeight₁ x := fun T x ↦ by
    have hmk_inj : Function.Injective (FinitePlace.mk (K := M)) := fun _ _ h ↦
      FinitePlace.mk_eq_iff.mp h
    have hsupp : Function.HasFiniteMulSupport (locF x) :=
      (FinitePlace.hasFiniteMulSupport_max_one x).preimage hmk_inj.injOn
    let U_fin := T ∪ hsupp.toFinset
    have hfinprod : ∏ᶠ w : HeightOneSpectrum (𝓞 M), locF x w = ∏ w ∈ U_fin, locF x w :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦
        Finset.mem_union_right _ (hsupp.mem_toFinset.mpr hw)
    have hsub : ∏ w ∈ T, locF x w ≤ ∏ w ∈ U_fin, locF x w :=
      Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
        (fun _ _ ↦ zero_le_one.trans (le_max_right _ _)) (fun _ _ _ ↦ le_max_right _ _)
    have hinf_one : 1 ≤ ∏ u : InfinitePlace M, max (u x) 1 ^ u.mult := by
      simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (InfinitePlace M)))
        (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ one_le_pow₀ (le_max_right _ _))
    have hT_nonneg : 0 ≤ ∏ w ∈ T, locF x w :=
      Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)
    rw [NumberField.mulHeight₁_eq x, ← FinitePlace.finprod_comp_mk (fun u ↦ max (u x) 1), hfinprod]
    calc ∏ w ∈ T, locF x w = 1 * ∏ w ∈ T, locF x w := (one_mul _).symm
      _ ≤ (∏ u : InfinitePlace M, max (u x) 1 ^ u.mult) * ∏ w ∈ U_fin, locF x w :=
          mul_le_mul hinf_one hsub hT_nonneg (zero_le_one.trans hinf_one)
  have hloc_bound : ∀ w ∈ S_v,
      (p : ℝ) ^ (w.asIdeal.inertiaDeg (𝓞 K)) ≤ locF γ w * locF γ⁻¹ w := fun w hw ↦ by
    have hw_v : w.asIdeal.LiesOver v.asIdeal := (hmem_S w).mp hw
    have hw_p : w ∈ primesOverNat M p := (Finset.mem_filter.mp hw).1
    let m : ℤ := WithZero.log (w.valuation M γ)
    have hv0 : w.valuation M γ ≠ 0 := (w.valuation M).ne_zero_iff.mpr hγ
    have hm0 : m ≠ 0 := fun h0 ↦ hval w hw_v <|
      (WithZero.exp_log hv0).symm.trans (by change WithZero.exp m = 1; rw [h0]; rfl)
    have hmk_γ : FinitePlace.mk w γ = (w.asIdeal.absNorm : ℝ) ^ m := by
      have h := FinitePlace.apply_eq_absNorm_zpow (FinitePlace.mk w) hγ
      rwa [FinitePlace.maximalIdeal_mk] at h
    have hmk_inv : FinitePlace.mk w γ⁻¹ = (w.asIdeal.absNorm : ℝ) ^ (-m) := by
      have h := FinitePlace.apply_eq_absNorm_zpow (FinitePlace.mk w) (inv_ne_zero hγ)
      rwa [FinitePlace.maximalIdeal_mk, map_inv₀ (w.valuation M), WithZero.log_inv] at h
    have hf_le : w.asIdeal.inertiaDeg (𝓞 K) ≤ inertiaDegNat M p w := by
      rw [inertiaDegNat_of_mem hw_p, Ideal.inertiaDeg_tower v.asIdeal w.asIdeal (R := ℤ)]
      exact Nat.le_mul_of_pos_left _ (inertiaDegNat_of_mem hv ▸ inertiaDegNat_pos hv)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.pos
    have hnorm_ge : (p : ℝ) ^ (w.asIdeal.inertiaDeg (𝓞 K)) ≤ (w.asIdeal.absNorm : ℝ) := by
      rw [absNorm_eq_pow_inertiaDegNat hw_p, Nat.cast_pow]
      exact pow_le_pow_right₀ hp1 hf_le
    have hnorm1 : (1 : ℝ) ≤ (w.asIdeal.absNorm : ℝ) := (one_le_pow₀ hp1).trans hnorm_ge
    refine hnorm_ge.trans ?_
    rcases (show 1 ≤ m ∨ 1 ≤ -m by omega) with hm_pos | hm_neg
    · calc (w.asIdeal.absNorm : ℝ) = ((w.asIdeal.absNorm : ℝ) ^ (1 : ℤ)) * 1 := by simp
        _ ≤ locF γ w * locF γ⁻¹ w := mul_le_mul
            ((zpow_le_zpow_right₀ hnorm1 hm_pos).trans (hmk_γ ▸ le_max_left _ _))
            (le_max_right _ _) zero_le_one (zero_le_one.trans (le_max_right _ _))
    · calc (w.asIdeal.absNorm : ℝ) = 1 * ((w.asIdeal.absNorm : ℝ) ^ (1 : ℤ)) := by simp
        _ ≤ locF γ w * locF γ⁻¹ w := mul_le_mul (le_max_right _ _)
            ((zpow_le_zpow_right₀ hnorm1 hm_neg).trans (hmk_inv ▸ le_max_left _ _))
            (zpow_nonneg (zero_le_one.trans hnorm1) 1)
            (zero_le_one.trans (le_max_right _ _))
  have hpF_le : (p : ℝ) ^ F ≤ mulHeight₁ γ * mulHeight₁ γ⁻¹ := by
    calc (p : ℝ) ^ F
        = ∏ w ∈ S_v, (p : ℝ) ^ (w.asIdeal.inertiaDeg (𝓞 K)) :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ w ∈ S_v, (locF γ w * locF γ⁻¹ w) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg p) _) hloc_bound
      _ = (∏ w ∈ S_v, locF γ w) * (∏ w ∈ S_v, locF γ⁻¹ w) := Finset.prod_mul_distrib
      _ ≤ mulHeight₁ γ * mulHeight₁ γ⁻¹ := mul_le_mul (hprod_le S_v γ) (hprod_le S_v γ⁻¹)
          (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _))
          (zero_le_one.trans (by simpa using hprod_le ∅ γ))
  let nM := Module.finrank ℚ M
  have hnM_pos : 0 < nM := Module.finrank_pos
  have hpow_mulH : ∀ x : M, (absMulHeight₁ x) ^ nM = mulHeight₁ x := fun x ↦ by
    have h1 : 0 ≤ mulHeight₁ x := zero_le_one.trans (by simpa using hprod_le ∅ x)
    rw [absMulHeight₁_eq_rpow x, ← Real.rpow_natCast, ← Real.rpow_mul h1,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hnM_pos.ne'), Real.rpow_one]
  let E_exp : ℕ := 2 * e * Module.finrank ℚ K
  have hE_pos : 0 < E_exp := Nat.mul_pos (Nat.mul_pos zero_lt_two he) Module.finrank_pos
  have hexp_eq : 2 * nM = E_exp * F := by
    have htower : nM = Module.finrank ℚ K * (e * F) := by
      rw [heF, Module.finrank_mul_finrank ℚ K M]
    dsimp [E_exp]; rw [htower]; ring
  have hpF_le' : (p : ℝ) ^ F ≤ ((absMulHeight₁ γ) ^ E_exp) ^ F := by
    calc (p : ℝ) ^ F ≤ mulHeight₁ γ * mulHeight₁ γ⁻¹ := hpF_le
      _ = (absMulHeight₁ γ) ^ nM * (absMulHeight₁ γ⁻¹) ^ nM := by rw [hpow_mulH, hpow_mulH]
      _ = (absMulHeight₁ γ) ^ (2 * nM) := by rw [absMulHeight₁_inv, two_mul, pow_add]
      _ = ((absMulHeight₁ γ) ^ E_exp) ^ F := by rw [hexp_eq, pow_mul]
  have hp_le_pow : (p : ℝ) ≤ (absMulHeight₁ γ) ^ E_exp :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg p)
      (pow_nonneg (zero_le_one.trans (one_le_absMulHeight₁ γ)) _) hF_pos.ne').mp hpF_le'
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_pow
    (inv_nonneg.mpr (Nat.cast_nonneg E_exp))
  have hE_cast : (1 : ℝ) / (2 * (e : ℝ) * (Module.finrank ℚ K : ℝ)) = (E_exp : ℝ)⁻¹ := by
    dsimp [E_exp]; push_cast; rw [one_div]
  rw [← hE_cast] at hrpow
  refine hrpow.trans_eq ?_
  rw [hE_cast, ← Real.rpow_natCast (absMulHeight₁ γ) E_exp,
    ← Real.rpow_mul (zero_le_one.trans (one_le_absMulHeight₁ γ)),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hE_pos.ne'), Real.rpow_one]

/-- Explicit Bombieri–Zannier ramified-prime cutoff `B(K, d, X)`. -/
noncomputable def bzPrimeCutoff (K : Type*) [Field K] [NumberField K] (d : ℕ) (X : ℝ) : ℕ :=
  max d (max (NumberField.discr K).natAbs
    ⌊bzCoeffHeightBound d X ^ (2 * d.factorial * Module.finrank ℚ K)⌋₊) + 1

/-- Unfolding lemma for `bzPrimeCutoff`. -/
theorem bzPrimeCutoff_def (K : Type*) [Field K] [NumberField K] (d : ℕ) (X : ℝ) :
    bzPrimeCutoff K d X = max d (max (NumberField.discr K).natAbs
      ⌊bzCoeffHeightBound d X ^ (2 * d.factorial * Module.finrank ℚ K)⌋₊) + 1 := by
  rw [bzPrimeCutoff]

private lemma isUnramifiedIn_of_forall_primesOverNat_ramificationIdx_eq_one
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {p : ℕ} (hp : p.Prime)
    (hunr_v : ∀ (v : HeightOneSpectrum (𝓞 K)), v ∈ primesOverNat K p →
      ∀ (wL : HeightOneSpectrum (𝓞 L)), wL.asIdeal.LiesOver v.asIdeal →
        wL.asIdeal.ramificationIdx ℤ = 1) :
    Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) := by
  intro r hr_pr hr_lies
  have hr_ne_bot : r ≠ ⊥ := fun h0 ↦ by
    have hp_in : (p : ℤ) ∈ r.under ℤ := hr_lies.over ▸ Ideal.mem_span_singleton_self (p : ℤ)
    rw [h0, Ideal.under_def, Ideal.mem_comap, Ideal.mem_bot, map_natCast] at hp_in
    exact Nat.cast_ne_zero.mpr hp.ne_zero hp_in
  let wL : HeightOneSpectrum (𝓞 L) := ⟨r, hr_pr, hr_ne_bot⟩
  let v : HeightOneSpectrum (𝓞 K) := wL.under (𝓞 K)
  have hv_p : v ∈ primesOverNat K p := by
    rw [mem_primesOverNat_iff]; refine ⟨?_⟩
    have hcomp : v.asIdeal.under ℤ = wL.asIdeal.under ℤ := by
      simp only [Ideal.under_def, v, HeightOneSpectrum.under_asIdeal, Ideal.comap_comap,
        ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) (𝓞 L)]
    rw [hcomp, hr_lies.over]
  have : Ring.HasFiniteQuotients ℤ := Ring.HasFiniteQuotients.of_module_finite (R := ℤ) ℤ
  exact Ideal.ramificationIdx_eq_one_iff.mp (hunr_v v hv_p wL ⟨rfl⟩)

/-- **Bombieri–Zannier ramified-prime bound**: when `K` contains a primitive `d!`-th root of unity
`ζ` and `Ω / K` is algebraically closed and algebraic over `ℚ`, every
`α ∈ boundedAbelianCompositum K Ω d` of height `absMulHeight₁ α ≤ X` satisfies
`largestRamifiedPrime K⟮α⟯ ≤ bzPrimeCutoff K d X`. -/
theorem largestRamifiedPrime_adjoin_le_bzPrimeCutoff
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    {d : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ d.factorial)
    {α : Ω} (hα : α ∈ boundedAbelianCompositum K Ω d) {X : ℝ} (hX : absMulHeight₁ α ≤ X) :
    let _ : FiniteDimensional K K⟮α⟯ :=
      adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α).isIntegral.tower_top
    let _ : NumberField K⟮α⟯ := NumberField.of_module_finite K K⟮α⟯
    largestRamifiedPrime K⟮α⟯ ≤ bzPrimeCutoff K d X := by
  classical
  intro hfinL hnfL
  have halgK : Algebra.IsAlgebraic K Ω := ⟨fun x ↦ by
    obtain ⟨P, hP0, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    refine ⟨P.map (algebraMap ℚ K), Polynomial.map_ne_zero hP0, ?_⟩
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℚ K Ω, ← aeval_def, hPx]⟩
  have : Normal K Ω := normal_iff.mpr fun x ↦
    ⟨(halgK.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  let L : IntermediateField K Ω := K⟮α⟯
  let _ : FiniteDimensional K L := hfinL; let _ : NumberField L := hnfL
  have hL : L ≤ boundedAbelianCompositum K Ω d := IntermediateField.adjoin_simple_le_iff.mpr hα
  rw [largestRamifiedPrime_def]; refine Finset.sup_le fun p hp_fin ↦ ?_
  have hp_ram : p ∈ NumberField.ramifiedPrimes L :=
    (NumberField.finite_ramifiedPrimes (K := L)).mem_toFinset.mp hp_fin
  obtain ⟨hp, hp_not_unr⟩ := NumberField.mem_ramifiedPrimes_iff.mp hp_ram
  by_contra! hp_gt; rw [id_eq, bzPrimeCutoff_def] at hp_gt
  have hmax_lt := (Nat.lt_succ_self _).trans hp_gt
  have hpd : d < p := (le_max_left d _).trans_lt hmax_lt
  have hp_discr_lt : (NumberField.discr K).natAbs < p :=
    ((le_max_left _ _).trans (le_max_right d _)).trans_lt hmax_lt
  have hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr K := fun hdvd ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      (Int.natCast_dvd.mp hdvd)) (not_le.mpr hp_discr_lt)
  have hp_bound_lt : bzCoeffHeightBound d X ^ (2 * d.factorial * Module.finrank ℚ K) < (p : ℝ) :=
    Nat.lt_of_floor_lt (((le_max_right _ _).trans (le_max_right d _)).trans_lt hmax_lt)
  refine hp_not_unr
    (isUnramifiedIn_of_forall_primesOverNat_ramificationIdx_eq_one (K := K) hp fun v hv wL hwL_v ↦
      ?_)
  have habL : IsAbelianGalois K L := isAbelianGalois_of_le_boundedAbelianCompositum hL
  let _ : IsGalois K L := habL.toIsGalois
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  let e : ℕ := v.asIdeal.ramificationIdxIn (𝓞 L)
  have he_pos : 0 < e := by
    rw [show e = v.asIdeal.ramificationIdxIn (𝓞 L) from rfl,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal wL.asIdeal Gal(L/K)]
    exact Ideal.ramificationIdx_pos (𝓞 K) wL.asIdeal
  let P_rad : Polynomial Ω := Polynomial.X ^ e - C (p : Ω)
  have hdeg_poly : P_rad.degree ≠ 0 := by
    dsimp [P_rad]; rw [degree_X_pow_sub_C he_pos]; exact Nat.cast_ne_zero.mpr he_pos.ne'
  obtain ⟨θ, hθ_root⟩ := IsAlgClosed.exists_root P_rad hdeg_poly
  have hθ : θ ^ e = (p : Ω) := sub_eq_zero.mp
    (by simpa [P_rad, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] using hθ_root)
  obtain ⟨_, hed, hfinM, habM, hramM, _⟩ :=
    ramificationIdx_sup_adjoin_root_eq hζ hL hp hpd hp_dvd hv hθ
  let M := ↥(L ⊔ K⟮θ⟯); let _ : FiniteDimensional K M := hfinM
  let _ : IsAbelianGalois K M := habM; let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨w₀, hw₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 M) v
  have hw₀_v : w₀.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw₀.symm⟩
  let θ_M : M := ⟨θ, (le_sup_right : K⟮θ⟯ ≤ L ⊔ K⟮θ⟯) (mem_adjoin_simple_self K θ)⟩
  have hθ_M : θ_M ^ e = (p : M) := Subtype.ext hθ
  obtain ⟨hdim_UM, hU_unr, hw_ram_U, _, hUθ_top⟩ :=
    inertiaFixedField_unramified_and_adjoin_eq_top hp hp_dvd hv he_pos hθ_M w₀ hw₀_v
      (fun w hw ↦ (hramM w hw).1)
  let U : IntermediateField K M := fixedField (w₀.asIdeal.inertia Gal(M/K))
  let _ : NumberField U := NumberField.of_module_finite K U
  let pb : PowerBasis U M := (adjoin.powerBasis (Algebra.IsIntegral.isIntegral θ_M)).map
    ((IntermediateField.equivOfEq hUθ_top).trans IntermediateField.topEquiv)
  have hpb_dim : pb.dim = e := pb.finrank.symm.trans hdim_UM
  let α_M : M := ⟨α, (le_sup_left : L ≤ L ⊔ K⟮θ⟯) (mem_adjoin_simple_self K α)⟩
  let β : Fin e → U := fun i ↦ pb.basis.repr α_M (finCongr hpb_dim.symm i)
  have hα_exp : α_M = ∑ i : Fin e, algebraMap U M (β i) * θ_M ^ (i : ℕ) := by
    rw [(pb.basis.sum_repr α_M).symm, ← Equiv.sum_comp (finCongr hpb_dim.symm)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pb.basis_eq_pow, Algebra.smul_def, finCongr_apply, Fin.val_cast]; rfl
  have hζ_U : IsPrimitiveRoot (algebraMap K U (ζ ^ (d.factorial / e))) e :=
    (hζ.pow (Nat.factorial_pos d) (Nat.div_mul_cancel hed).symm).map_of_injective
      (algebraMap K U).injective
  have he_le : e ≤ d.factorial := Nat.le_of_dvd (Nat.factorial_pos d) hed
  have hαM_ht : absMulHeight₁ α_M ≤ X :=
    (absMulHeight₁_map (L ⊔ K⟮θ⟯).val.toRingHom α_M).symm.trans_le hX
  have hv_p : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hv
  have hβ_zero : ∀ j : Fin e, 1 ≤ (j : ℕ) → β j = 0 := fun j hj ↦ by
    by_contra hβj
    have hup := absMulHeight₁_mul_pow_le_bzCoeffHeightBound he_pos he_le hdim_UM hζ_U
      (Nat.cast_ne_zero.mpr hp.ne_zero) (by simpa using hθ_M) hUθ_top β hα_exp hαM_ht j
    have hθM_ne : θ_M ≠ 0 := fun h0 ↦
      Nat.cast_ne_zero.mpr hp.ne_zero (by rw [← hθ_M, h0, zero_pow he_pos.ne'])
    have hγ_ne : algebraMap U M (β j) * θ_M ^ (j : ℕ) ≠ 0 :=
      mul_ne_zero ((map_ne_zero (algebraMap U M)).mpr hβj) (pow_ne_zero _ hθM_ne)
    have hlow := rpow_prime_le_absMulHeight₁_of_forall_valuation_ne_one hp hv he_pos
      (fun w hw ↦ (hramM w hw).1) hγ_ne fun w hw ↦ by
        have hw_p : w ∈ primesOverNat M p := mem_primesOverNat_iff.mpr
          (Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)}))
        exact (valuation_log_coeff_and_gamma_ne_zero hp he_pos hθ_M w hw_p (hw_ram_U w hw)
          (hU_unr _ (under_liesOver_of_tower (E := U) hw)).2 hβj hj).2.2.2
    let E_exp : ℕ := 2 * e * Module.finrank ℚ K
    have hE_pos : 0 < E_exp := Nat.mul_pos (Nat.mul_pos zero_lt_two he_pos) Module.finrank_pos
    have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg p) _) (hlow.trans hup)
      (Nat.cast_nonneg E_exp)
    have hE_eq : (1 : ℝ) / (2 * (e : ℝ) * (Module.finrank ℚ K : ℝ)) * (E_exp : ℝ) = 1 := by
      have hE_ne : (2 : ℝ) * (e : ℝ) * (Module.finrank ℚ K : ℝ) ≠ 0 := by
        dsimp [E_exp] at hE_pos; exact_mod_cast hE_pos.ne'
      dsimp [E_exp]; push_cast; exact one_div_mul_cancel hE_ne
    rw [← Real.rpow_mul (Nat.cast_nonneg p), hE_eq, Real.rpow_one, Real.rpow_natCast] at hpow_le
    have hC1 : 1 ≤ bzCoeffHeightBound d X := by
      rw [bzCoeffHeightBound_def]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos d)))
        (one_le_pow₀ (le_max_left 1 X))
    have hexp_le : E_exp ≤ 2 * d.factorial * Module.finrank ℚ K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he_le)
    exact absurd (hpow_le.trans (pow_le_pow_right₀ hC1 hexp_le)) (not_le.mpr hp_bound_lt)
  have hα_in_U : α_M ∈ U := by
    rw [hα_exp, Finset.sum_eq_single ⟨0, he_pos⟩]
    · rw [pow_zero, mul_one]; exact (β ⟨0, he_pos⟩).2
    · intro j _ hj0; rw [hβ_zero j (Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)), map_zero,
        zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hL_le_U : (inclusion (le_sup_left : L ≤ L ⊔ K⟮θ⟯)).fieldRange ≤ U := by
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    exact (IntermediateField.adjoin_simple_le_iff.mpr hα_in_U : K⟮α_M⟯ ≤ U) <| by
      have hmap : K⟮α_M⟯.map (L ⊔ K⟮θ⟯).val = L := by rw [adjoin_map, Set.image_singleton]; rfl
      obtain ⟨z, hz, hzy⟩ := hmap ▸ hy
      obtain rfl : z = ⟨y, (le_sup_left : L ≤ L ⊔ K⟮θ⟯) hy⟩ := Subtype.ext hzy; exact hz
  let f_LU : L →ₐ[K] U := (inclusion hL_le_U).comp (AlgEquiv.ofInjectiveField _).toAlgHom
  let _ : Algebra L U := f_LU.toRingHom.toAlgebra
  have : IsScalarTower K L U := IsScalarTower.of_algebraMap_eq fun z ↦ f_LU.commutes z
  obtain ⟨u_U, hu_U⟩ := HeightOneSpectrum.under_surjective (𝓞 L) (𝓞 U) wL
  have hu_wL : u_U.asIdeal.LiesOver wL.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu_U.symm⟩
  have hu_v := Ideal.LiesOver.trans u_U.asIdeal wL.asIdeal v.asIdeal
  have htower := Ideal.ramificationIdx_tower wL.asIdeal u_U.asIdeal (R := ℤ)
  rw [(hU_unr u_U hu_v).2] at htower
  exact Nat.eq_one_of_mul_eq_one_right htower.symm

/-- **Bombieri and Zannier's 2001 Northcott property theorem (original Kummer/trace proof)**:
for every number field `K`, characteristic-zero extension `Ω / K`, and `d : ℕ`, the maximal
abelian subextension `boundedAbelianCompositum K Ω d` ($K^{(d)}_{ab}$) satisfies the Northcott
property (`Field.HasPropertyN`). -/
theorem hasPropertyN_boundedAbelianCompositum_bombieriZannier
    (K Ω : Type*) [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] (d : ℕ) :
    Field.HasPropertyN (boundedAbelianCompositum K Ω d : Set Ω) := by
  refine hasPropertyN_of_isPrimitiveRoot_factorial d (fun K' Ω' _ _ _ _ _ _ _ ζ hζ ↦ ?_) K Ω
  rw [Field.hasPropertyN_iff]
  refine ⟨fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun X _ ↦ ?_⟩
  let SubType := {M : IntermediateField K' Ω' //
    FiniteDimensional K' M ∧ M ≤ boundedAbelianCompositum K' Ω' d}
  let ramPrime : SubType → ℕ := fun M ↦ by
    let _ : FiniteDimensional K' M.1 := M.2.1
    let _ : NumberField M.1 := NumberField.of_module_finite K' M.1; exact largestRamifiedPrime M.1
  have hfin_fields : {M : SubType | ramPrime M ≤ bzPrimeCutoff K' d X}.Finite := by
    have htend := (tendsto_atTop.mp
      (tendsto_largestRamifiedPrime_cofinite_atTop (K := K') (Ω := Ω') d))
      (bzPrimeCutoff K' d X + 1)
    rw [Filter.eventually_cofinite] at htend
    exact htend.subset fun M hM hge ↦ by
      change bzPrimeCutoff K' d X + 1 ≤ ramPrime M at hge
      change ramPrime M ≤ bzPrimeCutoff K' d X at hM; omega
  have hfin_each : ∀ M : SubType, {x : Ω' | x ∈ M.1 ∧ absMulHeight₁ x ≤ X}.Finite := fun M ↦ by
    let _ : FiniteDimensional K' M.1 := M.2.1
    let _ : NumberField M.1 := NumberField.of_module_finite K' M.1
    have himg : (M.1.val.toRingHom '' (Set.univ : Set M.1)) = (M.1 : Set Ω') := by ext y; simp
    exact (himg ▸ (Field.hasPropertyN_image_iff M.1.val.toRingHom Set.univ).mpr
      (Field.hasPropertyN_numberField M.1)).finite_le X
  refine (hfin_fields.biUnion fun M _ ↦ hfin_each M).subset fun α ⟨hα, hX⟩ ↦ ?_
  have hfin_α : FiniteDimensional K' K'⟮α⟯ :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α).isIntegral.tower_top
  let M_α : SubType := ⟨K'⟮α⟯, hfin_α, IntermediateField.adjoin_simple_le_iff.mpr hα⟩
  have hmem_α : M_α ∈ {M : SubType | ramPrime M ≤ bzPrimeCutoff K' d X} :=
    largestRamifiedPrime_adjoin_le_bzPrimeCutoff hζ hα hX
  exact Set.mem_biUnion hmem_α ⟨mem_adjoin_simple_self K' α, hX⟩

/-- Since $K^{(2)} = K^{(2)}_{ab}$, Bombieri and Zannier's original 2001 proof establishes that
`boundedDegreeCompositum K Ω 2` satisfies Property (N) and resolves `BombieriZannierQuestionFor K 2`
affirmatively. -/
theorem hasPropertyN_boundedDegreeCompositum_two_bombieriZannier
    (K Ω : Type*) [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] :
    Field.HasPropertyN (boundedDegreeCompositum K Ω 2 : Set Ω) ∧
      Field.BombieriZannierQuestionFor K 2 := by
  have : CharZero (AlgebraicClosure K) :=
    (RingHom.charZero_iff (algebraMap K (AlgebraicClosure K)).injective).mp inferInstance
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  refine ⟨?_, (Field.bombieriZannierQuestionFor_iff K 2 (AlgebraicClosure K)).mpr ?_⟩ <;>
    rw [boundedDegreeCompositum_two_eq_boundedAbelianCompositum_two]
  · exact hasPropertyN_boundedAbelianCompositum_bombieriZannier K Ω 2
  · exact hasPropertyN_boundedAbelianCompositum_bombieriZannier K (AlgebraicClosure K) 2

end ValuationLowerBoundAndMainTheorem

end Papers.arxiv_2310_11337
