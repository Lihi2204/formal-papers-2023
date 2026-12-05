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

public import PaperLib.FieldTheory.Galois.BoundedExponent
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2310_11337.BoundedDegreeCompositum

import PaperLib.NumberTheory.NumberField.NormValuation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Maximal Abelian Subextension $K^{(d)}_{ab}$, Infinite Degree, and Checcoli–Zannier Criterion

This module formalizes the Galois structure of $K^{(d)}_{ab}$ from Martin Widmer's *"On the
Northcott property for infinite extensions"* (`arXiv:2310.11337`, Section 1):

1. Cyclic prime-power quotient cardinality bound $p^k \le d$ for finite Galois subextensions of
   $K^{(d)}$, establishing the exact three-way identification of $K^{(d)}_{ab}$ with
   `boundedAbelianCompositum K Ω d`, the compositum of all abelian subextensions of $K^{(d)}/K$,
   and the maximal abelian subextension $K^{(d)} \cap K^{ab}$ (`NforAb_rev.tex`, L395–396).
2. Equality $K^{(2)} = K^{(2)}_{ab}$, containment $\mathbb{Q}(\sqrt{n}; n \in \mathbb{Z}) \subseteq
   K^{(d)}_{ab} \subseteq K^{(d)}$ for $d \ge 2$, infinite degree of $K^{(d)}_{ab}$ and $K^{(d)}$
   over both $K$ and $\mathbb{Q}$ (`NforAb_rev.tex`, L397–398, L401), and the Checcoli–Zannier
   bounded-exponent characterization (`NforAb_rev.tex`, L426–429).

## Main declarations

* `Papers.«arxiv-2310.11337».card_le_of_isCyclic_quotient_of_prime_pow`,
  `Papers.«arxiv-2310.11337».boundedAbelianCompositum_eq_sSup_isAbelianGalois`,
  `Papers.«arxiv-2310.11337».boundedAbelianCompositum_eq_inf_maximalAbelianExtension`:
  three-way identification of $K^{(d)}_{ab}$ (via
  `le_boundedAbelianCompositum_of_isAbelianGalois_of_le_boundedDegreeCompositum`).
* `Papers.«arxiv-2310.11337».boundedDegreeCompositum_two_eq_boundedAbelianCompositum_two`,
  `Papers.«arxiv-2310.11337».adjoin_sqrt_le_boundedAbelianCompositum`,
  `Papers.«arxiv-2310.11337».not_finiteDimensional_boundedAbelianCompositum`,
  `Papers.«arxiv-2310.11337».not_finiteDimensional_boundedDegreeCompositum`,
  `Papers.«arxiv-2310.11337».checcoli_zannier_boundedAbelianCompositum_iff`:
  $K^{(2)} = K^{(2)}_{ab}$, infinite degree for $d \ge 2$, and Checcoli–Zannier finite-exponent
  equivalence.

## Source correspondence

* `NforAb_rev.tex`:
  * Section 1 (L395–398, L401, L426–429): definition and maximal-abelian characterization of
    $K^{(d)}_{ab}$, quadratic subfields and infinite degree, $K^{(2)} = K^{(2)}_{ab}$, and
    Checcoli's bounded-exponent criterion over arbitrary number fields.
-/

public section

open IntermediateField IsDedekindDomain Module NumberField
open scoped DirectSum NumberField Polynomial

namespace Papers.arxiv_2310_11337

/-! ### 1. Prime-Power Cyclic Quotients and the Three-Way Characterization of $K^{(d)}_{ab}$ -/

section AbelianThreeWay

/-- If `d ≥ 1`, `M / K` is a finite Galois subextension of `boundedDegreeCompositum K Ω d`, and
`Gal(M/K) ⧸ H` is a cyclic group of prime-power order `p ^ k`, then `p ^ k ≤ d`. -/
theorem card_le_of_isCyclic_quotient_of_prime_pow
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {d : ℕ} (hd : 1 ≤ d) {M : IntermediateField K Ω} [FiniteDimensional K M] [IsGalois K M]
    (hM : M ≤ boundedDegreeCompositum K Ω d) (H : Subgroup Gal(M/K)) [H.Normal]
    [IsCyclic (Gal(M/K) ⧸ H)] {p k : ℕ} (hp : p.Prime)
    (hcard : Nat.card (Gal(M/K) ⧸ H) = p ^ k) :
    p ^ k ≤ d := by
  by_cases hk : k = 0
  · subst hk
    simpa using hd
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := Gal(M/K) ⧸ H)
  have hz_ord : orderOf z = p ^ k := by
    rw [← Nat.card_zpowers z, show Subgroup.zpowers z = ⊤ from eq_top_iff.mpr fun g _ ↦ hz g,
      Subgroup.card_top, hcard]
  obtain ⟨n, N, _, _, hMN, S, _, hEcard, Φ, hΦ_inj⟩ :=
    exists_normal_perm_embedding_of_le_boundedDegreeCompositum hM
  let π : Gal(N/K) →* (Gal(M/K) ⧸ H) :=
    (QuotientGroup.mk' H).comp (IntermediateField.inclusion hMN).restrictNormalHom
  have hπ_surj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective H).comp
      (IntermediateField.inclusion hMN).restrictNormalHom_surjective
  obtain ⟨x₀, hx₀⟩ := hπ_surj z
  let c : ℕ := ordCompl[p] (orderOf x₀)
  let y : Gal(N/K) := x₀ ^ c
  have hord_x₀_pos : 0 < orderOf x₀ := orderOf_pos x₀
  have hcop : Nat.Coprime c (p ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_ordCompl hp hord_x₀_pos.ne').symm
  have hπy_ord : orderOf (π y) = p ^ k := by
    rw [show π y = z ^ c by simp [y, hx₀], orderOf_pow, hz_ord, hcop.symm.gcd_eq_one,
      Nat.div_one]
  have hy_ord_eq : orderOf y = p ^ ((orderOf x₀).factorization p) := by
    rw [orderOf_pow]
    have hsplit : orderOf x₀ =
        p ^ ((orderOf x₀).factorization p) * ordCompl[p] (orderOf x₀) :=
      (Nat.ordProj_mul_ordCompl_eq_self (orderOf x₀) p).symm
    have hdvd_c : c ∣ orderOf x₀ := Nat.ordCompl_dvd (orderOf x₀) p
    rw [Nat.gcd_eq_right hdvd_c]
    exact Nat.div_eq_of_eq_mul_left (Nat.ordCompl_pos p hord_x₀_pos.ne') hsplit
  have hp_pow_le_each : ∀ i : Fin n, orderOf (Φ y i) ≤ d := fun i ↦ by
    let _ := Fintype.ofFinite (S i)
    have hdvd_i : orderOf (Φ y i) ∣ orderOf y :=
      orderOf_dvd_of_pow_eq_one (by
        rw [← Pi.pow_apply, ← map_pow, pow_orderOf_eq_one, map_one, Pi.one_apply])
    have hdvd_pow : orderOf (Φ y i) ∣ p ^ ((orderOf x₀).factorization p) :=
      hy_ord_eq ▸ hdvd_i
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pow
    rw [hb]
    cases b with
    | zero => simpa using hd
    | succ m =>
      have hne_pow : (Φ y i) ^ (p ^ m) ≠ 1 := by
        intro h1
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rw [hb] at hdvd
        have hle := Nat.le_of_dvd (pow_pos hp.pos m) hdvd
        have hlt : p ^ m < p ^ (m + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self m)
        omega
      have hper : (Φ y i) ^ (p ^ (m + 1)) = 1 := by rw [← hb, pow_orderOf_eq_one]
      have hex : ∃ w : S i, ((Φ y i) ^ (p ^ m)) w ≠ w := by
        by_contra hall
        push Not at hall
        exact hne_pow (Equiv.ext hall)
      obtain ⟨w, hw⟩ := hex
      have hmin : Function.minimalPeriod (Φ y i) w = p ^ (m + 1) := by
        have : Fact p.Prime := ⟨hp⟩
        refine Function.minimalPeriod_eq_prime_pow ?_ ?_
        · simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hw
        · simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hper]
      calc p ^ (m + 1)
          = Function.minimalPeriod (Φ y i) w := hmin.symm
        _ ≤ Fintype.card (S i) := Function.minimalPeriod_le_card
        _ = Nat.card (S i) := (Nat.card_eq_fintype_card).symm
        _ ≤ d := hEcard i
  have hy_pow_d : ∃ m : ℕ, p ^ m ≤ d ∧ y ^ (p ^ m) = 1 := by
    have hmax : ∀ i : Fin n, ∃ b : ℕ, orderOf (Φ y i) = p ^ b ∧ p ^ b ≤ d := fun i ↦ by
      have hdvd : orderOf (Φ y i) ∣ p ^ ((orderOf x₀).factorization p) := by
        rw [← hy_ord_eq]
        exact orderOf_dvd_of_pow_eq_one (by
          rw [← Pi.pow_apply, ← map_pow, pow_orderOf_eq_one, map_one, Pi.one_apply])
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨b, hb, hb ▸ hp_pow_le_each i⟩
    choose b hb_eq hb_le using hmax
    let B : ℕ := Finset.univ.sup b
    refine ⟨B, ?_, ?_⟩
    · by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne b
        dsimp only [B]
        rw [hi₀]
        exact hb_le i₀
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hB0 : B = 0 := by simp [B, hne]
        simpa [hB0] using hd
    · apply hΦ_inj
      rw [map_pow, map_one]
      ext1 i
      rw [Pi.pow_apply, Pi.one_apply]
      have hbi : b i ≤ B := Finset.le_sup (Finset.mem_univ i)
      obtain ⟨r, hr⟩ : p ^ b i ∣ p ^ B := Nat.pow_dvd_pow p hbi
      rw [hr, pow_mul, ← hb_eq i, pow_orderOf_eq_one, one_pow]
  obtain ⟨B, hB_le, hyB⟩ := hy_pow_d
  have hπyB : (π y) ^ (p ^ B) = 1 := by rw [← map_pow, hyB, map_one]
  have hdvd_B : p ^ k ∣ p ^ B := hπy_ord ▸ orderOf_dvd_of_pow_eq_one hπyB
  exact (Nat.le_of_dvd (pow_pos hp.pos B) hdvd_B).trans hB_le

/-- Every finite or infinite abelian Galois intermediate field `F ≤ boundedDegreeCompositum K Ω d`
lies in `boundedAbelianCompositum K Ω d`. -/
theorem le_boundedAbelianCompositum_of_isAbelianGalois_of_le_boundedDegreeCompositum
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    {d : ℕ} (F : IntermediateField K Ω) [IsAbelianGalois K F]
    (hF : F ≤ boundedDegreeCompositum K Ω d) :
    F ≤ boundedAbelianCompositum K Ω d := by
  classical
  rcases eq_or_ne d 0 with rfl | hd0
  · have hbot : boundedDegreeCompositum K Ω 0 = ⊥ := by
      refine le_antisymm ?_ bot_le
      rw [boundedDegreeCompositum_def]
      refine sSup_le fun E ⟨hfin, hle⟩ ↦ ?_
      have : FiniteDimensional K E := hfin
      have hpos : 0 < Module.finrank K E := Module.finrank_pos
      omega
    exact (hF.trans hbot.le).trans bot_le
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  rw [eq_sSup_le_and_finiteDimensional_and_isGalois F]
  refine sSup_le fun M ⟨hMF, hMfin, hMgal⟩ ↦ ?_
  have : FiniteDimensional K M := hMfin
  have : IsGalois K M := hMgal
  have : IsAbelianGalois K M := IsAbelianGalois.of_algHom (IntermediateField.inclusion hMF)
  let _ : CommGroup Gal(M/K) := { (inferInstance : Group Gal(M/K)) with mul_comm := mul_comm' }
  have hM_le : M ≤ boundedDegreeCompositum K Ω d := hMF.trans hF
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (G := Additive Gal(M/K))
  let π : ∀ i : ι, Gal(M/K) →* Multiplicative (ZMod (p i ^ e i)) := fun i ↦
    MonoidHom.comp
      { toFun := fun f ↦ Multiplicative.ofAdd (f i)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
      (MulEquiv.toAdditiveLeft.symm φ).toMonoidHom
  have hπ_surj : ∀ i, Function.Surjective (π i) := fun i x ↦ by
    let f : ⨁ j : ι, ZMod (p j ^ e j) := DirectSum.of (fun j : ι ↦ ZMod (p j ^ e j)) i x.toAdd
    obtain ⟨g, hg⟩ := φ.surjective f
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd (φ g i) = x
    dsimp only [f] at hg
    rw [hg, DirectSum.of_eq_same]
    exact _root_.ofAdd_toAdd x
  have hker_inf : (⨅ i : ι, (π i).ker) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_iInf] at hg
    have hg0 : φ (Additive.ofMul g) = 0 := by
      ext i
      have hgi := hg i
      rw [MonoidHom.mem_ker] at hgi
      change Multiplicative.ofAdd (φ (Additive.ofMul g) i) = 1 at hgi
      exact Multiplicative.ofAdd.injective hgi
    exact Additive.ofMul.injective (φ.injective (hg0.trans (map_zero φ).symm))
  have hfix : (⨆ i : ι, fixedField (π i).ker).fixingSubgroup = ⊥ := by
    rw [← le_bot_iff, ← hker_inf]
    exact le_iInf fun i ↦ by
      simpa [fixingSubgroup_fixedField] using
        fixingSubgroup_le (le_iSup (fun j ↦ fixedField (π j).ker) i)
  have htop : (⨆ i : ι, fixedField (π i).ker) = (⊤ : IntermediateField K M) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⨆ i : ι, fixedField (π i).ker), hfix,
      fixedField_bot]
  let B : IntermediateField K M :=
    { (boundedAbelianCompositum K Ω d).toSubfield.comap M.val.toRingHom with
      algebraMap_mem' := fun _ ↦ by simp }
  have hleB : (⊤ : IntermediateField K M) ≤ B := by
    rw [← htop]
    refine iSup_le fun i ↦ ?_
    let H := (π i).ker
    have : H.Normal := inferInstance
    let qEquiv : Gal(M/K) ⧸ H ≃* Multiplicative (ZMod (p i ^ e i)) :=
      QuotientGroup.quotientKerEquivOfSurjective (π i) (hπ_surj i)
    have : IsCyclic (Gal(M/K) ⧸ H) := qEquiv.isCyclic.mpr inferInstance
    have hp_pos : 0 < p i ^ e i := pow_pos (hp i).pos (e i)
    have : Fact (0 < p i ^ e i) := ⟨hp_pos⟩
    have hq_card : Nat.card (Gal(M/K) ⧸ H) = p i ^ e i := by
      rw [Nat.card_congr qEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hle_d : p i ^ e i ≤ d :=
      card_le_of_isCyclic_quotient_of_prime_pow hd hM_le H (hp i) hq_card
    let E_i : IntermediateField K Ω := (fixedField H).map M.val
    let eqv_i : fixedField H ≃ₐ[K] E_i := (fixedField H).equivMap M.val
    have : IsAbelianGalois K E_i := IsAbelianGalois.of_algHom eqv_i.symm.toAlgHom
    have : FiniteDimensional K E_i := eqv_i.toLinearEquiv.finiteDimensional
    have hdeg_i : Module.finrank K E_i ≤ d := by
      rw [← eqv_i.toLinearEquiv.finrank_eq, finrank_eq_fixingSubgroup_index,
        fixingSubgroup_fixedField, Subgroup.index_eq_card]
      exact hq_card.le.trans hle_d
    intro y hy
    exact le_boundedAbelianCompositum E_i hdeg_i ⟨y, hy, rfl⟩
  intro x hx
  exact hleB (mem_top : (⟨x, hx⟩ : M) ∈ (⊤ : IntermediateField K M))

/-- **Three-way characterization (compositum of all abelian subfields of `K^{(d)}`)**:
`boundedAbelianCompositum K Ω d` equals the compositum of all abelian Galois subextensions of `K`
contained in `boundedDegreeCompositum K Ω d`. -/
theorem boundedAbelianCompositum_eq_sSup_isAbelianGalois
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Normal K Ω] (d : ℕ) :
    boundedAbelianCompositum K Ω d =
      sSup {F : IntermediateField K Ω |
        IsAbelianGalois K F ∧ F ≤ boundedDegreeCompositum K Ω d} := by
  refine le_antisymm (sSup_le_sSup fun E ⟨hEab, _, hEdeg⟩ ↦
      ⟨hEab, (le_boundedDegreeCompositum E hEdeg)⟩)
     (sSup_le fun F ⟨hFab, hFle⟩ ↦
      have : IsAbelianGalois K F := hFab
      le_boundedAbelianCompositum_of_isAbelianGalois_of_le_boundedDegreeCompositum F hFle)

/-- **Three-way characterization (maximal abelian subextension `K^{(d)} ∩ K^{ab}`)**:
`boundedAbelianCompositum K Ω d` equals
`boundedDegreeCompositum K Ω d ⊓ maximalAbelianExtension`. -/
theorem boundedAbelianCompositum_eq_inf_maximalAbelianExtension
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Normal K Ω] (d : ℕ) :
    boundedAbelianCompositum K Ω d =
      boundedDegreeCompositum K Ω d ⊓ TauCeti.maximalAbelianExtension K Ω := by
  refine le_antisymm
    (le_inf (boundedAbelianCompositum_le_boundedDegreeCompositum d)
      (boundedAbelianCompositum_le_maximalAbelianExtension d)) ?_
  have hFab : IsAbelianGalois K
      ↥(boundedDegreeCompositum K Ω d ⊓ TauCeti.maximalAbelianExtension K Ω) :=
    TauCeti.le_maximalAbelianExtension_iff.mp inf_le_right
  exact le_boundedAbelianCompositum_of_isAbelianGalois_of_le_boundedDegreeCompositum _
    inf_le_left

end AbelianThreeWay

/-! ### 2. Quadratic Subfields, `K^{(2)} = K^{(2)}_{ab}`, Infinite Degree, and Checcoli–Zannier -/

section DegreeTwoAndCheccoli

private lemma isAbelianGalois_of_finrank_le_two
    {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (hdeg : Module.finrank K E ≤ 2) :
    IsAbelianGalois K E := by
  have hpos : 0 < Module.finrank K E := Module.finrank_pos
  have hle : Module.finrank K E = 1 ∨ Module.finrank K E = 2 := by omega
  rcases hle with h1 | h2
  · have hbot : (⊥ : IntermediateField K E) = ⊤ :=
      IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr h1
    let e : K ≃ₐ[K] E :=
      (IntermediateField.botEquiv K E).symm.trans
        ((IntermediateField.equivOfEq hbot).trans IntermediateField.topEquiv)
    have : Normal K E := Normal.of_algEquiv e
    have : IsGalois K E := ⟨⟩
    have hcard : Nat.card Gal(E/K) = 1 := by
      rw [IsGalois.card_aut_eq_finrank, h1]
    let _ := Fintype.ofFinite Gal(E/K)
    rw [Nat.card_eq_fintype_card] at hcard
    have hsub : Subsingleton Gal(E/K) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have : IsMulCommutative Gal(E/K) := .of_comm fun σ τ ↦ Subsingleton.elim _ _
    exact {}
  · obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
    have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
    let P : K[X] := minpoly K α
    have hP_deg : P.natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank hα_int, hα, finrank_top', h2]
    have hroot_α : (P.map (algebraMap K E)).IsRoot α := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_α
    have hQ_deg : Q.natDegree ≤ 1 := by
      have hP_map_ne : P.map (algebraMap K E) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero hα_int)
      have hX_ne : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero α
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_map_ne (by rw [hQ, h0, mul_zero])
      have hsum := Polynomial.natDegree_mul hX_ne hQ_ne
      rw [← hQ, Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective, hP_deg,
        Polynomial.natDegree_X_sub_C] at hsum
      omega
    have hP_spl : (P.map (algebraMap K E)).Splits := by
      rw [hQ]
      exact (Polynomial.Splits.X_sub_C α).mul (Polynomial.Splits.of_natDegree_le_one hQ_deg)
    have hsplit : P.IsSplittingField K E := by
      refine isSplittingField_iff_intermediateField.mpr ⟨hP_spl, ?_⟩
      refine eq_top_iff.mpr ?_
      rw [← hα, IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin K _
        (Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hα_int, minpoly.aeval K α⟩)
    have : Normal K E := Normal.of_isSplittingField P
    have : IsGalois K E := ⟨⟩
    have hcard : Nat.card Gal(E/K) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
    have : IsCyclic Gal(E/K) := isCyclic_of_prime_card hcard
    exact {}

/-- In characteristic zero, `boundedDegreeCompositum K Ω 2` coincides with
`boundedAbelianCompositum K Ω 2`: every extension of degree at most `2` is abelian Galois. -/
theorem boundedDegreeCompositum_two_eq_boundedAbelianCompositum_two
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] :
    boundedDegreeCompositum K Ω 2 = boundedAbelianCompositum K Ω 2 := by
  refine le_antisymm ?_ (boundedAbelianCompositum_le_boundedDegreeCompositum 2)
  rw [boundedDegreeCompositum_def]
  refine sSup_le fun E ⟨hfin, hdeg⟩ ↦ ?_
  have : FiniteDimensional K E := hfin
  have : IsAbelianGalois K E := isAbelianGalois_of_finrank_le_two hdeg
  exact le_boundedAbelianCompositum E hdeg

/-- For `d ≥ 2`, `ℚ(√n ; n ∈ ℤ)` embeds inside `K^{(d)}_{ab}` (and hence inside `K^{(d)}`). -/
theorem adjoin_sqrt_le_boundedAbelianCompositum
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {d : ℕ} (hd : 2 ≤ d) :
    IntermediateField.adjoin ℚ {r : Ω | ∃ n : ℤ, r ^ 2 = (n : Ω)} ≤
      (boundedAbelianCompositum K Ω d).restrictScalars ℚ := by
  rw [IntermediateField.adjoin_le_iff]
  rintro r ⟨n, hn⟩
  change r ∈ boundedAbelianCompositum K Ω d
  have hroot : Polynomial.aeval r (Polynomial.X ^ 2 - Polynomial.C (n : K)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_intCast, hn, sub_self]
  have hr_int : IsIntegral K r := ⟨Polynomial.X ^ 2 - Polynomial.C (n : K),
    Polynomial.monic_X_pow_sub_C (n : K) (by norm_num), hroot⟩
  have hfin : FiniteDimensional K K⟮r⟯ := IntermediateField.adjoin.finiteDimensional hr_int
  have hmin_dvd : minpoly K r ∣ Polynomial.X ^ 2 - Polynomial.C (n : K) :=
    minpoly.dvd K r hroot
  have hdeg2 : Module.finrank K K⟮r⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hr_int]
    exact (Polynomial.natDegree_le_of_dvd hmin_dvd
      (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _)).trans (by compute_degree!)
  have : IsAbelianGalois K K⟮r⟯ := isAbelianGalois_of_finrank_le_two hdeg2
  exact le_boundedAbelianCompositum K⟮r⟯ (hdeg2.trans hd) (mem_adjoin_simple_self K r)

private lemma notMem_numberField_of_unramified_sqrt {Ω : Type*} [Field Ω]
    (M : Type*) [Field M] [NumberField M] (ι : M →+* Ω)
    {p : ℕ} (hp : p.Prime) (hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr M)
    {r : Ω} (hr : r ^ 2 = (p : Ω)) : r ∉ Set.range ι := by
  rintro ⟨rM, hrM⟩
  have : Fact p.Prime := ⟨hp⟩
  have hunr : Algebra.IsUnramifiedIn (𝓞 M) (Ideal.span {(p : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn M (𝓞 M)
      (Nat.prime_iff_prime_int.mp hp)).mp hp_dvd
  obtain ⟨v, hv⟩ := NumberField.nonempty_primesOverNat M p
  have hv_lies : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hv
  have hval_p : idealVal v (p : 𝓞 M) = 1 :=
    (idealVal_natCast_eq_ramificationIdxNat v p).trans
      ((ramificationIdxNat_of_mem hv).trans
        (Algebra.IsUnramifiedIn.ramificationIdx_eq_one hunr hv_lies))
  obtain ⟨u, d, hd_mem, hrd⟩ := IsFractionRing.div_surjective (A := 𝓞 M) rM
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have hdM0 : (d : M) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
  have heq_sq : (p : 𝓞 M) * d ^ 2 = u ^ 2 := by
    apply RingOfIntegers.ext
    have hM_sq : rM ^ 2 = (p : M) := ι.injective (by
      rw [map_pow, hrM, hr, map_natCast])
    have hu_eq : rM * (d : M) = (u : M) := by rw [← hrd, div_mul_cancel₀ _ hdM0]
    calc ((p : 𝓞 M) * d ^ 2 : M)
        = (p : M) * (d : M) ^ 2 := by push_cast; rfl
      _ = (rM * (d : M)) ^ 2 := by rw [← hM_sq]; ring
      _ = (u : M) ^ 2 := by rw [hu_eq]
      _ = ((u ^ 2 : 𝓞 M) : M) := by push_cast; rfl
  have hval := congrArg (idealVal v) heq_sq
  rw [idealVal_mul v (Nat.cast_ne_zero.mpr hp.ne_zero) (pow_ne_zero 2 hd0), hval_p,
    idealVal_pow, idealVal_pow] at hval
  omega

/-- When `d ≥ 2`, `K` is a number field, and `Ω / K` is algebraically closed, `K^{(d)}_{ab}`
has infinite degree over both `K` and `ℚ` (and consequently so does `K^{(d)}`). -/
theorem not_finiteDimensional_boundedAbelianCompositum
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {d : ℕ} (hd : 2 ≤ d) :
    ¬ FiniteDimensional K (boundedAbelianCompositum K Ω d) ∧
      ¬ FiniteDimensional ℚ (boundedAbelianCompositum K Ω d) := by
  have hnotK : ¬ FiniteDimensional K (boundedAbelianCompositum K Ω d) := by
    intro hfin
    let M := boundedAbelianCompositum K Ω d
    have : NumberField M := NumberField.of_module_finite K M
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes ((NumberField.discr M).natAbs + 1)
    have hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr M := fun hdiv ↦ by
      have hne : (NumberField.discr M).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero M)
      have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Int.natCast_dvd.mp hdiv)
      omega
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C (p : Ω)).degree ≠ 0 := by
      have h2 : (Polynomial.X ^ 2 - Polynomial.C (p : Ω)).natDegree = 2 := by compute_degree!
      rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _), h2]
      simp
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (p : Ω)) hdeg
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    have hr_mem : r ∈ M :=
      adjoin_sqrt_le_boundedAbelianCompositum hd
        (IntermediateField.subset_adjoin ℚ _ ⟨(p : ℤ), by simpa using hr⟩)
    exact notMem_numberField_of_unramified_sqrt M M.val.toRingHom hp hp_dvd hr ⟨⟨r, hr_mem⟩, rfl⟩
  refine ⟨hnotK, fun hfinQ ↦ hnotK ?_⟩
  exact Module.Finite.of_restrictScalars_finite ℚ K (boundedAbelianCompositum K Ω d)

/-- When `d ≥ 2`, `K` is a number field, and `Ω / K` is algebraically closed, `K^{(d)}` has
infinite degree over both `K` and `ℚ`. -/
theorem not_finiteDimensional_boundedDegreeCompositum
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {d : ℕ} (hd : 2 ≤ d) :
    ¬ FiniteDimensional K (boundedDegreeCompositum K Ω d) ∧
      ¬ FiniteDimensional ℚ (boundedDegreeCompositum K Ω d) := by
  have hsub := boundedAbelianCompositum_le_boundedDegreeCompositum (k := K) (Ω := Ω) d
  have hnot := not_finiteDimensional_boundedAbelianCompositum (K := K) (Ω := Ω) hd
  refine ⟨fun hfin ↦ hnot.1 ?_, fun hfinQ ↦ hnot.2 ?_⟩
  · exact Module.Finite.of_injective (IntermediateField.inclusion hsub).toLinearMap
      (IntermediateField.inclusion_injective hsub)
  · exact Module.Finite.of_injective
      ((IntermediateField.inclusion hsub).toLinearMap.restrictScalars ℚ)
      (IntermediateField.inclusion_injective hsub)

/-- **Checcoli–Zannier Galois criterion**: an abelian extension `F / K` lies in `K^{(d)}_{ab}` for
some `d ≥ 1` if and only if `Gal(F/K)` has finite exponent. -/
theorem checcoli_zannier_boundedAbelianCompositum_iff
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (F : IntermediateField K Ω) :
    (IsAbelianGalois K F ∧ ∃ e : ℕ, Monoid.HasBoundedExponent Gal(F/K) e) ↔
      ∃ d : ℕ, 1 ≤ d ∧ F ≤ boundedAbelianCompositum K Ω d := by
  rw [← TauCeti.le_maximalAbelianExtension_iff (K := K) (Ω := Ω) (E := F)]
  exact IntermediateField.exists_le_boundedAbelianCompositum_iff F

end DegreeTwoAndCheccoli

end Papers.arxiv_2310_11337
