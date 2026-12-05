module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymur Bavula, "The minimal primes of
   localizations of rings", arXiv:2312.17299 (arXiv:2312.17299v1),
   https://arxiv.org/abs/2312.17299v1, DOI: https://doi.org/10.1016/j.jpaa.2024.107776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_17299.CenterCounterexampleAlg
public import Papers.arxiv_2312_17299.CenterRegularCriteria

/-!
# Central Localization Splitting and Minimal Primes of $R_\mathfrak{q}$ (`arXiv:2312.17299v1`)

Corollary  (`main.tex:2873-2899`) from V. V. Bavula, *The minimal primes of
localizations of rings* (`arXiv:2312.17299v1`), establishing the semisimple product splitting of
$\mathcal{C}_{Z(R)}^{-1} R$ and its center $Q(Z(R)) \simeq \prod_{\mathfrak{q} \in \min(Z(R))}
Z(R)_\mathfrak{q}$ into central algebras over fields, together with the semiprimeness and sharp
minimal-prime characterization of each factor $R_\mathfrak{q}$. This module also publicly
re-exports `CenterLocalization`, `CenterCounterexampleAlg`, and `CenterRegularCriteria`.

## Main declarations

`numeratorRingHom_centerRegularImage_injective`,
`minimalPrimes_centerPrimeLocalization_eq_image_minDisjoint`,
`localizationAtPrimeToCenterPrimeCenterHom`,
`isField_localizationAtPrime_of_mem_minimalPrimes_center`, `centerTotalRingOfFractionsEquivPi`,
`centerRegularMemCenterPrime`, `centerRegularToCenterPrimeHom`,
`centerRegularToCenterPrimeHom_oreDiv`,
`centerRegularLocalizationEquivPi`, `centerCenterRegularLocalizationEquiv`,
`centerCenterRegularLocalizationEquivPi`, `isSemiprimeRing_centerPrimeLocalization`,
`minDisjoint_centerPrimeComplSubmonoid_eq`, `minimalPrimes_centerPrimeLocalization_eq_fiber`,
`ncard_minimalPrimes_centerPrimeLocalization_bounds`,
`localizationAtPrimeEquivCenterPrimeLocalizationCenter`.

## Formalization notes

In Corollary (3) (`main.tex:2882`), for $\mathfrak{p} \in \min(R)$ with
$\mathfrak{p} \cap Z(R) \neq \mathfrak{q}$, $\mathfrak{p}_\mathfrak{q} = R_\mathfrak{q} \notin
\min(R_\mathfrak{q})$ (disproved on $\mathbb{Q} \times \mathbb{Q}$ in `ErrataDisproofs.lean`); the
sharp minimal prime set is $\{\mathfrak{p}_\mathfrak{q} \mid \mathfrak{p} \in \min(R,
S_\mathfrak{q})\} = \{\mathfrak{p}_\mathfrak{q} \mid \mathfrak{p} \in \min(R),\, \mathfrak{p} \cap
Z(R) = \mathfrak{q}\}$ (`minimalPrimes_centerPrimeLocalization_eq_fiber`).
-/

public noncomputable section
namespace Papers.arxiv_2312_17299
open scoped nonZeroDivisors Papers.arxiv_2312_17299
open OreLocalization

local instance instIsPrimeMinimalPrimeValCmp {A : Type*} [CommSemiring A]
    (q : minimalPrimes A) : q.1.IsPrime := q.2.isPrime

private def centerPiEquiv {ι : Type*} (A : ι → Type*) [∀ i, Ring (A i)] :
    Subring.center (∀ i, A i) ≃+* ∀ i, Subring.center (A i) where
  toFun f i := ⟨f.1 i, Subring.mem_center_iff.mpr fun x ↦ by
    classical
    have h := congr_fun (Subring.mem_center_iff.mp f.2 (Function.update 0 i x)) i
    simpa only [Pi.mul_apply, Function.update_self] using h⟩
  invFun g := ⟨fun i ↦ (g i).1, Subring.mem_center_iff.mpr fun f ↦
    funext fun i ↦ Subring.mem_center_iff.mp (g i).2 (f i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma ore_exists_rep {R : Type*} [Ring R] {S : Submonoid R} [OreSet S] (x : R[S⁻¹]) :
    ∃ p : R × S, x = p.1 /ₒ p.2 := by
  induction x using OreLocalization.ind with
  | _ r s => exact ⟨(r, s), rfl⟩

private lemma oreDiv_mul_denom_one {R : Type*} [Ring R] {S : Submonoid R} [OreSet S]
    (hcomm : ∀ s ∈ S, ∀ r : R, r * s = s * r) (a : R) (s : S) :
    (a /ₒ s) * ((s : R) /ₒ 1) = a /ₒ 1 := by
  have h1 : ((s : R) /ₒ s : R[S⁻¹]) = 1 := OreLocalization.div_eq_one' s.2
  calc
    (a /ₒ s) * ((s : R) /ₒ 1) = (a * s) /ₒ (1 * s) :=
      oreDiv_mul_oreDiv_of_central hcomm a (s : R) s 1
    _ = (a * s) /ₒ (s * 1) := by rw [one_mul, mul_one]
    _ = (a /ₒ 1) * ((s : R) /ₒ s) := (oreDiv_mul_oreDiv_of_central hcomm a (s : R) 1 s).symm
    _ = a /ₒ 1 := by rw [h1, mul_one]

private lemma ideal_exists_mem_of_prod_mem' {A ι : Type*} [CommSemiring A] {P : Ideal A}
    (hP : P.IsPrime) {s : Finset ι} {f : ι → A} (hmem : (∏ i ∈ s, f i) ∈ P) :
    ∃ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso; rw [Finset.prod_empty] at hmem
    exact hP.ne_top (P.eq_top_of_isUnit_mem hmem isUnit_one)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hmem
    rcases hP.mem_or_mem hmem with hfa | hprod
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · rcases ih hprod with ⟨i, hi, hfi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

section GeneralRingResults
variable {R : Type*} [Ring R]

/-- Corollary (1a): when $\mathcal{C}_{Z(R)} \subseteq \mathcal{C}_R$, the
canonical map $R \to \mathcal{C}_{Z(R)}^{-1} R$ is injective. -/
theorem numeratorRingHom_centerRegularImage_injective (hC : centerRegularImage R ≤ R⁰) :
    Function.Injective (numeratorRingHom : R →+* R[(centerRegularImage R)⁻¹]) :=
  OreLocalization.numeratorHom_inj
    (fun _ hs _ hmul ↦ (mem_nonZeroDivisors_iff.mp (hC hs)).1 _ hmul)

/-- General minimal-prime characterization of $R_\mathfrak{q}$: $\min(R_\mathfrak{q}) =
\{\mathfrak{p}_\mathfrak{q} \mid \mathfrak{p} \in \min(R, S_\mathfrak{q})\}$. -/
theorem minimalPrimes_centerPrimeLocalization_eq_image_minDisjoint
    (q : Ideal (Subring.center R)) [q.IsPrime] :
    (⊥ : TwoSidedIdeal (CenterPrimeLocalization R q)).minimalPrimes =
      localizeAtCenterPrime q '' minDisjoint R (centerPrimeComplSubmonoid q) := by
  ext Q; refine ⟨fun hQ ↦ ?_, ?_⟩
  · have hQprime := TwoSidedIdeal.isPrime_of_mem_minimalPrimes hQ
    let Pc := contractTwoSidedIdeal (centerPrimeComplSubmonoid q) Q
    have hPcPrime : Pc.IsPrime := contractTwoSidedIdeal_isPrime_of_respectsIdealStructure
      (respectsIdealStructure_centerPrimeComplSubmonoid q) hQprime
    obtain ⟨P, hPmin, hPPc⟩ := TwoSidedIdeal.exists_mem_minimalPrimes_le hPcPrime bot_le
    have hdisj : Disjoint (P : Set R) (centerPrimeComplSubmonoid q : Set R) := by
      rw [Set.disjoint_left]; intro s hsP hsS
      have hsQ : numeratorRingHom (S := centerPrimeComplSubmonoid q) s ∈ Q :=
        mem_contractTwoSidedIdeal_iff.mp (hPPc hsP)
      rcases isUnit_numeratorRingHom_of_mem q ⟨s, hsS⟩ with ⟨u, hu⟩
      refine hQprime.ne_top ?_
      rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal]
      have h1 : (u : CenterPrimeLocalization R q) * ↑u⁻¹ ∈ Q := Q.mul_mem_right _ _ (hu ▸ hsQ)
      rwa [Units.mul_inv] at h1
    have hleQ : localizeAtCenterPrime q P ≤ Q := by
      rw [← localizeAtCenterPrime_contractTwoSidedIdeal q Q]
      exact localizeAtCenterPrime_mono q hPPc
    have hPprimeQ := localizeAtCenterPrime_isPrime_of_disjoint
      (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hPmin) hdisj
    exact ⟨P, mem_minDisjoint_iff.mpr ⟨hPmin, hdisj⟩,
      (le_antisymm hleQ (hQ.2 ⟨hPprimeQ, bot_le⟩ hleQ))⟩
  · rintro ⟨P, hP, rfl⟩
    have hPprime := isPrime_of_mem_minDisjoint hP
    have hdisj := disjoint_of_mem_minDisjoint hP
    refine ⟨⟨localizeAtCenterPrime_isPrime_of_disjoint hPprime hdisj, bot_le⟩, fun Q hQ hle ↦ ?_⟩
    let Qc := contractTwoSidedIdeal (centerPrimeComplSubmonoid q) Q
    have hQcPrime : Qc.IsPrime := contractTwoSidedIdeal_isPrime_of_respectsIdealStructure
      (respectsIdealStructure_centerPrimeComplSubmonoid q) hQ.1
    have hQc_le : Qc ≤ P := by
      have hmono := contractTwoSidedIdeal_mono (centerPrimeComplSubmonoid q) hle
      rwa [contractTwoSidedIdeal_localizeAtCenterPrime,
        saturateTwoSidedIdeal_eq_self_of_central (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs)
          hPprime hdisj] at hmono
    have hEq : Qc = P := le_antisymm hQc_le ((mem_minimalPrimes_of_mem_minDisjoint hP).2
      ⟨hQcPrime, bot_le⟩ hQc_le)
    rw [← localizeAtCenterPrime_contractTwoSidedIdeal q Q]
    exact localizeAtCenterPrime_mono q hEq.ge

private def centerToCenterPrimeCenterHom
    (q : Ideal (Subring.center R)) [q.IsPrime] :
    Subring.center R →+* Subring.center (CenterPrimeLocalization R q) :=
  ((numeratorRingHom (S := centerPrimeComplSubmonoid q)).comp
    (Subring.center R).subtype).codRestrict (Subring.center _) fun z ↦
    Subring.mem_center_iff.mpr fun w ↦ (numeratorRingHom_center_comm q z w).symm

private lemma centerToCenterPrimeCenterHom_isUnit
    (q : Ideal (Subring.center R)) [q.IsPrime] (y : q.primeCompl) :
    IsUnit (centerToCenterPrimeCenterHom q y) :=
  isUnit_in_center_of_isUnit
    (u := (isUnit_numeratorRingHom_of_mem q
      ⟨(y.1 : R), mem_centerPrimeComplSubmonoid_iff.mpr ⟨y.1, y.2, rfl⟩⟩).unit)
    (centerToCenterPrimeCenterHom q y.1).2

/-- Canonical ring homomorphism $Z(R)_\mathfrak{q} \to Z(R_\mathfrak{q})$ for any prime
$\mathfrak{q}$ of $Z(R)$. -/
def localizationAtPrimeToCenterPrimeCenterHom (q : Ideal (Subring.center R)) [q.IsPrime] :
    Localization.AtPrime q →+* Subring.center (CenterPrimeLocalization R q) :=
  IsLocalization.lift (S := Localization.AtPrime q) (centerToCenterPrimeCenterHom_isUnit q)

variable (R) in
private def centerToCenterRegularCenterHom :
    Subring.center R →+* Subring.center (R[(centerRegularImage R)⁻¹]) :=
  ((numeratorRingHom (S := centerRegularImage R)).comp (Subring.center R).subtype).codRestrict
    (Subring.center _) fun z ↦ Subring.mem_center_iff.mpr fun w ↦ by
      induction w using OreLocalization.ind with
      | _ r s =>
        simp only [RingHom.comp_apply, Subring.coe_subtype, numeratorRingHom_apply]
        rw [oreDiv_mul_oreDiv_of_central (fun _ hs ↦ centerRegularImage_comm hs),
          oreDiv_mul_oreDiv_of_central (fun _ hs ↦ centerRegularImage_comm hs),
          one_mul, mul_one, Subring.mem_center_iff.mp z.2 r]

private lemma centerToCenterRegularCenterHom_isUnit
    (y : (Subring.center R)⁰) : IsUnit (centerToCenterRegularCenterHom R y) := by
  let s : centerRegularImage R := ⟨(y.1 : R), mem_centerRegularImage_iff.mpr ⟨y.1, y.2, rfl⟩⟩
  let u : (R[(centerRegularImage R)⁻¹])ˣ :=
    { val := numeratorRingHom (s : R)
      inv := (1 : R) /ₒ s
      val_inv := by
        rw [numeratorRingHom_apply]
        simpa only [OneMemClass.coe_one] using OreLocalization.mul_inv s 1
      inv_val := by
        rw [numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
        exact OreLocalization.div_eq_one' s.2 }
  exact isUnit_in_center_of_isUnit (u := u) (centerToCenterRegularCenterHom R y).2

/-- Corollary (2a): $\mathcal{C}_{Z(R)}^{-1} Z(R) \simeq
Z(\mathcal{C}_{Z(R)}^{-1} R)$. -/
def centerCenterRegularLocalizationEquiv (hC : centerRegularImage R ≤ R⁰) :
    Localization (Subring.center R)⁰ ≃+* Subring.center (R[(centerRegularImage R)⁻¹]) :=
  RingEquiv.ofBijective
    (IsLocalization.lift (S := Localization (Subring.center R)⁰)
      centerToCenterRegularCenterHom_isUnit) <| by
    let g := centerToCenterRegularCenterHom R
    have hinjR := numeratorRingHom_centerRegularImage_injective hC
    refine ⟨(IsLocalization.lift_injective_iff centerToCenterRegularCenterHom_isUnit).mpr fun x y ↦
        ⟨fun hxy ↦ congr_arg g (IsLocalization.injective (Localization (Subring.center R)⁰)
          (le_refl _) hxy),
         fun hgxy ↦ congr_arg (algebraMap _ _) (Subtype.ext (hinjR (congr_arg Subtype.val hgxy)))⟩,
      (IsLocalization.lift_surjective_iff centerToCenterRegularCenterHom_isUnit).mpr fun v ↦ ?_⟩
    rcases ore_exists_rep v.1 with ⟨⟨r, s⟩, hs⟩
    rcases mem_centerRegularImage_iff.mp s.2 with ⟨u, hu, hus⟩
    let s_u : centerRegularImage R := ⟨(u : R), mem_centerRegularImage_iff.mpr ⟨u, hu, rfl⟩⟩
    have hprod_val : (v * g u).1 = numeratorRingHom r := by
      change v.1 * numeratorRingHom (u : R) = numeratorRingHom r
      have hs' : s = s_u := Subtype.ext hus.symm
      rw [hs, hs', numeratorRingHom_apply, numeratorRingHom_apply]
      exact oreDiv_mul_denom_one (fun _ hs'' ↦ centerRegularImage_comm hs'') r s_u
    have hr_cent : r ∈ Subring.center R := Subring.mem_center_iff.mpr fun x ↦ hinjR <| by
      rw [map_mul, map_mul, ← hprod_val]
      exact Subring.mem_center_iff.mp (v * g u).2 (numeratorRingHom x)
    exact ⟨⟨⟨r, hr_cent⟩, ⟨u, hu⟩⟩, Subtype.ext hprod_val⟩
end GeneralRingResults

section CorollaryAC25Sep23
section SplittingAndFields
variable {R : Type*} [Ring R] [IsSemiprimeRing R]

private lemma isReduced_localizationAtPrime_center (q : Ideal (Subring.center R)) [q.IsPrime] :
    IsReduced (Localization.AtPrime q) := by
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj q.primeCompl x
  dsimp only at hsx
  cases n with
  | zero => exfalso; simp at hn
  | succ m =>
    have hpow : algebraMap (Subring.center R) (Localization.AtPrime q) (a ^ (m + 1)) = 0 := by
      have h := congr_arg (· ^ (m + 1)) hsx
      rw [mul_pow, hn, zero_mul, ← map_pow] at h
      exact h.symm
    obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q)
      (a ^ (m + 1))).mp hpow
    have hua : (u.1 * a) ^ (m + 1) = 0 := by
      rw [mul_pow, pow_succ u.1 m, mul_assoc, hu, mul_zero]
    have hua0 : u.1 * a = 0 := (isReduced_center_of_isSemiprimeRing R).eq_zero _ ⟨m + 1, hua⟩
    have ha0 : algebraMap (Subring.center R) (Localization.AtPrime q) a = 0 :=
      (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) a).mpr ⟨u, hua0⟩
    exact (IsLocalization.map_units (Localization.AtPrime q) s).mul_left_eq_zero.mp (hsx.trans ha0)

/-- Corollary (2b): for $\mathfrak{q} \in \min(Z(R))$, $Z(R)_\mathfrak{q}$ is a
field. -/
theorem isField_localizationAtPrime_of_mem_minimalPrimes_center
    {q : Ideal (Subring.center R)} [q.IsPrime] (hq : q ∈ minimalPrimes (Subring.center R)) :
    IsField (Localization.AtPrime q) := by
  have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime q)
    q (⊥ : Ideal (Subring.center R)) hq
  rw [Ideal.map_bot, IsLocalization.AtPrime.map_eq_maximalIdeal] at hrad
  have hbot : (⊥ : Ideal (Localization.AtPrime q)).radical = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨n, hxn⟩
    rw [Ideal.mem_bot] at hxn ⊢
    exact (isReduced_localizationAtPrime_center q).eq_zero x ⟨n, hxn⟩
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr (hrad.symm.trans hbot)

private lemma exists_orthogonal_center_elements
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    ∃ t : minimalPrimes (Subring.center R) → Subring.center R,
      (∀ q, t q ∉ q.1) ∧ (∀ p q, p ≠ q → t p ∈ q.1) ∧ (∀ p q, p ≠ q → t p * t q = 0) := by
  classical
  let hFinZ := minimalPrimes_center_finite hFin
  let sZ := hFinZ.toFinset
  have hex : ∀ q : minimalPrimes (Subring.center R),
      ∃ z : Subring.center R, z ∉ q.1 ∧ ∀ p : minimalPrimes (Subring.center R), p ≠ q → z ∈ p.1 :=
    fun q ↦ by
      have hw : ∀ p : sZ.erase q.1, ∃ w : Subring.center R, w ∈ p.1 ∧ w ∉ q.1 := fun p ↦ by
        have hp_min : p.1 ∈ minimalPrimes (Subring.center R) :=
          hFinZ.mem_toFinset.mp (Finset.mem_of_mem_erase p.2)
        have hnot_le : ¬ (p.1 : Set (Subring.center R)) ⊆ q.1 := fun hle ↦
          (Finset.ne_of_mem_erase p.2) (le_antisymm hle (q.2.2 ⟨hp_min.isPrime, bot_le⟩ hle))
        exact Set.not_subset.mp hnot_le
      choose w hwp hwq using hw
      refine ⟨∏ p ∈ (sZ.erase q.1).attach, w p, fun hmem ↦ ?_, fun p hpq ↦ ?_⟩
      · obtain ⟨p, _, hwpq⟩ := ideal_exists_mem_of_prod_mem' q.2.isPrime hmem
        exact hwq p hwpq
      · have hp_er : p.1 ∈ sZ.erase q.1 :=
          Finset.mem_erase.mpr ⟨fun hEq ↦ hpq (Subtype.ext hEq), hFinZ.mem_toFinset.mpr p.2⟩
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem w (Finset.mem_attach _ ⟨p.1, hp_er⟩)
        rw [hc, mul_comm]; exact Ideal.mul_mem_left _ c (hwp ⟨p.1, hp_er⟩)
  choose t ht_not ht_other using hex
  refine ⟨t, ht_not, fun p q hpq ↦ ht_other p q hpq.symm, fun p q hpq ↦ ?_⟩
  have hmem : t p * t q ∈ sInf (minimalPrimes (Subring.center R)) := by
    rw [Ideal.mem_sInf]; intro r hr
    by_cases hrp : r = p.1
    · subst hrp; exact Ideal.mul_mem_left _ _ (ht_other q p hpq)
    · exact Ideal.mul_mem_right _ _ (ht_other p ⟨r, hr⟩ (fun hEq ↦ hrp (congr_arg Subtype.val hEq)))
  rwa [Ideal.sInf_minimalPrimes, radical_bot_center, Ideal.mem_bot] at hmem

private lemma orthogonal_comb_center (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    {t : minimalPrimes (Subring.center R) → Subring.center R}
    (ht_not : ∀ q, t q ∉ q.1) (ht_other : ∀ p q, p ≠ q → t p ∈ q.1)
    (ht_mul : ∀ p q, p ≠ q → t p * t q = 0)
    (v : minimalPrimes (Subring.center R) → Subring.center R) :
    ∃ c : Subring.center R,
      ((∀ q, v q ∉ q.1) → c ∈ (Subring.center R)⁰) ∧
      (∀ q, t q * c = (t q * t q) * v q) := by
  classical
  let hFinZ := minimalPrimes_center_finite hFin
  let sZ := hFinZ.toFinset
  let liftP : sZ → minimalPrimes (Subring.center R) := fun p ↦ ⟨p.1, hFinZ.mem_toFinset.mp p.2⟩
  let c : Subring.center R := ∑ p ∈ sZ.attach, t (liftP p) * v (liftP p)
  refine ⟨c, fun hv ↦ mem_nonZeroDivisors_center_iff.mpr fun q hq hcq ↦ ?_, fun q ↦ ?_⟩
  · let q' : minimalPrimes (Subring.center R) := ⟨q, hq⟩
    let qS : sZ := ⟨q, hFinZ.mem_toFinset.mpr hq⟩
    have hsplit : c = t q' * v q' + ∑ p ∈ sZ.attach.erase qS, t (liftP p) * v (liftP p) := by
      dsimp only [c]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ qS)]
    have hsum_mem : (∑ p ∈ sZ.attach.erase qS, t (liftP p) * v (liftP p)) ∈ q := by
      refine Submodule.sum_mem _ fun p hp ↦ Ideal.mul_mem_right _ _ ?_
      refine ht_other (liftP p) q' fun hEq ↦ (Finset.ne_of_mem_erase hp) ?_
      have hval : (liftP p).1 = q'.1 := congr_arg Subtype.val hEq
      exact Subtype.ext hval
    have htv_mem : t q' * v q' ∈ q := by
      have hsub := q.sub_mem hcq hsum_mem
      rwa [hsplit, add_sub_cancel_right] at hsub
    exact (hq.isPrime.mem_or_mem htv_mem).elim (ht_not q') (hv q')
  · let qS : sZ := ⟨q.1, hFinZ.mem_toFinset.mpr q.2⟩
    dsimp only [c]
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ qS)]
    have hzero : ∑ p ∈ sZ.attach.erase qS, t q * (t (liftP p) * v (liftP p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : q ≠ liftP p := fun hEq ↦ by
        have hval : (liftP p).1 = q.1 := congr_arg Subtype.val hEq.symm
        exact (Finset.ne_of_mem_erase hp) (Subtype.ext hval)
      rw [← mul_assoc, ht_mul q (liftP p) hne, zero_mul]
    rw [hzero, add_zero, ← mul_assoc]

private lemma orthogonal_comb_ring (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    {t : minimalPrimes (Subring.center R) → Subring.center R}
    (ht_mul : ∀ p q, p ≠ q → t p * t q = 0)
    (r : minimalPrimes (Subring.center R) → R) :
    ∃ a : R, ∀ q, (t q : R) * a = ((t q * t q : Subring.center R) : R) * r q := by
  classical
  let hFinZ := minimalPrimes_center_finite hFin
  let sZ := hFinZ.toFinset
  let liftP : sZ → minimalPrimes (Subring.center R) := fun p ↦ ⟨p.1, hFinZ.mem_toFinset.mp p.2⟩
  refine ⟨∑ p ∈ sZ.attach, (t (liftP p) : R) * r (liftP p), fun q ↦ ?_⟩
  let qS : sZ := ⟨q.1, hFinZ.mem_toFinset.mpr q.2⟩
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ qS)]
  have hzero : ∑ p ∈ sZ.attach.erase qS, (t q : R) * ((t (liftP p) : R) * r (liftP p)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : q ≠ liftP p := fun hEq ↦ by
      have hval : (liftP p).1 = q.1 := congr_arg Subtype.val hEq.symm
      exact (Finset.ne_of_mem_erase hp) (Subtype.ext hval)
    have hprod0 : (t q : R) * (t (liftP p) : R) = 0 :=
      congr_arg Subtype.val (ht_mul q (liftP p) hne)
    rw [← mul_assoc, hprod0, zero_mul]
  have hqS : liftP qS = q := rfl
  rw [hzero, add_zero, hqS, ← mul_assoc, ← Subring.coe_mul]

private lemma centerTotalPi_isUnit (y : (Subring.center R)⁰) :
    IsUnit ((RingHom.pi fun q : minimalPrimes (Subring.center R) ↦
      algebraMap (Subring.center R) (Localization.AtPrime q.1)) y) := by
  let u := fun q : minimalPrimes (Subring.center R) ↦
    (IsLocalization.map_units (Localization.AtPrime q.1)
      (⟨y.1, mem_nonZeroDivisors_center_iff.mp y.2 q.1 q.2⟩ : q.1.primeCompl)).unit
  refine ⟨⟨fun q ↦ (u q : Localization.AtPrime q.1), fun q ↦ ↑(u q)⁻¹,
    funext fun q ↦ (u q).val_inv, funext fun q ↦ (u q).inv_val⟩, funext fun q ↦ ?_⟩
  exact (IsLocalization.map_units (Localization.AtPrime q.1)
    (⟨y.1, mem_nonZeroDivisors_center_iff.mp y.2 q.1 q.2⟩ : q.1.primeCompl)).unit_spec

/-- Semisimple splitting $Q(Z(R)) \simeq \prod_{\mathfrak{q} \in \min(Z(R))} Z(R)_\mathfrak{q}$
(`main.tex:2862`, (2a)). -/
def centerTotalRingOfFractionsEquivPi
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    Localization (Subring.center R)⁰ ≃+*
      ∀ q : minimalPrimes (Subring.center R), Localization.AtPrime q.1 :=
  RingEquiv.ofBijective
    (IsLocalization.lift (S := Localization (Subring.center R)⁰) centerTotalPi_isUnit) <| by
    let g : Subring.center R →+* ∀ q : minimalPrimes (Subring.center R), Localization.AtPrime q.1 :=
      RingHom.pi fun q ↦ algebraMap (Subring.center R) (Localization.AtPrime q.1)
    refine ⟨(IsLocalization.lift_injective_iff centerTotalPi_isUnit).mpr fun x y ↦
        ⟨fun hxy ↦ ?_, fun hgxy ↦ ?_⟩,
      (IsLocalization.lift_surjective_iff centerTotalPi_isUnit).mpr fun f ↦ ?_⟩
    · exact congr_arg g (IsLocalization.injective (Localization (Subring.center R)⁰)
        (le_refl (Subring.center R)⁰) hxy)
    · have hmem : x - y ∈ sInf (minimalPrimes (Subring.center R)) := by
        rw [Ideal.mem_sInf]; intro q hq
        have hqP : q.IsPrime := hq.isPrime
        have hq0 : algebraMap (Subring.center R) (Localization.AtPrime q) (x - y) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congr_fun hgxy ⟨q, hq⟩
        obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl
          (Localization.AtPrime q) (x - y)).mp hq0
        exact (hqP.mem_or_mem (hu ▸ q.zero_mem)).resolve_left u.2
      rw [Ideal.sInf_minimalPrimes, radical_bot_center, Ideal.mem_bot, sub_eq_zero] at hmem
      rw [hmem]
    · obtain ⟨t, ht_not, ht_other, ht_mul⟩ := exists_orthogonal_center_elements hFin
      have hsurj : ∀ q : minimalPrimes (Subring.center R),
          ∃ au : Subring.center R × q.1.primeCompl,
            f q * algebraMap _ _ au.2.1 = algebraMap _ _ au.1 :=
        fun q ↦ IsLocalization.surj q.1.primeCompl (f q)
      choose au hau using hsurj
      obtain ⟨c, hc0, htc⟩ := orthogonal_comb_center hFin ht_not ht_other ht_mul
        (fun q ↦ (au q).2.1)
      obtain ⟨a, _, hta⟩ := orthogonal_comb_center hFin ht_not ht_other ht_mul (fun q ↦ (au q).1)
      refine ⟨⟨a, ⟨c, hc0 fun q ↦ (au q).2.2⟩⟩, funext fun q ↦ ?_⟩
      have hunit : IsUnit (algebraMap (Subring.center R) (Localization.AtPrime q.1) (t q)) :=
        IsLocalization.map_units (Localization.AtPrime q.1) (⟨t q, ht_not q⟩ : q.1.primeCompl)
      refine hunit.mul_right_inj.mp ?_
      change algebraMap _ _ (t q) * (f q * algebraMap _ _ c) =
        algebraMap _ _ (t q) * algebraMap _ _ a
      rw [← mul_assoc, mul_comm (algebraMap _ _ (t q)) (f q), mul_assoc, ← map_mul, htc q,
        mul_comm (t q * t q), map_mul, ← mul_assoc, hau q, ← map_mul, mul_comm (au q).1, ← hta q,
        map_mul]

/-- Every element of $\mathcal{C}_{Z(R)}$ lies in $S_\mathfrak{q}$ for $\mathfrak{q} \in
\min(Z(R))$. -/
theorem centerRegularMemCenterPrime
    (q : minimalPrimes (Subring.center R)) (s : centerRegularImage R) :
    s.1 ∈ centerPrimeComplSubmonoid q.1 := by
  rcases mem_centerRegularImage_iff.mp s.2 with ⟨z, hz, hzs⟩
  exact mem_centerPrimeComplSubmonoid_iff.mpr
    ⟨z, mem_nonZeroDivisors_center_iff.mp hz q.1 q.2, hzs⟩

private def centerRegularSubUnits
    (q : minimalPrimes (Subring.center R)) :
    centerRegularImage R →* (CenterPrimeLocalization R q.1)ˣ where
  toFun s := (isUnit_numeratorRingHom_of_mem q.1 ⟨s.1, centerRegularMemCenterPrime q s⟩).unit
  map_one' := Units.ext (map_one (numeratorRingHom (S := centerPrimeComplSubmonoid q.1)))
  map_mul' x y := Units.ext
    (map_mul (numeratorRingHom (S := centerPrimeComplSubmonoid q.1)) x.1 y.1)

private lemma centerRegularSubUnits_val (q : minimalPrimes (Subring.center R))
    (s : centerRegularImage R) :
    numeratorRingHom (S := centerPrimeComplSubmonoid q.1) s.1 =
      ((centerRegularSubUnits q s : (CenterPrimeLocalization R q.1)ˣ) :
        CenterPrimeLocalization R q.1) := rfl

/-- Canonical ring homomorphism $\mathcal{C}_{Z(R)}^{-1} R \to R_\mathfrak{q}$ for
$\mathfrak{q} \in \min(Z(R))$. -/
def centerRegularToCenterPrimeHom (q : minimalPrimes (Subring.center R)) :
    R[(centerRegularImage R)⁻¹] →+* CenterPrimeLocalization R q.1 :=
  OreLocalization.universalHom (numeratorRingHom (S := centerPrimeComplSubmonoid q.1))
    (centerRegularSubUnits q) (centerRegularSubUnits_val q)

@[simp] theorem centerRegularToCenterPrimeHom_oreDiv (q : minimalPrimes (Subring.center R))
    (r : R) (s : centerRegularImage R) :
    centerRegularToCenterPrimeHom q (r /ₒ s) =
      r /ₒ ⟨s.1, centerRegularMemCenterPrime q s⟩ := by
  let s' : centerPrimeComplSubmonoid q.1 := ⟨s.1, centerRegularMemCenterPrime q s⟩
  have hinv : (((centerRegularSubUnits q s)⁻¹ :
      (CenterPrimeLocalization R q.1)ˣ) : CenterPrimeLocalization R q.1) = (1 : R) /ₒ s' := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    change numeratorRingHom (s' : R) * ((1 : R) /ₒ s') = 1
    rw [numeratorRingHom_apply]; simpa only [OneMemClass.coe_one] using OreLocalization.mul_inv s' 1
  have hl : centerRegularToCenterPrimeHom q (r /ₒ s) =
      OreLocalization.universalHom (numeratorRingHom (S := centerPrimeComplSubmonoid q.1))
        (centerRegularSubUnits q) (centerRegularSubUnits_val q) (r /ₒ s) := rfl
  rw [hl, OreLocalization.universalHom_apply, hinv, numeratorRingHom_apply,
    OreLocalization.one_div_mul, one_mul]

/-- Corollary (1b): canonical ring isomorphism
$\mathcal{C}_{Z(R)}^{-1} R \simeq \prod_{\mathfrak{q} \in \min(Z(R))} R_\mathfrak{q}$. -/
def centerRegularLocalizationEquivPi
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) (hC : centerRegularImage R ≤ R⁰) :
    R[(centerRegularImage R)⁻¹] ≃+*
      ∀ q : minimalPrimes (Subring.center R), CenterPrimeLocalization R q.1 := by
  let Φ : R[(centerRegularImage R)⁻¹] →+*
      ∀ q : minimalPrimes (Subring.center R), CenterPrimeLocalization R q.1 :=
    RingHom.pi centerRegularToCenterPrimeHom
  refine RingEquiv.ofBijective Φ ⟨?_, fun f ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro w hw
    induction w using OreLocalization.ind with
    | _ r s =>
      have hr0_all : ∀ q : minimalPrimes (Subring.center R),
          (r /ₒ 1 : CenterPrimeLocalization R q.1) = 0 := fun q ↦ by
        have hqw : centerRegularToCenterPrimeHom q (r /ₒ s) = 0 := congr_fun hw q
        have hmul := congr_arg (· * centerRegularToCenterPrimeHom q (s.1 /ₒ 1)) hqw
        rw [zero_mul, ← map_mul,
          oreDiv_mul_denom_one (fun _ hs' ↦ centerRegularImage_comm hs') r s,
          centerRegularToCenterPrimeHom_oreDiv] at hmul
        convert hmul
      have hmin_map : ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
          restrictToCenter P ∈ minimalPrimes (Subring.center R) :=
        ((centerRegularImage_le_nonZeroDivisors_tfae hFin).out 1 3).mp hC
      have hrsInf : r ∈ sInf (⊥ : TwoSidedIdeal R).minimalPrimes := by
        rw [TwoSidedIdeal.mem_sInf]; intro P hP
        have hqP : (restrictToCenter P).IsPrime := (hmin_map P hP).isPrime
        let qP : minimalPrimes (Subring.center R) := ⟨restrictToCenter P, hmin_map P hP⟩
        have h0 : (r /ₒ 1 : CenterPrimeLocalization R (restrictToCenter P)) = 0 := hr0_all qP
        rw [OreLocalization.zero_def, OreLocalization.oreDiv_eq_iff] at h0
        rcases h0 with ⟨sb, rb, h1, h2⟩
        simp only [Submonoid.smul_def, OneMemClass.coe_one, smul_eq_mul, mul_zero, mul_one] at h1 h2
        rcases mem_centerPrimeComplSubmonoid_iff.mp sb.2 with ⟨z, hzq, hzs⟩
        have hzr0 : (z : R) * r = 0 := by rw [hzs, h2, ← h1]
        have hzP : (z : R) ∉ P := fun hm ↦ hzq (mem_restrictToCenter_iff.mpr hm)
        refine ((TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP).mem_or_mem_of_forall_mul_mul_mem
          fun x ↦ ?_).resolve_left hzP
        rw [← Subring.mem_center_iff.mp z.2 x, mul_assoc, hzr0, mul_zero]; exact P.zero_mem
      rw [TwoSidedIdeal.sInf_minimalPrimes_bot_eq_bot, TwoSidedIdeal.mem_bot] at hrsInf
      rw [hrsInf, OreLocalization.zero_oreDiv]
  · obtain ⟨t, ht_not, ht_other, ht_mul⟩ := exists_orthogonal_center_elements hFin
    have hrep : ∀ q : minimalPrimes (Subring.center R),
        ∃ (r : R) (z : Subring.center R) (hz : z ∉ q.1),
          f q = r /ₒ ⟨(z : R), mem_centerPrimeComplSubmonoid_iff.mpr ⟨z, hz, rfl⟩⟩ := fun q ↦ by
      rcases ore_exists_rep (f q) with ⟨⟨r, s⟩, hs⟩
      rcases mem_centerPrimeComplSubmonoid_iff.mp s.2 with ⟨z, hz, hzs⟩
      refine ⟨r, z, hz, ?_⟩
      rw [hs]; congr 1; exact Subtype.ext hzs.symm
    choose r z hz hfz using hrep
    obtain ⟨c, hc0, htc⟩ := orthogonal_comb_center hFin ht_not ht_other ht_mul z
    obtain ⟨a, hta⟩ := orthogonal_comb_ring hFin ht_mul r
    let cS : centerRegularImage R := ⟨(c : R), mem_centerRegularImage_iff.mpr ⟨c, hc0 hz, rfl⟩⟩
    refine ⟨a /ₒ cS, funext fun q ↦ ?_⟩
    change centerRegularToCenterPrimeHom q (a /ₒ cS) = f q
    rw [centerRegularToCenterPrimeHom_oreDiv, hfz q]
    symm; rw [OreLocalization.oreDiv_eq_iff]
    refine ⟨⟨(t q : R), mem_centerPrimeComplSubmonoid_iff.mpr ⟨t q, ht_not q, rfl⟩⟩,
      ((t q * t q : Subring.center R) : R), ?_, ?_⟩
    · simp only [Submonoid.smul_def, smul_eq_mul]; exact hta q
    · exact congr_arg Subtype.val (htc q)

/-- Composite center splitting $Z(\mathcal{C}_{Z(R)}^{-1} R) \simeq
\prod_{\mathfrak{q} \in \min(Z(R))} Z(R)_\mathfrak{q}$ ((2a)). -/
def centerCenterRegularLocalizationEquivPi
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) (hC : centerRegularImage R ≤ R⁰) :
    Subring.center (R[(centerRegularImage R)⁻¹]) ≃+*
      ∀ q : minimalPrimes (Subring.center R), Localization.AtPrime q.1 :=
  (centerCenterRegularLocalizationEquiv hC).symm.trans (centerTotalRingOfFractionsEquivPi hFin)
end SplittingAndFields

section MinimalPrimesAndCentralAlgebra
variable {R : Type*} [Ring R] [IsSemiprimeRing R]

private lemma sInf_localizeAtCenterPrime_minDisjoint_eq_bot
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    (q : Ideal (Subring.center R)) [hPq : q.IsPrime] :
    sInf (localizeAtCenterPrime q '' minDisjoint R (centerPrimeComplSubmonoid q)) = ⊥ := by
  classical
  rw [eq_bot_iff]; intro w hw; rw [TwoSidedIdeal.mem_bot]
  induction w using OreLocalization.ind with
  | _ a s =>
    let badSet : Set (TwoSidedIdeal R) :=
      {P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes |
        ¬ Disjoint (P : Set R) (centerPrimeComplSubmonoid q : Set R)}
    have hbadFin : badSet.Finite := hFin.subset fun _ h ↦ h.1
    have hchoose : ∀ P : hbadFin.toFinset,
        ∃ z : Subring.center R, z ∉ q ∧ (z : R) ∈ P.1 := fun P ↦ by
      obtain ⟨x, hxP, hxS⟩ := Set.not_disjoint_iff.mp (hbadFin.mem_toFinset.mp P.2).2
      rcases mem_centerPrimeComplSubmonoid_iff.mp hxS with ⟨z, hzq, rfl⟩
      exact ⟨z, hzq, hxP⟩
    choose z hzq hzP using hchoose
    let tZ : Subring.center R := ∏ P ∈ hbadFin.toFinset.attach, z P
    have htZq : tZ ∉ q := fun hmem ↦ by
      obtain ⟨P, _, hzPq⟩ := ideal_exists_mem_of_prod_mem' hPq hmem
      exact hzq P hzPq
    have htS : (tZ : R) ∈ centerPrimeComplSubmonoid q :=
      mem_centerPrimeComplSubmonoid_iff.mpr ⟨tZ, htZq, rfl⟩
    have hta : (tZ : R) * a ∈ sInf (⊥ : TwoSidedIdeal R).minimalPrimes := by
      rw [TwoSidedIdeal.mem_sInf]; intro P hP
      by_cases hdisj : Disjoint (P : Set R) (centerPrimeComplSubmonoid q : Set R)
      · have hPminD : P ∈ minDisjoint R (centerPrimeComplSubmonoid q) :=
          mem_minDisjoint_iff.mpr ⟨hP, hdisj⟩
        have hwP : a /ₒ s ∈ localizeAtCenterPrime q P := by
          rw [TwoSidedIdeal.mem_sInf] at hw
          exact hw (localizeAtCenterPrime q P) ⟨P, hPminD, rfl⟩
        have ha_mem : a ∈ contractTwoSidedIdeal (centerPrimeComplSubmonoid q)
            (localizeAtCenterPrime q P) := by
          rw [mem_contractTwoSidedIdeal_iff, numeratorRingHom_apply]
          rw [← oreDiv_mul_denom_one (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs) a s]
          exact (localizeAtCenterPrime q P).mul_mem_right _ _ hwP
        rw [contractTwoSidedIdeal_localizeAtCenterPrime,
          saturateTwoSidedIdeal_eq_self_of_central
            (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs)
            (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP) hdisj] at ha_mem
        exact P.mul_mem_left (tZ : R) a ha_mem
      · have hPbad : P ∈ hbadFin.toFinset := hbadFin.mem_toFinset.mpr ⟨hP, hdisj⟩
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem z (Finset.mem_attach _ ⟨P, hPbad⟩)
        have htP : (tZ : R) ∈ P := by
          have hval : (tZ : R) = (z ⟨P, hPbad⟩ : R) * (c : R) := congr_arg Subtype.val hc
          rw [hval]; exact P.mul_mem_right _ _ (hzP ⟨P, hPbad⟩)
        exact P.mul_mem_right (tZ : R) a htP
    rw [TwoSidedIdeal.sInf_minimalPrimes_bot_eq_bot, TwoSidedIdeal.mem_bot] at hta
    rw [OreLocalization.expand' a s ⟨(tZ : R), htS⟩, Submonoid.smul_def, smul_eq_mul, hta,
      OreLocalization.zero_oreDiv]

/-- Corollary (3a): $R_\mathfrak{q}$ is semiprime whenever $R$ is semiprime
with $|\min(R)| < \infty$. -/
theorem isSemiprimeRing_centerPrimeLocalization
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    (q : Ideal (Subring.center R)) [q.IsPrime] :
    IsSemiprimeRing (CenterPrimeLocalization R q) := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]; intro w hw
  have hmem :
      w ∈ sInf (localizeAtCenterPrime q '' minDisjoint R (centerPrimeComplSubmonoid q)) := by
    rw [TwoSidedIdeal.mem_sInf]; rintro _ ⟨P, hP, rfl⟩
    have hPrime := localizeAtCenterPrime_isPrime_of_disjoint (isPrime_of_mem_minDisjoint hP)
      (disjoint_of_mem_minDisjoint hP)
    exact (hPrime.mem_or_mem_of_forall_mul_mul_mem fun u ↦ by
      rw [hw u]; exact (localizeAtCenterPrime q P).zero_mem).elim id id
  rwa [sInf_localizeAtCenterPrime_minDisjoint_eq_bot hFin q, TwoSidedIdeal.mem_bot] at hmem

/-- Under $\mathcal{C}_{Z(R)} \subseteq \mathcal{C}_R$, $\min(R, S_\mathfrak{q}) =
\{\mathfrak{p} \in \min(R) \mid \mathfrak{p} \cap Z(R) = \mathfrak{q}\}$ for every
$\mathfrak{q} \in \min(Z(R))$. -/
theorem minDisjoint_centerPrimeComplSubmonoid_eq
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) (hC : centerRegularImage R ≤ R⁰)
    (q : minimalPrimes (Subring.center R)) :
    minDisjoint R (centerPrimeComplSubmonoid q.1) =
      {P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes | restrictToCenter P = q.1} := by
  have hmin_map : ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
      restrictToCenter P ∈ minimalPrimes (Subring.center R) :=
    ((centerRegularImage_le_nonZeroDivisors_tfae hFin).out 1 3).mp hC
  ext P; rw [mem_minDisjoint_iff, disjoint_centerPrimeComplSubmonoid_iff, Set.mem_ofPred]
  refine ⟨fun ⟨hP, hle⟩ ↦ ⟨hP, le_antisymm hle (q.2.2 ⟨(hmin_map P hP).isPrime, bot_le⟩ hle)⟩,
    fun ⟨hP, hEq⟩ ↦ ⟨hP, hEq.le⟩⟩

/-- Corollary (3b) (repaired): for $\mathfrak{q} \in \min(Z(R))$,
$\min(R_\mathfrak{q}) = \{\mathfrak{p}_\mathfrak{q} \mid \mathfrak{p} \in \min(R),\,
\mathfrak{p} \cap Z(R) = \mathfrak{q}\}$. -/
theorem minimalPrimes_centerPrimeLocalization_eq_fiber
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) (hC : centerRegularImage R ≤ R⁰)
    (q : minimalPrimes (Subring.center R)) :
    (⊥ : TwoSidedIdeal (CenterPrimeLocalization R q.1)).minimalPrimes =
      localizeAtCenterPrime q.1 ''
        {P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes | restrictToCenter P = q.1} := by
  rw [minimalPrimes_centerPrimeLocalization_eq_image_minDisjoint q.1,
    minDisjoint_centerPrimeComplSubmonoid_eq hFin hC q]

/-- Corollary (3c): $1 \le |\min(R_\mathfrak{q})| \le |\min(R)|$. -/
theorem ncard_minimalPrimes_centerPrimeLocalization_bounds
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) (hC : centerRegularImage R ≤ R⁰)
    (q : minimalPrimes (Subring.center R)) :
    1 ≤ ((⊥ : TwoSidedIdeal (CenterPrimeLocalization R q.1)).minimalPrimes).ncard ∧
      ((⊥ : TwoSidedIdeal (CenterPrimeLocalization R q.1)).minimalPrimes).ncard ≤
        ((⊥ : TwoSidedIdeal R).minimalPrimes).ncard := by
  let fib := {P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes | restrictToCenter P = q.1}
  have hfib_sub : fib ⊆ (⊥ : TwoSidedIdeal R).minimalPrimes := fun _ h ↦ h.1
  have hfib_fin : fib.Finite := hFin.subset hfib_sub
  rw [minimalPrimes_centerPrimeLocalization_eq_fiber hFin hC q]
  refine ⟨?_, (Set.ncard_image_le hfib_fin).trans (Set.ncard_le_ncard hfib_sub hFin)⟩
  rcases minimalPrimes_center_subset_image_restrictToCenter hFin q.2 with ⟨P, hP, hPq⟩
  exact (Set.ncard_pos (hfib_fin.image _)).mpr ⟨localizeAtCenterPrime q.1 P, P, ⟨hP, hPq⟩, rfl⟩

/-- Corollary (4): for every $\mathfrak{q} \in \min(Z(R))$,
$Z(R)_\mathfrak{q} \simeq Z(R_\mathfrak{q})$, so $R_\mathfrak{q}$ is a central
$Z(R)_\mathfrak{q}$-algebra. -/
def localizationAtPrimeEquivCenterPrimeLocalizationCenter
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) (hC : centerRegularImage R ≤ R⁰)
    (q : minimalPrimes (Subring.center R)) :
    Localization.AtPrime q.1 ≃+* Subring.center (CenterPrimeLocalization R q.1) := by
  classical
  let eRing := centerRegularLocalizationEquivPi hFin hC
  let eCenter : Subring.center (R[(centerRegularImage R)⁻¹]) ≃+*
      Subring.center (∀ p : minimalPrimes (Subring.center R), CenterPrimeLocalization R p.1) :=
    { toFun := fun z ↦ ⟨eRing z.1, Subring.mem_center_iff.mpr fun f ↦ by
        obtain ⟨w, rfl⟩ := eRing.surjective f
        rw [← map_mul, ← map_mul, Subring.mem_center_iff.mp z.2 w]⟩
      invFun := fun y ↦ ⟨eRing.symm y.1, Subring.mem_center_iff.mpr fun w ↦ by
        have h := congr_arg eRing.symm (Subring.mem_center_iff.mp y.2 (eRing w))
        simpa only [map_mul, RingEquiv.symm_apply_apply] using h⟩
      left_inv := fun z ↦ Subtype.ext (eRing.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (eRing.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eRing _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eRing _ _) }
  let E : (∀ p : minimalPrimes (Subring.center R), Localization.AtPrime p.1) ≃+*
      (∀ p : minimalPrimes (Subring.center R), Subring.center (CenterPrimeLocalization R p.1)) :=
    (centerTotalRingOfFractionsEquivPi hFin).symm.trans
      ((centerCenterRegularLocalizationEquiv hC).trans
        (eCenter.trans
          (centerPiEquiv fun p : minimalPrimes (Subring.center R) ↦ CenterPrimeLocalization R p.1)))
  let diag : (∀ p : minimalPrimes (Subring.center R), Localization.AtPrime p.1) →+*
      (∀ p : minimalPrimes (Subring.center R), Subring.center (CenterPrimeLocalization R p.1)) :=
    RingHom.pi fun p ↦
      (localizationAtPrimeToCenterPrimeCenterHom p.1).comp (Pi.evalRingHom _ p)
  have hdiag : ∀ x, diag x = E x := fun x ↦ by
    obtain ⟨w, rfl⟩ := (centerTotalRingOfFractionsEquivPi hFin).surjective x
    obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective (Subring.center R)⁰ w
    ext p
    have hp_left : ((localizationAtPrimeToCenterPrimeCenterHom p.1)
        (centerTotalRingOfFractionsEquivPi hFin
          (IsLocalization.mk' (Localization (Subring.center R)⁰) a u) p)).1 =
        (a : R) /ₒ ⟨(u.1 : R), mem_centerPrimeComplSubmonoid_iff.mpr
          ⟨u.1, mem_nonZeroDivisors_center_iff.mp u.2 p.1 p.2, rfl⟩⟩ := by
      let u' : p.1.primeCompl := ⟨u.1, mem_nonZeroDivisors_center_iff.mp u.2 p.1 p.2⟩
      have hmk_tot : centerTotalRingOfFractionsEquivPi hFin
          (IsLocalization.mk' (Localization (Subring.center R)⁰) a u) p =
          IsLocalization.mk' (Localization.AtPrime p.1) a u' := by
        have hspec := IsLocalization.mk'_spec (Localization (Subring.center R)⁰) a u
        have hmap := congr_arg (fun z ↦ centerTotalRingOfFractionsEquivPi hFin z p) hspec
        have hval : ∀ z : Subring.center R, centerTotalRingOfFractionsEquivPi hFin
            (algebraMap (Subring.center R) (Localization (Subring.center R)⁰) z) p =
              algebraMap (Subring.center R) (Localization.AtPrime p.1) z := fun z ↦ by
          have hl : centerTotalRingOfFractionsEquivPi hFin
              (algebraMap (Subring.center R) (Localization (Subring.center R)⁰) z) =
              IsLocalization.lift (S := Localization (Subring.center R)⁰) centerTotalPi_isUnit
                (algebraMap (Subring.center R) (Localization (Subring.center R)⁰) z) := rfl
          rw [hl, IsLocalization.lift_eq]; rfl
        have hmul_p : centerTotalRingOfFractionsEquivPi hFin
            (IsLocalization.mk' (Localization (Subring.center R)⁰) a u *
              algebraMap (Subring.center R) (Localization (Subring.center R)⁰) u.1) p =
            centerTotalRingOfFractionsEquivPi hFin
              (IsLocalization.mk' (Localization (Subring.center R)⁰) a u) p *
              centerTotalRingOfFractionsEquivPi hFin
                (algebraMap (Subring.center R) (Localization (Subring.center R)⁰) u.1) p := by
          rw [map_mul]; rfl
        rw [hmul_p, hval u.1, hval a] at hmap
        exact (IsLocalization.eq_mk'_iff_mul_eq.mpr hmap)
      rw [hmk_tot]
      have hspec2 : localizationAtPrimeToCenterPrimeCenterHom p.1
          (IsLocalization.mk' (Localization.AtPrime p.1) a u') *
          localizationAtPrimeToCenterPrimeCenterHom p.1 (algebraMap _ _ u'.1) =
          localizationAtPrimeToCenterPrimeCenterHom p.1 (algebraMap _ _ a) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      have hval2 := congr_arg Subtype.val hspec2
      have hg_app : ∀ z : Subring.center R,
          (localizationAtPrimeToCenterPrimeCenterHom p.1 (algebraMap _ _ z)).1 =
            numeratorRingHom (S := centerPrimeComplSubmonoid p.1) (z : R) := fun z ↦ by
        have hl : localizationAtPrimeToCenterPrimeCenterHom p.1 (algebraMap _ _ z) =
            IsLocalization.lift (S := Localization.AtPrime p.1)
              (centerToCenterPrimeCenterHom_isUnit p.1) (algebraMap _ _ z) := rfl
        rw [hl, IsLocalization.lift_eq]; rfl
      rw [Subring.coe_mul, hg_app u'.1, hg_app a] at hval2
      let s_p : centerPrimeComplSubmonoid p.1 :=
        ⟨(u.1 : R), mem_centerPrimeComplSubmonoid_iff.mpr ⟨u.1, u'.2, rfl⟩⟩
      have hmul_inv := congr_arg (· * ((1 : R) /ₒ s_p)) hval2
      have hcancel : numeratorRingHom (S := centerPrimeComplSubmonoid p.1) (u'.1 : R) *
          ((1 : R) /ₒ s_p) = 1 := by
        rw [numeratorRingHom_apply]
        simpa only [OneMemClass.coe_one] using OreLocalization.mul_inv s_p 1
      rw [mul_assoc, hcancel, mul_one, numeratorRingHom_apply,
        oreDiv_mul_oreDiv_of_central (fun _ hs ↦ centerPrimeComplSubmonoid_comm p.1 hs),
        mul_one, mul_one] at hmul_inv
      exact hmul_inv
    have hp_right : (E (centerTotalRingOfFractionsEquivPi hFin
        (IsLocalization.mk' (Localization (Subring.center R)⁰) a u)) p).1 =
        (a : R) /ₒ ⟨(u.1 : R), mem_centerPrimeComplSubmonoid_iff.mpr
          ⟨u.1, mem_nonZeroDivisors_center_iff.mp u.2 p.1 p.2, rfl⟩⟩ := by
      have hE_simp : E (centerTotalRingOfFractionsEquivPi hFin
          (IsLocalization.mk' (Localization (Subring.center R)⁰) a u)) =
          centerPiEquiv (fun r : minimalPrimes (Subring.center R) ↦ CenterPrimeLocalization R r.1)
            (eCenter (centerCenterRegularLocalizationEquiv hC
              (IsLocalization.mk' (Localization (Subring.center R)⁰) a u))) := by
        simp [E]
      rw [hE_simp]
      change centerRegularToCenterPrimeHom p
        (centerCenterRegularLocalizationEquiv hC
          (IsLocalization.mk' (Localization (Subring.center R)⁰) a u)).1 = _
      let s_c : centerRegularImage R := ⟨(u.1 : R), mem_centerRegularImage_iff.mpr ⟨u.1, u.2, rfl⟩⟩
      have hcc : (centerCenterRegularLocalizationEquiv hC
          (IsLocalization.mk' (Localization (Subring.center R)⁰) a u)).1 = (a : R) /ₒ s_c := by
        have hspec3 : centerCenterRegularLocalizationEquiv hC
            (IsLocalization.mk' (Localization (Subring.center R)⁰) a u) *
            centerCenterRegularLocalizationEquiv hC (algebraMap _ _ u.1) =
            centerCenterRegularLocalizationEquiv hC (algebraMap _ _ a) := by
          rw [← map_mul, IsLocalization.mk'_spec]
        have hval3 := congr_arg Subtype.val hspec3
        have hcc_app : ∀ z : Subring.center R,
            (centerCenterRegularLocalizationEquiv hC (algebraMap _ _ z)).1 =
              numeratorRingHom (S := centerRegularImage R) (z : R) := fun z ↦ by
          have hl : centerCenterRegularLocalizationEquiv hC (algebraMap _ _ z) =
              IsLocalization.lift (S := Localization (Subring.center R)⁰)
                centerToCenterRegularCenterHom_isUnit (algebraMap _ _ z) := rfl
          rw [hl, IsLocalization.lift_eq]; rfl
        rw [Subring.coe_mul, hcc_app u.1, hcc_app a] at hval3
        have hmul_inv := congr_arg (· * ((1 : R) /ₒ s_c)) hval3
        have hcancel : numeratorRingHom (S := centerRegularImage R) (u.1 : R) *
            ((1 : R) /ₒ s_c) = 1 := by
          rw [numeratorRingHom_apply]
          simpa only [OneMemClass.coe_one] using OreLocalization.mul_inv s_c 1
        rw [mul_assoc, hcancel, mul_one, numeratorRingHom_apply,
          oreDiv_mul_oreDiv_of_central (fun _ hs ↦ centerRegularImage_comm hs),
          mul_one, mul_one] at hmul_inv
        exact hmul_inv
      rw [hcc, centerRegularToCenterPrimeHom_oreDiv]
    exact hp_left.trans hp_right.symm
  refine RingEquiv.ofBijective (localizationAtPrimeToCenterPrimeCenterHom q.1) ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    have hEq : E (Function.update 0 q x₁) = E (Function.update 0 q x₂) := by
      rw [← hdiag, ← hdiag]; ext p
      by_cases hpq : p = q
      · subst hpq; simpa [diag] using hx
      · simp [diag, hpq]
    have hupd := congr_fun (E.injective hEq) q
    simpa only [Function.update_self] using hupd
  · intro y
    obtain ⟨x, hx⟩ := E.surjective (Function.update 0 q y)
    refine ⟨x q, ?_⟩
    have hqx := congr_fun ((hdiag x).trans hx) q
    simpa [diag] using hqx
end MinimalPrimesAndCentralAlgebra
end CorollaryAC25Sep23

end Papers.arxiv_2312_17299
