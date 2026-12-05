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

public import PaperLib.RingTheory.TwoSidedIdeal.PrimeSpectrum
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2312_17299.Defs

/-!
# Central Restriction Map and Central Prime Localization (`arXiv:2312.17299v1`)

Central prime restriction $\rho_R : \mathrm{Spec}(R) \to \mathrm{Spec}(Z(R))$, localization
$R_\mathfrak{q}$ at $S_\mathfrak{q} = Z(R) \setminus \mathfrak{q}$, the residue-field tensor
isomorphism $R_\mathfrak{q} / R_\mathfrak{q}\mathfrak{q} \simeq \kappa(\mathfrak{q}) \otimes_{Z(R)}
R$, localization of disjoint primes, and the fiber bijections, image criterion, and minimal-prime
lifting theorem from Section 5 of V. V. Bavula, *The minimal primes of localizations of rings*
(`arXiv:2312.17299v1`).

## Main declarations

`restrictToCenter`, `restrictToCenter_isPrime`, `centerRestrict`, `continuous_centerRestrict`,
`oreSetOfCentral`, `oreDiv_mul_oreDiv_of_central`, `isTwoSidedDenominatorSet_of_central`,
`respectsIdealStructure_of_central`, `contractTwoSidedIdeal_isPrime_of_respectsIdealStructure`,
`saturateTwoSidedIdeal_eq_self_of_central`, `centerPrimeComplSubmonoid`,
`isTwoSidedDenominatorSet_centerPrimeComplSubmonoid`, `CenterPrimeLocalization`,
`centerIdealSpan`, `localizeAtCenterPrime`, `centerPrimeMaxIdeal`,
`centerPrimeQuotientEquivTensor`, `localizeAtCenterPrime_isPrime`,
`quotientLocalizeAtCenterPrimeEquiv`, `localizePrimeAtCenterPrime`, `fiberCenterRestrictEquivHull`,
`hullCenterPrimeMaxIdealEquivTensor`, `fiberCenterRestrictEquivTensor`,
`mem_range_centerRestrict_iff_centerPrimeMaxIdeal_ne_top`,
`exists_minimalPrime_restrictToCenter_eq_of_mem_range`.

## Source correspondence (`main.tex`)

*  (`main.tex:1600`): `restrictToCenter`, `centerRestrict`,
  `continuous_centerRestrict`.
*  (`main.tex:2734-2745`): `CenterPrimeLocalization`, `centerPrimeMaxIdeal`,
  `centerPrimeQuotientEquivTensor`.
*  (`main.tex:2745-2751`): `localizeAtCenterPrime_isPrime`,
  `quotientLocalizeAtCenterPrimeEquiv`, `localizePrimeAtCenterPrime`.
*  (`main.tex:2753-2781`):
  `mem_range_centerRestrict_iff_centerPrimeMaxIdeal_ne_top`, `fiberCenterRestrictEquivHull`,
  `hullCenterPrimeMaxIdealEquivTensor`, `fiberCenterRestrictEquivTensor`,
  `exists_minimalPrime_restrictToCenter_eq_of_mem_range`.

## Formalization notes

*  (`main.tex:2745-2751`): $(R / \mathfrak{p})_\mathfrak{q} \neq 0$ and
  $\mathfrak{p}_\mathfrak{q} \in \mathrm{Spec}(R_\mathfrak{q})$ require
  $\mathfrak{p} \cap S_\mathfrak{q} = \emptyset$, i.e.
  $\mathfrak{p} \cap Z(R) \subseteq \mathfrak{q}$ (disproved without it in `ErrataDisproofs.lean`;
  see `Papers/arxiv_2312_17299/README.md`).
* (3) (`main.tex:2767`, `2780`): the proof uses $\mathfrak{q} \in \min(Z(R))$,
  omitted from the statement (disproved without it in `ErrataDisproofs.lean`; see
  `Papers/arxiv_2312_17299/README.md`).
-/

public section
namespace Papers.arxiv_2312_17299
open scoped nonZeroDivisors TensorProduct
open OreLocalization

section CenterRestriction
variable {R : Type*} [Ring R]
/-- Contraction $I \cap Z(R)$ of a two-sided ideal `I` of `R` to the center `Subring.center R`. -/
def restrictToCenter (I : TwoSidedIdeal R) : Ideal (Subring.center R) :=
  I.asIdeal.comap (Subring.center R).subtype
theorem restrictToCenter_def (I : TwoSidedIdeal R) :
    restrictToCenter I = I.asIdeal.comap (Subring.center R).subtype := by
  unfold restrictToCenter; rfl
@[simp, grind =] theorem mem_restrictToCenter_iff {I : TwoSidedIdeal R} {z : Subring.center R} :
    z ∈ restrictToCenter I ↔ (z : R) ∈ I := TwoSidedIdeal.mem_asIdeal
theorem restrictToCenter_mono {I J : TwoSidedIdeal R} (h : I ≤ J) :
    restrictToCenter I ≤ restrictToCenter J :=
  fun _ hz ↦ mem_restrictToCenter_iff.mpr (h (mem_restrictToCenter_iff.mp hz))
@[simp] theorem restrictToCenter_bot : restrictToCenter (⊥ : TwoSidedIdeal R) = ⊥ := by ext z; simp
@[simp] theorem restrictToCenter_top : restrictToCenter (⊤ : TwoSidedIdeal R) = ⊤ := by ext z; simp
theorem restrictToCenter_inf (I J : TwoSidedIdeal R) :
    restrictToCenter (I ⊓ J) = restrictToCenter I ⊓ restrictToCenter J := by
  ext z; simp [TwoSidedIdeal.mem_inf]
/-- If `P` is a prime two-sided ideal of `R`, then $P \cap Z(R)$ is a prime ideal of $Z(R)$. -/
theorem restrictToCenter_isPrime {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    (restrictToCenter P).IsPrime := by
  rw [Ideal.isPrime_iff]; refine ⟨fun htop ↦ hP.ne_top ?_, fun {a b} hab ↦ ?_⟩
  · rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal]
    exact mem_restrictToCenter_iff.mp (htop ▸ Submodule.mem_top : (1 : Subring.center R) ∈ _)
  · rw [mem_restrictToCenter_iff, mem_restrictToCenter_iff]
    refine hP.mem_or_mem_of_forall_mul_mul_mem fun r ↦ ?_
    rw [(Subring.mem_center_iff.mp a.2 r).symm, mul_assoc]
    exact P.mul_mem_left r _ (mem_restrictToCenter_iff.mp hab)
/-- Typeclass wrapper making `restrictToCenter P` prime when `[P.IsPrime]`. -/
scoped instance instIsPrimeRestrictToCenter (P : TwoSidedIdeal R) [hP : P.IsPrime] :
    (restrictToCenter P).IsPrime := restrictToCenter_isPrime hP

variable (R) in
/-- Center restriction map $\rho_R : \mathrm{Spec}(R) \to \mathrm{Spec}(Z(R))$. -/
def centerRestrict (P : TwoSidedIdeal.PrimeSpectrum R) : PrimeSpectrum (Subring.center R) :=
  ⟨restrictToCenter P.asTwoSidedIdeal, restrictToCenter_isPrime P.isPrime⟩
theorem centerRestrict_def (P : TwoSidedIdeal.PrimeSpectrum R) :
    centerRestrict R P = ⟨restrictToCenter P.asTwoSidedIdeal, restrictToCenter_isPrime P.isPrime⟩ :=
  by unfold centerRestrict; rfl
@[simp] theorem centerRestrict_asIdeal (P : TwoSidedIdeal.PrimeSpectrum R) :
    (centerRestrict R P).asIdeal = restrictToCenter P.asTwoSidedIdeal := by rw [centerRestrict_def]
@[grind =] theorem mem_centerRestrict_iff {P : TwoSidedIdeal.PrimeSpectrum R}
    {z : Subring.center R} :
    z ∈ (centerRestrict R P).asIdeal ↔ (z : R) ∈ P.asTwoSidedIdeal := by
  rw [centerRestrict_asIdeal, mem_restrictToCenter_iff]
/-- The restriction map $\rho_R : \mathrm{Spec}(R) \to \mathrm{Spec}(Z(R))$ is continuous. -/
theorem continuous_centerRestrict : Continuous (centerRestrict R) := by
  rw [continuous_iff_isClosed]; intro Z hZ
  obtain ⟨s, rfl⟩ := (_root_.PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZ
  have hpre : centerRestrict R ⁻¹' _root_.PrimeSpectrum.zeroLocus s =
      TwoSidedIdeal.PrimeSpectrum.hull (TwoSidedIdeal.span ((Subring.center R).subtype '' s)) := by
    ext P; simp only [Set.mem_preimage, _root_.PrimeSpectrum.mem_zeroLocus, centerRestrict_asIdeal,
      TwoSidedIdeal.PrimeSpectrum.mem_hull, TwoSidedIdeal.span_le, Set.image_subset_iff]; rfl
  rw [hpre]; exact TwoSidedIdeal.PrimeSpectrum.isClosed_hull _
end CenterRestriction

section CentralOrePreliminaries
variable {R : Type*} [Ring R]
/-- Any multiplicative submonoid `S` consisting of central elements of `R` is an `OreSet`. -/
@[implicit_reducible]
def oreSetOfCentral {S : Submonoid R} (hcent : ∀ s ∈ S, ∀ r : R, r * s = s * r) : OreSet S where
  ore_right_cancel r₁ r₂ s h := ⟨s, by rw [← hcent s.1 s.2 r₁, ← hcent s.1 s.2 r₂, h]⟩
  oreNum r _ := r
  oreDenom _ s := s
  ore_eq r s := (hcent s.1 s.2 r).symm
/-- Multiplication formula `(r₁ /ₒ s₁) * (r₂ /ₒ s₂) = (r₁ * r₂) /ₒ (s₂ * s₁)` for central `S`. -/
theorem oreDiv_mul_oreDiv_of_central {S : Submonoid R} [OreSet S]
    (hcent : ∀ s ∈ S, ∀ r : R, r * s = s * r) (r₁ r₂ : R) (s₁ s₂ : S) :
    (r₁ /ₒ s₁) * (r₂ /ₒ s₂) = (r₁ * r₂) /ₒ (s₂ * s₁) :=
  OreLocalization.oreDiv_mul_char r₁ r₂ s₁ s₂ r₁ s₂ (hcent s₂.1 s₂.2 r₁).symm
/-- Any central multiplicative submonoid `S` not containing `0` is a two-sided denominator set. -/
theorem isTwoSidedDenominatorSet_of_central {S : Submonoid R} (h0 : (0 : R) ∉ S)
    (hcent : ∀ s ∈ S, ∀ r : R, r * s = s * r) : IsDenominatorSet S := by
  rw [isDenominatorSet_iff, isLeftDenominatorSet_iff, isRightDenominatorSet_iff]
  exact ⟨⟨h0, fun r s ↦ ⟨r, s, (hcent s.1 s.2 r).symm⟩,
      fun r ⟨s, hrs⟩ ↦ ⟨s, by rw [← hcent s.1 s.2 r, hrs]⟩⟩,
    ⟨h0, fun r s ↦ ⟨r, s, hcent s.1 s.2 r⟩,
      fun r ⟨s, hsr⟩ ↦ ⟨s, by rw [hcent s.1 s.2 r, hsr]⟩⟩⟩
/-- Any central Ore set `S` respects the two-sided ideal structure of `R`. -/
theorem respectsIdealStructure_of_central {S : Submonoid R} [OreSet S]
    (hcent : ∀ s ∈ S, ∀ r : R, r * s = s * r) : RespectsIdealStructure S := by
  rw [respectsIdealStructure_iff_forall_mul_mem]
  exact fun I r s hs hrs ↦ ⟨s, hs, by rwa [← hcent s hs r]⟩
/-- Contraction of a prime two-sided ideal along an ideal-preserving localization is prime. -/
theorem contractTwoSidedIdeal_isPrime_of_respectsIdealStructure {S : Submonoid R} [OreSet S]
    (hresp : RespectsIdealStructure S) {Q : TwoSidedIdeal R[S⁻¹]} (hQ : Q.IsPrime) :
    (contractTwoSidedIdeal S Q).IsPrime := by
  rw [TwoSidedIdeal.isPrime_iff]; refine ⟨fun htop ↦ hQ.ne_top ?_, fun {A B} hAB ↦ ?_⟩
  · rw [← mapTwoSidedIdeal_contractTwoSidedIdeal S Q, ← TwoSidedIdeal.asIdeal_eq_top_iff,
      Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal, mem_mapTwoSidedIdeal_iff]
    have h1 : (1 : R) ∈ (contractTwoSidedIdeal S Q).asIdeal :=
      htop ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : TwoSidedIdeal R).asIdeal)
    exact ⟨1, 1, TwoSidedIdeal.mem_asIdeal.mp h1, OreLocalization.one_def⟩
  · have hA2 := respectsIdealStructure_iff.mp hresp A
    have hB2 := respectsIdealStructure_iff.mp hresp B
    have hmul : mapTwoSidedIdeal S A hA2 * mapTwoSidedIdeal S B hB2 ≤ Q := by
      rw [mapTwoSidedIdeal_mul S A B hA2 hB2, ← mapTwoSidedIdeal_contractTwoSidedIdeal S Q]
      exact mapTwoSidedIdeal_mono S hAB _ _
    exact (hQ.le_or_le hmul).imp
      (fun hA ↦ (le_saturateTwoSidedIdeal S A).trans
        (contractTwoSidedIdeal_mapTwoSidedIdeal S A hA2 ▸ contractTwoSidedIdeal_mono S hA))
      (fun hB ↦ (le_saturateTwoSidedIdeal S B).trans
        (contractTwoSidedIdeal_mapTwoSidedIdeal S B hB2 ▸ contractTwoSidedIdeal_mono S hB))
/-- For central `S`, every prime two-sided ideal `P` disjoint from `S` is $S$-saturated. -/
theorem saturateTwoSidedIdeal_eq_self_of_central {S : Submonoid R} [OreSet S]
    (hcent : ∀ s ∈ S, ∀ r : R, r * s = s * r) {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (hdisj : Disjoint (P : Set R) (S : Set R)) : saturateTwoSidedIdeal S P = P := by
  refine le_antisymm (fun x hx ↦ ?_) (le_saturateTwoSidedIdeal S P)
  rcases mem_saturateTwoSidedIdeal_iff.mp hx with ⟨s, hs, hsx⟩
  refine (hP.mem_or_mem_of_forall_mul_mul_mem fun r ↦ ?_).resolve_left
    fun hsP ↦ Set.disjoint_left.mp hdisj hsP hs
  rw [← hcent s hs r, mul_assoc]; exact P.mul_mem_left r _ hsx
end CentralOrePreliminaries

section CentralPrimeLocalizationDefs
variable {R : Type*} [Ring R]
/-- Central multiplicative submonoid $S_\mathfrak{q} = Z(R) \setminus \mathfrak{q} \subseteq R$. -/
def centerPrimeComplSubmonoid (q : Ideal (Subring.center R)) [q.IsPrime] : Submonoid R :=
  q.primeCompl.map (Subring.center R).subtype
theorem centerPrimeComplSubmonoid_def (q : Ideal (Subring.center R)) [q.IsPrime] :
    centerPrimeComplSubmonoid q = q.primeCompl.map (Subring.center R).subtype := by
  unfold centerPrimeComplSubmonoid; rfl
@[simp, grind =] theorem mem_centerPrimeComplSubmonoid_iff {q : Ideal (Subring.center R)}
    [q.IsPrime] {s : R} :
    s ∈ centerPrimeComplSubmonoid q ↔ ∃ z : Subring.center R, z ∉ q ∧ (z : R) = s := by
  rw [centerPrimeComplSubmonoid_def, Submonoid.mem_map]
  exact ⟨fun ⟨z, hz, hzs⟩ ↦ ⟨z, hz, hzs⟩, fun ⟨z, hz, hzs⟩ ↦ ⟨z, hz, hzs⟩⟩
theorem centerPrimeComplSubmonoid_comm (q : Ideal (Subring.center R)) [q.IsPrime]
    {s : R} (hs : s ∈ centerPrimeComplSubmonoid q) (r : R) : r * s = s * r := by
  rcases mem_centerPrimeComplSubmonoid_iff.mp hs with ⟨z, _, rfl⟩
  exact Subring.mem_center_iff.mp z.2 r
theorem zero_notMem_centerPrimeComplSubmonoid (q : Ideal (Subring.center R)) [q.IsPrime] :
    (0 : R) ∉ centerPrimeComplSubmonoid q := by
  rintro ⟨z, hz, hz0⟩; have hz_zero : z = 0 := Subtype.ext hz0; exact hz (hz_zero ▸ q.zero_mem)
/-- $S_\mathfrak{q} = Z(R) \setminus \mathfrak{q}$ is a two-sided denominator set of `R`. -/
theorem isTwoSidedDenominatorSet_centerPrimeComplSubmonoid
    (q : Ideal (Subring.center R)) [q.IsPrime] :
    IsDenominatorSet (centerPrimeComplSubmonoid q) :=
  isTwoSidedDenominatorSet_of_central (zero_notMem_centerPrimeComplSubmonoid q)
    (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs)
/-- Canonical `OreSet` instance on `centerPrimeComplSubmonoid q`. -/
scoped instance instOreSetCenterPrimeComplSubmonoid (q : Ideal (Subring.center R)) [q.IsPrime] :
    OreSet (centerPrimeComplSubmonoid q) :=
  oreSetOfCentral (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs)
theorem respectsIdealStructure_centerPrimeComplSubmonoid
    (q : Ideal (Subring.center R)) [q.IsPrime] :
    RespectsIdealStructure (centerPrimeComplSubmonoid q) :=
  respectsIdealStructure_of_central (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs)
@[simp] theorem disjoint_centerPrimeComplSubmonoid_iff (q : Ideal (Subring.center R)) [q.IsPrime]
    (I : TwoSidedIdeal R) :
    Disjoint (I : Set R) (centerPrimeComplSubmonoid q : Set R) ↔ restrictToCenter I ≤ q := by
  simp only [Set.disjoint_left, SetLike.mem_coe, mem_centerPrimeComplSubmonoid_iff]
  refine ⟨fun h z hzI ↦ by_contra fun hzq ↦ h (mem_restrictToCenter_iff.mp hzI) ⟨z, hzq, rfl⟩,
    fun h x hxI ⟨z, hzq, hzx⟩ ↦ hzq (h (mem_restrictToCenter_iff.mpr (hzx ▸ hxI)))⟩
variable (R) in
/-- Central prime localization $R_\mathfrak{q} := S_\mathfrak{q}^{-1} R$ of `R` at `q`. -/
abbrev CenterPrimeLocalization (q : Ideal (Subring.center R)) [q.IsPrime] : Type _ :=
  R[(centerPrimeComplSubmonoid q)⁻¹]
/-- `CenterPrimeLocalization R q` is always a nontrivial ring. -/
scoped instance instNontrivialCenterPrimeLocalization (q : Ideal (Subring.center R)) [q.IsPrime] :
    Nontrivial (CenterPrimeLocalization R q) :=
  OreLocalization.nontrivial_iff.mpr (zero_notMem_centerPrimeComplSubmonoid q)
variable (R) in
/-- Two-sided ideal $R I$ of `R` generated by the image of an ideal `I` of `Subring.center R`. -/
def centerIdealSpan (I : Ideal (Subring.center R)) : TwoSidedIdeal R :=
  TwoSidedIdeal.span ((Subring.center R).subtype '' (I : Set (Subring.center R)))
theorem centerIdealSpan_def (I : Ideal (Subring.center R)) : centerIdealSpan R I =
    TwoSidedIdeal.span ((Subring.center R).subtype '' (I : Set (Subring.center R))) := by
  unfold centerIdealSpan; rfl
theorem subtype_mem_centerIdealSpan {I : Ideal (Subring.center R)} {z : Subring.center R}
    (hz : z ∈ I) : (z : R) ∈ centerIdealSpan R I := by
  rw [centerIdealSpan_def]; exact TwoSidedIdeal.subset_span ⟨z, hz, rfl⟩
theorem centerIdealSpan_le_iff {I : Ideal (Subring.center R)} {J : TwoSidedIdeal R} :
    centerIdealSpan R I ≤ J ↔ I ≤ restrictToCenter J := by
  rw [centerIdealSpan_def, TwoSidedIdeal.span_le, Set.image_subset_iff]
  exact ⟨fun h z hz ↦ mem_restrictToCenter_iff.mpr (h hz),
    fun h z hz ↦ mem_restrictToCenter_iff.mp (h hz)⟩
/-- Extension $I_\mathfrak{q} = S_\mathfrak{q}^{-1} I$ of `I` to `CenterPrimeLocalization R q`. -/
def localizeAtCenterPrime (q : Ideal (Subring.center R)) [q.IsPrime] (I : TwoSidedIdeal R) :
    TwoSidedIdeal (CenterPrimeLocalization R q) :=
  mapTwoSidedIdeal (centerPrimeComplSubmonoid q) I
    (respectsIdealStructure_iff.mp (respectsIdealStructure_centerPrimeComplSubmonoid q) I)
theorem localizeAtCenterPrime_def (q : Ideal (Subring.center R)) [q.IsPrime]
    (I : TwoSidedIdeal R) : localizeAtCenterPrime q I =
      mapTwoSidedIdeal (centerPrimeComplSubmonoid q) I
        (respectsIdealStructure_iff.mp (respectsIdealStructure_centerPrimeComplSubmonoid q) I) := by
  unfold localizeAtCenterPrime; rfl
@[simp, grind =] theorem mem_localizeAtCenterPrime_iff {q : Ideal (Subring.center R)} [q.IsPrime]
    {I : TwoSidedIdeal R} {w : CenterPrimeLocalization R q} : w ∈ localizeAtCenterPrime q I ↔
      ∃ (a : R) (s : centerPrimeComplSubmonoid q), a ∈ I ∧ w = a /ₒ s := by
  rw [localizeAtCenterPrime_def]; exact mem_mapTwoSidedIdeal_iff _ I _
theorem localizeAtCenterPrime_mono (q : Ideal (Subring.center R)) [q.IsPrime]
    {I J : TwoSidedIdeal R} (h : I ≤ J) :
    localizeAtCenterPrime q I ≤ localizeAtCenterPrime q J := by
  rw [localizeAtCenterPrime_def, localizeAtCenterPrime_def]; exact mapTwoSidedIdeal_mono _ h _ _
@[simp] theorem localizeAtCenterPrime_contractTwoSidedIdeal (q : Ideal (Subring.center R))
    [q.IsPrime] (Q : TwoSidedIdeal (CenterPrimeLocalization R q)) :
    localizeAtCenterPrime q (contractTwoSidedIdeal (centerPrimeComplSubmonoid q) Q) = Q := by
  rw [localizeAtCenterPrime_def]
  exact mapTwoSidedIdeal_contractTwoSidedIdeal (centerPrimeComplSubmonoid q) Q
theorem contractTwoSidedIdeal_localizeAtCenterPrime (q : Ideal (Subring.center R)) [q.IsPrime]
    (I : TwoSidedIdeal R) :
    contractTwoSidedIdeal (centerPrimeComplSubmonoid q) (localizeAtCenterPrime q I) =
      saturateTwoSidedIdeal (centerPrimeComplSubmonoid q) I := by
  rw [localizeAtCenterPrime_def]
  exact contractTwoSidedIdeal_mapTwoSidedIdeal (centerPrimeComplSubmonoid q) I _

variable (R) in
/-- The extended central ideal $R_\mathfrak{q}\mathfrak{q}$ of `CenterPrimeLocalization R q`. -/
def centerPrimeMaxIdeal (q : Ideal (Subring.center R)) [q.IsPrime] :
    TwoSidedIdeal (CenterPrimeLocalization R q) :=
  localizeAtCenterPrime q (centerIdealSpan R q)
theorem centerPrimeMaxIdeal_def (q : Ideal (Subring.center R)) [q.IsPrime] :
    centerPrimeMaxIdeal R q = localizeAtCenterPrime q (centerIdealSpan R q) := by
  unfold centerPrimeMaxIdeal; rfl
theorem numeratorRingHom_subtype_mem_centerPrimeMaxIdeal {q : Ideal (Subring.center R)} [q.IsPrime]
    {z : Subring.center R} (hz : z ∈ q) :
    numeratorRingHom (S := centerPrimeComplSubmonoid q) (z : R) ∈ centerPrimeMaxIdeal R q := by
  rw [centerPrimeMaxIdeal_def, mem_localizeAtCenterPrime_iff]
  exact ⟨(z : R), 1, subtype_mem_centerIdealSpan hz, numeratorRingHom_apply _⟩
end CentralPrimeLocalizationDefs

section ResidueTensorAndPrimeMap
variable {R : Type*} [Ring R]
/-- Unital ring homomorphism out of `A ⧸ I` induced by `f : A →+* B` vanishing on `I`. -/
def quotientLiftRingHom {A B : Type*} [Ring A] [Ring B] (I : TwoSidedIdeal A)
    (f : A →+* B) (hf : ∀ a ∈ I, f a = 0) : (A ⧸ I) →+* B :=
  { TwoSidedIdeal.Quotient.lift I f.toNonUnitalRingHom hf with
    map_one' := by
      rw [← map_one (TwoSidedIdeal.Quotient.mkRingHom I), TwoSidedIdeal.Quotient.coe_mkRingHom]
      exact (TwoSidedIdeal.Quotient.lift_mk I f.toNonUnitalRingHom hf 1).trans (map_one f) }
@[simp] theorem quotientLiftRingHom_mk {A B : Type*} [Ring A] [Ring B] (I : TwoSidedIdeal A)
    (f : A →+* B) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    quotientLiftRingHom I f hf (TwoSidedIdeal.Quotient.mk I a) = f a :=
  TwoSidedIdeal.Quotient.lift_mk I f.toNonUnitalRingHom hf a
/-- Images of central elements of `R` in `CenterPrimeLocalization R q` are central. -/
theorem numeratorRingHom_center_comm (q : Ideal (Subring.center R)) [q.IsPrime]
    (z : Subring.center R) (w : CenterPrimeLocalization R q) :
    numeratorRingHom (S := centerPrimeComplSubmonoid q) (z : R) * w =
      w * numeratorRingHom (S := centerPrimeComplSubmonoid q) (z : R) := by
  induction w using OreLocalization.ind with
  | _ r s =>
    rw [numeratorRingHom_apply,
      oreDiv_mul_oreDiv_of_central (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs),
      oreDiv_mul_oreDiv_of_central (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs),
      mul_one, one_mul, Subring.mem_center_iff.mp z.2 r]
/-- Elements of `centerPrimeComplSubmonoid q` map to units in `CenterPrimeLocalization R q`. -/
theorem isUnit_numeratorRingHom_of_mem (q : Ideal (Subring.center R)) [q.IsPrime]
    (s : centerPrimeComplSubmonoid q) :
    IsUnit (numeratorRingHom (S := centerPrimeComplSubmonoid q) (s : R)) := by
  refine ⟨⟨numeratorRingHom (s : R), (1 : R) /ₒ s, ?_, ?_⟩, rfl⟩
  · rw [numeratorRingHom_apply]; simpa only [OneMemClass.coe_one] using OreLocalization.mul_inv s 1
  · rw [numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
    exact OreLocalization.div_eq_one' s.2
/-- Any unit of `B` lying in `Subring.center B` is already a unit in `Subring.center B`. -/
theorem isUnit_in_center_of_isUnit {B : Type*} [Ring B] {u : Bˣ}
    (hu : (u : B) ∈ Subring.center B) : IsUnit (⟨(u : B), hu⟩ : Subring.center B) := by
  have hinv : (↑u⁻¹ : B) ∈ Subring.center B := Subring.mem_center_iff.mpr fun x ↦ by
    have h := congr_arg (fun y ↦ (↑u⁻¹ : B) * y * (↑u⁻¹ : B)) (Subring.mem_center_iff.mp hu x)
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one] using h.symm
  exact ⟨⟨⟨(u : B), hu⟩, ⟨↑u⁻¹, hinv⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, rfl⟩

variable (R) in
private abbrev CpQuot (q : Ideal (Subring.center R)) [q.IsPrime] :=
  (CenterPrimeLocalization R q) ⧸ (centerPrimeMaxIdeal R q)
private lemma residueField_surj_mul (q : Ideal (Subring.center R)) [q.IsPrime]
    (k : q.ResidueField) : ∃ (a : Subring.center R) (u : q.primeCompl),
      k * algebraMap (Subring.center R) q.ResidueField u.1 =
        algebraMap (Subring.center R) q.ResidueField a := by
  obtain ⟨loc_x, rfl⟩ := IsLocalRing.residue_surjective k
  obtain ⟨⟨a, u⟩, hloc⟩ := IsLocalization.surj q.primeCompl loc_x
  have h := congr_arg (IsLocalRing.residue (Localization.AtPrime q)) hloc; rw [map_mul] at h
  exact ⟨a, u, by
    simpa only [IsScalarTower.algebraMap_apply (Subring.center R) (Localization.AtPrime q)
      q.ResidueField, IsLocalRing.ResidueField.algebraMap_eq] using h⟩
private lemma isUnit_includeRight_centerPrimeCompl (q : Ideal (Subring.center R)) [q.IsPrime]
    (s : centerPrimeComplSubmonoid q) : IsUnit ((Algebra.TensorProduct.includeRight
      (R := Subring.center R) (A := q.ResidueField) (B := R)).toRingHom s.1) := by
  rcases mem_centerPrimeComplSubmonoid_iff.mp s.2 with ⟨z, hzq, hzs⟩; rw [← hzs]
  have hf0 : (Algebra.TensorProduct.includeRight (R := Subring.center R)
      (A := q.ResidueField) (B := R)).toRingHom (z : R) =
      (algebraMap (Subring.center R) q.ResidueField z) ⊗ₜ[Subring.center R] 1 := by
    change (1 : q.ResidueField) ⊗ₜ[Subring.center R] (algebraMap (Subring.center R) R z) = _
    rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  rw [hf0]; exact IsUnit.map Algebra.TensorProduct.includeLeftRingHom
    (IsUnit.mk0 _ fun h0 ↦ hzq (Ideal.algebraMap_residueField_eq_zero.mp h0))
variable (R) in
private noncomputable def includeRightUnitsHom (q : Ideal (Subring.center R)) [q.IsPrime] :
    centerPrimeComplSubmonoid q →* (TensorProduct (Subring.center R) q.ResidueField R)ˣ where
  toFun s := (isUnit_includeRight_centerPrimeCompl q s).unit
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)
variable (R) in
private noncomputable def centerPrimeToTensorAux (q : Ideal (Subring.center R)) [q.IsPrime] :
    CenterPrimeLocalization R q →+* TensorProduct (Subring.center R) q.ResidueField R :=
  OreLocalization.universalHom (Algebra.TensorProduct.includeRight (R := Subring.center R)
    (A := q.ResidueField) (B := R)).toRingHom (includeRightUnitsHom R q) fun _ ↦ rfl
private lemma centerPrimeToTensorAux_numeratorRingHom (q : Ideal (Subring.center R)) [q.IsPrime]
    (r : R) : centerPrimeToTensorAux R q (numeratorRingHom r) = 1 ⊗ₜ[Subring.center R] r :=
  OreLocalization.universalHom_commutes _ _ _
private lemma centerPrimeMaxIdeal_ker_toTensorAux (q : Ideal (Subring.center R)) [q.IsPrime] :
    ∀ w ∈ centerPrimeMaxIdeal R q, centerPrimeToTensorAux R q w = 0 := by
  intro w hw; rw [centerPrimeMaxIdeal_def, mem_localizeAtCenterPrime_iff] at hw
  rcases hw with ⟨a, s, ha, rfl⟩
  have hle : centerIdealSpan R q ≤
      TwoSidedIdeal.ker ((centerPrimeToTensorAux R q).comp numeratorRingHom) := by
    rw [centerIdealSpan_le_iff]; intro z hz
    rw [mem_restrictToCenter_iff, TwoSidedIdeal.mem_ker, RingHom.comp_apply,
      centerPrimeToTensorAux_numeratorRingHom]
    change (1 : q.ResidueField) ⊗ₜ[Subring.center R] (algebraMap (Subring.center R) R z) = 0
    rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply,
      Ideal.algebraMap_residueField_eq_zero.mpr hz, TensorProduct.zero_tmul]
  have ha0 := (TwoSidedIdeal.mem_ker ((centerPrimeToTensorAux R q).comp numeratorRingHom)).mp
    (hle ha)
  have hdecomp : (a /ₒ s : CenterPrimeLocalization R q) = ((1 : R) /ₒ s) * numeratorRingHom a := by
    rw [numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
  rw [RingHom.comp_apply] at ha0; rw [hdecomp, map_mul, ha0, mul_zero]
variable (R) in
private noncomputable def centerPrimeQuotientToTensorHom
    (q : Ideal (Subring.center R)) [q.IsPrime] :
    CpQuot R q →+* TensorProduct (Subring.center R) q.ResidueField R :=
  quotientLiftRingHom (centerPrimeMaxIdeal R q) (centerPrimeToTensorAux R q)
    (centerPrimeMaxIdeal_ker_toTensorAux q)
variable (R) in
private def centerToQuotientHom (q : Ideal (Subring.center R)) [q.IsPrime] :
    Subring.center R →+* CpQuot R q :=
  ((TwoSidedIdeal.Quotient.mkRingHom (centerPrimeMaxIdeal R q)).comp
    (numeratorRingHom (S := centerPrimeComplSubmonoid q))).comp (Subring.center R).subtype
private lemma centerToQuotientHom_apply (q : Ideal (Subring.center R)) [q.IsPrime]
    (z : Subring.center R) : centerToQuotientHom R q z =
      TwoSidedIdeal.Quotient.mkRingHom (centerPrimeMaxIdeal R q)
        (numeratorRingHom (S := centerPrimeComplSubmonoid q) (z : R)) := rfl
private lemma centerToQuotientHom_comm (q : Ideal (Subring.center R)) [q.IsPrime]
    (z : Subring.center R) (x : CpQuot R q) :
    centerToQuotientHom R q z * x = x * centerToQuotientHom R q z := by
  obtain ⟨w, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (centerPrimeMaxIdeal R q) x
  rw [← TwoSidedIdeal.Quotient.coe_mkRingHom, centerToQuotientHom_apply, ← map_mul, ← map_mul,
    numeratorRingHom_center_comm]
variable (R) in
private def centerToQuotientCenterHom (q : Ideal (Subring.center R)) [q.IsPrime] :
    Subring.center R →+* Subring.center (CpQuot R q) :=
  (centerToQuotientHom R q).codRestrict (Subring.center _) fun z ↦
    Subring.mem_center_iff.mpr fun x ↦ (centerToQuotientHom_comm q z x).symm
variable (R) in
private noncomputable def residueFieldToQuotientCenterHom
    (q : Ideal (Subring.center R)) [q.IsPrime] : q.ResidueField →+* Subring.center (CpQuot R q) :=
  Ideal.ResidueField.lift q (centerToQuotientCenterHom R q)
    (fun z hz ↦ RingHom.mem_ker.mpr <| Subtype.ext <| by
      change centerToQuotientHom R q z = 0
      rw [centerToQuotientHom_apply, TwoSidedIdeal.Quotient.coe_mkRingHom,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact numeratorRingHom_subtype_mem_centerPrimeMaxIdeal hz)
    (fun z hz ↦ by
      rcases IsUnit.map (TwoSidedIdeal.Quotient.mkRingHom (centerPrimeMaxIdeal R q))
        (isUnit_numeratorRingHom_of_mem q
          ⟨(z : R), mem_centerPrimeComplSubmonoid_iff.mpr ⟨z, hz, rfl⟩⟩) with ⟨u, hu⟩
      have hmem : (u : CpQuot R q) ∈ Subring.center _ := by
        rw [hu]; exact (centerToQuotientCenterHom R q z).2
      have hisu := isUnit_in_center_of_isUnit hmem
      have heq : (⟨(u : CpQuot R q), hmem⟩ : Subring.center _) = centerToQuotientCenterHom R q z :=
        Subtype.ext hu
      change IsUnit (centerToQuotientCenterHom R q z); exact heq ▸ hisu)
variable (R) in
private noncomputable def residueFieldToQuotientHom (q : Ideal (Subring.center R)) [q.IsPrime] :
    q.ResidueField →+* CpQuot R q :=
  (Subring.center _).subtype.comp (residueFieldToQuotientCenterHom R q)
private lemma residueFieldToQuotientHom_algebraMap (q : Ideal (Subring.center R)) [q.IsPrime]
    (z : Subring.center R) :
    residueFieldToQuotientHom R q (algebraMap (Subring.center R) q.ResidueField z) =
      centerToQuotientHom R q z := by
  unfold residueFieldToQuotientHom residueFieldToQuotientCenterHom
  rw [RingHom.comp_apply, Ideal.ResidueField.lift_algebraMap]; rfl
private lemma residueFieldToQuotientHom_comm (q : Ideal (Subring.center R)) [q.IsPrime]
    (k : q.ResidueField) (x : CpQuot R q) :
    residueFieldToQuotientHom R q k * x = x * residueFieldToQuotientHom R q k :=
  (Subring.mem_center_iff.mp (residueFieldToQuotientCenterHom R q k).2 x).symm
variable (R) in
private noncomputable def centerPrimeTensorBilinear (q : Ideal (Subring.center R)) [q.IsPrime] :
    let _ : Module (Subring.center R) (CpQuot R q) := Module.compHom _ (centerToQuotientHom R q)
    q.ResidueField →ₗ[Subring.center R] R →ₗ[Subring.center R] CpQuot R q :=
  let _ : Module (Subring.center R) (CpQuot R q) := Module.compHom _ (centerToQuotientHom R q)
  let gR := (TwoSidedIdeal.Quotient.mkRingHom (centerPrimeMaxIdeal R q)).comp
    (numeratorRingHom (S := centerPrimeComplSubmonoid q))
  { toFun := fun k ↦
      { toFun := fun r ↦ residueFieldToQuotientHom R q k * gR r
        map_add' := fun _ _ ↦ by rw [map_add, mul_add]
        map_smul' := fun z r ↦ by
          change residueFieldToQuotientHom R q k * gR ((z : R) * r) =
            centerToQuotientHom R q z * (residueFieldToQuotientHom R q k * gR r)
          have hgz : gR (z : R) = centerToQuotientHom R q z := rfl
          rw [map_mul gR, hgz, ← mul_assoc, ← centerToQuotientHom_comm q z, mul_assoc] }
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by dsimp; rw [map_add, add_mul]
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      dsimp; rw [Algebra.smul_def, map_mul, residueFieldToQuotientHom_algebraMap, mul_assoc]; rfl }
variable (R) in
private noncomputable def centerPrimeTensorToQuotientHom
    (q : Ideal (Subring.center R)) [q.IsPrime] :
    TensorProduct (Subring.center R) q.ResidueField R →+* CpQuot R q :=
  let _ : Module (Subring.center R) (CpQuot R q) := Module.compHom _ (centerToQuotientHom R q)
  let gR := (TwoSidedIdeal.Quotient.mkRingHom (centerPrimeMaxIdeal R q)).comp
    (numeratorRingHom (S := centerPrimeComplSubmonoid q))
  let ψ := TensorProduct.lift (centerPrimeTensorBilinear R q)
  { toFun := ψ
    map_one' := by change residueFieldToQuotientHom R q 1 * gR 1 = 1; rw [map_one, map_one, one_mul]
    map_zero' := map_zero ψ
    map_add' := map_add ψ
    map_mul' := fun x y ↦ by
      refine TensorProduct.inductionOn x (fun k₁ r₁ ↦ ?_)
        (fun u v hu hv ↦ by rw [add_mul, map_add, map_add, hu, hv, add_mul])
      refine TensorProduct.inductionOn y (fun k₂ r₂ ↦ ?_)
        (fun u v hu hv ↦ by rw [mul_add, map_add, map_add, hu, hv, mul_add])
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change residueFieldToQuotientHom R q (k₁ * k₂) * gR (r₁ * r₂) =
        (residueFieldToQuotientHom R q k₁ * gR r₁) * (residueFieldToQuotientHom R q k₂ * gR r₂)
      rw [map_mul, map_mul, mul_assoc (residueFieldToQuotientHom R q k₁),
        ← mul_assoc (residueFieldToQuotientHom R q k₂),
        residueFieldToQuotientHom_comm q k₂ (gR r₁)]
      simp only [mul_assoc] }
private lemma centerPrimeTensorToQuotientHom_tmul (q : Ideal (Subring.center R)) [q.IsPrime]
    (k : q.ResidueField) (r : R) :
    centerPrimeTensorToQuotientHom R q (k ⊗ₜ[Subring.center R] r) =
      residueFieldToQuotientHom R q k *
        TwoSidedIdeal.Quotient.mk (centerPrimeMaxIdeal R q) (numeratorRingHom r) := by
  unfold centerPrimeTensorToQuotientHom centerPrimeTensorBilinear
  simp [TwoSidedIdeal.Quotient.coe_mkRingHom]

variable (R) in
/-- Canonical ring isomorphism $R_\mathfrak{q} / R_\mathfrak{q}\mathfrak{q} \simeq
\kappa(\mathfrak{q}) \otimes_{Z(R)} R$. -/
noncomputable def centerPrimeQuotientEquivTensor (q : Ideal (Subring.center R)) [q.IsPrime] :
    ((CenterPrimeLocalization R q) ⧸ (centerPrimeMaxIdeal R q)) ≃+*
      TensorProduct (Subring.center R) q.ResidueField R :=
  { centerPrimeQuotientToTensorHom R q with
    invFun := centerPrimeTensorToQuotientHom R q
    left_inv := fun x ↦ by
      let φ := algebraMap (Subring.center R) q.ResidueField
      obtain ⟨w, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (centerPrimeMaxIdeal R q) x
      induction w using OreLocalization.ind with
      | _ r s =>
        rcases mem_centerPrimeComplSubmonoid_iff.mp s.2 with ⟨z, hzq, hzs⟩
        let s0 : centerPrimeComplSubmonoid q :=
          ⟨(z : R), mem_centerPrimeComplSubmonoid_iff.mpr ⟨z, hzq, rfl⟩⟩
        have hs_eq : s = s0 := Subtype.ext hzs.symm; subst hs_eq
        let π := TwoSidedIdeal.Quotient.mkRingHom (centerPrimeMaxIdeal R q)
        have hk_ne : φ z ≠ 0 := fun h0 ↦ hzq (Ideal.algebraMap_residueField_eq_zero.mp h0)
        have hz_num : centerPrimeToTensorAux R q (numeratorRingHom (z : R)) =
            (φ z) ⊗ₜ[Subring.center R] 1 := by
          rw [centerPrimeToTensorAux_numeratorRingHom]
          change (1 : q.ResidueField) ⊗ₜ[Subring.center R] (algebraMap (Subring.center R) R z) = _
          rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
        have h_one_div : centerPrimeToTensorAux R q ((1 : R) /ₒ s0) *
            ((φ z) ⊗ₜ[Subring.center R] 1) = 1 := by
          rw [← hz_num, ← map_mul, numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul,
            OreLocalization.div_eq_one' s0.2, map_one]
        have hinv_eq : centerPrimeToTensorAux R q ((1 : R) /ₒ s0) =
            (φ z)⁻¹ ⊗ₜ[Subring.center R] 1 := by
          have h := congr_arg (· * ((φ z)⁻¹ ⊗ₜ[Subring.center R] 1)) h_one_div
          simpa only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hk_ne,
            mul_one, one_mul, ← Algebra.TensorProduct.one_def] using h
        have h_to : centerPrimeQuotientToTensorHom R q
            (TwoSidedIdeal.Quotient.mk (centerPrimeMaxIdeal R q) (r /ₒ s0)) =
            (φ z)⁻¹ ⊗ₜ[Subring.center R] r := by
          unfold centerPrimeQuotientToTensorHom; rw [quotientLiftRingHom_mk]
          have hsplit : (r /ₒ s0) = ((1 : R) /ₒ s0) * numeratorRingHom r := by
            rw [numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
          rw [hsplit, map_mul, hinv_eq, centerPrimeToTensorAux_numeratorRingHom,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        change centerPrimeTensorToQuotientHom R q (centerPrimeQuotientToTensorHom R q _) = _
        rw [h_to, centerPrimeTensorToQuotientHom_tmul]
        have hz_inv : residueFieldToQuotientHom R q (φ z)⁻¹ * π (numeratorRingHom (z : R)) = 1 := by
          change residueFieldToQuotientHom R q _ * centerToQuotientHom R q z = 1
          rw [← residueFieldToQuotientHom_algebraMap, ← map_mul, inv_mul_cancel₀ hk_ne, map_one]
        have hs0_inv : π (numeratorRingHom (z : R)) * π ((1 : R) /ₒ s0) = 1 := by
          rw [← map_mul, numeratorRingHom_apply]
          simpa only [OneMemClass.coe_one, map_one] using congr_arg π (OreLocalization.mul_inv s0 1)
        have h_eq_inv : residueFieldToQuotientHom R q (φ z)⁻¹ = π ((1 : R) /ₒ s0) := by
          have h := congr_arg (· * π ((1 : R) /ₒ s0)) hz_inv
          simpa only [mul_assoc, hs0_inv, mul_one, one_mul] using h
        rw [← TwoSidedIdeal.Quotient.coe_mkRingHom]
        change residueFieldToQuotientHom R q _ * π (numeratorRingHom r) = π (r /ₒ s0)
        rw [h_eq_inv, ← map_mul, numeratorRingHom_apply, OreLocalization.one_div_mul, one_mul]
    right_inv := fun t ↦ by
      let φ := algebraMap (Subring.center R) q.ResidueField
      let F := (centerPrimeQuotientToTensorHom R q).comp (centerPrimeTensorToQuotientHom R q)
      have hcomp : F = RingHom.id _ := by
        refine Algebra.TensorProduct.ringHom_ext ?_ ?_
        · have h_alg : ∀ z : Subring.center R,
              F ((φ z) ⊗ₜ[Subring.center R] 1) = (φ z) ⊗ₜ[Subring.center R] 1 := fun z ↦ by
            change centerPrimeQuotientToTensorHom R q (centerPrimeTensorToQuotientHom R q _) = _
            rw [centerPrimeTensorToQuotientHom_tmul, residueFieldToQuotientHom_algebraMap,
              map_one, ← TwoSidedIdeal.Quotient.coe_mkRingHom, map_one, mul_one]
            change centerPrimeQuotientToTensorHom R q
              (TwoSidedIdeal.Quotient.mkRingHom _ (numeratorRingHom (z : R))) = _
            rw [TwoSidedIdeal.Quotient.coe_mkRingHom]; unfold centerPrimeQuotientToTensorHom
            rw [quotientLiftRingHom_mk, centerPrimeToTensorAux_numeratorRingHom]
            change (1 : q.ResidueField) ⊗ₜ[Subring.center R] (algebraMap (Subring.center R) R z) = _
            rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
          ext k; simp only [RingHom.comp_apply, RingHom.id_apply,
            Algebra.TensorProduct.includeLeftRingHom_apply]
          obtain ⟨a, u, hku⟩ := residueField_surj_mul q k
          have hu_ne : φ u.1 ≠ 0 := fun h0 ↦ u.2 (Ideal.algebraMap_residueField_eq_zero.mp h0)
          have hmul_eq : F (k ⊗ₜ[Subring.center R] 1) * ((φ u.1) ⊗ₜ[Subring.center R] 1) =
              (φ a) ⊗ₜ[Subring.center R] 1 := by
            rw [← h_alg u.1, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hku, h_alg a]
          have h := congr_arg (· * ((φ u.1)⁻¹ ⊗ₜ[Subring.center R] 1)) hmul_eq
          rw [← hku] at h
          simpa only [F, φ, RingHom.comp_apply, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
            mul_inv_cancel₀ hu_ne, mul_one, ← Algebra.TensorProduct.one_def] using h
        · ext r; simp only [F, RingHom.comp_apply, RingHom.id_apply,
            Algebra.TensorProduct.includeRight_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            centerPrimeTensorToQuotientHom_tmul, map_one, one_mul]
          unfold centerPrimeQuotientToTensorHom
          rw [quotientLiftRingHom_mk, centerPrimeToTensorAux_numeratorRingHom]
      exact DFunLike.congr_fun hcomp t }

/-- For `P` prime with $P \cap Z(R) \subseteq \mathfrak{q}$, $P_\mathfrak{q}$ is prime. -/
theorem localizeAtCenterPrime_isPrime {q : Ideal (Subring.center R)} [q.IsPrime]
    {P : TwoSidedIdeal R} (hP : P.IsPrime) (hle : restrictToCenter P ≤ q) :
    (localizeAtCenterPrime q P).IsPrime := by
  rw [localizeAtCenterPrime_def]
  exact mapTwoSidedIdeal_isPrime_of_saturate_eq hP
    (saturateTwoSidedIdeal_eq_self_of_central (fun _ hs ↦ centerPrimeComplSubmonoid_comm q hs) hP
      ((disjoint_centerPrimeComplSubmonoid_iff q P).mpr hle)) _
/-- Disjointness-form of `localizeAtCenterPrime_isPrime`. -/
theorem localizeAtCenterPrime_isPrime_of_disjoint {q : Ideal (Subring.center R)} [q.IsPrime]
    {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (hdisj : Disjoint (P : Set R) (centerPrimeComplSubmonoid q : Set R)) :
    (localizeAtCenterPrime q P).IsPrime :=
  localizeAtCenterPrime_isPrime hP ((disjoint_centerPrimeComplSubmonoid_iff q P).mp hdisj)
/-- Image of $S_\mathfrak{q}$ in `R ⧸ P` is a two-sided denominator set when $P \cap Z \le q$. -/
theorem isTwoSidedDenominatorSet_map_quotient_centerPrimeComplSubmonoid
    {q : Ideal (Subring.center R)} [q.IsPrime] {P : TwoSidedIdeal R}
    (hle : restrictToCenter P ≤ q) : IsDenominatorSet
      ((centerPrimeComplSubmonoid q).map (TwoSidedIdeal.Quotient.mkRingHom P)) := by
  refine isTwoSidedDenominatorSet_of_central ?_ ?_
  · rintro ⟨s, hs, hs0⟩
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hs0
    exact Set.disjoint_left.mp ((disjoint_centerPrimeComplSubmonoid_iff q P).mpr hle) hs0 hs
  · rintro _ ⟨s, hs, rfl⟩ x; obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P x
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, ← map_mul,
      centerPrimeComplSubmonoid_comm q hs r]
/-- Canonical ring isomorphism $R_\mathfrak{q} / P_\mathfrak{q} \simeq (R / P)_\mathfrak{q}$. -/
noncomputable def quotientLocalizeAtCenterPrimeEquiv {q : Ideal (Subring.center R)} [q.IsPrime]
    {P : TwoSidedIdeal R} (hle : restrictToCenter P ≤ q) :
    let hDen := (isTwoSidedDenominatorSet_map_quotient_centerPrimeComplSubmonoid hle).1
    ((CenterPrimeLocalization R q) ⧸ localizeAtCenterPrime q P) ≃+*
      @OreLocalization (R ⧸ P) _
        ((centerPrimeComplSubmonoid q).map (TwoSidedIdeal.Quotient.mkRingHom P))
        hDen.oreSet (R ⧸ P) _ := by
  intro hDen; rw [localizeAtCenterPrime_def]
  exact OreLocalization.quotientMapTwoSidedIdealEquiv P _ hDen
/-- For `P` prime with $P \cap Z(R) \subseteq \mathfrak{q}$, $(R / P)_\mathfrak{q}$ is prime. -/
theorem isPrimeRing_quotientLocalizeAtCenterPrime {q : Ideal (Subring.center R)} [q.IsPrime]
    {P : TwoSidedIdeal R} (hP : P.IsPrime) (hle : restrictToCenter P ≤ q) :
    let hDen := (isTwoSidedDenominatorSet_map_quotient_centerPrimeComplSubmonoid hle).1
    @IsPrimeRing (@OreLocalization (R ⧸ P) _
      ((centerPrimeComplSubmonoid q).map (TwoSidedIdeal.Quotient.mkRingHom P))
      hDen.oreSet (R ⧸ P) _) _ := by
  intro hDen
  have hPrimeQ : IsPrimeRing ((CenterPrimeLocalization R q) ⧸ localizeAtCenterPrime q P) := by
    have _ : (localizeAtCenterPrime q P).IsPrime := localizeAtCenterPrime_isPrime hP hle
    infer_instance
  exact (quotientLocalizeAtCenterPrimeEquiv hle).isPrimeRing hPrimeQ
/-- Spectrum localization map $P \mapsto P_\mathfrak{q}$. -/
def localizePrimeAtCenterPrime (q : Ideal (Subring.center R)) [q.IsPrime]
    (P : {P : TwoSidedIdeal.PrimeSpectrum R // restrictToCenter P.asTwoSidedIdeal ≤ q}) :
    TwoSidedIdeal.PrimeSpectrum (CenterPrimeLocalization R q) :=
  ⟨localizeAtCenterPrime q P.1.asTwoSidedIdeal, localizeAtCenterPrime_isPrime P.1.isPrime P.2⟩
theorem localizePrimeAtCenterPrime_def (q : Ideal (Subring.center R)) [q.IsPrime]
    (P : {P : TwoSidedIdeal.PrimeSpectrum R // restrictToCenter P.asTwoSidedIdeal ≤ q}) :
    localizePrimeAtCenterPrime q P = ⟨localizeAtCenterPrime q P.1.asTwoSidedIdeal,
      localizeAtCenterPrime_isPrime P.1.isPrime P.2⟩ := by unfold localizePrimeAtCenterPrime; rfl
@[simp] theorem localizePrimeAtCenterPrime_asTwoSidedIdeal (q : Ideal (Subring.center R))
    [q.IsPrime]
    (P : {P : TwoSidedIdeal.PrimeSpectrum R // restrictToCenter P.asTwoSidedIdeal ≤ q}) :
    (localizePrimeAtCenterPrime q P).asTwoSidedIdeal =
      localizeAtCenterPrime q P.1.asTwoSidedIdeal := by rw [localizePrimeAtCenterPrime_def]
end ResidueTensorAndPrimeMap

section PropositionA25Sep23
/-- First bijection of Proposition (2): $\rho_R^{-1}(\mathfrak{q}) \simeq
V_{R_\mathfrak{q}}(R_\mathfrak{q}\mathfrak{q})$. -/
def fiberCenterRestrictEquivHull (R : Type*) [Ring R] (q : PrimeSpectrum (Subring.center R)) :
    {P : TwoSidedIdeal.PrimeSpectrum R // centerRestrict R P = q} ≃
      {Q : TwoSidedIdeal.PrimeSpectrum (CenterPrimeLocalization R q.asIdeal) //
        centerPrimeMaxIdeal R q.asIdeal ≤ Q.asTwoSidedIdeal} where
  toFun P :=
    have hEq : restrictToCenter P.1.asTwoSidedIdeal = q.asIdeal := by
      simpa only [centerRestrict_asIdeal] using congr_arg PrimeSpectrum.asIdeal P.2
    ⟨⟨localizeAtCenterPrime q.asIdeal P.1.asTwoSidedIdeal,
        localizeAtCenterPrime_isPrime P.1.isPrime hEq.le⟩, by
      rw [centerPrimeMaxIdeal_def]
      exact localizeAtCenterPrime_mono q.asIdeal (centerIdealSpan_le_iff.mpr hEq.ge)⟩
  invFun Q :=
    ⟨⟨contractTwoSidedIdeal (centerPrimeComplSubmonoid q.asIdeal) Q.1.asTwoSidedIdeal,
        contractTwoSidedIdeal_isPrime_of_respectsIdealStructure
          (respectsIdealStructure_centerPrimeComplSubmonoid q.asIdeal) Q.1.isPrime⟩, by
      ext z; rw [centerRestrict_asIdeal, mem_restrictToCenter_iff, mem_contractTwoSidedIdeal_iff]
      refine ⟨fun hzQ ↦ by_contra fun hzq ↦ Q.1.isPrime.ne_top ?_,
        fun hzq ↦ Q.2 (numeratorRingHom_subtype_mem_centerPrimeMaxIdeal hzq)⟩
      let s : centerPrimeComplSubmonoid q.asIdeal :=
        ⟨(z : R), mem_centerPrimeComplSubmonoid_iff.mpr ⟨z, hzq, rfl⟩⟩
      rcases isUnit_numeratorRingHom_of_mem q.asIdeal s with ⟨u, hu⟩
      rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal]
      have hmem : (u : CenterPrimeLocalization R q.asIdeal) * ↑u⁻¹ ∈ Q.1.asTwoSidedIdeal :=
        Q.1.asTwoSidedIdeal.mul_mem_right _ _ (hu ▸ hzQ)
      rwa [Units.mul_inv] at hmem⟩
  left_inv P := by
    ext x
    have hEq : restrictToCenter P.1.asTwoSidedIdeal = q.asIdeal := by
      simpa only [centerRestrict_asIdeal] using congr_arg PrimeSpectrum.asIdeal P.2
    change x ∈ contractTwoSidedIdeal (centerPrimeComplSubmonoid q.asIdeal)
      (localizeAtCenterPrime q.asIdeal P.1.asTwoSidedIdeal) ↔ x ∈ P.1.asTwoSidedIdeal
    rw [contractTwoSidedIdeal_localizeAtCenterPrime, saturateTwoSidedIdeal_eq_self_of_central
      (fun _ hs ↦ centerPrimeComplSubmonoid_comm q.asIdeal hs) P.1.isPrime
      ((disjoint_centerPrimeComplSubmonoid_iff q.asIdeal _).mpr hEq.le)]
  right_inv Q := by
    ext w
    change w ∈ localizeAtCenterPrime q.asIdeal
      (contractTwoSidedIdeal (centerPrimeComplSubmonoid q.asIdeal) Q.1.asTwoSidedIdeal) ↔
        w ∈ Q.1.asTwoSidedIdeal
    rw [localizeAtCenterPrime_contractTwoSidedIdeal]

private def hullQuotientPrimeSpectrumEquiv {A : Type*} [Ring A] (I : TwoSidedIdeal A) :
    {Q : TwoSidedIdeal.PrimeSpectrum A // I ≤ Q.asTwoSidedIdeal} ≃
      TwoSidedIdeal.PrimeSpectrum (A ⧸ I) where
  toFun Q :=
    ⟨Q.1.asTwoSidedIdeal.map (TwoSidedIdeal.Quotient.mk I), by
      have hcomap : (Q.1.asTwoSidedIdeal.map (TwoSidedIdeal.Quotient.mk I)).comap
          (TwoSidedIdeal.Quotient.mk I) = Q.1.asTwoSidedIdeal := by
        rw [TwoSidedIdeal.comap_map_of_surjective _ (TwoSidedIdeal.Quotient.mk_surjective I),
          TwoSidedIdeal.Quotient.ker_mk, sup_eq_left.mpr Q.2]
      exact (TwoSidedIdeal.comap_isPrime_iff_of_surjective
        (TwoSidedIdeal.Quotient.mk I) (TwoSidedIdeal.Quotient.mk_surjective I)).mp
          (by rw [hcomap]; exact Q.1.isPrime)⟩
  invFun P :=
    ⟨TwoSidedIdeal.PrimeSpectrum.comapOfSurjective (TwoSidedIdeal.Quotient.mk I)
        (TwoSidedIdeal.Quotient.mk_surjective I) P, fun x hx ↦ by
      rw [TwoSidedIdeal.PrimeSpectrum.comapOfSurjective_asTwoSidedIdeal, TwoSidedIdeal.mem_comap,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.asTwoSidedIdeal.zero_mem⟩
  left_inv Q := Subtype.ext <| TwoSidedIdeal.PrimeSpectrum.ext <| by
    dsimp only; rw [TwoSidedIdeal.PrimeSpectrum.comapOfSurjective_asTwoSidedIdeal,
      TwoSidedIdeal.comap_map_of_surjective _ (TwoSidedIdeal.Quotient.mk_surjective I),
      TwoSidedIdeal.Quotient.ker_mk, sup_eq_left.mpr Q.2]
  right_inv P := TwoSidedIdeal.PrimeSpectrum.ext <| SetLike.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I y
    have hker : I ≤ P.asTwoSidedIdeal.comap (TwoSidedIdeal.Quotient.mk I) := fun z hz ↦ by
      rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hz]
      exact P.asTwoSidedIdeal.zero_mem
    dsimp only; rw [TwoSidedIdeal.PrimeSpectrum.comapOfSurjective_asTwoSidedIdeal,
      ← TwoSidedIdeal.mem_comap (TwoSidedIdeal.Quotient.mk I),
      TwoSidedIdeal.comap_map_of_surjective _ (TwoSidedIdeal.Quotient.mk_surjective I),
      TwoSidedIdeal.Quotient.ker_mk, sup_eq_left.mpr hker, TwoSidedIdeal.mem_comap]
private def ringEquivPrimeSpectrumEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) :
    TwoSidedIdeal.PrimeSpectrum A ≃ TwoSidedIdeal.PrimeSpectrum B where
  toFun P := ⟨P.asTwoSidedIdeal.map e, (TwoSidedIdeal.isPrime_map_ringEquiv_iff e).mpr P.isPrime⟩
  invFun Q :=
    ⟨Q.asTwoSidedIdeal.map e.symm, (TwoSidedIdeal.isPrime_map_ringEquiv_iff e.symm).mpr Q.isPrime⟩
  left_inv P :=
    TwoSidedIdeal.PrimeSpectrum.ext (TwoSidedIdeal.map_ringEquiv_symm_map e P.asTwoSidedIdeal)
  right_inv Q :=
    TwoSidedIdeal.PrimeSpectrum.ext (TwoSidedIdeal.map_ringEquiv_map_symm e Q.asTwoSidedIdeal)
/-- Second bijection of Proposition (2). -/
noncomputable def hullCenterPrimeMaxIdealEquivTensor (R : Type*) [Ring R]
    (q : PrimeSpectrum (Subring.center R)) :
    {Q : TwoSidedIdeal.PrimeSpectrum (CenterPrimeLocalization R q.asIdeal) //
        centerPrimeMaxIdeal R q.asIdeal ≤ Q.asTwoSidedIdeal} ≃
      TwoSidedIdeal.PrimeSpectrum (TensorProduct (Subring.center R) q.asIdeal.ResidueField R) :=
  (hullQuotientPrimeSpectrumEquiv (centerPrimeMaxIdeal R q.asIdeal)).trans
    (ringEquivPrimeSpectrumEquiv (centerPrimeQuotientEquivTensor R q.asIdeal))
/-- Composite fiber bijection of Proposition (2). -/
noncomputable def fiberCenterRestrictEquivTensor (R : Type*) [Ring R]
    (q : PrimeSpectrum (Subring.center R)) :
    {P : TwoSidedIdeal.PrimeSpectrum R // centerRestrict R P = q} ≃
      TwoSidedIdeal.PrimeSpectrum (TensorProduct (Subring.center R) q.asIdeal.ResidueField R) :=
  (fiberCenterRestrictEquivHull R q).trans (hullCenterPrimeMaxIdealEquivTensor R q)
/-- Proposition (1): $\mathfrak{q} \in \mathrm{im}(\rho_R) \iff R_\mathfrak{q}
\neq R_\mathfrak{q}\mathfrak{q}$. -/
theorem mem_range_centerRestrict_iff_centerPrimeMaxIdeal_ne_top (R : Type*) [Ring R]
    (q : PrimeSpectrum (Subring.center R)) :
    q ∈ Set.range (centerRestrict R) ↔ centerPrimeMaxIdeal R q.asIdeal ≠ ⊤ := by
  have hrange : q ∈ Set.range (centerRestrict R) ↔
      Nonempty {P : TwoSidedIdeal.PrimeSpectrum R // centerRestrict R P = q} :=
    ⟨fun ⟨P, hP⟩ ↦ ⟨⟨P, hP⟩⟩, fun ⟨⟨P, hP⟩⟩ ↦ ⟨P, hP⟩⟩
  rw [hrange, ((fiberCenterRestrictEquivHull R q).trans
    (hullQuotientPrimeSpectrumEquiv (centerPrimeMaxIdeal R q.asIdeal))).nonempty_congr,
    ← TwoSidedIdeal.nontrivial_quotient_iff]
  refine ⟨fun ⟨P⟩ ↦ ⟨⟨0, 1, fun h01 ↦ P.isPrime.ne_top ?_⟩⟩, fun hnt ↦ ?_⟩
  · rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal, ← h01]
    exact P.asTwoSidedIdeal.zero_mem
  · obtain ⟨Q, hQ⟩ := @TwoSidedIdeal.minimalPrimes_bot_nonempty
      ((CenterPrimeLocalization R q.asIdeal) ⧸ centerPrimeMaxIdeal R q.asIdeal) _ hnt
    exact ⟨⟨Q, TwoSidedIdeal.isPrime_of_mem_minimalPrimes hQ⟩⟩
/-- Proposition (3) (repaired): for $\mathfrak{q} \in \min(Z(R)) \cap
\mathrm{im}(\rho_R)$, some $\mathfrak{p} \in \min(R)$ satisfies $\mathfrak{p} \cap Z(R) =
\mathfrak{q}$. -/
theorem exists_minimalPrime_restrictToCenter_eq_of_mem_range {R : Type*} [Ring R]
    {q : PrimeSpectrum (Subring.center R)} (hq_min : q.asIdeal ∈ minimalPrimes (Subring.center R))
    (hq_range : q ∈ Set.range (centerRestrict R)) :
    ∃ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes, restrictToCenter P = q.asIdeal := by
  rcases hq_range with ⟨P', hP'⟩
  have hP'q : restrictToCenter P'.asTwoSidedIdeal = q.asIdeal := by
    simpa only [centerRestrict_asIdeal] using congr_arg PrimeSpectrum.asIdeal hP'
  obtain ⟨P, hPmin, hPP'⟩ := TwoSidedIdeal.exists_mem_minimalPrimes_le P'.isPrime bot_le
  have hPprime : (restrictToCenter P).IsPrime :=
    restrictToCenter_isPrime (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hPmin)
  have hle : restrictToCenter P ≤ q.asIdeal := hP'q ▸ restrictToCenter_mono hPP'
  exact ⟨P, hPmin, le_antisymm hle (hq_min.2 ⟨hPprime, bot_le⟩ hle)⟩
end PropositionA25Sep23

end Papers.arxiv_2312_17299
