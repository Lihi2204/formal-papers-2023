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

public import PaperLib.RingTheory.OreLocalization.IdealExtension
public import PaperLib.RingTheory.TwoSidedIdeal.MinimalPrime

/-!
# Core Definitions and Section 2 Localization Criteria (`arXiv:2312.17299v1`)

Core definitions and Section 2 Ore localization criteria from V. V. Bavula, *The minimal primes of
localizations of rings* (`arXiv:2312.17299v1`): disjoint minimal prime sets, left/right $S$-torsion,
ideal contraction and two-sided $S$-saturation, prime-rich and ideal-preserving classes, the chain
$\mathfrak{b}'_i = \sum_{j=0}^i S^{-1}\mathfrak{b}\, s^{-j}$, the six-way two-sidedness criterion,
primeness of $S^{-1}R$ and $S^{-1}\mathfrak{p}$, right-FG saturation equality, and quotient Ore
criteria.

## Main declarations

`minOverDisjoint`, `minDisjoint`, `minProperIdeal`, `leftSTorsion`, `rightSTorsion`,
`contractLeftIdeal`, `contractTwoSidedIdeal`, `saturateTwoSidedIdeal`, `IsPrimeRich`,
`RespectsIdealStructure`, `IsIdealPreservingLeftDenomSet`, `IsIPLRing`, `RespectsPrimeIdeals`,
`IsLeftDenominatorSetWithAss`, `invPowLeftIdealChain`, `mapLeftIdeal_isTwoSided_tfae`,
`not_mapLeftIdeal_isTwoSided_iff_exists_strictMono`,
`not_isNoetherianRing_of_not_mapLeftIdeal_isTwoSided`, `isPrimeRing_oreLocalization`,
`isPrimeRing_oreLocalization_of_leftAssIdeal_isPrime`,
`exists_mapTwoSidedIdeal_isPrime_iff_of_saturate_eq`,
`exists_mapTwoSidedIdeal_isPrime_iff_of_saturate_isPrime`, `saturateTwoSidedIdeal_eq_self_of_fg`,
`saturateTwoSidedIdeal_eq_self_of_module_finite`,
`isLeftDenominatorSet_map_quotient_eq_bot_iff_isRegularSubmonoid`,
`isLeftDenominatorSet_quotient_leftAssIdeal_iff`.

## Source correspondence (`main.tex`)

* Notation (`main.tex:1378-1381`, `1821-1852`, `1998-2054`): core sets and predicates above.
*  &  (`main.tex:1837-1881`): `mapLeftIdeal_isTwoSided_tfae`,
  `not_mapLeftIdeal_isTwoSided_iff_exists_strictMono`,
  `not_isNoetherianRing_of_not_mapLeftIdeal_isTwoSided`.
* , , ,
  (`main.tex:1886-1948`): `isPrimeRing_oreLocalization`,
  `exists_mapTwoSidedIdeal_isPrime_iff_of_saturate_eq`,
  `exists_mapTwoSidedIdeal_isPrime_iff_of_saturate_isPrime`,
  `saturateTwoSidedIdeal_eq_self_of_fg`, `isPrimeRing_oreLocalization_of_leftAssIdeal_isPrime`.
*  &  (`main.tex:1956-1975`):
  `isLeftDenominatorSet_map_quotient_eq_bot_iff_isRegularSubmonoid`,
  `isLeftDenominatorSet_quotient_leftAssIdeal_iff`,
  `isLeftDenominatorSet_quotient_leftAssIdeal_iff_rightSTorsion`.

## Formalization notes

None in numbered statements. In , properness `b ≠ ⊤` (`Nontrivial (R ⧸ b)`) is
explicit; at `main.tex:1999`, $S^{-1}\mathfrak{p} \subseteq S^{-1}\mathfrak{p} S^{-1}R$ yields
$\min(R, S, \mathrm{id}) \subseteq \min(R, S)$ (`minProperIdeal_subset_minDisjoint`), with equality
under `RespectsPrimeIdeals`. -/

public section
namespace Papers.arxiv_2312_17299
open scoped nonZeroDivisors
open OreLocalization

section MinDisjoint
variable {R : Type*} [Ring R]
/-- The set $\min(\mathfrak{a}, S)$ of minimal prime two-sided ideals over `I` disjoint from `S`. -/
def minOverDisjoint (I : TwoSidedIdeal R) (S : Submonoid R) : Set (TwoSidedIdeal R) :=
  {P ∈ I.minimalPrimes | Disjoint (P : Set R) (S : Set R)}
theorem minOverDisjoint_def (I : TwoSidedIdeal R) (S : Submonoid R) : minOverDisjoint I S =
    {P ∈ I.minimalPrimes | Disjoint (P : Set R) (S : Set R)} := by unfold minOverDisjoint; rfl
@[simp, grind =] theorem mem_minOverDisjoint_iff {I : TwoSidedIdeal R} {S : Submonoid R}
    {P : TwoSidedIdeal R} :
    P ∈ minOverDisjoint I S ↔ P ∈ I.minimalPrimes ∧ Disjoint (P : Set R) (S : Set R) := Iff.rfl
theorem minOverDisjoint_subset_minimalPrimes (I : TwoSidedIdeal R) (S : Submonoid R) :
    minOverDisjoint I S ⊆ I.minimalPrimes := fun _ h ↦ h.1
variable (R) in
/-- The set $\min(R, S)$ of minimal prime two-sided ideals of `R` disjoint from `S`. -/
def minDisjoint (S : Submonoid R) : Set (TwoSidedIdeal R) :=
  {P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes | Disjoint (P : Set R) (S : Set R)}
theorem minDisjoint_def (S : Submonoid R) : minDisjoint R S =
    {P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes | Disjoint (P : Set R) (S : Set R)} := by
  unfold minDisjoint; rfl
@[simp] theorem minOverDisjoint_bot (S : Submonoid R) :
    minOverDisjoint (⊥ : TwoSidedIdeal R) S = minDisjoint R S := by
  unfold minOverDisjoint minDisjoint; rfl
theorem minDisjoint_subset_minimalPrimes (S : Submonoid R) :
    minDisjoint R S ⊆ (⊥ : TwoSidedIdeal R).minimalPrimes := fun _ h ↦ h.1

section MinDisjointMem
variable {S : Submonoid R} {P : TwoSidedIdeal R}
@[simp, grind =] theorem mem_minDisjoint_iff : P ∈ minDisjoint R S ↔
    P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes ∧ Disjoint (P : Set R) (S : Set R) := Iff.rfl
theorem mem_minimalPrimes_of_mem_minDisjoint (hP : P ∈ minDisjoint R S) :
    P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes := hP.1
theorem isPrime_of_mem_minDisjoint (hP : P ∈ minDisjoint R S) : P.IsPrime :=
  TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP.1
theorem disjoint_of_mem_minDisjoint (hP : P ∈ minDisjoint R S) : Disjoint (P : Set R) (S : Set R) :=
  hP.2
end MinDisjointMem

variable (R) in
/-- Set $\min(R, S, \mathrm{id})$ of minimal primes `P` with proper two-sided span of $S^{-1}P$. -/
def minProperIdeal (S : Submonoid R) [OreSet S] : Set (TwoSidedIdeal R) :=
  {P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes |
    TwoSidedIdeal.span (mapLeftIdeal S P.asIdeal : Set R[S⁻¹]) ≠ ⊤}
theorem minProperIdeal_def (S : Submonoid R) [OreSet S] : minProperIdeal R S =
    {P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes |
      TwoSidedIdeal.span (mapLeftIdeal S P.asIdeal : Set R[S⁻¹]) ≠ ⊤} := by
  unfold minProperIdeal; rfl
@[simp, grind =] theorem mem_minProperIdeal_iff {S : Submonoid R} [OreSet S] {P : TwoSidedIdeal R} :
    P ∈ minProperIdeal R S ↔ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes ∧
      TwoSidedIdeal.span (mapLeftIdeal S P.asIdeal : Set R[S⁻¹]) ≠ ⊤ := Iff.rfl
/-- Every minimal prime generating a proper two-sided ideal in `R[S⁻¹]` is disjoint from `S`. -/
theorem minProperIdeal_subset_minDisjoint (S : Submonoid R) [OreSet S] :
    minProperIdeal R S ⊆ minDisjoint R S := by
  rintro P ⟨hP, hne⟩; refine ⟨hP, ?_⟩; by_contra hndisj
  refine hne (eq_top_iff.mpr fun x _ ↦ TwoSidedIdeal.subset_span ?_)
  rw [(mapLeftIdeal_eq_top_iff_not_disjoint S P.asIdeal).mpr hndisj]; exact Submodule.mem_top
end MinDisjoint

section Torsion
section MonoidTorsion
variable {R : Type*} [Monoid R]
/-- Left $S$-torsion subset $\mathrm{tor}_{l, S}(M) = \{m \in M \mid \exists s \in S, s m = 0\}$. -/
def leftSTorsion (S : Submonoid R) (M : Type*) [Zero M] [SMul R M] : Set M :=
  {m : M | ∃ s ∈ S, s • m = 0}
theorem leftSTorsion_def (S : Submonoid R) (M : Type*) [Zero M] [SMul R M] :
    leftSTorsion S M = {m : M | ∃ s ∈ S, s • m = 0} := by unfold leftSTorsion; rfl
@[simp, grind =] theorem mem_leftSTorsion_iff {S : Submonoid R} {M : Type*} [Zero M] [SMul R M]
    {m : M} : m ∈ leftSTorsion S M ↔ ∃ s ∈ S, s • m = 0 := Iff.rfl
theorem zero_mem_leftSTorsion (S : Submonoid R) (M : Type*) [Zero M] [SMulZeroClass R M] :
    (0 : M) ∈ leftSTorsion S M := ⟨1, S.one_mem, smul_zero 1⟩
/-- Right $S$-torsion set $\mathrm{tor}_{r, S}(M) = \{m \in M \mid \exists s \in S, m s = 0\}$. -/
def rightSTorsion (S : Submonoid R) (M : Type*) [Zero M] [SMul Rᵐᵒᵖ M] : Set M :=
  {m : M | ∃ s ∈ S, MulOpposite.op s • m = 0}
theorem rightSTorsion_def (S : Submonoid R) (M : Type*) [Zero M] [SMul Rᵐᵒᵖ M] :
    rightSTorsion S M = {m : M | ∃ s ∈ S, MulOpposite.op s • m = 0} := by unfold rightSTorsion; rfl
@[simp, grind =] theorem mem_rightSTorsion_iff {S : Submonoid R} {M : Type*} [Zero M]
    [SMul Rᵐᵒᵖ M] {m : M} : m ∈ rightSTorsion S M ↔ ∃ s ∈ S, MulOpposite.op s • m = 0 := Iff.rfl
theorem zero_mem_rightSTorsion (S : Submonoid R) (M : Type*) [Zero M] [SMulZeroClass Rᵐᵒᵖ M] :
    (0 : M) ∈ rightSTorsion S M := ⟨1, S.one_mem, smul_zero _⟩
end MonoidTorsion

theorem leftSTorsion_self {R : Type*} [Ring R] (S : Submonoid R) :
    leftSTorsion S R = leftTorsionSet S :=
  Set.ext fun _ ↦ mem_leftTorsionSet_iff_exists_mem.symm
theorem rightSTorsion_self {R : Type*} [Ring R] (S : Submonoid R) :
    rightSTorsion S R = rightTorsionSet S :=
  Set.ext fun _ ↦ mem_rightTorsionSet_iff_exists_mem.symm
/-- Scoped left `A`-module structure on the quotient ring `A ⧸ I` by a two-sided ideal `I`. -/
scoped instance instModuleQuotientLeft {A : Type*} [Ring A] (I : TwoSidedIdeal A) :
    Module A (A ⧸ I) := Module.compHom (A ⧸ I) (TwoSidedIdeal.Quotient.mkRingHom I)
/-- Scoped right `A`-module (`Module Aᵐᵒᵖ`) structure on `A ⧸ I`. -/
scoped instance instModuleQuotientRight {A : Type*} [Ring A] (I : TwoSidedIdeal A) :
    Module Aᵐᵒᵖ (A ⧸ I) := Module.compHom (A ⧸ I) (TwoSidedIdeal.Quotient.mkRingHom I).op
theorem mem_leftSTorsion_quotient_mk_iff {A : Type*} [Ring A] (S : Submonoid A)
    (I : TwoSidedIdeal A) {a : A} :
    TwoSidedIdeal.Quotient.mk I a ∈ leftSTorsion S (A ⧸ I) ↔ ∃ s ∈ S, s * a ∈ I := by
  have h : ∀ s : A, s • TwoSidedIdeal.Quotient.mk I a = TwoSidedIdeal.Quotient.mk I (s * a) :=
    fun s ↦ by change TwoSidedIdeal.Quotient.mkRingHom I s * _ = _
               rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul]
  simp only [mem_leftSTorsion_iff, h, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
theorem mem_rightSTorsion_quotient_mk_iff {A : Type*} [Ring A] (S : Submonoid A)
    (I : TwoSidedIdeal A) {a : A} :
    TwoSidedIdeal.Quotient.mk I a ∈ rightSTorsion S (A ⧸ I) ↔ ∃ s ∈ S, a * s ∈ I := by
  have h : ∀ s : A, MulOpposite.op s • TwoSidedIdeal.Quotient.mk I a =
      TwoSidedIdeal.Quotient.mk I (a * s) := fun s ↦ by
    change _ * TwoSidedIdeal.Quotient.mkRingHom I s = _
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul]
  simp only [mem_rightSTorsion_iff, h, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
end Torsion

section ContractionAndSaturation
variable {R : Type*} [Ring R]

section ExplicitDefs
variable (S : Submonoid R) [OreSet S]
/-- Contraction $\sigma_S^{-1}(J)$ of a left ideal `J` of `R[S⁻¹]` along `numeratorRingHom`. -/
def contractLeftIdeal (J : Ideal R[S⁻¹]) : Ideal R := J.comap (numeratorRingHom (S := S))
theorem contractLeftIdeal_def (J : Ideal R[S⁻¹]) :
    contractLeftIdeal S J = J.comap (numeratorRingHom (S := S)) := by unfold contractLeftIdeal; rfl
@[simp] theorem mapLeftIdeal_contractLeftIdeal (J : Ideal R[S⁻¹]) :
    mapLeftIdeal S (contractLeftIdeal S J) = J := mapLeftIdeal_comap S J
theorem contractLeftIdeal_mono {J₁ J₂ : Ideal R[S⁻¹]} (h : J₁ ≤ J₂) :
    contractLeftIdeal S J₁ ≤ contractLeftIdeal S J₂ := Ideal.comap_mono h
@[simp] theorem contractLeftIdeal_top : contractLeftIdeal S (⊤ : Ideal R[S⁻¹]) = ⊤ :=
  Ideal.comap_top
/-- Contraction $\sigma_S^{-1}(J)$ of a two-sided ideal `J` of `R[S⁻¹]` along `numeratorRingHom`. -/
def contractTwoSidedIdeal (J : TwoSidedIdeal R[S⁻¹]) : TwoSidedIdeal R :=
  J.comap (numeratorRingHom (S := S))
theorem contractTwoSidedIdeal_def (J : TwoSidedIdeal R[S⁻¹]) :
    contractTwoSidedIdeal S J = J.comap (numeratorRingHom (S := S)) := by
  unfold contractTwoSidedIdeal; rfl
theorem mapLeftIdeal_contractTwoSidedIdeal_isTwoSided (J : TwoSidedIdeal R[S⁻¹]) :
    (mapLeftIdeal S (contractTwoSidedIdeal S J).asIdeal).IsTwoSided :=
  mapTwoSidedIdeal_comap_isTwoSided S J
@[simp] theorem mapTwoSidedIdeal_contractTwoSidedIdeal (J : TwoSidedIdeal R[S⁻¹]) :
    mapTwoSidedIdeal S (contractTwoSidedIdeal S J)
      (mapLeftIdeal_contractTwoSidedIdeal_isTwoSided S J) = J := mapTwoSidedIdeal_comap S J
theorem contractTwoSidedIdeal_mono {J₁ J₂ : TwoSidedIdeal R[S⁻¹]} (h : J₁ ≤ J₂) :
    contractTwoSidedIdeal S J₁ ≤ contractTwoSidedIdeal S J₂ :=
  (TwoSidedIdeal.comap (numeratorRingHom (S := S))).monotone h
@[simp] theorem contractTwoSidedIdeal_top :
    contractTwoSidedIdeal S (⊤ : TwoSidedIdeal R[S⁻¹]) = ⊤ :=
  TwoSidedIdeal.comap_top (numeratorRingHom (S := S))
private lemma contractLeftIdeal_mapLeftIdeal_isTwoSided (I : TwoSidedIdeal R) :
    (contractLeftIdeal S (mapLeftIdeal S I.asIdeal)).IsTwoSided := by
  refine ⟨fun {x} y hx ↦ ?_⟩; rw [contractLeftIdeal_def, mem_comap_mapLeftIdeal_iff] at hx ⊢
  rcases hx with ⟨s, hs, hsx⟩; exact ⟨s, hs, by rw [← mul_assoc]; exact I.mul_mem_right _ y hsx⟩
/-- Two-sided $S$-saturation $\sigma_S^{-1}(S^{-1} I) = \{r \in R \mid \exists s \in S, s r \in I\}$
of `I` (always a two-sided ideal of `R`). -/
def saturateTwoSidedIdeal (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  have := contractLeftIdeal_mapLeftIdeal_isTwoSided S I
  (contractLeftIdeal S (mapLeftIdeal S I.asIdeal)).toTwoSided
theorem saturateTwoSidedIdeal_def (I : TwoSidedIdeal R) :
    (saturateTwoSidedIdeal S I : Set R) = {r : R | ∃ s ∈ S, s * r ∈ I} := by
  ext r; simp only [saturateTwoSidedIdeal, SetLike.mem_coe, Ideal.mem_toTwoSided,
    contractLeftIdeal_def, mem_comap_mapLeftIdeal_iff, TwoSidedIdeal.mem_asIdeal, Set.mem_ofPred_eq]
@[simp] theorem asIdeal_saturateTwoSidedIdeal (I : TwoSidedIdeal R) :
    (saturateTwoSidedIdeal S I).asIdeal = contractLeftIdeal S (mapLeftIdeal S I.asIdeal) := by
  have := contractLeftIdeal_mapLeftIdeal_isTwoSided S I; exact Ideal.asIdeal_toTwoSided _
theorem coe_saturateTwoSidedIdeal (I : TwoSidedIdeal R) : (saturateTwoSidedIdeal S I : Set R) =
    (contractLeftIdeal S (mapLeftIdeal S I.asIdeal) : Set R) := by
  rw [← TwoSidedIdeal.coe_asIdeal, asIdeal_saturateTwoSidedIdeal]
theorem mapLeftIdeal_saturateTwoSidedIdeal (I : TwoSidedIdeal R) :
    mapLeftIdeal S (saturateTwoSidedIdeal S I).asIdeal = mapLeftIdeal S I.asIdeal := by
  rw [asIdeal_saturateTwoSidedIdeal, mapLeftIdeal_contractLeftIdeal]
/-- An Ore set `S` *respects the ideal structure* of `R` if `S⁻¹I` is two-sided for every `I`. -/
def RespectsIdealStructure : Prop := ∀ I : TwoSidedIdeal R, (mapLeftIdeal S I.asIdeal).IsTwoSided
theorem respectsIdealStructure_def :
    RespectsIdealStructure S = ∀ I : TwoSidedIdeal R, (mapLeftIdeal S I.asIdeal).IsTwoSided := by
  unfold RespectsIdealStructure; rfl
/-- An Ore set `S` *respects prime ideals* of `R` if `S⁻¹P` is two-sided for every prime `P`. -/
def RespectsPrimeIdeals : Prop :=
  ∀ P : TwoSidedIdeal R, P.IsPrime → (mapLeftIdeal S P.asIdeal).IsTwoSided
theorem respectsPrimeIdeals_def : RespectsPrimeIdeals S =
    ∀ P : TwoSidedIdeal R, P.IsPrime → (mapLeftIdeal S P.asIdeal).IsTwoSided := by
  unfold RespectsPrimeIdeals; rfl
end ExplicitDefs

section ImplicitOreSet
variable {S : Submonoid R} [OreSet S]
@[simp, grind =] theorem mem_contractLeftIdeal_iff {J : Ideal R[S⁻¹]} {r : R} :
    r ∈ contractLeftIdeal S J ↔ (numeratorRingHom (S := S) r : R[S⁻¹]) ∈ J := Iff.rfl
theorem mem_contractLeftIdeal_bot_iff {r : R} :
    r ∈ contractLeftIdeal S (⊥ : Ideal R[S⁻¹]) ↔ r ∈ leftTorsionSet S := by
  rw [mem_contractLeftIdeal_iff, Submodule.mem_bot, numeratorRingHom_eq_zero_iff]
@[simp, grind =] theorem mem_contractTwoSidedIdeal_iff {J : TwoSidedIdeal R[S⁻¹]} {r : R} :
    r ∈ contractTwoSidedIdeal S J ↔ (numeratorRingHom (S := S) r : R[S⁻¹]) ∈ J :=
  TwoSidedIdeal.mem_comap (numeratorRingHom (S := S))
theorem contractTwoSidedIdeal_bot (hS : IsLeftOreSet S) :
    contractTwoSidedIdeal S (⊥ : TwoSidedIdeal R[S⁻¹]) = leftAssocIdeal hS.satisfiesLeftOre := by
  rw [contractTwoSidedIdeal_def, TwoSidedIdeal.comap_bot_eq_ker,
    ker_numeratorRingHom_eq_leftAssocIdeal hS.satisfiesLeftOre]
@[simp, grind =] theorem mem_saturateTwoSidedIdeal_iff {I : TwoSidedIdeal R} {r : R} :
    r ∈ saturateTwoSidedIdeal S I ↔ ∃ s ∈ S, s * r ∈ I := by
  rw [← SetLike.mem_coe, saturateTwoSidedIdeal_def, Set.mem_ofPred_eq]
theorem saturateTwoSidedIdeal_bot (hS : IsLeftOreSet S) :
    saturateTwoSidedIdeal S (⊥ : TwoSidedIdeal R) = leftAssocIdeal hS.satisfiesLeftOre := by
  ext r; simp only [mem_saturateTwoSidedIdeal_iff, TwoSidedIdeal.mem_bot, mem_leftAssocIdeal_iff,
    mem_leftTorsionSet_iff_exists_mem]
@[simp, grind =] theorem respectsIdealStructure_iff :
    RespectsIdealStructure S ↔ ∀ I : TwoSidedIdeal R, (mapLeftIdeal S I.asIdeal).IsTwoSided :=
  Iff.rfl
@[simp, grind =] theorem respectsPrimeIdeals_iff : RespectsPrimeIdeals S ↔
    ∀ P : TwoSidedIdeal R, P.IsPrime → (mapLeftIdeal S P.asIdeal).IsTwoSided := Iff.rfl
/-- Every ideal-preserving Ore set respects the ideal structure of prime ideals. -/
theorem RespectsIdealStructure.respectsPrimeIdeals (h : RespectsIdealStructure S) :
    RespectsPrimeIdeals S := fun P _ ↦ h P
/-- When `S` respects prime ideals, $\min(R, S, \mathrm{id}) = \min(R, S)$. -/
theorem minProperIdeal_eq_minDisjoint_of_respectsPrimeIdeals (hS : RespectsPrimeIdeals S) :
    minProperIdeal R S = minDisjoint R S := by
  refine Set.Subset.antisymm (minProperIdeal_subset_minDisjoint S) fun P ⟨hPmin, hdisj⟩ ↦ ?_
  have _ : (mapLeftIdeal S P.asIdeal).IsTwoSided :=
    hS P (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hPmin)
  refine ⟨hPmin, fun htop ↦ ((mapLeftIdeal_eq_top_iff_not_disjoint S P.asIdeal).mp ?_) hdisj⟩
  rw [← Ideal.asIdeal_toTwoSided (mapLeftIdeal S P.asIdeal), TwoSidedIdeal.asIdeal_eq_top_iff]
  exact top_unique (htop ▸ TwoSidedIdeal.span_le.mpr fun _ hx ↦ Ideal.mem_toTwoSided.mpr hx)
end ImplicitOreSet

section ExplicitOreLemmas
variable (S : Submonoid R) [OreSet S]
@[simp] theorem asIdeal_contractTwoSidedIdeal (J : TwoSidedIdeal R[S⁻¹]) :
    (contractTwoSidedIdeal S J).asIdeal = contractLeftIdeal S J.asIdeal := by
  ext r; simp only [TwoSidedIdeal.mem_asIdeal, mem_contractTwoSidedIdeal_iff,
    mem_contractLeftIdeal_iff]
theorem contractTwoSidedIdeal_mul_le (J₁ J₂ : TwoSidedIdeal R[S⁻¹]) :
    contractTwoSidedIdeal S J₁ * contractTwoSidedIdeal S J₂ ≤ contractTwoSidedIdeal S (J₁ * J₂) :=
  TwoSidedIdeal.mul_le.mpr fun _ ha _ hb ↦ mem_contractTwoSidedIdeal_iff.mpr <| by
    rw [map_mul]; exact TwoSidedIdeal.mul_mem_mul (mem_contractTwoSidedIdeal_iff.mp ha)
      (mem_contractTwoSidedIdeal_iff.mp hb)
theorem le_saturateTwoSidedIdeal (I : TwoSidedIdeal R) : I ≤ saturateTwoSidedIdeal S I :=
  fun _ hr ↦ mem_saturateTwoSidedIdeal_iff.mpr ⟨1, S.one_mem, by simpa using hr⟩
theorem saturateTwoSidedIdeal_mono {I₁ I₂ : TwoSidedIdeal R} (h : I₁ ≤ I₂) :
    saturateTwoSidedIdeal S I₁ ≤ saturateTwoSidedIdeal S I₂ :=
  fun _ hr ↦ let ⟨s, hs, hsr⟩ := mem_saturateTwoSidedIdeal_iff.mp hr
    mem_saturateTwoSidedIdeal_iff.mpr ⟨s, hs, h hsr⟩
@[simp] theorem saturateTwoSidedIdeal_idem (I : TwoSidedIdeal R) :
    saturateTwoSidedIdeal S (saturateTwoSidedIdeal S I) = saturateTwoSidedIdeal S I := by
  refine le_antisymm (fun _ hr ↦ ?_) (le_saturateTwoSidedIdeal S _)
  rcases mem_saturateTwoSidedIdeal_iff.mp hr with ⟨t, ht, htr⟩
  rcases mem_saturateTwoSidedIdeal_iff.mp htr with ⟨s, hs, hstr⟩
  exact mem_saturateTwoSidedIdeal_iff.mpr ⟨s * t, S.mul_mem hs ht, by rwa [mul_assoc]⟩
@[simp] theorem contractTwoSidedIdeal_mapTwoSidedIdeal (I : TwoSidedIdeal R)
    (h : (mapLeftIdeal S I.asIdeal).IsTwoSided) :
    contractTwoSidedIdeal S (mapTwoSidedIdeal S I h) = saturateTwoSidedIdeal S I := by
  ext r; rw [mem_contractTwoSidedIdeal_iff, mem_mapTwoSidedIdeal_iff]
  simp_rw [← TwoSidedIdeal.mem_asIdeal (I := I)]
  rw [← mem_mapLeftIdeal_iff S, ← Ideal.mem_comap, mem_comap_mapLeftIdeal_iff,
    mem_saturateTwoSidedIdeal_iff]; simp_rw [TwoSidedIdeal.mem_asIdeal]
theorem saturateTwoSidedIdeal_eq_top_iff (I : TwoSidedIdeal R) :
    saturateTwoSidedIdeal S I = ⊤ ↔ ¬ Disjoint (I : Set R) (S : Set R) := by
  rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal,
    mem_saturateTwoSidedIdeal_iff, Set.not_disjoint_iff]
  exact ⟨fun ⟨s, hs, hs1⟩ ↦ ⟨s, by simpa using hs1, hs⟩,
    fun ⟨s, hsI, hsS⟩ ↦ ⟨s, hsS, by simpa using hsI⟩⟩
@[simp] theorem disjoint_saturateTwoSidedIdeal_iff (I : TwoSidedIdeal R) :
    Disjoint (saturateTwoSidedIdeal S I : Set R) (S : Set R) ↔
      Disjoint (I : Set R) (S : Set R) := by
  simp only [Set.disjoint_left, SetLike.mem_coe, mem_saturateTwoSidedIdeal_iff]
  exact ⟨fun h _ hxI hxS ↦ h ⟨1, S.one_mem, by simpa using hxI⟩ hxS,
    fun h _ ⟨s, hs, hsx⟩ hxS ↦ h hsx (S.mul_mem hs hxS)⟩
end ExplicitOreLemmas

variable (R) in
/-- A ring `R` is *prime rich* if each ideal `I` contains a finite product of primes over `I`. -/
def IsPrimeRich : Prop :=
  ∀ I : TwoSidedIdeal R, ∃ L : List (TwoSidedIdeal R), (∀ Q ∈ L, Q.IsPrime ∧ I ≤ Q) ∧ L.prod ≤ I
theorem isPrimeRich_def : IsPrimeRich R = ∀ I : TwoSidedIdeal R, ∃ L : List (TwoSidedIdeal R),
    (∀ Q ∈ L, Q.IsPrime ∧ I ≤ Q) ∧ L.prod ≤ I := by unfold IsPrimeRich; rfl
@[simp, grind =] theorem isPrimeRich_iff : IsPrimeRich R ↔ ∀ I : TwoSidedIdeal R,
    ∃ L : List (TwoSidedIdeal R), (∀ Q ∈ L, Q.IsPrime ∧ I ≤ Q) ∧ L.prod ≤ I := Iff.rfl
theorem IsPrimeRich.exists_list_isPrime_prod_le (hR : IsPrimeRich R) (I : TwoSidedIdeal R) :
    ∃ L : List (TwoSidedIdeal R), (∀ Q ∈ L, Q.IsPrime ∧ I ≤ Q) ∧ L.prod ≤ I := hR I
/-- Predicate $\mathrm{Den}_{l,\mathrm{ip}}(R)$: ideal-preserving left denominator set of `R`. -/
def IsIdealPreservingLeftDenomSet (S : Submonoid R) : Prop :=
  ∃ hS : IsLeftDenominatorSet S, @RespectsIdealStructure R _ S hS.oreSet
theorem isIdealPreservingLeftDenomSet_def (S : Submonoid R) : IsIdealPreservingLeftDenomSet S =
    ∃ hS : IsLeftDenominatorSet S, @RespectsIdealStructure R _ S hS.oreSet := by
  unfold IsIdealPreservingLeftDenomSet; rfl
@[simp, grind =] theorem isIdealPreservingLeftDenomSet_iff_exists {S : Submonoid R} :
    IsIdealPreservingLeftDenomSet S ↔
      ∃ hS : IsLeftDenominatorSet S, @RespectsIdealStructure R _ S hS.oreSet := Iff.rfl
variable (R) in
/-- A ring `R` is an *ipl-ring* if every left denominator set respects the ideal structure. -/
def IsIPLRing : Prop := ∀ S : Submonoid R, IsLeftDenominatorSet S → IsIdealPreservingLeftDenomSet S
theorem isIPLRing_def :
    IsIPLRing R = ∀ S : Submonoid R, IsLeftDenominatorSet S → IsIdealPreservingLeftDenomSet S := by
  unfold IsIPLRing; rfl
@[simp, grind =] theorem isIPLRing_iff :
    IsIPLRing R ↔ ∀ S : Submonoid R, IsLeftDenominatorSet S → IsIdealPreservingLeftDenomSet S :=
  Iff.rfl
/-- Membership in $\mathrm{Den}_l(R, I)$: left denominator set `S` with $\mathrm{ass}_l(S) = I$. -/
def IsLeftDenominatorSetWithAss (S : Submonoid R) (I : TwoSidedIdeal R) : Prop :=
  ∃ hS : IsLeftDenominatorSet S, leftAssocIdeal hS.satisfiesLeftOre = I
theorem isLeftDenominatorSetWithAss_def (S : Submonoid R) (I : TwoSidedIdeal R) :
    IsLeftDenominatorSetWithAss S I =
      ∃ hS : IsLeftDenominatorSet S, leftAssocIdeal hS.satisfiesLeftOre = I := by
  unfold IsLeftDenominatorSetWithAss; rfl
@[simp, grind =] theorem isLeftDenominatorSetWithAss_iff {S : Submonoid R} {I : TwoSidedIdeal R} :
    IsLeftDenominatorSetWithAss S I ↔
      ∃ hS : IsLeftDenominatorSet S, leftAssocIdeal hS.satisfiesLeftOre = I := Iff.rfl
end ContractionAndSaturation

section AscendingChainAndCriterion
variable {R : Type*} [Ring R]

private lemma oreDiv_mul_oreDiv_one {S : Submonoid R} [OreSet S] (a b : R) (s : S) :
    (a /ₒ s) * (b /ₒ (1 : S)) = (a * b) /ₒ s := by
  have h1 : ∀ c : R, ((1 : R) /ₒ s) * (c /ₒ (1 : S)) = c /ₒ s := fun c ↦ by
    rw [OreLocalization.one_div_mul, one_mul]
  rw [← h1 a, mul_assoc, OreLocalization.mul_div_one, h1]
private lemma mul_numeratorRingHom_mem_mapLeftIdeal {S : Submonoid R} [OreSet S]
    (I : TwoSidedIdeal R) {y : R[S⁻¹]} (hy : y ∈ mapLeftIdeal S I.asIdeal) (r : R) :
    y * numeratorRingHom r ∈ mapLeftIdeal S I.asIdeal := by
  rcases (mem_mapLeftIdeal_iff S).mp hy with ⟨a, s, ha, rfl⟩
  rw [numeratorRingHom_apply, oreDiv_mul_oreDiv_one]
  exact oreDiv_mem_mapLeftIdeal (I.mul_mem_right a r ha) s
private lemma inv_oreDiv_mul_self {S : Submonoid R} [OreSet S] (s : S) :
    ((1 : R) /ₒ s) * ((s : R) /ₒ (1 : S)) = 1 := by
  rw [OreLocalization.one_div_mul, one_mul]; exact OreLocalization.div_eq_one' s.2
private lemma inv_oreDiv_pow_mul_pow_self {S : Submonoid R} [OreSet S] (s : S) :
    ∀ j : ℕ, (((1 : R) /ₒ s) ^ j) * (((s : R) /ₒ (1 : S)) ^ j) = 1
  | 0 => by simp
  | j + 1 => by rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (((1 : R) /ₒ s) ^ j),
      inv_oreDiv_mul_self s, mul_one, inv_oreDiv_pow_mul_pow_self s j]

section ChainExplicit
variable (S : Submonoid R) [OreSet S] (b : TwoSidedIdeal R)
/-- Ascending chain of left ideals $\mathfrak{b}'_i = \sum_{j=0}^i (S^{-1}\mathfrak{b}) s^{-j}$. -/
noncomputable def invPowLeftIdealChain (s : S) (i : ℕ) : Ideal R[S⁻¹] :=
  ⨆ j ∈ Finset.range (i + 1),
    Submodule.map (LinearMap.mulRight R[S⁻¹] (((1 : R) /ₒ s) ^ j)) (mapLeftIdeal S b.asIdeal)
theorem invPowLeftIdealChain_def (s : S) (i : ℕ) : invPowLeftIdealChain S b s i =
    ⨆ j ∈ Finset.range (i + 1), Submodule.map (LinearMap.mulRight R[S⁻¹] (((1 : R) /ₒ s) ^ j))
      (mapLeftIdeal S b.asIdeal) := by unfold invPowLeftIdealChain; rfl
@[simp] theorem invPowLeftIdealChain_zero (s : S) :
    invPowLeftIdealChain S b s 0 = mapLeftIdeal S b.asIdeal := by
  have hid : LinearMap.mulRight R[S⁻¹] (1 : R[S⁻¹]) = LinearMap.id := by ext; simp
  simp [invPowLeftIdealChain_def, hid]
theorem invPowLeftIdealChain_succ (s : S) (i : ℕ) : invPowLeftIdealChain S b s (i + 1) =
    invPowLeftIdealChain S b s i ⊔
      Submodule.map (LinearMap.mulRight R[S⁻¹] (((1 : R) /ₒ s) ^ (i + 1)))
        (mapLeftIdeal S b.asIdeal) := by
  simp only [invPowLeftIdealChain_def]; refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (sup_le ?_ ?_)
  · rcases Finset.mem_insert.mp (Finset.range_add_one (n := i + 1) ▸ hj) with rfl | hj'
    · exact le_sup_right
    · exact le_sup_of_le_left (le_iSup₂_of_le j hj' le_rfl)
  · exact iSup₂_le fun j hj ↦ le_iSup₂_of_le j
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) le_rfl
  · exact le_iSup₂_of_le (i + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)) le_rfl
/-- Autonomous recurrence $\mathfrak{b}'_{i+1} = S^{-1}\mathfrak{b} + \mathfrak{b}'_i s^{-1}$. -/
theorem invPowLeftIdealChain_succ_eq_sup_map (s : S) (i : ℕ) :
    invPowLeftIdealChain S b s (i + 1) = mapLeftIdeal S b.asIdeal ⊔
      Submodule.map (LinearMap.mulRight R[S⁻¹] ((1 : R) /ₒ s)) (invPowLeftIdealChain S b s i) := by
  induction i with
  | zero => rw [invPowLeftIdealChain_succ, invPowLeftIdealChain_zero, pow_one]
  | succ i ih =>
    have hcomp : (LinearMap.mulRight R[S⁻¹] ((1 : R) /ₒ s)).comp
        (LinearMap.mulRight R[S⁻¹] (((1 : R) /ₒ s) ^ (i + 1))) =
          LinearMap.mulRight R[S⁻¹] (((1 : R) /ₒ s) ^ (i + 2)) := by ext; simp [pow_succ]
    rw [invPowLeftIdealChain_succ S b s i, Submodule.map_sup, ← Submodule.map_comp, hcomp,
      ← sup_assoc, ← ih, ← invPowLeftIdealChain_succ]
/-- The chain `invPowLeftIdealChain S b s` is monotone in `i : ℕ`. -/
theorem invPowLeftIdealChain_mono (s : S) : Monotone (invPowLeftIdealChain S b s) :=
  monotone_nat_of_le_succ fun i ↦ by rw [invPowLeftIdealChain_succ]; exact le_sup_left
/-- Elementwise right-to-left $S$-saturation criterion for `S⁻¹b` to be two-sided in `R[S⁻¹]`. -/
theorem mapLeftIdeal_isTwoSided_iff_forall_mul_mem : (mapLeftIdeal S b.asIdeal).IsTwoSided ↔
    ∀ r : R, ∀ s ∈ S, r * s ∈ b → ∃ s' ∈ S, s' * r ∈ b := by
  rw [mapLeftIdeal_isTwoSided_iff]; refine ⟨fun h r s hs hrs ↦ ?_, fun h x hx s ↦ ?_⟩
  · let s' : S := ⟨s, hs⟩; have hmem := h (r * s'.1) hrs s'
    have hinv : ((s'.1 /ₒ (1 : S)) * ((1 : R) /ₒ s') : R[S⁻¹]) = 1 := by
      simpa only [OneMemClass.coe_one] using OreLocalization.mul_inv s' (1 : S)
    rw [← OreLocalization.mul_div_one, mul_assoc, hinv, mul_one, ← numeratorRingHom_apply] at hmem
    exact (mem_comap_mapLeftIdeal_iff S b.asIdeal).mp hmem
  · induction w : ((x /ₒ (1 : S)) * ((1 : R) /ₒ s) : R[S⁻¹]) using OreLocalization.ind with
    | _ r s₁ =>
      have hmul : (r * s.1) /ₒ s₁ = x /ₒ (1 : S) := by
        rw [← oreDiv_mul_oreDiv_one, ← w, mul_assoc, inv_oreDiv_mul_self, mul_one]
      have hcan : (r * s.1) /ₒ (1 : S) = (s₁.1 * x) /ₒ (1 : S) := by
        simpa only [OreLocalization.mul_cancel, OreLocalization.mul_div_one] using
          congr_arg (((s₁ : R) /ₒ (1 : S)) * ·) hmul
      have hsub : r * s.1 - s₁.1 * x ∈ leftTorsionSet S := by
        rw [← oreDiv_one_eq_zero_iff, sub_eq_add_neg, ← OreLocalization.add_oreDiv,
          ← OreLocalization.neg_def, hcan, add_neg_cancel]
      rcases mem_leftTorsionSet_iff_exists_mem.mp hsub with ⟨t, ht, htr⟩
      have htrs : (t * r) * s.1 ∈ b := by
        rw [mul_assoc, sub_eq_zero.mp (by rwa [← mul_sub] : t * (r * s.1) - t * (s₁.1 * x) = 0)]
        exact b.mul_mem_left t _ (b.mul_mem_left s₁.1 x hx)
      rcases h (t * r) s.1 s.2 htrs with ⟨t₁, ht₁, ht₁tr⟩
      have hexp : r /ₒ s₁ = ((t₁ * t) * r) /ₒ (⟨t₁ * t, S.mul_mem ht₁ ht⟩ * s₁) := by
        simpa [Submonoid.smul_def] using OreLocalization.expand' r s₁ ⟨t₁ * t, S.mul_mem ht₁ ht⟩
      rw [hexp]; exact oreDiv_mem_mapLeftIdeal (by rwa [mul_assoc]) _
/-- Chain-stabilization criterion for `mapLeftIdeal S b.asIdeal` to be two-sided in `R[S⁻¹]`. -/
theorem mapLeftIdeal_isTwoSided_iff_stabilizes : (mapLeftIdeal S b.asIdeal).IsTwoSided ↔
    ∀ s : S, ∃ n : ℕ, ∀ m ≥ n, invPowLeftIdealChain S b s m = invPowLeftIdealChain S b s n := by
  rw [mapLeftIdeal_isTwoSided_iff]; refine ⟨fun h s ↦ ⟨0, fun m _ ↦ ?_⟩, fun h x hx s ↦ ?_⟩
  · have _ : (mapLeftIdeal S b.asIdeal).IsTwoSided := (mapLeftIdeal_isTwoSided_iff S b).mpr h
    rw [invPowLeftIdealChain_zero]; refine le_antisymm ?_
      (invPowLeftIdealChain_zero S b s ▸ invPowLeftIdealChain_mono S b s (Nat.zero_le m))
    rw [invPowLeftIdealChain_def]; refine iSup₂_le fun j _ ↦ ?_
    rintro _ ⟨y, hy, rfl⟩; exact Ideal.IsTwoSided.mul_mem_of_left _ hy
  · obtain ⟨n, hn⟩ := h s; have hstep := hn (n + 1) (Nat.le_succ n)
    let u : R[S⁻¹] := (s : R) /ₒ (1 : S)
    have hu : u = numeratorRingHom (S := S) s.1 := (numeratorRingHom_apply s.1).symm
    have hmap_le : Submodule.map (LinearMap.mulRight R[S⁻¹] (u ^ n))
        (invPowLeftIdealChain S b s n) ≤ mapLeftIdeal S b.asIdeal := by
      rw [invPowLeftIdealChain_def, Submodule.map_iSup]; simp_rw [Submodule.map_iSup]
      refine iSup₂_le fun j hj ↦ ?_; have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simp only [LinearMap.mulRight_apply]
      have hpow : (((1 : R) /ₒ s) ^ j) * (u ^ n) = numeratorRingHom (S := S) (s.1 ^ (n - j)) := by
        rw [(by rw [← pow_add, Nat.add_sub_of_le hjn] : u ^ n = (u ^ j) * (u ^ (n - j))),
          ← mul_assoc, inv_oreDiv_pow_mul_pow_self s j, one_mul, hu, ← map_pow]
      rw [mul_assoc, hpow]; exact mul_numeratorRingHom_mem_mapLeftIdeal b hy _
    have hx_mem :
        (x /ₒ (1 : S)) * (((1 : R) /ₒ s) ^ (n + 1)) ∈ invPowLeftIdealChain S b s (n + 1) := by
      rw [invPowLeftIdealChain_succ]
      exact Submodule.mem_sup_right ⟨x /ₒ (1 : S), oreDiv_mem_mapLeftIdeal hx 1, rfl⟩
    rw [hstep] at hx_mem; have hres := hmap_le ⟨_, hx_mem, rfl⟩
    simp only [LinearMap.mulRight_apply] at hres
    have hcancel : (((1 : R) /ₒ s) ^ (n + 1)) * (u ^ n) = (1 : R) /ₒ s := by
      rw [pow_succ', mul_assoc, inv_oreDiv_pow_mul_pow_self s n, mul_one]
    rwa [mul_assoc, hcancel] at hres
end ChainExplicit

/-- Single-step stabilization propagates to all larger indices for `invPowLeftIdealChain`. -/
theorem invPowLeftIdealChain_eq_of_succ_eq {S : Submonoid R} [OreSet S] {b : TwoSidedIdeal R}
    {s : S} {n : ℕ} (h : invPowLeftIdealChain S b s (n + 1) = invPowLeftIdealChain S b s n) :
    ∀ m ≥ n, invPowLeftIdealChain S b s m = invPowLeftIdealChain S b s n := by
  have hadd : ∀ k : ℕ, invPowLeftIdealChain S b s (n + k) = invPowLeftIdealChain S b s n := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, invPowLeftIdealChain_succ_eq_sup_map, ih,
        ← invPowLeftIdealChain_succ_eq_sup_map, h]
  intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hadd k
/-- Six-way equivalence for when $S^{-1}\mathfrak{b}$ is a two-sided ideal of `R[S⁻¹]`. -/
theorem mapLeftIdeal_isTwoSided_tfae {S : Submonoid R} [OreSet S] (hS : IsLeftDenominatorSet S)
    (b : TwoSidedIdeal R) : List.TFAE [ (mapLeftIdeal S b.asIdeal).IsTwoSided,
      ∀ s : S, ∀ x ∈ b, (x /ₒ (1 : S)) * ((1 : R) /ₒ s) ∈ mapLeftIdeal S b.asIdeal,
      ∀ r : R, ∀ s ∈ S, r * s ∈ b → ∃ s' ∈ S, s' * r ∈ b,
      ∀ r : R, ∀ s ∈ S, r * s ∈ leftAssocIdeal hS.satisfiesLeftOre ⊔ b →
        ∃ s' ∈ S, s' * r ∈ leftAssocIdeal hS.satisfiesLeftOre ⊔ b,
      rightSTorsion (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre)))
        ((R ⧸ leftAssocIdeal hS.satisfiesLeftOre) ⧸
          b.map (TwoSidedIdeal.Quotient.mk (leftAssocIdeal hS.satisfiesLeftOre))) ⊆
        leftSTorsion (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre)))
          ((R ⧸ leftAssocIdeal hS.satisfiesLeftOre) ⧸
            b.map (TwoSidedIdeal.Quotient.mk (leftAssocIdeal hS.satisfiesLeftOre))),
      ∀ s : S, ∃ n : ℕ, ∀ m ≥ n,
        invPowLeftIdealChain S b s m = invPowLeftIdealChain S b s n ] := by
  tfae_have 1 ↔ 2 := by
    rw [mapLeftIdeal_isTwoSided_iff]; exact ⟨fun h s x hx ↦ h x hx s, fun h x hx s ↦ h s x hx⟩
  tfae_have 1 ↔ 3 := mapLeftIdeal_isTwoSided_iff_forall_mul_mem S b
  tfae_have 3 → 4 := by
    intro h3 r s hs hrs; rcases TwoSidedIdeal.mem_sup.mp hrs with ⟨x, hx, y, hy, hxy⟩
    rcases mem_leftTorsionSet_iff_exists_mem.mp
      ((mem_leftAssocIdeal_iff hS.satisfiesLeftOre).mp hx) with ⟨s₁, hs₁, hs₁x⟩
    rcases h3 (s₁ * r) s hs
      (by rw [mul_assoc, ← hxy, mul_add, hs₁x, zero_add]; exact b.mul_mem_left s₁ y hy)
      with ⟨s₂, hs₂, hs₂r⟩
    exact ⟨s₂ * s₁, S.mul_mem hs₂ hs₁, TwoSidedIdeal.mem_sup_right (by rwa [mul_assoc])⟩
  tfae_have 4 → 3 := by
    intro h4 r s hs hrs; rcases h4 r s hs (TwoSidedIdeal.mem_sup_right hrs) with ⟨s₁, hs₁, hs₁r⟩
    rcases TwoSidedIdeal.mem_sup.mp hs₁r with ⟨x, hx, y, hy, hxy⟩
    rcases mem_leftTorsionSet_iff_exists_mem.mp
      ((mem_leftAssocIdeal_iff hS.satisfiesLeftOre).mp hx) with ⟨s₂, hs₂, hs₂x⟩
    exact ⟨s₂ * s₁, S.mul_mem hs₂ hs₁,
      by rw [mul_assoc, ← hxy, mul_add, hs₂x, zero_add]; exact b.mul_mem_left s₂ y hy⟩
  tfae_have 4 ↔ 5 := by
    set a := leftAssocIdeal hS.satisfiesLeftOre; set bbar := b.map (TwoSidedIdeal.Quotient.mk a)
    set Sbar := S.map (TwoSidedIdeal.Quotient.mkRingHom a)
    have hmem : ∀ u : R, TwoSidedIdeal.Quotient.mk a u ∈ bbar ↔ u ∈ a ⊔ b := fun u ↦ by
      rw [← TwoSidedIdeal.mem_comap (TwoSidedIdeal.Quotient.mk a),
        TwoSidedIdeal.comap_map_of_surjective (TwoSidedIdeal.Quotient.mk a)
          (TwoSidedIdeal.Quotient.mk_surjective a) b, TwoSidedIdeal.Quotient.ker_mk, sup_comm]
    refine ⟨fun h4 z hz ↦ ?_, fun h5 r s hs hrs ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective bbar z
      obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
      rcases (mem_rightSTorsion_quotient_mk_iff _ bbar).mp hz with ⟨sbar, hsbar, hrs⟩
      rcases Submonoid.mem_map.mp hsbar with ⟨s, hs, rfl⟩
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, hmem] at hrs
      rcases h4 r s hs hrs with ⟨s', hs', hs'r⟩; rw [mem_leftSTorsion_quotient_mk_iff]
      exact ⟨TwoSidedIdeal.Quotient.mkRingHom a s', Submonoid.mem_map_of_mem _ hs',
        by rwa [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, hmem]⟩
    · have hz := (mem_rightSTorsion_quotient_mk_iff Sbar bbar
          (a := TwoSidedIdeal.Quotient.mk a r)).mpr
        ⟨TwoSidedIdeal.Quotient.mkRingHom a s, Submonoid.mem_map_of_mem _ hs,
          by rwa [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, hmem]⟩
      rcases (mem_leftSTorsion_quotient_mk_iff _ bbar).mp (h5 hz) with ⟨_, ⟨s', hs', rfl⟩, hs'r⟩
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, hmem] at hs'r; exact ⟨s', hs', hs'r⟩
  tfae_have 1 ↔ 6 := mapLeftIdeal_isTwoSided_iff_stabilizes S b; tfae_finish
/-- `RespectsIdealStructure S` depends only on `S` and `R`, independent of `OreSet S`. -/
theorem respectsIdealStructure_iff_forall_mul_mem (S : Submonoid R) [OreSet S] :
    RespectsIdealStructure S ↔
      ∀ (I : TwoSidedIdeal R) (r : R), ∀ s ∈ S, r * s ∈ I → ∃ s' ∈ S, s' * r ∈ I := by
  simp only [respectsIdealStructure_iff, mapLeftIdeal_isTwoSided_iff_forall_mul_mem]
theorem isIdealPreservingLeftDenomSet_iff {S : Submonoid R} [OreSet S]
    (hS : IsLeftDenominatorSet S) : IsIdealPreservingLeftDenomSet S ↔ RespectsIdealStructure S := by
  rw [isIdealPreservingLeftDenomSet_iff_exists, respectsIdealStructure_iff_forall_mul_mem]
  exact ⟨fun ⟨hS', h⟩ ↦ (@respectsIdealStructure_iff_forall_mul_mem R _ S hS'.oreSet).mp h,
    fun h ↦ ⟨hS, (@respectsIdealStructure_iff_forall_mul_mem R _ S hS.oreSet).mpr h⟩⟩
theorem IsIPLRing.respectsIdealStructure (hR : IsIPLRing R) {S : Submonoid R} [OreSet S]
    (hS : IsLeftDenominatorSet S) : RespectsIdealStructure S :=
  (isIdealPreservingLeftDenomSet_iff hS).mp (hR S hS)
/-- $S^{-1}\mathfrak{b}$ is not two-sided iff `invPowLeftIdealChain S b s` is `StrictMono` for some
`s : S`. -/
theorem not_mapLeftIdeal_isTwoSided_iff_exists_strictMono (S : Submonoid R) [OreSet S]
    (b : TwoSidedIdeal R) : ¬ (mapLeftIdeal S b.asIdeal).IsTwoSided ↔
      ∃ s : S, StrictMono (invPowLeftIdealChain S b s) := by
  rw [mapLeftIdeal_isTwoSided_iff_stabilizes, not_forall]
  refine exists_congr fun s ↦ ⟨fun h ↦ strictMono_nat_of_lt_succ fun i ↦ ?_, fun h ⟨n, hn⟩ ↦ ?_⟩
  · exact lt_of_le_of_ne (invPowLeftIdealChain_mono S b s (Nat.le_succ i)) fun heq ↦
      h ⟨i, invPowLeftIdealChain_eq_of_succ_eq heq.symm⟩
  · exact ne_of_lt (h (Nat.lt_succ_self n)) (hn (n + 1) (Nat.le_succ n)).symm
/-- When $S^{-1}\mathfrak{b}$ is not two-sided, neither `R` nor `R[S⁻¹]` is left Noetherian. -/
theorem not_isNoetherianRing_of_not_mapLeftIdeal_isTwoSided {S : Submonoid R} [OreSet S]
    {b : TwoSidedIdeal R} (h : ¬ (mapLeftIdeal S b.asIdeal).IsTwoSided) :
    ¬ IsNoetherianRing R ∧ ¬ IsNoetherianRing R[S⁻¹] := by
  have hRS : ¬ IsNoetherianRing R[S⁻¹] := fun hnoeth ↦ by
    obtain ⟨s, hstrict⟩ := (not_mapLeftIdeal_isTwoSided_iff_exists_strictMono S b).mp h
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth
      ⟨invPowLeftIdealChain S b s, invPowLeftIdealChain_mono S b s⟩
    exact ne_of_lt (hstrict (Nat.lt_succ_self n)) (hn (n + 1) (Nat.le_succ n))
  exact ⟨fun _ ↦ hRS inferInstance, hRS⟩
end AscendingChainAndCriterion

section PrimeAndQuotientCriteria
variable {R : Type*} [Ring R]
/-- Right-ideal finite generation `I.op.asIdeal.FG` is equivalent to `Module.Finite Rᵐᵒᵖ I`. -/
theorem twoSidedIdeal_op_asIdeal_fg_iff_module_finite (I : TwoSidedIdeal R) :
    I.op.asIdeal.FG ↔ Module.Finite Rᵐᵒᵖ I := by
  have hrange : LinearMap.range I.subtypeMop = I.op.asIdeal := by
    ext x; simp only [LinearMap.mem_range, TwoSidedIdeal.subtypeMop_apply,
      TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_op_iff]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x.unop, hx⟩, MulOpposite.op_unop x⟩⟩
  let e : I ≃ₗ[Rᵐᵒᵖ] I.op.asIdeal := (LinearEquiv.ofInjective I.subtypeMop
    (TwoSidedIdeal.subtypeMop_injective I)).trans (LinearEquiv.ofEq _ _ hrange)
  exact (Module.Finite.iff_fg (N := I.op.asIdeal)).symm.trans
    ⟨fun _ ↦ Module.Finite.equiv e.symm, fun _ ↦ Module.Finite.equiv e⟩

section PrimeOreSet
variable {S : Submonoid R} [OreSet S]
/-- If `P` is prime and $S$-saturated, and `S⁻¹P` is two-sided, then `S⁻¹P` is prime in `R[S⁻¹]`. -/
theorem mapTwoSidedIdeal_isPrime_of_saturate_eq {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (hsat : saturateTwoSidedIdeal S P = P) (h2 : (mapLeftIdeal S P.asIdeal).IsTwoSided) :
    (mapTwoSidedIdeal S P h2).IsPrime := by
  rw [TwoSidedIdeal.isPrime_iff]; refine ⟨fun htop ↦ hP.ne_top ?_, fun {A B} hAB ↦ ?_⟩
  · rw [← hsat, ← contractTwoSidedIdeal_mapTwoSidedIdeal S P h2, htop, contractTwoSidedIdeal_top]
  · have hprod : contractTwoSidedIdeal S A * contractTwoSidedIdeal S B ≤ P :=
      (contractTwoSidedIdeal_mul_le S A B).trans ((contractTwoSidedIdeal_mono S hAB).trans
        (by rw [contractTwoSidedIdeal_mapTwoSidedIdeal, hsat]))
    exact (hP.le_or_le hprod).imp
      (fun hA ↦ mapTwoSidedIdeal_contractTwoSidedIdeal S A ▸ mapTwoSidedIdeal_mono S hA _ h2)
      (fun hB ↦ mapTwoSidedIdeal_contractTwoSidedIdeal S B ▸ mapTwoSidedIdeal_mono S hB _ h2)
/-- For prime `P` with $\sigma_S^{-1}(S^{-1} P) = P$, `S⁻¹P` is prime iff it is two-sided. -/
theorem exists_mapTwoSidedIdeal_isPrime_iff_of_saturate_eq {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (hsat : saturateTwoSidedIdeal S P = P) :
    (∃ h2 : (mapLeftIdeal S P.asIdeal).IsTwoSided, (mapTwoSidedIdeal S P h2).IsPrime) ↔
      (mapLeftIdeal S P.asIdeal).IsTwoSided :=
  ⟨fun ⟨h2, _⟩ ↦ h2, fun h2 ↦ ⟨h2, mapTwoSidedIdeal_isPrime_of_saturate_eq hP hsat h2⟩⟩
/-- If `saturateTwoSidedIdeal S P` is prime and `S⁻¹P` is two-sided, then `S⁻¹P` is prime. -/
theorem mapTwoSidedIdeal_isPrime_of_saturate_isPrime {P : TwoSidedIdeal R}
    (hsat : (saturateTwoSidedIdeal S P).IsPrime) (h2 : (mapLeftIdeal S P.asIdeal).IsTwoSided) :
    (mapTwoSidedIdeal S P h2).IsPrime := by
  have h2' : (mapLeftIdeal S (saturateTwoSidedIdeal S P).asIdeal).IsTwoSided := by
    rwa [mapLeftIdeal_saturateTwoSidedIdeal]
  have heq : mapTwoSidedIdeal S (saturateTwoSidedIdeal S P) h2' = mapTwoSidedIdeal S P h2 := by
    ext w; rw [mem_mapTwoSidedIdeal_iff, mem_mapTwoSidedIdeal_iff]
    simp_rw [← TwoSidedIdeal.mem_asIdeal]
    rw [← mem_mapLeftIdeal_iff S, ← mem_mapLeftIdeal_iff S, mapLeftIdeal_saturateTwoSidedIdeal]
  exact heq ▸ mapTwoSidedIdeal_isPrime_of_saturate_eq hsat (saturateTwoSidedIdeal_idem S P) h2'
/-- When $\sigma_S^{-1}(S^{-1} P)$ is prime in `R`, `S⁻¹P` is prime in `R[S⁻¹]` iff two-sided. -/
theorem exists_mapTwoSidedIdeal_isPrime_iff_of_saturate_isPrime {P : TwoSidedIdeal R}
    (hsat : (saturateTwoSidedIdeal S P).IsPrime) :
    (∃ h2 : (mapLeftIdeal S P.asIdeal).IsTwoSided, (mapTwoSidedIdeal S P h2).IsPrime) ↔
      (mapLeftIdeal S P.asIdeal).IsTwoSided :=
  ⟨fun ⟨h2, _⟩ ↦ h2, fun h2 ↦ ⟨h2, mapTwoSidedIdeal_isPrime_of_saturate_isPrime hsat h2⟩⟩
/-- Localization of `R` at a left denominator set with prime left associator ideal is prime. -/
theorem isPrimeRing_oreLocalization_of_leftAssIdeal_isPrime (hS : IsLeftDenominatorSet S)
    (hq : (leftAssocIdeal hS.satisfiesLeftOre).IsPrime) : IsPrimeRing R[S⁻¹] := by
  rw [isPrimeRing_iff_isPrime_bot]
  have h2 : (mapLeftIdeal S (⊥ : TwoSidedIdeal R).asIdeal).IsTwoSided := by
    rw [TwoSidedIdeal.bot_asIdeal, mapLeftIdeal_bot]; infer_instance
  have hbot : mapTwoSidedIdeal S (⊥ : TwoSidedIdeal R) h2 = ⊥ := by
    ext w; rw [mem_mapTwoSidedIdeal_iff, TwoSidedIdeal.mem_bot]
    exact ⟨fun ⟨_, _, ha, hw⟩ ↦ by rw [hw, ha, OreLocalization.zero_oreDiv'],
      fun hw ↦ ⟨0, 1, rfl, by rw [hw, OreLocalization.zero_oreDiv']⟩⟩
  rw [← hbot]; refine mapTwoSidedIdeal_isPrime_of_saturate_isPrime ?_ h2
  rwa [saturateTwoSidedIdeal_bot hS.isLeftOreSet]
/-- Localization of a prime ring at a regular left denominator set (`leftAssocIdeal = ⊥`) is
prime. -/
theorem isPrimeRing_oreLocalization [IsPrimeRing R] (hS : IsLeftDenominatorSet S)
    (ha : leftAssocIdeal hS.satisfiesLeftOre = ⊥) : IsPrimeRing R[S⁻¹] :=
  isPrimeRing_oreLocalization_of_leftAssIdeal_isPrime hS (ha ▸ IsPrimeRing.isPrime_bot)
/-- Prime `P` disjoint from `S` with right-FG saturation satisfies $\sigma_S^{-1}(S^{-1}P) = P$. -/
theorem saturateTwoSidedIdeal_eq_self_of_fg {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (hdisj : Disjoint (P : Set R) (S : Set R)) (hfg : (saturateTwoSidedIdeal S P).op.asIdeal.FG) :
    saturateTwoSidedIdeal S P = P := by
  classical
  set Q := saturateTwoSidedIdeal S P; rcases hfg with ⟨G, hG⟩
  have hex : ∀ H : Finset Rᵐᵒᵖ, (∀ g ∈ H, g.unop ∈ Q) → ∃ t ∈ S, ∀ g ∈ H, t * g.unop ∈ P := by
    intro H; induction H using Finset.induction with
    | empty => exact fun _ ↦ ⟨1, S.one_mem, by simp⟩
    | insert g H _ ih =>
      intro hH; rcases ih (fun x hx ↦ hH x (Finset.mem_insert_of_mem hx)) with ⟨t₁, ht₁, hH₁⟩
      rcases mem_saturateTwoSidedIdeal_iff.mp (hH g (Finset.mem_insert_self g H)) with ⟨s₁, hs₁, hg⟩
      rcases oreCondition (t₁ : R) (⟨s₁, hs₁⟩ : S) with ⟨r, u, hore⟩
      refine ⟨(u : R) * t₁, S.mul_mem u.2 ht₁, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxH
      · rw [hore, mul_assoc]; exact P.mul_mem_left r _ hg
      · rw [mul_assoc]; exact P.mul_mem_left _ _ (hH₁ x hxH)
  obtain ⟨t, htS, htG⟩ := hex G fun g hg ↦
    TwoSidedIdeal.mem_op_iff.mp (TwoSidedIdeal.mem_asIdeal.mp (hG ▸ Submodule.subset_span hg))
  have htQ : ∀ q ∈ Q, t * q ∈ P := fun q hq ↦ by
    have hq_span : MulOpposite.op q ∈ Submodule.span Rᵐᵒᵖ (G : Set Rᵐᵒᵖ) := by
      change MulOpposite.op q ∈ Ideal.span (G : Set Rᵐᵒᵖ)
      rwa [hG, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_op_iff]
    refine Submodule.span_induction (p := fun x _ ↦ t * x.unop ∈ P) (fun x hx ↦ htG x hx)
      (by simp) (fun x y _ _ hx hy ↦ by rw [MulOpposite.unop_add, mul_add]; exact P.add_mem hx hy)
      (fun c x _ hx ↦ ?_) hq_span
    change t * (x.unop * c.unop) ∈ P; rw [← mul_assoc]; exact P.mul_mem_right _ c.unop hx
  refine le_antisymm (fun q hq ↦ ?_) (le_saturateTwoSidedIdeal S P)
  exact (hP.mem_or_mem_of_forall_mul_mul_mem fun r ↦
    by rw [mul_assoc]; exact htQ _ (Q.mul_mem_left r q hq)).resolve_left
      fun htP ↦ Set.disjoint_left.mp hdisj htP htS
/-- Right-module finite-generation form (`Module.Finite Rᵐᵒᵖ`) of saturation equality. -/
theorem saturateTwoSidedIdeal_eq_self_of_module_finite {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (hdisj : Disjoint (P : Set R) (S : Set R))
    (hfin : Module.Finite Rᵐᵒᵖ (saturateTwoSidedIdeal S P)) : saturateTwoSidedIdeal S P = P :=
  saturateTwoSidedIdeal_eq_self_of_fg hP hdisj
    ((twoSidedIdeal_op_asIdeal_fg_iff_module_finite _).mpr hfin)
/-- Over a right Noetherian ring `R`, every prime `P` disjoint from `S` is $S$-saturated. -/
theorem saturateTwoSidedIdeal_eq_self_of_isRightNoetherian [IsNoetherianRing Rᵐᵒᵖ]
    {P : TwoSidedIdeal R} (hP : P.IsPrime) (hdisj : Disjoint (P : Set R) (S : Set R)) :
    saturateTwoSidedIdeal S P = P :=
  saturateTwoSidedIdeal_eq_self_of_fg hP hdisj (IsNoetherian.noetherian _)
end PrimeOreSet

/-- Criterion for $\bar{S} = \pi_{\mathfrak{b}}(S)$ (`b ≠ ⊤`) to lie in $\mathrm{Den}_l(R/b, 0)$. -/
theorem isLeftDenominatorSet_map_quotient_eq_bot_iff_isRegularSubmonoid {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) {b : TwoSidedIdeal R} (hb : b ≠ ⊤) :
    IsLeftDenominatorSetWithAss (S.map (TwoSidedIdeal.Quotient.mkRingHom b)) ⊥ ↔
      IsRegularSubmonoid (S.map (TwoSidedIdeal.Quotient.mkRingHom b)) := by
  rw [isLeftDenominatorSetWithAss_iff]
  refine ⟨fun ⟨hS', hbot⟩ ↦ hS'.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp hbot,
    fun hreg ↦ ?_⟩
  have _ : Nontrivial (R ⧸ b) := TwoSidedIdeal.nontrivial_quotient_iff.mpr hb
  have hdisj : Disjoint (b : Set R) (S : Set R) := Set.disjoint_left.mpr fun x hxb hxS ↦
    zero_notMem_nonZeroDivisors (isRegularSubmonoid_iff.mp hreg
      (Submonoid.mem_map.mpr ⟨x, hxS, by
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
        exact hxb⟩))
  have hDen := isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre hreg
    (hS.isLeftOreSet.map_quotient hdisj).satisfiesLeftOre
  exact ⟨hDen, hDen.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mpr hreg⟩
/-- Iterated quotient denominator-set criterion via vanishing right $\tilde{S}$-torsion. -/
theorem isLeftDenominatorSet_quotient_leftAssIdeal_iff {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) {b : TwoSidedIdeal R}
    (hdisj : Disjoint ((leftAssocIdeal hS.satisfiesLeftOre ⊔ b : TwoSidedIdeal R) : Set R)
      (S : Set R)) :
    let I := leftAssocIdeal hS.satisfiesLeftOre ⊔ b
    let S₀ := S.map (TwoSidedIdeal.Quotient.mkRingHom I)
    let cbar := leftAssocIdeal (hS.isLeftOreSet.map_quotient hdisj).satisfiesLeftOre
    let Stilde := S₀.map (TwoSidedIdeal.Quotient.mkRingHom cbar)
    IsLeftDenominatorSetWithAss Stilde ⊥ ↔
      ∀ x : (R ⧸ I) ⧸ cbar, ∀ s ∈ Stilde, x * s = 0 → x = 0 := by
  intro I S₀ cbar Stilde; have hS₀ : IsLeftOreSet S₀ := hS.isLeftOreSet.map_quotient hdisj
  have hStilde : IsLeftOreSet Stilde := hS₀.map_quotient (disjoint_leftAssocIdeal hS₀)
  have _ : Nontrivial ((R ⧸ I) ⧸ cbar) := hStilde.nontrivial
  have hleft_reg : ∀ x : (R ⧸ I) ⧸ cbar, ∀ s ∈ Stilde, s * x = 0 → x = 0 := by
    intro x s hs hsx; obtain ⟨q, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective cbar x
    rcases Submonoid.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hsx
    rcases mem_leftTorsionSet_iff_exists_mem.mp
      ((mem_leftAssocIdeal_iff hS₀.satisfiesLeftOre).mp hsx) with ⟨t₀, ht₀, ht₀s₀q⟩
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_leftAssocIdeal_iff,
      mem_leftTorsionSet_iff_exists_mem]
    exact ⟨t₀ * s₀, S₀.mul_mem ht₀ hs₀, by rwa [mul_assoc]⟩
  rw [isLeftDenominatorSetWithAss_iff]; refine ⟨fun ⟨hDen, hbot⟩ x s hs hxs ↦
    (mem_nonZeroDivisors_iff.mp (isRegularSubmonoid_iff.mp
      (hDen.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp hbot) hs)).2 x hxs, fun hright_reg ↦ ?_⟩
  have hreg : IsRegularSubmonoid Stilde := isRegularSubmonoid_iff.mpr fun s hs ↦
    mem_nonZeroDivisors_iff.mpr ⟨fun x ↦ hleft_reg x s hs, fun x ↦ hright_reg x s hs⟩
  have hDen := isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre hreg
    hStilde.satisfiesLeftOre
  exact ⟨hDen, hDen.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mpr hreg⟩
/-- Right-torsion formulation $\mathrm{tor}_{r, \bar{S}}(\bar{R}/\bar{\mathfrak{c}}) = \{0\}$. -/
theorem isLeftDenominatorSet_quotient_leftAssIdeal_iff_rightSTorsion {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) {b : TwoSidedIdeal R}
    (hdisj : Disjoint ((leftAssocIdeal hS.satisfiesLeftOre ⊔ b : TwoSidedIdeal R) : Set R)
      (S : Set R)) :
    let I := leftAssocIdeal hS.satisfiesLeftOre ⊔ b
    let S₀ := S.map (TwoSidedIdeal.Quotient.mkRingHom I)
    let cbar := leftAssocIdeal (hS.isLeftOreSet.map_quotient hdisj).satisfiesLeftOre
    let Stilde := S₀.map (TwoSidedIdeal.Quotient.mkRingHom cbar)
    IsLeftDenominatorSetWithAss Stilde ⊥ ↔ rightSTorsion S₀ ((R ⧸ I) ⧸ cbar) = {0} := by
  intro I S₀ cbar Stilde; have hiff := isLeftDenominatorSet_quotient_leftAssIdeal_iff hS hdisj
  dsimp only at hiff; rw [hiff, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun h ↦ ⟨zero_mem_rightSTorsion S₀ _, fun x hx ↦ ?_⟩, fun ⟨_, h⟩ x s hs hxs ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective cbar x
    rcases (mem_rightSTorsion_quotient_mk_iff S₀ cbar).mp hx with ⟨s₀, hs₀, hqs₀⟩
    exact h _ (TwoSidedIdeal.Quotient.mkRingHom cbar s₀) (Submonoid.mem_map_of_mem _ hs₀)
      (by rwa [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem])
  · obtain ⟨q, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective cbar x; rcases hs with ⟨s₀, hs₀, rfl⟩
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hxs
    exact h _ ((mem_rightSTorsion_quotient_mk_iff S₀ cbar).mpr ⟨s₀, hs₀, hxs⟩)
end PrimeAndQuotientCriteria

section Witnesses
/-- Every simple ring (in particular $M_2(\mathbb{Q})$) is prime rich. -/
theorem isPrimeRich_of_isSimpleRing {R : Type*} [Ring R] [IsSimpleRing R] : IsPrimeRich R := by
  intro I; rcases eq_bot_or_eq_top I with rfl | rfl
  · exact ⟨[⊥], fun Q hQ ↦ by
      rw [List.mem_singleton.mp hQ]; exact ⟨IsPrimeRing.isPrime_bot, le_rfl⟩, by simp⟩
  · exact ⟨[], fun _ hQ ↦ False.elim (List.not_mem_nil hQ), by simp⟩
private lemma span_three_zmod6_eq_toTwoSided :
    TwoSidedIdeal.span {(3 : ZMod 6)} = (Ideal.span {(3 : ZMod 6)}).toTwoSided := by
  refine le_antisymm
    (TwoSidedIdeal.span_le.mpr fun _ hx ↦ Ideal.mem_toTwoSided.mpr (Ideal.subset_span hx)) ?_
  intro x hx; have hle : Ideal.span {(3 : ZMod 6)} ≤ (TwoSidedIdeal.span {(3 : ZMod 6)}).asIdeal :=
    Ideal.span_le.mpr fun _ hy ↦ TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hy)
  exact TwoSidedIdeal.mem_asIdeal.mp (hle (Ideal.mem_toTwoSided.mp hx))
/-- Over $\mathbb{Z}/6\mathbb{Z}$ at $S = \{2^k\}$, `minDisjoint` equals `{(3)}`. -/
theorem minDisjoint_powers_two_zmod6 : minDisjoint (ZMod 6) (Submonoid.powers (2 : ZMod 6)) =
    {(Ideal.span {(3 : ZMod 6)}).toTwoSided} := by
  ext P; rw [mem_minDisjoint_iff, TwoSidedIdeal.minimalPrimes_bot_zmod_six]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hP, hdisj⟩ ↦ hP.resolve_left fun h2 ↦ ?_, fun hP ↦ ?_⟩
  · subst h2; exact Set.disjoint_left.mp hdisj
      (Ideal.mem_toTwoSided.mpr (Ideal.subset_span (Set.mem_singleton (2 : ZMod 6)))) ⟨1, pow_one _⟩
  · subst hP; refine ⟨Or.inr rfl, ?_⟩
    rw [← span_three_zmod6_eq_toTwoSided, ← leftAssocIdeal_powers_two_zmod6_eq_span_three]
    exact disjoint_leftAssocIdeal
      isDenominatorSet_powers_two_zmod6.isLeftDenominatorSet.isLeftOreSet
/-- Non-vacuity of `isPrimeRing_oreLocalization_of_leftAssIdeal_isPrime` on $\mathbb{Z}/6\mathbb{Z}$
at $S = \{2^k\}$ (`ass_l(S) = (3) ≠ ⊥`). -/
theorem isPrimeRing_oreLocalization_powers_two_zmod6 :
    let hS := isDenominatorSet_powers_two_zmod6.isLeftDenominatorSet; let _ := hS.oreSet
    IsPrimeRing (ZMod 6)[(Submonoid.powers (2 : ZMod 6))⁻¹] := by
  intro hS _; refine isPrimeRing_oreLocalization_of_leftAssIdeal_isPrime hS ?_
  refine TwoSidedIdeal.isPrime_of_mem_minimalPrimes (I := ⊥) ?_
  rw [leftAssocIdeal_powers_two_zmod6_eq_span_three, span_three_zmod6_eq_toTwoSided,
    TwoSidedIdeal.minimalPrimes_bot_zmod_six]; exact Or.inr rfl
end Witnesses

end Papers.arxiv_2312_17299
