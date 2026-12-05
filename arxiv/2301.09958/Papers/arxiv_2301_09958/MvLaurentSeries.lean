module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Hu, "Algebraic automatic continued
   fractions in characteristic $2$ II", arXiv:2301.09958 (v1), https://arxiv.org/abs/2301.09958.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multivariate Formal Laurent Series over $\mathbb{F}_2$

This module formalizes the ring of multivariate formal Laurent series
$\mathbb{F}_2((A)) = \mathbb{F}_2((1/a_0, \dots, 1/a_k))$ over a finite alphabet $A$, its
canonical embeddings from $\mathbb{F}_2[[1/A]]$ and $\mathbb{F}_2[A]$, induced fraction-field
algebra $\mathbb{F}_2(A) \to \mathrm{Frac}(\mathbb{F}_2((A)))$, total-degree valuation
$\mathrm{val}(\varphi)$, and ultrametric norm $2^{-\mathrm{val}(\varphi)}$, in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2301.09958».isPWO_support_iff_bddBelow`,
  `Papers.«arxiv-2301.09958».mkLaurentSeries`: characterization of Hahn-series partial
  well-ordering on $A \to_0 \mathbb{Z}$ by a uniform coordinate lower bound $N \in \mathbb{Z}$.
- `Papers.«arxiv-2301.09958».invVar`, `Papers.«arxiv-2301.09958».formalVar`,
  `Papers.«arxiv-2301.09958».ofMvPowerSeries`, `Papers.«arxiv-2301.09958».ofMvPolynomial`,
  `Papers.«arxiv-2301.09958».seqGeneratingSeries`, `Papers.«arxiv-2301.09958».toSeriesFrac`,
  `Papers.«arxiv-2301.09958».ratToSeriesFrac`: formal variables $a_j$ and $a_j^{-1}$, canonical
  embeddings $\mathbb{F}_2[[1/A]] \hookrightarrow \mathbb{F}_2((A))$ and
  $\mathbb{F}_2[A] \hookrightarrow \mathbb{F}_2((A))$, generating series in $\mathbb{F}_2[A][[z]]$,
  and induced fraction-field algebra $\mathbb{F}_2(A) \to \mathrm{Frac}(\mathbb{F}_2((A)))$.
- `Papers.«arxiv-2301.09958».totalDeg`, `Papers.«arxiv-2301.09958».seriesVal`,
  `Papers.«arxiv-2301.09958».seriesNorm`: total-degree valuation $\mathrm{val}(\varphi)$ and
  ultrametric norm $2^{-\mathrm{val}(\varphi)}$, with `MetricSpace`, `IsUltrametricDist`,
  `IsTopologicalRing`, uniform lower-bound Cauchy completeness, Frobenius infinite-sum additivity,
  and continuity of `Ring.inverse` along unit sequences.

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):

- Subsection 1.1 (`\label{ss:1}`, lines 198–212, Eq. `\label{eq:star}`): multivariate Laurent
  series ring $\mathbb{F}_2((A))$, support lower-bound characterization
  `isPWO_support_iff_bddBelow`, characteristic $2$ and domain instances, `ofMvPolynomial`,
  `ofMvPowerSeries`, `seqGeneratingSeries`, and fraction-field embeddings `toSeriesFrac` and
  `ratToSeriesFrac`.
- Subsection 1.1 (`\label{ss:1}`, lines 214–219): total-degree valuation `seriesVal`, ultrametric
  norm `seriesNorm`, Cauchy completeness on uniformly bounded-below subsets and on
  $\mathbb{F}_2[[1/A]]$, and Frobenius $2^m$-th power additivity on convergent infinite sums.
-/

public section

open scoped HahnSeries

namespace Papers.arxiv_2301_09958

section LaurentRing

variable {A : Type*}

/-- On a finite alphabet $A$, a coefficient function $c : (A \to_0 \mathbb{Z}) \to \mathbb{F}_2$
has partially well-ordered support if and only if there is an integer $N$ bounding all coordinates
of every multi-index in the support from below. -/
theorem isPWO_support_iff_bddBelow [Finite A] (c : (A →₀ ℤ) → ZMod 2) :
    (Function.support c).IsPWO ↔ ∃ N : ℤ, ∀ n, c n ≠ 0 → ∀ a, N ≤ n a := by
  classical
  cases nonempty_fintype A
  constructor
  · intro hs
    have hcoord : ∀ a : A, ∃ B : ℤ, ∀ n, c n ≠ 0 → B ≤ n a := fun a ↦ by
      let Sa : Set ℤ := (fun n : A →₀ ℤ ↦ n a) '' Function.support c
      have hwf : Sa.IsWF := (hs.image_of_monotone fun _ _ h ↦ h a).isWF
      by_cases hne : Sa.Nonempty
      · exact ⟨hwf.min hne, fun n hn ↦ hwf.min_le hne ⟨n, hn, rfl⟩⟩
      · exact ⟨0, fun n hn ↦ (hne ⟨n a, n, hn, rfl⟩).elim⟩
    choose B hB using hcoord
    by_cases hA : (Finset.univ : Finset A).Nonempty
    · exact ⟨Finset.univ.inf' hA B, fun n hn a ↦
        le_trans (Finset.inf'_le B (Finset.mem_univ a)) (hB a n hn)⟩
    · exact ⟨0, fun _ _ a ↦ (hA ⟨a, Finset.mem_univ a⟩).elim⟩
  · rintro ⟨N, hN⟩
    let φ : (A →₀ ℕ) → (A →₀ ℤ) :=
      fun m ↦ Finsupp.equivFunOnFinite.symm fun a ↦ N + (m a : ℤ)
    have hmono : Monotone φ := fun m₁ m₂ hm a ↦ by
      change N + (m₁ a : ℤ) ≤ N + (m₂ a : ℤ); have := hm a; omega
    refine ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set (A →₀ ℕ))).image_of_monotone
      hmono).mono fun n hn ↦ ⟨Finsupp.equivFunOnFinite.symm fun a ↦ (n a - N).toNat,
      Set.mem_univ _, Finsupp.ext fun a ↦ ?_⟩
    change N + (((n a - N).toNat : ℕ) : ℤ) = n a
    have := hN n hn a; omega

/-- Construct a multivariate Laurent series in $\mathbb{F}_2((A))$ from a coefficient family
whose support has a uniform integer coordinate lower bound. -/
noncomputable def mkLaurentSeries [Finite A] (c : (A →₀ ℤ) → ZMod 2)
    (hc : ∃ N : ℤ, ∀ n, c n ≠ 0 → ∀ a, N ≤ n a) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  ⟨c, (isPWO_support_iff_bddBelow c).mpr hc⟩

lemma mkLaurentSeries_def [Finite A] (c : (A →₀ ℤ) → ZMod 2)
    (hc : ∃ N : ℤ, ∀ n, c n ≠ 0 → ∀ a, N ≤ n a) :
    mkLaurentSeries c hc = ⟨c, (isPWO_support_iff_bddBelow c).mpr hc⟩ := by rfl

@[simp, grind =]
theorem coeff_mkLaurentSeries [Finite A] (c : (A →₀ ℤ) → ZMod 2)
    (hc : ∃ N : ℤ, ∀ n, c n ≠ 0 → ∀ a, N ≤ n a) (n : A →₀ ℤ) :
    (mkLaurentSeries c hc).coeff n = c n := by rfl

/-- Every series $\varphi \in \mathbb{F}_2((A))$ over a finite alphabet has a uniform coordinate
lower bound $N \in \mathbb{Z}$ on its support. -/
theorem exists_coord_lower_bound [Finite A] (φ : (ZMod 2)⟦A →₀ ℤ⟧) :
    ∃ N : ℤ, ∀ n, φ.coeff n ≠ 0 → ∀ a, N ≤ n a :=
  (isPWO_support_iff_bddBelow φ.coeff).mp φ.isPWO_support

/-- Characteristic $2$ instance on the multivariate Laurent series ring $\mathbb{F}_2((A))$. -/
scoped instance instCharPMvLaurent : CharP ((ZMod 2)⟦A →₀ ℤ⟧) 2 := by
  refine ⟨fun k ↦ ?_⟩
  rw [← map_natCast (HahnSeries.C : ZMod 2 →+* (ZMod 2)⟦A →₀ ℤ⟧) k, ← map_zero HahnSeries.C,
    HahnSeries.C_injective.eq_iff, CharP.cast_eq_zero_iff (ZMod 2) 2]

private noncomputable def natToIntFinsupp : (A →₀ ℕ) →+ (A →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

private theorem natToIntFinsupp_injective : Function.Injective (natToIntFinsupp (A := A)) :=
  fun _ _ h ↦ Finsupp.ext fun a ↦ by simpa [natToIntFinsupp] using congrArg (fun f ↦ f a) h

private theorem natToIntFinsupp_le_iff {m₁ m₂ : A →₀ ℕ} :
    natToIntFinsupp m₁ ≤ natToIntFinsupp m₂ ↔ m₁ ≤ m₂ := by simp [Finsupp.le_def, natToIntFinsupp]

private noncomputable def embNatSeries : (ZMod 2)⟦A →₀ ℕ⟧ →+* (ZMod 2)⟦A →₀ ℤ⟧ :=
  HahnSeries.embDomainRingHom natToIntFinsupp natToIntFinsupp_injective fun _ _ ↦
    natToIntFinsupp_le_iff

private theorem coeff_embNatSeries (f : (ZMod 2)⟦A →₀ ℕ⟧) (m : A →₀ ℕ) :
    (embNatSeries f).coeff (natToIntFinsupp m) = f.coeff m :=
  HahnSeries.embDomain_coeff (f := ⟨⟨natToIntFinsupp, natToIntFinsupp_injective⟩,
    natToIntFinsupp_le_iff⟩)

private theorem coeff_embNatSeries_of_neg {f : (ZMod 2)⟦A →₀ ℕ⟧} {n : A →₀ ℤ} {a : A}
    (hna : n a < 0) : (embNatSeries f).coeff n = 0 := by
  refine HahnSeries.embDomain_of_notMem_range
    (f := ⟨⟨natToIntFinsupp, natToIntFinsupp_injective⟩, natToIntFinsupp_le_iff⟩) ?_
  rintro ⟨m, rfl⟩
  simp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, natToIntFinsupp,
    Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Nat.coe_castAddMonoidHom] at hna
  omega

private theorem mem_range_embNatSeries_iff [Finite A] {φ : (ZMod 2)⟦A →₀ ℤ⟧} :
    φ ∈ Set.range (embNatSeries (A := A)) ↔ ∀ n, φ.coeff n ≠ 0 → ∀ a, 0 ≤ n a := by
  constructor
  · rintro ⟨f, rfl⟩ n hn a
    exact by_contra fun hlt ↦ hn (coeff_embNatSeries_of_neg (not_le.mp hlt))
  · intro hφ
    refine ⟨⟨fun m ↦ φ.coeff (natToIntFinsupp m), Set.isPWO_of_wellQuasiOrderedLE _⟩, ?_⟩
    ext n
    by_cases hnn : ∀ a, 0 ≤ n a
    · let m : A →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a ↦ (n a).toNat
      have hnm : natToIntFinsupp m = n := by
        ext a; change (((n a).toNat : ℕ) : ℤ) = n a; have := hnn a; omega
      rw [← hnm, coeff_embNatSeries]
    · push Not at hnn; rcases hnn with ⟨a, ha⟩
      rw [coeff_embNatSeries_of_neg ha]
      exact (by_contra fun hne ↦ not_le.mpr ha (hφ n hne a)).symm

/-- Over a finite alphabet $A$, the ring $\mathbb{F}_2((A))$ has no zero divisors. -/
scoped instance instNoZeroDivisorsMvLaurent [Finite A] : NoZeroDivisors ((ZMod 2)⟦A →₀ ℤ⟧) where
  eq_zero_or_eq_zero_of_mul_eq_zero {φ ψ} hmul := by
    obtain ⟨N₁, hN₁⟩ := exists_coord_lower_bound φ
    obtain ⟨N₂, hN₂⟩ := exists_coord_lower_bound ψ
    let B : ℤ := min (min N₁ N₂) 0
    let s : A →₀ ℤ := Finsupp.equivFunOnFinite.symm fun _ ↦ -B
    have hs_inv : HahnSeries.single (-s) (1 : ZMod 2) * HahnSeries.single s 1 = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
    have hshift : ∀ {χ : (ZMod 2)⟦A →₀ ℤ⟧} {N : ℤ}, B ≤ N →
        (∀ n, χ.coeff n ≠ 0 → ∀ a, N ≤ n a) →
        HahnSeries.single s (1 : ZMod 2) * χ ∈ Set.range embNatSeries := by
      intro χ N hBN hN; rw [mem_range_embNatSeries_iff]; intro n hn a
      obtain ⟨p, hp, q, hq, rfl⟩ := HahnSeries.support_mul_subset hn
      have hp_eq : p = s := by
        simpa [HahnSeries.support_single_of_ne (one_ne_zero : (1 : ZMod 2) ≠ 0)] using hp
      subst hp_eq; have := hN q hq a; change 0 ≤ -B + q a; omega
    obtain ⟨f, hf⟩ := hshift (le_trans (min_le_left _ _) (min_le_left _ _)) hN₁
    obtain ⟨g, hg⟩ := hshift (le_trans (min_le_left _ _) (min_le_right _ _)) hN₂
    have hfg : embNatSeries (f * g) = 0 := by
      rw [map_mul, hf, hg]
      calc
        HahnSeries.single s (1 : ZMod 2) * φ * (HahnSeries.single s 1 * ψ)
            = HahnSeries.single s 1 * HahnSeries.single s 1 * (φ * ψ) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    rcases mul_eq_zero.mp
      (HahnSeries.embDomain_injective (hfg.trans (map_zero embNatSeries).symm)) with rfl | rfl
    · left; rw [← one_mul φ, ← hs_inv, mul_assoc, ← hf, map_zero, mul_zero]
    · right; rw [← one_mul ψ, ← hs_inv, mul_assoc, ← hg, map_zero, mul_zero]

/-- Over a finite alphabet $A$, the multivariate Laurent series ring $\mathbb{F}_2((A))$ is an
integral domain. -/
scoped instance instIsDomainMvLaurent [Finite A] : IsDomain ((ZMod 2)⟦A →₀ ℤ⟧) :=
  NoZeroDivisors.to_isDomain _

/-- The inverse formal variable $a^{-1} \in \mathbb{F}_2((A))$, represented by the single basis
element at exponent $\mathbf{e}_a$. -/
noncomputable def invVar (a : A) : (ZMod 2)⟦A →₀ ℤ⟧ := HahnSeries.single (Finsupp.single a 1) 1

lemma invVar_def (a : A) : invVar a = HahnSeries.single (Finsupp.single a 1) 1 := by rfl

/-- The formal variable $a \in \mathbb{F}_2((A))$, represented by the single basis element at
exponent $-\mathbf{e}_a$. -/
noncomputable def formalVar (a : A) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  HahnSeries.single (-Finsupp.single a (1 : ℤ)) 1

lemma formalVar_def (a : A) : formalVar a = HahnSeries.single (-Finsupp.single a (1 : ℤ)) 1 := by
  rfl

@[simp, grind =]
theorem formalVar_mul_invVar (a : A) : formalVar a * invVar a = 1 := by
  rw [formalVar_def, invVar_def, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
    HahnSeries.single_zero_one]

@[simp, grind =]
theorem invVar_mul_formalVar (a : A) : invVar a * formalVar a = 1 := by
  rw [mul_comm, formalVar_mul_invVar]

@[simp] theorem formalVar_ne_zero (a : A) : formalVar a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
@[simp] theorem invVar_ne_zero (a : A) : invVar a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

@[simp] theorem isUnit_formalVar (a : A) : IsUnit (formalVar a) :=
  ⟨⟨formalVar a, invVar a, formalVar_mul_invVar a, invVar_mul_formalVar a⟩, rfl⟩

@[simp] theorem isUnit_invVar (a : A) : IsUnit (invVar a) :=
  ⟨⟨invVar a, formalVar a, invVar_mul_formalVar a, formalVar_mul_invVar a⟩, rfl⟩

@[simp, grind =] theorem ringInverse_formalVar (a : A) : Ring.inverse (formalVar a) = invVar a :=
  Ring.inverse_unit ⟨formalVar a, invVar a, formalVar_mul_invVar a, invVar_mul_formalVar a⟩

@[simp, grind =] theorem ringInverse_invVar (a : A) : Ring.inverse (invVar a) = formalVar a :=
  Ring.inverse_unit ⟨invVar a, formalVar a, invVar_mul_formalVar a, formalVar_mul_invVar a⟩

/-- Canonical ring embedding $\mathbb{F}_2[[1/A]] \hookrightarrow \mathbb{F}_2((A))$ sending the
power-series variable $X_a$ to $a^{-1}$. -/
noncomputable def ofMvPowerSeries [Finite A] :
    MvPowerSeries A (ZMod 2) →+* (ZMod 2)⟦A →₀ ℤ⟧ :=
  (HahnSeries.embDomainRingHom (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
    (by exact natToIntFinsupp_injective) (by exact fun _ _ ↦ natToIntFinsupp_le_iff)).comp
    HahnSeries.toMvPowerSeries.symm.toRingHom

/-- The embedding `ofMvPowerSeries` is injective. -/
theorem ofMvPowerSeries_injective [Finite A] : Function.Injective (ofMvPowerSeries (A := A)) :=
  HahnSeries.embDomain_injective.comp HahnSeries.toMvPowerSeries.symm.injective

@[simp, grind =]
theorem coeff_ofMvPowerSeries [Finite A] (f : MvPowerSeries A (ZMod 2)) (m : A →₀ ℕ) :
    (ofMvPowerSeries f).coeff (m.mapRange Int.ofNat rfl) = MvPowerSeries.coeff m f :=
  coeff_embNatSeries (HahnSeries.toMvPowerSeries.symm f) m

theorem coeff_ofMvPowerSeries_of_neg [Finite A] (f : MvPowerSeries A (ZMod 2)) {n : A →₀ ℤ}
    {a : A} (hna : n a < 0) : (ofMvPowerSeries f).coeff n = 0 :=
  coeff_embNatSeries_of_neg hna

/-- A series $\varphi \in \mathbb{F}_2((A))$ belongs to the image of `ofMvPowerSeries` if and only
if every multi-index in its support has nonnegative coordinates. -/
theorem mem_range_ofMvPowerSeries_iff [Finite A] {φ : (ZMod 2)⟦A →₀ ℤ⟧} :
    φ ∈ Set.range (ofMvPowerSeries (A := A)) ↔ ∀ n, φ.coeff n ≠ 0 → ∀ a, 0 ≤ n a := by
  have hsurj : Function.Surjective (HahnSeries.toMvPowerSeries (σ := A) (R := ZMod 2)).symm :=
    HahnSeries.toMvPowerSeries.symm.surjective
  change φ ∈ Set.range (embNatSeries ∘ HahnSeries.toMvPowerSeries.symm) ↔ _
  rw [Set.range_comp, hsurj.range_eq, Set.image_univ, mem_range_embNatSeries_iff]

@[simp, grind =]
theorem coeff_zero_ofMvPowerSeries [Finite A] (f : MvPowerSeries A (ZMod 2)) :
    (ofMvPowerSeries f).coeff 0 = MvPowerSeries.constantCoeff f := by
  have h0 : (0 : A →₀ ℕ).mapRange Int.ofNat rfl = (0 : A →₀ ℤ) := by simp
  rw [← h0, coeff_ofMvPowerSeries, MvPowerSeries.coeff_zero_eq_constantCoeff]

@[simp, grind =]
theorem ofMvPowerSeries_X [Finite A] (a : A) :
    ofMvPowerSeries (MvPowerSeries.X a) = invVar a := by
  classical
  ext n; rw [invVar_def, HahnSeries.coeff_single]
  by_cases hn : n = Finsupp.single a 1
  · subst hn
    have hsingle : (Finsupp.single a (1 : ℕ)).mapRange Int.ofNat rfl =
        Finsupp.single a (1 : ℤ) := by simp
    rw [ite_eq_left rfl, ← hsingle]
    exact (coeff_ofMvPowerSeries (MvPowerSeries.X a) (Finsupp.single a 1)).trans
      (by simp [MvPowerSeries.coeff_X])
  · rw [ite_eq_right hn]
    by_cases hnn : ∀ b, 0 ≤ n b
    · let m : A →₀ ℕ := Finsupp.equivFunOnFinite.symm fun b ↦ (n b).toNat
      have hm_eq : m.mapRange Int.ofNat rfl = n := by
        ext b; change (((n b).toNat : ℕ) : ℤ) = n b; have := hnn b; omega
      have hm_ne : m ≠ Finsupp.single a 1 := fun h ↦ hn (by rw [← hm_eq, h]; simp)
      rw [← hm_eq, coeff_ofMvPowerSeries, MvPowerSeries.coeff_X, ite_eq_right hm_ne]
    · push Not at hnn; rcases hnn with ⟨b, hb⟩; exact coeff_ofMvPowerSeries_of_neg _ hb

/-- If a multivariate power series $f \in \mathbb{F}_2[[1/A]]$ has constant coefficient $1$, then
its image in $\mathbb{F}_2((A))$ is a unit with inverse `ofMvPowerSeries (Ring.inverse f)`. -/
theorem isUnit_ofMvPowerSeries_of_constantCoeff_eq_one [Finite A] {f : MvPowerSeries A (ZMod 2)}
    (hf : MvPowerSeries.constantCoeff f = 1) :
    IsUnit (ofMvPowerSeries f) ∧
      Ring.inverse (ofMvPowerSeries f) = ofMvPowerSeries (Ring.inverse f) := by
  rcases MvPowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one) with ⟨u, rfl⟩
  refine ⟨(ofMvPowerSeries (A := A)).isUnit_map u.isUnit, ?_⟩
  let v : ((ZMod 2)⟦A →₀ ℤ⟧)ˣ := Units.map (ofMvPowerSeries (A := A)).toMonoidHom u
  change Ring.inverse (v : (ZMod 2)⟦A →₀ ℤ⟧) = ofMvPowerSeries (Ring.inverse (u : _))
  rw [Ring.inverse_unit v, Ring.inverse_unit u]; rfl

/-- Canonical $\mathbb{F}_2$-algebra embedding $\mathbb{F}_2[A] \hookrightarrow \mathbb{F}_2((A))$
sending each variable $X_a$ to `formalVar a`. -/
noncomputable def ofMvPolynomial : MvPolynomial A (ZMod 2) →ₐ[ZMod 2] (ZMod 2)⟦A →₀ ℤ⟧ :=
  MvPolynomial.aeval formalVar

lemma ofMvPolynomial_def : ofMvPolynomial (A := A) = MvPolynomial.aeval formalVar := by rfl

@[simp, grind =]
theorem ofMvPolynomial_X (a : A) : ofMvPolynomial (MvPolynomial.X a) = formalVar a :=
  MvPolynomial.aeval_X formalVar a

@[simp, grind =]
theorem ofMvPolynomial_monomial (m : A →₀ ℕ) (c : ZMod 2) :
    ofMvPolynomial (MvPolynomial.monomial m c) =
      HahnSeries.single (-(m.mapRange Int.ofNat rfl)) c := by
  classical
  rw [ofMvPolynomial_def, MvPolynomial.aeval_monomial, HahnSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.C_apply]
  have hprod : m.prod (fun a k ↦ formalVar a ^ k) =
      HahnSeries.single (-(m.mapRange Int.ofNat rfl)) (1 : ZMod 2) := by
    induction m using Finsupp.induction with
    | zero => simp
    | single_add a k m ha hk ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x n ↦ formalVar x ^ n) (pow_zero _), ih,
        formalVar_def, HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single, one_mul,
        Finsupp.mapRange_add (fun _ _ ↦ rfl), neg_add]
      congr 2; ext b; simp [Finsupp.single_apply]
  rw [hprod, HahnSeries.single_mul_single, zero_add, mul_one]

/-- The polynomial embedding `ofMvPolynomial : MvPolynomial A (ZMod 2) →ₐ[ZMod 2] (ZMod 2)⟦A →₀ ℤ⟧`
is injective. -/
theorem ofMvPolynomial_injective : Function.Injective (ofMvPolynomial (A := A)) := by
  intro p q h; ext m
  have hm := congrArg (fun φ : (ZMod 2)⟦A →₀ ℤ⟧ ↦ φ.coeff (-(m.mapRange Int.ofNat rfl))) h
  have hcoeff : ∀ r : MvPolynomial A (ZMod 2),
      (ofMvPolynomial r).coeff (-(m.mapRange Int.ofNat rfl)) = r.coeff m := fun r ↦ by
    classical
    induction r using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [ofMvPolynomial_monomial, HahnSeries.coeff_single, MvPolynomial.coeff_monomial]
      have hinj : -(m.mapRange Int.ofNat rfl : A →₀ ℤ) = -(d.mapRange Int.ofNat rfl) ↔ m = d := by
        rw [neg_inj]; exact (natToIntFinsupp_injective (A := A)).eq_iff
      by_cases hdm : d = m
      · subst hdm; simp
      · rw [ite_eq_right (mt hinj.mp (Ne.symm hdm)), ite_eq_right hdm]
    | add r₁ r₂ hr₁ hr₂ =>
      rw [map_add, HahnSeries.coeff_add, hr₁, hr₂, AddMonoidAlgebra.coeff_add]; rfl
  simpa only [hcoeff] using hm

/-- The generating formal power series $\sum_{n \ge 0} u_n z^n \in \mathbb{F}_2[A][[z]]$ attached
to a sequence $u : \mathbb{N} \to A$. -/
noncomputable def seqGeneratingSeries (u : ℕ → A) : PowerSeries (MvPolynomial A (ZMod 2)) :=
  PowerSeries.mk fun n ↦ MvPolynomial.X (u n)

lemma seqGeneratingSeries_def (u : ℕ → A) :
    seqGeneratingSeries u = PowerSeries.mk fun n ↦ MvPolynomial.X (u n) := by rfl

@[simp, grind =]
theorem coeff_seqGeneratingSeries (u : ℕ → A) (n : ℕ) :
    PowerSeries.coeff n (seqGeneratingSeries u) = MvPolynomial.X (u n) :=
  PowerSeries.coeff_mk n _

/-- Canonical ring map from $\mathbb{F}_2((A))$ into its fraction field
$\mathrm{Frac}(\mathbb{F}_2((A)))$. -/
noncomputable abbrev toSeriesFrac :
    (ZMod 2)⟦A →₀ ℤ⟧ →+* FractionRing ((ZMod 2)⟦A →₀ ℤ⟧) :=
  algebraMap ((ZMod 2)⟦A →₀ ℤ⟧) (FractionRing ((ZMod 2)⟦A →₀ ℤ⟧))

lemma toSeriesFrac_def :
    toSeriesFrac (A := A) =
      algebraMap ((ZMod 2)⟦A →₀ ℤ⟧) (FractionRing ((ZMod 2)⟦A →₀ ℤ⟧)) := rfl

/-- The canonical ring map `toSeriesFrac` into the fraction field is injective. -/
theorem toSeriesFrac_injective : Function.Injective (toSeriesFrac (A := A)) :=
  IsFractionRing.injective ((ZMod 2)⟦A →₀ ℤ⟧) (FractionRing ((ZMod 2)⟦A →₀ ℤ⟧))

theorem toSeriesFrac_eq_zero_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} :
    toSeriesFrac φ = 0 ↔ φ = 0 :=
  ⟨fun h ↦ toSeriesFrac_injective (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

/-- Canonical ring embedding of the rational function field $\mathbb{F}_2(A)$ into
$\mathrm{Frac}(\mathbb{F}_2((A)))$, lifted from `ofMvPolynomial`. -/
noncomputable abbrev ratToSeriesFrac [Finite A] :
    FractionRing (MvPolynomial A (ZMod 2)) →+* FractionRing ((ZMod 2)⟦A →₀ ℤ⟧) :=
  IsFractionRing.lift (g := (toSeriesFrac (A := A)).comp (ofMvPolynomial (A := A)).toRingHom)
    (by exact toSeriesFrac_injective.comp ofMvPolynomial_injective)

theorem ratToSeriesFrac_algebraMap [Finite A] (p : MvPolynomial A (ZMod 2)) :
    ratToSeriesFrac (algebraMap (MvPolynomial A (ZMod 2))
      (FractionRing (MvPolynomial A (ZMod 2))) p) = toSeriesFrac (ofMvPolynomial p) :=
  IsFractionRing.lift_algebraMap _ p

/-- The embedding `ratToSeriesFrac` is injective. -/
theorem ratToSeriesFrac_injective [Finite A] : Function.Injective (ratToSeriesFrac (A := A)) :=
  (ratToSeriesFrac (A := A)).injective

/-- Canonical $\mathbb{F}_2(A)$-algebra structure on $\mathrm{Frac}(\mathbb{F}_2((A)))$ via
`ratToSeriesFrac`. -/
noncomputable scoped instance instAlgebraRatSeriesFrac [Finite A] :
    Algebra (FractionRing (MvPolynomial A (ZMod 2))) (FractionRing ((ZMod 2)⟦A →₀ ℤ⟧)) :=
  RingHom.toAlgebra (ratToSeriesFrac (A := A))

@[simp]
theorem algebraMap_ratSeriesFrac_eq [Finite A]
    (x : FractionRing (MvPolynomial A (ZMod 2))) :
    algebraMap (FractionRing (MvPolynomial A (ZMod 2)))
      (FractionRing ((ZMod 2)⟦A →₀ ℤ⟧)) x = ratToSeriesFrac x := by rfl

theorem algebraMap_mvPoly_toSeriesFrac [Finite A] (p : MvPolynomial A (ZMod 2)) :
    algebraMap (FractionRing (MvPolynomial A (ZMod 2))) (FractionRing ((ZMod 2)⟦A →₀ ℤ⟧))
      (algebraMap (MvPolynomial A (ZMod 2)) (FractionRing (MvPolynomial A (ZMod 2))) p) =
      toSeriesFrac (ofMvPolynomial p) :=
  ratToSeriesFrac_algebraMap p

end LaurentRing

section ValuationAndMetric

variable {A : Type*}

/-- Total degree $\sum_{a \in A} n(a) \in \mathbb{Z}$ of an exponent multi-index
$n : A \to_0 \mathbb{Z}$. -/
def totalDeg (n : A →₀ ℤ) : ℤ := n.sum fun _ k ↦ k

lemma totalDeg_def (n : A →₀ ℤ) : totalDeg n = n.sum fun _ k ↦ k := by rfl

theorem totalDeg_eq_univ_sum [Fintype A] (n : A →₀ ℤ) : totalDeg n = ∑ a : A, n a := by
  rw [totalDeg_def, Finsupp.sum_fintype _ _ fun _ ↦ rfl]

@[simp, grind =] theorem totalDeg_zero : totalDeg (0 : A →₀ ℤ) = 0 := by simp [totalDeg_def]

@[simp, grind =]
theorem totalDeg_add (m n : A →₀ ℤ) : totalDeg (m + n) = totalDeg m + totalDeg n :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =]
theorem totalDeg_neg (n : A →₀ ℤ) : totalDeg (-n) = -totalDeg n := by
  have h := totalDeg_add (-n) n; rw [neg_add_cancel, totalDeg_zero] at h; omega

@[simp, grind =]
theorem totalDeg_sub (m n : A →₀ ℤ) : totalDeg (m - n) = totalDeg m - totalDeg n := by
  rw [sub_eq_add_neg, totalDeg_add, totalDeg_neg, sub_eq_add_neg]

@[simp, grind =]
theorem totalDeg_single (a : A) (k : ℤ) : totalDeg (Finsupp.single a k) = k :=
  Finsupp.sum_single_index rfl

theorem totalDeg_mono : Monotone (totalDeg (A := A)) := fun m n h ↦ by
  classical
  rw [totalDeg_def, totalDeg_def,
    Finsupp.sum_of_support_subset m Finset.subset_union_left _ (fun _ _ ↦ rfl),
    Finsupp.sum_of_support_subset n Finset.subset_union_right _ (fun _ _ ↦ rfl)]
  exact Finset.sum_le_sum fun a _ ↦ h a

/-- Integer-valued total-degree valuation on $\mathbb{F}_2((A))$, returning $0$ on $0$. -/
noncomputable def seriesValInt (φ : (ZMod 2)⟦A →₀ ℤ⟧) : ℤ := by
  classical
  exact if hφ : φ = 0 then 0
    else (φ.isPWO_support.image_of_monotone totalDeg_mono).isWF.min
      ((HahnSeries.support_nonempty_iff.mpr hφ).image totalDeg)

private theorem seriesValInt_mem_of_ne_zero {φ : (ZMod 2)⟦A →₀ ℤ⟧} (hφ : φ ≠ 0) :
    ∃ n, φ.coeff n ≠ 0 ∧ totalDeg n = seriesValInt φ := by
  classical
  unfold seriesValInt; split_ifs with h0
  · exact (hφ h0).elim
  · obtain ⟨n, hn, hdeg⟩ := (φ.isPWO_support.image_of_monotone totalDeg_mono).isWF.min_mem
      ((HahnSeries.support_nonempty_iff.mpr hφ).image totalDeg)
    exact ⟨n, hn, hdeg⟩

private theorem seriesValInt_le_totalDeg {φ : (ZMod 2)⟦A →₀ ℤ⟧} {n : A →₀ ℤ}
    (hn : φ.coeff n ≠ 0) : seriesValInt φ ≤ totalDeg n := by
  classical
  have hφ : φ ≠ 0 := fun h0 ↦ hn (by simp [h0])
  unfold seriesValInt; split_ifs with h0
  · exact (hφ h0).elim
  · exact (φ.isPWO_support.image_of_monotone totalDeg_mono).isWF.min_le
      ((HahnSeries.support_nonempty_iff.mpr hφ).image totalDeg) ⟨n, hn, rfl⟩

/-- The total-degree valuation $\mathrm{val}(\varphi) \in \mathbb{Z} \cup \{\infty\}$ of a series
$\varphi \in \mathbb{F}_2((A))$, equal to $\min\{\sum_{a \in A} n(a) \mid c_n \ne 0\}$ for
$\varphi \ne 0$ and $\top$ for $\varphi = 0$. -/
noncomputable def seriesVal (φ : (ZMod 2)⟦A →₀ ℤ⟧) : WithTop ℤ := by
  classical exact if φ = 0 then ⊤ else (seriesValInt φ : WithTop ℤ)

@[simp, grind =]
theorem seriesVal_zero : seriesVal (0 : (ZMod 2)⟦A →₀ ℤ⟧) = ⊤ := by
  classical unfold seriesVal; exact ite_eq_left rfl

theorem seriesVal_of_ne_zero {φ : (ZMod 2)⟦A →₀ ℤ⟧} (hφ : φ ≠ 0) :
    seriesVal φ = (seriesValInt φ : WithTop ℤ) := by
  classical unfold seriesVal; exact ite_eq_right hφ

@[simp]
theorem seriesVal_eq_top_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} : seriesVal φ = ⊤ ↔ φ = 0 := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  · rw [seriesVal_of_ne_zero hφ]
    exact ⟨fun h ↦ (WithTop.coe_ne_top h).elim, fun h ↦ (hφ h).elim⟩

theorem seriesVal_ne_top_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} : seriesVal φ ≠ ⊤ ↔ φ ≠ 0 :=
  seriesVal_eq_top_iff.not

theorem seriesVal_le_totalDeg_of_coeff_ne_zero {φ : (ZMod 2)⟦A →₀ ℤ⟧} {n : A →₀ ℤ}
    (h : φ.coeff n ≠ 0) : seriesVal φ ≤ (totalDeg n : WithTop ℤ) := by
  have hφ : φ ≠ 0 := fun h0 ↦ h (by simp [h0])
  rw [seriesVal_of_ne_zero hφ, WithTop.coe_le_coe]
  exact seriesValInt_le_totalDeg h

theorem coeff_eq_zero_of_totalDeg_lt_seriesVal {φ : (ZMod 2)⟦A →₀ ℤ⟧} {n : A →₀ ℤ}
    (h : (totalDeg n : WithTop ℤ) < seriesVal φ) : φ.coeff n = 0 :=
  by_contra fun hne ↦ not_le_of_gt h (seriesVal_le_totalDeg_of_coeff_ne_zero hne)

theorem exists_coeff_ne_zero_of_ne_zero {φ : (ZMod 2)⟦A →₀ ℤ⟧} (hφ : φ ≠ 0) :
    ∃ n, φ.coeff n ≠ 0 ∧ (totalDeg n : WithTop ℤ) = seriesVal φ := by
  obtain ⟨n, hn, hdeg⟩ := seriesValInt_mem_of_ne_zero hφ
  exact ⟨n, hn, by rw [seriesVal_of_ne_zero hφ, hdeg]⟩

theorem le_seriesVal_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} {m : ℤ} :
    (m : WithTop ℤ) ≤ seriesVal φ ↔ ∀ n, φ.coeff n ≠ 0 → m ≤ totalDeg n := by
  constructor
  · intro hm n hn
    exact WithTop.coe_le_coe.mp (le_trans hm (seriesVal_le_totalDeg_of_coeff_ne_zero hn))
  · intro hm
    by_cases hφ : φ = 0
    · subst hφ; simp
    · obtain ⟨n, hn, hdeg⟩ := exists_coeff_ne_zero_of_ne_zero hφ
      rw [← hdeg, WithTop.coe_le_coe]; exact hm n hn

theorem seriesVal_eq_coe_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} {m : ℤ} :
    seriesVal φ = (m : WithTop ℤ) ↔
      (∃ n, φ.coeff n ≠ 0 ∧ totalDeg n = m) ∧ ∀ n, φ.coeff n ≠ 0 → m ≤ totalDeg n := by
  constructor
  · intro h
    have hφ : φ ≠ 0 := seriesVal_ne_top_iff.mp (h ▸ WithTop.coe_ne_top)
    obtain ⟨n, hn, hdeg⟩ := exists_coeff_ne_zero_of_ne_zero hφ
    rw [h, WithTop.coe_inj] at hdeg
    exact ⟨⟨n, hn, hdeg⟩, le_seriesVal_iff.mp (le_of_eq h.symm)⟩
  · rintro ⟨⟨n₀, hn₀, hdeg₀⟩, hle⟩
    exact le_antisymm
      (hdeg₀ ▸ seriesVal_le_totalDeg_of_coeff_ne_zero hn₀) (le_seriesVal_iff.mpr hle)

@[simp, grind =]
theorem seriesVal_single {n : A →₀ ℤ} {c : ZMod 2} (hc : c ≠ 0) :
    seriesVal (HahnSeries.single n c) = (totalDeg n : WithTop ℤ) := by
  rw [seriesVal_eq_coe_iff]
  refine ⟨⟨n, by simp [hc], rfl⟩, fun m hm ↦ ?_⟩
  have hmn : m = n := by_contra fun hne ↦ hm (by simp [hne])
  rw [hmn]

@[simp, grind =]
theorem seriesVal_one : seriesVal (1 : (ZMod 2)⟦A →₀ ℤ⟧) = 0 := by
  rw [← HahnSeries.single_zero_one, seriesVal_single one_ne_zero, totalDeg_zero, WithTop.coe_zero]

@[simp, grind =]
theorem seriesVal_invVar (a : A) : seriesVal (invVar a) = 1 := by
  rw [invVar_def, seriesVal_single one_ne_zero, totalDeg_single, WithTop.coe_one]

@[simp, grind =]
theorem seriesVal_formalVar (a : A) : seriesVal (formalVar a) = -1 := by
  rw [formalVar_def, seriesVal_single one_ne_zero, totalDeg_neg, totalDeg_single]; rfl

@[simp, grind =]
theorem seriesVal_neg (φ : (ZMod 2)⟦A →₀ ℤ⟧) : seriesVal (-φ) = seriesVal φ := by
  rw [CharTwo.neg_eq]

theorem min_seriesVal_le_seriesVal_add (φ ψ : (ZMod 2)⟦A →₀ ℤ⟧) :
    min (seriesVal φ) (seriesVal ψ) ≤ seriesVal (φ + ψ) := by
  by_cases hsum : φ + ψ = 0
  · rw [hsum, seriesVal_zero]; exact le_top
  · obtain ⟨n, hn, hdeg⟩ := exists_coeff_ne_zero_of_ne_zero hsum
    rw [← hdeg]; rw [HahnSeries.coeff_add] at hn
    by_cases hφn : φ.coeff n = 0
    · rw [hφn, zero_add] at hn
      exact le_trans (min_le_right _ _) (seriesVal_le_totalDeg_of_coeff_ne_zero hn)
    · exact le_trans (min_le_left _ _) (seriesVal_le_totalDeg_of_coeff_ne_zero hφn)

theorem min_seriesVal_le_seriesVal_sub (φ ψ : (ZMod 2)⟦A →₀ ℤ⟧) :
    min (seriesVal φ) (seriesVal ψ) ≤ seriesVal (φ - ψ) := by
  rw [sub_eq_add_neg, ← seriesVal_neg ψ]; exact min_seriesVal_le_seriesVal_add φ (-ψ)

theorem seriesVal_add_eq_min_of_ne {φ ψ : (ZMod 2)⟦A →₀ ℤ⟧} (hne : seriesVal φ ≠ seriesVal ψ) :
    seriesVal (φ + ψ) = min (seriesVal φ) (seriesVal ψ) := by
  refine le_antisymm ?_ (min_seriesVal_le_seriesVal_add φ ψ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le]; by_contra hnotle
    have h1 := min_seriesVal_le_seriesVal_add (φ + ψ) (-ψ)
    rw [seriesVal_neg, add_neg_cancel_right] at h1
    exact not_lt_of_ge h1 (lt_min (not_le.mp hnotle) hlt)
  · rw [min_eq_right hgt.le, add_comm]; by_contra hnotle
    have h1 := min_seriesVal_le_seriesVal_add (ψ + φ) (-φ)
    rw [seriesVal_neg, add_neg_cancel_right] at h1
    exact not_lt_of_ge h1 (lt_min (not_le.mp hnotle) hgt)

@[simp, grind =]
theorem seriesVal_mul [Finite A] (φ ψ : (ZMod 2)⟦A →₀ ℤ⟧) :
    seriesVal (φ * ψ) = seriesVal φ + seriesVal ψ := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  by_cases hψ : ψ = 0
  · subst hψ; simp
  obtain ⟨n₁, hn₁, hdeg₁⟩ := exists_coeff_ne_zero_of_ne_zero hφ
  obtain ⟨n₂, hn₂, hdeg₂⟩ := exists_coeff_ne_zero_of_ne_zero hψ
  set m₁ : ℤ := totalDeg n₁; set m₂ : ℤ := totalDeg n₂
  rw [← hdeg₁, ← hdeg₂, ← WithTop.coe_add, seriesVal_eq_coe_iff]
  have hle_mul : ∀ k, (φ * ψ).coeff k ≠ 0 → m₁ + m₂ ≤ totalDeg k := fun k hk ↦ by
    obtain ⟨p, hp, q, hq, rfl⟩ := HahnSeries.support_mul_subset hk
    rw [totalDeg_add]
    exact add_le_add (WithTop.coe_le_coe.mp (hdeg₁ ▸ seriesVal_le_totalDeg_of_coeff_ne_zero hp))
      (WithTop.coe_le_coe.mp (hdeg₂ ▸ seriesVal_le_totalDeg_of_coeff_ne_zero hq))
  refine ⟨?_, hle_mul⟩
  classical
  obtain ⟨N₁, hN₁⟩ := exists_coord_lower_bound φ
  obtain ⟨N₂, hN₂⟩ := exists_coord_lower_bound ψ
  let φ₀ : (ZMod 2)⟦A →₀ ℤ⟧ := mkLaurentSeries (fun n ↦ if totalDeg n = m₁ then φ.coeff n else 0)
    ⟨N₁, fun n hn a ↦ by split_ifs at hn; exacts [hN₁ n hn a, (hn rfl).elim]⟩
  let ψ₀ : (ZMod 2)⟦A →₀ ℤ⟧ := mkLaurentSeries (fun n ↦ if totalDeg n = m₂ then ψ.coeff n else 0)
    ⟨N₂, fun n hn a ↦ by split_ifs at hn; exacts [hN₂ n hn a, (hn rfl).elim]⟩
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ hn₁ (by
    simpa [φ₀, m₁] using congrArg (fun f : (ZMod 2)⟦A →₀ ℤ⟧ ↦ f.coeff n₁) h0)
  have hψ₀_ne : ψ₀ ≠ 0 := fun h0 ↦ hn₂ (by
    simpa [ψ₀, m₂] using congrArg (fun f : (ZMod 2)⟦A →₀ ℤ⟧ ↦ f.coeff n₂) h0)
  obtain ⟨k, hk⟩ : ∃ k, (φ₀ * ψ₀).coeff k ≠ 0 := by
    by_contra hall; push Not at hall; exact mul_ne_zero hφ₀_ne hψ₀_ne (HahnSeries.ext (funext hall))
  obtain ⟨p₀, hp₀, q₀, hq₀, hkpq⟩ := HahnSeries.support_mul_subset hk
  have hp₀_deg : totalDeg p₀ = m₁ := by
    change (if totalDeg p₀ = m₁ then φ.coeff p₀ else 0) ≠ 0 at hp₀
    split_ifs at hp₀ with hd; exacts [hd, (hp₀ rfl).elim]
  have hq₀_deg : totalDeg q₀ = m₂ := by
    change (if totalDeg q₀ = m₂ then ψ.coeff q₀ else 0) ≠ 0 at hq₀
    split_ifs at hq₀ with hd; exacts [hd, (hq₀ rfl).elim]
  have hk_deg : totalDeg k = m₁ + m₂ := by rw [← hkpq, totalDeg_add, hp₀_deg, hq₀_deg]
  refine ⟨k, ?_, hk_deg⟩
  let φ₁ : (ZMod 2)⟦A →₀ ℤ⟧ := φ - φ₀; let ψ₁ : (ZMod 2)⟦A →₀ ℤ⟧ := ψ - ψ₀
  have hφ₁ : ∀ p, φ₁.coeff p ≠ 0 → m₁ + 1 ≤ totalDeg p := fun p hp ↦ by
    have hp_ne : φ.coeff p ≠ 0 := fun h0 ↦ hp (by simp [φ₁, φ₀, h0])
    have hge := WithTop.coe_le_coe.mp (hdeg₁ ▸ seriesVal_le_totalDeg_of_coeff_ne_zero hp_ne)
    have hne_deg : totalDeg p ≠ m₁ := fun heq ↦ hp (by simp [φ₁, φ₀, heq])
    omega
  have hψ₁ : ∀ q, ψ₁.coeff q ≠ 0 → m₂ + 1 ≤ totalDeg q := fun q hq ↦ by
    have hq_ne : ψ.coeff q ≠ 0 := fun h0 ↦ hq (by simp [ψ₁, ψ₀, h0])
    have hge := WithTop.coe_le_coe.mp (hdeg₂ ▸ seriesVal_le_totalDeg_of_coeff_ne_zero hq_ne)
    have hne_deg : totalDeg q ≠ m₂ := fun heq ↦ hq (by simp [ψ₁, ψ₀, heq])
    omega
  have hdecomp : φ * ψ = φ₀ * ψ₀ + φ₀ * ψ₁ + φ₁ * ψ := by simp only [φ₁, ψ₁]; ring
  have hc1 : (φ₀ * ψ₁).coeff k = 0 := by_contra fun hc ↦ by
    obtain ⟨p, hp, q, hq, rfl⟩ := HahnSeries.support_mul_subset hc
    have hp_d : totalDeg p = m₁ := by
      change (if totalDeg p = m₁ then φ.coeff p else 0) ≠ 0 at hp
      split_ifs at hp with hd; exacts [hd, (hp rfl).elim]
    have := hψ₁ q hq; rw [totalDeg_add, hp_d] at hk_deg; omega
  have hc2 : (φ₁ * ψ).coeff k = 0 := by_contra fun hc ↦ by
    obtain ⟨p, hp, q, hq, rfl⟩ := HahnSeries.support_mul_subset hc
    have := hφ₁ p hp
    have := WithTop.coe_le_coe.mp (hdeg₂ ▸ seriesVal_le_totalDeg_of_coeff_ne_zero hq)
    rw [totalDeg_add] at hk_deg; omega
  rw [hdecomp, HahnSeries.coeff_add, HahnSeries.coeff_add, hc1, hc2, add_zero, add_zero]; exact hk

@[simp, grind =]
theorem seriesVal_pow [Finite A] (φ : (ZMod 2)⟦A →₀ ℤ⟧) (d : ℕ) :
    seriesVal (φ ^ d) = d • seriesVal φ := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, seriesVal_mul, ih, succ_nsmul]

theorem seriesVal_ringInverse_add_self [Finite A] {φ : (ZMod 2)⟦A →₀ ℤ⟧} (hφ : IsUnit φ) :
    seriesVal (Ring.inverse φ) + seriesVal φ = 0 := by
  rw [← seriesVal_mul, Ring.inverse_mul_cancel φ hφ, seriesVal_one]

theorem seriesVal_ringInverse_of_eq_coe [Finite A] {φ : (ZMod 2)⟦A →₀ ℤ⟧} {m : ℤ}
    (hφ : IsUnit φ) (hm : seriesVal φ = (m : WithTop ℤ)) :
    seriesVal (Ring.inverse φ) = (-m : ℤ) := by
  have hsum := seriesVal_ringInverse_add_self hφ
  have hne : Ring.inverse φ ≠ 0 := by
    rcases hφ with ⟨u, rfl⟩; rw [Ring.inverse_unit]; exact Units.ne_zero u⁻¹
  rw [seriesVal_of_ne_zero hne, hm, ← WithTop.coe_add] at hsum
  have hint := WithTop.coe_inj.mp (hsum.trans WithTop.coe_zero.symm)
  rw [seriesVal_of_ne_zero hne, WithTop.coe_inj]; omega

/-- Every power series in $\mathbb{F}_2[[1/A]]$ has nonnegative total-degree valuation in
$\mathbb{F}_2((A))$. -/
theorem zero_le_seriesVal_ofMvPowerSeries [Finite A] (f : MvPowerSeries A (ZMod 2)) :
    0 ≤ seriesVal (ofMvPowerSeries f) := by
  cases nonempty_fintype A; rw [← WithTop.coe_zero, le_seriesVal_iff]; intro n hn
  rw [totalDeg_eq_univ_sum]
  exact Finset.sum_nonneg fun a _ ↦ (mem_range_ofMvPowerSeries_iff.mp ⟨f, rfl⟩) n hn a

theorem zero_le_seriesVal_of_mem_range_ofMvPowerSeries [Finite A] {φ : (ZMod 2)⟦A →₀ ℤ⟧}
    (hφ : φ ∈ Set.range (ofMvPowerSeries (A := A))) : 0 ≤ seriesVal φ := by
  rcases hφ with ⟨f, rfl⟩; exact zero_le_seriesVal_ofMvPowerSeries f

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

theorem seriesVal_ofMvPowerSeries_eq_zero_iff_constantCoeff_eq_one [Finite A]
    {f : MvPowerSeries A (ZMod 2)} :
    seriesVal (ofMvPowerSeries f) = 0 ↔ MvPowerSeries.constantCoeff f = 1 := by
  cases nonempty_fintype A; constructor
  · intro hval; rw [← WithTop.coe_zero, seriesVal_eq_coe_iff] at hval
    rcases hval.1 with ⟨n, hn, hdeg⟩
    have hnn := (mem_range_ofMvPowerSeries_iff.mp ⟨f, rfl⟩) n hn
    have hn0 : n = 0 := Finsupp.ext fun a ↦ by
      have ha0 := hnn a; have hle := Finset.single_le_sum (fun b _ ↦ hnn b) (Finset.mem_univ a)
      rw [totalDeg_eq_univ_sum] at hdeg; change n a = 0; omega
    subst hn0; rw [coeff_zero_ofMvPowerSeries] at hn
    rcases zmod_two_eq_zero_or_one (MvPowerSeries.constantCoeff f) with h0 | h1
    · exact (hn h0).elim
    · exact h1
  · intro hc
    refine le_antisymm ?_ (zero_le_seriesVal_ofMvPowerSeries f)
    have h0 : (ofMvPowerSeries f).coeff 0 ≠ 0 := by
      rw [coeff_zero_ofMvPowerSeries, hc]; exact one_ne_zero
    simpa using seriesVal_le_totalDeg_of_coeff_ne_zero h0

theorem pos_seriesVal_ofMvPowerSeries_iff_constantCoeff_eq_zero [Finite A]
    {f : MvPowerSeries A (ZMod 2)} :
    (1 : WithTop ℤ) ≤ seriesVal (ofMvPowerSeries f) ↔ MvPowerSeries.constantCoeff f = 0 := by
  cases nonempty_fintype A; constructor
  · intro h1
    have hne : seriesVal (ofMvPowerSeries f) ≠ 0 := fun h0 ↦ by
      rw [h0, ← WithTop.coe_one, ← WithTop.coe_zero, WithTop.coe_le_coe] at h1; omega
    have hc1 := mt seriesVal_ofMvPowerSeries_eq_zero_iff_constantCoeff_eq_one.mpr hne
    rcases zmod_two_eq_zero_or_one (MvPowerSeries.constantCoeff f) with h0 | h1'
    · exact h0
    · exact (hc1 h1').elim
  · intro hc0; rw [← WithTop.coe_one, le_seriesVal_iff]; intro n hn
    have hnn := (mem_range_ofMvPowerSeries_iff.mp ⟨f, rfl⟩) n hn
    have h0 : 0 ≤ totalDeg n := by
      rw [totalDeg_eq_univ_sum]; exact Finset.sum_nonneg fun a _ ↦ hnn a
    have hne0 : totalDeg n ≠ 0 := fun heq ↦ by
      have hn0 : n = 0 := Finsupp.ext fun a ↦ by
        have := hnn a; have := Finset.single_le_sum (fun b _ ↦ hnn b) (Finset.mem_univ a)
        rw [totalDeg_eq_univ_sum] at heq; change n a = 0; omega
      subst hn0; rw [coeff_zero_ofMvPowerSeries, hc0] at hn; exact hn rfl
    omega

/-- A series $\varphi \in \mathrm{range}(\mathrm{ofMvPowerSeries})$ of valuation $0$ is a unit in
$\mathbb{F}_2((A))$ whose inverse also lies in $\mathrm{range}(\mathrm{ofMvPowerSeries})$ with
valuation $0$, and satisfies $\mathrm{val}(1 + \varphi) \ge 1$. -/
theorem isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries [Finite A] {φ : (ZMod 2)⟦A →₀ ℤ⟧}
    (hmem : φ ∈ Set.range (ofMvPowerSeries (A := A))) (hval : seriesVal φ = 0) :
    IsUnit φ ∧ Ring.inverse φ ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse φ) = 0 ∧ (1 : WithTop ℤ) ≤ seriesVal (1 + φ) := by
  rcases hmem with ⟨f, rfl⟩
  have hc1 := seriesVal_ofMvPowerSeries_eq_zero_iff_constantCoeff_eq_one.mp hval
  obtain ⟨hu, hinv⟩ := isUnit_ofMvPowerSeries_of_constantCoeff_eq_one hc1
  refine ⟨hu, ⟨Ring.inverse f, hinv.symm⟩,
    by simpa using seriesVal_ringInverse_of_eq_coe hu (m := 0) (by simpa using hval), ?_⟩
  rw [← map_one (ofMvPowerSeries (A := A)), ← map_add,
    pos_seriesVal_ofMvPowerSeries_iff_constantCoeff_eq_zero, map_add, map_one, hc1]; decide

/-- The non-Archimedean norm $\|\varphi\| = 2^{-\mathrm{val}(\varphi)}$ on $\mathbb{F}_2((A))$
(with $\|0\| = 0$). -/
noncomputable def seriesNorm (φ : (ZMod 2)⟦A →₀ ℤ⟧) : ℝ := by
  classical exact if φ = 0 then 0 else (2 : ℝ) ^ (-seriesValInt φ)

@[simp, grind =]
theorem seriesNorm_zero : seriesNorm (0 : (ZMod 2)⟦A →₀ ℤ⟧) = 0 := by
  classical unfold seriesNorm; exact ite_eq_left rfl

theorem seriesNorm_of_ne_zero {φ : (ZMod 2)⟦A →₀ ℤ⟧} (hφ : φ ≠ 0) :
    seriesNorm φ = (2 : ℝ) ^ (-seriesValInt φ) := by
  classical unfold seriesNorm; exact ite_eq_right hφ

theorem seriesNorm_of_seriesVal_eq_coe {φ : (ZMod 2)⟦A →₀ ℤ⟧} {m : ℤ}
    (hm : seriesVal φ = (m : WithTop ℤ)) : seriesNorm φ = (2 : ℝ) ^ (-m) := by
  have hφ : φ ≠ 0 := seriesVal_ne_top_iff.mp (hm ▸ WithTop.coe_ne_top)
  rw [seriesVal_of_ne_zero hφ, WithTop.coe_inj] at hm; rw [seriesNorm_of_ne_zero hφ, hm]

theorem seriesNorm_nonneg (φ : (ZMod 2)⟦A →₀ ℤ⟧) : 0 ≤ seriesNorm φ := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  · rw [seriesNorm_of_ne_zero hφ]; positivity

@[simp]
theorem seriesNorm_eq_zero_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} : seriesNorm φ = 0 ↔ φ = 0 := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  · rw [seriesNorm_of_ne_zero hφ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-seriesValInt φ) := by positivity
    exact ⟨fun h ↦ (ne_of_gt hpos h).elim, fun h ↦ (hφ h).elim⟩

theorem seriesNorm_pos_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} : 0 < seriesNorm φ ↔ φ ≠ 0 :=
  ⟨fun h h0 ↦ by subst h0; simp at h, fun hφ ↦ by rw [seriesNorm_of_ne_zero hφ]; positivity⟩

@[simp, grind =]
theorem seriesNorm_neg (φ : (ZMod 2)⟦A →₀ ℤ⟧) : seriesNorm (-φ) = seriesNorm φ := by
  rw [CharTwo.neg_eq]

theorem seriesNorm_le_zpow_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} {m : ℤ} :
    seriesNorm φ ≤ (2 : ℝ) ^ (-m) ↔ (m : WithTop ℤ) ≤ seriesVal φ := by
  by_cases hφ : φ = 0
  · subst hφ; simp [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [seriesNorm_of_ne_zero hφ, seriesVal_of_ne_zero hφ,
      zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), WithTop.coe_le_coe]; omega

theorem seriesNorm_lt_zpow_iff {φ : (ZMod 2)⟦A →₀ ℤ⟧} {m : ℤ} :
    seriesNorm φ < (2 : ℝ) ^ (-m) ↔ (m + 1 : ℤ) ≤ seriesVal φ := by
  by_cases hφ : φ = 0
  · subst hφ; simp [zpow_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [seriesNorm_of_ne_zero hφ, seriesVal_of_ne_zero hφ,
      zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), WithTop.coe_le_coe]; omega

theorem seriesNorm_add_le_max (φ ψ : (ZMod 2)⟦A →₀ ℤ⟧) :
    seriesNorm (φ + ψ) ≤ max (seriesNorm φ) (seriesNorm ψ) := by
  by_cases hφ : φ = 0
  · subst hφ; simp [seriesNorm_nonneg]
  by_cases hψ : ψ = 0
  · subst hψ; simp [seriesNorm_nonneg]
  by_cases hsum : φ + ψ = 0
  · rw [hsum, seriesNorm_zero]; exact le_trans (seriesNorm_nonneg φ) (le_max_left _ _)
  have hval := min_seriesVal_le_seriesVal_add φ ψ
  rw [seriesVal_of_ne_zero hφ, seriesVal_of_ne_zero hψ, seriesVal_of_ne_zero hsum] at hval
  rw [seriesNorm_of_ne_zero hφ, seriesNorm_of_ne_zero hψ, seriesNorm_of_ne_zero hsum]
  rcases le_total (seriesValInt φ) (seriesValInt ψ) with hle | hle
  · rw [min_eq_left (WithTop.coe_le_coe.mpr hle), WithTop.coe_le_coe] at hval
    exact le_trans ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))
      (le_max_left _ _)
  · rw [min_eq_right (WithTop.coe_le_coe.mpr hle), WithTop.coe_le_coe] at hval
    exact le_trans ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))
      (le_max_right _ _)

@[simp, grind =]
theorem seriesNorm_mul [Finite A] (φ ψ : (ZMod 2)⟦A →₀ ℤ⟧) :
    seriesNorm (φ * ψ) = seriesNorm φ * seriesNorm ψ := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  by_cases hψ : ψ = 0
  · subst hψ; simp
  have hmul : φ * ψ ≠ 0 := mul_ne_zero hφ hψ
  have hval := seriesVal_mul φ ψ
  rw [seriesVal_of_ne_zero hmul, seriesVal_of_ne_zero hφ, seriesVal_of_ne_zero hψ,
    ← WithTop.coe_add, WithTop.coe_inj] at hval
  rw [seriesNorm_of_ne_zero hmul, seriesNorm_of_ne_zero hφ, seriesNorm_of_ne_zero hψ, hval,
    neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Ultrametric `MetricSpace` structure on $\mathbb{F}_2((A))$ induced by `seriesNorm`. -/
noncomputable scoped instance instMetricSpaceMvLaurent : MetricSpace ((ZMod 2)⟦A →₀ ℤ⟧) where
  dist φ ψ := seriesNorm (φ - ψ)
  dist_self φ := by simp
  dist_comm φ ψ := by rw [← seriesNorm_neg, neg_sub]
  dist_triangle φ ψ χ := by
    have hmax : seriesNorm (φ - χ) ≤ max (seriesNorm (φ - ψ)) (seriesNorm (ψ - χ)) := by
      simpa only [sub_add_sub_cancel] using seriesNorm_add_le_max (φ - ψ) (ψ - χ)
    have h1 := seriesNorm_nonneg (φ - ψ); have h2 := seriesNorm_nonneg (ψ - χ)
    rcases max_cases (seriesNorm (φ - ψ)) (seriesNorm (ψ - χ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  eq_of_dist_eq_zero h := sub_eq_zero.mp (seriesNorm_eq_zero_iff.mp h)

theorem dist_mvLaurent_def (φ ψ : (ZMod 2)⟦A →₀ ℤ⟧) : dist φ ψ = seriesNorm (φ - ψ) := by rfl

/-- The metric on $\mathbb{F}_2((A))$ satisfies the strong ultrametric triangle inequality. -/
scoped instance instIsUltrametricDistMvLaurent : IsUltrametricDist ((ZMod 2)⟦A →₀ ℤ⟧) where
  dist_triangle_max φ ψ χ := by
    simpa only [dist_mvLaurent_def, sub_add_sub_cancel] using
      seriesNorm_add_le_max (φ - ψ) (ψ - χ)

/-- A sequence $F_k$ in $\mathbb{F}_2((A))$ converges to $L$ if and only if
$\mathrm{val}(F_k - L) \to \infty$. -/
theorem tendsto_iff_seriesVal_sub_tendsto_top {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧}
    {L : (ZMod 2)⟦A →₀ ℤ⟧} :
    Filter.Tendsto F Filter.atTop (nhds L) ↔
      ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, (M : WithTop ℤ) ≤ seriesVal (F k - L) := by
  rw [Metric.tendsto_atTop]; constructor
  · intro h M
    obtain ⟨N, hN⟩ := h ((2 : ℝ) ^ (-(M - 1))) (by positivity)
    exact ⟨N, fun k hk ↦ by simpa using seriesNorm_lt_zpow_iff.mp (hN k hk)⟩
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun j hj ↦ lt_of_le_of_lt (seriesNorm_le_zpow_iff.mpr (hN j hj)) ?_⟩
    simpa [zpow_neg, zpow_natCast, inv_pow] using hk

/-- Over a finite alphabet $A$, the ring $\mathbb{F}_2((A))$ equipped with `seriesNorm` is a
topological ring. -/
scoped instance instIsTopologicalRingMvLaurent [Finite A] :
    IsTopologicalRing ((ZMod 2)⟦A →₀ ℤ⟧) where
  continuous_add := by
    rw [Metric.continuous_iff]; intro p ε hε; refine ⟨ε, hε, fun q hq ↦ ?_⟩
    rw [Prod.dist_eq] at hq
    have hsub : q.1 + q.2 - (p.1 + p.2) = (q.1 - p.1) + (q.2 - p.2) := by ring
    rw [dist_mvLaurent_def, hsub]
    exact lt_of_le_of_lt (seriesNorm_add_le_max _ _)
      (max_lt (lt_of_le_of_lt (le_max_left _ _) hq) (lt_of_le_of_lt (le_max_right _ _) hq))
  continuous_mul := by
    rw [Metric.continuous_iff]; intro p ε hε
    let B : ℝ := max 1 (max (seriesNorm p.1) (seriesNorm p.2))
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ : ℝ := min 1 (ε / (2 * B))
    refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun q hq ↦ ?_⟩
    rw [Prod.dist_eq] at hq
    have h1 : seriesNorm (q.1 - p.1) < δ := lt_of_le_of_lt (le_max_left _ _) hq
    have h2 : seriesNorm (q.2 - p.2) < δ := lt_of_le_of_lt (le_max_right _ _) hq
    have hdecomp : q.1 * q.2 - p.1 * p.2 =
        (q.1 - p.1) * (q.2 - p.2) + (q.1 - p.1) * p.2 + p.1 * (q.2 - p.2) := by ring
    have ht1 : seriesNorm ((q.1 - p.1) * (q.2 - p.2)) < ε / 2 := by
      rw [seriesNorm_mul]
      have h1_le1 : seriesNorm (q.1 - p.1) ≤ 1 := le_trans h1.le (min_le_left _ _)
      have h2_bound : seriesNorm (q.2 - p.2) < ε / (2 * B) :=
        lt_of_lt_of_le h2 (min_le_right _ _)
      have hB1 : 1 ≤ B := le_max_left _ _
      have := div_le_div_of_nonneg_left hε.le (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * B)
      nlinarith [seriesNorm_nonneg (q.2 - p.2)]
    have ht2 : seriesNorm ((q.1 - p.1) * p.2) < ε / 2 := by
      rw [seriesNorm_mul]
      have h1_bound : seriesNorm (q.1 - p.1) < ε / (2 * B) :=
        lt_of_lt_of_le h1 (min_le_right _ _)
      have hp2 : seriesNorm p.2 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      have := mul_le_mul_of_nonneg_left hp2 (seriesNorm_nonneg (q.1 - p.1))
      have := mul_lt_mul_of_pos_right h1_bound hB_pos
      have : (ε / (2 * B)) * B = ε / 2 := by field_simp
      linarith
    have ht3 : seriesNorm (p.1 * (q.2 - p.2)) < ε / 2 := by
      rw [seriesNorm_mul]
      have h2_bound : seriesNorm (q.2 - p.2) < ε / (2 * B) :=
        lt_of_lt_of_le h2 (min_le_right _ _)
      have hp1 : seriesNorm p.1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      have := mul_le_mul_of_nonneg_right hp1 (seriesNorm_nonneg (q.2 - p.2))
      have := mul_lt_mul_of_pos_left h2_bound hB_pos
      have : B * (ε / (2 * B)) = ε / 2 := by field_simp
      linarith
    have hmax_all : seriesNorm (q.1 * q.2 - p.1 * p.2) < ε / 2 := by
      rw [hdecomp]
      exact lt_of_le_of_lt (seriesNorm_add_le_max _ _)
        (max_lt (lt_of_le_of_lt (seriesNorm_add_le_max _ _) (max_lt ht1 ht2)) ht3)
    linarith [dist_mvLaurent_def (q.1 * q.2) (p.1 * p.2)]
  continuous_neg := by
    have hneg : (fun x : (ZMod 2)⟦A →₀ ℤ⟧ ↦ -x) = id := funext CharTwo.neg_eq
    rw [hneg]; exact continuous_id

/-- Uniform lower-bound Cauchy completeness: if $F : \mathbb{N} \to \mathbb{F}_2((A))$ has a
uniform coordinate lower bound $B \in \mathbb{Z}$ across all terms and
$\mathrm{val}(F_{k+1} - F_k) \to \infty$, then $(F_k)$ converges to a limit
$L \in \mathbb{F}_2((A))$ sharing the same coordinate lower bound $B$. -/
theorem exists_tendsto_of_bddBelow_of_seriesVal_sub_succ [Finite A]
    {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧} {B : ℤ}
    (hB : ∀ k n, (F k).coeff n ≠ 0 → ∀ a, B ≤ n a)
    (hcauchy : ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, (M : WithTop ℤ) ≤ seriesVal (F (k + 1) - F k)) :
    ∃ L : (ZMod 2)⟦A →₀ ℤ⟧, Filter.Tendsto F Filter.atTop (nhds L) ∧
      ∀ n, L.coeff n ≠ 0 → ∀ a, B ≤ n a := by
  classical
  choose idx hidx using fun M : ℤ ↦ hcauchy M
  have hstab : ∀ (M : ℤ) {j k : ℕ}, idx M ≤ j → j ≤ k → {n : A →₀ ℤ} →
      totalDeg n < M → (F k).coeff n = (F j).coeff n := by
    intro M j k hMj hjk
    induction k, hjk using Nat.le_induction with
    | base => intro n _; rfl
    | succ k hjk ih =>
      intro n hn
      have hstep : (F (k + 1) - F k).coeff n = 0 :=
        coeff_eq_zero_of_totalDeg_lt_seriesVal
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hn) (hidx M k (le_trans hMj hjk)))
      rw [HahnSeries.coeff_sub, sub_eq_zero] at hstep
      exact hstep.trans (ih hn)
  let c : (A →₀ ℤ) → ZMod 2 := fun n ↦ (F (idx (totalDeg n + 1))).coeff n
  have hc_bdd : ∀ n, c n ≠ 0 → ∀ a, B ≤ n a := fun n hn a ↦ hB _ n hn a
  let L : (ZMod 2)⟦A →₀ ℤ⟧ := mkLaurentSeries c ⟨B, hc_bdd⟩
  refine ⟨L, ?_, hc_bdd⟩; rw [tendsto_iff_seriesVal_sub_tendsto_top]; intro M
  refine ⟨idx M, fun k hk ↦ le_seriesVal_iff.mpr fun n hn ↦ by_contra fun hlt ↦ ?_⟩
  let K : ℕ := max k (idx (totalDeg n + 1))
  have h1 : (F K).coeff n = (F k).coeff n := hstab M hk (le_max_left _ _) (not_le.mp hlt)
  have h2 : (F K).coeff n = L.coeff n :=
    hstab (totalDeg n + 1) le_rfl (le_max_right _ _) (by omega)
  rw [HahnSeries.coeff_sub, ← h1, h2, sub_self] at hn; exact hn rfl

/-- Cauchy completeness on the multivariate power-series subring
$\mathrm{range}(\mathrm{ofMvPowerSeries})$: if every $F_k$ lies in
$\mathrm{range}(\mathrm{ofMvPowerSeries})$ and $\mathrm{val}(F_{k+1} - F_k) \to \infty$, then
$(F_k)$ converges to a limit $L \in \mathrm{range}(\mathrm{ofMvPowerSeries})$. -/
theorem exists_tendsto_mem_range_ofMvPowerSeries [Finite A] {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧}
    (hmem : ∀ k, F k ∈ Set.range (ofMvPowerSeries (A := A)))
    (hcauchy : ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, (M : WithTop ℤ) ≤ seriesVal (F (k + 1) - F k)) :
    ∃ L ∈ Set.range (ofMvPowerSeries (A := A)), Filter.Tendsto F Filter.atTop (nhds L) := by
  obtain ⟨L, hL, hB⟩ := exists_tendsto_of_bddBelow_of_seriesVal_sub_succ (B := 0)
    (fun k ↦ mem_range_ofMvPowerSeries_iff.mp (hmem k)) hcauchy
  exact ⟨L, mem_range_ofMvPowerSeries_iff.mpr hB, hL⟩

/-- The set $\{ \varphi \in \mathbb{F}_2((A)) \mid \forall n,\, \varphi.\mathrm{coeff}\, n \ne 0
\to \forall a,\, B \le n(a) \}$ is closed in $\mathbb{F}_2((A))$ for every $B \in \mathbb{Z}$. -/
theorem bddBelow_of_tendsto {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧} {L : (ZMod 2)⟦A →₀ ℤ⟧} {B : ℤ}
    (hF : ∀ k n, (F k).coeff n ≠ 0 → ∀ a, B ≤ n a)
    (hlim : Filter.Tendsto F Filter.atTop (nhds L)) :
    ∀ n, L.coeff n ≠ 0 → ∀ a, B ≤ n a := by
  intro n hn a
  obtain ⟨N, hN⟩ := (tendsto_iff_seriesVal_sub_tendsto_top.mp hlim) (totalDeg n + 1)
  have hzero : (F N - L).coeff n = 0 :=
    coeff_eq_zero_of_totalDeg_lt_seriesVal
      (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (hN N le_rfl))
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hzero
  exact hF N n (hzero.symm ▸ hn) a

theorem mem_range_ofMvPowerSeries_of_tendsto [Finite A] {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧}
    {L : (ZMod 2)⟦A →₀ ℤ⟧}
    (hF : ∀ k, F k ∈ Set.range (ofMvPowerSeries (A := A)))
    (hlim : Filter.Tendsto F Filter.atTop (nhds L)) :
    L ∈ Set.range (ofMvPowerSeries (A := A)) :=
  mem_range_ofMvPowerSeries_iff.mpr <|
    bddBelow_of_tendsto (fun k ↦ mem_range_ofMvPowerSeries_iff.mp (hF k)) hlim

/-- If $F_k \to L \ne 0$, then eventually $\mathrm{val}(F_k) = \mathrm{val}(L)$. -/
theorem eventually_seriesVal_eq_of_tendsto {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧} {L : (ZMod 2)⟦A →₀ ℤ⟧}
    (hL : L ≠ 0) (hlim : Filter.Tendsto F Filter.atTop (nhds L)) :
    ∀ᶠ k in Filter.atTop, seriesVal (F k) = seriesVal L := by
  obtain ⟨n₀, _, hdeg⟩ := exists_coeff_ne_zero_of_ne_zero hL
  obtain ⟨N, hN⟩ := (tendsto_iff_seriesVal_sub_tendsto_top.mp hlim) (totalDeg n₀ + 1)
  rw [Filter.eventually_atTop]; refine ⟨N, fun k hk ↦ ?_⟩
  have hgt : seriesVal L < seriesVal (F k - L) :=
    hdeg ▸ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (hN k hk)
  have hadd : F k = L + (F k - L) := by ring
  rw [hadd, seriesVal_add_eq_min_of_ne (ne_of_lt hgt), min_eq_left hgt.le]

/-- Non-Archimedean summability criterion under a uniform coordinate lower bound: if all terms
$g_k$ have support coordinates $\ge B$ and $\mathrm{val}(g_k) \to \infty$, then $\sum_k g_k$ is
summable and its sum has support coordinates $\ge B$. -/
theorem summable_of_bddBelow_of_seriesVal_tendsto_top [Finite A] {g : ℕ → (ZMod 2)⟦A →₀ ℤ⟧}
    {B : ℤ} (hB : ∀ k n, (g k).coeff n ≠ 0 → ∀ a, B ≤ n a)
    (hval : ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, (M : WithTop ℤ) ≤ seriesVal (g k)) :
    Summable g ∧ ∀ n, (∑' k, g k).coeff n ≠ 0 → ∀ a, B ≤ n a := by
  classical
  let S : ℕ → (ZMod 2)⟦A →₀ ℤ⟧ := fun m ↦ ∑ k ∈ Finset.range m, g k
  have hSB : ∀ m n, (S m).coeff n ≠ 0 → ∀ a, B ≤ n a := fun m ↦ by
    induction m with
    | zero => intro n hn; simp [S] at hn
    | succ m ih =>
      intro n hn a; simp only [S, Finset.sum_range_succ, HahnSeries.coeff_add] at hn
      by_cases h1 : (∑ k ∈ Finset.range m, g k).coeff n = 0
      · rw [h1, zero_add] at hn; exact hB m n hn a
      · exact ih n h1 a
  have hcauchy : ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, (M : WithTop ℤ) ≤ seriesVal (S (k + 1) - S k) := by
    intro M; obtain ⟨N, hN⟩ := hval M
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdiff : S (k + 1) - S k = g k := by simp [S, Finset.sum_range_succ]
    rw [hdiff]; exact hN k hk
  obtain ⟨L, hL, hLB⟩ := exists_tendsto_of_bddBelow_of_seriesVal_sub_succ hSB hcauchy
  have hfinset_val : ∀ (M : ℤ) (t : Finset ℕ),
      (∀ k ∈ t, (M : WithTop ℤ) ≤ seriesVal (g k)) →
      (M : WithTop ℤ) ≤ seriesVal (∑ k ∈ t, g k) := fun M t ↦ by
    induction t using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro ht; rw [Finset.sum_insert ha]
      exact le_trans (le_min (ht a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk)))
        (min_seriesVal_le_seriesVal_add _ _)
  have hhas : HasSum g L := by
    change Filter.Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, g k) Filter.atTop (nhds L)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    have hm' : (2 : ℝ) ^ (-(m : ℤ)) < ε := by simpa [zpow_neg, zpow_natCast, inv_pow] using hm
    obtain ⟨N₁, hN₁⟩ := hval m
    obtain ⟨N₂, hN₂⟩ := (tendsto_iff_seriesVal_sub_tendsto_top.mp hL) m
    let N := max N₁ N₂
    refine ⟨Finset.range N, fun s hs ↦ lt_of_le_of_lt ?_ hm'⟩
    rw [dist_mvLaurent_def, seriesNorm_le_zpow_iff]
    have hsplit : (∑ k ∈ s, g k) - L = (∑ k ∈ s \ Finset.range N, g k) + (S N - L) := by
      have hunion := Finset.sum_sdiff hs (f := g)
      dsimp only [S]; rw [← hunion]; ring
    rw [hsplit]
    refine le_trans (le_min (hfinset_val m _ fun k hk ↦ ?_) (hN₂ N (le_max_right _ _)))
      (min_seriesVal_le_seriesVal_add _ _)
    rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
    exact hN₁ k (le_trans (le_max_left _ _) hk.2)
  rw [hhas.tsum_eq]; exact ⟨hhas.summable, hLB⟩

/-- Summability criterion on $\mathrm{range}(\mathrm{ofMvPowerSeries})$: if every $g_k$ belongs to
$\mathrm{range}(\mathrm{ofMvPowerSeries})$ and $\mathrm{val}(g_k) \to \infty$, then $\sum_k g_k$
is summable and its sum belongs to $\mathrm{range}(\mathrm{ofMvPowerSeries})$. -/
theorem summable_and_tsum_mem_range_ofMvPowerSeries [Finite A] {g : ℕ → (ZMod 2)⟦A →₀ ℤ⟧}
    (hg : ∀ k, g k ∈ Set.range (ofMvPowerSeries (A := A)))
    (hval : ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, (M : WithTop ℤ) ≤ seriesVal (g k)) :
    Summable g ∧ (∑' k, g k) ∈ Set.range (ofMvPowerSeries (A := A)) := by
  obtain ⟨hsum, hB⟩ := summable_of_bddBelow_of_seriesVal_tendsto_top (B := 0)
    (fun k ↦ mem_range_ofMvPowerSeries_iff.mp (hg k)) hval
  exact ⟨hsum, mem_range_ofMvPowerSeries_iff.mpr hB⟩

/-- In characteristic $2$, the $2^m$-th power Frobenius endomorphism commutes with convergent
infinite sums in $\mathbb{F}_2((A))$. -/
theorem tsum_pow_two_pow [Finite A] {g : ℕ → (ZMod 2)⟦A →₀ ℤ⟧} (hg : Summable g) (m : ℕ) :
    Summable (fun k ↦ (g k) ^ (2 ^ m)) ∧
      (∑' k, g k) ^ (2 ^ m) = ∑' k, (g k) ^ (2 ^ m) := by
  let Φ : (ZMod 2)⟦A →₀ ℤ⟧ →+* (ZMod 2)⟦A →₀ ℤ⟧ := iterateFrobenius ((ZMod 2)⟦A →₀ ℤ⟧) 2 m
  have hhas : HasSum (fun k ↦ Φ (g k)) (Φ (∑' k, g k)) :=
    hg.hasSum.map Φ.toAddMonoidHom (continuous_pow (2 ^ m))
  exact ⟨hhas.summable, hhas.tsum_eq.symm⟩

/-- Exact valuation of the difference of two unit inverses in $\mathbb{F}_2((A))$. -/
theorem seriesVal_ringInverse_sub_ringInverse [Finite A] {φ ψ : (ZMod 2)⟦A →₀ ℤ⟧}
    (hφ : IsUnit φ) (hψ : IsUnit ψ) :
    seriesVal (Ring.inverse φ - Ring.inverse ψ) =
      seriesVal (φ - ψ) + seriesVal (Ring.inverse φ) + seriesVal (Ring.inverse ψ) := by
  have hdiff : Ring.inverse φ - Ring.inverse ψ =
      (ψ - φ) * Ring.inverse φ * Ring.inverse ψ := by
    calc
      Ring.inverse φ - Ring.inverse ψ
          = Ring.inverse φ * (ψ * Ring.inverse ψ) - (φ * Ring.inverse φ) * Ring.inverse ψ := by
            rw [Ring.mul_inverse_cancel ψ hψ, Ring.mul_inverse_cancel φ hφ, mul_one, one_mul]
      _ = (ψ - φ) * Ring.inverse φ * Ring.inverse ψ := by ring
  have hneg : ψ - φ = -(φ - ψ) := by ring
  rw [hdiff, seriesVal_mul, seriesVal_mul, hneg, seriesVal_neg]

/-- Continuity of `Ring.inverse` along sequences of units converging to a unit in
$\mathbb{F}_2((A))$. -/
theorem tendsto_ringInverse_of_isUnit [Finite A] {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧}
    {L : (ZMod 2)⟦A →₀ ℤ⟧}
    (hL : IsUnit L) (hF : ∀ᶠ k in Filter.atTop, IsUnit (F k))
    (hlim : Filter.Tendsto F Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k ↦ Ring.inverse (F k)) Filter.atTop (nhds (Ring.inverse L)) := by
  obtain ⟨n₀, _, hdegL⟩ := exists_coeff_ne_zero_of_ne_zero hL.ne_zero
  set mL : ℤ := totalDeg n₀
  have hmL : seriesVal L = (mL : WithTop ℤ) := hdegL.symm
  have hev_val := eventually_seriesVal_eq_of_tendsto hL.ne_zero hlim
  rw [Filter.eventually_atTop] at hF hev_val
  rcases hF with ⟨N₁, hN₁⟩; rcases hev_val with ⟨N₂, hN₂⟩
  rw [tendsto_iff_seriesVal_sub_tendsto_top] at hlim ⊢; intro M
  obtain ⟨N₃, hN₃⟩ := hlim (M + 2 * mL)
  refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
  have hk₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk₂ : N₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk₃ : N₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have huF : IsUnit (F k) := hN₁ k hk₁
  have hvF := seriesVal_ringInverse_of_eq_coe huF ((hN₂ k hk₂).trans hmL)
  have hvL := seriesVal_ringInverse_of_eq_coe hL hmL
  rw [seriesVal_ringInverse_sub_ringInverse huF hL, hvF, hvL]
  calc
    (M : WithTop ℤ) = ((M + 2 * mL : ℤ) : WithTop ℤ) + (-mL : ℤ) + (-mL : ℤ) := by
      rw [← WithTop.coe_add, ← WithTop.coe_add]; congr 1; omega
    _ ≤ seriesVal (F k - L) + (-mL : ℤ) + (-mL : ℤ) := by gcongr; exact hN₃ k hk₃

/-- Continuity of `Ring.inverse` along sequences in $\mathrm{range}(\mathrm{ofMvPowerSeries})$
converging to an element of $\mathrm{range}(\mathrm{ofMvPowerSeries})$ of valuation $0$. -/
theorem tendsto_ringInverse_of_mem_range_ofMvPowerSeries [Finite A] {F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧}
    {L : (ZMod 2)⟦A →₀ ℤ⟧}
    (hF : ∀ᶠ k in Filter.atTop, F k ∈ Set.range (ofMvPowerSeries (A := A)))
    (hL_mem : L ∈ Set.range (ofMvPowerSeries (A := A))) (hL_val : seriesVal L = 0)
    (hlim : Filter.Tendsto F Filter.atTop (nhds L)) :
    IsUnit L ∧
      Filter.Tendsto (fun k ↦ Ring.inverse (F k)) Filter.atTop (nhds (Ring.inverse L)) := by
  have huL := (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hL_mem hL_val).1
  refine ⟨huL, tendsto_ringInverse_of_isUnit huL ?_ hlim⟩
  filter_upwards [hF, eventually_seriesVal_eq_of_tendsto huL.ne_zero hlim] with k hk_mem hk_val
  exact (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hk_mem (hk_val.trans hL_val)).1

end ValuationAndMetric

end Papers.arxiv_2301_09958
