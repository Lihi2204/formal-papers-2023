module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard F. Bartels, "Generalized Loewy
   length of Cohen-Macaulay local and graded rings", arXiv:2308.14932v3,
   https://arxiv.org/abs/2308.14932, DOI: https://doi.org/10.1016/j.jalgebra.2024.05.003.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import Papers.arxiv_2308_14932.DimensionOneBounds
public import TauCeti.RingTheory.Ideal.Order
public import TauCeti.RingTheory.MvPowerSeries.Order

import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
import PaperLib.RingTheory.RegularLocalRing.Hypersurface
import PaperLib.RingTheory.RegularLocalRing.Syzygy
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.LocalRing.ProjectiveDimension
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Bivariate Power-Series Hypersurfaces, Tangent Cones, and Ding's Index Formula

Formalizes the bivariate formal power-series hypersurface infrastructure and Ding's index formula
from Sections 1 and 3 of Richard F. Bartels, *Generalized Loewy length of Cohen-Macaulay local and
graded rings* (`arXiv:2308.14932v3`), under standard Lean axioms on canonical carriers:

1. `maximalOrder`, `exists_fin2_monomial_mul_decomp`, `maximalOrder_mvPowerSeries_fin2_eq_iff`.
2. `isLocalRing_hypersurface`, `ringKrullDim_hypersurface_eq_one`,
   `isIwanagaGorenstein_hypersurface`, `isCohenMacaulay_hypersurface`.
3. `hypersurfaceAssociatedGradedEquiv`, `isRegular_associatedGraded_of_isHomogeneous_isRegular`,
   `finrank_gradedPiece_hypersurface_of_lt`, `finrank_gradedPiece_hypersurface_eq`,
   `not_isPrincipal_maximalIdeal_pow_hypersurface`.
4. `hasFiniteAuslanderIndex_hypersurface`, `auslanderIndex_hypersurface_eq` (Ding [5, Thm 3.3]).

## Source correspondence

- Section 1 (`main.tex`, line 130) and Section 3 (lines 161,
  189–243).
-/

public section

namespace Papers.arxiv_2308_14932

open CategoryTheory Abelian IsLocalRing Pointwise
open scoped DirectSum TensorProduct

universe u

/-! ### 1. Local Maximal-Ideal Order and Bivariate Power-Series Order -/

section MaximalOrder

/-- The local maximal-ideal order $\mathrm{ord}_R(z) \in \mathbb{N}$ of `z` in `(R, 𝔪)`. -/
@[expose] noncomputable def maximalOrder (R : Type*) [CommRing R] [IsLocalRing R] (z : R) : ℕ :=
  (Ideal.span {z}).localOrder.toNat

/-- Definitional unfolding of `maximalOrder`. -/
theorem maximalOrder_def (R : Type*) [CommRing R] [IsLocalRing R] (z : R) :
    maximalOrder R z = (Ideal.span {z}).localOrder.toNat := rfl

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Threshold characterization of `(Ideal.span {z}).localOrder` in `ℕ∞`. -/
theorem natCast_le_localOrder_span_singleton_iff (z : R) (n : ℕ) :
    (n : ℕ∞) ≤ (Ideal.span {z}).localOrder ↔ z ∈ maximalIdeal R ^ n := by
  rw [Ideal.natCast_le_localOrder_iff, Ideal.span_singleton_le_iff_mem]

/-- Exact finite-value characterization of `(Ideal.span {z}).localOrder`. -/
theorem localOrder_span_singleton_eq_natCast_iff {z : R} {r : ℕ} :
    (Ideal.span {z}).localOrder = (r : ℕ∞) ↔
      z ∈ maximalIdeal R ^ r ∧ z ∉ maximalIdeal R ^ (r + 1) := by
  rw [← natCast_le_localOrder_span_singleton_iff, ← natCast_le_localOrder_span_singleton_iff]
  cases (Ideal.span {z}).localOrder with
  | top => simp
  | coe _ => simp only [Nat.cast_inj, Nat.cast_le]; omega

/-- If `z ∈ maximalIdeal R ^ r` and `z ∉ maximalIdeal R ^ (r + 1)`, then `maximalOrder R z = r`. -/
theorem maximalOrder_eq_of_mem_notMem {z : R} {r : ℕ}
    (hmem : z ∈ maximalIdeal R ^ r) (hnot : z ∉ maximalIdeal R ^ (r + 1)) :
    maximalOrder R z = r := by
  rw [maximalOrder_def, localOrder_span_singleton_eq_natCast_iff.mpr ⟨hmem, hnot⟩,
    ENat.toNat_natCast]

/-- For `1 ≤ r`, `maximalOrder R z = r` holds iff `z ∈ 𝔪 ^ r` and `z ∉ 𝔪 ^ (r + 1)`. -/
theorem maximalOrder_eq_iff_of_one_le {z : R} {r : ℕ} (hr : 1 ≤ r) :
    maximalOrder R z = r ↔ z ∈ maximalIdeal R ^ r ∧ z ∉ maximalIdeal R ^ (r + 1) := by
  rw [← localOrder_span_singleton_eq_natCast_iff, maximalOrder_def]
  cases (Ideal.span {z}).localOrder with
  | top => simp only [ENat.toNat_top, ENat.top_ne_natCast, iff_false]; omega
  | coe _ => simp

/-- If `1 ≤ r` and `maximalOrder R z = r`, then `z ∈ maximalIdeal R` and `z ≠ 0`. -/
theorem mem_maximalIdeal_and_ne_zero_of_maximalOrder_eq {z : R} {r : ℕ} (hr : 1 ≤ r)
    (hz : maximalOrder R z = r) : z ∈ maximalIdeal R ∧ z ≠ 0 := by
  obtain ⟨hmem, hnot⟩ := (maximalOrder_eq_iff_of_one_le hr).mp hz
  exact ⟨Ideal.pow_le_self (by omega) hmem, fun h0 ↦ hnot (h0 ▸ zero_mem _)⟩

/-- Over a Noetherian local ring `R`, any nonzero `z : R` satisfies
`z ∈ maximalIdeal R ^ maximalOrder R z` and `z ∉ maximalIdeal R ^ (maximalOrder R z + 1)`. -/
theorem mem_pow_and_notMem_pow_succ_maximalOrder [IsNoetherianRing R] {z : R} (hz : z ≠ 0) :
    z ∈ maximalIdeal R ^ maximalOrder R z ∧ z ∉ maximalIdeal R ^ (maximalOrder R z + 1) := by
  have hne_top : (Ideal.span {z}).localOrder ≠ ⊤ :=
    (Ideal.localOrder_eq_top_iff_eq_bot _).not.mpr (Ideal.span_singleton_eq_bot.not.mpr hz)
  rw [← localOrder_span_singleton_eq_natCast_iff, maximalOrder_def, ENat.natCast_toNat hne_top]

/-- Over a Noetherian local ring `R`, `z ∈ maximalIdeal R` and `z ≠ 0` imply
`1 ≤ maximalOrder R z`. -/
theorem one_le_maximalOrder_of_mem_of_ne_zero [IsNoetherianRing R] {z : R}
    (hmem : z ∈ maximalIdeal R) (hz : z ≠ 0) : 1 ≤ maximalOrder R z := by
  obtain ⟨_, hnot⟩ := mem_pow_and_notMem_pow_succ_maximalOrder hz
  by_contra hlt; exact hnot (by simpa [show maximalOrder R z = 0 by omega] using hmem)

end MaximalOrder

section BivariatePowerSeriesOrder

private noncomputable def fin2MonomialExp (n : ℕ) (i : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - i.1) + Finsupp.single 1 i.1

private lemma degree_fin2_eq_add (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma fin2MonomialExp_le_iff (n : ℕ) (i : Fin (n + 1)) (d : Fin 2 →₀ ℕ) :
    fin2MonomialExp n i ≤ d ↔ n - i.1 ≤ d 0 ∧ i.1 ≤ d 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]; simp [fin2MonomialExp]

/-- Explicit homogeneous monomial decomposition `f = ∑ i, X_0 ^ (n - i) * X_1 ^ i * g_i` for a
bivariate formal power series `f` of order at least `n`. -/
theorem exists_fin2_monomial_mul_decomp {A : Type*} [CommRing A] {n : ℕ}
    {f : MvPowerSeries (Fin 2) A} (hf : (n : ℕ∞) ≤ f.order) :
    ∃ g : Fin (n + 1) → MvPowerSeries (Fin 2) A,
      f = ∑ i : Fin (n + 1),
        (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) ^ (n - i.1) * MvPowerSeries.X 1 ^ i.1 * g i ∧
      ∀ (m : ℕ), ((n + m : ℕ) : ℕ∞) ≤ f.order → ∀ i : Fin (n + 1), (m : ℕ∞) ≤ (g i).order := by
  let g : Fin (n + 1) → MvPowerSeries (Fin 2) A := fun i e ↦
    if i.1 < n → e 1 = 0 then MvPowerSeries.coeff (e + fin2MonomialExp n i) f else 0
  refine ⟨g, ?_, fun m hnm i ↦ ?_⟩
  · ext d; rw [map_sum]
    have hterm : ∀ i : Fin (n + 1),
        MvPowerSeries.coeff d ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) ^ (n - i.1) *
          MvPowerSeries.X 1 ^ i.1 * g i) =
          if fin2MonomialExp n i ≤ d ∧ (i.1 < n → (d - fin2MonomialExp n i) 1 = 0) then
            MvPowerSeries.coeff d f else 0 := fun i ↦ by
      have hmon : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) ^ (n - i.1) *
          MvPowerSeries.X 1 ^ i.1 = MvPowerSeries.monomial (fin2MonomialExp n i) 1 := by
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
          mul_one]; rfl
      rw [hmon, MvPowerSeries.coeff_monomial_mul, one_mul]
      by_cases hle : fin2MonomialExp n i ≤ d
      · rw [ite_eq_left hle]
        change (if i.1 < n → (d - fin2MonomialExp n i) 1 = 0 then
            MvPowerSeries.coeff (d - fin2MonomialExp n i + fin2MonomialExp n i) f else 0) = _
        rw [tsub_add_cancel_of_le hle]; simp only [hle, true_and]
      · simp [hle]
    simp_rw [hterm]
    by_cases hdeg : d.degree < n
    · rw [MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hdeg).trans_le hf)]
      refine (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨hle, _⟩ ↦ ?_).symm
      have := (fin2MonomialExp_le_iff n i d).mp hle
      have : d 0 + d 1 < n := degree_fin2_eq_add d ▸ hdeg; omega
    · have hdeg_ge : n ≤ d 0 + d 1 := by rw [← degree_fin2_eq_add]; omega
      by_cases hd1 : d 1 < n
      · let i₀ : Fin (n + 1) := ⟨d 1, by omega⟩
        rw [Finset.sum_eq_single i₀]
        · have hle₀ : fin2MonomialExp n i₀ ≤ d :=
            (fin2MonomialExp_le_iff n i₀ d).mpr (by dsimp [i₀]; omega)
          have hsub₀ : (d - fin2MonomialExp n i₀) 1 = 0 := by simp [fin2MonomialExp, i₀]
          simp [hle₀, hsub₀]
        · intro i _ hi_ne; rw [ite_eq_right_iff]; rintro ⟨hle, hcond⟩
          rw [fin2MonomialExp_le_iff] at hle
          by_cases hin : i.1 < n
          · have hsub0 := hcond hin; simp [fin2MonomialExp] at hsub0
            exact absurd (Fin.ext (by dsimp [i₀]; omega)) hi_ne
          · omega
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      · rw [Finset.sum_eq_single (Fin.last n)]
        · have hleL : fin2MonomialExp n (Fin.last n) ≤ d :=
            (fin2MonomialExp_le_iff n (Fin.last n) d).mpr (by simp; omega)
          simp [hleL]
        · intro i _ hi_ne; rw [ite_eq_right_iff]; rintro ⟨_, hcond⟩
          have hin : i.1 < n := by
            have := i.2; have : i.1 ≠ n := fun h ↦ hi_ne (Fin.ext h); omega
          have hsub0 := hcond hin; simp [fin2MonomialExp] at hsub0; omega
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine MvPowerSeries.nat_le_order fun e he ↦ ?_
    change (if i.1 < n → e 1 = 0 then MvPowerSeries.coeff (e + fin2MonomialExp n i) f else 0) = 0
    split_ifs
    · refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hnm)
      have hdeg_add : (e + fin2MonomialExp n i).degree = e.degree + n := by
        rw [map_add, degree_fin2_eq_add (fin2MonomialExp n i)]; simp [fin2MonomialExp]; omega
      exact_mod_cast (by omega : (e + fin2MonomialExp n i).degree < n + m)
    · rfl

/-- Over a field `k`, the maximal ideal of `MvPowerSeries (Fin 2) k` is `(X 0, X 1)`. -/
theorem maximalIdeal_mvPowerSeries_fin2_eq_span (k : Type*) [Field k] :
    maximalIdeal (MvPowerSeries (Fin 2) k) =
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1} := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X]; congr 1; ext φ
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

private lemma monomial_fin2_mem_maximalIdeal_pow {k : Type*} [Field k] (n : ℕ) (i : Fin (n + 1)) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ (n - i.1) * MvPowerSeries.X 1 ^ i.1 ∈
      maximalIdeal (MvPowerSeries (Fin 2) k) ^ n := by
  have hmul := Ideal.mul_mem_pow_add
    (Ideal.pow_mem_pow (MvPowerSeries.X_mem_maximalIdeal k (0 : Fin 2)) (n - i.1))
    (Ideal.pow_mem_pow (MvPowerSeries.X_mem_maximalIdeal k (1 : Fin 2)) i.1)
  rwa [show n - i.1 + i.1 = n by omega] at hmul

/-- Over a field `k`, `f ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ n` iff `(n : ℕ∞) ≤ f.order`. -/
theorem mem_maximalIdeal_pow_mvPowerSeries_fin2_iff {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} {n : ℕ} :
    f ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ n ↔ (n : ℕ∞) ≤ f.order := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · induction n generalizing f with
    | zero => exact zero_le
    | succ n ih =>
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_)
        (fun _ _ hu hv ↦ MvPowerSeries.le_order_add hu hv)
      have ha1 : (1 : ℕ∞) ≤ a.order := by
        rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
        have hm := MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp ha
        rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at hm
      calc ((n + 1 : ℕ) : ℕ∞) = 1 + (n : ℕ∞) := by push_cast; ring
        _ ≤ a.order + b.order := add_le_add ha1 (ih hb)
        _ ≤ (a * b).order := MvPowerSeries.le_order_mul
  · obtain ⟨g, hfg, _⟩ := exists_fin2_monomial_mul_decomp hf; rw [hfg]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (monomial_fin2_mem_maximalIdeal_pow n i)

/-- Over a field `k`, `maximalIdeal (MvPowerSeries (Fin 2) k) ^ n` is generated by the degree-`n`
monomials `X 0 ^ (n - i) * X 1 ^ i` (`0 ≤ i ≤ n`). -/
theorem maximalIdeal_pow_mvPowerSeries_fin2_eq_span (k : Type*) [Field k] (n : ℕ) :
    maximalIdeal (MvPowerSeries (Fin 2) k) ^ n =
      Ideal.span (Set.range fun i : Fin (n + 1) ↦
        (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ (n - i.1) * MvPowerSeries.X 1 ^ i.1) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨g, hfg, _⟩ :=
      exists_fin2_monomial_mul_decomp (mem_maximalIdeal_pow_mvPowerSeries_fin2_iff.mp hf)
    rw [hfg]; exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩; exact monomial_fin2_mem_maximalIdeal_pow n i

/-- Over a field `k`, `(Ideal.span {f}).localOrder = f.order` in `MvPowerSeries (Fin 2) k`. -/
theorem localOrder_span_singleton_mvPowerSeries_fin2 {k : Type*} [Field k]
    (f : MvPowerSeries (Fin 2) k) : (Ideal.span {f}).localOrder = f.order := by
  apply ENat.eq_of_forall_natCast_le_iff; intro n
  rw [natCast_le_localOrder_span_singleton_iff, mem_maximalIdeal_pow_mvPowerSeries_fin2_iff]

/-- Over a field `k`, `maximalOrder (MvPowerSeries (Fin 2) k) f = f.order.toNat`. -/
theorem maximalOrder_mvPowerSeries_fin2_eq_toNat_order {k : Type*} [Field k]
    (f : MvPowerSeries (Fin 2) k) :
    maximalOrder (MvPowerSeries (Fin 2) k) f = f.order.toNat := by
  rw [maximalOrder_def, localOrder_span_singleton_mvPowerSeries_fin2]

/-- Over a field `k` and `1 ≤ e`, `maximalOrder (MvPowerSeries (Fin 2) k) f = e` iff
`f.order = (e : ℕ∞)`. -/
theorem maximalOrder_mvPowerSeries_fin2_eq_iff {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e) :
    maximalOrder (MvPowerSeries (Fin 2) k) f = e ↔ f.order = (e : ℕ∞) := by
  rw [maximalOrder_eq_iff_of_one_le he, ← localOrder_span_singleton_eq_natCast_iff,
    localOrder_span_singleton_mvPowerSeries_fin2]

end BivariatePowerSeriesOrder

/-! ### 2. One-Dimensional Hypersurface Local, Cohen-Macaulay, and Gorenstein Properties -/

section HypersurfaceProperties

/-- Over any commutative local ring `S`, `S ⧸ Ideal.span {f}` is local if `f ∈ maximalIdeal S`. -/
theorem isLocalRing_quotient_span_singleton_of_mem_maximalIdeal {S : Type*} [CommRing S]
    [IsLocalRing S] {f : S} (hf : f ∈ maximalIdeal S) : IsLocalRing (S ⧸ Ideal.span {f}) :=
  (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mpr fun hu ↦
    notMem_maximalIdeal.mpr hu hf

/-- For `[Field k]`, `1 ≤ e`, and `maximalOrder S f = e`, `k⟦x, y⟧ ⧸ (f)` is a local ring. -/
theorem isLocalRing_hypersurface {k : Type*} [Field k] {f : MvPowerSeries (Fin 2) k} {e : ℕ}
    (he : 1 ≤ e) (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e) :
    IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
  isLocalRing_quotient_span_singleton_of_mem_maximalIdeal
    (mem_maximalIdeal_and_ne_zero_of_maximalOrder_eq he hf).1

/-- The maximal ideal of `k⟦x, y⟧ ⧸ (f)` is the image of `maximalIdeal k⟦x, y⟧`. -/
theorem maximalIdeal_hypersurface_eq_map {k : Type*} [Field k] (f : MvPowerSeries (Fin 2) k)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) =
      (maximalIdeal (MvPowerSeries (Fin 2) k)).map (Ideal.Quotient.mk (Ideal.span {f})) :=
  (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {f}))
    Ideal.Quotient.mk_surjective).symm

/-- The maximal ideal of `k⟦x, y⟧ ⧸ (f)` is generated by the classes of `X 0` and `X 1`. -/
theorem maximalIdeal_hypersurface_eq {k : Type*} [Field k] (f : MvPowerSeries (Fin 2) k)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {f}) (MvPowerSeries.X 0),
        Ideal.Quotient.mk (Ideal.span {f}) (MvPowerSeries.X 1)} := by
  rw [maximalIdeal_hypersurface_eq_map, maximalIdeal_mvPowerSeries_fin2_eq_span, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton]

/-- For `[Field k]`, `1 ≤ e`, and `maximalOrder S f = e`, `k⟦x, y⟧ ⧸ (f)` has Krull dimension
`1`. -/
theorem ringKrullDim_hypersurface_eq_one {k : Type*} [Field k] {f : MvPowerSeries (Fin 2) k}
    {e : ℕ} (he : 1 ≤ e) (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e) :
    ringKrullDim (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) = 1 := by
  obtain ⟨hf_mem, hf_ne⟩ := mem_maximalIdeal_and_ne_zero_of_maximalOrder_eq he hf
  exact TauCeti.ringKrullDim_quotient_span_singleton_eq_one
    ((MvPowerSeries.ringKrullDim_fin_of_field k 2).trans Nat.cast_ofNat)
    hf_mem (mem_nonZeroDivisors_of_ne_zero hf_ne)

private lemma isIwanagaGorenstein_of_isRegularLocalRing (S : Type u) [CommRing S]
    [IsRegularLocalRing S] : TauCeti.IsIwanagaGorenstein S := by
  let d := (maximalIdeal S).spanFinrank
  have hd : ringKrullDim S ≤ (d : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm.le
  refine TauCeti.isIwanagaGorenstein_commRing_iff.mpr ⟨inferInstance, d,
    HasInjectiveDimensionLT.mk fun i hi M extClass ↦ ?_⟩
  have := TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE hd M
  exact extClass.eq_zero_of_hasProjectiveDimensionLT (d + 1) hi

/-- For `[Field k]`, `1 ≤ e`, and `maximalOrder S f = e`, `k⟦x, y⟧ ⧸ (f)` is Iwanaga-Gorenstein. -/
theorem isIwanagaGorenstein_hypersurface {k : Type u} [Field k] {f : MvPowerSeries (Fin 2) k}
    {e : ℕ} (he : 1 ≤ e) (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e) :
    TauCeti.IsIwanagaGorenstein (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := by
  obtain ⟨hf_mem, hf_ne⟩ := mem_maximalIdeal_and_ne_zero_of_maximalOrder_eq he hf
  have := isIwanagaGorenstein_of_isRegularLocalRing (MvPowerSeries (Fin 2) k)
  exact (TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton hf_mem
    (IsSMulRegular.of_ne_zero hf_ne)).mp inferInstance

/-- For `[Field k]`, `1 ≤ e`, and `maximalOrder S f = e`, `k⟦x, y⟧ ⧸ (f)` is Cohen-Macaulay. -/
theorem isCohenMacaulay_hypersurface {k : Type u} [Field k] {f : MvPowerSeries (Fin 2) k}
    {e : ℕ} (he : 1 ≤ e) (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e) :
    TauCeti.Ring.IsCohenMacaulay (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := by
  have := isLocalRing_hypersurface he hf
  exact IsRegularLocalRing.isCohenMacaulay_quotient_span_singleton f

end HypersurfaceProperties

/-! ### 3. Tangent-Cone Isomorphism, Initial-Form Regularity, and Non-Principality of `𝔪^m` -/

section TangentConeAndGradedPieces

private lemma coe_mvPolynomial_injective {k σ : Type*} [CommRing k] :
    Function.Injective ((↑) : MvPolynomial σ k → MvPowerSeries σ k) := fun p q hpq ↦ by
  ext d; have hd := congrArg (MvPowerSeries.coeff d) hpq
  rwa [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe] at hd

private lemma le_order_coe_of_isHomogeneous {k : Type*} [Field k] {P : MvPolynomial (Fin 2) k}
    {d : ℕ} (hP : P.IsHomogeneous d) : (d : ℕ∞) ≤ (P : MvPowerSeries (Fin 2) k).order := by
  refine MvPowerSeries.nat_le_order fun m hm ↦ ?_
  rw [MvPolynomial.coeff_coe]; exact hP.coeff_eq_zero (Nat.ne_of_lt hm)

private lemma homogeneousComponent_coe_of_isHomogeneous {k : Type*} [CommRing k]
    {P : MvPolynomial (Fin 2) k} {d : ℕ} (hP : P.IsHomogeneous d) :
    MvPowerSeries.homogeneousComponent d (P : MvPowerSeries (Fin 2) k) =
      (P : MvPowerSeries (Fin 2) k) := by
  ext m; rw [MvPowerSeries.coeff_homogeneousComponent, MvPolynomial.coeff_coe]
  split_ifs with hm <;> [rfl; exact (hP.coeff_eq_zero hm).symm]

private lemma order_coe_of_isHomogeneous_of_ne_zero {k : Type*} [Field k]
    {P : MvPolynomial (Fin 2) k} {e : ℕ} (hP_hom : P.IsHomogeneous e) (hP0 : P ≠ 0) :
    (P : MvPowerSeries (Fin 2) k).order = (e : ℕ∞) := by
  rw [MvPowerSeries.order_eq_nat]
  obtain ⟨d, hd⟩ : ∃ d, P.coeff d ≠ 0 := by
    by_contra! hall; exact hP0 (MvPolynomial.ext _ _ fun d ↦ hall d)
  refine ⟨⟨d, by rwa [MvPolynomial.coeff_coe], by
      rw [Finsupp.degree_eq_weight_one]; exact hP_hom hd⟩, fun m hm ↦ ?_⟩
  rw [MvPolynomial.coeff_coe]; exact hP_hom.coeff_eq_zero (Nat.ne_of_lt hm)

/-- For any nonzero homogeneous `P : MvPolynomial (Fin 2) k` of degree `e ≥ 1`, `(P : k⟦x, y⟧)` has
`maximalOrder` equal to `e` and leading form `P`, and `k⟦x, y⟧ ⧸ (↑P)` is local. -/
theorem maximalOrder_and_homogeneousComponent_coe_of_isHomogeneous {k : Type*} [Field k]
    {P : MvPolynomial (Fin 2) k} {e : ℕ} (he : 1 ≤ e) (hP_hom : P.IsHomogeneous e)
    (hP0 : P ≠ 0) :
    maximalOrder (MvPowerSeries (Fin 2) k) (P : MvPowerSeries (Fin 2) k) = e ∧
      MvPowerSeries.homogeneousComponentPolynomial e (P : MvPowerSeries (Fin 2) k) = P ∧
      IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {(P : MvPowerSeries (Fin 2) k)}) := by
  have hmax := (maximalOrder_mvPowerSeries_fin2_eq_iff he).mpr
    (order_coe_of_isHomogeneous_of_ne_zero hP_hom hP0)
  have hcomp : MvPowerSeries.homogeneousComponentPolynomial e (P : MvPowerSeries (Fin 2) k) = P :=
    coe_mvPolynomial_injective <| by
      rw [MvPowerSeries.coe_homogeneousComponentPolynomial,
        homogeneousComponent_coe_of_isHomogeneous hP_hom]
  exact ⟨hmax, hcomp, isLocalRing_hypersurface he hmax⟩

private lemma mk_mem_maximalIdeal_pow_hypersurface_iff {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    (s : MvPowerSeries (Fin 2) k) (m : ℕ) :
    Ideal.Quotient.mk (Ideal.span {f}) s ∈
        maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ m ↔
      ∃ q : MvPowerSeries (Fin 2) k, s - f * q ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ m := by
  let π := Ideal.Quotient.mk (Ideal.span {f})
  rw [maximalIdeal_hypersurface_eq_map, ← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective]
  refine ⟨fun ⟨a, ha_mem, ha_eq⟩ ↦ ?_, fun ⟨q, hq_mem⟩ ↦ ⟨s - f * q, hq_mem, ?_⟩⟩
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub π s a, ha_eq, sub_self]))
    exact ⟨q, (by linear_combination hq : s - f * q = a).symm ▸ ha_mem⟩
  · rw [map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f),
      zero_mul, sub_zero]

/-- If `P : MvPolynomial (Fin 2) k` is homogeneous of degree `d`, then the residue class of `↑P`
lies in `maximalIdeal (k⟦x, y⟧ ⧸ (f)) ^ d`. -/
theorem mk_coe_mem_maximalIdeal_pow_of_isHomogeneous {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {P : MvPolynomial (Fin 2) k} {d : ℕ} (hP : P.IsHomogeneous d) :
    Ideal.Quotient.mk (Ideal.span {f}) (P : MvPowerSeries (Fin 2) k) ∈
      maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ d := by
  rw [mk_mem_maximalIdeal_pow_hypersurface_iff]
  exact ⟨0, by simpa using
    mem_maximalIdeal_pow_mvPowerSeries_fin2_iff.mpr (le_order_coe_of_isHomogeneous hP)⟩

private noncomputable def hypersurfaceGradedEvalHom {k : Type u} [Field k]
    (f : MvPowerSeries (Fin 2) k) [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    MvPolynomial (Fin 2) k →+*
      (maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).AssociatedGraded :=
  let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
  let π : MvPowerSeries (Fin 2) k →+* R := Ideal.Quotient.mk (Ideal.span {f})
  MvPolynomial.eval₂Hom
    ((algebraMap R (maximalIdeal R).AssociatedGraded).comp (π.comp MvPowerSeries.C))
    fun i : Fin 2 ↦ Ideal.AssociatedGraded.mk (maximalIdeal R) 1 ⟨π (MvPowerSeries.X i), by
      change π (MvPowerSeries.X i) ∈ maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ 1
      rw [pow_one, maximalIdeal_hypersurface_eq_map]
      exact Ideal.mem_map_of_mem π (MvPowerSeries.X_mem_maximalIdeal k i)⟩

private lemma hypersurfaceGradedEvalHom_of_isHomogeneous {k : Type u} [Field k]
    (f : MvPowerSeries (Fin 2) k) [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {P : MvPolynomial (Fin 2) k} {d : ℕ} (hP : P.IsHomogeneous d) :
    hypersurfaceGradedEvalHom f P =
      Ideal.AssociatedGraded.mk (maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})) d
        ⟨Ideal.Quotient.mk (Ideal.span {f}) (P : MvPowerSeries (Fin 2) k),
          mk_coe_mem_maximalIdeal_pow_of_isHomogeneous hP⟩ := by
  classical
  let S := MvPowerSeries (Fin 2) k; let 𝔪 := maximalIdeal (S ⧸ Ideal.span {f})
  let π := Ideal.Quotient.mk (Ideal.span {f})
  have hmon : ∀ (m : Fin 2 →₀ ℕ) (hm : m.degree = d) (c : k),
      hypersurfaceGradedEvalHom f (MvPolynomial.monomial m c) = Ideal.AssociatedGraded.mk 𝔪 d
        ⟨π ((MvPolynomial.monomial m c : MvPolynomial (Fin 2) k) : S),
          mk_coe_mem_maximalIdeal_pow_of_isHomogeneous
            (MvPolynomial.isHomogeneous_monomial c hm)⟩ := fun m hm c ↦ by
    have hm_deg : m 0 + m 1 = d := by rwa [← degree_fin2_eq_add]
    have hpoly_eq : (MvPolynomial.monomial m c : MvPolynomial (Fin 2) k) =
        MvPolynomial.C c * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
      conv_lhs => rw [show m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) from by
        ext j; fin_cases j <;> simp]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
    conv_lhs => rw [hpoly_eq, map_mul, map_mul, map_pow, map_pow]
    simp only [hypersurfaceGradedEvalHom, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.comp_apply]
    rw [← Ideal.AssociatedGraded.mk_zero ⟨π (MvPowerSeries.C c), 𝔪.mem_pow_zero _⟩,
      Ideal.AssociatedGraded.mk_pow _ (m 0), Ideal.AssociatedGraded.mk_pow _ (m 1),
      Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_mul_mk,
      Ideal.AssociatedGraded.mk_congr (by omega : 0 + m 0 * 1 + m 1 * 1 = d)]
    congr 1; apply Subtype.ext
    change π (MvPowerSeries.C c) * π (MvPowerSeries.X 0) ^ m 0 * π (MvPowerSeries.X 1) ^ m 1 =
      π (((MvPolynomial.monomial m c : MvPolynomial (Fin 2) k) : S))
    rw [hpoly_eq]; simp [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_C,
      MvPolynomial.coe_X]
  have hsupp_deg : ∀ m ∈ P.support, m.degree = d := fun m hm ↦ by
    rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hm)
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P, ← Finset.sum_attach]
  rw [map_sum]
  have hsum_rhs : (⟨π (P : S), mk_coe_mem_maximalIdeal_pow_of_isHomogeneous hP⟩ : ↥(𝔪 ^ d)) =
      ∑ m ∈ P.support.attach,
        ⟨π ((MvPolynomial.monomial m.1 (P.coeff m.1) : MvPolynomial (Fin 2) k) : S),
          mk_coe_mem_maximalIdeal_pow_of_isHomogeneous
            (MvPolynomial.isHomogeneous_monomial _ (hsupp_deg m.1 m.2))⟩ := by
    apply Subtype.ext; rw [Submodule.coe_sum]
    change π (MvPolynomial.coeToMvPowerSeries.ringHom P) = ∑ m ∈ P.support.attach,
      π (MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.monomial m.1 (P.coeff m.1)))
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P, ← Finset.sum_attach]
    rw [map_sum, map_sum]
  rw [hsum_rhs, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ hmon m.1 (hsupp_deg m.1 m.2) (P.coeff m.1)

private lemma le_order_sub_homogeneousComponent_of_le_order {k : Type*} [CommRing k]
    {s : MvPowerSeries (Fin 2) k} {m : ℕ} (hs : (m : ℕ∞) ≤ s.order) :
    ((m + 1 : ℕ) : ℕ∞) ≤
      (s - (MvPowerSeries.homogeneousComponentPolynomial m s : MvPowerSeries (Fin 2) k)).order := by
  rw [MvPowerSeries.coe_homogeneousComponentPolynomial]
  refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
  rw [map_sub, MvPowerSeries.coeff_homogeneousComponent]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | heq
  · rw [ite_eq_right (Nat.ne_of_lt hlt), sub_zero]
    exact MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le hs)
  · rw [ite_eq_left heq, sub_self]

private lemma exists_homogeneous_lift_hypersurface {k : Type u} [Field k]
    (f : MvPowerSeries (Fin 2) k) [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {m : ℕ} (z : ↥(maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ m)) :
    ∃ P : MvPolynomial (Fin 2) k, P.IsHomogeneous m ∧
      Ideal.Quotient.mk (Ideal.span {f}) (P : MvPowerSeries (Fin 2) k) - z.1 ∈
        maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ (m + 1) := by
  let S := MvPowerSeries (Fin 2) k; let π := Ideal.Quotient.mk (Ideal.span {f})
  have hz_mem : z.1 ∈ (maximalIdeal S ^ m).map π := by
    rw [Ideal.map_pow, ← maximalIdeal_hypersurface_eq_map]; exact z.2
  obtain ⟨s, hs_mem, hs_eq⟩ :=
    (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hz_mem
  let P : MvPolynomial (Fin 2) k := MvPowerSeries.homogeneousComponentPolynomial m s
  refine ⟨P, MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial m s, ?_⟩
  rw [show π (P : S) - z.1 = π (-(s - (P : S))) by rw [← hs_eq, map_neg, map_sub, neg_sub],
    maximalIdeal_hypersurface_eq_map, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem π ((maximalIdeal S ^ (m + 1)).neg_mem
    (mem_maximalIdeal_pow_mvPowerSeries_fin2_iff.mpr
      (le_order_sub_homogeneousComponent_of_le_order
        (mem_maximalIdeal_pow_mvPowerSeries_fin2_iff.mp hs_mem))))

private lemma hypersurfaceGradedEvalHom_surjective {k : Type u} [Field k]
    (f : MvPowerSeries (Fin 2) k) [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    Function.Surjective (hypersurfaceGradedEvalHom f) := fun x ↦
  DirectSum.induction_on x ⟨0, map_zero _⟩ (fun _ q ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨P, hP_hom, hdiff⟩ := exists_homogeneous_lift_hypersurface f z
    exact ⟨P, by rw [hypersurfaceGradedEvalHom_of_isHomogeneous f hP_hom,
      ← Ideal.AssociatedGraded.mk_apply, Ideal.AssociatedGraded.mk_eq_mk_iff]; exact hdiff⟩)
    fun _ _ ⟨Pa, hPa⟩ ⟨Pb, hPb⟩ ↦ ⟨Pa + Pb, by rw [map_add, hPa, hPb]⟩

private lemma ker_hypersurfaceGradedEvalHom {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    RingHom.ker (hypersurfaceGradedEvalHom f) =
      Ideal.span {MvPowerSeries.homogeneousComponentPolynomial e f} := by
  classical
  let S := MvPowerSeries (Fin 2) k; let 𝔪 := maximalIdeal (S ⧸ Ideal.span {f})
  let π := Ideal.Quotient.mk (Ideal.span {f})
  let fStar : MvPolynomial (Fin 2) k := MvPowerSeries.homogeneousComponentPolynomial e f
  have hf_ord : f.order = (e : ℕ∞) := (maximalOrder_mvPowerSeries_fin2_eq_iff he).mp hf
  have hfStar_hom : fStar.IsHomogeneous e :=
    MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial e f
  refine le_antisymm (fun Q hQ ↦ ?_) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
  · rw [RingHom.mem_ker] at hQ; rw [← MvPolynomial.sum_homogeneousComponent Q] at hQ ⊢
    rw [map_sum] at hQ
    refine Ideal.sum_mem _ fun m hm_mem ↦ ?_
    let Qm : MvPolynomial (Fin 2) k := MvPolynomial.homogeneousComponent m Q
    have hQm_hom : Qm.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m Q
    have hφ_Qm : hypersurfaceGradedEvalHom f Qm = 0 := by
      have hsum_of : (∑ j ∈ Finset.range (Q.totalDegree + 1),
          DirectSum.of 𝔪.GradedPiece j (Submodule.Quotient.mk
            ⟨π ((MvPolynomial.homogeneousComponent j Q : MvPolynomial (Fin 2) k) : S),
              mk_coe_mem_maximalIdeal_pow_of_isHomogeneous
                (MvPolynomial.homogeneousComponent_isHomogeneous j Q)⟩)) = 0 := by
        simpa only [hypersurfaceGradedEvalHom_of_isHomogeneous f
          (MvPolynomial.homogeneousComponent_isHomogeneous _ Q),
          Ideal.AssociatedGraded.mk_apply] using hQ
      have hcomp0 := congrArg (DirectSum.component ℤ ℕ 𝔪.GradedPiece m) hsum_of
      rw [map_sum, map_zero, Finset.sum_eq_single m] at hcomp0
      · change (DirectSum.of 𝔪.GradedPiece m _) m = 0 at hcomp0
        rw [DirectSum.of_eq_same] at hcomp0
        rw [hypersurfaceGradedEvalHom_of_isHomogeneous f hQm_hom, Ideal.AssociatedGraded.mk_apply]
        change DirectSum.of 𝔪.GradedPiece m _ = 0; rw [hcomp0, map_zero]
      · intro j _ hjm; change (DirectSum.of 𝔪.GradedPiece j _) m = 0
        exact DirectSum.of_eq_of_ne _ _ _ hjm.symm
      · intro hnot; exact absurd hm_mem hnot
    rw [hypersurfaceGradedEvalHom_of_isHomogeneous f hQm_hom,
      Ideal.AssociatedGraded.mk_eq_zero_iff, mk_mem_maximalIdeal_pow_hypersurface_iff] at hφ_Qm
    obtain ⟨q, hq_mem⟩ := hφ_Qm
    have hq_ord := mem_maximalIdeal_pow_mvPowerSeries_fin2_iff.mp hq_mem
    have hQm_eq_zero_of_ord : ((m + 1 : ℕ) : ℕ∞) ≤ (Qm : S).order → Qm = 0 := fun hord_Qm ↦ by
      ext d; change Qm.coeff d = 0
      by_cases hd : d.degree = m
      · rw [← MvPolynomial.coeff_coe]
        exact MvPowerSeries.coeff_of_lt_order
          (lt_of_lt_of_le (by exact_mod_cast (by omega : d.degree < m + 1)) hord_Qm)
      · exact hQm_hom.coeff_eq_zero hd
    change Qm ∈ Ideal.span {fStar}
    by_cases hq0 : q = 0
    · subst hq0; simp only [mul_zero, sub_zero] at hq_ord
      rw [hQm_eq_zero_of_ord hq_ord]; exact zero_mem _
    · have hq_top : q.order ≠ ⊤ := MvPowerSeries.order_eq_top_iff.not.mpr hq0
      let r := q.order.toNat
      have hr_ord : q.order = (r : ℕ∞) := (ENat.natCast_toNat hq_top).symm
      have hfq_ord : (f * q).order = ((e + r : ℕ) : ℕ∞) := by
        rw [MvPowerSeries.order_mul, hf_ord, hr_ord, Nat.cast_add]
      have hQm_ge : (m : ℕ∞) ≤ (Qm : S).order := le_order_coe_of_isHomogeneous hQm_hom
      rcases lt_trichotomy (e + r) m with hlt | heq | hgt
      · exfalso
        have hlt_ord : (-(f * q)).order < (Qm : S).order := by
          rw [MvPowerSeries.order_neg, hfq_ord]; exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hQm_ge
        have hsub_ord : ((Qm : S) - f * q).order = ((e + r : ℕ) : ℕ∞) := by
          rw [sub_eq_add_neg, MvPowerSeries.order_add_of_order_ne hlt_ord.ne',
            inf_eq_right.mpr hlt_ord.le, MvPowerSeries.order_neg, hfq_ord]
        rw [hsub_ord] at hq_ord; have : m + 1 ≤ e + r := Nat.cast_le.mp hq_ord; omega
      · have hcomp_diff : MvPowerSeries.homogeneousComponent m ((Qm : S) - f * q) = 0 :=
          MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero
            (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hq_ord)
        rw [map_sub, sub_eq_zero, homogeneousComponent_coe_of_isHomogeneous hQm_hom, ← heq,
          MvPowerSeries.homogeneousComponent_mul_of_le_order hf_ord.ge hr_ord.ge,
          ← MvPowerSeries.coe_homogeneousComponentPolynomial e f,
          ← MvPowerSeries.coe_homogeneousComponentPolynomial r q,
          ← MvPolynomial.coe_mul] at hcomp_diff
        exact Ideal.mem_span_singleton.mpr ⟨_, coe_mvPolynomial_injective hcomp_diff⟩
      · have hfq_ge : ((m + 1 : ℕ) : ℕ∞) ≤ (f * q).order := by
          rw [hfq_ord]; exact Nat.cast_le.mpr (by omega)
        have hQm_ord : ((m + 1 : ℕ) : ℕ∞) ≤ (Qm : S).order := by
          have hadd := MvPowerSeries.le_order_add hq_ord hfq_ge; rwa [sub_add_cancel] at hadd
        rw [hQm_eq_zero_of_ord hQm_ord]; exact zero_mem _
  · rw [RingHom.mem_ker, hypersurfaceGradedEvalHom_of_isHomogeneous f hfStar_hom,
      Ideal.AssociatedGraded.mk_eq_zero_iff, mk_mem_maximalIdeal_pow_hypersurface_iff]
    refine ⟨1, ?_⟩
    rw [mul_one, mem_maximalIdeal_pow_mvPowerSeries_fin2_iff,
      show (fStar : S) - f = -(f - (fStar : S)) by abel, MvPowerSeries.order_neg]
    exact le_order_sub_homogeneousComponent_of_le_order hf_ord.ge

/-- Explicit tangent-cone ring isomorphism identifying `k[x, y] ⧸ (f^*)` with
`(maximalIdeal R).AssociatedGraded` for `R = k⟦x, y⟧ ⧸ (f)`. -/
noncomputable def hypersurfaceAssociatedGradedEquiv {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    (MvPolynomial (Fin 2) k ⧸
        Ideal.span {MvPowerSeries.homogeneousComponentPolynomial e f}) ≃+*
      (maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).AssociatedGraded :=
  (Ideal.quotEquivOfEq (ker_hypersurfaceGradedEvalHom he hf).symm).trans
    (RingHom.quotientKerEquivOfSurjective (hypersurfaceGradedEvalHom_surjective f))

/-- Action of `hypersurfaceAssociatedGradedEquiv` on the class of a degree-`d` homogeneous
polynomial `P`. -/
theorem hypersurfaceAssociatedGradedEquiv_mk_of_isHomogeneous {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {P : MvPolynomial (Fin 2) k} {d : ℕ} (hP : P.IsHomogeneous d) :
    hypersurfaceAssociatedGradedEquiv he hf
        (Ideal.Quotient.mk (Ideal.span {MvPowerSeries.homogeneousComponentPolynomial e f}) P) =
      Ideal.AssociatedGraded.mk (maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})) d
        ⟨Ideal.Quotient.mk (Ideal.span {f}) (P : MvPowerSeries (Fin 2) k),
          mk_coe_mem_maximalIdeal_pow_of_isHomogeneous hP⟩ :=
  hypersurfaceGradedEvalHom_of_isHomogeneous f hP

/-- `hypersurfaceAssociatedGradedEquiv` sends `MvPolynomial.X i` to the degree-`1` initial form of
`MvPowerSeries.X i`. -/
@[simp, grind =]
theorem hypersurfaceAssociatedGradedEquiv_mk_X {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] (i : Fin 2) :
    hypersurfaceAssociatedGradedEquiv he hf
        (Ideal.Quotient.mk (Ideal.span {MvPowerSeries.homogeneousComponentPolynomial e f})
          (MvPolynomial.X i)) =
      Ideal.AssociatedGraded.mk (maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})) 1
        ⟨Ideal.Quotient.mk (Ideal.span {f}) (MvPowerSeries.X i), by
          simpa [MvPolynomial.coe_X] using mk_coe_mem_maximalIdeal_pow_of_isHomogeneous (f := f)
            (MvPolynomial.isHomogeneous_X k i)⟩ := by
  simpa [MvPolynomial.coe_X] using
    hypersurfaceAssociatedGradedEquiv_mk_of_isHomogeneous he hf (MvPolynomial.isHomogeneous_X k i)

/-- Initial-form regularity bridge: if `g : MvPolynomial (Fin 2) k` is homogeneous of degree `t`
and regular modulo `homogeneousComponentPolynomial e f`, then its image `z` in
`R = k⟦x, y⟧ ⧸ (f)` satisfies `z ∈ 𝔪 ^ t \ 𝔪 ^ (t + 1)` (`maximalOrder R z = t`) and induces a
regular degree-`t` initial form in `𝔪.AssociatedGraded`. -/
theorem isRegular_associatedGraded_of_isHomogeneous_isRegular {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {g : MvPolynomial (Fin 2) k} {t : ℕ} (hg_hom : g.IsHomogeneous t)
    (hg_reg : _root_.IsRegular
      (Ideal.Quotient.mk (Ideal.span {MvPowerSeries.homogeneousComponentPolynomial e f}) g)) :
    let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
    let z : R := Ideal.Quotient.mk (Ideal.span {f}) (g : MvPowerSeries (Fin 2) k)
    ∃ hz_mem : z ∈ maximalIdeal R ^ t, z ∉ maximalIdeal R ^ (t + 1) ∧
      maximalOrder R z = t ∧
      _root_.IsRegular (Ideal.AssociatedGraded.mk (maximalIdeal R) t ⟨z, hz_mem⟩) := by
  intro R z
  let 𝔪 := maximalIdeal R
  have hz_mem : z ∈ 𝔪 ^ t := mk_coe_mem_maximalIdeal_pow_of_isHomogeneous hg_hom
  let eqv := hypersurfaceAssociatedGradedEquiv he hf
  have heqv_g :
      eqv (Ideal.Quotient.mk (Ideal.span {MvPowerSeries.homogeneousComponentPolynomial e f}) g) =
        Ideal.AssociatedGraded.mk 𝔪 t ⟨z, hz_mem⟩ :=
    hypersurfaceGradedEvalHom_of_isHomogeneous f hg_hom
  have hreg_gr : _root_.IsRegular (Ideal.AssociatedGraded.mk 𝔪 t ⟨z, hz_mem⟩) := by
    rw [← heqv_g, Commute.isRegular_iff (Commute.all _)]
    intro a b hab
    exact eqv.symm.injective (hg_reg.left (eqv.injective (by simpa [map_mul] using hab)))
  have hz_notMem : z ∉ 𝔪 ^ (t + 1) := fun hz_succ ↦ by
    have hmk0 := (Ideal.AssociatedGraded.mk_eq_zero_iff ⟨z, hz_mem⟩).mpr hz_succ
    have h1_ne_0 : (1 : 𝔪.AssociatedGraded) ≠ 0 := fun h10 ↦ by
      rw [← Ideal.AssociatedGraded.mk_zero_one, Ideal.AssociatedGraded.mk_eq_zero_iff, zero_add,
        pow_one] at h10
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h10 isUnit_one)
    exact h1_ne_0 (hreg_gr.left (by rw [hmk0, zero_mul, zero_mul] :
      Ideal.AssociatedGraded.mk 𝔪 t ⟨z, hz_mem⟩ * 1 =
        Ideal.AssociatedGraded.mk 𝔪 t ⟨z, hz_mem⟩ * 0))
  exact ⟨hz_mem, hz_notMem, maximalOrder_eq_of_mem_notMem hz_mem hz_notMem, hreg_gr⟩

private noncomputable def homogeneousToGradedPiece {k : Type u} [Field k]
    (f : MvPowerSeries (Fin 2) k) [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    (m : ℕ) : MvPolynomial.homogeneousSubmodule (Fin 2) k m →ₗ[k]
      (maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).GradedPiece m where
  toFun P := Submodule.Quotient.mk
    ⟨Ideal.Quotient.mk (Ideal.span {f}) ((P : MvPolynomial (Fin 2) k) : MvPowerSeries (Fin 2) k),
      mk_coe_mem_maximalIdeal_pow_of_isHomogeneous P.2⟩
  map_add' P Q := by
    rw [← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [MvPolynomial.coe_add]))
  map_smul' c P := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change Ideal.Quotient.mk (Ideal.span {f})
        (((c • P.1 : MvPolynomial (Fin 2) k) : MvPowerSeries (Fin 2) k)) =
      c • Ideal.Quotient.mk (Ideal.span {f}) (P.1 : MvPowerSeries (Fin 2) k)
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coe_mul, MvPolynomial.coe_C, map_mul,
      Algebra.smul_def]; rfl

private lemma homogeneousToGradedPiece_surjective {k : Type u} [Field k]
    (f : MvPowerSeries (Fin 2) k) [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    (m : ℕ) : Function.Surjective (homogeneousToGradedPiece f m) := fun q ↦ by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨P, hP_hom, hdiff⟩ := exists_homogeneous_lift_hypersurface f z
  refine ⟨⟨P, hP_hom⟩, ?_⟩; change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
  rwa [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Ideal.gradedPiece_mk_eq_zero_iff]

private lemma mem_ker_homogeneousToGradedPiece_iff {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {m : ℕ} (P : MvPolynomial.homogeneousSubmodule (Fin 2) k m) :
    P ∈ LinearMap.ker (homogeneousToGradedPiece f m) ↔
      P.1 ∈ Ideal.span {MvPowerSeries.homogeneousComponentPolynomial e f} := by
  rw [LinearMap.mem_ker, ← ker_hypersurfaceGradedEvalHom he hf, RingHom.mem_ker,
    hypersurfaceGradedEvalHom_of_isHomogeneous f P.2, Ideal.AssociatedGraded.mk_apply]
  exact ⟨fun h ↦ by change Submodule.Quotient.mk _ = 0 at h; rw [h, map_zero],
    fun h ↦ DirectSum.of_injective m (h.trans (map_zero _).symm)⟩

private lemma homogeneousComponent_eq_self_of_isHomogeneous {k : Type*} [CommSemiring k]
    {Q : MvPolynomial (Fin 2) k} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    MvPolynomial.homogeneousComponent n Q = Q := by
  ext d; rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hd <;> [rfl; exact (hQ.coeff_eq_zero hd).symm]

private lemma homogeneousComponentPolynomial_ne_zero {k : Type*} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e) :
    MvPowerSeries.homogeneousComponentPolynomial e f ≠ 0 := fun h0 ↦ by
  have hf_ord : f.order = (e : ℕ∞) := (maximalOrder_mvPowerSeries_fin2_eq_iff he).mp hf
  have hcoe0 : MvPowerSeries.homogeneousComponent e f = 0 := by
    rw [← MvPowerSeries.coe_homogeneousComponentPolynomial, h0, MvPolynomial.coe_zero]
  exact MvPowerSeries.homogeneousComponent_of_order hf_ord.symm hcoe0

/-- Exact `k`-dimension `Module.finrank k ((maximalIdeal R).GradedPiece m) = m + 1` for `m < e`. -/
theorem finrank_gradedPiece_hypersurface_of_lt {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] {m : ℕ} (hm : m < e) :
    Module.finrank k ((maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).GradedPiece m) =
      m + 1 := by
  let S := MvPowerSeries (Fin 2) k
  let fStar : MvPolynomial (Fin 2) k := MvPowerSeries.homogeneousComponentPolynomial e f
  have hfStar_ne : fStar ≠ 0 := homogeneousComponentPolynomial_ne_zero he hf
  have hinj : Function.Injective (homogeneousToGradedPiece f m) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro P hP
    rw [mem_ker_homogeneousToGradedPiece_iff he hf, Ideal.mem_span_singleton] at hP
    obtain ⟨G, hG⟩ := hP; apply Subtype.ext
    by_cases hG0 : G = 0
    · simp [hG, hG0]
    · exfalso
      have hordP : (P.1 : S).order = (m : ℕ∞) :=
        order_coe_of_isHomogeneous_of_ne_zero P.2 (hG ▸ mul_ne_zero hfStar_ne hG0)
      have hordF : (fStar : S).order = (e : ℕ∞) := order_coe_of_isHomogeneous_of_ne_zero
        (MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial e f) hfStar_ne
      have hge_e : (e : ℕ∞) ≤ (P.1 : S).order := by
        rw [hG, MvPolynomial.coe_mul, MvPowerSeries.order_mul, hordF]; exact le_self_add
      rw [hordP] at hge_e; exact absurd (Nat.cast_le.mp hge_e) (by omega)
  let eqv := LinearEquiv.ofBijective (homogeneousToGradedPiece f m)
    ⟨hinj, homogeneousToGradedPiece_surjective f m⟩
  rw [← eqv.finrank_eq, TauCeti.finrank_homogeneousSubmodule_fin_two]

/-- Hilbert-Samuel stabilization `Module.finrank k ((maximalIdeal R).GradedPiece m) = e`
(`m ≥ e`). -/
theorem finrank_gradedPiece_hypersurface_eq {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] {m : ℕ} (hm : e ≤ m) :
    Module.finrank k ((maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).GradedPiece m) =
      e := by
  let fStar : MvPolynomial (Fin 2) k := MvPowerSeries.homogeneousComponentPolynomial e f
  have hfStar_hom : fStar.IsHomogeneous e :=
    MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial e f
  have hfStar_ne : fStar ≠ 0 := homogeneousComponentPolynomial_ne_zero he hf
  have hme_eq : e + (m - e) = m := Nat.add_sub_of_le hm
  let μMap : MvPolynomial.homogeneousSubmodule (Fin 2) k (m - e) →ₗ[k]
      MvPolynomial.homogeneousSubmodule (Fin 2) k m :=
    { toFun := fun H ↦ ⟨fStar * H.1, MvPolynomial.mem_homogeneousSubmodule _ _ |>.mpr
        (by convert hfStar_hom.mul H.2; exact hme_eq.symm)⟩
      map_add' := fun H₁ H₂ ↦ Subtype.ext (mul_add fStar H₁.1 H₂.1)
      map_smul' := fun c H ↦ Subtype.ext (mul_smul_comm c fStar H.1) }
  have hμ_inj : Function.Injective μMap := fun H₁ H₂ h12 ↦
    Subtype.ext (mul_left_cancel₀ hfStar_ne (congrArg Subtype.val h12))
  have hrange_eq_ker : LinearMap.range μMap = LinearMap.ker (homogeneousToGradedPiece f m) := by
    ext P; rw [mem_ker_homogeneousToGradedPiece_iff he hf, LinearMap.mem_range]
    refine ⟨fun ⟨H, hH⟩ ↦ Ideal.mem_span_singleton.mpr ⟨H.1, (congrArg Subtype.val hH).symm⟩,
      fun hmem ↦ ?_⟩
    obtain ⟨G, hG⟩ := Ideal.mem_span_singleton.mp hmem
    let H₀ : MvPolynomial (Fin 2) k := MvPolynomial.homogeneousComponent (m - e) G
    have hH₀_hom : H₀.IsHomogeneous (m - e) :=
      MvPolynomial.homogeneousComponent_isHomogeneous (m - e) G
    have hvanish : ∀ j, j ≠ m - e →
        MvPolynomial.homogeneousComponent m (fStar * MvPolynomial.homogeneousComponent j G) = 0 :=
      fun j hj_ne ↦ by
        have hprod_j := hfStar_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous j G)
        ext d; rw [MvPolynomial.coeff_homogeneousComponent]
        change (if d.degree = m then (fStar * MvPolynomial.homogeneousComponent j G).coeff d
          else 0) = 0
        split_ifs with hd
        · exact hprod_j.coeff_eq_zero (by omega)
        · rfl
    refine ⟨⟨H₀, hH₀_hom⟩, Subtype.ext ?_⟩; change fStar * H₀ = P.1
    rw [← homogeneousComponent_eq_self_of_isHomogeneous P.2, hG,
      ← MvPolynomial.sum_homogeneousComponent G, Finset.mul_sum, map_sum]
    by_cases hme_lt : m - e < G.totalDegree + 1
    · rw [Finset.sum_eq_single (m - e)]
      · exact (homogeneousComponent_eq_self_of_isHomogeneous
          (by convert hfStar_hom.mul hH₀_hom; exact hme_eq.symm)).symm
      · exact fun j _ hj_ne ↦ hvanish j hj_ne
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hme_lt) hnot
    · change fStar * MvPolynomial.homogeneousComponent (m - e) G = _
      rw [MvPolynomial.homogeneousComponent_eq_zero (m - e) G (by omega), mul_zero]
      exact (Finset.sum_eq_zero fun j hj ↦
        hvanish j (by have := Finset.mem_range.mp hj; omega)).symm
  let eqvKer := (LinearEquiv.ofInjective μMap hμ_inj).trans (LinearEquiv.ofEq _ _ hrange_eq_ker)
  let eqvQuot := LinearMap.quotKerEquivOfSurjective (homogeneousToGradedPiece f m)
    (homogeneousToGradedPiece_surjective f m)
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker (homogeneousToGradedPiece f m))
  rw [eqvQuot.finrank_eq, ← eqvKer.finrank_eq, TauCeti.finrank_homogeneousSubmodule_fin_two,
    TauCeti.finrank_homogeneousSubmodule_fin_two] at hadd; omega

/-- Over `R = k⟦x, y⟧ ⧸ (f)` with `maximalOrder S f = e` and `2 ≤ e`, no positive power
`maximalIdeal R ^ m` (`1 ≤ m`) is a principal ideal. -/
theorem not_isPrincipal_maximalIdeal_pow_hypersurface {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 2 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] {m : ℕ} (hm : 1 ≤ m) :
    ¬ (maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ m).IsPrincipal := by
  let S := MvPowerSeries (Fin 2) k; let R := S ⧸ Ideal.span {f}
  let 𝔪 := maximalIdeal R; let π : S →+* R := Ideal.Quotient.mk (Ideal.span {f})
  have hfin2 : 2 ≤ Module.finrank k (𝔪.GradedPiece m) := by
    by_cases hme : m < e
    · rw [finrank_gradedPiece_hypersurface_of_lt (by omega) hf hme]; omega
    · rw [finrank_gradedPiece_hypersurface_eq (by omega) hf (Nat.le_of_not_lt hme)]; exact he
  rintro ⟨⟨a, ha_eq⟩⟩
  have ha_mem : a ∈ 𝔪 ^ m := by
    change a ∈ maximalIdeal (S ⧸ Ideal.span {f}) ^ m
    rw [ha_eq]; exact Submodule.mem_span_singleton_self a
  have hsurj_k : Function.Surjective
      (LinearMap.toSpanSingleton k (𝔪.GradedPiece m) (Submodule.Quotient.mk ⟨a, ha_mem⟩)) :=
    fun q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hz_span : z.1 ∈ Ideal.span {a} := by
        have hz2 : z.1 ∈ maximalIdeal (S ⧸ Ideal.span {f}) ^ m := z.2
        change z.1 ∈ (Submodule.span R {a} : Ideal R); rwa [← ha_eq]
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz_span
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective r
      let c : k := MvPowerSeries.constantCoeff s
      have hs_sub : s - MvPowerSeries.C c ∈ maximalIdeal S := by
        rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, map_sub,
          MvPowerSeries.constantCoeff_C, sub_self]; exact zero_mem _
      have hπ_sub : π s - algebraMap k R c ∈ 𝔪 := by
        change π s - π (MvPowerSeries.C c) ∈ maximalIdeal (S ⧸ Ideal.span {f})
        rw [← map_sub, maximalIdeal_hypersurface_eq_map]; exact Ideal.mem_map_of_mem π hs_sub
      refine ⟨c, ?_⟩; rw [LinearMap.toSpanSingleton_apply]
      change Submodule.Quotient.mk (c • ⟨a, ha_mem⟩) = Submodule.Quotient.mk z
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Ideal.gradedPiece_mk_eq_zero_iff,
        Submodule.coe_sub, Submodule.coe_smul_of_tower, Algebra.smul_def, ← hr, ← hs,
        show algebraMap k R c * a - (π s) • a = -((π s - algebraMap k R c) * a) by
          rw [smul_eq_mul]; ring]
      refine Submodule.neg_mem _ ?_
      rw [Nat.add_comm m 1, pow_add, pow_one]; exact Ideal.mul_mem_mul hπ_sub ha_mem
  have hle1 := LinearMap.finrank_le_finrank_of_surjective hsurj_k
  rw [Module.finrank_self] at hle1; omega

end TangentConeAndGradedPieces

/-! ### 4. Ding's Hypersurface Index Theorem -/

section DingHypersurfaceIndex

private noncomputable def syzygyD1 (k : Type u) [Field k] (j : ℕ) :
    (Fin (j + 1) → MvPowerSeries (Fin 2) k) →ₗ[MvPowerSeries (Fin 2) k] MvPowerSeries (Fin 2) k :=
  ∑ i : Fin (j + 1),
    ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ (j - i.1) * MvPowerSeries.X 1 ^ i.1) •
      LinearMap.proj i

private lemma syzygyD1_apply {k : Type u} [Field k] (j : ℕ)
    (u : Fin (j + 1) → MvPowerSeries (Fin 2) k) :
    syzygyD1 k j u = ∑ i : Fin (j + 1),
      ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ (j - i.1) * MvPowerSeries.X 1 ^ i.1) *
        u i := by
  simp [syzygyD1, LinearMap.sum_apply, smul_eq_mul]

private noncomputable def syzygyD2 (k : Type u) [Field k] (j : ℕ) :
    (Fin j → MvPowerSeries (Fin 2) k) →ₗ[MvPowerSeries (Fin 2) k]
      (Fin (j + 1) → MvPowerSeries (Fin 2) k) :=
  LinearMap.pi fun i : Fin (j + 1) ↦
    (if h : i.1 < j then
      (-(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k)) • LinearMap.proj ⟨i.1, h⟩ else 0) +
    (if h : 1 ≤ i.1 then
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) • LinearMap.proj ⟨i.1 - 1, by omega⟩ else 0)

private lemma syzygyD2_apply {k : Type u} [Field k] (j : ℕ)
    (w : Fin j → MvPowerSeries (Fin 2) k) (i : Fin (j + 1)) :
    syzygyD2 k j w i =
      (if h : i.1 < j then -(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) * w ⟨i.1, h⟩ else 0) +
      (if h : 1 ≤ i.1 then (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) *
        w ⟨i.1 - 1, by omega⟩ else 0) := by
  dsimp only [syzygyD2, LinearMap.pi_apply, LinearMap.add_apply]
  congr 1 <;> split_ifs <;> simp [smul_eq_mul]

private lemma syzygyD1_comp_syzygyD2 {k : Type u} [Field k] (j : ℕ)
    (w : Fin j → MvPowerSeries (Fin 2) k) : syzygyD1 k j (syzygyD2 k j w) = 0 := by
  let x : MvPowerSeries (Fin 2) k := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) k := MvPowerSeries.X 1
  rw [syzygyD1_apply]; simp_rw [syzygyD2_apply, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (j + 1),
        (x ^ (j - i.1) * y ^ i.1) * (if h : i.1 < j then -y * w ⟨i.1, h⟩ else 0)) =
      -(∑ m : Fin j, x ^ (j - m.1) * y ^ (m.1 + 1) * w m) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, show ¬ (Fin.last j).1 < j by simp, dite_false, mul_zero,
      add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [dite_eq_left m.isLt, pow_succ]; ring
  have h2 : (∑ i : Fin (j + 1),
        (x ^ (j - i.1) * y ^ i.1) * (if h : 1 ≤ i.1 then x * w ⟨i.1 - 1, by omega⟩ else 0)) =
      ∑ m : Fin j, x ^ (j - m.1) * y ^ (m.1 + 1) * w m := by
    rw [Fin.sum_univ_succ]
    simp only [show ¬ (1 ≤ (0 : Fin (j + 1)).1) by simp, dite_false, mul_zero, zero_add,
      Fin.val_succ]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dite_eq_left (by omega : 1 ≤ m.1 + 1),
      show (⟨m.1 + 1 - 1, by omega⟩ : Fin j) = m from Fin.ext (by simp),
      show j - m.1 = (j - (m.1 + 1)) + 1 by omega, pow_succ]; ring
  change (∑ i : Fin (j + 1),
      (x ^ (j - i.1) * y ^ i.1) * (if h : i.1 < j then -y * w ⟨i.1, h⟩ else 0)) +
    (∑ i : Fin (j + 1),
      (x ^ (j - i.1) * y ^ i.1) * (if h : 1 ≤ i.1 then x * w ⟨i.1 - 1, by omega⟩ else 0)) = 0
  rw [h1, h2, neg_add_cancel]

private lemma syzygyD2_injective {k : Type u} [Field k] (j : ℕ) :
    Function.Injective (syzygyD2 k j) := by
  rw [injective_iff_map_eq_zero]; intro w hw
  have hy0 : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ≠ 0 :=
    (MvPowerSeries.prime_X k (1 : Fin 2)).ne_zero
  have hind : ∀ (r : ℕ) (hr : r < j), w ⟨r, hr⟩ = 0 := fun r ↦ by
    induction r with
    | zero =>
      intro hr; have h0 := congrFun hw ⟨0, Nat.zero_lt_succ j⟩; rw [syzygyD2_apply] at h0
      simp only [Pi.zero_apply, hr, dite_true, show ¬ (1 ≤ 0) by omega, dite_false, add_zero,
        neg_mul, neg_eq_zero, mul_eq_zero] at h0; exact h0.resolve_left hy0
    | succ r ih =>
      intro hr; have hsr := congrFun hw ⟨r + 1, Nat.lt_succ_of_lt hr⟩; rw [syzygyD2_apply] at hsr
      have hprev : w ⟨r + 1 - 1, by omega⟩ = 0 := ih (Nat.lt_of_succ_lt hr)
      simp only [Pi.zero_apply, hr, dite_true, show 1 ≤ r + 1 by omega, hprev, mul_zero,
        add_zero, neg_mul, neg_eq_zero, mul_eq_zero] at hsr; exact hsr.resolve_left hy0
  funext m; exact hind m.1 m.2

private lemma mem_maximalIdeal_of_mul_X0_mem_sq {k : Type u} [Field k]
    {w : MvPowerSeries (Fin 2) k}
    (hw : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * w ∈
      maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2) :
    w ∈ maximalIdeal (MvPowerSeries (Fin 2) k) := by
  have hx_ord : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k).order = 1 := by
    rw [← pow_one (MvPowerSeries.X (0 : Fin 2)), MvPowerSeries.X_pow_eq,
      MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]; rfl
  have hord2 := mem_maximalIdeal_pow_mvPowerSeries_fin2_iff.mp hw
  rw [MvPowerSeries.order_mul, hx_ord] at hord2
  rw [← pow_one (maximalIdeal (MvPowerSeries (Fin 2) k)),
    mem_maximalIdeal_pow_mvPowerSeries_fin2_iff]
  cases ho : w.order with
  | top => exact le_top
  | coe c =>
    rw [ho] at hord2; have : 2 ≤ 1 + c := by exact_mod_cast hord2
    exact Nat.cast_le.mpr (by omega)

private lemma exists_syzygyD2_of_syzygyD1_eq_zero {k : Type u} [Field k] :
    ∀ {j : ℕ}, ∀ u : Fin (j + 1) → MvPowerSeries (Fin 2) k, syzygyD1 k j u = 0 →
      (∀ i : Fin (j + 1), u i ∈ maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2) →
      ∃ w : Fin j → MvPowerSeries (Fin 2) k,
        syzygyD2 k j w = u ∧ ∀ m : Fin j, w m ∈ maximalIdeal (MvPowerSeries (Fin 2) k) := by
  let S := MvPowerSeries (Fin 2) k; let 𝔫 := maximalIdeal S
  let x : S := MvPowerSeries.X 0; let y : S := MvPowerSeries.X 1
  have hx_prime : Prime x := MvPowerSeries.prime_X k (0 : Fin 2)
  have hx_ndvd_y : ¬ x ∣ y := fun hdvd ↦
    MvPowerSeries.X_notMem_span_X_of_ne (R := k) (by decide : (1 : Fin 2) ≠ 0)
      (Ideal.mem_span_singleton.mpr hdvd)
  intro j; induction j with
  | zero =>
    intro u hu0 _
    rw [syzygyD1_apply, Fin.sum_univ_one] at hu0
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, one_mul] at hu0
    exact ⟨0, funext fun i ↦ by rw [Fin.eq_zero i, map_zero]; exact hu0.symm, fun m ↦ Fin.elim0 m⟩
  | succ j ih =>
    intro u hu0 hu2
    rw [syzygyD1_apply, Fin.sum_univ_castSucc] at hu0
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, one_mul] at hu0
    have hsum_factor : (∑ i : Fin (j + 1), (x ^ (j + 1 - i.1) * y ^ i.1) * u i.castSucc) =
        x * ∑ i : Fin (j + 1), (x ^ (j - i.1) * y ^ i.1) * u i.castSucc := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show j + 1 - i.1 = (j - i.1) + 1 by have := i.2; omega, pow_succ]; ring
    change (∑ i : Fin (j + 1), (x ^ (j + 1 - i.1) * y ^ i.1) * u i.castSucc) +
      y ^ (j + 1) * u (Fin.last (j + 1)) = 0 at hu0
    rw [hsum_factor] at hu0
    have hdvd_ylast : x ∣ y ^ (j + 1) * u (Fin.last (j + 1)) :=
      ⟨-(∑ i : Fin (j + 1), (x ^ (j - i.1) * y ^ i.1) * u i.castSucc), by linear_combination hu0⟩
    obtain ⟨wLast, hwLast⟩ := (hx_prime.dvd_or_dvd hdvd_ylast).resolve_left
      (fun hdvd ↦ hx_ndvd_y (hx_prime.dvd_of_dvd_pow hdvd))
    have hwLast_mem : wLast ∈ 𝔫 :=
      mem_maximalIdeal_of_mul_X0_mem_sq (hwLast ▸ hu2 (Fin.last (j + 1)))
    have hcancel : (∑ i : Fin (j + 1), (x ^ (j - i.1) * y ^ i.1) * u i.castSucc) +
        y ^ (j + 1) * wLast = 0 :=
      mul_left_cancel₀ hx_prime.ne_zero (by
        rw [mul_zero, ← hu0, mul_add, mul_left_comm x _ wLast, ← hwLast])
    let u' : Fin (j + 1) → S := fun i ↦
      if i = Fin.last j then u i.castSucc + y * wLast else u i.castSucc
    have hu'_d1 : syzygyD1 k j u' = 0 := by
      rw [syzygyD1_apply]; refine Eq.trans ?_ hcancel
      conv_lhs => rw [Fin.sum_univ_castSucc]
      conv_rhs => arg 1; rw [Fin.sum_univ_castSucc]
      rw [show (∑ i : Fin j, (x ^ (j - i.castSucc.1) * y ^ i.castSucc.1) * u' i.castSucc) =
          ∑ i : Fin j, (x ^ (j - i.castSucc.1) * y ^ i.castSucc.1) * u i.castSucc.castSucc from
        Finset.sum_congr rfl fun i _ ↦ by simp [u', Fin.castSucc_ne_last i]]
      simp only [u', ite_true, Fin.val_last, Nat.sub_self, pow_zero, one_mul]; rw [pow_succ]; ring
    have hu'_mem2 : ∀ i : Fin (j + 1), u' i ∈ 𝔫 ^ 2 := fun i ↦ by
      dsimp [u']; split_ifs
      · exact Ideal.add_mem _ (hu2 i.castSucc) (by
          rw [sq]; exact Ideal.mul_mem_mul (MvPowerSeries.X_mem_maximalIdeal k 1) hwLast_mem)
      · exact hu2 i.castSucc
    obtain ⟨w', hw'_eq, hw'_mem⟩ := ih u' hu'_d1 hu'_mem2
    refine ⟨Fin.snoc (α := fun _ ↦ S) w' wLast, funext fun i ↦ ?_, fun m ↦ ?_⟩
    · rw [syzygyD2_apply]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨p, rfl⟩ | rfl
      · have hp1_lt : p.castSucc.1 < j + 1 := p.2
        have hprev_eq : (if h : 1 ≤ p.castSucc.1 then (MvPowerSeries.X 0 : S) *
              Fin.snoc (α := fun _ ↦ S) w' wLast ⟨p.castSucc.1 - 1, by omega⟩ else 0) =
            (if h : 1 ≤ p.1 then (MvPowerSeries.X 0 : S) * w' ⟨p.1 - 1, by omega⟩ else 0) := by
          by_cases hp1 : 1 ≤ p.1
          · rw [dite_eq_left (by simpa using hp1), dite_eq_left hp1,
              show (⟨p.castSucc.1 - 1, by omega⟩ : Fin (j + 1)) =
                (⟨p.1 - 1, by omega⟩ : Fin j).castSucc from Fin.ext (by simp), Fin.snoc_castSucc]
          · rw [dite_eq_right (by simpa using hp1), dite_eq_right hp1]
        have hd2_p := congrFun hw'_eq p; rw [syzygyD2_apply] at hd2_p
        rw [dite_eq_left hp1_lt, hprev_eq,
          show (⟨p.castSucc.1, hp1_lt⟩ : Fin (j + 1)) = p from Fin.ext rfl]
        rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc]; simp only [u', Fin.castSucc_ne_last q, ite_false,
            Fin.val_castSucc, q.2, dite_true] at hd2_p; exact hd2_p
        · simp only [Fin.snoc_last]; simp only [Fin.val_last, lt_self_iff_false, dite_false,
            zero_add, u', ite_true] at hd2_p ⊢; linear_combination hd2_p
      · rw [dite_eq_right (by simp), dite_eq_left (by simp), zero_add,
          show (⟨(Fin.last (j + 1)).1 - 1, by simp⟩ : Fin (j + 1)) = Fin.last j from
            Fin.ext (by simp), Fin.snoc_last]; exact hwLast.symm
    · rcases Fin.eq_castSucc_or_eq_last m with ⟨q, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact hw'_mem q
      · rw [Fin.snoc_last]; exact hwLast_mem

private lemma depth_mvPowerSeries_fin2_eq_two (k : Type u) [Field k] :
    IsLocalRing.depth (ModuleCat.of (MvPowerSeries (Fin 2) k) (MvPowerSeries (Fin 2) k)) = 2 := by
  have hdimS : ringKrullDim (MvPowerSeries (Fin 2) k) = 2 :=
    (MvPowerSeries.ringKrullDim_fin_of_field k 2).trans Nat.cast_ofNat
  have hcm := (TauCeti.IsRegularLocalRing.isCohenMacaulay (R := MvPowerSeries (Fin 2) k)).depth_eq
  rw [Module.supportDim_self_eq_ringKrullDim, hdimS] at hcm; exact WithBot.coe_eq_coe.mp hcm

private lemma auslanderDelta_hypersurface_eq_zero_of_lt {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {j : ℕ} (hj1 : 1 ≤ j) (hje : j < e) :
    auslanderDelta (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
      ((MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ⧸
        maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ j) = 0 := by
  let S := MvPowerSeries (Fin 2) k; let 𝔫 := maximalIdeal S
  let R := S ⧸ Ideal.span {f}; let 𝔪 := maximalIdeal R; let π : S →+* R := Ideal.Quotient.mk _
  let x : S := MvPowerSeries.X 0; let y : S := MvPowerSeries.X 1
  obtain ⟨_, hf_ne⟩ := mem_maximalIdeal_and_ne_zero_of_maximalOrder_eq he hf
  have hf_ord : f.order = (e : ℕ∞) := (maximalOrder_mvPowerSeries_fin2_eq_iff he).mp hf
  obtain ⟨v, hv_eq, hv_ord⟩ := exists_fin2_monomial_mul_decomp (hf_ord ▸ Nat.cast_le.mpr hje.le)
  have hf_d1 : syzygyD1 k j v = f := by rw [syzygyD1_apply, hv_eq]
  have hv_mem : ∀ i : Fin (j + 1), v i ∈ 𝔫 := fun i ↦ by
    change v i ∈ maximalIdeal S
    rw [← pow_one (maximalIdeal S), mem_maximalIdeal_pow_mvPowerSeries_fin2_iff]
    refine (Nat.cast_le.mpr (by omega : 1 ≤ e - j)).trans (hv_ord (e - j) ?_ i)
    rw [hf_ord]; exact Nat.cast_le.mpr (by omega)
  let cVec : Fin (j + 1) → Fin (j + 1) → S := fun idx i ↦
    (if i = idx then f else 0) - (x ^ (j - idx.1) * y ^ idx.1) * v i
  have hc_d1 : ∀ idx : Fin (j + 1), syzygyD1 k j (cVec idx) = 0 := fun idx ↦ by
    rw [syzygyD1_apply]; simp only [cVec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ idx]; simp only [Finset.mem_univ, ite_true]
    rw [show (∑ i : Fin (j + 1),
        (x ^ (j - i.1) * y ^ i.1) * ((x ^ (j - idx.1) * y ^ idx.1) * v i)) =
      (x ^ (j - idx.1) * y ^ idx.1) * syzygyD1 k j v by
      rw [syzygyD1_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hf_d1, sub_self]
  have hc_mem2 : ∀ (idx i : Fin (j + 1)), cVec idx i ∈ 𝔫 ^ 2 := fun idx i ↦ by
    refine Ideal.sub_mem _ ?_ ?_
    · split_ifs
      · change f ∈ maximalIdeal S ^ 2
        rw [mem_maximalIdeal_pow_mvPowerSeries_fin2_iff, hf_ord]; exact Nat.cast_le.mpr (by omega)
      · exact zero_mem _
    · rw [sq]
      exact Ideal.mul_mem_mul (Ideal.pow_le_self (by omega)
        (monomial_fin2_mem_maximalIdeal_pow j idx)) (hv_mem i)
  choose bVec hbVec_eq _ using fun idx : Fin (j + 1) ↦
    exists_syzygyD2_of_syzygyD1_eq_zero (cVec idx) (hc_d1 idx) (hc_mem2 idx)
  let M₀ : Type u := S × (Fin j → S)
  let BMap : (Fin (j + 1) → S) →ₗ[S] (Fin j → S) :=
    ∑ idx : Fin (j + 1), (LinearMap.proj idx).smulRight (bVec idx)
  let Φ : M₀ →ₗ[S] (Fin (j + 1) → S) := (LinearMap.fst S S (Fin j → S)).smulRight v +
    (syzygyD2 k j).comp (LinearMap.snd S S (Fin j → S))
  let Ψ : (Fin (j + 1) → S) →ₗ[S] M₀ := LinearMap.prod (syzygyD1 k j) BMap
  have hΦΨ : ∀ u : Fin (j + 1) → S, Φ (Ψ u) = f • u := fun u ↦ by
    funext i
    rw [show Ψ u = (syzygyD1 k j u, ∑ idx : Fin (j + 1), u idx • bVec idx) from
      Prod.ext rfl (by change BMap u = _; dsimp only [BMap]; rw [LinearMap.sum_apply]; rfl)]
    change syzygyD1 k j u * v i + syzygyD2 k j (∑ idx, u idx • bVec idx) i = f * u i
    rw [map_sum, Finset.sum_apply]; simp only [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
      hbVec_eq, cVec]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i]; simp only [Finset.mem_univ, ite_true]
    rw [show (∑ idx : Fin (j + 1), u idx * ((x ^ (j - idx.1) * y ^ idx.1) * v i)) =
        syzygyD1 k j u * v i by
      rw [syzygyD1_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hΨ_inj : Function.Injective Ψ := (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
    have hfu : f • u = 0 := by rw [← hΦΨ u, hu, map_zero]
    funext i; exact (mul_eq_zero.mp (congrFun hfu i)).resolve_left hf_ne
  have hΨΦ : ∀ z : M₀, Ψ (Φ z) = f • z := fun ⟨r, w⟩ ↦ by
    have h1 : syzygyD1 k j (Φ (r, w)) = f * r := by
      change syzygyD1 k j (r • v + syzygyD2 k j w) = f * r
      rw [map_add, LinearMap.map_smul, hf_d1, syzygyD1_comp_syzygyD2, smul_eq_mul, add_zero,
        mul_comm]
    have hfst0 : (Ψ (Φ (r, w)) - f • (r, w)).1 = 0 := by
      change syzygyD1 k j (Φ (r, w)) - f * r = 0; rw [h1, sub_self]
    have hsnd0 : (Ψ (Φ (r, w)) - f • (r, w)).2 = 0 := by
      apply syzygyD2_injective j; rw [map_zero]
      have h0 : Φ (0, (Ψ (Φ (r, w)) - f • (r, w)).2) = 0 := by
        rw [show ((0 : S), (Ψ (Φ (r, w)) - f • (r, w)).2) = Ψ (Φ (r, w)) - f • (r, w) from
          Prod.ext hfst0.symm rfl, map_sub, hΦΨ, LinearMap.map_smul, sub_self]
      change (0 : S) • v + syzygyD2 k j (Ψ (Φ (r, w)) - f • (r, w)).2 = 0 at h0
      rwa [zero_smul, zero_add] at h0
    exact sub_eq_zero.mp (Prod.ext hfst0 hsnd0)
  have hΦ_mem : ∀ (z : M₀) (i : Fin (j + 1)), Φ z i ∈ 𝔫 := fun ⟨r, w⟩ i ↦ by
    change r * v i + syzygyD2 k j w i ∈ 𝔫
    refine Ideal.add_mem 𝔫 (Ideal.mul_mem_left _ r (hv_mem i)) ?_
    rw [syzygyD2_apply]; refine Ideal.add_mem 𝔫 ?_ ?_
    · split_ifs
      · exact Ideal.mul_mem_right _ _ (𝔫.neg_mem (MvPowerSeries.X_mem_maximalIdeal k 1))
      · exact zero_mem _
    · split_ifs
      · exact Ideal.mul_mem_right _ _ (MvPowerSeries.X_mem_maximalIdeal k 0)
      · exact zero_mem _
  let K : Submodule S M₀ := LinearMap.range Ψ; let Y : Type u := M₀ ⧸ K
  have htor : Module.IsTorsionBySet S Y (Ideal.span {f}) := fun q aSub ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective K q
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp aSub.2
    change aSub.1 • K.mkQ z = 0
    rw [hc, ← LinearMap.map_smul, mul_comm f c, mul_smul, ← hΨΦ z, ← LinearMap.map_smul,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨c • Φ z, rfl⟩
  let _ : Module R Y := htor.module
  have : IsScalarTower S R Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite R Y := Module.Finite.of_restrictScalars_finite S R Y
  have : Nontrivial (Fin (j + 1) → S) := Function.nontrivial
  have : Nontrivial M₀ := ⟨⟨(0, 0), (1, 0), fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩⟩
  have h1_le_depthY : 1 ≤ IsLocalRing.depth (ModuleCat.of R Y) := by
    rw [← IsLocalRing.depth_eq_depth_of_surjective (R := S) (T := R) Ideal.Quotient.mk_surjective]
    have hineq := IsLocalRing.depth_min_snd_fst_sub_one_le_trd_of_exact Ψ K.mkQ
      (fun z ↦ by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl) hΨ_inj
      (Submodule.mkQ_surjective K)
    rw [(IsLocalRing.depth_eq_depth_self_of_free M₀).trans (depth_mvPowerSeries_fin2_eq_two k),
      (IsLocalRing.depth_eq_depth_self_of_free (Fin (j + 1) → S)).trans
        (depth_mvPowerSeries_fin2_eq_two k)] at hineq
    exact le_trans (by decide : (1 : ℕ∞) ≤ min 2 (2 - 1)) hineq
  have hY_MCM : Module.IsMaximalCohenMacaulay R Y := ⟨inferInstance,
    (ringKrullDim_hypersurface_eq_one he hf).trans_le (WithBot.coe_le_coe.mpr h1_le_depthY)⟩
  have hY_noFree : HasNoFreeDirectSummand R Y := by
    rw [hasNoFreeDirectSummand_iff]; rintro ⟨p, s, hps⟩
    have hp1 : p (s 1) = 1 := LinearMap.congr_fun hps 1
    obtain ⟨sTilde, hsTilde⟩ := Submodule.Quotient.mk_surjective K (s 1)
    let pS : M₀ →ₗ[S] R := (p.restrictScalars S).comp K.mkQ
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (pS (1, 0))
    choose aVec haVec using fun m : Fin j ↦ Ideal.Quotient.mk_surjective (pS (0, Pi.single m 1))
    let pTilde : M₀ →ₗ[S] S := a₀ • LinearMap.fst S S (Fin j → S) +
      ∑ m : Fin j, aVec m • ((LinearMap.proj m).comp (LinearMap.snd S S (Fin j → S)))
    have hpTilde_lift : ∀ z : M₀, π (pTilde z) = pS z := fun ⟨r, w⟩ ↦ by
      conv_rhs => rw [show (r, w) = r • ((1 : S), (0 : Fin j → S)) +
          ∑ m : Fin j, w m • ((0 : S), Pi.single m (1 : S)) from Prod.ext
        (by simp [Prod.fst_sum]) (funext fun _ ↦ by
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])]
      rw [map_add, LinearMap.map_smul, map_sum, ← ha₀]
      have hlhs : pTilde (r, w) = a₀ * r + ∑ m : Fin j, aVec m * w m := by
        dsimp only [pTilde]
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
        rfl
      rw [hlhs, map_add, map_mul, map_sum]; simp only [LinearMap.map_smul, ← haVec]
      exact congrArg₂ (· + ·) (mul_comm (π a₀) (π r))
        (Finset.sum_congr rfl fun m _ ↦ by rw [map_mul]; exact mul_comm (π (aVec m)) (π (w m)))
    have hs_not_mem : pTilde sTilde ∉ 𝔫 := fun hmem ↦ by
      have hπ1 : π (pTilde sTilde - 1) = 0 := by
        rw [map_sub, map_one, hpTilde_lift]; change p (Submodule.Quotient.mk sTilde) - 1 = 0
        rw [hsTilde, hp1, sub_self]
      have hsub_mem : pTilde sTilde - 1 ∈ 𝔫 := ((Ideal.span_singleton_le_iff_mem _).mpr
        (mem_maximalIdeal_and_ne_zero_of_maximalOrder_eq he hf).1)
        (Ideal.Quotient.eq_zero_iff_mem.mp hπ1)
      exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _
        (by have := 𝔫.sub_mem hmem hsub_mem; rwa [sub_sub_cancel] at this) isUnit_one)
    choose qVec hqVec using fun idx : Fin (j + 1) ↦ by
      have h0 : π (pTilde (Ψ (Pi.single idx 1))) = 0 := by
        rw [hpTilde_lift]; change p (K.mkQ (Ψ (Pi.single idx 1))) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr ⟨Pi.single idx 1, rfl⟩,
          map_zero]
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hΨ_div : ∀ u : Fin (j + 1) → S,
        pTilde (Ψ u) = f * ∑ idx : Fin (j + 1), u idx * qVec idx := fun u ↦ by
      conv_lhs => rw [show u = ∑ idx : Fin (j + 1), u idx • Pi.single idx (1 : S) from
        funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, hqVec idx]; ring
    have hf_eq : f * pTilde sTilde = f * ∑ idx : Fin (j + 1), Φ sTilde idx * qVec idx := by
      rw [← smul_eq_mul, ← pTilde.map_smul, ← hΨΦ, hΨ_div]
    exact hs_not_mem ((mul_left_cancel₀ hf_ne hf_eq) ▸ Ideal.sum_mem _ fun idx _ ↦
      Ideal.mul_mem_right _ _ (hΦ_mem sTilde idx))
  let g₀ : M₀ →ₗ[S] R ⧸ 𝔪 ^ j := ((𝔪 ^ j).mkQ.restrictScalars S).comp
    ((Ideal.span {f}).mkQ.comp (LinearMap.fst S S (Fin j → S)))
  have hK_le_ker : K ≤ LinearMap.ker g₀ := by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]; change (𝔪 ^ j).mkQ (π (syzygyD1 k j u)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change π (syzygyD1 k j u) ∈ maximalIdeal (S ⧸ Ideal.span {f}) ^ j
    rw [maximalIdeal_hypersurface_eq_map, ← Ideal.map_pow]; refine Ideal.mem_map_of_mem π ?_
    rw [syzygyD1_apply]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (monomial_fin2_mem_maximalIdeal_pow j i)
  let gS : Y →ₗ[S] R ⧸ 𝔪 ^ j := Submodule.liftQ K g₀ hK_le_ker
  let gR : Y →ₗ[R] R ⧸ 𝔪 ^ j :=
    { toFun := gS, map_add' := gS.map_add,
      map_smul' := fun rbar yElem ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective rbar; exact gS.map_smul s yElem }
  exact auslanderDelta_eq_zero_of_surjective hY_MCM hY_noFree gR fun q ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (𝔪 ^ j) q
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r; exact ⟨K.mkQ (s, 0), rfl⟩

private lemma auslanderDelta_hypersurface_pow_eq_one {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    auslanderDelta (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
      ((MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ⧸
        maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ e) = 1 := by
  let S := MvPowerSeries (Fin 2) k; let 𝔫 := maximalIdeal S
  let R := S ⧸ Ideal.span {f}; let 𝔪 := maximalIdeal R; let π : S →+* R := Ideal.Quotient.mk _
  obtain ⟨hf_mem_e, hf_notMem_succ⟩ := (maximalOrder_eq_iff_of_one_le he).mp hf
  rcases eq_or_lt_of_le he with rfl | he2
  · have : IsRegularLocalRing R := TauCeti.IsRegularLocalRing.quotient_span_singleton
      (pow_one (maximalIdeal S) ▸ hf_mem_e) hf_notMem_succ
    exact auslanderDelta_quotient_maximalIdeal_pow_of_isRegularLocalRing R le_rfl
  · rw [← auslanderDelta_quotient_maximalIdeal_pow_pos_iff]; by_contra hnot
    have h0 : auslanderDelta R (R ⧸ 𝔪 ^ e) = 0 := by
      have hle1 := auslanderDelta_quotient_maximalIdeal_pow_le_one (R := R) e
      have hpos_not : ¬ 0 < auslanderDelta R (R ⧸ 𝔪 ^ e) := hnot; omega
    rcases h0 ▸ isAuslanderDeltaPresentation_auslanderDelta (R := R) (R ⧸ 𝔪 ^ e) with
      ⟨X, iGX, iMX, ⟨hXMCM, hXNoFree⟩, fPres, hfPres⟩
    let πX : X →ₗ[R] R ⧸ 𝔪 ^ e := fPres.comp (LinearMap.inl R X (Fin 0 → R))
    have hπX_surj : Function.Surjective πX := fun q ↦ by
      obtain ⟨⟨x, v⟩, hxv⟩ := hfPres q; rw [Subsingleton.elim v 0] at hxv; exact ⟨x, hxv⟩
    have : Nontrivial (R ⧸ 𝔪 ^ e) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self (by omega)))
    have : Nontrivial X := hπX_surj.nontrivial; have : Module.Finite R X := hXMCM.finite
    let _ : Module S X := Module.compHom X (algebraMap S R)
    have : IsScalarTower S R X := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : Module.Finite S R :=
      Module.Finite.of_surjective (Algebra.linearMap S R) Ideal.Quotient.mk_surjective
    have : Module.Finite S X := Module.Finite.trans R X
    have hdepthX_S : IsLocalRing.depth (ModuleCat.of S X) = 1 :=
      (IsLocalRing.depth_eq_depth_of_surjective (R := S) (T := R)
        Ideal.Quotient.mk_surjective).trans (WithBot.coe_eq_coe.mp
          (hXMCM.depth_eq_ringKrullDim.trans (ringKrullDim_hypersurface_eq_one he hf)))
    have hAB := ModuleCat.projectiveDimension_add_depth_eq_depth (ModuleCat.of S X)
      (IsRegularLocalRing.projectiveDimension_ne_top (R := S) (M := X))
    rw [hdepthX_S, show (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) = 2 from
      WithBot.coe_eq_coe.mpr (depth_mvPowerSeries_fin2_eq_two k)] at hAB
    have hpdX : projectiveDimension (ModuleCat.of S X) = 1 :=
      ENat.WithBot.add_one_cancel.mp (hAB.trans one_add_one_eq_two.symm)
    let m := Module.finrank (ResidueField S) (ResidueField S ⊗[S] X)
    obtain ⟨qMap, hq_surj, _⟩ :=
      TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul S X
    let K := LinearMap.ker qMap
    have hX_not_proj : ¬ Module.Projective S X := fun hproj ↦ by
      have : Projective (ModuleCat.of S X) := (IsProjective.iff_projective X).mp hproj
      have hle0 := Projective.projectiveDimension_le_zero (ModuleCat.of S X)
      rw [hpdX] at hle0; exact absurd hle0 (by norm_cast)
    have hpK : projectiveDimension (ModuleCat.of S K) = (0 : ℕ) := by
      rw [← ENat.WithBot.add_one_cancel, qMap.projectiveDimension_ker_add_one hq_surj hX_not_proj,
        hpdX]; norm_cast
    have : Projective (ModuleCat.of S K) :=
      ((projectiveDimension_eq_zero_iff _).mp (by exact_mod_cast hpK)).1
    have : Module.Projective S K := (IsProjective.iff_projective K).mpr inferInstance
    have : Module.Finite S K := Module.IsNoetherian.finite S K
    have : Module.Free S K := Module.free_of_flat_of_isLocalRing
    let bK := Module.Free.chooseBasis S K
    have : Fintype (Module.Free.ChooseBasisIndex S K) := Module.Free.ChooseBasisIndex.fintype S K
    let m' := Fintype.card (Module.Free.ChooseBasisIndex S K)
    let eK : (Fin m' → S) ≃ₗ[S] K := (bK.reindex (Fintype.equivFin _)).equivFun.symm
    let ι : (Fin m' → S) →ₗ[S] (Fin m → S) := K.subtype.comp eK.toLinearMap
    have hι_inj : Function.Injective ι := K.subtype_injective.comp eK.injective
    have hf_kill : ∀ u : Fin m → S, f • u ∈ K := fun u ↦ by
      rw [LinearMap.mem_ker, qMap.map_smul, ← algebraMap_smul R, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), zero_smul]
    let Ψ : (Fin m → S) →ₗ[S] (Fin m' → S) := eK.symm.toLinearMap.comp
      ((f • (LinearMap.id : (Fin m → S) →ₗ[S] (Fin m → S))).codRestrict K hf_kill)
    have hιΨ : ∀ u : Fin m → S, ι (Ψ u) = f • u := fun u ↦ by simp [ι, Ψ]
    have hΨι : ∀ w : Fin m' → S, Ψ (ι w) = f • w := fun w ↦ hι_inj (by rw [hιΨ, LinearMap.map_smul])
    have hΨ_mem : ∀ (u : Fin m → S) (i : Fin m'), Ψ u i ∈ 𝔫 := fun u i ↦ by
      by_contra hnot_mem
      have hu_unit : IsUnit (Ψ u i) := notMem_maximalIdeal.mp hnot_mem
      let lam₀ : (Fin m → S) →ₗ[S] R := (Algebra.linearMap S R).comp ((LinearMap.proj i).comp Ψ)
      have hker_le : K ≤ LinearMap.ker lam₀ := fun z hz ↦ by
        rw [LinearMap.mem_ker, ← (by simp [ι] : ι (eK.symm ⟨z, hz⟩) = z)]
        change algebraMap S R (Ψ (ι (eK.symm ⟨z, hz⟩)) i) = 0
        rw [hΨι, Pi.smul_apply, smul_eq_mul, map_mul, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), zero_mul]
      let pS : X →ₗ[S] R := (Submodule.liftQ K lam₀ hker_le).comp
        (LinearMap.quotKerEquivOfSurjective qMap hq_surj).symm.toLinearMap
      let pR : X →ₗ[R] R :=
        { toFun := pS, map_add' := pS.map_add,
          map_smul' := fun rbar xElem ↦ by
            obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective rbar; exact pS.map_smul s xElem }
      have hp_qu : pR (qMap u) = algebraMap S R (Ψ u i) := by
        change Submodule.liftQ K lam₀ hker_le
          ((LinearMap.quotKerEquivOfSurjective qMap hq_surj).symm (qMap u)) = _
        have hsymm : (LinearMap.quotKerEquivOfSurjective qMap hq_surj).symm (qMap u) = K.mkQ u :=
          (LinearEquiv.symm_apply_eq (LinearMap.quotKerEquivOfSurjective qMap hq_surj)).mpr rfl
        rw [hsymm]; rfl
      have hp_mem_max : pR (qMap u) ∈ 𝔪 :=
        (hasNoFreeDirectSummand_iff_traceIdeal_le_maximalIdeal.mp hXNoFree)
          (Module.apply_mem_traceIdeal pR (qMap u))
      rw [hp_qu] at hp_mem_max
      exact notMem_maximalIdeal.mpr (hu_unit.map (algebraMap S R)) hp_mem_max
    let θ : (Fin m → S) →ₗ[S] R ⧸ 𝔪 ^ e := (πX.restrictScalars S).comp qMap
    obtain ⟨u₀, hu₀⟩ := (hπX_surj.comp hq_surj) 1
    choose rBasis hrBasis using fun j : Fin m ↦
      Submodule.Quotient.mk_surjective (𝔪 ^ e) (θ (Pi.single j 1))
    choose sBasis hsBasis using fun j : Fin m ↦ Ideal.Quotient.mk_surjective (rBasis j)
    let L : (Fin m → S) →ₗ[S] S := ∑ j : Fin m, sBasis j • LinearMap.proj j
    have hL_lift : ∀ v : Fin m → S, (𝔪 ^ e).mkQ (π (L v)) = θ v := fun v ↦ by
      conv_rhs => rw [show v = ∑ j : Fin m, v j • Pi.single j (1 : S) from
        funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, map_sum, map_mul, LinearMap.map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (π (sBasis j)) (π (v j)), show π (sBasis j) = rBasis j from hsBasis j]
      change (𝔪 ^ e).mkQ (π (v j) • rBasis j) = π (v j) • θ (Pi.single j 1)
      rw [LinearMap.map_smul, Submodule.mkQ_apply, hrBasis j]
    have mem_pow_of_mkQ_eq_zero : ∀ s : S, (𝔪 ^ e).mkQ (π s) = 0 → s ∈ 𝔫 ^ e := fun s hs0 ↦ by
      obtain ⟨q, hq⟩ := (mk_mem_maximalIdeal_pow_hypersurface_iff s e).mp
        ((Submodule.Quotient.mk_eq_zero _).mp hs0)
      have hadd := (𝔫 ^ e).add_mem hq (Ideal.mul_mem_right q _ hf_mem_e)
      rwa [sub_add_cancel] at hadd
    have hLu0_unit : IsUnit (L u₀) := notMem_maximalIdeal.mp fun hmem ↦ by
      have hsub_e : L u₀ - 1 ∈ 𝔫 ^ e := mem_pow_of_mkQ_eq_zero (L u₀ - 1) (by
        rw [map_sub, map_one, map_sub, hL_lift u₀]; change θ u₀ - 1 = 0
        rw [show θ u₀ = 1 from hu₀, sub_self])
      exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _
        (by have := 𝔫.sub_mem hmem (Ideal.pow_le_self (by omega) hsub_e)
            rwa [sub_sub_cancel] at this) isUnit_one)
    have hLι_mem : ∀ w : Fin m' → S, L (ι w) ∈ 𝔫 ^ e := fun w ↦
      mem_pow_of_mkQ_eq_zero (L (ι w)) ((hL_lift (ι w)).trans <| by
        change πX (qMap (eK w).1) = 0; rw [LinearMap.mem_ker.mp (eK w).2, map_zero])
    have hfLu0_mem : f * L u₀ ∈ 𝔫 ^ (e + 1) := by
      rw [show f * L u₀ = L (ι (Ψ u₀)) by rw [hιΨ, L.map_smul, smul_eq_mul],
        show Ψ u₀ = ∑ i : Fin m', Ψ u₀ i • Pi.single i (1 : S) from
          funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, pow_succ']
      exact Ideal.mul_mem_mul (hΨ_mem u₀ i) (hLι_mem (Pi.single i 1))
    obtain ⟨uUnit, huUnit⟩ := hLu0_unit
    have hmul := (𝔫 ^ (e + 1)).mul_mem_right (↑uUnit⁻¹ : S) hfLu0_mem
    rw [← huUnit, mul_assoc, Units.mul_inv, mul_one] at hmul; exact hf_notMem_succ hmul

/-- For `[Field k]`, `1 ≤ e`, and `maximalOrder S f = e`, `k⟦x, y⟧ ⧸ (f)` has finite Auslander
index equal to `e`. -/
theorem hasFiniteAuslanderIndex_and_eq_hypersurface {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    HasFiniteAuslanderIndex (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ∧
      auslanderIndex (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) = e :=
  (auslanderIndex_eq_iff he).mpr ⟨auslanderDelta_hypersurface_pow_eq_one he hf,
    fun _ hm1 hme ↦ auslanderDelta_hypersurface_eq_zero_of_lt he hf hm1 hme⟩

/-- Every one-dimensional bivariate power-series hypersurface `k⟦x, y⟧ ⧸ (f)` (`1 ≤ e`,
`maximalOrder S f = e`) has finite Auslander index. -/
theorem hasFiniteAuslanderIndex_hypersurface {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    HasFiniteAuslanderIndex (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) :=
  (hasFiniteAuslanderIndex_and_eq_hypersurface he hf).1

/-- Auslander index formula `auslanderIndex (k⟦x, y⟧ ⧸ (f)) = e` for `1 ≤ e` and
`maximalOrder S f = e`. -/
theorem auslanderIndex_hypersurface_eq {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] :
    auslanderIndex (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) = e :=
  (hasFiniteAuslanderIndex_and_eq_hypersurface he hf).2

/-- Equality between `auslanderIndex R` and `Module.finrank k ((maximalIdeal R).GradedPiece m)`
(`m ≥ e`) for `R = k⟦x, y⟧ ⧸ (f)`. -/
theorem auslanderIndex_hypersurface_eq_finrank_gradedPiece {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})] {m : ℕ} (hm : e ≤ m) :
    auslanderIndex (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) =
      Module.finrank k ((maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})).GradedPiece m) :=
  (auslanderIndex_hypersurface_eq he hf).trans (finrank_gradedPiece_hypersurface_eq he hf hm).symm

end DingHypersurfaceIndex

end Papers.arxiv_2308_14932
