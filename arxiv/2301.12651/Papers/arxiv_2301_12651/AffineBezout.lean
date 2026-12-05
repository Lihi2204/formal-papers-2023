module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bharadwaj, Serkan Hoşten, "Complex
   Critical Points of Deep Linear Neural Networks", arXiv:2301.12651 (v1),
   https://arxiv.org/abs/2301.12651v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBezout
public import PaperLib.AlgebraicGeometry.Variety.Constructible
public import PaperLib.RingTheory.Jacobian.Smoothness
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Constructible
public import TauCeti.Analysis.Calculus.Sard.EqualDimension
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.KrullDimension.Quotient

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Topology.Constructible.Basic

/-!
# Affine Bézout Bounds, Zariski-Open Extraction, and Holomorphic Sard Bridges

This module provides the affine algebraic-geometry, measure-theoretic, and holomorphic Sard
infrastructure used to bound isolated critical points of deep linear neural network loss functions
in `arXiv:2301.12651v1`:

## Main declarations

- `Papers.arxiv_2301_12651.ringKrullDim_quotient_le_zero_of_det_ne_zero`:
  if a square polynomial system `g : Fin M → MvPolynomial (Fin M) K` over an algebraically closed
  field `K` has invertible Jacobian at every solution in `D(u)`, then the localized quotient
  `Localization.Away u ⧸ I` has Krull dimension `≤ 0`.
- `Papers.arxiv_2301_12651.exists_notMem_biUnion_proper_subspace`:
  subspace avoidance for finitely many proper `K`-subspaces over an infinite field `K`.
- `Papers.arxiv_2301_12651.finite_and_ncard_zeroLocus_le_pow` and
  `Papers.arxiv_2301_12651.finite_and_ncard_zeroLocus_le_pow_of_det_ne_zero`:
  universal affine Bézout finiteness and degree bound `≤ D ^ M` for solutions in `D(u)` via
  inductive subspace-avoidance linear combinations and `card_minimalPrimes_le_bezout`.
- `Papers.arxiv_2301_12651.exists_poly_ne_zero_subset_of_isConstructible_dense` and
  `Papers.arxiv_2301_12651.exists_poly_ne_zero_subset_of_isConstructible_vanishingIdeal_eq_bot`:
  extracts a basic open nonvanishing locus `D(Q) ⊆ S` from a dense Zariski-constructible set.
- `Papers.arxiv_2301_12651.exists_real_poly_ne_zero_iff_eval_complex` and
  `Papers.arxiv_2301_12651.exists_real_eval_ne_zero_of_ne_zero`:
  constructs a nonzero real polynomial `QR = rePoly ^ 2 + imPoly ^ 2` tracking nonvanishing of a
  complex polynomial `Q ≠ 0` on real points.
- `Papers.arxiv_2301_12651.addHaar_nonvanishing_pos`,
  `Papers.arxiv_2301_12651.addHaar_image_det_eq_zero_within`,
  `Papers.arxiv_2301_12651.addHaar_image_det_eq_zero`,
  `Papers.arxiv_2301_12651.vanishingIdeal_compl_eq_bot_of_addHaar_eq_zero`,
  `Papers.arxiv_2301_12651.dense_compl_of_addHaar_eq_zero`,
  `Papers.arxiv_2301_12651.exists_poly_ne_zero_subset_compl_of_isConstructible`,
  `exists_poly_ne_zero_subset_compl_of_isConstructible_of_addHaar_eq_zero`, and
  `exists_real_poly_ne_zero_subset_compl_of_isConstructible_of_addHaar_eq_zero`:
  additive Haar positivity of Zariski basic opens `D(P)`, holomorphic equal-dimension Sard nullity
  on Jacobian-degenerate loci, and Zariski-dense / real-generic complement extraction.
-/

@[expose] public section

namespace Papers.arxiv_2301_12651

section NondegenerateZeroDimensional

/-- If a square system `g : Fin M → MvPolynomial (Fin M) K` over an algebraically closed field `K`
has invertible Jacobian at every solution in the distinguished open `D(u)`, then the localized
quotient `Localization.Away u ⧸ I` has Krull dimension at most `0`. -/
theorem ringKrullDim_quotient_le_zero_of_det_ne_zero
    {M : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (u : MvPolynomial (Fin M) K) (g : Fin M → MvPolynomial (Fin M) K)
    (hnondeg : ∀ x : Fin M → K, MvPolynomial.eval x u ≠ 0 →
      (∀ j, MvPolynomial.eval x (g j) = 0) → (TauCeti.jacobiMatrixAt g x).det ≠ 0) :
    ringKrullDim (Localization.Away u ⧸
      Ideal.span (Set.range fun j =>
        algebraMap (MvPolynomial (Fin M) K) (Localization.Away u) (g j))) ≤ 0 := by
  classical
  let R := MvPolynomial (Fin M) K
  let L := Localization.Away u
  let I : Ideal L := Ideal.span (Set.range fun j => algebraMap R L (g j))
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff, Ring.krullDimLE_zero_iff]
  intro Pbar hPbar
  let P : Ideal L := Pbar.comap (Ideal.Quotient.mk I)
  have hP_prime : P.IsPrime := Ideal.IsPrime.comap _ (hK := hPbar)
  have hIP : I ≤ P := by
    simpa only [← Ideal.mk_ker (I := I)] using Ideal.ker_le_comap (Ideal.Quotient.mk I)
  obtain ⟨Mmax, hMmax, hPM⟩ := Ideal.exists_le_maximal P hP_prime.ne_top
  let invU : L := IsLocalization.Away.invSelf u
  let gen : Fin (M + 1) → L :=
    Fin.snoc (fun i : Fin M => algebraMap R L (MvPolynomial.X i)) invU
  let φ : MvPolynomial (Fin (M + 1)) K →ₐ[K] L := MvPolynomial.aeval gen
  have hφ_cast : ∀ p : R, φ (MvPolynomial.rename Fin.castSucc p) = algebraMap R L p := by
    intro p
    have heq : φ.comp (MvPolynomial.rename Fin.castSucc) = IsScalarTower.toAlgHom K R L := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ, gen]
      rfl
    exact AlgHom.congr_fun heq p
  have hinv : invU * algebraMap R L u = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf u
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨n, p, hy⟩ := IsLocalization.Away.surj u y
    refine ⟨MvPolynomial.rename Fin.castSucc p * MvPolynomial.X (Fin.last M) ^ n, ?_⟩
    rw [map_mul, map_pow, hφ_cast]
    have hXlast : φ (MvPolynomial.X (Fin.last M)) = invU := by simp [φ, gen]
    rw [hXlast]
    have hmul : (algebraMap R L u) ^ n * invU ^ n = 1 := by
      rw [← mul_pow, IsLocalization.Away.mul_invSelf u, one_pow]
    calc algebraMap R L p * invU ^ n
        = (y * algebraMap R L u ^ n) * invU ^ n := by rw [← hy]
      _ = y * (algebraMap R L u ^ n * invU ^ n) := by ring
      _ = y := by rw [hmul, mul_one]
  let m' : Ideal (MvPolynomial (Fin (M + 1)) K) := Mmax.comap φ.toRingHom
  have hm'_max : m'.IsMaximal := by
    let _ : Field (L ⧸ Mmax) := Ideal.Quotient.field Mmax
    let ψ : MvPolynomial (Fin (M + 1)) K →+* L ⧸ Mmax :=
      (Ideal.Quotient.mk Mmax).comp φ.toRingHom
    have hψ_surj : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hφ_surj
    have hker : RingHom.ker ψ = m' := by
      ext f
      simp [ψ, m', RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective ψ hψ_surj
  obtain ⟨z, hm'⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).mp hm'_max
  let x : Fin M → K := z ∘ Fin.castSucc
  have heval_rename : ∀ p : R,
      MvPolynomial.aeval z (MvPolynomial.rename Fin.castSucc p) = MvPolynomial.eval x p := by
    intro p
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval]
  have hux : MvPolynomial.eval x u ≠ 0 := by
    have hmem_L : φ (MvPolynomial.X (Fin.last M) * MvPolynomial.rename Fin.castSucc u - 1) ∈
        Mmax := by
      have hXlast : φ (MvPolynomial.X (Fin.last M)) = invU := by simp [φ, gen]
      rw [map_sub, map_mul, map_one, hXlast, hφ_cast, hinv, sub_self]
      exact Mmax.zero_mem
    have hmem_m' : MvPolynomial.X (Fin.last M) * MvPolynomial.rename Fin.castSucc u - 1 ∈ m' :=
      hmem_L
    rw [hm', MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem_m'
    simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, heval_rename, sub_eq_zero]
      at hmem_m'
    intro hu0
    rw [hu0, mul_zero] at hmem_m'
    exact zero_ne_one hmem_m'
  have hgx : ∀ j : Fin M, MvPolynomial.eval x (g j) = 0 := by
    intro j
    have hgM : algebraMap R L (g j) ∈ Mmax := hPM (hIP (Ideal.subset_span ⟨j, rfl⟩))
    have hgm' : MvPolynomial.rename Fin.castSucc (g j) ∈ m' := by
      change φ (MvPolynomial.rename Fin.castSucc (g j)) ∈ Mmax
      rwa [hφ_cast]
    rw [hm', MvPolynomial.mem_vanishingIdeal_singleton_iff, heval_rename] at hgm'
    exact hgm'
  have hunder : Mmax.under R = MvPolynomial.pointVanishingIdeal x := by
    ext p
    rw [Ideal.mem_under, MvPolynomial.mem_pointVanishingIdeal_iff, ← hφ_cast]
    change p ∈ (Mmax.comap φ.toRingHom).comap (MvPolynomial.rename Fin.castSucc).toRingHom ↔ _
    change φ (MvPolynomial.rename Fin.castSucc p) ∈ Mmax ↔ _
    have hmem : MvPolynomial.rename Fin.castSucc p ∈ m' ↔ MvPolynomial.eval x p = 0 := by
      rw [hm', MvPolynomial.mem_vanishingIdeal_singleton_iff, heval_rename]
    exact hmem
  have hMmax_eq : Mmax = (MvPolynomial.pointVanishingIdeal x).map (algebraMap R L) := by
    rw [← hunder]
    exact (IsLocalization.map_under (.powers u) L Mmax).symm
  have hdet : (TauCeti.jacobiMatrixAt g x).det ≠ 0 := hnondeg x hux hgx
  have hno_ker : ¬ ∃ v : Fin M → K, v ≠ 0 ∧ (TauCeti.jacobiMatrixAt g x).mulVec v = 0 := by
    rwa [Matrix.exists_mulVec_eq_zero_iff]
  have hxg_locus : x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g)) :=
    Ideal.mem_affineZeroLocus_span_range_iff.mpr hgx
  have hno_mult : ¬ (Ideal.span (Set.range g)).HasHigherMultiplicity x := by
    rwa [MvPolynomial.hasHigherMultiplicity_span_range_iff_exists_mulVec_eq_zero hxg_locus]
  rw [Ideal.hasHigherMultiplicity_iff, not_and, not_not] at hno_mult
  have hpoint_le : MvPolynomial.pointVanishingIdeal x ≤
      (MvPolynomial.pointVanishingIdeal x) ^ 2 ⊔ Ideal.span (Set.range g) :=
    hno_mult hxg_locus
  have hMmax_le : Mmax ≤ Mmax ^ 2 ⊔ I := by
    have hmap := Ideal.map_mono (f := algebraMap R L) hpoint_le
    rw [Ideal.map_sup, Ideal.map_pow, ← hMmax_eq, Ideal.map_span] at hmap
    have hrange : algebraMap R L '' Set.range g = Set.range fun j => algebraMap R L (g j) := by
      ext y
      simp
    rwa [hrange] at hmap
  let Mbar : Ideal (L ⧸ I) := Mmax.map (Ideal.Quotient.mk I)
  have hMbar_le_smul : (Mbar : Submodule (L ⧸ I) (L ⧸ I)) ≤ Mbar • Mbar := by
    have hmap := Ideal.map_mono (f := Ideal.Quotient.mk I) hMmax_le
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_quotient_self, sup_bot_eq, pow_two,
      ← Ideal.smul_eq_mul] at hmap
    exact hmap
  have hL_noeth : IsNoetherianRing L :=
    IsLocalization.isNoetherianRing (.powers u) L inferInstance
  have hQ_noeth : IsNoetherianRing (L ⧸ I) := Ideal.Quotient.isNoetherianRing I
  have hMbar_fg : (Mbar : Submodule (L ⧸ I) (L ⧸ I)).FG := IsNoetherian.noetherian Mbar
  obtain ⟨rbar, hrbar_sub, hrbar_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul Mbar Mbar hMbar_fg hMbar_le_smul
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
  have hr_sub : r - 1 ∈ Mmax := by
    have hcomap : Mbar.comap (Ideal.Quotient.mk I) = Mmax := by
      dsimp only [Mbar]
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left (hIP.trans hPM)]
    rw [← hcomap, Ideal.mem_comap, map_sub, map_one]
    exact hrbar_sub
  have hr_notM : r ∉ Mmax := by
    intro hrM
    have h1 : (1 : L) ∈ Mmax := by
      simpa using Mmax.sub_mem hrM hr_sub
    exact hMmax.ne_top (Mmax.eq_top_iff_one.mpr h1)
  have hr_notP : r ∉ P := fun hrP => hr_notM (hPM hrP)
  have hMmax_le_P : Mmax ≤ P := by
    intro a haM
    have ha_ann : Ideal.Quotient.mk I r • Ideal.Quotient.mk I a = 0 :=
      hrbar_ann _ (Ideal.mem_map_of_mem _ haM)
    rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at ha_ann
    exact (hP_prime.mem_or_mem (hIP ha_ann)).resolve_left hr_notP
  have hP_max : P.IsMaximal := (le_antisymm hPM hMmax_le_P) ▸ hMmax
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hPbar.ne_top (Pbar.eq_top_iff_one.mpr h1), fun J x hPJ hxP hxJ => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy_notP : y ∉ P := hxP
  have hJ_le : P ≤ J.comap (Ideal.Quotient.mk I) := Ideal.comap_mono hPJ
  have hJ_ne_P : J.comap (Ideal.Quotient.mk I) ≠ P := fun heq => hy_notP (heq ▸ hxJ)
  have hJ_top : J.comap (Ideal.Quotient.mk I) = ⊤ := by
    by_cases htop : J.comap (Ideal.Quotient.mk I) = ⊤
    · exact htop
    · exact absurd (hP_max.eq_of_le htop hJ_le).symm hJ_ne_P
  have h1 : (1 : L) ∈ J.comap (Ideal.Quotient.mk I) := hJ_top ▸ Submodule.mem_top
  simpa using h1

end NondegenerateZeroDimensional

section SubspaceAvoidanceAndBezout

/-- Over an infinite field `K`, a finite collection of proper `K`-subspaces of a `K`-vector space
cannot cover the whole space. -/
theorem exists_notMem_biUnion_proper_subspace
    {K : Type*} [Field K] [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} (s : Finset ι) (W : ι → Submodule K V) (hproper : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih fun i hi => hproper i (Finset.mem_insert_of_mem hi)
    by_cases hva : v ∈ W a
    · have hWa_ne : W a ≠ ⊤ := hproper a (Finset.mem_insert_self a s)
      have hex_w : ∃ w : V, w ∉ W a := by
        by_contra hall
        push Not at hall
        exact hWa_ne (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨w, hw⟩ := hex_w
      have hsub_fin : ∀ i ∈ insert a s, {t : K | v + t • w ∈ W i}.Finite := by
        intro i hi
        have hnot_both : ¬ (v ∈ W i ∧ w ∈ W i) := by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact fun h => hw h.2
          · exact fun h => hv i his h.1
        refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
        by_contra hne
        have hdiff : (t₁ - t₂) • w ∈ W i := by
          have hsub := (W i).sub_mem ht₁ ht₂
          have heq : (v + t₁ • w) - (v + t₂ • w) = (t₁ - t₂) • w := by
            rw [sub_smul]; abel
          rwa [heq] at hsub
        have hw_mem : w ∈ W i := by
          have hinv := (W i).smul_mem (t₁ - t₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
        have hv_mem : v ∈ W i := by
          have hsub := (W i).sub_mem ht₁ ((W i).smul_mem t₁ hw_mem)
          simpa using hsub
        exact hnot_both ⟨hv_mem, hw_mem⟩
      have hunion_fin : (⋃ i ∈ insert a s, {t : K | v + t • w ∈ W i}).Finite :=
        (insert a s).finite_toSet.biUnion hsub_fin
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hunion_fin).nonempty
      refine ⟨v + t • w, fun i hi hmem => ht.2 ?_⟩
      exact Set.mem_biUnion hi hmem
    · refine ⟨v, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hva
      · exact hv i his

private theorem withBot_enat_le_pred_of_lt {x : WithBot ℕ∞} {n : ℕ}
    (_hx0 : 0 ≤ x) (hxn : x ≤ n) (hne : x ≠ n) :
    x ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  cases x with
  | bot => exact bot_le
  | coe z =>
    cases z with
    | top =>
      exfalso
      have htop : (⊤ : ℕ∞) ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp hxn
      exact ENat.natCast_ne_top n (top_le_iff.mp htop)
    | coe k =>
      have hk_le : k ≤ n := by exact_mod_cast hxn
      have hk_ne : k ≠ n := fun h => hne (by simp [h])
      have hk_pred : k ≤ n - 1 := by omega
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hk_pred)

private theorem withBot_enat_le_pred_of_add_one_le {x : WithBot ℕ∞} {n : ℕ}
    (_hx0 : 0 ≤ x) (hx1 : x + 1 ≤ n) :
    x ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  cases x with
  | bot => exact bot_le
  | coe z =>
    cases z with
    | top =>
      exfalso
      have htop : (⊤ : ℕ∞) ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp hx1
      exact ENat.natCast_ne_top n (top_le_iff.mp htop)
    | coe k =>
      have hk1 : k + 1 ≤ n := by exact_mod_cast hx1
      have hk_pred : k ≤ n - 1 := by omega
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hk_pred)

private theorem inductive_bezout_reduction
    {M : ℕ} {K : Type*} [Field K] [Infinite K]
    (u : MvPolynomial (Fin M) K) (g : Fin M → MvPolynomial (Fin M) K)
    (D : ℕ) (hdeg : ∀ j, (g j).totalDegree ≤ D)
    (hdim : ringKrullDim (Localization.Away u ⧸
      Ideal.span (Set.range fun j =>
        algebraMap (MvPolynomial (Fin M) K) (Localization.Away u) (g j))) ≤ 0) :
    ∀ t ≤ M, ∃ h : Fin t → MvPolynomial (Fin M) K,
      (∀ i, (h i).totalDegree ≤ D) ∧
      (∀ i, h i ∈ Ideal.span (Set.range g)) ∧
      ∀ k : Fin (t + 1),
        ringKrullDim (Localization.Away u ⧸
          Ideal.span (Set.range fun i : Fin k.1 =>
            algebraMap (MvPolynomial (Fin M) K) (Localization.Away u)
              (h ⟨i.1, by omega⟩))) ≤ ((M - k.1 : ℕ) : WithBot ℕ∞) := by
  classical
  let R := MvPolynomial (Fin M) K
  let L := Localization.Away u
  let I : Ideal L := Ideal.span (Set.range fun j => algebraMap R L (g j))
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun k => ?_⟩
    have hk0 : k.1 = 0 := Nat.lt_one_iff.mp k.2
    have hspan_bot : Ideal.span (Set.range fun i : Fin k.1 =>
        algebraMap R L (Fin.elim0 ⟨i.1, by omega⟩)) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      have hi := i.2
      omega
    rw [hspan_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot L), hk0, Nat.sub_zero]
    by_cases hu : u = 0
    · have h0eq : algebraMap R L u = 0 := by simp [hu]
      have hunit0 : IsUnit (0 : L) := h0eq ▸ IsLocalization.Away.algebraMap_isUnit (S := L) u
      obtain ⟨v, hv⟩ := hunit0
      have hv0 : (v : L) = 0 := hv
      have h01 : (0 : L) = 1 := by
        calc (0 : L) = (v : L) * ↑v⁻¹ := by rw [hv0, zero_mul]
          _ = 1 := v.val_inv
      let _ : Subsingleton L := subsingleton_of_zero_eq_one h01
      rw [ringKrullDim, Order.krullDim_eq_bot]
      exact bot_le
    · rw [TauCeti.ringKrullDim_localization_away K hu L,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
  | succ t ih =>
    intro htM
    obtain ⟨h₀, hh₀_deg, hh₀_mem, hh₀_dim⟩ := ih (Nat.le_of_succ_le htM)
    let Jt : Ideal L := Ideal.span (Set.range fun i : Fin t => algebraMap R L (h₀ i))
    have hJt_dim : ringKrullDim (L ⧸ Jt) ≤ ((M - t : ℕ) : WithBot ℕ∞) := by
      simpa only [Jt, Fin.val_last, Fin.eta] using hh₀_dim (Fin.last t)
    have hL_noeth : IsNoetherianRing L :=
      IsLocalization.isNoetherianRing (.powers u) L inferInstance
    let St : Set (Ideal L) :=
      {P ∈ Jt.minimalPrimes | ringKrullDim (L ⧸ P) = ((M - t : ℕ) : WithBot ℕ∞)}
    have hSt_fin : St.Finite := Jt.finite_minimalPrimes_of_isNoetherianRing.subset
      fun _ hP => hP.1
    let F : Finset (Ideal L) := hSt_fin.toFinset
    let Φ : (Fin M → K) →ₗ[K] L :=
      { toFun := fun c => ∑ j : Fin M, algebraMap R L (MvPolynomial.C (c j) * g j)
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K R L, ← map_mul]
          congr 1
          simp only [MvPolynomial.C_mul, mul_assoc]
          rfl }
    let W : Ideal L → Submodule K (Fin M → K) := fun P => (P.restrictScalars K).comap Φ
    have hW_proper : ∀ P ∈ F, W P ≠ ⊤ := by
      intro P hPF
      have hP : P ∈ St := hSt_fin.mem_toFinset.mp hPF
      have hP_prime : P.IsPrime := hP.1.isPrime
      have hnot_IP : ¬ I ≤ P := by
        intro hIP
        have hsurj : Function.Surjective (Ideal.Quotient.factor hIP) :=
          Ideal.Quotient.factor_surjective hIP
        have hdim_le : ringKrullDim (L ⧸ P) ≤ ringKrullDim (L ⧸ I) :=
          ringKrullDim_le_of_surjective _ hsurj
        have hcontra : ((M - t : ℕ) : WithBot ℕ∞) ≤ 0 := hP.2 ▸ hdim_le.trans hdim
        have hMt : M - t ≤ 0 := by exact_mod_cast hcontra
        omega
      rw [Ideal.span_le, Set.not_subset] at hnot_IP
      obtain ⟨_, ⟨j, rfl⟩, hjP⟩ := hnot_IP
      intro htop
      have hmem : Pi.single j (1 : K) ∈ W P := htop ▸ Submodule.mem_top
      have hΦj : Φ (Pi.single j (1 : K)) = algebraMap R L (g j) := by
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      have hmem_P : algebraMap R L (g j) ∈ P := by
        change Φ (Pi.single j (1 : K)) ∈ P.restrictScalars K at hmem
        rwa [hΦj] at hmem
      exact hjP hmem_P
    obtain ⟨c, hc⟩ := exists_notMem_biUnion_proper_subspace F W hW_proper
    let h_new : R := ∑ j : Fin M, MvPolynomial.C (c j) * g j
    have hh_new_deg : h_new.totalDegree ≤ D := by
      dsimp only [h_new]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hdeg j
    have hh_new_mem : h_new ∈ Ideal.span (Set.range g) :=
      Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    let h : Fin (t + 1) → R := Fin.snoc h₀ h_new
    refine ⟨h, fun i => ?_, fun i => ?_, fun k => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [h] using hh_new_deg
      · simpa [h] using hh₀_deg j
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [h] using hh_new_mem
      · simpa [h] using hh₀_mem j
    · by_cases hk : k.1 < t + 1
      · have hspan_eq :
            Ideal.span (Set.range fun i : Fin k.1 => algebraMap R L (h ⟨i.1, by omega⟩)) =
              Ideal.span (Set.range fun i : Fin k.1 => algebraMap R L (h₀ ⟨i.1, by omega⟩)) := by
          congr 1
          ext y
          simp only [Set.mem_range]
          constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, congrArg (algebraMap R L) ?_⟩
          · dsimp only [h, Fin.snoc]
            rw [dite_eq_left (by omega)]
            rfl
          · dsimp only [h, Fin.snoc]
            rw [dite_eq_left (by omega)]
            rfl
        rw [hspan_eq]
        exact hh₀_dim ⟨k.1, hk⟩
      · have hkt : k.1 = t + 1 := by omega
        let Jt1 : Ideal L := Jt ⊔ Ideal.span {algebraMap R L h_new}
        have hspan_eq :
            Ideal.span (Set.range fun i : Fin k.1 => algebraMap R L (h ⟨i.1, by omega⟩)) =
              Jt1 := by
          apply le_antisymm
          · rw [Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            by_cases hit : i.1 < t
            · refine Ideal.mem_sup_left
                (Ideal.subset_span ⟨⟨i.1, hit⟩, congrArg (algebraMap R L) ?_⟩)
              dsimp only [h, Fin.snoc]
              rw [dite_eq_left hit]
              rfl
            · have hi_eq : i.1 = t := by omega
              have hval : h ⟨i.1, by omega⟩ = h_new := by
                dsimp only [h, Fin.snoc]
                rw [dite_eq_right (by omega)]
                rfl
              dsimp only
              rw [hval]
              exact Ideal.mem_sup_right (Ideal.subset_span rfl)
          · refine sup_le (Ideal.span_le.mpr ?_)
              (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
            · rintro _ ⟨i, rfl⟩
              refine Ideal.subset_span ⟨⟨i.1, by omega⟩, congrArg (algebraMap R L) ?_⟩
              dsimp only [h, Fin.snoc]
              rw [dite_eq_left i.2]
              rfl
            · refine Ideal.subset_span ⟨⟨t, by omega⟩, congrArg (algebraMap R L) ?_⟩
              dsimp only [h, Fin.snoc]
              rw [dite_eq_right (by omega)]
              rfl
        rw [hspan_eq, hkt]
        rw [ringKrullDim, Order.krullDim, iSup_le_iff]
        intro l
        let l' : LTSeries (PrimeSpectrum L) :=
          l.map (PrimeSpectrum.comap (Ideal.Quotient.mk Jt1))
            (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
        let Q : Ideal L := l'.head.asIdeal
        have hQ_prime : Q.IsPrime := l'.head.isPrime
        have hJt1_Q : Jt1 ≤ Q := by
          have hker : RingHom.ker (Ideal.Quotient.mk Jt1) ≤ Q :=
            Ideal.ker_le_comap (Ideal.Quotient.mk Jt1)
          rwa [Ideal.mk_ker] at hker
        have hlen_le : (l.length : WithBot ℕ∞) ≤ ringKrullDim (L ⧸ Q) := by
          have h1 : (l'.length : ℕ∞) ≤ Order.coheight l'.head :=
            Order.coheight_le_iff'.mp le_rfl (p := l') rfl
          have h2 : (l.length : WithBot ℕ∞) ≤ (Order.coheight l'.head : WithBot ℕ∞) := by
            exact_mod_cast h1
          rwa [PrimeSpectrum.coheight_eq_ringKrullDim_quotient l'.head] at h2
        refine hlen_le.trans ?_
        obtain ⟨P, hP_min, hPQ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hJt1_Q)
        have hP_prime : P.IsPrime := hP_min.isPrime
        let _ : Nontrivial (L ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_prime.ne_top
        have hP_nonneg : 0 ≤ ringKrullDim (L ⧸ P) := ringKrullDim_nonneg_of_nontrivial
        have hP_dim_le : ringKrullDim (L ⧸ P) ≤ ((M - t : ℕ) : WithBot ℕ∞) := by
          have hsurj := Ideal.Quotient.factor_surjective hP_min.le
          exact (ringKrullDim_le_of_surjective _ hsurj).trans hJt_dim
        have hsub : M - (t + 1) = (M - t) - 1 := by omega
        rw [hsub]
        rcases eq_or_lt_of_le hPQ with hPQ_eq | hlt
        · have hnot_mem : P ∉ F := fun hPF => by
            have hΦc : Φ c = algebraMap R L h_new := by
              dsimp only [Φ, h_new, LinearMap.coe_mk, AddHom.coe_mk]
              rw [map_sum]
            have hmem_Q : algebraMap R L h_new ∈ Q :=
              hJt1_Q (Ideal.mem_sup_right (Ideal.subset_span rfl))
            have hmem_W : c ∈ W P := by
              change Φ c ∈ P.restrictScalars K
              rw [hΦc, hPQ_eq]
              exact hmem_Q
            exact hc P hPF hmem_W
          have hne : ringKrullDim (L ⧸ P) ≠ ((M - t : ℕ) : WithBot ℕ∞) := fun heq =>
            hnot_mem (hSt_fin.mem_toFinset.mpr ⟨hP_min, heq⟩)
          let _ : Nontrivial (L ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ_prime.ne_top
          have hQ_nonneg : 0 ≤ ringKrullDim (L ⧸ Q) := ringKrullDim_nonneg_of_nontrivial
          exact withBot_enat_le_pred_of_lt hQ_nonneg (hPQ_eq ▸ hP_dim_le) (hPQ_eq ▸ hne)
        · let _ : Nontrivial (L ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ_prime.ne_top
          have hQ_nonneg : 0 ≤ ringKrullDim (L ⧸ Q) := ringKrullDim_nonneg_of_nontrivial
          have hstep := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
          exact withBot_enat_le_pred_of_add_one_le hQ_nonneg (hstep.trans hP_dim_le)

/-- **Universal Affine Bézout Bound**: over any infinite field `K`, if
`g : Fin M → MvPolynomial (Fin M) K` consists of polynomials of total degree at most `D` whose
localized quotient `Localization.Away u ⧸ I` has Krull dimension at most `0`, then the common zero
locus in `D(u)` is finite and has at most `D ^ M` points. -/
theorem finite_and_ncard_zeroLocus_le_pow
    {M : ℕ} {K : Type*} [Field K] [Infinite K]
    (u : MvPolynomial (Fin M) K) (g : Fin M → MvPolynomial (Fin M) K)
    (D : ℕ) (hdeg : ∀ j, (g j).totalDegree ≤ D)
    (hdim : ringKrullDim (Localization.Away u ⧸
      Ideal.span (Set.range fun j =>
        algebraMap (MvPolynomial (Fin M) K) (Localization.Away u) (g j))) ≤ 0) :
    {x : Fin M → K | MvPolynomial.eval x u ≠ 0 ∧ ∀ j, MvPolynomial.eval x (g j) = 0}.Finite ∧
      {x : Fin M → K | MvPolynomial.eval x u ≠ 0 ∧ ∀ j, MvPolynomial.eval x (g j) = 0}.ncard ≤
        D ^ M := by
  classical
  let R := MvPolynomial (Fin M) K
  let L := Localization.Away u
  let I : Ideal L := Ideal.span (Set.range fun j => algebraMap R L (g j))
  let Z : Set (Fin M → K) := {x | MvPolynomial.eval x u ≠ 0 ∧ ∀ j, MvPolynomial.eval x (g j) = 0}
  by_cases hM0 : M = 0
  · subst hM0
    have hZ_fin : Z.Finite := Set.finite_univ.subset (Set.subset_univ Z)
    refine ⟨hZ_fin, ?_⟩
    calc Z.ncard ≤ (Set.univ : Set (Fin 0 → K)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ Z) Set.finite_univ
      _ = Nat.card (Fin 0 → K) := by rw [Set.ncard_univ]
      _ = 1 := Nat.card_unique
      _ = D ^ 0 := (pow_zero D).symm
  by_cases hD0 : D = 0
  · subst hD0
    have hZ_empty : Z = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hgj0 : ∀ j : Fin M, g j = 0 := fun j => by
        have hdeg0 : (g j).totalDegree = 0 := Nat.le_zero.mp (hdeg j)
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
        have hev : (g j).coeff 0 = 0 := by
          have h1 := congrArg (MvPolynomial.eval x) hC
          simpa [hx.2 j] using h1.symm
        rw [hC, hev, map_zero]
      have hI_bot : I = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro _ ⟨j, rfl⟩
        simp [hgj0 j]
      have hu_ne : u ≠ 0 := fun hu0 => hx.1 (by simp [hu0])
      have hdim_M : ringKrullDim (L ⧸ I) = M := by
        rw [hI_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot L),
          TauCeti.ringKrullDim_localization_away K hu_ne L,
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_fin]
      rw [hdim_M] at hdim
      have hM_le : M ≤ 0 := by exact_mod_cast hdim
      exact hM0 (Nat.le_zero.mp hM_le)
    change Z.Finite ∧ Z.ncard ≤ 0 ^ M
    rw [hZ_empty]
    simp
  obtain ⟨h, hh_deg, hh_mem, hh_dim⟩ := inductive_bezout_reduction u g D hdeg hdim M le_rfl
  let JM : Ideal L := Ideal.span (Set.range fun i : Fin M => algebraMap R L (h i))
  have hbez := AlgebraicGeometry.Parahoric.card_minimalPrimes_le_bezout (ht := le_rfl) u h
    (fun _ => D) hh_deg hh_dim
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hbez
  have hJM_dim : ringKrullDim (L ⧸ JM) ≤ 0 := by
    simpa only [JM, Fin.val_last, Nat.sub_self, Nat.cast_zero, Fin.eta] using hh_dim (Fin.last M)
  have _ : Ring.KrullDimLE 0 (L ⧸ JM) := Ring.krullDimLE_iff.mpr hJM_dim
  have hL_noeth : IsNoetherianRing L := IsLocalization.isNoetherianRing (.powers u) L inferInstance
  have _ : IsNoetherianRing (L ⧸ JM) := Ideal.Quotient.isNoetherianRing JM
  have hmin_fin : (minimalPrimes (L ⧸ JM)).Finite := minimalPrimes.finite_of_isNoetherianRing _
  let evbar : ∀ x : Z, (L ⧸ JM) →+* K := fun x =>
    let evL : L →+* K := IsLocalization.Away.lift u (IsUnit.mk0 _ x.2.1)
    Ideal.Quotient.lift JM evL (fun y hy => by
      refine Submodule.span_induction (p := fun z _ => evL z = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        change IsLocalization.Away.lift u (IsUnit.mk0 _ x.2.1) (algebraMap R L (h i)) = 0
        rw [IsLocalization.Away.lift_eq]
        have hx_loc : x.1 ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g)) :=
          Ideal.mem_affineZeroLocus_span_range_iff.mpr x.2.2
        exact hx_loc (h i) (hh_mem i)
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro r a _ ha; rw [smul_eq_mul, map_mul, ha, mul_zero])
  have hevbar_surj : ∀ x : Z, Function.Surjective (evbar x) := fun x c => by
    refine ⟨Ideal.Quotient.mk JM (algebraMap R L (MvPolynomial.C c)), ?_⟩
    change IsLocalization.Away.lift u (IsUnit.mk0 _ x.2.1) (algebraMap R L (MvPolynomial.C c)) = c
    rw [IsLocalization.Away.lift_eq]
    simp
  let mx : Z → Ideal (L ⧸ JM) := fun x => RingHom.ker (evbar x)
  have hmx_min : ∀ x : Z, mx x ∈ minimalPrimes (L ⧸ JM) := fun x => by
    have hmax : (mx x).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (hevbar_surj x)
    have _ : (mx x).IsPrime := hmax.isPrime
    exact Ideal.mem_minimalPrimes_of_krullDimLE_zero (mx x)
  let ι : Z → minimalPrimes (L ⧸ JM) := fun x => ⟨mx x, hmx_min x⟩
  have hι_inj : Function.Injective ι := by
    intro x₁ x₂ heq
    apply Subtype.ext
    ext i
    have hker_eq : mx x₁ = mx x₂ := congrArg Subtype.val heq
    have hmem1 :
        Ideal.Quotient.mk JM (algebraMap R L (MvPolynomial.X i - MvPolynomial.C (x₁.1 i))) ∈
          mx x₁ := by
      change IsLocalization.Away.lift u (IsUnit.mk0 _ x₁.2.1)
        (algebraMap R L (MvPolynomial.X i - MvPolynomial.C (x₁.1 i))) = 0
      rw [IsLocalization.Away.lift_eq]
      simp
    rw [hker_eq] at hmem1
    change IsLocalization.Away.lift u (IsUnit.mk0 _ x₂.2.1)
      (algebraMap R L (MvPolynomial.X i - MvPolynomial.C (x₁.1 i))) = 0 at hmem1
    rw [IsLocalization.Away.lift_eq] at hmem1
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmem1
    exact hmem1.symm
  have _ : Finite (minimalPrimes (L ⧸ JM)) := hmin_fin.to_subtype
  have _ : Finite Z := Finite.of_injective ι hι_inj
  refine ⟨Z.toFinite, ?_⟩
  rw [← Nat.card_coe_set_eq Z]
  exact (Nat.card_le_card_of_injective ι hι_inj).trans hbez

/-- Combined affine Bézout bound for nondegenerate square polynomial systems over an algebraically
closed field `K`. -/
theorem finite_and_ncard_zeroLocus_le_pow_of_det_ne_zero
    {M : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (u : MvPolynomial (Fin M) K) (g : Fin M → MvPolynomial (Fin M) K)
    (D : ℕ) (hdeg : ∀ j, (g j).totalDegree ≤ D)
    (hnondeg : ∀ x : Fin M → K, MvPolynomial.eval x u ≠ 0 →
      (∀ j, MvPolynomial.eval x (g j) = 0) → (TauCeti.jacobiMatrixAt g x).det ≠ 0) :
    {x : Fin M → K | MvPolynomial.eval x u ≠ 0 ∧ ∀ j, MvPolynomial.eval x (g j) = 0}.Finite ∧
      {x : Fin M → K | MvPolynomial.eval x u ≠ 0 ∧ ∀ j, MvPolynomial.eval x (g j) = 0}.ncard ≤
        D ^ M :=
  finite_and_ncard_zeroLocus_le_pow u g D hdeg
    (ringKrullDim_quotient_le_zero_of_det_ne_zero u g hnondeg)

end SubspaceAvoidanceAndBezout

section ZariskiExtractionAndSard

/-- Every dense Zariski-constructible subset `S ⊆ σ → K` contains a nonempty
Zariski basic open `{x | MvPolynomial.eval x Q ≠ 0}` for some nonzero `Q : MvPolynomial σ K`. -/
theorem exists_poly_ne_zero_subset_of_isConstructible_dense
    {K σ : Type*} [Field K] {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) S)
    (hdense : @Dense (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) S) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ {x : σ → K | MvPolynomial.eval x Q ≠ 0} ⊆ S := by
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  have hdense_int : Dense (interior S) := hS.dense_interior hdense
  have hne_int : (interior S).Nonempty := hdense_int.nonempty
  obtain ⟨I, hI⟩ := AlgebraicGeometry.isOpen_affineZariski_iff.mp
    (@isOpen_interior (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) S)
  obtain ⟨x₀, hx₀⟩ := hne_int
  have hx₀_not : x₀ ∉ MvPolynomial.zeroLocus K I := by
    rw [hI]
    exact not_not.mpr hx₀
  rw [MvPolynomial.mem_zeroLocus_iff] at hx₀_not
  push Not at hx₀_not
  obtain ⟨Q, hQI, hQx₀⟩ := hx₀_not
  refine ⟨Q, fun hQ0 => hQx₀ (by simp [hQ0]), fun x hx => ?_⟩
  have hx_int : x ∈ interior S := by
    by_contra hx_not
    have hx_locus : x ∈ MvPolynomial.zeroLocus K I := hI.symm ▸ hx_not
    have hzero : MvPolynomial.eval x Q = 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using hx_locus Q hQI
    exact hx hzero
  exact interior_subset hx_int

/-- Constructible extraction from trivial vanishing ideal: if `S ⊆ σ → K` is Zariski-constructible
with `MvPolynomial.vanishingIdeal K S = ⊥`, then `S` contains `{x | MvPolynomial.eval x Q ≠ 0}`
for some nonzero `Q : MvPolynomial σ K`. -/
theorem exists_poly_ne_zero_subset_of_isConstructible_vanishingIdeal_eq_bot
    {K σ : Type*} [Field K] {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) S)
    (hvan : MvPolynomial.vanishingIdeal K S = ⊥) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ {x : σ → K | MvPolynomial.eval x Q ≠ 0} ⊆ S :=
  exists_poly_ne_zero_subset_of_isConstructible_dense hS
    (AlgebraicGeometry.dense_affineZariski_of_vanishingIdeal_eq_bot hvan)

/-- Given a nonzero complex multivariate polynomial `Q : MvPolynomial σ ℂ`, taking
`QR = rePoly ^ 2 + imPoly ^ 2` produces a nonzero real polynomial `QR : MvPolynomial σ ℝ` whose
nonvanishing on `x : σ → ℝ` matches the nonvanishing of `Q` on `Complex.ofReal ∘ x`. -/
theorem exists_real_poly_ne_zero_iff_eval_complex
    {σ : Type*} (Q : MvPolynomial σ ℂ) (hQ : Q ≠ 0) :
    ∃ QR : MvPolynomial σ ℝ, QR ≠ 0 ∧
      ∀ x : σ → ℝ, MvPolynomial.eval x QR ≠ 0 ↔ MvPolynomial.eval (Complex.ofReal ∘ x) Q ≠ 0 := by
  classical
  let rePoly : MvPolynomial σ ℝ :=
    ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).re
  let imPoly : MvPolynomial σ ℝ :=
    ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).im
  let QR : MvPolynomial σ ℝ := rePoly ^ 2 + imPoly ^ 2
  have hcoeff_re : ∀ d : σ →₀ ℕ, rePoly.coeff d = (Q.coeff d).re := fun d => by
    dsimp only [rePoly]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with h
    · rfl
    · rw [not_not.mp h, Complex.zero_re]
  have hcoeff_im : ∀ d : σ →₀ ℕ, imPoly.coeff d = (Q.coeff d).im := fun d => by
    dsimp only [imPoly]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with h
    · rfl
    · rw [not_not.mp h, Complex.zero_im]
  have hQ_decomp :
      Q = MvPolynomial.map Complex.ofRealHom rePoly +
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom imPoly := by
    ext d
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, hcoeff_re, hcoeff_im, Complex.ofRealHom_eq_coe,
      mul_comm Complex.I _, Complex.re_add_im]
  have heval_C : ∀ (x : σ → ℝ) (p : MvPolynomial σ ℝ),
      MvPolynomial.eval (Complex.ofReal ∘ x) (MvPolynomial.map Complex.ofRealHom p) =
        Complex.ofReal (MvPolynomial.eval x p) := by
    intro x p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp]
  have heval_Q : ∀ x : σ → ℝ, MvPolynomial.eval (Complex.ofReal ∘ x) Q =
      (MvPolynomial.eval x rePoly : ℂ) + Complex.I * (MvPolynomial.eval x imPoly : ℂ) := by
    intro x
    conv_lhs => rw [hQ_decomp]
    simp only [map_add, map_mul, MvPolynomial.eval_C, heval_C]
  have hiff : ∀ x : σ → ℝ,
      MvPolynomial.eval x QR ≠ 0 ↔ MvPolynomial.eval (Complex.ofReal ∘ x) Q ≠ 0 := by
    intro x
    have hQR_eval : MvPolynomial.eval x QR =
        (MvPolynomial.eval x rePoly) ^ 2 + (MvPolynomial.eval x imPoly) ^ 2 := by
      simp [QR]
    rw [hQR_eval, heval_Q, ne_eq, ne_eq, not_iff_not]
    constructor
    · intro hsum
      have h1 := sq_nonneg (MvPolynomial.eval x rePoly)
      have h2 := sq_nonneg (MvPolynomial.eval x imPoly)
      have hre0 : MvPolynomial.eval x rePoly = 0 := by nlinarith
      have him0 : MvPolynomial.eval x imPoly = 0 := by nlinarith
      simp [hre0, him0]
    · intro hc0
      have hre0 : MvPolynomial.eval x rePoly = 0 := by
        have h := congrArg Complex.re hc0
        simpa [add_comm] using h
      have him0 : MvPolynomial.eval x imPoly = 0 := by
        have h := congrArg Complex.im hc0
        simpa using h
      simp [hre0, him0]
  have hQR_ne : QR ≠ 0 := by
    intro hQR0
    have hboth0 : rePoly = 0 ∧ imPoly = 0 := by
      have hall0 : ∀ x : σ → ℝ, MvPolynomial.eval x rePoly = 0 ∧ MvPolynomial.eval x imPoly = 0 :=
        fun x => by
          have h := congrArg (MvPolynomial.eval x) hQR0
          simp only [QR, map_add, map_pow, map_zero] at h
          have h1 := sq_nonneg (MvPolynomial.eval x rePoly)
          have h2 := sq_nonneg (MvPolynomial.eval x imPoly)
          exact ⟨by nlinarith, by nlinarith⟩
      have hvan : ∀ p : MvPolynomial σ ℝ, (∀ x : σ → ℝ, MvPolynomial.eval x p = 0) → p = 0 :=
        fun p hp => by
          have hmem : p ∈ MvPolynomial.vanishingIdeal ℝ (Set.univ : Set (σ → ℝ)) := fun x _ => by
            simpa only [MvPolynomial.aeval_eq_eval] using hp x
          rwa [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hmem
      exact ⟨hvan rePoly fun x => (hall0 x).1, hvan imPoly fun x => (hall0 x).2⟩
    apply hQ
    rw [hQ_decomp, hboth0.1, hboth0.2]
    simp
  exact ⟨QR, hQR_ne, hiff⟩

/-- Every nonzero complex multivariate polynomial evaluates to a nonzero value at some real point.
-/
theorem exists_real_eval_ne_zero_of_ne_zero
    {σ : Type*} (Q : MvPolynomial σ ℂ) (hQ : Q ≠ 0) :
    ∃ x : σ → ℝ, MvPolynomial.eval (Complex.ofReal ∘ x) Q ≠ 0 := by
  obtain ⟨QR, hQR_ne, hiff⟩ := exists_real_poly_ne_zero_iff_eval_complex Q hQ
  have hnot_mem : QR ∉ MvPolynomial.vanishingIdeal ℝ (Set.univ : Set (σ → ℝ)) := by
    rwa [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot_mem
  push Not at hnot_mem
  obtain ⟨x, _, hx⟩ := hnot_mem
  refine ⟨x, (hiff x).mp ?_⟩
  simpa only [MvPolynomial.aeval_eq_eval] using hx

/-- Every nonempty Zariski basic open `{x : σ → ℂ | MvPolynomial.eval x P ≠ 0}` (for `P ≠ 0` and
finite `σ`) has strictly positive additive Haar measure on `σ → ℂ`. -/
theorem addHaar_nonvanishing_pos {σ : Type*} [Finite σ] (P : MvPolynomial σ ℂ) (hP : P ≠ 0) :
    0 < (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (σ → ℂ))
      {x : σ → ℂ | MvPolynomial.eval x P ≠ 0} := by
  let U : Set (σ → ℂ) := {x : σ → ℂ | MvPolynomial.eval x P ≠ 0}
  have hU_open : IsOpen U :=
    (isClosed_singleton.isOpen_compl).preimage (MvPolynomial.continuous_eval P)
  have hU_ne : U.Nonempty := by
    have hnot : P ∉ MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (σ → ℂ)) := by
      rwa [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot]
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot
    push Not at hnot
    obtain ⟨x, _, hx⟩ := hnot
    exact ⟨x, by simpa only [U, Set.mem_ofPred_eq, MvPolynomial.aeval_eq_eval] using hx⟩
  exact hU_open.measure_pos MeasureTheory.Measure.addHaar hU_ne

/-- Holomorphic Sard bridge in equal dimensions (within `S`): if `f : (τ → ℂ) → (τ → ℂ)` has
complex Fréchet derivative `J x` within `S` at every `x ∈ S`, then the image of
`S ∩ {x | (J x).det = 0}` has additive Haar measure zero. -/
theorem addHaar_image_det_eq_zero_within
    {τ : Type*} [Fintype τ] [DecidableEq τ]
    {S : Set (τ → ℂ)} {f : (τ → ℂ) → (τ → ℂ)} {J : (τ → ℂ) → Matrix τ τ ℂ}
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (Matrix.toLin' (J x)).toContinuousLinearMap S x) :
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (τ → ℂ))
      (f '' (S ∩ {x : τ → ℂ | (J x).det = 0})) = 0 := by
  let T : Set (τ → ℂ) := S ∩ {x : τ → ℂ | (J x).det = 0}
  refine TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin
    MeasureTheory.Measure.addHaar rfl
    (fun x hx => ((hf x hx.1).restrictScalars ℝ).mono Set.inter_subset_left)
    (fun x hx hsurj => ?_)
  have hsurj_C : Function.Surjective (Matrix.toLin' (J x)) := hsurj
  have hinj_C : Function.Injective (Matrix.toLin' (J x)) :=
    LinearMap.injective_iff_surjective.mpr hsurj_C
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := J x)).mpr hx.2
  apply hv0
  apply hinj_C
  simpa only [Matrix.toLin'_apply, map_zero] using hv

/-- Holomorphic Sard bridge in equal dimensions: if `f : (τ → ℂ) → (τ → ℂ)` is complex
Fréchet differentiable on `S` with Jacobian matrix `J x`, then `f '' (S ∩ {x | (J x).det = 0})`
has additive Haar measure zero. -/
theorem addHaar_image_det_eq_zero
    {τ : Type*} [Fintype τ] [DecidableEq τ]
    {S : Set (τ → ℂ)} {f : (τ → ℂ) → (τ → ℂ)} {J : (τ → ℂ) → Matrix τ τ ℂ}
    (hf : ∀ x ∈ S, HasFDerivAt f (Matrix.toLin' (J x)).toContinuousLinearMap x) :
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (τ → ℂ))
      (f '' (S ∩ {x : τ → ℂ | (J x).det = 0})) = 0 :=
  addHaar_image_det_eq_zero_within fun x hx => (hf x hx).hasFDerivWithinAt

/-- The complement of any additive-Haar-null subset of `σ → ℂ` (`[Finite σ]`) has trivial
vanishing ideal `⊥`. -/
theorem vanishingIdeal_compl_eq_bot_of_addHaar_eq_zero
    {σ : Type*} [Finite σ] {Z : Set (σ → ℂ)}
    (hZ : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (σ → ℂ)) Z = 0) :
    MvPolynomial.vanishingIdeal ℂ Zᶜ = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rw [Ideal.mem_bot]
  by_contra hP0
  have hsub : {x : σ → ℂ | MvPolynomial.eval x P ≠ 0} ⊆ Z := by
    intro x hx
    by_contra hx_compl
    apply hx
    simpa only [MvPolynomial.aeval_eq_eval] using hP x hx_compl
  have hpos := addHaar_nonvanishing_pos P hP0
  have hzero : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (σ → ℂ))
      {x : σ → ℂ | MvPolynomial.eval x P ≠ 0} = 0 :=
    MeasureTheory.measure_mono_null hsub hZ
  exact hpos.ne' hzero

/-- The complement of any additive-Haar-null subset of `σ → ℂ` (`[Finite σ]`) is dense in the
classical affine Zariski topology. -/
theorem dense_compl_of_addHaar_eq_zero
    {σ : Type*} [Finite σ] {Z : Set (σ → ℂ)}
    (hZ : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (σ → ℂ)) Z = 0) :
    @Dense (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ) Zᶜ :=
  AlgebraicGeometry.dense_affineZariski_of_vanishingIdeal_eq_bot
    (vanishingIdeal_compl_eq_bot_of_addHaar_eq_zero hZ)

/-- If `Z ⊆ σ → ℂ` is Zariski-constructible and has additive Haar measure zero, then there exists a
nonzero polynomial `Q : MvPolynomial σ ℂ` vanishing nowhere outside `Z` (so `eval x Q ≠ 0 → x ∉ Z`).
-/
theorem exists_poly_ne_zero_subset_compl_of_isConstructible_of_addHaar_eq_zero
    {σ : Type*} [Finite σ] {Z : Set (σ → ℂ)}
    (hcons : @Topology.IsConstructible (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ) Z)
    (hZ : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (σ → ℂ)) Z = 0) :
    ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ ∀ x : σ → ℂ, MvPolynomial.eval x Q ≠ 0 → x ∉ Z := by
  let _ : TopologicalSpace (σ → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ σ
  obtain ⟨Q, hQ, hsub⟩ := exists_poly_ne_zero_subset_of_isConstructible_dense hcons.compl
    (dense_compl_of_addHaar_eq_zero hZ)
  exact ⟨Q, hQ, fun x hx => hsub hx⟩

/-- If `Z ⊆ σ → K` is Zariski-constructible and every nonzero polynomial `P`
evaluates to a nonzero value at some point outside `Z`, then there exists a nonzero polynomial `Q`
such that `eval x Q ≠ 0 → x ∉ Z`. -/
theorem exists_poly_ne_zero_subset_compl_of_isConstructible
    {K σ : Type*} [Field K] {Z : Set (σ → K)}
    (hcons : @Topology.IsConstructible (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) Z)
    (hnot : ∀ P : MvPolynomial σ K, P ≠ 0 → ∃ x ∉ Z, MvPolynomial.eval x P ≠ 0) :
    ∃ Q : MvPolynomial σ K, Q ≠ 0 ∧ ∀ x : σ → K, MvPolynomial.eval x Q ≠ 0 → x ∉ Z := by
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  have hvan : MvPolynomial.vanishingIdeal K Zᶜ = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Ideal.mem_bot]
    by_contra hP0
    obtain ⟨x, hxZ, hxP⟩ := hnot P hP0
    apply hxP
    simpa only [MvPolynomial.aeval_eq_eval] using hP x hxZ
  obtain ⟨Q, hQ, hsub⟩ :=
    exists_poly_ne_zero_subset_of_isConstructible_vanishingIdeal_eq_bot hcons.compl hvan
  exact ⟨Q, hQ, fun x hx => hsub hx⟩

/-- Real-parameter genericity extraction: if `Z ⊆ σ → ℂ` is Zariski-constructible and has additive
Haar measure zero, then there exists a nonzero real polynomial `QR : MvPolynomial σ ℝ` such that
every `x : σ → ℝ` with `eval x QR ≠ 0` maps into `Zᶜ` under `Complex.ofReal`. -/
theorem exists_real_poly_ne_zero_subset_compl_of_isConstructible_of_addHaar_eq_zero
    {σ : Type*} [Finite σ] {Z : Set (σ → ℂ)}
    (hcons : @Topology.IsConstructible (σ → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ σ) Z)
    (hZ : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (σ → ℂ)) Z = 0) :
    ∃ QR : MvPolynomial σ ℝ, QR ≠ 0 ∧
      ∀ x : σ → ℝ, MvPolynomial.eval x QR ≠ 0 → Complex.ofReal ∘ x ∉ Z := by
  obtain ⟨Q, hQ, hsub⟩ :=
    exists_poly_ne_zero_subset_compl_of_isConstructible_of_addHaar_eq_zero hcons hZ
  obtain ⟨QR, hQR_ne, hiff⟩ := exists_real_poly_ne_zero_iff_eval_complex Q hQ
  exact ⟨QR, hQR_ne, fun x hx => hsub _ ((hiff x).mp hx)⟩

end ZariskiExtractionAndSard

end Papers.arxiv_2301_12651
