module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Rahro Zargar, Ghader Ghasemi, "On the
   dimension of cofinite modules", arXiv:2307.14513, https://arxiv.org/abs/2307.14513. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Papers.arxiv_2307_14513.Defs

import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.KrullDimension.DimensionDrop
import PaperLib.RingTheory.KrullDimension.ModuleSupport
import PaperLib.RingTheory.LocalCohomology.RightDerived
import PaperLib.RingTheory.Support.Basic
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Regular.SMul
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Papers.arxiv_2307_14513.PositiveDim
import Papers.arxiv_2307_14513.ZeroDim
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Hartshorne's Non-Cofinite Cokernel Counterexample

Formalization of Hartshorne's counterexample in the introduction of Majid Rahro Zargar and Ghader
Ghasemi, *On the dimension of cofinite modules* (`arXiv:2307.14513`), citing `[Ha]` and
`[MZ, Prop. 2.1]`.

Over `R = k[[x, y, z, w]]`, `I = (x, z)`, `t = x * y - z * w`, and `M = R ⧸ (t)`:
- `H^i_I(R) = 0` for `i ≠ 2`, while `H^2_I(R)` is `I`-cofinite of support dimension `2`;
- `H^2_I(R) --(t*)--> H^2_I(R) → H^2_I(M) → 0` is exact, and `coker(t*) ≃ₗ[R] H^2_I(M)` is not
  `I`-cofinite, so `I ∉ 𝒜(R)` (`¬ IsCofiniteAbelianIdeal R I`).

## Source correspondence

- `main.tex`, Introduction (L195–197), citing `[Ha]` and
  `[MZ, Prop. 2.1]`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_14513

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped DirectSum

section RingAndQuotients

universe u

/-- Hartshorne's ambient complete Noetherian regular local ring `R = k[[x, y, z, w]]`. -/
abbrev HartshorneRing (k : Type u) := MvPowerSeries (Fin 4) k

/-- The first indeterminate `x = X 0` in `HartshorneRing k`. -/
@[expose] noncomputable def hartshorneX (k : Type u) [CommRing k] :
    HartshorneRing k := (MvPowerSeries.X 0 : HartshorneRing k)

/-- Equational unfolding of `hartshorneX`. -/
theorem hartshorneX_def (k : Type u) [CommRing k] : hartshorneX k = MvPowerSeries.X 0 := rfl

/-- The second indeterminate `y = X 1` in `HartshorneRing k`. -/
@[expose] noncomputable def hartshorneY (k : Type u) [CommRing k] :
    HartshorneRing k := (MvPowerSeries.X 1 : HartshorneRing k)

/-- Equational unfolding of `hartshorneY`. -/
theorem hartshorneY_def (k : Type u) [CommRing k] : hartshorneY k = MvPowerSeries.X 1 := rfl

/-- The third indeterminate `z = X 2` in `HartshorneRing k`. -/
@[expose] noncomputable def hartshorneZ (k : Type u) [CommRing k] :
    HartshorneRing k := (MvPowerSeries.X 2 : HartshorneRing k)

/-- Equational unfolding of `hartshorneZ`. -/
theorem hartshorneZ_def (k : Type u) [CommRing k] : hartshorneZ k = MvPowerSeries.X 2 := rfl

/-- The fourth indeterminate `w = X 3` in `HartshorneRing k`. -/
@[expose] noncomputable def hartshorneW (k : Type u) [CommRing k] :
    HartshorneRing k := (MvPowerSeries.X 3 : HartshorneRing k)

/-- Equational unfolding of `hartshorneW`. -/
theorem hartshorneW_def (k : Type u) [CommRing k] : hartshorneW k = MvPowerSeries.X 3 := rfl

/-- The ideal `I = (x, z)` in `HartshorneRing k`. -/
@[expose] noncomputable def hartshorneIdeal (k : Type u) [CommRing k] :
    Ideal (HartshorneRing k) := Ideal.span {hartshorneX k, hartshorneZ k}

/-- Equational unfolding of `hartshorneIdeal`. -/
theorem hartshorneIdeal_def (k : Type u) [CommRing k] :
    hartshorneIdeal k = Ideal.span {hartshorneX k, hartshorneZ k} := rfl

/-- The element `t = x * y - z * w` in `HartshorneRing k`. -/
@[expose] noncomputable def hartshorneRel (k : Type u) [CommRing k] : HartshorneRing k :=
  hartshorneX k * hartshorneY k - hartshorneZ k * hartshorneW k

/-- Equational unfolding of `hartshorneRel`. -/
theorem hartshorneRel_def (k : Type u) [CommRing k] :
    hartshorneRel k = hartshorneX k * hartshorneY k - hartshorneZ k * hartshorneW k := rfl

/-- The quotient module `M = R ⧸ (x * y - z * w)` in Hartshorne's counterexample. -/
abbrev HartshorneQuot (k : Type u) [CommRing k] :=
  HartshorneRing k ⧸ Ideal.span {hartshorneRel k}

/-- `HartshorneRing k` is adically complete at its maximal ideal. -/
theorem hartshorneRing_isAdicComplete (k : Type u) [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal (HartshorneRing k)) (HartshorneRing k) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; exact IsAdicComplete.bot (R := k) k
  exact MvPowerSeries.isAdicComplete_maximalIdeal

/-- `HartshorneRing k` has Krull dimension `4`. -/
theorem hartshorneRing_ringKrullDim (k : Type u) [Field k] :
    ringKrullDim (HartshorneRing k) = 4 := by
  rw [MvPowerSeries.ringKrullDim_fin_of_field]; norm_num

private lemma hartshorneX_ne_zero {k : Type u} [Field k] : hartshorneX k ≠ 0 := fun h ↦ by
  simpa [hartshorneX_def] using congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h

private lemma hartshorneRel_ne_zero {k : Type u} [Field k] : hartshorneRel k ≠ 0 := fun h ↦ by
  let d : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hne : d ≠ Finsupp.single 2 1 + Finsupp.single 3 1 := fun heq ↦ by
    have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) heq; simp [d] at this
  have h1 := congrArg (MvPowerSeries.coeff d) h
  rw [hartshorneRel_def, map_sub, hartshorneX_def, hartshorneY_def, hartshorneZ_def,
    hartshorneW_def, MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.X,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial, one_mul,
    MvPowerSeries.coeff_monomial_same, MvPowerSeries.coeff_monomial_ne hne, sub_zero, map_zero]
    at h1
  exact one_ne_zero h1

private def embFin2 : Fin 2 ↪ Fin 4 :=
  ⟨![1, 3], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩

private noncomputable def quotHartshorneIdealRingEquiv (k : Type u) [CommRing k] :
    (HartshorneRing k ⧸ hartshorneIdeal k) ≃+* MvPowerSeries (Fin 2) k :=
  have hker : RingHom.ker (MvPowerSeries.killCompl (R := k) embFin2).toRingHom =
      hartshorneIdeal k := by
    ext f; rw [RingHom.mem_ker, hartshorneIdeal_def, hartshorneX_def, hartshorneZ_def]
    have hmem := MvPowerSeries.mem_span_X_X_pow_iff (R := k) (by decide : (0 : Fin 4) ≠ 2) 1 f
    simp only [pow_one, Nat.lt_one_iff] at hmem; rw [hmem, MvPowerSeries.ext_iff]
    refine ⟨fun h d hd0 hd2 ↦ ?_, fun h d' ↦ ?_⟩
    · let d' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d 1, d 3]
      have hemb : Finsupp.embDomain embFin2 d' = d := by
        ext j; fin_cases j
        · exact (Finsupp.embDomain_of_notMem_range embFin2 d' 0
            (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).trans hd0.symm
        · exact Finsupp.embDomain_apply_self embFin2 d' 0
        · exact (Finsupp.embDomain_of_notMem_range embFin2 d' 2
            (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).trans hd2.symm
        · exact Finsupp.embDomain_apply_self embFin2 d' 1
      have h0 : MvPowerSeries.coeff d' (MvPowerSeries.killCompl embFin2 f) = 0 := h d'
      rwa [MvPowerSeries.coeff_killCompl, hemb] at h0
    · change MvPowerSeries.coeff d' (MvPowerSeries.killCompl embFin2 f) = 0
      rw [MvPowerSeries.coeff_killCompl]; exact h _
        (Finsupp.embDomain_of_notMem_range _ _ 0 (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi))
        (Finsupp.embDomain_of_notMem_range _ _ 2 (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi))
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective fun g ↦
    ⟨MvPowerSeries.rename embFin2 g, MvPowerSeries.killCompl_rename_app g⟩)

/-- `[x, z]` is a weakly regular sequence on `HartshorneRing k`. -/
theorem hartshorne_isWeaklyRegular (k : Type u) [Field k] :
    RingTheory.Sequence.IsWeaklyRegular
      (ModuleCat.of (HartshorneRing k) (HartshorneRing k))
      [hartshorneX k, hartshorneZ k] := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
  refine ⟨fun a b hab ↦ mul_left_cancel₀ hartshorneX_ne_zero hab, ?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  change IsSMulRegular (QuotSMulTop (hartshorneX k) (HartshorneRing k)) (hartshorneZ k)
  intro q₁ q₂ hq
  rw [← sub_eq_zero] at hq ⊢
  rw [← smul_sub] at hq
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (q₁ - q₂)
  rw [← hm] at hq ⊢
  rw [← Submodule.Quotient.mk_smul] at hq
  rw [Submodule.Quotient.mk_eq_zero] at hq ⊢
  obtain ⟨c, -, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hq
  have hmc : hartshorneZ k * m = hartshorneX k * c := by simpa [smul_eq_mul] using hc.symm
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp (((MvPowerSeries.isPrime_span_X k
    (0 : Fin 4)).mem_or_mem (Ideal.mem_span_singleton.mpr ⟨c, hmc⟩)).resolve_left
    (MvPowerSeries.X_notMem_span_X_of_ne (by decide : (2 : Fin 4) ≠ 0)))
  exact Submodule.smul_mem_pointwise_smul d (hartshorneX k) ⊤ trivial

/-- `depth_I(R) ≥ 2` for `I = (x, z)` and `R = k[[x, y, z, w]]`. -/
theorem hartshorne_two_le_depth (k : Type u) [Field k] :
    (2 : ℕ∞) ≤ (hartshorneIdeal k).depth
      (ModuleCat.of (HartshorneRing k) (HartshorneRing k)) :=
  Ideal.length_le_depth_of_isWeaklyRegular (hartshorneIdeal k) _
    [hartshorneX k, hartshorneZ k] (hartshorne_isWeaklyRegular k) fun r hr ↦ by
      rw [hartshorneIdeal_def]; rcases List.mem_cons.mp hr with rfl | hr'
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [List.mem_singleton.mp hr']; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

end RingAndQuotients

section LocalCohomologyComputation

universe u

private abbrev awayX (k : Type u) [CommRing k] :=
  LocalizedModule (Submonoid.powers (hartshorneX k)) (HartshorneRing k)

private abbrev cokerX (k : Type u) [CommRing k] :=
  awayX k ⧸ LinearMap.range
    (LocalizedModule.mkLinearMap (Submonoid.powers (hartshorneX k)) (HartshorneRing k))

private abbrev cokerZofCokerX (k : Type u) [CommRing k] :=
  LocalizedModule (Submonoid.powers (hartshorneZ k)) (cokerX k) ⧸
    LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers (hartshorneZ k)) (cokerX k))

private noncomputable def powEl {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    Submonoid.powers a := ⟨a ^ n, n, rfl⟩

private lemma mk_eq_powEl {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (a : R) (m : M) {s : Submonoid.powers a} {n : ℕ} (hn : a ^ n = s) :
    LocalizedModule.mk m s = LocalizedModule.mk m (powEl a n) :=
  LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def, powEl, hn]⟩

private lemma powEl_mul {R : Type u} [CommRing R] (a : R) (m n : ℕ) :
    powEl a m * powEl a n = powEl a (m + n) := by ext; simp [powEl, pow_add]

private noncomputable def cokerZBaseMk {k : Type u} [CommRing k] (p q : ℕ)
    (r : HartshorneRing k) : cokerZofCokerX k :=
  Submodule.Quotient.mk (LocalizedModule.mk
    (Submodule.Quotient.mk (LocalizedModule.mk r (powEl (hartshorneX k) p)))
    (powEl (hartshorneZ k) q))

private lemma cokerZBaseMk_zero_left {k : Type u} [CommRing k] (q : ℕ) (r : HartshorneRing k) :
    cokerZBaseMk 0 q r = 0 := by
  have h0 : (Submodule.Quotient.mk (LocalizedModule.mk r (powEl (hartshorneX k) 0)) :
      cokerX k) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨r, LocalizedModule.mk_eq.mpr ⟨1, by simp [powEl, Submonoid.smul_def]⟩⟩
  rw [cokerZBaseMk, h0, LocalizedModule.zero_mk, Submodule.Quotient.mk_zero]

private lemma cokerZBaseMk_zero_right {k : Type u} [CommRing k] (p : ℕ) (r : HartshorneRing k) :
    cokerZBaseMk p 0 r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨Submodule.Quotient.mk (LocalizedModule.mk r (powEl (hartshorneX k) p)),
      LocalizedModule.mk_eq.mpr ⟨1, by simp [powEl, Submonoid.smul_def]⟩⟩

private lemma cokerZBaseMk_smul_x {k : Type u} [CommRing k] (p q : ℕ) (r : HartshorneRing k) :
    hartshorneX k • cokerZBaseMk (p + 1) q r = cokerZBaseMk p q r := by
  rw [cokerZBaseMk, cokerZBaseMk, ← Submodule.Quotient.mk_smul, LocalizedModule.smul'_mk,
    ← Submodule.Quotient.mk_smul, LocalizedModule.smul'_mk]
  congr 3; rw [show powEl (hartshorneX k) (p + 1) =
    powEl (hartshorneX k) 1 * powEl (hartshorneX k) p from by rw [powEl_mul, add_comm]]
  simpa [Submonoid.smul_def, powEl] using
    LocalizedModule.mk_cancel_common_left (powEl (hartshorneX k) 1) (powEl (hartshorneX k) p) r

private lemma cokerZBaseMk_smul_z {k : Type u} [CommRing k] (p q : ℕ) (r : HartshorneRing k) :
    hartshorneZ k • cokerZBaseMk p (q + 1) r = cokerZBaseMk p q r := by
  rw [cokerZBaseMk, cokerZBaseMk, ← Submodule.Quotient.mk_smul, LocalizedModule.smul'_mk]
  congr 1; rw [show powEl (hartshorneZ k) (q + 1) =
    powEl (hartshorneZ k) 1 * powEl (hartshorneZ k) q from by rw [powEl_mul, add_comm]]
  simpa [Submonoid.smul_def, powEl] using LocalizedModule.mk_cancel_common_left
    (powEl (hartshorneZ k) 1) (powEl (hartshorneZ k) q) _

private lemma cokerZBaseMk_smul_x_pow {k : Type u} [CommRing k] (p q d : ℕ)
    (r : HartshorneRing k) :
    hartshorneX k ^ d • cokerZBaseMk (p + d) q r = cokerZBaseMk p q r := by
  induction d generalizing p with
  | zero => simp
  | succ d ih => rw [pow_succ, mul_smul, ← add_assoc, cokerZBaseMk_smul_x, ih]

private lemma cokerZBaseMk_smul_z_pow {k : Type u} [CommRing k] (p q d : ℕ)
    (r : HartshorneRing k) :
    hartshorneZ k ^ d • cokerZBaseMk p (q + d) r = cokerZBaseMk p q r := by
  induction d generalizing q with
  | zero => simp
  | succ d ih => rw [pow_succ, mul_smul, ← add_assoc, cokerZBaseMk_smul_z, ih]

private noncomputable def scCokerAway {R : Type u} [CommRing R] (a : R) (M : Type u)
    [AddCommGroup M] [Module R M] : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (LocalizedModule.mkLinearMap (Submonoid.powers a) M)
    (LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers a) M)).mkQ
    (LinearMap.ext fun m ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩)

private lemma scCokerAway_shortExact {R : Type u} [CommRing R] (a : R) (M : Type u)
    [AddCommGroup M] [Module R M] (hreg : IsSMulRegular M a) : (scCokerAway a M).ShortExact :=
  let f := LocalizedModule.mkLinearMap (Submonoid.powers a) M
  let hex : Function.Exact f (LinearMap.range f).mkQ := fun y ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Set.mem_range]
  { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hex
    mono_f := (ModuleCat.mono_iff_injective _).mpr ((IsLocalizedModule.injective_iff_isRegular
      (S := Submonoid.powers a) (f := f)).mpr fun ⟨_, n, rfl⟩ ↦ hreg.pow n)
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _) }

private lemma dvd_of_z_mul_eq_x_pow_mul {k : Type u} [Field k] (n : ℕ) :
    ∀ a c : HartshorneRing k, hartshorneZ k * a = hartshorneX k ^ n * c →
      ∃ d : HartshorneRing k, hartshorneX k ^ n * d = a := by
  induction n with
  | zero => intro a _ _; exact ⟨a, by simp⟩
  | succ n ih =>
    intro a c h
    have hmem : hartshorneZ k * a ∈ Ideal.span {hartshorneX k} :=
      Ideal.mem_span_singleton.mpr ⟨hartshorneX k ^ n * c, by
        rw [← mul_assoc, ← pow_succ', h]⟩
    obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.mp (((MvPowerSeries.isPrime_span_X k
      (0 : Fin 4)).mem_or_mem hmem).resolve_left
      (MvPowerSeries.X_notMem_span_X_of_ne (by decide : (2 : Fin 4) ≠ 0)))
    have h' : hartshorneZ k * a' = hartshorneX k ^ n * c := by
      apply mul_left_cancel₀ hartshorneX_ne_zero
      calc hartshorneX k * (hartshorneZ k * a')
          = hartshorneZ k * (MvPowerSeries.X 0 * a') := by rw [hartshorneX_def]; ring
        _ = hartshorneX k ^ (n + 1) * c := h
        _ = hartshorneX k * (hartshorneX k ^ n * c) := by rw [pow_succ', mul_assoc]
    obtain ⟨d, hd⟩ := ih a' c h'
    exact ⟨d, by rw [pow_succ', mul_assoc, hd, hartshorneX_def]⟩

private lemma isSMulRegular_cokerX_z (k : Type u) [Field k] :
    IsSMulRegular (cokerX k) (hartshorneZ k) := fun q₁ q₂ hq ↦ by
  rw [← sub_eq_zero] at hq ⊢; rw [← smul_sub] at hq
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (q₁ - q₂)
  rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
  rw [← hy, Submodule.Quotient.mk_eq_zero]
  induction y using LocalizedModule.induction_on with | h a s =>
  obtain ⟨n, hn⟩ := s.2; rw [LocalizedModule.smul'_mk, LinearMap.mem_range] at hq
  obtain ⟨c, hc⟩ := hq; rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq] at hc
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hc
  simp only [Submonoid.smul_def, smul_eq_mul, OneMemClass.coe_one, one_mul, ← hn] at hm
  have hz_mul : hartshorneZ k * a = hartshorneX k ^ n * c :=
    mul_left_cancel₀ (pow_ne_zero m hartshorneX_ne_zero) hm.symm
  obtain ⟨d, hd⟩ := dvd_of_z_mul_eq_x_pow_mul n a c hz_mul
  exact ⟨d, by rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]; exact
    ⟨1, by simp [Submonoid.smul_def, smul_eq_mul, ← hn, ← hd]⟩⟩

private lemma powerTorsion_cokerZofCokerX_eq_top (k : Type u) [Field k] :
    (hartshorneIdeal k).powerTorsion (cokerZofCokerX k) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro q
  obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  induction q₀ using LocalizedModule.induction_on with | h a sz =>
  obtain ⟨j, hj⟩ := sz.2; obtain ⟨a₀, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  induction a₀ using LocalizedModule.induction_on with | h r sx =>
  obtain ⟨i, hi⟩ := sx.2; rw [mk_eq_powEl _ _ hi, mk_eq_powEl _ _ hj]; change cokerZBaseMk i j r ∈ _
  have hx := cokerZBaseMk_smul_x_pow 0 j i r; rw [zero_add, cokerZBaseMk_zero_left] at hx
  have hz := cokerZBaseMk_smul_z_pow i 0 j r; rw [zero_add, cokerZBaseMk_zero_right] at hz
  have hrad : hartshorneIdeal k ≤ ((⊥ : Submodule (HartshorneRing k)
      (cokerZofCokerX k)).colon {cokerZBaseMk i j r}).radical := by
    rw [hartshorneIdeal_def, Ideal.span_le]; intro u hu; rcases hu with rfl | hu'
    · exact Ideal.mem_radical_iff.mpr ⟨i, Submodule.mem_colon_singleton.mpr hx⟩
    · rw [Set.mem_singleton_iff.mp hu']
      exact Ideal.mem_radical_iff.mpr ⟨j, Submodule.mem_colon_singleton.mpr hz⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  exact Ideal.mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ Submodule.mem_colon_singleton.mp (hn ha)⟩

private noncomputable def localCohomologyDeltaEquiv {R : Type u} [CommRing R] (I : Ideal R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (hX₂ : ∀ j : ℕ, IsZero ((localCohomology I j).obj S.X₂)) (i : ℕ) :
    (localCohomology I i).obj S.X₃ ≃ₗ[R] (localCohomology I (i + 1)).obj S.X₁ := by
  have _ := ModuleCat.isZero_iff_subsingleton.mp (hX₂ i)
  have _ := ModuleCat.isZero_iff_subsingleton.mp (hX₂ (i + 1))
  refine LinearEquiv.ofBijective (localCohomology.δ I hS i).hom ⟨?_, fun y ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨w, rfl⟩ := (localCohomology.function_exact_map_g_δ I hS i z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  · exact (localCohomology.function_exact_δ_map_f I hS i y).mp (Subsingleton.elim _ 0)

private lemma scCokerAway_x_shortExact (k : Type u) [Field k] :
    (scCokerAway (hartshorneX k) (HartshorneRing k)).ShortExact :=
  scCokerAway_shortExact _ _ fun _ _ h ↦ mul_left_cancel₀ hartshorneX_ne_zero h

private lemma scCokerAway_z_shortExact (k : Type u) [Field k] :
    (scCokerAway (hartshorneZ k) (cokerX k)).ShortExact :=
  scCokerAway_shortExact _ _ (isSMulRegular_cokerX_z k)

private noncomputable def localCohomologyTwoEquivCokerZ (k : Type u) [Field k] :
    ((localCohomology (hartshorneIdeal k) 2).obj
      (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) ≃ₗ[HartshorneRing k]
      cokerZofCokerX k :=
  let e₁ := localCohomologyDeltaEquiv (hartshorneIdeal k) (scCokerAway_x_shortExact k)
    (fun j ↦ localCohomology.isZero_localizedModule_away_of_mem
      (hartshorneIdeal_def k ▸ Ideal.subset_span (Set.mem_insert _ _)) _ j) 1
  let e₂ := localCohomologyDeltaEquiv (hartshorneIdeal k) (scCokerAway_z_shortExact k)
    (fun j ↦ localCohomology.isZero_localizedModule_away_of_mem
      (hartshorneIdeal_def k ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _ j) 0
  let e₀ := (localCohomology.zeroObjLinearEquiv (hartshorneIdeal k)
      (ModuleCat.of (HartshorneRing k) (cokerZofCokerX k))).trans
      ((LinearEquiv.ofEq _ _ (powerTorsion_cokerZofCokerX_eq_top k)).trans Submodule.topEquiv)
  e₁.symm.trans (e₂.symm.trans e₀)

/-- `H^i_I(R) = 0` (`IsZero`) for every `i ≠ 2`, where `R = k[[x, y, z, w]]` and `I = (x, z)`. -/
theorem hartshorne_isZero_localCohomology_ne_two (k : Type u) [Field k] {i : ℕ} (hi : i ≠ 2) :
    IsZero ((localCohomology (hartshorneIdeal k) i).obj
      (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) := by
  rcases Nat.lt_trichotomy i 2 with hlt | heq | hgt
  · rw [ModuleCat.isZero_iff_subsingleton]
    exact localCohomology.subsingleton_obj_of_lt_depth (hartshorneIdeal k) _
      ((Nat.cast_lt.mpr hlt).trans_le (hartshorne_two_le_depth k))
  · exact absurd heq hi
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 3 := ⟨i - 3, by omega⟩
    have e₁ := localCohomologyDeltaEquiv (hartshorneIdeal k) (scCokerAway_x_shortExact k)
      (fun m ↦ localCohomology.isZero_localizedModule_away_of_mem
        (hartshorneIdeal_def k ▸ Ideal.subset_span (Set.mem_insert _ _)) _ m) (j + 2)
    have e₂ := localCohomologyDeltaEquiv (hartshorneIdeal k) (scCokerAway_z_shortExact k)
      (fun m ↦ localCohomology.isZero_localizedModule_away_of_mem
        (hartshorneIdeal_def k ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _ m) (j + 1)
    have hzQ := localCohomology.isZero_succ_of_powerTorsion_eq_top (hartshorneIdeal k)
      (ModuleCat.of (HartshorneRing k) (cokerZofCokerX k)) (powerTorsion_cokerZofCokerX_eq_top k) j
    rw [ModuleCat.isZero_iff_subsingleton] at hzQ ⊢
    exact (e₂.trans e₁).toEquiv.subsingleton_congr.mp hzQ

private noncomputable def scQuot (k : Type u) [CommRing k] :
    ShortComplex (ModuleCat.{u} (HartshorneRing k)) :=
  ShortComplex.moduleCatMk (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k))
    (Ideal.span {hartshorneRel k}).mkQ
    (LinearMap.ext fun r ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))

private lemma scQuot_shortExact (k : Type u) [Field k] : (scQuot k).ShortExact :=
  let hex : Function.Exact (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k))
      (Ideal.span {hartshorneRel k}).mkQ := fun r ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  let hinj : Function.Injective (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k)) :=
    fun a b h ↦ mul_left_cancel₀ hartshorneRel_ne_zero h
  { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hex
    mono_f := (ModuleCat.mono_iff_injective _).mpr hinj
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _) }

/-- Exactness of `H^2_I(R) --(t*)--> H^2_I(R) → H^2_I(M) → 0` for `R = k[[x, y, z, w]]`,
`I = (x, z)`, `t = x * y - z * w`, and `M = R ⧸ (t)`. -/
theorem hartshorne_exact_localCohomology_two (k : Type u) [Field k] :
    Function.Exact
      ((localCohomology (hartshorneIdeal k) 2).map
        (ModuleCat.ofHom (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k))))
      ((localCohomology (hartshorneIdeal k) 2).map
        (ModuleCat.ofHom (Ideal.span {hartshorneRel k}).mkQ)) ∧
      Function.Surjective
        ((localCohomology (hartshorneIdeal k) 2).map
          (ModuleCat.ofHom (Ideal.span {hartshorneRel k}).mkQ)) := by
  refine ⟨localCohomology.function_exact_map_f_map_g (hartshorneIdeal k) (scQuot_shortExact k) 2,
    fun y ↦ ?_⟩
  have _ : Subsingleton ((localCohomology (hartshorneIdeal k) (2 + 1)).obj (scQuot k).X₁) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (hartshorne_isZero_localCohomology_ne_two k (by decide : 2 + 1 ≠ 2))
  exact (localCohomology.function_exact_map_g_δ (hartshorneIdeal k) (scQuot_shortExact k) 2 y).mp
    (Subsingleton.elim _ 0)

/-- `H^2_I(R) ⧸ im(t*) ≃ₗ[R] H^2_I(M)` identifying `coker(t*)` with `H^2_I(M)`. -/
noncomputable def hartshorne_localCohomology_two_quot_linearEquiv (k : Type u) [Field k] :
    ((localCohomology (hartshorneIdeal k) 2).obj
        (ModuleCat.of (HartshorneRing k) (HartshorneRing k)) ⧸
      LinearMap.range ((localCohomology (hartshorneIdeal k) 2).map
        (ModuleCat.ofHom (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k)))).hom)
      ≃ₗ[HartshorneRing k]
      (localCohomology (hartshorneIdeal k) 2).obj
        (ModuleCat.of (HartshorneRing k) (HartshorneQuot k)) :=
  let g := ((localCohomology (hartshorneIdeal k) 2).map
    (ModuleCat.ofHom (Ideal.span {hartshorneRel k}).mkQ)).hom
  let f := ((localCohomology (hartshorneIdeal k) 2).map
    (ModuleCat.ofHom (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k)))).hom
  (Submodule.quotEquivOfEq (LinearMap.range f) (LinearMap.ker g)
    (hartshorne_exact_localCohomology_two k).1.linearMap_ker_eq.symm).trans
    (g.quotKerEquivOfSurjective (hartshorne_exact_localCohomology_two k).2)

private lemma localCohomology_mulLeft_eq_smul (k : Type u) [Field k] (t : HartshorneRing k) :
    ((localCohomology (hartshorneIdeal k) 2).map
      (ModuleCat.ofHom (LinearMap.mulLeft (HartshorneRing k) t))).hom =
      LinearMap.lsmul (HartshorneRing k) _ t := by
  have hm : ModuleCat.ofHom (LinearMap.mulLeft (HartshorneRing k) t) =
      t • 𝟙 (ModuleCat.of (HartshorneRing k) (HartshorneRing k)) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; rfl
  apply LinearMap.ext; intro α; rw [hm, Functor.map_smul, CategoryTheory.Functor.map_id]; rfl

end LocalCohomologyComputation

section CofinitenessAndDimension

universe u

private lemma subsingleton_ext_of_bijective_smul_right {R : Type u} [CommRing R]
    (I : Ideal R) {M : Type u} [AddCommGroup M] [Module R M] {r : R} (hr : r ∈ I)
    (hbij : Function.Bijective (fun m : M ↦ r • m)) (j : ℕ) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M) j) :=
  subsingleton_of_forall_eq 0 fun α ↦ by
    let eM : M ≃ₗ[R] M := LinearEquiv.ofBijective (LinearMap.lsmul R M r) hbij
    have h0 : r • α = 0 := Ext.smul_eq_zero_of_mem_annihilator_left
      (by rwa [Ideal.annihilator_quotient]) α
    have heq : eM.toModuleIso.hom = r • 𝟙 (ModuleCat.of R M) := by ext m; rfl
    exact (TauCeti.extAddEquivOfIso (Iso.refl (ModuleCat.of R (R ⧸ I)))
      eM.toModuleIso j).map_eq_zero_iff.mp (by
      rw [TauCeti.extAddEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp, heq,
        ← Ext.smul_eq_comp_mk₀, h0])

private noncomputable def extShiftLinearEquiv {R : Type u} [CommRing R]
    (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (hmid : ∀ j : ℕ, Subsingleton (Ext X S.X₂ j)) (i : ℕ) :
    Ext X S.X₃ i ≃ₗ[R] Ext X S.X₁ (i + 1) :=
  LinearEquiv.ofBijective (Ext.postcompOfLinear hS.extClass R X (rfl : i + 1 = i + 1))
    ⟨(injective_iff_map_eq_zero _).mpr fun α hα ↦ by
      obtain ⟨β, rfl⟩ := (TauCeti.exact_postcompOfLinear₃ R hS X i (i + 1) rfl α).mp hα
      rw [Subsingleton.elim β 0, map_zero],
    fun γ ↦ (TauCeti.exact_postcompOfLinear₁ R hS X i (i + 1) rfl γ).mp (Subsingleton.elim _ 0)⟩

/-- **`[MZ, Proposition 2.1]`**: `H^2_I(R)` is `I`-cofinite for `R = k[[x, y, z, w]]` and
`I = (x, z)`. -/
theorem hartshorne_localCohomology_two_isCofinite (k : Type u) [Field k] :
    IsCofinite (HartshorneRing k) (hartshorneIdeal k)
      ((localCohomology (hartshorneIdeal k) 2).obj
        (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) := by
  rw [isCofinite_iff_of_linearEquiv (hartshorneIdeal k) (localCohomologyTwoEquivCokerZ k),
    isCofinite_iff_of_sameUniv]
  refine ⟨(localCohomologyTwoEquivCokerZ k).support_eq ▸
      localCohomology.support_obj_subset_zeroLocus (hartshorneIdeal k) 2 _, fun j ↦ ?_⟩
  have hbijX : Function.Bijective (fun m : awayX k ↦ hartshorneX k • m) :=
    (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (hartshorneX k)) (HartshorneRing k))
      ⟨hartshorneX k, Submonoid.mem_powers _⟩)
  have hbijZ : Function.Bijective
      (fun m : LocalizedModule (Submonoid.powers (hartshorneZ k)) (cokerX k) ↦
        hartshorneZ k • m) :=
    (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (hartshorneZ k)) (cokerX k))
      ⟨hartshorneZ k, Submonoid.mem_powers _⟩)
  let X := ModuleCat.of (HartshorneRing k) (HartshorneRing k ⧸ hartshorneIdeal k)
  have eZ := extShiftLinearEquiv X (scCokerAway_z_shortExact k)
    (subsingleton_ext_of_bijective_smul_right (hartshorneIdeal k)
      (hartshorneIdeal_def k ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hbijZ) j
  have eX := extShiftLinearEquiv X (scCokerAway_x_shortExact k)
    (subsingleton_ext_of_bijective_smul_right (hartshorneIdeal k)
      (hartshorneIdeal_def k ▸ Ideal.subset_span (Set.mem_insert _ _)) hbijX) (j + 1)
  have _ : Module.Finite (HartshorneRing k) (HartshorneRing k ⧸ hartshorneIdeal k) :=
    Module.Finite.quotient (HartshorneRing k) (hartshorneIdeal k)
  have _ : Module.Finite (HartshorneRing k)
      (Ext X (scCokerAway (hartshorneX k) (HartshorneRing k)).X₁ (j + 2)) :=
    ModuleCat.finite_ext (HartshorneRing k) X
      (ModuleCat.of (HartshorneRing k) (HartshorneRing k)) (j + 2)
  exact Module.Finite.equiv (eZ.trans eX).symm

private noncomputable def cokerZBase {k : Type u} [CommRing k] : cokerZofCokerX k :=
  cokerZBaseMk 1 1 1

private lemma cokerZBase_smul_eq_zero_iff (k : Type u) [Field k] (r : HartshorneRing k) :
    r • cokerZBase (k := k) = 0 ↔ r ∈ hartshorneIdeal k := by
  constructor
  · intro hr
    rw [cokerZBase, cokerZBaseMk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at hr
    obtain ⟨a, ha⟩ := hr; rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk] at ha
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    induction b using LocalizedModule.induction_on with | h b₀ sx =>
    obtain ⟨p, hp⟩ := sx.2; rw [LocalizedModule.mk_eq] at ha
    obtain ⟨⟨_, k₁, rfl⟩, hk₁⟩ := ha
    simp only [Submonoid.smul_def, one_smul, ← Submodule.Quotient.mk_smul,
      LocalizedModule.smul'_mk, powEl, pow_one, smul_eq_mul, mul_one] at hk₁
    rw [mk_eq_powEl (hartshorneX k) (hartshorneZ k ^ k₁ * r) (pow_one (hartshorneX k))] at hk₁
    have hsub : (Submodule.Quotient.mk (LocalizedModule.mk (hartshorneZ k ^ k₁ * r)
          (powEl (hartshorneX k) 1)) : cokerX k) =
        (Submodule.Quotient.mk (LocalizedModule.mk (hartshorneZ k ^ (k₁ + 1) * b₀) sx) :
          cokerX k) := by rw [← hk₁, pow_add, pow_one, mul_assoc]
    obtain ⟨c, hc⟩ := (Submodule.Quotient.eq _).mp hsub
    rw [LocalizedModule.mkLinearMap_apply, mk_eq_powEl _ _ hp, eq_sub_iff_add_eq,
      LocalizedModule.mk_add_mk, one_mul, LocalizedModule.mk_eq] at hc
    obtain ⟨⟨_, s, rfl⟩, hs⟩ := hc
    simp only [Submonoid.smul_def, smul_eq_mul, OneMemClass.coe_one, one_mul, powEl, pow_one] at hs
    have h' := mul_left_cancel₀ (pow_ne_zero s hartshorneX_ne_zero) hs
    have hid : r * (hartshorneX k ^ p * hartshorneZ k ^ k₁) =
        c * hartshorneX k ^ (p + 1) + (hartshorneX k * b₀) * hartshorneZ k ^ (k₁ + 1) := by
      rw [pow_succ']; linear_combination -h'
    rw [hartshorneX_def, hartshorneZ_def, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      one_mul] at hid
    rw [hartshorneIdeal_def, hartshorneX_def, hartshorneZ_def]
    simpa only [pow_one] using
      (MvPowerSeries.mem_span_X_X_pow_iff (R := k) (by decide : (0 : Fin 4) ≠ 2) 1 r).2
        fun d hd0 hd2 ↦ by
          have hcoeff := congrArg
            (MvPowerSeries.coeff (d + (Finsupp.single 0 p + Finsupp.single 2 k₁))) hid
          rw [MvPowerSeries.coeff_add_mul_monomial, mul_one, map_add,
            MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial] at hcoeff
          have hnot0 : ¬ (Finsupp.single (0 : Fin 4) (p + 1) ≤
              d + (Finsupp.single 0 p + Finsupp.single 2 k₁)) := by
            rw [Finsupp.single_le_iff]; simp at hd0 ⊢; omega
          have hnot2 : ¬ (Finsupp.single (2 : Fin 4) (k₁ + 1) ≤
              d + (Finsupp.single 0 p + Finsupp.single 2 k₁)) := by
            rw [Finsupp.single_le_iff]; simp at hd2 ⊢; omega
          rw [ite_eq_right hnot0, ite_eq_right hnot2, add_zero] at hcoeff; exact hcoeff
  · rw [hartshorneIdeal_def, Ideal.mem_span_pair]; rintro ⟨a, b, rfl⟩
    have hx0 : hartshorneX k • cokerZBase (k := k) = 0 := by
      rw [cokerZBase, cokerZBaseMk_smul_x, cokerZBaseMk_zero_left]
    have hz0 : hartshorneZ k • cokerZBase (k := k) = 0 := by
      rw [cokerZBase, cokerZBaseMk_smul_z, cokerZBaseMk_zero_right]
    rw [add_smul, mul_smul, mul_smul, hx0, hz0, smul_zero, smul_zero, add_zero]

/-- `Supp_R(H^2_I(R)) = Supp_R(⨁ i, H^i_I(R)) = Supp_R(R ⧸ I)`. -/
theorem hartshorne_support_localCohomology_two (k : Type u) [Field k] :
    Module.support (HartshorneRing k)
        ((localCohomology (hartshorneIdeal k) 2).obj
          (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) =
      Module.support (HartshorneRing k)
        (⨁ i : ℕ, (localCohomology (hartshorneIdeal k) i).obj
          (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) ∧
      Module.support (HartshorneRing k)
          (⨁ i : ℕ, (localCohomology (hartshorneIdeal k) i).obj
            (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) =
        Module.support (HartshorneRing k) (HartshorneRing k ⧸ hartshorneIdeal k) := by
  let R := HartshorneRing k; let I := hartshorneIdeal k
  have hsub1 : Module.support R ((localCohomology I 2).obj (ModuleCat.of R R)) ⊆
      Module.support R (R ⧸ I) :=
    (Module.support_quotient_ideal I).symm ▸ localCohomology.support_obj_subset_zeroLocus I 2 _
  have hsub2 : Module.support R (R ⧸ I) ⊆
      Module.support R ((localCohomology I 2).obj (ModuleCat.of R R)) := by
    have he₀ : cokerZBase (k := k) ∈ Submodule.torsionBySet R (cokerZofCokerX k) I :=
      (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦
        (cokerZBase_smul_eq_zero_iff k r).mpr hr
    let ι : (R ⧸ I) →ₗ[R] cokerZofCokerX k :=
      (I.quotientLinearMapEquivTorsionBySet (cokerZofCokerX k)).symm ⟨cokerZBase, he₀⟩
    have hinj : Function.Injective ι := (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Ideal.quotientLinearMapEquivTorsionBySet_symm_apply_mk] at hq
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((cokerZBase_smul_eq_zero_iff k r).mp hq)
    rw [(localCohomologyTwoEquivCokerZ k).support_eq]
    exact Module.support_subset_of_injective ι hinj
  have hsum : Module.support R (⨁ i : ℕ, (localCohomology I i).obj (ModuleCat.of R R)) =
      Module.support R ((localCohomology I 2).obj (ModuleCat.of R R)) := by
    rw [Module.support_directSum]
    refine le_antisymm (Set.iUnion_subset fun i ↦ ?_)
      (Set.subset_iUnion (fun i : ℕ ↦ Module.support R ((localCohomology I i).obj _)) 2)
    by_cases hi : i = 2
    · subst hi; exact le_rfl
    · have _ := ModuleCat.isZero_iff_subsingleton.mp (hartshorne_isZero_localCohomology_ne_two k hi)
      rw [Module.support_eq_empty]; exact Set.empty_subset _
  exact ⟨hsum.symm, hsum.trans (le_antisymm hsub1 hsub2)⟩

/-- `dim_R(H^2_I(R)) = 2`. -/
theorem hartshorne_supportDim_localCohomology_two (k : Type u) [Field k] :
    Module.supportDim (HartshorneRing k)
      ((localCohomology (hartshorneIdeal k) 2).obj
        (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) = 2 := by
  obtain ⟨h1, h2⟩ := hartshorne_support_localCohomology_two k
  rw [Module.supportDim_eq_of_support_eq (h1.trans h2), Module.supportDim_quotient_eq_ringKrullDim,
    RingEquiv.ringKrullDim (quotHartshorneIdealRingEquiv k),
    MvPowerSeries.ringKrullDim_fin_of_field]
  norm_num

/-- By Theorem 2.5 (`PositiveDim.theorem_2_5`), `dim R / (I + Ann_R H^2_I(R)) = 2`. -/
theorem hartshorne_quot_annihilator_dim_two (k : Type u) [Field k] :
    ringKrullDim (HartshorneRing k ⧸ (hartshorneIdeal k ⊔ Module.annihilator (HartshorneRing k)
      ((localCohomology (hartshorneIdeal k) 2).obj
        (ModuleCat.of (HartshorneRing k) (HartshorneRing k))))) = 2 := by
  have _ := hartshorneRing_isAdicComplete k
  have hdim := hartshorne_supportDim_localCohomology_two k
  have _ : Nontrivial ((localCohomology (hartshorneIdeal k) 2).obj
      (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) := by
    by_contra hnot; have _ := not_nontrivial_iff_subsingleton.mp hnot
    have _ : IsEmpty (∅ : Set (PrimeSpectrum (HartshorneRing k))) := Set.isEmpty_coe_sort.mpr rfl
    have hbot : Module.supportDim (HartshorneRing k)
        ((localCohomology (hartshorneIdeal k) 2).obj
          (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) = ⊥ := by
      rw [Module.supportDim, Module.support_eq_empty]; exact Order.krullDim_eq_bot
    rw [hbot] at hdim; cases hdim
  exact (theorem_2_5 (hartshorne_localCohomology_two_isCofinite k)).trans hdim

end CofinitenessAndDimension

section NonCofinitenessCounterexample

universe u

private lemma powers_ex {R : Type*} [Monoid R] {a : R} (s : Submonoid.powers a) :
    ∃ n : ℕ, a ^ n = s := s.2

private lemma shift_pow_apply {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (a : R) (f : M → ℕ → N) (hshift : ∀ m n, f (a • m) (n + 1) = f m n)
    (m : M) (n d : ℕ) : f (a ^ d • m) (n + d) = f m n := by
  induction d generalizing m n with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_smul, ← add_assoc, hshift, ih]

private lemma liftPow_wd {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (hreg : IsSMulRegular M a) (f : M → ℕ → N)
    (hshift : ∀ m n, f (a • m) (n + 1) = f m n) :
    ∀ p q : M × Submonoid.powers a, p ≈ q →
      f p.1 (powers_ex p.2).choose = f q.1 (powers_ex q.2).choose := by
  rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨⟨_, u, rfl⟩, hu⟩
  have hm₁ := (powers_ex s₁).choose_spec; have hm₂ := (powers_ex s₂).choose_spec
  simp only [Submonoid.smul_def] at hu; rw [← hm₁, ← hm₂] at hu
  rw [← shift_pow_apply a f hshift m₁ _ _, (hreg.pow u) hu, add_comm, shift_pow_apply a f hshift]

private noncomputable def liftPowFun {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (hreg : IsSMulRegular M a) (f : M → ℕ → N)
    (hshift : ∀ m n, f (a • m) (n + 1) = f m n)
    (ξ : LocalizedModule (Submonoid.powers a) M) : N :=
  LocalizedModule.liftOn ξ (fun p ↦ f p.1 (powers_ex p.2).choose) (liftPow_wd a hreg f hshift)

private lemma liftPowFun_mk {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (hreg : IsSMulRegular M a) (f : M → ℕ → N)
    (hshift : ∀ m n, f (a • m) (n + 1) = f m n) (m : M) (n : ℕ) :
    liftPowFun a hreg f hshift (LocalizedModule.mk m (powEl a n)) = f m n := by
  rw [liftPowFun, LocalizedModule.liftOn_mk]
  set n' := (powers_ex (powEl a n)).choose
  have hn' : a ^ n' = a ^ n := (powers_ex (powEl a n)).choose_spec
  rw [← shift_pow_apply a f hshift m n' n, ← hn', add_comm n' n, shift_pow_apply a f hshift]

private noncomputable def liftPow {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] (a : R) (hreg : IsSMulRegular M a) (f : M → ℕ → N)
    (hadd : ∀ m₁ m₂ n, f (m₁ + m₂) n = f m₁ n + f m₂ n)
    (hshift : ∀ m n, f (a • m) (n + 1) = f m n) :
    LocalizedModule (Submonoid.powers a) M →+ N where
  toFun := liftPowFun a hreg f hshift
  map_zero' := by
    rw [← LocalizedModule.zero_mk (powEl a 0), liftPowFun_mk]
    exact (add_left_cancel (a := f 0 0) (by rw [← hadd, zero_add, add_zero])).symm
  map_add' ξ₁ ξ₂ := by
    induction ξ₁ using LocalizedModule.induction_on with | h m₁ s₁ =>
    induction ξ₂ using LocalizedModule.induction_on with | h m₂ s₂ =>
    obtain ⟨n₁, hn₁⟩ := s₁.2; obtain ⟨n₂, hn₂⟩ := s₂.2
    rw [mk_eq_powEl _ _ hn₁, mk_eq_powEl _ _ hn₂, LocalizedModule.mk_add_mk, powEl_mul,
      liftPowFun_mk, liftPowFun_mk, liftPowFun_mk]
    have h1 := shift_pow_apply a f hshift m₁ n₁ n₂
    have h2 := shift_pow_apply a f hshift m₂ n₂ n₁; rw [add_comm n₂ n₁] at h2
    rw [← h1, ← h2, ← hadd, Submonoid.smul_def, Submonoid.smul_def]; rfl

private lemma liftPow_mk {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] (a : R) (hreg : IsSMulRegular M a) (f : M → ℕ → N)
    (hadd : ∀ m₁ m₂ n, f (m₁ + m₂) n = f m₁ n + f m₂ n)
    (hshift : ∀ m n, f (a • m) (n + 1) = f m n) (m : M) (n : ℕ) :
    liftPow a hreg f hadd hshift (LocalizedModule.mk m (powEl a n)) = f m n :=
  liftPowFun_mk a hreg f hshift m n

private noncomputable def relRange (k : Type u) [Field k] :
    Submodule (HartshorneRing k) (cokerZofCokerX k) :=
  LinearMap.range (LinearMap.lsmul (HartshorneRing k) (cokerZofCokerX k) (hartshorneRel k))

private abbrev cokerZQuot (k : Type u) [Field k] := cokerZofCokerX k ⧸ relRange k

private noncomputable def cokerZMk {k : Type u} [Field k] (p q : ℕ) :
    HartshorneRing k →ₗ[HartshorneRing k] cokerZQuot k :=
  (relRange k).mkQ.comp ({
    toFun := cokerZBaseMk p q
    map_add' := fun r₁ r₂ ↦ by simp only [cokerZBaseMk, ← Submodule.Quotient.mk_add,
      LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_left]
    map_smul' := fun c r ↦ by simp only [cokerZBaseMk, RingHom.id_apply,
      ← Submodule.Quotient.mk_smul, LocalizedModule.smul'_mk, smul_eq_mul] } :
    HartshorneRing k →ₗ[HartshorneRing k] cokerZofCokerX k)

private lemma cokerZMk_apply {k : Type u} [Field k] (p q : ℕ) (r : HartshorneRing k) :
    cokerZMk p q r = (relRange k).mkQ (cokerZBaseMk p q r) := rfl

private lemma cokerZMk_rel {k : Type u} [Field k] (p q : ℕ) (r : HartshorneRing k) :
    cokerZMk p q (hartshorneRel k * r) = 0 := by
  rw [← smul_eq_mul, map_smul, cokerZMk_apply, ← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩

private lemma cokerZMk_mul_x_pow_zero {k : Type u} [Field k] (q d : ℕ) (r : HartshorneRing k) :
    cokerZMk d q (hartshorneX k ^ d * r) = 0 := by
  rw [← smul_eq_mul, map_smul, cokerZMk_apply, ← map_smul]
  have h0 := cokerZBaseMk_smul_x_pow 0 q d r
  rw [zero_add, cokerZBaseMk_zero_left] at h0; rw [h0, map_zero]

private lemma cokerZMk_mul_z_pow {k : Type u} [Field k] (p q d : ℕ) (r : HartshorneRing k) :
    cokerZMk p (q + d) (hartshorneZ k ^ d * r) = cokerZMk p q r := by
  rw [← smul_eq_mul, map_smul, cokerZMk_apply, ← map_smul, cokerZBaseMk_smul_z_pow]; rfl

private noncomputable def vSeq (k : Type u) [Field k] (n : ℕ) : cokerZQuot k :=
  cokerZMk (n + 1) 1 (hartshorneW k ^ n)

private lemma vSeq_mem_torsionBySet (k : Type u) [Field k] (n : ℕ) :
    vSeq k n ∈ Submodule.torsionBySet (HartshorneRing k) (cokerZQuot k) (hartshorneIdeal k) := by
  rw [Submodule.mem_torsionBySet_iff, hartshorneIdeal_def]
  rintro ⟨r, hr⟩; rw [SetLike.mem_coe, Ideal.mem_span_pair] at hr; obtain ⟨a, b, rfl⟩ := hr
  have hx : hartshorneX k • vSeq k n = 0 := by
    obtain ⟨q, hq⟩ := (Commute.all (hartshorneX k * hartshorneY k)
      (hartshorneZ k * hartshorneW k)).sub_dvd_pow_sub_pow n
    have hzw : hartshorneZ k ^ n * hartshorneW k ^ n =
        hartshorneX k ^ n * hartshorneY k ^ n - hartshorneRel k * q := by
      rw [← mul_pow, ← mul_pow, hartshorneRel_def]; linear_combination -hq
    have hx_smul : hartshorneX k • cokerZMk (n + 1) 1 (hartshorneW k ^ n) =
        cokerZMk n 1 (hartshorneW k ^ n) := by
      rw [cokerZMk_apply, ← map_smul, cokerZBaseMk_smul_x]; rfl
    rw [vSeq, hx_smul, ← cokerZMk_mul_z_pow n 1 n (hartshorneW k ^ n), hzw, map_sub,
      cokerZMk_rel, sub_zero, cokerZMk_mul_x_pow_zero]
  have hz : hartshorneZ k • vSeq k n = 0 := by
    rw [vSeq, cokerZMk_apply, ← map_smul, cokerZBaseMk_smul_z, cokerZBaseMk_zero_right, map_zero]
  rw [add_smul, mul_smul, mul_smul, hx, hz, smul_zero, smul_zero, add_zero]

private noncomputable def toricTargets (k : Type u) [CommRing k] : Fin 4 → HartshorneRing k :=
  ![MvPowerSeries.X 0 * MvPowerSeries.X 2, MvPowerSeries.X 1 * MvPowerSeries.X 3,
    MvPowerSeries.X 0 * MvPowerSeries.X 3, MvPowerSeries.X 1 * MvPowerSeries.X 2]

private noncomputable def toricPhi (k : Type u) [CommRing k] :
    HartshorneRing k →ₐ[k] HartshorneRing k :=
  MvPowerSeries.substAlgHom (a := toricTargets k)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s <;> simp [toricTargets, map_mul])

private lemma toricPhi_X (k : Type u) [CommRing k] (i : Fin 4) :
    toricPhi k (MvPowerSeries.X i) = toricTargets k i := by
  rw [toricPhi, MvPowerSeries.substAlgHom_X]

private lemma toricPhi_rel (k : Type u) [CommRing k] : toricPhi k (hartshorneRel k) = 0 := by
  rw [hartshorneRel_def, hartshorneX_def, hartshorneY_def, hartshorneZ_def, hartshorneW_def,
    map_sub, map_mul, map_mul, toricPhi_X, toricPhi_X, toricPhi_X, toricPhi_X]
  simp [toricTargets]; ring

private noncomputable def targetExp2 (N p q : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (p + q - (N + 2)) + Finsupp.single 1 N +
    Finsupp.single 2 (p - 1) + Finsupp.single 3 (q - 1)

private noncomputable def rawL2 {k : Type u} [CommRing k] (N : ℕ)
    (r : HartshorneRing k) (p q : ℕ) : k :=
  if 1 ≤ p ∧ 1 ≤ q ∧ N + 2 ≤ p + q then
    MvPowerSeries.coeff (targetExp2 N p q) (toricPhi k r)
  else 0

private lemma rawL2_add {k : Type u} [CommRing k] (N : ℕ) (r₁ r₂ : HartshorneRing k) (p q : ℕ) :
    rawL2 N (r₁ + r₂) p q = rawL2 N r₁ p q + rawL2 N r₂ p q := by
  simp only [rawL2, map_add]; split_ifs <;> simp

private lemma rawL2_shift_aux {k : Type u} [CommRing k] (N : ℕ) (r v : HartshorneRing k)
    (e : Fin 4 →₀ ℕ) (hv : toricPhi k v = MvPowerSeries.monomial e 1) {p q p' q' : ℕ}
    (himp : (1 ≤ p ∧ 1 ≤ q ∧ N + 2 ≤ p + q) → (1 ≤ p' ∧ 1 ≤ q' ∧ N + 2 ≤ p' + q'))
    (hstep : (1 ≤ p ∧ 1 ≤ q ∧ N + 2 ≤ p + q) → (1 ≤ p' ∧ 1 ≤ q' ∧ N + 2 ≤ p' + q') →
      targetExp2 N p' q' = targetExp2 N p q + e)
    (hnot : (1 ≤ p' ∧ 1 ≤ q' ∧ N + 2 ≤ p' + q') → ¬ (1 ≤ p ∧ 1 ≤ q ∧ N + 2 ≤ p + q) →
      ¬ (e ≤ targetExp2 N p' q')) :
    rawL2 N (v • r) p' q' = rawL2 N r p q := by
  have hmul : toricPhi k (v • r) = toricPhi k r * MvPowerSeries.monomial e 1 := by
    rw [smul_eq_mul, mul_comm, map_mul, hv]
  simp only [rawL2]; split_ifs with h' h h
  · rw [hmul, hstep h h', MvPowerSeries.coeff_add_mul_monomial, mul_one]
  · rw [hmul, MvPowerSeries.coeff_mul_monomial]; exact ite_eq_right (hnot h' h)
  · exact absurd (himp h) h'
  · rfl

private lemma rawL2_shift_x {k : Type u} [CommRing k] (N : ℕ) (r : HartshorneRing k) (p q : ℕ) :
    rawL2 N (hartshorneX k • r) (p + 1) q = rawL2 N r p q :=
  rawL2_shift_aux N r (hartshorneX k) (Finsupp.single 0 1 + Finsupp.single 2 1)
    (by rw [hartshorneX_def, toricPhi_X, toricTargets]; simp [MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial])
    (by omega)
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by ext j; fin_cases j <;> simp [targetExp2] <;> omega)
    (fun h' h hle ↦ by
      have h0 := hle 0; have h2 := hle 2; simp [targetExp2] at h0 h2; omega)

private lemma rawL2_shift_z {k : Type u} [CommRing k] (N : ℕ) (r : HartshorneRing k) (p q : ℕ) :
    rawL2 N (hartshorneZ k • r) p (q + 1) = rawL2 N r p q :=
  rawL2_shift_aux N r (hartshorneZ k) (Finsupp.single 0 1 + Finsupp.single 3 1)
    (by rw [hartshorneZ_def, toricPhi_X, toricTargets]; simp [MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial])
    (by omega)
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by ext j; fin_cases j <;> simp [targetExp2] <;> omega)
    (fun h' h hle ↦ by
      have h0 := hle 0; have h3 := hle 3; simp [targetExp2] at h0 h3; omega)

private lemma isSMulRegular_hartshorneX (k : Type u) [Field k] :
    IsSMulRegular (HartshorneRing k) (hartshorneX k) :=
  fun _ _ h ↦ mul_left_cancel₀ hartshorneX_ne_zero h

private noncomputable def cokerXFunc (k : Type u) [Field k] (N q : ℕ) : cokerX k →+ k :=
  QuotientAddGroup.lift _ (liftPow (hartshorneX k) (isSMulRegular_hartshorneX k)
    (fun r p ↦ rawL2 N r p q) (fun r₁ r₂ p ↦ rawL2_add N r₁ r₂ p q)
    (fun r p ↦ rawL2_shift_x N r p q)) fun y hy ↦ by
    obtain ⟨r, rfl⟩ := LinearMap.mem_range.mp hy
    rw [AddMonoidHom.mem_ker, LocalizedModule.mkLinearMap_apply,
      mk_eq_powEl _ _ (pow_zero (hartshorneX k)), liftPow_mk]
    simp [rawL2]

private lemma cokerXFunc_mk (k : Type u) [Field k] (N q : ℕ) (r : HartshorneRing k) (p : ℕ) :
    cokerXFunc k N q (Submodule.Quotient.mk (LocalizedModule.mk r (powEl (hartshorneX k) p))) =
      rawL2 N r p q :=
  liftPowFun_mk (R := HartshorneRing k) (hartshorneX k) (isSMulRegular_hartshorneX k)
    (fun r p ↦ rawL2 N r p q) (fun r p ↦ rawL2_shift_x N r p q) r p

private lemma cokerXFunc_z_shift (k : Type u) [Field k] (N : ℕ) (c : cokerX k) (q : ℕ) :
    cokerXFunc k N (q + 1) (hartshorneZ k • c) = cokerXFunc k N q c := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  induction y using LocalizedModule.induction_on with | h r sx =>
  obtain ⟨p, hp⟩ := sx.2
  rw [mk_eq_powEl _ _ hp, ← Submodule.Quotient.mk_smul, LocalizedModule.smul'_mk,
    cokerXFunc_mk, cokerXFunc_mk, rawL2_shift_z]

private noncomputable def cokerZFun (k : Type u) [Field k] (N : ℕ) :
    LocalizedModule (Submonoid.powers (hartshorneZ k)) (cokerX k) →+ k :=
  liftPow (hartshorneZ k) (isSMulRegular_cokerX_z k) (fun c q ↦ cokerXFunc k N q c)
    (fun c₁ c₂ _q ↦ map_add _ c₁ c₂) (cokerXFunc_z_shift k N)

private noncomputable def cokerZFunQ (k : Type u) [Field k] (N : ℕ) : cokerZofCokerX k →+ k :=
  QuotientAddGroup.lift _ (cokerZFun k N) fun y hy ↦ by
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hy
    rw [AddMonoidHom.mem_ker, LocalizedModule.mkLinearMap_apply,
      mk_eq_powEl _ _ (pow_zero (hartshorneZ k)), cokerZFun, liftPow_mk]
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    induction a using LocalizedModule.induction_on with | h r sx =>
    obtain ⟨p, hp⟩ := sx.2; rw [mk_eq_powEl _ _ hp, cokerXFunc_mk]; simp [rawL2]

private lemma cokerZFunQ_mk (k : Type u) [Field k] (N : ℕ)
    (ξ : LocalizedModule (Submonoid.powers (hartshorneZ k)) (cokerX k)) :
    cokerZFunQ k N (Submodule.Quotient.mk ξ) = cokerZFun k N ξ := rfl

private noncomputable def cokerZQuotFunc (k : Type u) [Field k] (N : ℕ) : cokerZQuot k →+ k :=
  QuotientAddGroup.lift (relRange k).toAddSubgroup (cokerZFunQ k N) fun y hy ↦ by
    obtain ⟨c, rfl⟩ := hy; obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [AddMonoidHom.mem_ker, LinearMap.lsmul_apply, ← Submodule.Quotient.mk_smul, cokerZFunQ_mk]
    induction ξ using LocalizedModule.induction_on with | h a sz =>
    obtain ⟨q, hq⟩ := sz.2
    rw [mk_eq_powEl _ _ hq, LocalizedModule.smul'_mk, cokerZFun, liftPow_mk]
    obtain ⟨a₀, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    induction a₀ using LocalizedModule.induction_on with | h r sx =>
    obtain ⟨p, hp⟩ := sx.2
    rw [mk_eq_powEl _ _ hp, ← Submodule.Quotient.mk_smul, LocalizedModule.smul'_mk,
      cokerXFunc_mk, rawL2]
    split_ifs <;> simp [smul_eq_mul, map_mul, toricPhi_rel]

private lemma cokerZQuotFunc_mkQ (k : Type u) [Field k] (N : ℕ) (x : cokerZofCokerX k) :
    cokerZQuotFunc k N ((relRange k).mkQ x) = cokerZFunQ k N x := rfl

private lemma cokerZQuotFunc_mk (k : Type u) [Field k] (N p q : ℕ) (r : HartshorneRing k) :
    cokerZQuotFunc k N (cokerZMk p q r) = rawL2 N r p q := by
  rw [cokerZMk_apply, cokerZBaseMk, cokerZQuotFunc_mkQ, cokerZFunQ_mk, cokerZFun, liftPow_mk,
    cokerXFunc_mk]

private lemma cokerZQuotFunc_vSeq (k : Type u) [Field k] (N : ℕ) :
    cokerZQuotFunc k N (vSeq k N) = 1 := by
  rw [vSeq, cokerZQuotFunc_mk, rawL2, ite_eq_left (by omega)]
  have hexp : targetExp2 N (N + 1) 1 = N • (Finsupp.single 1 1 + Finsupp.single 2 1) := by
    ext j; fin_cases j <;> simp [targetExp2]
  rw [map_pow, hartshorneW_def, toricPhi_X, toricTargets]
  simp only [Matrix.cons_val, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
    MvPowerSeries.monomial_pow, one_pow, ← hexp, MvPowerSeries.coeff_monomial_same]

/-- `H^2_I(R) ⧸ im(t*)` is NOT `I`-cofinite (`[Ha]`). -/
theorem hartshorne_not_isCofinite_cokernel_mulRel (k : Type u) [Field k] :
    ¬ IsCofinite (HartshorneRing k) (hartshorneIdeal k)
      ((localCohomology (hartshorneIdeal k) 2).obj
        (ModuleCat.of (HartshorneRing k) (HartshorneRing k)) ⧸
        LinearMap.range ((localCohomology (hartshorneIdeal k) 2).map
          (ModuleCat.ofHom (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k)))).hom) := by
  let R := HartshorneRing k; let eC := localCohomologyTwoEquivCokerZ k
  let fH := ((localCohomology (hartshorneIdeal k) 2).map
    (ModuleCat.ofHom (LinearMap.mulLeft R (hartshorneRel k)))).hom
  let qMap : (localCohomology (hartshorneIdeal k) 2).obj (ModuleCat.of R R) →ₗ[R]
      cokerZQuot k := (relRange k).mkQ.comp eC.toLinearMap
  have hqMap_ker : LinearMap.ker qMap = LinearMap.range fH := by
    ext α; simp only [qMap, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change Submodule.Quotient.mk (eC α) = 0 ↔ α ∈ LinearMap.range fH
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨eC.symm c, eC.injective (by
        dsimp only [fH]; rw [localCohomology_mulLeft_eq_smul]; simpa [map_smul] using hc)⟩,
      fun ⟨β, hβ⟩ ↦ ⟨eC β, by
        rw [← hβ]; dsimp only [fH]; rw [localCohomology_mulLeft_eq_smul]; simp [map_smul]⟩⟩
  let e := (Submodule.quotEquivOfEq _ _ hqMap_ker.symm).trans
    (qMap.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp eC.surjective))
  rw [isCofinite_iff_of_linearEquiv (hartshorneIdeal k) e]
  intro hcof; obtain ⟨s, hs⟩ := Module.finite_def.mp hcof.finite_torsionBySet
  have hex : ∀ g : cokerZQuot k, ∃ (p q : ℕ) (a : R), g = cokerZMk p q a := fun g ↦ by
    obtain ⟨g₀, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective _ g₀
    induction q₀ using LocalizedModule.induction_on with | h a₀ sz =>
    obtain ⟨q, hq⟩ := sz.2; obtain ⟨a₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a₀
    induction a₁ using LocalizedModule.induction_on with | h r sx =>
    obtain ⟨p, hp⟩ := sx.2
    exact ⟨p, q, r, by
      rw [cokerZMk_apply, cokerZBaseMk, ← mk_eq_powEl _ _ hp, ← mk_eq_powEl _ _ hq]; rfl⟩
  choose pRep qRep aRep hRep using fun g : s ↦ hex g.1.1
  let M_max : ℕ := s.attach.sup fun g ↦ pRep g + qRep g
  have hv_mem : (⟨vSeq k M_max, vSeq_mem_torsionBySet k M_max⟩ :
      Submodule.torsionBySet R (cokerZQuot k) (hartshorneIdeal k)) ∈
      Submodule.span R (s : Set _) := hs ▸ Submodule.mem_top
  obtain ⟨coeffR, _, hsum⟩ := Submodule.mem_span_finset.mp hv_mem
  have hsum_val : vSeq k M_max = ∑ g ∈ s, coeffR g • g.1 := by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val hsum).symm
  have hL : cokerZQuotFunc k M_max (vSeq k M_max) = 0 := by
    rw [hsum_val, map_sum]; refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hm_le : pRep ⟨g, hg⟩ + qRep ⟨g, hg⟩ ≤ M_max :=
      Finset.le_sup (f := fun x ↦ pRep x + qRep x) (Finset.mem_attach s ⟨g, hg⟩)
    rw [hRep ⟨g, hg⟩, ← map_smul, cokerZQuotFunc_mk, rawL2, ite_eq_right (by omega)]
  rw [cokerZQuotFunc_vSeq] at hL; exact one_ne_zero hL

/-- `H^2_I(M)` is NOT `I`-cofinite for `M = R ⧸ (x * y - z * w)` (`[Ha]`). -/
theorem hartshorne_not_isCofinite_localCohomology_two_quot (k : Type u) [Field k] :
    ¬ IsCofinite (HartshorneRing k) (hartshorneIdeal k)
      ((localCohomology (hartshorneIdeal k) 2).obj
        (ModuleCat.of (HartshorneRing k) (HartshorneQuot k))) := by
  rw [← isCofinite_iff_of_linearEquiv (hartshorneIdeal k)
    (hartshorne_localCohomology_two_quot_linearEquiv k)]
  exact hartshorne_not_isCofinite_cokernel_mulRel k

/-- `I = (x, z)` does NOT lie in `\mathscr{A}(R)` (`¬ IsCofiniteAbelianIdeal R I`,
equivalently `I ∉ isCofiniteAbelianIdeals R`). -/
theorem hartshorne_not_isCofiniteAbelianIdeal (k : Type u) [Field k] :
    ¬ IsCofiniteAbelianIdeal (HartshorneRing k) (hartshorneIdeal k) := fun hA ↦
  hartshorne_not_isCofinite_cokernel_mulRel k (hA (hartshorne_localCohomology_two_isCofinite k)
    (hartshorne_localCohomology_two_isCofinite k) ((localCohomology (hartshorneIdeal k) 2).map
      (ModuleCat.ofHom (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k)))).hom).2

/-- Contrast with `[BNS, Theorem 2.7]` (`ZeroDim.isCofinite_ker_coker_of_supportDim_le_zero`):
if `H^2_I(R)` had support dimension `≤ 0`, then `coker(t*)` would have to be `I`-cofinite. -/
theorem hartshorne_zeroDim_contrast (k : Type u) [Field k] :
    ¬ (Module.supportDim (HartshorneRing k)
      ((localCohomology (hartshorneIdeal k) 2).obj
        (ModuleCat.of (HartshorneRing k) (HartshorneRing k))) ≤ 0) := fun hle ↦
  hartshorne_not_isCofinite_cokernel_mulRel k (isCofinite_ker_coker_of_supportDim_le_zero
    (hartshorne_localCohomology_two_isCofinite k) (hartshorne_localCohomology_two_isCofinite k)
    hle hle ((localCohomology (hartshorneIdeal k) 2).map
      (ModuleCat.ofHom (LinearMap.mulLeft (HartshorneRing k) (hartshorneRel k)))).hom).2

/-- Combined summary of Hartshorne's counterexample (`main.tex` L195–197, `[Ha]`, `[MZ, 2.1]`):
for `R = k[[x, y, z, w]]`, `I = (x, z)`, `t = x * y - z * w`, and `M = R ⧸ (t)`:
1. `H^2_I(R) --(t*)--> H^2_I(R) → H^2_I(M) → 0` is exact;
2. `H^i_I(R) = 0` for all `i ≠ 2`;
3. `H^2_I(R)` is `I`-cofinite;
4. `coker(t*) ≃ₗ[R] H^2_I(M)` is not `I`-cofinite (so `I ∉ isCofiniteAbelianIdeals R`);
5. `Supp_R(H^2_I(R)) = Supp_R(⨁ i, H^i_I(R)) = Supp_R(R ⧸ I)` and `dim_R(H^2_I(R)) = 2`. -/
theorem hartshorne_counterexample (k : Type u) [Field k] :
    let R := HartshorneRing k
    let I := hartshorneIdeal k
    let t := hartshorneRel k
    (Function.Exact ((localCohomology I 2).map (ModuleCat.ofHom (LinearMap.mulLeft R t)))
        ((localCohomology I 2).map (ModuleCat.ofHom (Ideal.span {t}).mkQ)) ∧
      Function.Surjective ((localCohomology I 2).map (ModuleCat.ofHom (Ideal.span {t}).mkQ))) ∧
    (∀ i ≠ 2, IsZero ((localCohomology I i).obj (ModuleCat.of R R))) ∧
    IsCofinite R I ((localCohomology I 2).obj (ModuleCat.of R R)) ∧
    ¬ IsCofinite R I ((localCohomology I 2).obj (ModuleCat.of R (HartshorneQuot k))) ∧
    I ∉ isCofiniteAbelianIdeals R ∧
    (Module.support R ((localCohomology I 2).obj (ModuleCat.of R R)) =
        Module.support R (⨁ i : ℕ, (localCohomology I i).obj (ModuleCat.of R R)) ∧
      Module.support R (⨁ i : ℕ, (localCohomology I i).obj (ModuleCat.of R R)) =
        Module.support R (R ⧸ I)) ∧
    Module.supportDim R ((localCohomology I 2).obj (ModuleCat.of R R)) = 2 :=
  ⟨hartshorne_exact_localCohomology_two k,
   fun _ hi ↦ hartshorne_isZero_localCohomology_ne_two k hi,
   hartshorne_localCohomology_two_isCofinite k,
   hartshorne_not_isCofinite_localCohomology_two_quot k,
   hartshorne_not_isCofiniteAbelianIdeal k,
   hartshorne_support_localCohomology_two k,
   hartshorne_supportDim_localCohomology_two k⟩

end NonCofinitenessCounterexample

end Papers.arxiv_2307_14513
