module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "A Brief Introduction To
   Splitting Of Primes Over Number Fields", arXiv:2307.12175 (v2),
   https://arxiv.org/abs/2307.12175v2, DOI: https://doi.org/10.33140/JMTCM.02.09.02. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Papers.arxiv_2307_12175.PolarDensity
public import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
public import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
public import TauCeti.RingTheory.Ideal.PrimesOver

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.RamificationInertia.Inertia
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification

/-!
# Polar Density of Completely Split Primes and Normal Closures

This file formalizes Section 4.2 (`thm3`) and the first part of Section 4.3 (`cor1`, `lemma3`) of
`arXiv:2307.12175v2` under standard Lean axioms, together with compiling counterexamples to two
proof-step misstatements in `main.tex`.

## Main declarations

- `splitsCompletelyPrimes` and `primesOverSet`: the set `𝒜` of height-one primes of `𝓞 K` that
  split completely in `L` and the set `ℬ` of height-one primes of `𝓞 L` lying over `𝒜`.
- `partialDedekindZeta_primesOverSet_splitsCompletely`: the partial zeta identity
  `ζ_{L, ℬ}(s) = (ζ_{K, 𝒜}(s)) ^ [L : K]` for `1 < s.re`.
- `hasPolarDensity_splitsCompletelyPrimes_of_normal` and
  `infinite_splitsCompletelyPrimes_of_normal`: Theorem 4.2.1, showing that for a
  finite normal extension `L / K` of number fields, `splitsCompletelyPrimes K L` has polar density
  `1 / [L : K]` and is infinite.
- `isUnramifiedIn_normalClosure_iff_paper`, `splitsCompletelyPrimes_normalClosure`, and
  `splitsCompletelyPrimes_eq_of_normalClosure_eq_top`: Lemma 4.3.2,
  characterizing unramifiedness and complete splitting in the normal closure.
- `hasPolarDensity_splitsCompletelyPrimes_of_normalClosure` and
  `hasPolarDensity_splitsCompletelyPrimes_of_isNormalClosure`: Corollary 4.3.1,
  showing that `splitsCompletelyPrimes K E` has polar density `1 / [M : K]` where `M` is the normal
  closure of `E / K`.
- `erratum_thm3_proof_counterexample` and `erratum_lemma3_proof_counterexample`: compiling
  counterexamples on genuine number fields to the two proof-step misstatements in `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2307_12175

open Complex Filter Finset IntermediateField IsDedekindDomain Module NumberField Set
open scoped nonZeroDivisors NumberField symmDiff

section SplittingSets

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The set `𝒜` of height-one primes `𝔭` of `𝓞 K` that split completely in `L`, i.e., for which
`𝓞 L` has `[L : K]` prime ideals lying over `𝔭`. -/
def splitsCompletelyPrimes : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | (𝔭.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L}

/-- The set `ℬ` of height-one primes of `𝓞 L` lying over a given set `𝒜` of height-one primes
of `𝓞 K`. -/
def primesOverSet (𝒜 : Set (HeightOneSpectrum (𝓞 K))) : Set (HeightOneSpectrum (𝓞 L)) :=
  HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) 𝒜

variable {K L}

omit [NumberField K] [NumberField L] in
@[simp]
theorem mem_splitsCompletelyPrimes_iff {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ splitsCompletelyPrimes K L ↔
      (𝔭.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L :=
  Iff.rfl

omit [NumberField K] [NumberField L] in
@[simp]
theorem mem_primesOverSet_iff {𝒜 : Set (HeightOneSpectrum (𝓞 K))}
    {wp : HeightOneSpectrum (𝓞 L)} :
    wp ∈ primesOverSet K L 𝒜 ↔ wp.under (𝓞 K) ∈ 𝒜 :=
  HeightOneSpectrum.mem_primesAbove_iff (𝓞 K) (𝓞 L) 𝒜 wp

/-- Characterization of `splitsCompletelyPrimes K L` in terms of ramification indices and inertia
degrees: `𝔭` splits completely in `L` iff every prime `Q` of `𝓞 L` above `𝔭` has
`e(Q/𝔭) = f(Q/𝔭) = 1`. -/
theorem mem_splitsCompletelyPrimes_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ splitsCompletelyPrimes K L ↔
      ∀ Q ∈ 𝔭.asIdeal.primesOver (𝓞 L),
        Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1 := by
  rw [mem_splitsCompletelyPrimes_iff, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  exact Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one
    𝔭.asIdeal

/-- If `𝔭 ∈ splitsCompletelyPrimes K L` and `Q` is a prime of `𝓞 L` lying over `𝔭`, then
`Ideal.absNorm Q = Ideal.absNorm 𝔭.asIdeal`. -/
theorem absNorm_eq_of_mem_splitsCompletelyPrimes
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ splitsCompletelyPrimes K L)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    Ideal.absNorm Q = Ideal.absNorm 𝔭.asIdeal := by
  have hsplit : (𝔭.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank (𝓞 K) (𝓞 L) := by
    rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
    exact h𝔭
  have hf : Q.inertiaDeg (𝓞 K) = 1 :=
    (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      𝔭.asIdeal Q hsplit).2
  rw [← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal Q, hf, pow_one]

private noncomputable def splitLogTerm
    {F : Type*} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))

private lemma exp_splitLogTerm
    {F : Type*} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F))
    {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (splitLogTerm P s) = eulerFactor P s := by
  have hne : 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    exact inv_one_sub_absNorm_cpow_neg_ne_zero P hs (by rw [eulerFactor_def, h0, inv_zero])
  rw [splitLogTerm, eulerFactor_def, Complex.exp_neg, Complex.exp_log hne]

private lemma summable_splitLogTerm
    {F : Type*} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun P : S ↦ splitLogTerm P.1 s := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have h2lt1 : (2 : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  let C : ℝ := (2 : ℝ) ^ (-s.re) * (1 - (2 : ℝ) ^ (-s.re))⁻¹ / 2 + 1
  have hsum_norm : Summable fun P : S ↦ C * (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s.re) :=
    (TauCeti.summable_absNorm_rpow_subtype_of_one_lt (K := F) S hs).mul_left C
  refine hsum_norm.of_norm_bounded fun P ↦ ?_
  have hN_pos_nat : 0 < Ideal.absNorm P.1.asIdeal :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp P.1.ne_bot)
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.1.asIdeal : ℝ) := by
    exact_mod_cast one_lt_absNorm_heightOneSpectrum F P.1
  have hN_pos : (0 : ℝ) < (Ideal.absNorm P.1.asIdeal : ℝ) := by linarith
  generalize hz_def : -((Ideal.absNorm P.1.asIdeal : ℂ) ^ (-s)) = z
  have hz_norm : ‖z‖ ≤ (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s.re) := by
    rw [← hz_def, norm_neg]
    exact (Complex.norm_natCast_cpow_of_pos hN_pos_nat (-s)).le
  have hz_le2 : ‖z‖ ≤ (2 : ℝ) ^ (-s.re) :=
    hz_norm.trans (Real.rpow_le_rpow_of_nonpos zero_lt_two hN2 (neg_nonpos.mpr hs_pos.le))
  have hz_lt1 : ‖z‖ < 1 := hz_le2.trans_lt h2lt1
  have hsub_eq : 1 - (Ideal.absNorm P.1.asIdeal : ℂ) ^ (-s) = 1 + z := by
    rw [← hz_def, sub_eq_add_neg]
  rw [splitLogTerm, norm_neg, hsub_eq]
  have hbound := Complex.norm_log_one_add_le hz_lt1
  have h1_sub : 1 - (2 : ℝ) ^ (-s.re) ≤ 1 - ‖z‖ := by linarith
  have hinv_le : (1 - ‖z‖)⁻¹ ≤ (1 - (2 : ℝ) ^ (-s.re))⁻¹ :=
    inv_anti₀ (by linarith) h1_sub
  have hsq_le : ‖z‖ ^ 2 ≤ (2 : ℝ) ^ (-s.re) * (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s.re) := by
    rw [sq]
    exact mul_le_mul hz_le2 hz_norm (norm_nonneg z) (Real.rpow_nonneg zero_le_two _)
  have hmul : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤
      ((2 : ℝ) ^ (-s.re) * (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s.re)) *
        (1 - (2 : ℝ) ^ (-s.re))⁻¹ :=
    mul_le_mul hsq_le hinv_le (inv_nonneg.mpr (by linarith))
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hN_pos.le _))
  calc
    ‖Complex.log (1 + z)‖
      ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 + ‖z‖ := hbound
    _ ≤ ((2 : ℝ) ^ (-s.re) * (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s.re)) *
          (1 - (2 : ℝ) ^ (-s.re))⁻¹ / 2 + (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s.re) := by
        linarith
    _ = C * (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s.re) := by
        dsimp only [C]
        ring

private lemma partialDedekindZeta_eq_exp_splitLogTerm
    {F : Type*} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZeta S s = Complex.exp (∑' P : S, splitLogTerm P.1 s) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hprod := (summable_splitLogTerm S hs).hasSum.cexp
  have hcongr : (Complex.exp ∘ fun P : S ↦ splitLogTerm P.1 s) = fun P : S ↦ eulerFactor P.1 s := by
    ext P
    exact exp_splitLogTerm P.1 hs_pos
  rw [hcongr] at hprod
  rw [partialDedekindZeta_def, hprod.tprod_eq]

/-- **Partial Dedekind zeta identity for completely split primes**: for
`𝒜 = splitsCompletelyPrimes K L` and `ℬ = primesOverSet K L 𝒜`, we have
`ζ_{L, ℬ}(s) = (ζ_{K, 𝒜}(s)) ^ [L : K]` for `1 < s.re`. -/
theorem partialDedekindZeta_primesOverSet_splitsCompletely
    {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZeta (primesOverSet K L (splitsCompletelyPrimes K L)) s =
      (partialDedekindZeta (splitsCompletelyPrimes K L) s) ^ Module.finrank K L := by
  let 𝒜 : Set (HeightOneSpectrum (𝓞 K)) := splitsCompletelyPrimes K L
  let ℬ : Set (HeightOneSpectrum (𝓞 L)) := primesOverSet K L 𝒜
  let n : ℕ := Module.finrank K L
  let σ : (Σ v : 𝒜, v.1.asIdeal.primesOver (𝓞 L)) ≃ ℬ :=
    TauCeti.sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) 𝒜
  rw [partialDedekindZeta_eq_exp_splitLogTerm ℬ hs,
    partialDedekindZeta_eq_exp_splitLogTerm 𝒜 hs, ← Complex.exp_nat_mul]
  congr 1
  have hterm_eq : ∀ p : (Σ v : 𝒜, v.1.asIdeal.primesOver (𝓞 L)),
      splitLogTerm (σ p).1 s = splitLogTerm p.1.1 s := by
    intro p
    have h1 : (σ p).1.asIdeal = p.2.1 :=
      TauCeti.sigmaPrimesOverEquivPrimesAbove_apply_asIdeal (𝓞 K) (𝓞 L) 𝒜 p
    have : p.2.1.IsPrime := p.2.2.1
    have : p.2.1.LiesOver p.1.1.asIdeal := p.2.2.2
    simp only [splitLogTerm, h1, absNorm_eq_of_mem_splitsCompletelyPrimes p.1.2 p.2.1]
  let A' := ULift.{u_2} 𝒜
  let F' : A' → Type (max u_1 u_2) :=
    fun v ↦ ULift.{u_1} (v.down.1.asIdeal.primesOver (𝓞 L))
  let eLift : (Σ v : A', F' v) ≃ (Σ v : 𝒜, v.1.asIdeal.primesOver (𝓞 L)) :=
    Equiv.sigmaCongr Equiv.ulift fun _ ↦ Equiv.ulift
  have hinner : ∀ v : A',
      HasSum (fun _ : F' v ↦ splitLogTerm v.down.1 s)
        ((n : ℂ) * splitLogTerm v.down.1 s) := by
    intro v
    have : Fintype (v.down.1.asIdeal.primesOver (𝓞 L)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.down.1.asIdeal).fintype
    have : Fintype (F' v) := Fintype.ofEquiv _ Equiv.ulift.symm
    have hcard : Fintype.card (F' v) = n := by
      rw [Fintype.card_congr Equiv.ulift, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact v.down.2
    simpa [hcard, nsmul_eq_mul] using
      (hasSum_fintype fun _ : F' v ↦ splitLogTerm v.down.1 s)
  have houter : HasSum (fun v : A' ↦ (n : ℂ) * splitLogTerm v.down.1 s)
      ((n : ℂ) * ∑' v : 𝒜, splitLogTerm v.1 s) := by
    have h1 := ((Equiv.ulift.{u_2}.summable_iff (f := fun v : 𝒜 ↦ splitLogTerm v.1 s)).mpr
      (summable_splitLogTerm 𝒜 hs)).hasSum.mul_left (n : ℂ)
    simp only [Function.comp_def] at h1
    rw [Equiv.ulift.{u_2, u_1}.tsum_eq (fun v : 𝒜 ↦ splitLogTerm v.1 s)] at h1
    exact h1
  have hsum_lift : Summable fun p : (Σ v : A', F' v) ↦ splitLogTerm p.1.down.1 s := by
    have hs_pos : 0 < s.re := zero_lt_one.trans hs
    let C : ℝ := (2 : ℝ) ^ (-s.re) * (1 - (2 : ℝ) ^ (-s.re))⁻¹ / 2 + 1
    have h2lt1_C : (2 : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
    have hC_nonneg : 0 ≤ C := by
      dsimp only [C]
      have : 0 ≤ (2 : ℝ) ^ (-s.re) * (1 - (2 : ℝ) ^ (-s.re))⁻¹ / 2 := by
        have h1 : 0 ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_nonneg zero_le_two _
        have h2 : 0 ≤ (1 - (2 : ℝ) ^ (-s.re))⁻¹ := inv_nonneg.mpr (by linarith)
        positivity
      linarith
    have hsumℬ_norm : Summable fun wp : ℬ ↦ C * (Ideal.absNorm wp.1.asIdeal : ℝ) ^ (-s.re) :=
      (TauCeti.summable_absNorm_rpow_subtype_of_one_lt (K := L) ℬ hs).mul_left C
    have hsum_dom : Summable fun p : (Σ v : A', F' v) ↦
        C * (Ideal.absNorm p.1.down.1.asIdeal : ℝ) ^ (-s.re) := by
      refine summable_of_sum_le
        (c := ∑' wp : ℬ, C * (Ideal.absNorm wp.1.asIdeal : ℝ) ^ (-s.re))
        (fun p ↦ mul_nonneg hC_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)) fun F ↦ ?_
      let emb : (Σ v : A', F' v) ↪ ℬ := (eLift.trans σ).toEmbedding
      calc
        ∑ p ∈ F, C * (Ideal.absNorm p.1.down.1.asIdeal : ℝ) ^ (-s.re)
          = ∑ p ∈ F, C * (Ideal.absNorm (emb p).1.asIdeal : ℝ) ^ (-s.re) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have h1 : (emb p).1.asIdeal = (eLift p).2.1 :=
              TauCeti.sigmaPrimesOverEquivPrimesAbove_apply_asIdeal (𝓞 K) (𝓞 L) 𝒜 (eLift p)
            have : (eLift p).2.1.IsPrime := (eLift p).2.2.1
            have : (eLift p).2.1.LiesOver (eLift p).1.1.asIdeal := (eLift p).2.2.2
            have habs := absNorm_eq_of_mem_splitsCompletelyPrimes (eLift p).1.2 (eLift p).2.1
            have hdown : (eLift p).1.1 = p.1.down.1 := rfl
            rw [h1, habs, hdown]
        _ = ∑ wp ∈ F.map emb, C * (Ideal.absNorm wp.1.asIdeal : ℝ) ^ (-s.re) :=
            (Finset.sum_map F emb
              fun wp : ℬ ↦ C * (Ideal.absNorm wp.1.asIdeal : ℝ) ^ (-s.re)).symm
        _ ≤ ∑' wp : ℬ, C * (Ideal.absNorm wp.1.asIdeal : ℝ) ^ (-s.re) :=
            hsumℬ_norm.sum_le_tsum (F.map emb) fun wp _ ↦
              mul_nonneg hC_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine hsum_dom.of_norm_bounded fun p ↦ ?_
    have hN_pos_nat : 0 < Ideal.absNorm p.1.down.1.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.1.down.1.ne_bot)
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.1.down.1.asIdeal : ℝ) := by
      exact_mod_cast one_lt_absNorm_heightOneSpectrum K p.1.down.1
    have hN_pos : (0 : ℝ) < (Ideal.absNorm p.1.down.1.asIdeal : ℝ) := by linarith
    have h2lt1 : (2 : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
    generalize hz_def : -((Ideal.absNorm p.1.down.1.asIdeal : ℂ) ^ (-s)) = z
    have hz_norm : ‖z‖ ≤ (Ideal.absNorm p.1.down.1.asIdeal : ℝ) ^ (-s.re) := by
      rw [← hz_def, norm_neg]
      exact (Complex.norm_natCast_cpow_of_pos hN_pos_nat (-s)).le
    have hz_le2 : ‖z‖ ≤ (2 : ℝ) ^ (-s.re) :=
      hz_norm.trans (Real.rpow_le_rpow_of_nonpos zero_lt_two hN2 (neg_nonpos.mpr hs_pos.le))
    have hz_lt1 : ‖z‖ < 1 := hz_le2.trans_lt h2lt1
    have hsub_eq : 1 - (Ideal.absNorm p.1.down.1.asIdeal : ℂ) ^ (-s) = 1 + z := by
      rw [← hz_def, sub_eq_add_neg]
    rw [splitLogTerm, norm_neg, hsub_eq]
    have hbound := Complex.norm_log_one_add_le hz_lt1
    have h1_sub : 1 - (2 : ℝ) ^ (-s.re) ≤ 1 - ‖z‖ := by linarith
    have hinv_le : (1 - ‖z‖)⁻¹ ≤ (1 - (2 : ℝ) ^ (-s.re))⁻¹ :=
      inv_anti₀ (by linarith) h1_sub
    have hsq_le :
        ‖z‖ ^ 2 ≤ (2 : ℝ) ^ (-s.re) * (Ideal.absNorm p.1.down.1.asIdeal : ℝ) ^ (-s.re) := by
      rw [sq]
      exact mul_le_mul hz_le2 hz_norm (norm_nonneg z) (Real.rpow_nonneg zero_le_two _)
    have hmul : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤
        ((2 : ℝ) ^ (-s.re) * (Ideal.absNorm p.1.down.1.asIdeal : ℝ) ^ (-s.re)) *
          (1 - (2 : ℝ) ^ (-s.re))⁻¹ :=
      mul_le_mul hsq_le hinv_le (inv_nonneg.mpr (by linarith))
        (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hN_pos.le _))
    calc
      ‖Complex.log (1 + z)‖
        ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 + ‖z‖ := hbound
      _ ≤ ((2 : ℝ) ^ (-s.re) * (Ideal.absNorm p.1.down.1.asIdeal : ℝ) ^ (-s.re)) *
            (1 - (2 : ℝ) ^ (-s.re))⁻¹ / 2 + (Ideal.absNorm p.1.down.1.asIdeal : ℝ) ^ (-s.re) := by
          linarith
      _ = C * (Ideal.absNorm p.1.down.1.asIdeal : ℝ) ^ (-s.re) := by
          dsimp only [C]
          ring
  have hsigma : HasSum
      (fun p : (Σ v : A', F' v) ↦ splitLogTerm p.1.down.1 s)
      ((n : ℂ) * ∑' v : 𝒜, splitLogTerm v.1 s) :=
    HasSum.sigma_of_hasSum (α := ℂ) (β := A') (γ := F')
      (f := fun p : (Σ v : A', F' v) ↦ splitLogTerm p.1.down.1 s)
      (g := fun v : A' ↦ (n : ℂ) * splitLogTerm v.down.1 s) houter hinner hsum_lift
  calc
    ∑' wp : ℬ, splitLogTerm wp.1 s
      = ∑' p : (Σ v : 𝒜, v.1.asIdeal.primesOver (𝓞 L)), splitLogTerm (σ p).1 s :=
        (σ.tsum_eq fun wp ↦ splitLogTerm wp.1 s).symm
    _ = ∑' p : (Σ v : 𝒜, v.1.asIdeal.primesOver (𝓞 L)), splitLogTerm p.1.1 s :=
        tsum_congr hterm_eq
    _ = ∑' p : (Σ v : A', F' v), splitLogTerm p.1.down.1 s :=
        (eLift.tsum_eq fun p ↦ splitLogTerm p.1.1 s).symm
    _ = (n : ℂ) * ∑' v : 𝒜, splitLogTerm v.1 s := hsigma.tsum_eq

end SplittingSets

/-! ### Theorem 4.2.1: Normal extensions have splitting polar density `1 / [L : K]` -/

section NormalMainTheorem

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- In a finite normal extension `L / K` of number fields, the set `ℬ` of primes of `𝓞 L` lying
over `splitsCompletelyPrimes K L` has polar density `1` in `L`. -/
theorem hasPolarDensity_primesOverSet_splitsCompletely_of_normal [Normal K L] :
    HasPolarDensity (primesOverSet K L (splitsCompletelyPrimes K L)) 1 := by
  have : IsGalois K L := IsGalois.mk
  let 𝒜 : Set (HeightOneSpectrum (𝓞 K)) := splitsCompletelyPrimes K L
  let ℬ : Set (HeightOneSpectrum (𝓞 L)) := primesOverSet K L 𝒜
  let ramK : Set (HeightOneSpectrum (𝓞 K)) :=
    (NumberField.Chebotarev.ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K)))
  let ramL : Set (HeightOneSpectrum (𝓞 L)) := primesOverSet K L ramK
  have hramL_fin : ramL.Finite := by
    let e : (Σ v : ramK, v.1.asIdeal.primesOver (𝓞 L)) ≃ ramL :=
      TauCeti.sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) ramK
    have : Finite ramK := (Finset.finite_toSet _).to_subtype
    have : ∀ v : ramK, Finite (v.1.asIdeal.primesOver (𝓞 L)) := fun v ↦
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.1.asIdeal).to_subtype
    have : Finite ramL := Finite.of_equiv _ e
    exact Set.toFinite ramL
  have hcompl_dens : HasPolarDensity ramLᶜ 1 :=
    hasPolarDensity_compl_finite (K := L) hramL_fin
  have hdiff : ∀ wp ∈ ℬ ∆ ramLᶜ, ¬ (Ideal.absNorm wp.asIdeal).Prime := by
    intro wp hwp
    rw [← TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm (K := L),
      TauCeti.mem_higherDegreePrimes (K := L)]
    rw [Set.mem_symmDiff] at hwp
    rcases hwp with ⟨hwpℬ, hwp_not_compl⟩ | ⟨hwp_compl, hwp_not_ℬ⟩
    · exfalso
      have hwp_ram : wp ∈ ramL := Classical.not_not.mp hwp_not_compl
      have hunder𝒜 : wp.under (𝓞 K) ∈ 𝒜 := (mem_primesOverSet_iff).mp hwpℬ
      have hunder_ram : wp.under (𝓞 K) ∈ NumberField.Chebotarev.ramifiedPrimes K L :=
        (mem_primesOverSet_iff).mp hwp_ram
      rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff] at hunder_ram
      exact hunder_ram fun Q _ _ ↦
        Ideal.isUnramifiedAt_of_ncard_primesOver_eq_finrank (wp.under (𝓞 K)).asIdeal hunder𝒜 Q
    · have hunder_not_ram : wp.under (𝓞 K) ∉ NumberField.Chebotarev.ramifiedPrimes K L :=
        fun h ↦ hwp_compl ((mem_primesOverSet_iff).mpr h)
      have hunder_not_𝒜 : wp.under (𝓞 K) ∉ 𝒜 :=
        fun h ↦ hwp_not_ℬ ((mem_primesOverSet_iff).mpr h)
      have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (wp.under (𝓞 K)).asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q := by
        have hnot := hunder_not_ram
        rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hnot
        exact hnot
      have hf_ne_one : wp.asIdeal.inertiaDeg (𝓞 K) ≠ 1 := by
        intro hf1
        have hmem_frob : wp.under (𝓞 K) ∈ NumberField.Chebotarev.frobeniusPrimeSet K L 1 :=
          (NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one
            hur wp.asIdeal).mpr hf1
        rw [NumberField.Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank]
          at hmem_frob
        exact hunder_not_𝒜 hmem_frob
      have hf_pos : 0 < wp.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos wp.asIdeal (𝓞 K)
      have hf_gt_one : 1 < wp.asIdeal.inertiaDeg (𝓞 K) := by omega
      have htower : wp.asIdeal.inertiaDeg ℤ =
          (wp.under (𝓞 K)).asIdeal.inertiaDeg ℤ * wp.asIdeal.inertiaDeg (𝓞 K) :=
        Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 L)
          (q := (wp.under (𝓞 K)).asIdeal) wp.asIdeal
      have hbase_pos : 0 < (wp.under (𝓞 K)).asIdeal.inertiaDeg ℤ :=
        Ideal.inertiaDeg_pos (wp.under (𝓞 K)).asIdeal ℤ
      nlinarith
  exact (hasPolarDensity_iff_of_symmDiff_subset_not_prime_absNorm (K := L) hdiff 1).mpr hcompl_dens

/-- **Theorem 4.2.1**: if `L / K` is a finite normal extension of number fields,
then the set of height-one primes of `𝓞 K` that split completely in `L` has polar density
`1 / [L : K]`. -/
theorem hasPolarDensity_splitsCompletelyPrimes_of_normal [Normal K L] :
    HasPolarDensity (splitsCompletelyPrimes K L) (1 / (Module.finrank K L : ℚ)) := by
  obtain ⟨nB, mB, U, F, hnB, hU, h1U, hM, hF, hord, hd⟩ :=
    hasPolarDensity_primesOverSet_splitsCompletely_of_normal (K := K) (L := L)
  let d : ℕ := Module.finrank K L
  have hd_pos : 1 ≤ d := Module.finrank_pos
  refine ⟨d * nB, mB, U, F, Nat.mul_pos hd_pos hnB, hU, h1U, hM, ?_, hord, ?_⟩
  · intro s hsU hsre
    rw [hF s hsU hsre, partialDedekindZeta_primesOverSet_splitsCompletely hsre, ← pow_mul]
  · have hnB0 : (nB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_eq : (mB : ℚ) = (nB : ℚ) := by
      simpa using (div_eq_iff hnB0).mp hd.symm
    rw [hm_eq, Nat.cast_mul, mul_comm (d : ℚ) (nB : ℚ)]
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [d]
    field_simp [hnB0, hd0]

/-- As a consequence of Theorem 4.2.1, in every finite normal extension `L / K` of number fields
there exist infinitely many height-one primes of `𝓞 K` that split completely in `L`. -/
theorem infinite_splitsCompletelyPrimes_of_normal [Normal K L] :
    (splitsCompletelyPrimes K L).Infinite := by
  intro hfin
  have hd0 : HasPolarDensity (splitsCompletelyPrimes K L) 0 := hasPolarDensity_finite hfin
  have hd1 : HasPolarDensity (splitsCompletelyPrimes K L) (1 / (Module.finrank K L : ℚ)) :=
    hasPolarDensity_splitsCompletelyPrimes_of_normal
  have heq : (0 : ℚ) = 1 / (Module.finrank K L : ℚ) := hasPolarDensity_unique hd0 hd1
  have hpos : (0 : ℚ) < 1 / (Module.finrank K L : ℚ) := by
    have : 0 < Module.finrank K L := Module.finrank_pos
    positivity
  linarith

end NormalMainTheorem

/-! ### Lemma 4.3.2 and Corollary 4.3.1: Normal closures -/

section NormalClosure

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

/-- **Lemma 4.3.2 (`\label{lemma3}`, unramifiedness)**: for any intermediate field `E` of a finite
Galois extension `M / K` of number fields, a prime ideal `p` of `𝓞 K` is unramified in `E` if and
only if `p` is unramified in the normal closure `normalClosure K E M`. -/
theorem isUnramifiedIn_normalClosure_iff_paper (p : Ideal (𝓞 K)) (E : IntermediateField K M) :
    Algebra.IsUnramifiedIn (𝓞 (normalClosure K E M)) p ↔ Algebra.IsUnramifiedIn (𝓞 E) p :=
  Ideal.isUnramifiedIn_normalClosure_iff p E

/-- **Lemma 4.3.2 (`\label{lemma3}`, complete splitting)**: for any intermediate field `E` of a
finite Galois extension `M / K` of number fields, a height-one prime `𝔭` of `𝓞 K` splits completely
in `E` if and only if `𝔭` splits completely in the normal closure `normalClosure K E M`. -/
theorem splitsCompletelyPrimes_normalClosure (E : IntermediateField K M) :
    splitsCompletelyPrimes K (normalClosure K E M) = splitsCompletelyPrimes K E := by
  ext 𝔭
  exact Ideal.ncard_primesOver_normalClosure_eq_finrank_iff 𝔭.asIdeal E

/-- **Lemma 4.3.2 (`\label{lemma3}`, Galois-closure form)**: if `M` is the normal closure of an
intermediate field `E` (`normalClosure K E M = ⊤`), then `splitsCompletelyPrimes K E` coincides
with `splitsCompletelyPrimes K M`. -/
theorem splitsCompletelyPrimes_eq_of_normalClosure_eq_top
    {E : IntermediateField K M} (hE : normalClosure K E M = ⊤) :
    splitsCompletelyPrimes K E = splitsCompletelyPrimes K M := by
  ext 𝔭
  exact Ideal.ncard_primesOver_eq_finrank_iff_of_normalClosure_eq_top 𝔭.asIdeal hE

/-- **Corollary 4.3.1**: for any intermediate field `E` of a finite Galois
extension `M / K` of number fields, the set of height-one primes of `𝓞 K` that split completely in
`E` has polar density `1 / [normalClosure K E M : K]`. -/
theorem hasPolarDensity_splitsCompletelyPrimes_of_normalClosure (E : IntermediateField K M) :
    HasPolarDensity (splitsCompletelyPrimes K E)
      (1 / (Module.finrank K (normalClosure K E M) : ℚ)) := by
  rw [← splitsCompletelyPrimes_normalClosure E]
  exact hasPolarDensity_splitsCompletelyPrimes_of_normal

/-- **Corollary 4.3.1 (`\label{cor1}`, Galois-closure form)**: if `M` is the normal closure of an
intermediate field `E` (`normalClosure K E M = ⊤`), then `splitsCompletelyPrimes K E` has polar
density `1 / [M : K]`. -/
theorem hasPolarDensity_splitsCompletelyPrimes_of_isNormalClosure
    {E : IntermediateField K M} (hE : normalClosure K E M = ⊤) :
    HasPolarDensity (splitsCompletelyPrimes K E) (1 / (Module.finrank K M : ℚ)) := by
  rw [splitsCompletelyPrimes_eq_of_normalClosure_eq_top hE]
  exact hasPolarDensity_splitsCompletelyPrimes_of_normal

end NormalClosure

/-! ### Compiling counterexamples for proof-step errata in `main.tex` -/

section ErrataCounterexamples

private theorem erratum_thm3_proof_counterexample_of_cyclotomic
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {4} ℚ L] [IsGalois ℚ L] :
    ∃ wp : HeightOneSpectrum (𝓞 L),
      Algebra.IsUnramifiedAt (𝓞 ℚ) wp.asIdeal ∧
      wp ∉ primesOverSet ℚ L (splitsCompletelyPrimes ℚ L) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr (Nat.prime_iff_prime_int.mp (by decide))
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let I3 : Ideal (𝓞 ℚ) := Ideal.map e.symm (Ideal.span {(3 : ℤ)})
  have hI3_prime : I3.IsPrime := Ideal.map_isPrime_of_equiv e.symm
  have hI3_ne_bot : I3 ≠ ⊥ := by
    intro hbot
    have h0 : e.symm 3 ∈ (⊥ : Ideal (𝓞 ℚ)) := by
      rw [← hbot]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    rw [Ideal.mem_bot] at h0
    have h30 : (3 : ℤ) = 0 := by simpa using congrArg e h0
    omega
  let p3 : HeightOneSpectrum (𝓞 ℚ) :=
    { asIdeal := I3
      isPrime := hI3_prime
      ne_bot := hI3_ne_bot }
  have hm : ((4 : ℕ) : 𝓞 ℚ) ∉ p3.asIdeal := by
    intro h4
    have h4_eq : ((4 : ℕ) : 𝓞 ℚ) = e.symm 4 := by
      apply e.injective
      simp
    rw [h4_eq] at h4
    have h4_mem : (4 : ℤ) ∈ Ideal.span {(3 : ℤ)} := by
      obtain ⟨z, hz_mem, hz_eq⟩ := (Ideal.mem_map_iff_of_surjective _ e.symm.surjective).mp h4
      exact e.symm.injective hz_eq ▸ hz_mem
    rw [Ideal.mem_span_singleton] at h4_mem
    omega
  obtain ⟨Q, _, hQp, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) p3.asIdeal ⊥ (by simp)
  have : Q.LiesOver p3.asIdeal := ⟨hQunder.symm⟩
  let wp : HeightOneSpectrum (𝓞 L) :=
    { asIdeal := Q
      isPrime := hQp
      ne_bot := Ideal.ne_bot_of_liesOver_of_ne_bot p3.ne_bot Q }
  refine ⟨wp, IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem L 4 hm Q, ?_⟩
  intro hwpℬ
  rw [mem_primesOverSet_iff, mem_splitsCompletelyPrimes_iff] at hwpℬ
  have hunder : wp.under (𝓞 ℚ) = p3 := by
    apply HeightOneSpectrum.asIdeal_injective
    exact hQunder
  rw [hunder] at hwpℬ
  have hfrob : p3 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L 1 := by
    rw [NumberField.Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank]
    exact hwpℬ
  have h1 : p3 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L
      (ConjClasses.mk ((IsCyclotomicExtension.Rat.galEquivZMod 4 L).symm 1)) := by
    rw [map_one]
    exact hfrob
  have hmod := (NumberField.Chebotarev.mem_frobeniusPrimeSet_galEquivZMod_symm_iff
    L 4 hm 1).mp h1
  have hnorm : Ideal.absNorm p3.asIdeal = 3 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    let eQuot : (ℤ ⧸ Ideal.span {(3 : ℤ)}) ≃+* (𝓞 ℚ ⧸ p3.asIdeal) :=
      Ideal.quotientEquiv (Ideal.span {(3 : ℤ)}) p3.asIdeal e.symm rfl
    rw [← Nat.card_congr eQuot.toEquiv]
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using
      Ideal.absNorm_span_singleton (3 : ℤ)
  rw [hnorm] at hmod
  revert hmod
  decide

/-- **Counterexample to the proof step in Theorem 4.2.1 (`main.tex:473–476`)**:
The proof in `main.tex` claims that every prime `wp ⊂ 𝓞 L` outside
`ℬ = primesOverSet K L (splitsCompletelyPrimes K L)` is ramified over `K`.
Taking `K = ℚ` and `L = CyclotomicField 4 ℚ` (`ℚ(i)`), any height-one prime `wp` of `𝓞 L` lying
over `(3 : ℤ)` is unramified over `𝓞 ℚ` (`3 ∤ 4`), yet `(3 : ℤ)` does not split completely in `L`
(`3 ≢ 1 (mod 4)`), so `wp ∉ ℬ`. -/
theorem erratum_thm3_proof_counterexample :
    ∃ wp : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)),
      Algebra.IsUnramifiedAt (𝓞 ℚ) wp.asIdeal ∧
      wp ∉ primesOverSet ℚ (CyclotomicField 4 ℚ)
        (splitsCompletelyPrimes ℚ (CyclotomicField 4 ℚ)) := by
  have : NeZero (4 : ℕ) := ⟨by decide⟩
  have hcyc : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hgal : IsGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isGalois {4} ℚ (CyclotomicField 4 ℚ)
  exact @erratum_thm3_proof_counterexample_of_cyclotomic (CyclotomicField 4 ℚ) _ _ hcyc hgal

/-- **Counterexample to the proof step in Lemma 4.3.2 (`main.tex:508–510`)**:
The proof in `main.tex` writes the normal closure `M` of `E / K` as the compositum
`⨆ σ : M ≃ₐ[E] M, E.map (σ : M →ₐ[K] M)` indexed by `Gal(M/E)`. Since every `σ ∈ Gal(M/E)` fixes
`E` pointwise, that compositum is always `E` itself, and therefore differs from
`normalClosure K E M` whenever `normalClosure K E M ≠ E` (i.e., whenever `E / K` is not normal). -/
theorem erratum_lemma3_proof_counterexample
    {K M : Type*} [Field K] [Field M] [Algebra K M]
    (E : IntermediateField K M) (hnot_normal : normalClosure K E M ≠ E) :
    (⨆ σ : M ≃ₐ[E] M, E.map ((σ.restrictScalars K : M ≃ₐ[K] M) : M →ₐ[K] M)) ≠
      normalClosure K E M := by
  have hfix : ∀ σ : M ≃ₐ[E] M,
      E.map ((σ.restrictScalars K : M ≃ₐ[K] M) : M →ₐ[K] M) = E := by
    intro σ
    ext x
    simp only [IntermediateField.mem_map, AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hσy : σ (algebraMap E M ⟨y, hy⟩) = algebraMap E M ⟨y, hy⟩ :=
        AlgEquiv.commutes σ ⟨y, hy⟩
      change σ y = y at hσy
      rwa [hσy]
    · intro hx
      refine ⟨x, hx, ?_⟩
      have hσx : σ (algebraMap E M ⟨x, hx⟩) = algebraMap E M ⟨x, hx⟩ :=
        AlgEquiv.commutes σ ⟨x, hx⟩
      exact hσx
  have hsup : (⨆ σ : M ≃ₐ[E] M, E.map ((σ.restrictScalars K : M ≃ₐ[K] M) : M →ₐ[K] M)) = E := by
    simp only [hfix]
    exact ciSup_const
  rw [hsup]
  exact hnot_normal.symm

end ErrataCounterexamples

end Papers.arxiv_2307_12175
