module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.TwoAdicPeriodBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Prime-Factor Divisibility Bound for Integral Periodic Orbits

Formalizes  of Minchan Kang, *Integral periodic orbits on affine spaces*
(`arXiv:2310.07404v1`), proving unconditionally for every `N ≥ 1` that every integral periodic
orbit length on `𝔸^N(ℤ)` divides the explicit prime-power bound
`2 ^ (2 * N) * ∏_{3 ≤ p ≤ p(N)} p ^ (2 * ⌊N * log_p 2⌋)`.

## Main declarations

* `Papers.arxiv_2310_07404.largestPrimeLtTwoPow`: the largest prime `p(N) < 2 ^ N` (for `N ≥ 2`).
* `Papers.arxiv_2310_07404.primeFactorBound`: the explicit prime-power product
  `2 ^ (2 * N) * ∏_{3 ≤ p ≤ p(N)} p ^ (2 * ⌊N * log_p 2⌋)`.
* `Papers.arxiv_2310_07404.primitivePeriod_dvd_primeFactorBound`,
  `Papers.arxiv_2310_07404.orbit_ncard_dvd_primeFactorBound`: unconditional prime-factor
  divisibility bound for all `N ≥ 1`.
* `Papers.arxiv_2310_07404.primitivePeriod_dvd_two_mul_primeFactorBound`: corollary divisibility
  by `2 * primeFactorBound N`.

## Source correspondence

* Section 3 (`A Tighter Upper Bound`, , lines 293–320 of
  `main.tex`, `arXiv:2310.07404v1`).

## Formalization Notes

In Section 3 (, lines 312–318), the proof assumes `h ∣ g(D̃)` rather than
`h ∣ 2 g(D̃)`. Combining `h ∣ 2 g(D̃)` with the `N = 3` geometric-sum cancellation and the `N = 2`
`2`-adic exclusion (`twoAdic_plane_period_ne_eight`) recovers `ord_2(n) ≤ 2 N` and establishes
 unconditionally for all `N ≥ 1`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace
open scoped BigOperators

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

section PrimeBoundDef

/-- The largest prime number strictly less than `2 ^ N` (for `N ≥ 2`; `0` for `N ≤ 1`). -/
def largestPrimeLtTwoPow (N : ℕ) : ℕ :=
  ((Finset.range (2 ^ N)).filter Nat.Prime).sup id

/-- Definitional characterization of `largestPrimeLtTwoPow`. -/
lemma largestPrimeLtTwoPow_def (N : ℕ) :
    largestPrimeLtTwoPow N = ((Finset.range (2 ^ N)).filter Nat.Prime).sup id := rfl

/-- For `N ≥ 2`, `largestPrimeLtTwoPow N` is prime, lies in `[3, 2 ^ N - 1]`, and bounds every
prime `< 2 ^ N`. -/
lemma largestPrimeLtTwoPow_spec {N : ℕ} (hN : 2 ≤ N) :
    (largestPrimeLtTwoPow N).Prime ∧ 3 ≤ largestPrimeLtTwoPow N ∧
      largestPrimeLtTwoPow N < 2 ^ N ∧
      ∀ p : ℕ, p.Prime → p < 2 ^ N → p ≤ largestPrimeLtTwoPow N := by
  let S := (Finset.range (2 ^ N)).filter Nat.Prime
  have h3_mem : 3 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_three⟩
    have : 4 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide : 0 < 2) hN
    omega
  have hne : S.Nonempty := ⟨3, h3_mem⟩
  obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup S hne id
  have hq_spec := Finset.mem_filter.mp hq_mem
  have hsup_eq : largestPrimeLtTwoPow N = q := hq_eq
  refine ⟨hsup_eq ▸ hq_spec.2, ?_, ?_, ?_⟩
  · exact Finset.le_sup (f := id) h3_mem
  · rw [hsup_eq]; exact Finset.mem_range.mp hq_spec.1
  · intro p hp hplt
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hplt, hp⟩)

/-- The explicit prime-power bound
`2 ^ (2 * N) * ∏_{p prime, 3 ≤ p ≤ p(N)} p ^ (2 * ⌊N * log_p 2⌋)`
from  of `arXiv:2310.07404v1`. -/
noncomputable def primeFactorBound (N : ℕ) : ℕ :=
  2 ^ (2 * N) *
    ∏ p ∈ (Finset.Icc 3 (largestPrimeLtTwoPow N)).filter Nat.Prime,
      p ^ (2 * Nat.floor ((N : ℝ) * Real.logb p 2))

/-- Definitional characterization of `primeFactorBound`. -/
lemma primeFactorBound_def (N : ℕ) :
    primeFactorBound N =
      2 ^ (2 * N) *
        ∏ p ∈ (Finset.Icc 3 (largestPrimeLtTwoPow N)).filter Nat.Prime,
          p ^ (2 * Nat.floor ((N : ℝ) * Real.logb p 2)) := rfl

/-- `primeFactorBound N` is strictly positive for every `N : ℕ`. -/
theorem primeFactorBound_pos (N : ℕ) : 0 < primeFactorBound N := by
  refine Nat.mul_pos (Nat.two_pow_pos _) (Finset.prod_pos fun p hp ↦ ?_)
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

end PrimeBoundDef

section DivisibilityProof

private lemma multiplicity_le_floor_logb {N p x : ℕ} (hp : p.Prime)
    (hx1 : 1 ≤ x) (hxle : x ≤ 2 ^ N) :
    multiplicity p x ≤ Nat.floor ((N : ℝ) * Real.logb p 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow_le : p ^ multiplicity p x ≤ 2 ^ N :=
    (Nat.le_of_dvd hx1 (pow_multiplicity_dvd p x)).trans hxle
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow_real : ((p : ℝ) ^ multiplicity p x) ≤ (2 : ℝ) ^ N := by exact_mod_cast hpow_le
  have hlog := Real.logb_le_logb_of_le hp_gt1 (pow_pos (by linarith) _) hpow_real
  rw [Real.logb_pow, Real.logb_self_eq_one hp_gt1, mul_one, Real.logb_pow] at hlog
  exact Nat.le_floor hlog

private lemma odd_prime_pow_dvd_primeFactorBound {N p k m d e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hm1 : 1 ≤ m) (hmle : m ≤ 2 ^ N)
    (hd1 : 1 ≤ d) (hdle : d ≤ 2 ^ N - 1) (hdvd : p ^ k ∣ m * d * 2 ^ e) :
    p ^ k ∣ primeFactorBound N := by
  by_cases hk0 : k = 0
  · subst hk0; exact one_dvd _
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  have hnot_dvd2 : ¬ p ∣ 2 := fun h2p ↦
    hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2p).resolve_left hp.ne_one)
  have hcop : Nat.Coprime (p ^ k) (2 ^ e) := (hp.coprime_iff_not_dvd.mpr hnot_dvd2).pow k e
  have hdvd_md : p ^ k ∣ m * d := hcop.dvd_of_dvd_mul_right hdvd
  have hk_le : k ≤ multiplicity p m + multiplicity p d := by
    have h1 := (multiplicity_dvd_iff_le (Nat.ne_of_gt (Nat.mul_pos hm1 hd1))).mp hdvd_md
    rwa [Nat.multiplicity_mul (Nat.ne_of_gt hm1) (Nat.ne_of_gt hd1)] at h1
  have hp_lt_2N : p < 2 ^ N := by
    by_cases hvm : 1 ≤ multiplicity p m
    · have hp_le_m : p ≤ m :=
        (pow_one p).symm ▸
          (Nat.pow_le_pow_right hp.pos hvm).trans (Nat.le_of_dvd hm1 (pow_multiplicity_dvd p m))
      have hp_le_2N : p ≤ 2 ^ N := hp_le_m.trans hmle
      have hp_ne_2N : p ≠ 2 ^ N := by
        intro heq
        have hN_pos : 1 ≤ N := by
          by_contra h0
          have hN0 : N = 0 := by omega
          subst hN0; simp at heq; omega
        have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega)
        exact absurd ((hp.eq_one_or_self_of_dvd 2 h2dvd).resolve_left Nat.prime_two.ne_one) hp2.symm
      omega
    · have hvd : 1 ≤ multiplicity p d := by omega
      have hp_le_d : p ≤ d :=
        (pow_one p).symm ▸
          (Nat.pow_le_pow_right hp.pos hvd).trans (Nat.le_of_dvd hd1 (pow_multiplicity_dvd p d))
      omega
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hle1 : N ≤ 1 := by omega
    have : 2 ^ N ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) hle1
    omega
  obtain ⟨_, _, _, hp_le_max⟩ := largestPrimeLtTwoPow_spec hN2
  have hp_mem : p ∈ (Finset.Icc 3 (largestPrimeLtTwoPow N)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hp_le_max p hp hp_lt_2N⟩, hp⟩
  have hvm_le := multiplicity_le_floor_logb hp hm1 hmle
  have hvd_le := multiplicity_le_floor_logb hp hd1 (hdle.trans (Nat.sub_le _ _))
  have hk_exp : k ≤ 2 * Nat.floor ((N : ℝ) * Real.logb p 2) := by omega
  have h1 : p ^ k ∣ p ^ (2 * Nat.floor ((N : ℝ) * Real.logb p 2)) := pow_dvd_pow p hk_exp
  have h2 : p ^ (2 * Nat.floor ((N : ℝ) * Real.logb p 2)) ∣
      ∏ q ∈ (Finset.Icc 3 (largestPrimeLtTwoPow N)).filter Nat.Prime,
        q ^ (2 * Nat.floor ((N : ℝ) * Real.logb q 2)) :=
    Finset.dvd_prod_of_mem _ hp_mem
  exact h1.trans (h2.trans (dvd_mul_left _ (2 ^ (2 * N))))

/-- **Prime-factor divisibility bound** ( of `arXiv:2310.07404v1`): for every
`N ≥ 1`, the primitive period of any integral periodic point on `𝔸^N(ℤ)` divides
`primeFactorBound N = 2 ^ (2 * N) * ∏_{3 ≤ p ≤ p(N)} p ^ (2 * ⌊N * log_p 2⌋)`. -/
theorem primitivePeriod_dvd_primeFactorBound {N : ℕ} (hN : 0 < N)
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    primitivePeriod (endoPointStep f) P ∣ primeFactorBound N := by
  by_cases hN1 : N = 1
  · subst hN1
    have hle2 := primitivePeriod_affineLine_le_two f P
    have hpos := primitivePeriod_pos hP
    interval_cases (primitivePeriod (endoPointStep f) P) <;> decide
  have hN2 : 2 ≤ N := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n := primitivePeriod (endoPointStep f) P
  have hn_pos : 0 < n := primitivePeriod_pos hP
  set m := primitivePeriod (endoPointOverStep (reduceModPEndo 2 N f)) (reduceModPPoint 2 N P)
  have hm1 : 1 ≤ m := localPeriod_pos hP
  have hmle : m ≤ 2 ^ N := localPeriod_le f P
  have hm_dvd : m ∣ n := primitivePeriod_reduceModP_dvd hP
  let fm := iterateEndo f m
  let g := conjByIntPoint P fm
  have hmod_g : ∀ i, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) i := by
    intro i
    rw [intPointEquiv_zeroSection_conjByIntPoint, Pi.sub_apply]
    change ((2 : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 2, Int.cast_sub, sub_eq_zero]
    have h1 : (fun j ↦ (intPointEquiv N (P ≫ fm) j : ZMod 2)) =
        (fun j ↦ (intPointEquiv N P j : ZMod 2)) := by
      have hred_m :
          (endoPointOverStep (reduceModPEndo 2 N f))^[m] (reduceModPPoint 2 N P) =
            reduceModPPoint 2 N P :=
        iterate_primitivePeriod _ _
      have hcoe := congrArg Subtype.val hred_m
      have h1_endo := congrArg Subtype.val (reduceModPEndo_iterateEndo (p := 2) f m)
      have h1_pt := congrArg Subtype.val (reduceModPPoint_comp (p := 2) P (iterateEndo f m))
      dsimp only at h1_endo h1_pt
      rw [iterate_endoPointOverStep_coe, ← h1_endo, ← h1_pt] at hcoe
      have hpt := congrArg (affPointEquiv N (ZMod 2)) (Subtype.ext hcoe)
      simpa only [affPointEquiv_reduceModPPoint] using hpt
    exact congrFun h1 i
  have hg_zero : reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) =
      reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))) := by
    apply (affPointEquiv N (ZMod 2)).injective
    ext i
    rw [affPointEquiv_reduceModPPoint, affPointEquiv_reduceModPPoint]
    dsimp only
    rw [intPointEquiv_zeroSection, Pi.zero_apply, Int.cast_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hmod_g i)
  have hstep_fm : endoPointStep (S := Spec (.of ℤ)) fm =
      (endoPointStep (S := Spec (.of ℤ)) f)^[m] :=
    funext fun Q ↦ (iterate_endoPointStep f Q m).symm
  have hg_isPer : IsPeriodicPoint (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) := by
    rw [isPeriodicPoint_zeroSection_conjByIntPoint_iff P fm, hstep_fm]
    exact isPeriodicPoint_iterate hP m
  obtain ⟨d, e, hd1, hd_dvd_gord, hg_per⟩ :=
    local_global_fixed_mod_p_decomposition (p := 2) hN g hg_isPer hmod_g
  have hdle : d ≤ 2 ^ N - 1 :=
    (Nat.le_of_dvd (matrixOrderG_pos hN _) hd_dvd_gord).trans (matrixOrderG_le hN _)
  have hn_div : n / m = d * 2 ^ e := by
    rw [← hg_per, primitivePeriod_zeroSection_conjByIntPoint P fm, hstep_fm,
      primitivePeriod_iterate_of_dvd hP hm_dvd]
  have hn_eq : n = m * d * 2 ^ e := by
    calc n = m * (n / m) := (Nat.mul_div_cancel' hm_dvd).symm
      _ = m * (d * 2 ^ e) := by rw [hn_div]
      _ = m * d * 2 ^ e := by ring
  obtain ⟨_, hval_N⟩ :=
    twoAdic_exponent_le_of_fixed_mod_two hN2 g hg_zero hg_per hd_dvd_gord
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hdvd
  by_cases hp2 : p = 2
  · subst hp2
    have hvm : multiplicity 2 m ≤ N := by
      have h1 : 2 ^ multiplicity 2 m ≤ 2 ^ N :=
        (Nat.le_of_dvd hm1 (pow_multiplicity_dvd 2 m)).trans hmle
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
    have hvn : multiplicity 2 n ≤ 2 * N := by
      rw [hn_eq, Nat.multiplicity_mul (by positivity) (by positivity),
        Nat.multiplicity_mul (by positivity) (by positivity), Nat.multiplicity_prime_pow]
      omega
    have hk_le : k ≤ 2 * N := by
      have h1 := (multiplicity_dvd_iff_le (Nat.ne_of_gt hn_pos)).mp hdvd
      omega
    exact (pow_dvd_pow 2 hk_le).trans (dvd_mul_right (2 ^ (2 * N)) _)
  · rw [hn_eq] at hdvd
    exact odd_prime_pow_dvd_primeFactorBound hp hp2 hm1 hmle hd1 hdle hdvd

/-- Orbit-cardinality form of  of `arXiv:2310.07404v1`: for every `N ≥ 1`,
the size of any integral periodic orbit of `𝔸^N(ℤ)` divides `primeFactorBound N`. -/
theorem orbit_ncard_dvd_primeFactorBound {N : ℕ} (hN : 0 < N)
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    (orbit (endoPointStep f) P).ncard ∣ primeFactorBound N := by
  rw [ncard_orbit_eq_primitivePeriod hP]
  exact primitivePeriod_dvd_primeFactorBound hN f P hP

/-- Corollary divisibility bound by `2 * primeFactorBound N` across all `N ≥ 1`. -/
theorem primitivePeriod_dvd_two_mul_primeFactorBound {N : ℕ} (hN : 0 < N)
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    primitivePeriod (endoPointStep f) P ∣ 2 * primeFactorBound N :=
  (primitivePeriod_dvd_primeFactorBound hN f P hP).trans (dvd_mul_left (primeFactorBound N) 2)

end DivisibilityProof

end Papers.arxiv_2310_07404
