module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Lelis, Diego Marques, Carlos Gustavo
   Moreira, Pavel Trojovský, "A Note On Transcendental Analytic Functions With Rational
   Coefficients Mapping $\mathbb{Q}$ Into Itself", arXiv:2305.13461,
   https://arxiv.org/abs/2305.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.Analysis.Analytic.TaylorSeries

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Definitions, Open Questions, and Transcendence Bridges for `arXiv:2305.13461`

Foundational definitions and analytic-algebraic bridges for the formalization of Jean Lelis,
Diego Marques, Carlos Gustavo Moreira, and Pavel Trojovský, "A Note On Transcendental Analytic
Functions With Rational Coefficients Mapping $\mathbb{Q}$ Into Itself" (`arXiv:2305.13461`),
proved under standard Lean axioms.

## Main declarations

* `IsLiouvilleSeq`, `isLiouvilleSeq_def`, `isLiouvilleSeq_iff_liouville`,
  `IsLiouvillePairSeq`, `isLiouvillePairSeq_def`, `isLiouvillePairSeq_iff_liouville`,
  `liouvilleSet`, `liouvilleSet_def`, `mem_liouvilleSet_iff`:
  Sequence characterizations of Liouville numbers and the Liouville set $\mathbb{L}$.
* `ratDenℂ`, `ratDenℂ_def`, `ratDenℂ_ratCast`, `ratDenℂ_pos_of_mem_range`,
  `inv_le_norm_ratCast_sub_ratCast`:
  Denominator extraction for rationals embedded in $\mathbb{C}$ and Diophantine separation of
  distinct rationals.
* `IsPolyRelationOn`, `isPolyRelationOn_def`, `IsTranscendentalOn`, `isTranscendentalOn_def`,
  `isTranscendentalOn_iff`, `MahlerLiouvilleQuestion`, `mahlerLiouvilleQuestion_def`,
  `RationalDenGrowthQuestion`, `rationalDenGrowthQuestion_def`:
  Transcendence of analytic functions over $\mathbb{C}[z]$, and Mahler's and rational-denominator
  growth questions (built on `Complex.IsTranscendentalEntire`).
* `taylorSeries_polynomial_eval`, `aeval_taylorSeries_eq_taylorSeries_polyRel`,
  `isTranscendentalOn_iff_transcendental_taylorSeries`,
  `exists_polynomial_eval_of_isAlgebraic_taylorSeries`,
  `isTranscendentalEntire_iff_transcendental_taylorSeries`, `transcendental_taylorSeries_exp`,
  `transcendental_taylorSeries_sub_const`:
  Taylor series and transcendence bridges, together with the exponential non-vacuity witness.

## Source correspondence

Corresponds to Section 1 (definitions of Liouville numbers $\mathbb{L}$, Mahler's question,
rational denominator growth $\mathrm{den}(f(p/q)) = O(q^t)$, and transcendental analytic and
entire functions) of `arXiv:2305.13461`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_13461

open Filter Asymptotics Bornology
open scoped Topology

section Liouville

/-- A real number `ξ` satisfies the sequential Liouville condition if there exists an injective
sequence of rationals `r : ℕ → ℚ` with denominators `(r k).den > 1` and exponents
`ω k → ∞` such that `0 < |ξ - r k| < 1 / (r k).den ^ (ω k)` for all `k`. -/
def IsLiouvilleSeq (ξ : ℝ) : Prop :=
  ∃ (r : ℕ → ℚ) (ω : ℕ → ℝ),
    Function.Injective r ∧
      (∀ k, 1 < (r k).den) ∧
      Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      ∀ k, 0 < |ξ - (r k : ℝ)| ∧ |ξ - (r k : ℝ)| < 1 / ((r k).den : ℝ) ^ (ω k)

/-- Definitional unfolding of `IsLiouvilleSeq`. -/
theorem isLiouvilleSeq_def (ξ : ℝ) :
    IsLiouvilleSeq ξ ↔
      ∃ (r : ℕ → ℚ) (ω : ℕ → ℝ),
        Function.Injective r ∧
          (∀ k, 1 < (r k).den) ∧
          Filter.Tendsto ω Filter.atTop Filter.atTop ∧
          ∀ k, 0 < |ξ - (r k : ℝ)| ∧ |ξ - (r k : ℝ)| < 1 / ((r k).den : ℝ) ^ (ω k) :=
  Iff.rfl

private lemma abs_sub_intCast_ge_of_irrational {ξ : ℝ} (hξ : Irrational ξ) :
    ∃ d : ℝ, 0 < d ∧ ∀ m : ℤ, d ≤ |ξ - (m : ℝ)| := by
  have h1 : (⌊ξ⌋ : ℝ) < ξ := (Int.floor_le ξ).lt_of_ne (hξ.ne_int ⌊ξ⌋).symm
  have h2 : ξ < (⌊ξ⌋ : ℝ) + 1 := Int.lt_floor_add_one ξ
  refine ⟨min (ξ - (⌊ξ⌋ : ℝ)) ((⌊ξ⌋ : ℝ) + 1 - ξ), lt_min (sub_pos.mpr h1) (sub_pos.mpr h2),
    fun m ↦ ?_⟩
  rcases le_or_gt m ⌊ξ⌋ with hm | hm
  · have hm' : (m : ℝ) ≤ (⌊ξ⌋ : ℝ) := Int.cast_le.mpr hm
    have hpos : 0 ≤ ξ - (m : ℝ) := sub_nonneg.mpr (hm'.trans h1.le)
    rw [abs_of_nonneg hpos]
    exact (min_le_left _ _).trans (by linarith)
  · have hm' : ⌊ξ⌋ + 1 ≤ m := Int.add_one_le_iff.mpr hm
    have hm'' : (⌊ξ⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm'
    have hnonpos : ξ - (m : ℝ) ≤ 0 := sub_nonpos.mpr (h2.le.trans hm'')
    rw [abs_of_nonpos hnonpos]
    exact (min_le_right _ _).trans (by linarith)

private lemma exists_rat_approx_lt_bound {ξ : ℝ} (hξ : Liouville ξ) (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ r : ℚ, 1 < r.den ∧ 0 < |ξ - (r : ℝ)| ∧ |ξ - (r : ℝ)| < B ∧
      |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ (k : ℝ) := by
  obtain ⟨d, hd_pos, hd⟩ := abs_sub_intCast_ge_of_irrational hξ.irrational
  let ε : ℝ := min B d
  have hε_pos : 0 < ε := lt_min hB hd_pos
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
    have h : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa only [one_div] using h
  obtain ⟨m, hm⟩ := (htend.eventually_lt_const hε_pos).exists
  let n : ℕ := max k m
  have hkn : k ≤ n := le_max_left k m
  have hmn : m ≤ n := le_max_right k m
  obtain ⟨a, b, hb1, hne, hlt⟩ := hξ n
  have hb_pos_z : 0 < b := lt_trans Int.zero_lt_one hb1
  have hb2_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hb1
  have h2pow : (2 : ℝ) ^ m ≤ (b : ℝ) ^ n := by
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hmn
      _ ≤ (b : ℝ) ^ n := pow_le_pow_left₀ zero_le_two hb2_r n
  have hlt_eps : |ξ - (a : ℝ) / (b : ℝ)| < ε := by
    calc |ξ - (a : ℝ) / (b : ℝ)| < 1 / (b : ℝ) ^ n := hlt
      _ ≤ 1 / (2 : ℝ) ^ m := one_div_le_one_div_of_le (pow_pos zero_lt_two m) h2pow
      _ < ε := hm
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by simp [r]
  have hden_gt_one : 1 < r.den := by
    by_contra hle
    have hden_eq : r.den = 1 := by
      have := r.pos
      omega
    have hr_int : r = (r.num : ℚ) := ((Rat.den_eq_one_iff r).mp hden_eq).symm
    have hge_d : d ≤ |ξ - (r : ℝ)| := by
      rw [hr_int, Rat.cast_intCast]
      exact hd r.num
    rw [← hr_cast] at hlt_eps
    exact (hge_d.trans_lt (hlt_eps.trans_le (min_le_right B d))).false
  have hpos_dist : 0 < |ξ - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by rwa [hr_cast]))
  have hden_le_b : (r.den : ℝ) ≤ (b : ℝ) := by
    have hdvd : (r.den : ℤ) ∣ b := by
      simpa [r, Rat.divInt_eq_div] using Rat.den_dvd a b
    exact_mod_cast Int.le_of_dvd hb_pos_z hdvd
  have hden_gt_one_r : (1 : ℝ) < (r.den : ℝ) := Nat.one_lt_cast.mpr hden_gt_one
  have hpow_le : (r.den : ℝ) ^ (k : ℝ) ≤ (b : ℝ) ^ n := by
    rw [Real.rpow_natCast]
    calc (r.den : ℝ) ^ k ≤ (r.den : ℝ) ^ n := pow_le_pow_right₀ hden_gt_one_r.le hkn
      _ ≤ (b : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hden_le_b n
  have hlt_rpow : |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ (k : ℝ) := by
    rw [hr_cast]
    exact hlt.trans_le (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) k) hpow_le)
  exact ⟨r, hden_gt_one, hpos_dist, hr_cast ▸ hlt_eps.trans_le (min_le_left B d), hlt_rpow⟩

private noncomputable def liouvilleSeqTuple {ξ : ℝ} (hξ : Liouville ξ) :
    ∀ k : ℕ, { r : Fin k → ℚ //
      (∀ i j : Fin k, i < j → |ξ - (r j : ℝ)| < |ξ - (r i : ℝ)|) ∧
      (∀ i : Fin k, 1 < (r i).den ∧ 0 < |ξ - (r i : ℝ)| ∧
        |ξ - (r i : ℝ)| < 1 / ((r i).den : ℝ) ^ ((i : ℕ) : ℝ)) }
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | k + 1 => by
      classical
      let prev := liouvilleSeqTuple hξ k
      let B : ℝ := if hk : k = 0 then 1 else
        (Finset.univ.image fun i : Fin k ↦ |ξ - (prev.1 i : ℝ)|).min'
          (Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩)
      have hB_pos : 0 < B := by
        by_cases hk : k = 0
        · simp [B, hk]
        · dsimp [B]
          rw [dite_eq_right hk, Finset.lt_min'_iff]
          rintro _ hmem
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
          exact (prev.2.2 i).2.1
      have hnext := exists_rat_approx_lt_bound hξ k hB_pos
      let rNext : ℚ := hnext.choose
      have hrNext := hnext.choose_spec
      refine ⟨@Fin.snoc k (fun _ ↦ ℚ) prev.1 rNext, ?_, ?_⟩
      · intro i j hij
        refine Fin.lastCases (motive := fun j' ↦ ∀ i' : Fin (k + 1), i' < j' →
            |ξ - (@Fin.snoc k (fun _ ↦ ℚ) prev.1 rNext j' : ℝ)| <
            |ξ - (@Fin.snoc k (fun _ ↦ ℚ) prev.1 rNext i' : ℝ)|)
          ?_ ?_ j i hij
        · intro i' hij'
          rw [@Fin.snoc_last k (fun _ ↦ ℚ) rNext prev.1]
          have hi_lt : (i' : ℕ) < k := by
            simpa [Fin.lt_def] using hij'
          let i₀ : Fin k := ⟨i', hi_lt⟩
          have hi_eq : i' = i₀.castSucc := Fin.ext rfl
          rw [hi_eq, @Fin.snoc_castSucc k (fun _ ↦ ℚ) rNext prev.1 i₀]
          have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hi_lt)
          have hB_le : B ≤ |ξ - (prev.1 i₀ : ℝ)| := by
            dsimp [B]
            rw [dite_eq_right hk0]
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
          exact hrNext.2.2.1.trans_le hB_le
        · intro j' i' hij'
          have hi_lt : (i' : ℕ) < (j' : ℕ) := hij'
          let i₀ : Fin k := ⟨i', lt_trans hi_lt j'.isLt⟩
          have hi_eq : i' = i₀.castSucc := Fin.ext rfl
          rw [hi_eq, @Fin.snoc_castSucc k (fun _ ↦ ℚ) rNext prev.1 i₀,
            @Fin.snoc_castSucc k (fun _ ↦ ℚ) rNext prev.1 j']
          exact prev.2.1 i₀ j' hi_lt
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [Fin.snoc_last, Fin.val_last]
          exact ⟨hrNext.1, hrNext.2.1, hrNext.2.2.2⟩
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using prev.2.2 i'

/-- Equivalence between `IsLiouvilleSeq ξ` and Mathlib's `Liouville ξ`. -/
@[simp, grind =]
theorem isLiouvilleSeq_iff_liouville {ξ : ℝ} : IsLiouvilleSeq ξ ↔ Liouville ξ := by
  constructor
  · rintro ⟨r, ω, _, hden, hω, hbound⟩ n
    have hev : ∀ᶠ k in Filter.atTop, (n : ℝ) ≤ ω k := hω.eventually_ge_atTop (n : ℝ)
    obtain ⟨k, hk⟩ := hev.exists
    refine ⟨(r k).num, ((r k).den : ℤ), by exact_mod_cast hden k, ?_, ?_⟩
    · intro heq
      have hcast : ((r k).num : ℝ) / (((r k).den : ℤ) : ℝ) = (r k : ℝ) := by
        rw [Int.cast_natCast, ← Rat.cast_def]
      have h0 := (hbound k).1
      rw [← hcast, heq, sub_self, abs_zero] at h0
      exact h0.false
    · have hcast : ((r k).num : ℝ) / (((r k).den : ℤ) : ℝ) = (r k : ℝ) := by
        rw [Int.cast_natCast, ← Rat.cast_def]
      rw [hcast]
      refine (hbound k).2.trans_le ?_
      rw [← Real.rpow_natCast]
      have hden_ge : (1 : ℝ) ≤ ((r k).den : ℝ) := by exact_mod_cast (hden k).le
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow_of_exponent_le hden_ge hk)
  · intro hξ
    let f : ℕ → ℚ := fun k ↦ (liouvilleSeqTuple hξ (k + 1)).1 (Fin.last k)
    refine ⟨f, fun k ↦ (k : ℝ), ?_, ?_, tendsto_natCast_atTop_atTop, ?_⟩
    · intro k₁ k₂ heq
      have hstrict : ∀ a b : ℕ, a < b → |ξ - (f b : ℝ)| < |ξ - (f a : ℝ)| := by
        intro a b hab
        have hlt : |ξ - (f b : ℝ)| <
            |ξ - ((liouvilleSeqTuple hξ (b + 1)).1 ⟨a, Nat.lt_succ_of_lt hab⟩ : ℝ)| :=
          (liouvilleSeqTuple hξ (b + 1)).2.1 ⟨a, Nat.lt_succ_of_lt hab⟩ (Fin.last b)
            (by simpa [Fin.lt_def] using hab)
        have heq_mem : ∀ (b' m : ℕ) (hm : m ≤ b'),
            f m = (liouvilleSeqTuple hξ (b' + 1)).1 ⟨m, Nat.lt_succ_of_le hm⟩ := by
          intro b' m hm
          induction b' with
          | zero =>
            have : m = 0 := Nat.le_zero.mp hm
            subst this
            rfl
          | succ b' ih =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hlt_b
            · rfl
            · have hm_le : m ≤ b' := Nat.lt_succ_iff.mp hlt_b
              have hcs : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (b' + 2)) =
                  (⟨m, Nat.lt_succ_of_le hm_le⟩ : Fin (b' + 1)).castSucc := Fin.ext rfl
              have hstep : (liouvilleSeqTuple hξ (b' + 2)).1 ⟨m, Nat.lt_succ_of_le hm⟩ =
                  (liouvilleSeqTuple hξ (b' + 1)).1 ⟨m, Nat.lt_succ_of_le hm_le⟩ := by
                rw [hcs]
                change @Fin.snoc (b' + 1) (fun _ ↦ ℚ) (liouvilleSeqTuple hξ (b' + 1)).1 _ _ = _
                exact @Fin.snoc_castSucc (b' + 1) (fun _ ↦ ℚ) _
                  (liouvilleSeqTuple hξ (b' + 1)).1 ⟨m, Nat.lt_succ_of_le hm_le⟩
              exact (ih hm_le).trans hstep.symm
        rwa [← heq_mem b a hab.le] at hlt
      rcases lt_trichotomy k₁ k₂ with h | rfl | h
      · have hlt := hstrict k₁ k₂ h
        change f k₁ = f k₂ at heq
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
      · rfl
      · have hlt := hstrict k₂ k₁ h
        change f k₁ = f k₂ at heq
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
    · intro k
      simpa [f] using ((liouvilleSeqTuple hξ (k + 1)).2.2 (Fin.last k)).1
    · intro k
      simpa [f] using ((liouvilleSeqTuple hξ (k + 1)).2.2 (Fin.last k)).2

/-- Integer numerator/denominator sequence formulation of a Liouville number, matching
`0 < |ξ - p_k / q_k| < 1 / q_k ^ (ω_k)` with `q_k > 1`, `p_k / q_k` distinct, and `ω_k → ∞`. -/
def IsLiouvillePairSeq (ξ : ℝ) : Prop :=
  ∃ (p q : ℕ → ℤ) (ω : ℕ → ℝ),
    Function.Injective (fun k ↦ (p k : ℚ) / q k) ∧
      (∀ k, 1 < q k) ∧
      Filter.Tendsto ω Filter.atTop Filter.atTop ∧
      ∀ k, 0 < |ξ - (p k : ℝ) / q k| ∧ |ξ - (p k : ℝ) / q k| < 1 / (q k : ℝ) ^ (ω k)

/-- Definitional unfolding of `IsLiouvillePairSeq`. -/
theorem isLiouvillePairSeq_def (ξ : ℝ) :
    IsLiouvillePairSeq ξ ↔
      ∃ (p q : ℕ → ℤ) (ω : ℕ → ℝ),
        Function.Injective (fun k ↦ (p k : ℚ) / q k) ∧
          (∀ k, 1 < q k) ∧
          Filter.Tendsto ω Filter.atTop Filter.atTop ∧
          ∀ k, 0 < |ξ - (p k : ℝ) / q k| ∧ |ξ - (p k : ℝ) / q k| < 1 / (q k : ℝ) ^ (ω k) :=
  Iff.rfl

/-- Equivalence between `IsLiouvillePairSeq ξ` and Mathlib's `Liouville ξ`. -/
@[simp, grind =]
theorem isLiouvillePairSeq_iff_liouville {ξ : ℝ} : IsLiouvillePairSeq ξ ↔ Liouville ξ := by
  constructor
  · rintro ⟨p, q, ω, _, hq, hω, hbound⟩ n
    obtain ⟨k, hk⟩ := (hω.eventually_ge_atTop (n : ℝ)).exists
    refine ⟨p k, q k, hq k, ?_, ?_⟩
    · intro heq
      have h0 : |ξ - (p k : ℝ) / q k| = 0 := by rw [heq, sub_self, abs_zero]
      exact (hbound k).1.ne' h0
    · refine (hbound k).2.trans_le ?_
      rw [← Real.rpow_natCast]
      have hq1 : (1 : ℝ) ≤ (q k : ℝ) := by exact_mod_cast (hq k).le
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow_of_exponent_le hq1 hk)
  · intro hξ
    obtain ⟨r, ω, hinj, hden, hω, hbound⟩ := isLiouvilleSeq_iff_liouville.mpr hξ
    refine ⟨fun k ↦ (r k).num, fun k ↦ ((r k).den : ℤ), ω, ?_, ?_, hω, ?_⟩
    · convert hinj using 1
      funext k
      exact Rat.num_div_den (r k)
    · intro k
      have hk : 1 < (r k).den := hden k
      change (1 : ℤ) < ((r k).den : ℤ)
      exact_mod_cast hk
    · intro k
      simpa [Rat.cast_def] using hbound k

/-- The set `𝕃` of all Liouville numbers in `ℝ`. -/
def liouvilleSet : Set ℝ :=
  {ξ : ℝ | Liouville ξ}

/-- Definitional unfolding of `liouvilleSet`. -/
theorem liouvilleSet_def : liouvilleSet = {ξ : ℝ | Liouville ξ} :=
  rfl

/-- Membership characterization for `liouvilleSet`. -/
@[simp, grind =]
theorem mem_liouvilleSet_iff {ξ : ℝ} : ξ ∈ liouvilleSet ↔ Liouville ξ :=
  Iff.rfl

end Liouville

section RatDenC

/-- Denominator of a complex number if it lies in the image of `ℚ → ℂ`, and `0` otherwise. -/
noncomputable def ratDenℂ (z : ℂ) : ℕ := by
  classical exact if h : ∃ q : ℚ, (q : ℂ) = z then h.choose.den else 0

/-- Definitional unfolding of `ratDenℂ`. -/
theorem ratDenℂ_def (z : ℂ) :
    ratDenℂ z = by classical exact if h : ∃ q : ℚ, (q : ℂ) = z then h.choose.den else 0 :=
  rfl

/-- On a rational number coerced to `ℂ`, `ratDenℂ` agrees with `Rat.den`. -/
@[simp, grind =]
theorem ratDenℂ_ratCast (q : ℚ) : ratDenℂ (q : ℂ) = q.den := by
  classical
  have h : ∃ q' : ℚ, (q' : ℂ) = (q : ℂ) := ⟨q, rfl⟩
  rw [ratDenℂ_def, dite_eq_left h]
  have hq : h.choose = q := Rat.cast_injective h.choose_spec
  rw [hq]

/-- For `z` in the range of `ℚ → ℂ`, `ratDenℂ z` is strictly positive. -/
theorem ratDenℂ_pos_of_mem_range {z : ℂ} (hz : z ∈ Set.range ((↑) : ℚ → ℂ)) :
    0 < ratDenℂ z := by
  obtain ⟨q, rfl⟩ := hz
  rw [ratDenℂ_ratCast]
  exact q.pos

/-- Fundamental Diophantine lower bound between two distinct rational numbers in `ℂ`:
`(r₁.den * r₂.den)⁻¹ ≤ ‖(r₁ : ℂ) - (r₂ : ℂ)‖`. -/
theorem inv_le_norm_ratCast_sub_ratCast {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂) :
    ((r₁.den : ℝ) * (r₂.den : ℝ))⁻¹ ≤ ‖(r₁ : ℂ) - (r₂ : ℂ)‖ := by
  have hnorm : ‖(r₁ : ℂ) - (r₂ : ℂ)‖ = |(r₁ - r₂ : ℝ)| := by
    rw [← Rat.cast_sub, Complex.norm_ratCast, Rat.cast_sub]
  rw [hnorm]
  have hne_sub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  let d : ℚ := r₁ - r₂
  have hd_num : d.num ≠ 0 := Rat.num_ne_zero.mpr hne_sub
  have hd_abs_num : (1 : ℝ) ≤ |(d.num : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |d.num| := Int.one_le_abs hd_num
    exact_mod_cast h1
  have hd_eq : |(r₁ - r₂ : ℝ)| = |(d.num : ℝ)| / (d.den : ℝ) := by
    rw [← Rat.cast_sub]
    change |(d : ℝ)| = _
    rw [Rat.cast_def, abs_div, abs_of_pos (Nat.cast_pos.mpr d.pos : (0 : ℝ) < (d.den : ℝ))]
  have hd_dvd : d.den ∣ r₁.den * r₂.den := Rat.sub_den_dvd r₁ r₂
  have hd_le : (d.den : ℝ) ≤ (r₁.den : ℝ) * (r₂.den : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos r₁.pos r₂.pos) hd_dvd
  rw [hd_eq]
  calc ((r₁.den : ℝ) * (r₂.den : ℝ))⁻¹
      ≤ (d.den : ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr d.pos) hd_le
    _ = 1 / (d.den : ℝ) := (one_div _).symm
    _ ≤ |(d.num : ℝ)| / (d.den : ℝ) :=
        div_le_div_of_nonneg_right hd_abs_num (Nat.cast_nonneg _)

end RatDenC

section TranscendenceDefs

/-- A function `f : ℂ → ℂ` satisfies a nontrivial algebraic (polynomial) relation over `ℂ[z]` on
`Ω : Set ℂ` if there exists a nonzero polynomial `H ∈ (ℂ[z])[Y]` such that `H(z, f z) = 0` for
all `z ∈ Ω`. -/
def IsPolyRelationOn (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ H : Polynomial (Polynomial ℂ), H ≠ 0 ∧
    ∀ z ∈ Ω, (H.map (Polynomial.evalRingHom z)).eval (f z) = 0

/-- Definitional unfolding of `IsPolyRelationOn`. -/
theorem isPolyRelationOn_def (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsPolyRelationOn f Ω ↔
      ∃ H : Polynomial (Polynomial ℂ), H ≠ 0 ∧
        ∀ z ∈ Ω, (H.map (Polynomial.evalRingHom z)).eval (f z) = 0 :=
  Iff.rfl

/-- A function `f : ℂ → ℂ` is transcendental on `Ω` if it satisfies no nontrivial polynomial
relation over `ℂ[z]` on `Ω`. -/
def IsTranscendentalOn (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ¬ IsPolyRelationOn f Ω

/-- Definitional unfolding of `IsTranscendentalOn`. -/
theorem isTranscendentalOn_def (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsTranscendentalOn f Ω ↔ ¬ IsPolyRelationOn f Ω :=
  Iff.rfl

/-- Explicit quantifier characterization of `IsTranscendentalOn`. -/
theorem isTranscendentalOn_iff (f : ℂ → ℂ) (Ω : Set ℂ) :
    IsTranscendentalOn f Ω ↔
      ∀ H : Polynomial (Polynomial ℂ),
        (∀ z ∈ Ω, (H.map (Polynomial.evalRingHom z)).eval (f z) = 0) → H = 0 := by
  simp only [IsTranscendentalOn, IsPolyRelationOn, not_exists, not_and]
  constructor
  · intro h H hH
    by_contra hne
    exact h H hne hH
  · intro h H hne hH
    exact hne (h H hH)

/-- **Mahler's Question (1984)**: Are there transcendental entire functions mapping every Liouville
number to a Liouville number? -/
def MahlerLiouvilleQuestion : Prop :=
  ∃ f : ℂ → ℂ, Complex.IsTranscendentalEntire f ∧
    ∀ ξ : ℝ, Liouville ξ → ∃ η : ℝ, f (ξ : ℂ) = (η : ℂ) ∧ Liouville η

/-- Definitional unfolding of `MahlerLiouvilleQuestion`. -/
theorem mahlerLiouvilleQuestion_def :
    MahlerLiouvilleQuestion ↔
      ∃ f : ℂ → ℂ, Complex.IsTranscendentalEntire f ∧
        ∀ ξ : ℝ, Liouville ξ → ∃ η : ℝ, f (ξ : ℂ) = (η : ℂ) ∧ Liouville η :=
  Iff.rfl

/-- **Rational Denominator Growth Question**: For a given `t : ℕ`, does there exist a
transcendental entire function `f` mapping `ℚ` into `ℚ` such that `den(f(p/q)) = O(q^t)` as
`q → ∞`? -/
def RationalDenGrowthQuestion (t : ℕ) : Prop :=
  ∃ f : ℂ → ℂ, Complex.IsTranscendentalEntire f ∧
    (∀ r : ℚ, f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ)) ∧
    (fun r : ℚ ↦ (ratDenℂ (f (r : ℂ)) : ℝ)) =O[Filter.atTop.comap Rat.den]
      (fun r : ℚ ↦ (r.den : ℝ) ^ (t : ℝ))

/-- Definitional unfolding of `RationalDenGrowthQuestion`. -/
theorem rationalDenGrowthQuestion_def (t : ℕ) :
    RationalDenGrowthQuestion t ↔
      ∃ f : ℂ → ℂ, Complex.IsTranscendentalEntire f ∧
        (∀ r : ℚ, f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ)) ∧
        (fun r : ℚ ↦ (ratDenℂ (f (r : ℂ)) : ℝ)) =O[Filter.atTop.comap Rat.den]
          (fun r : ℚ ↦ (r.den : ℝ) ^ (t : ℝ)) :=
  Iff.rfl

end TranscendenceDefs

section TaylorBridges

private lemma polynomial_analyticAt (p : Polynomial ℂ) (a : ℂ) : AnalyticAt ℂ p.eval a :=
  (Polynomial.differentiable (p := p)).analyticAt a

/-- The formal Taylor series at `0` of the evaluation map of a polynomial `P : ℂ[X]` equals `P`
coerced to `PowerSeries ℂ`. -/
theorem taylorSeries_polynomial_eval (P : Polynomial ℂ) :
    TauCeti.taylorSeries P.eval 0 = (P : PowerSeries ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      have hp_an : AnalyticAt ℂ p.eval 0 := polynomial_analyticAt p 0
      have hq_an : AnalyticAt ℂ q.eval 0 := polynomial_analyticAt q 0
      have heval : (p + q).eval = p.eval + q.eval := funext fun z ↦ Polynomial.eval_add
      rw [heval, TauCeti.taylorSeries_add hp_an hq_an, hp, hq, Polynomial.coe_add]
  | monomial n a =>
      have hpow : TauCeti.taylorSeries (fun z : ℂ ↦ z ^ n) 0 =
          (PowerSeries.X : PowerSeries ℂ) ^ n := by
        have hid : (fun z : ℂ ↦ z ^ n) = (fun z : ℂ ↦ z - 0) ^ n := by
          ext z; simp
        rw [hid, TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) n,
          TauCeti.taylorSeries_sub_const]
      have heval : (Polynomial.monomial n a).eval = a • (fun z : ℂ ↦ z ^ n) := by
        ext z; simp [Polynomial.eval_monomial, smul_eq_mul]
      rw [heval, TauCeti.taylorSeries_smul, hpow, Polynomial.coe_monomial,
        PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.smul_eq_C_mul]

private lemma analyticAt_polyRel {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (H : Polynomial (Polynomial ℂ)) :
    AnalyticAt ℂ (fun z ↦ (H.map (Polynomial.evalRingHom z)).eval (f z)) a := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
      have heq : (fun z ↦ ((p + q).map (Polynomial.evalRingHom z)).eval (f z)) =
          (fun z ↦ (p.map (Polynomial.evalRingHom z)).eval (f z)) +
          (fun z ↦ (q.map (Polynomial.evalRingHom z)).eval (f z)) := by
        ext z; simp [Polynomial.map_add, Polynomial.eval_add]
      rw [heq]
      exact hp.add hq
  | monomial n c =>
      have heq : (fun z ↦ ((Polynomial.monomial n c).map (Polynomial.evalRingHom z)).eval (f z)) =
          fun z ↦ c.eval z * f z ^ n := by
        ext z; simp [Polynomial.map_monomial, Polynomial.eval_monomial]
      rw [heq]
      exact (polynomial_analyticAt c a).mul (hf.pow n)

/-- Evaluating a polynomial `H : (ℂ[X])[Y]` at `TauCeti.taylorSeries f 0` gives the formal Taylor
series at `0` of `z ↦ (H.map (Polynomial.evalRingHom z)).eval (f z)`. -/
theorem aeval_taylorSeries_eq_taylorSeries_polyRel (H : Polynomial (Polynomial ℂ))
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Polynomial.aeval (TauCeti.taylorSeries f 0) H =
      TauCeti.taylorSeries (fun z ↦ (H.map (Polynomial.evalRingHom z)).eval (f z)) 0 := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
      have hp_an : AnalyticAt ℂ (fun z ↦ (p.map (Polynomial.evalRingHom z)).eval (f z)) 0 :=
        analyticAt_polyRel hf p
      have hq_an : AnalyticAt ℂ (fun z ↦ (q.map (Polynomial.evalRingHom z)).eval (f z)) 0 :=
        analyticAt_polyRel hf q
      have heval : (fun z ↦ ((p + q).map (Polynomial.evalRingHom z)).eval (f z)) =
          (fun z ↦ (p.map (Polynomial.evalRingHom z)).eval (f z)) +
          (fun z ↦ (q.map (Polynomial.evalRingHom z)).eval (f z)) := by
        ext z
        simp [Polynomial.map_add, Polynomial.eval_add]
      rw [map_add, hp, hq, heval, TauCeti.taylorSeries_add hp_an hq_an]
  | monomial n c =>
      have heval : (fun z ↦ ((Polynomial.monomial n c).map (Polynomial.evalRingHom z)).eval (f z)) =
          c.eval * (f ^ n) := by
        ext z
        simp [Polynomial.map_monomial, Polynomial.eval_monomial]
      have halg : algebraMap (Polynomial ℂ) (PowerSeries ℂ) c = (c : PowerSeries ℂ) := by
        rw [PowerSeries.algebraMap_apply']
        exact congrArg (fun φ : PowerSeries ℂ → PowerSeries ℂ ↦ φ c) PowerSeries.map_id
      rw [Polynomial.aeval_monomial, halg, heval,
        TauCeti.taylorSeries_mul (polynomial_analyticAt c 0) (hf.pow n),
        taylorSeries_polynomial_eval c, TauCeti.taylorSeries_pow hf n]

/-- Equivalence between `IsTranscendentalOn f Ω` and transcendence of `TauCeti.taylorSeries f 0`
over `ℂ[X]` when `f` is analytic on a connected open set `Ω` containing `0`. -/
theorem isTranscendentalOn_iff_transcendental_taylorSeries {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) (h0 : (0 : ℂ) ∈ Ω)
    (hf : AnalyticOnNhd ℂ f Ω) :
    IsTranscendentalOn f Ω ↔ Transcendental (Polynomial ℂ) (TauCeti.taylorSeries f 0) := by
  rw [isTranscendentalOn_iff, transcendental_iff]
  constructor
  · intro htrans H hH
    refine htrans H fun z hz ↦ ?_
    have hg_an : AnalyticOnNhd ℂ (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) Ω :=
      fun w hw ↦ analyticAt_polyRel (hf w hw) H
    have hts : TauCeti.taylorSeries
        (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) 0 = 0 := by
      rw [← aeval_taylorSeries_eq_taylorSeries_polyRel H (hf 0 h0), hH]
    have h_ev0 : (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) =ᶠ[𝓝 0] 0 :=
      (analyticAt_polyRel (hf 0 h0) H).taylorSeries_eq_zero_iff.mp hts
    have h_freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (H.map (Polynomial.evalRingHom w)).eval (f w) = 0 :=
      (h_ev0.filter_mono nhdsWithin_le_nhds).frequently
    exact hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hΩ_conn h0 h_freq hz
  · intro htrans H hH
    refine htrans H ?_
    rw [aeval_taylorSeries_eq_taylorSeries_polyRel H (hf 0 h0)]
    have h_ev0 : (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hΩ_open.mem_nhds h0] with w hw
      exact hH w hw
    exact (analyticAt_polyRel (hf 0 h0) H).taylorSeries_eq_zero_iff.mpr h_ev0

private lemma norm_polynomial_eval_le_const_mul_one_add_pow (p : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖p.eval z‖ ≤ C * (1 + ‖z‖) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * ‖z‖ ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * (1 + ‖z‖) ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i :=
              pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_nonneg z]) i
          _ ≤ (1 + ‖z‖) ^ p.natDegree :=
              pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi_le
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * (1 + ‖z‖) ^ p.natDegree := by
        rw [← Finset.sum_mul]

private lemma norm_polynomial_eval_ge_half_leading_mul_pow (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      (‖p.leadingCoeff‖ / 2) * ‖z‖ ^ p.natDegree ≤ ‖p.eval z‖ := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_pos : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr hlc
  have heq := p.isEquivalent_cobounded_leading_monomial
  have hmem : ∀ᶠ z in cobounded ℂ,
      ‖p.eval z - p.leadingCoeff * z ^ p.natDegree‖ ≤
        (1 / 2 : ℝ) * ‖p.leadingCoeff * z ^ p.natDegree‖ :=
    heq.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨R₀, _, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hmem
  refine ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right R₀ 1), fun z hz ↦ ?_⟩
  have hz₀ : R₀ ≤ ‖z‖ := (le_max_left R₀ 1).trans hz
  have hsub : ‖p.eval z - p.leadingCoeff * z ^ p.natDegree‖ ≤
      (1 / 2 : ℝ) * ‖p.leadingCoeff * z ^ p.natDegree‖ := hR₀ hz₀
  have htri : ‖p.leadingCoeff * z ^ p.natDegree‖ - ‖p.eval z‖ ≤
      ‖p.eval z - p.leadingCoeff * z ^ p.natDegree‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hnorm : ‖p.leadingCoeff * z ^ p.natDegree‖ = ‖p.leadingCoeff‖ * ‖z‖ ^ p.natDegree := by
    rw [norm_mul, norm_pow]
  linarith

/-- If `f` is entire and `TauCeti.taylorSeries f 0` is algebraic over `ℂ[X]`, then `f` equals
`P.eval` for some complex polynomial `P : ℂ[X]`. -/
theorem exists_polynomial_eval_of_isAlgebraic_taylorSeries {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (halg : IsAlgebraic (Polynomial ℂ) (TauCeti.taylorSeries f 0)) :
    ∃ P : Polynomial ℂ, f = P.eval := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  obtain ⟨H, hH_ne, hH_eval⟩ := halg
  have hrel : ∀ z : ℂ, (H.map (Polynomial.evalRingHom z)).eval (f z) = 0 := by
    have hg_an : AnalyticOnNhd ℂ
        (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) Set.univ :=
      fun w _ ↦ analyticAt_polyRel (hf_an w (Set.mem_univ w)) H
    have hts : TauCeti.taylorSeries
        (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) 0 = 0 := by
      rw [← aeval_taylorSeries_eq_taylorSeries_polyRel H (hf_an 0 (Set.mem_univ 0)), hH_eval]
    have h_ev0 : (fun w ↦ (H.map (Polynomial.evalRingHom w)).eval (f w)) =ᶠ[𝓝 0] 0 :=
      (analyticAt_polyRel (hf_an 0 (Set.mem_univ 0)) H).taylorSeries_eq_zero_iff.mp hts
    have h_freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (H.map (Polynomial.evalRingHom w)).eval (f w) = 0 :=
      (h_ev0.filter_mono nhdsWithin_le_nhds).frequently
    intro z
    exact hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ 0) h_freq (Set.mem_univ z)
  let L : Polynomial ℂ := H.leadingCoeff
  have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH_ne
  obtain ⟨R, hR_pos, hR_L⟩ := norm_polynomial_eval_ge_half_leading_mul_pow L hL_ne
  have hlc_pos : 0 < ‖L.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hL_ne)
  let D : ℕ := H.natDegree
  let M : ℕ := (Finset.range (D + 1)).sup fun i ↦ (H.coeff i).natDegree
  have hcoeff_bd : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i : ℕ) (z : ℂ), i < D → ‖(H.coeff i).eval z‖ ≤ C * (1 + ‖z‖) ^ M := by
    have h_each : ∀ i : ℕ, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧
        ∀ z : ℂ, ‖(H.coeff i).eval z‖ ≤ Cᵢ * (1 + ‖z‖) ^ M := by
      intro i
      rcases lt_or_ge i (D + 1) with hi | hi
      · obtain ⟨Cᵢ, hCᵢ0, hCᵢ⟩ := norm_polynomial_eval_le_const_mul_one_add_pow (H.coeff i)
        refine ⟨Cᵢ, hCᵢ0, fun z ↦ (hCᵢ z).trans ?_⟩
        refine mul_le_mul_of_nonneg_left ?_ hCᵢ0
        refine pow_le_pow_right₀ (by linarith [norm_nonneg z]) ?_
        exact Finset.le_sup (f := fun j ↦ (H.coeff j).natDegree) (Finset.mem_range.mpr hi)
      · have hzero : H.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        refine ⟨0, le_rfl, fun z ↦ by simp [hzero]⟩
    choose C_fn hC_nonneg hC_le using h_each
    refine ⟨∑ i ∈ Finset.range D, C_fn i, Finset.sum_nonneg fun i _ ↦ hC_nonneg i,
      fun i z hi ↦ ?_⟩
    calc ‖(H.coeff i).eval z‖ ≤ C_fn i * (1 + ‖z‖) ^ M := hC_le i z
      _ ≤ (∑ j ∈ Finset.range D, C_fn j) * (1 + ‖z‖) ^ M := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [norm_nonneg z]) M)
          exact Finset.single_le_sum (fun j _ ↦ hC_nonneg j) (Finset.mem_range.mpr hi)
  obtain ⟨C, hC0, hC⟩ := hcoeff_bd
  let c₀ : ℝ := ‖L.leadingCoeff‖ / 2
  have hc₀_pos : 0 < c₀ := half_pos hlc_pos
  let R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right R 1)
  have h_large : ∀ z : ℂ, R₁ ≤ ‖z‖ →
      ‖f z‖ ≤ (1 + (D : ℝ) * C * (2 : ℝ) ^ M / c₀) * ‖z‖ ^ M := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_right R 1).trans hz
    have hzR : R ≤ ‖z‖ := (le_max_left R 1).trans hz
    have hzM : 1 ≤ ‖z‖ ^ M := one_le_pow₀ hz1
    have h_one_add : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
    have h_one_add_pow : (1 + ‖z‖) ^ M ≤ (2 : ℝ) ^ M * ‖z‖ ^ M := by
      calc (1 + ‖z‖) ^ M ≤ (2 * ‖z‖) ^ M :=
            pow_le_pow_left₀ (by linarith [norm_nonneg z]) h_one_add M
        _ = (2 : ℝ) ^ M * ‖z‖ ^ M := mul_pow 2 ‖z‖ M
    rcases le_total ‖f z‖ 1 with hfz1 | hfz1
    · calc ‖f z‖ ≤ 1 := hfz1
        _ ≤ 1 * ‖z‖ ^ M := by rw [one_mul]; exact hzM
        _ ≤ (1 + (D : ℝ) * C * (2 : ℝ) ^ M / c₀) * ‖z‖ ^ M := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) M)
            have hnonneg : 0 ≤ (D : ℝ) * C * (2 : ℝ) ^ M / c₀ := by positivity
            linarith
    · have hL_ge : c₀ * ‖z‖ ^ L.natDegree ≤ ‖L.eval z‖ := hR_L z hzR
      have hL_ge_c0 : c₀ ≤ ‖L.eval z‖ := by
        calc c₀ = c₀ * 1 := (mul_one c₀).symm
          _ ≤ c₀ * ‖z‖ ^ L.natDegree :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hz1) hc₀_pos.le
          _ ≤ ‖L.eval z‖ := hL_ge
      have hL_pos : 0 < ‖L.eval z‖ := lt_of_lt_of_le hc₀_pos hL_ge_c0
      have hL_ne_z : L.eval z ≠ 0 := norm_pos_iff.mp hL_pos
      have hL_map_ne : (Polynomial.evalRingHom z) H.leadingCoeff ≠ 0 := by
        simpa [Polynomial.evalRingHom, L] using hL_ne_z
      have hnat_deg : (H.map (Polynomial.evalRingHom z)).natDegree = D :=
        Polynomial.natDegree_map_eq_iff.mpr (Or.inl hL_map_ne)
      have hrel_z := hrel z
      rw [Polynomial.eval_eq_sum_range, hnat_deg] at hrel_z
      change ∑ i ∈ Finset.range (D + 1), (H.map (Polynomial.evalRingHom z)).coeff i * f z ^ i = 0
        at hrel_z
      rw [Finset.sum_range_succ] at hrel_z
      have htop : (H.map (Polynomial.evalRingHom z)).coeff D * f z ^ D =
          L.eval z * f z ^ D := by
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        rfl
      rw [htop] at hrel_z
      have hsum_eq : L.eval z * f z ^ D =
          - ∑ i ∈ Finset.range D, (H.coeff i).eval z * f z ^ i := by
        have : ∑ i ∈ Finset.range D, (H.map (Polynomial.evalRingHom z)).coeff i * f z ^ i =
            ∑ i ∈ Finset.range D, (H.coeff i).eval z * f z ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        rw [this] at hrel_z
        exact eq_neg_of_add_eq_zero_right hrel_z
      rcases Nat.eq_zero_or_pos D with hD0 | hD_pos
      · exfalso
        rw [hD0, Finset.range_zero, Finset.sum_empty, neg_zero, pow_zero, mul_one] at hsum_eq
        exact hL_ne_z hsum_eq
      · have hnorm_eq : ‖L.eval z‖ * ‖f z‖ ^ D ≤
            ∑ i ∈ Finset.range D, ‖(H.coeff i).eval z‖ * ‖f z‖ ^ i := by
          calc ‖L.eval z‖ * ‖f z‖ ^ D = ‖L.eval z * f z ^ D‖ := by rw [norm_mul, norm_pow]
            _ = ‖- ∑ i ∈ Finset.range D, (H.coeff i).eval z * f z ^ i‖ := by rw [hsum_eq]
            _ = ‖∑ i ∈ Finset.range D, (H.coeff i).eval z * f z ^ i‖ := norm_neg _
            _ ≤ ∑ i ∈ Finset.range D, ‖(H.coeff i).eval z * f z ^ i‖ := norm_sum_le _ _
            _ = ∑ i ∈ Finset.range D, ‖(H.coeff i).eval z‖ * ‖f z‖ ^ i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [norm_mul, norm_pow]
        have hsum_le : ∑ i ∈ Finset.range D, ‖(H.coeff i).eval z‖ * ‖f z‖ ^ i ≤
            ∑ i ∈ Finset.range D, (C * (1 + ‖z‖) ^ M) * ‖f z‖ ^ (D - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < D := Finset.mem_range.mp hi
          refine mul_le_mul (hC i z hi_lt) ?_ (pow_nonneg (norm_nonneg _) i)
            (mul_nonneg hC0 (pow_nonneg (by linarith [norm_nonneg z]) M))
          exact pow_le_pow_right₀ hfz1 (by omega)
        have hsum_bd : ∑ i ∈ Finset.range D, (C * (1 + ‖z‖) ^ M) * ‖f z‖ ^ (D - 1) =
            (D : ℝ) * (C * (1 + ‖z‖) ^ M) * ‖f z‖ ^ (D - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        have hpow_split : ‖f z‖ ^ D = ‖f z‖ ^ (D - 1) * ‖f z‖ := by
          have : D = (D - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        have hfz_pow_pos : 0 < ‖f z‖ ^ (D - 1) := pow_pos (lt_of_lt_of_le one_pos hfz1) _
        have hmul_le : ‖L.eval z‖ * ‖f z‖ ≤ (D : ℝ) * (C * (1 + ‖z‖) ^ M) := by
          have h1 : (‖L.eval z‖ * ‖f z‖) * ‖f z‖ ^ (D - 1) ≤
              ((D : ℝ) * (C * (1 + ‖z‖) ^ M)) * ‖f z‖ ^ (D - 1) := by
            calc (‖L.eval z‖ * ‖f z‖) * ‖f z‖ ^ (D - 1)
                = ‖L.eval z‖ * ‖f z‖ ^ D := by rw [hpow_split]; ring
              _ ≤ (D : ℝ) * (C * (1 + ‖z‖) ^ M) * ‖f z‖ ^ (D - 1) :=
                  (hnorm_eq.trans hsum_le).trans_eq hsum_bd
          exact le_of_mul_le_mul_right h1 hfz_pow_pos
        have hc0_mul : c₀ * ‖f z‖ ≤ (D : ℝ) * C * (2 : ℝ) ^ M * ‖z‖ ^ M := by
          calc c₀ * ‖f z‖ ≤ ‖L.eval z‖ * ‖f z‖ :=
                mul_le_mul_of_nonneg_right hL_ge_c0 (norm_nonneg _)
            _ ≤ (D : ℝ) * (C * (1 + ‖z‖) ^ M) := hmul_le
            _ ≤ (D : ℝ) * (C * ((2 : ℝ) ^ M * ‖z‖ ^ M)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
                exact mul_le_mul_of_nonneg_left h_one_add_pow hC0
            _ = (D : ℝ) * C * (2 : ℝ) ^ M * ‖z‖ ^ M := by ring
        have hdiv : ‖f z‖ ≤ ((D : ℝ) * C * (2 : ℝ) ^ M / c₀) * ‖z‖ ^ M := by
          rw [mul_comm, ← le_div_iff₀ hc₀_pos] at hc0_mul
          simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hc0_mul
        calc ‖f z‖ ≤ ((D : ℝ) * C * (2 : ℝ) ^ M / c₀) * ‖z‖ ^ M := hdiv
          _ ≤ (1 + (D : ℝ) * C * (2 : ℝ) ^ M / c₀) * ‖z‖ ^ M := by
              refine mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg z) M)
  have hO : f =O[cobounded ℂ] (· ^ M) := by
    refine Asymptotics.IsBigO.of_bound (1 + (D : ℝ) * C * (2 : ℝ) ^ M / c₀) ?_
    filter_upwards [eventually_cobounded_le_norm R₁] with z hz
    simpa [norm_pow] using h_large z hz
  obtain ⟨P, _, hP⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow hO
  exact ⟨P, hP⟩

/-- For an entire function `f : ℂ → ℂ`, `Complex.IsTranscendentalEntire f` is equivalent to
transcendence of its formal Taylor series `TauCeti.taylorSeries f 0` over `ℂ[X]`. -/
theorem isTranscendentalEntire_iff_transcendental_taylorSeries {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    Complex.IsTranscendentalEntire f ↔
      Transcendental (Polynomial ℂ) (TauCeti.taylorSeries f 0) := by
  constructor
  · intro ⟨_, hnot_poly⟩
    rw [transcendental_iff]
    intro H hH
    by_contra hne
    obtain ⟨P, hP⟩ := exists_polynomial_eval_of_isAlgebraic_taylorSeries hf ⟨H, hne, hH⟩
    exact hnot_poly P hP
  · intro htrans
    refine ⟨hf, fun P hP ↦ ?_⟩
    rw [transcendental_iff] at htrans
    have hts : TauCeti.taylorSeries f 0 = (P : PowerSeries ℂ) := by
      rw [hP, taylorSeries_polynomial_eval]
    have hzero :
        Polynomial.aeval (TauCeti.taylorSeries f 0) (Polynomial.X - Polynomial.C P) = 0 := by
      simp [hts, PowerSeries.algebraMap_apply']
    have hne : (Polynomial.X - Polynomial.C P : Polynomial (Polynomial ℂ)) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero P
    exact hne (htrans _ hzero)

/-- The formal Taylor series of `Complex.exp` at `0` is transcendental over `ℂ[X]`. -/
theorem transcendental_taylorSeries_exp :
    Transcendental (Polynomial ℂ) (TauCeti.taylorSeries Complex.exp 0) :=
  (isTranscendentalEntire_iff_transcendental_taylorSeries Complex.differentiable_exp).mp
    Complex.isTranscendentalEntire_exp

/-- Subtracting a constant from an entire function preserves transcendence of its Taylor series
over `ℂ[X]`. -/
theorem transcendental_taylorSeries_sub_const {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htrans : Transcendental (Polynomial ℂ) (TauCeti.taylorSeries f 0)) (c : ℂ) :
    Transcendental (Polynomial ℂ) (TauCeti.taylorSeries (fun z ↦ f z - c) 0) := by
  rw [← isTranscendentalEntire_iff_transcendental_taylorSeries hf] at htrans
  rw [← isTranscendentalEntire_iff_transcendental_taylorSeries (hf.sub_const c)]
  refine ⟨hf.sub_const c, fun P hP ↦ ?_⟩
  refine htrans.2 (P + Polynomial.C c) ?_
  ext z
  have hz := congrFun hP z
  simp only [Polynomial.eval_add, Polynomial.eval_C, ← hz, sub_add_cancel]

end TaylorBridges

end Papers.arxiv_2305_13461
