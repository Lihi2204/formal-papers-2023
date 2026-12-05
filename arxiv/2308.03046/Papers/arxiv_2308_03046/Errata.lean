module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjeev Kumar, Jitender Singh, "On a factorization result of Stefanescu--II", arXiv:2308.03046
(v1), https://arxiv.org/abs/2308.03046v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2308.03046/README.md. -/

public import Papers.arxiv_2308_03046.MainTheorems
public import Papers.arxiv_2308_03046.ZLocalDVR

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Source Discrepancies

Formal counterexamples on discrete valuation rings $\mathbb{Z}_{(p)}$ satisfying every standing
and local assumption of S. Kumar and J. Singh, *On a factorization result of \c{S}tef\u{a}nescu--II*
(`arXiv:2308.03046v1`), isolating three statements whose literal compiled formulations require
refinement.

## Main declarations

- `Errata.newtonIndexOneToN`, `Errata.erratumOne_newtonIndex_one_to_n_ne_max`: for $p = 3$ and
  $f = g = X^2 + 9X + 3 \in \mathbb{Z}_{(3)}[X]$, using the index range $1 \le i \le n$ in place of
  $0 \le i \le n - 1$ breaks the product identity $e(fg) = \max(e(f), e(g))$ (and evaluates the
  undefined $i = n$ slope).
- `Errata.erratumTwo_remark_d_eq_two_counterexample`: for $p = 2$ and
  $f = 2(4X^3 + 3X + 1) \in \mathbb{Z}_{(2)}[X]$ ($n = 3$, $s = 1$, $d = 2$), all hypotheses of
  Theorem 1 and the Remark ($d = 2$, $0 < s < n/2$) hold, yet $f$ is reducible and has no factor
  of degree $(n - s)/2 = 1$ or $n - s = 2$.
- `Errata.erratumThree_exampleOne_thmOne_counterexample`: for $p = 2$ and
  $f = (1 + 2X + 8X^2)(1 - 4X + 16X^2 + 64X^3) \in \mathbb{Z}_{(2)}[X]$ ($n = 5$, $s = 1$,
  $d = n - 1 = 4$), all hypotheses of Theorem 1 (and primitivity) hold with $(n - s)/d = 1$, yet
  $f$ is reducible and admits no proper non-unit factor whose degree is divisible by $n - 1 = 4$.

## Source correspondence

- `Article-II-SKJS-2023v1.tex`, Section 1, display for $e(f)$ (line 62):
  `Errata.erratumOne_newtonIndex_one_to_n_ne_max`.
- `Article-II-SKJS-2023v1.tex`, Section 1, Remark ($d = 2$, $0 < s < n/2$, line 125):
  `Errata.erratumTwo_remark_d_eq_two_counterexample`.
- `Article-II-SKJS-2023v1.tex`, Section 1, Example 1 invocation of Theorem 1 (line 139):
  `Errata.erratumThree_exampleOne_thmOne_counterexample`.
-/

public section

open Polynomial

namespace Papers.arxiv_2308_03046

open Polynomial ZLocalDVR

namespace Errata

private instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Candidate Newton index taking the supremum of secant slopes over `1 ≤ i ≤ f.natDegree`
rather than `0 ≤ i < f.natDegree`. -/
noncomputable def newtonIndexOneToN {R : Type*} [Ring R] (f : R[X])
    (v : AddValuation R (WithTop ℤ)) : WithBot ℚ :=
  (Finset.Icc 1 f.natDegree).sup (Polynomial.newtonSlopeAt f v)

/-- Definitional unfolding of `Errata.newtonIndexOneToN`. -/
theorem newtonIndexOneToN_def {R : Type*} [Ring R] (f : R[X])
    (v : AddValuation R (WithTop ℤ)) :
    newtonIndexOneToN f v = (Finset.Icc 1 f.natDegree).sup (Polynomial.newtonSlopeAt f v) := (rfl)

/-- The index `i = f.natDegree` contributes `⊥` (`n - n = 0`), so `newtonIndexOneToN` drops
`i = 0` and evaluates only `1 ≤ i < n`. -/
theorem newtonIndexOneToN_eq_Ico {R : Type*} [Ring R] (f : R[X])
    (v : AddValuation R (WithTop ℤ)) :
    newtonIndexOneToN f v = (Finset.Ico 1 f.natDegree).sup (Polynomial.newtonSlopeAt f v) := by
  rw [newtonIndexOneToN_def]
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_mono Finset.Ico_subset_Icc_self)
  rw [Finset.mem_Icc] at hi
  rcases eq_or_lt_of_le hi.2 with rfl | hlt
  · rw [Polynomial.newtonSlopeAt_of_le f v le_rfl]
    exact bot_le
  · exact Finset.le_sup (Finset.mem_Ico.mpr ⟨hi.1, hlt⟩)

/-- On the discrete valuation ring $\mathbb{Z}_{(3)}$, the polynomial $f = X^2 + 9X + 3$
satisfies $\deg f \ge 2$ and $f(0) f_{\mathrm{lead}} \neq 0$, yet `newtonIndexOneToN` violates
$e(f \cdot f) = \max(e(f), e(f))$. -/
theorem erratumOne_newtonIndex_one_to_n_ne_max :
    let f : (ZLocal 3)[X] := (X ^ 2 + C 9 * X + C 3 : ℤ[X]).map (algebraMap ℤ (ZLocal 3))
    let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal 3)
    2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0 ∧ f.leadingCoeff ≠ 0 ∧
      newtonIndexOneToN (f * f) v ≠ max (newtonIndexOneToN f v) (newtonIndexOneToN f v) := by
  let f₀ : ℤ[X] := X ^ 2 + C 9 * X + C 3
  let f : (ZLocal 3)[X] := f₀.map (algebraMap ℤ (ZLocal 3))
  let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal 3)
  have hinj : Function.Injective (algebraMap ℤ (ZLocal 3)) :=
    IsLocalization.injective (ZLocal 3) (intPrimeIdeal 3).primeCompl_le_nonZeroDivisors
  have hf_deg0 : f₀.natDegree = 2 := by dsimp [f₀]; compute_degree!
  have hf_deg : f.natDegree = 2 := (natDegree_map_eq_of_injective hinj f₀).trans hf_deg0
  have hf_c0 : f.coeff 0 = algebraMap ℤ (ZLocal 3) 3 := by
    rw [coeff_map]; simp [f₀, coeff_X]
  have hf_c1 : f.coeff 1 = algebraMap ℤ (ZLocal 3) 9 := by
    rw [coeff_map]; simp [f₀, coeff_X]
  have hf_c2 : f.coeff 2 = algebraMap ℤ (ZLocal 3) 1 := by
    rw [coeff_map]; simp [f₀, coeff_X]
  have hf_lead : f.leadingCoeff = algebraMap ℤ (ZLocal 3) 1 := by
    rw [leadingCoeff, hf_deg, hf_c2]
  have hf0_ne : f.coeff 0 ≠ 0 := by
    rw [hf_c0]; exact (map_ne_zero_iff _ hinj).mpr (by decide)
  have hf_lead_ne : f.leadingCoeff ≠ 0 := by
    rw [hf_lead, map_one]; exact one_ne_zero
  have hv1 : v (f.coeff 1) = (2 : ℤ) := by
    rw [hf_c1]; exact dvrIntAddVal_algebraMap_pow_mul 3 2 (u := 1) (by decide)
  have hvn : v f.leadingCoeff = (0 : ℤ) := by
    rw [hf_lead, map_one, v.map_one]; rfl
  have hm1 : Polynomial.newtonSlopeAt f v 1 = (-2 : ℚ) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hf_deg]; decide) hvn hv1, hf_deg]
    norm_num
  have h_one_to_n_f : newtonIndexOneToN f v = (-2 : ℚ) := by
    rw [newtonIndexOneToN_eq_Ico, hf_deg, show Finset.Ico 1 2 = {1} from rfl,
      Finset.sup_singleton, hm1]
  have hff_eq : f * f = (f₀ * f₀).map (algebraMap ℤ (ZLocal 3)) := by rw [Polynomial.map_mul]
  have hff_deg0 : (f₀ * f₀).natDegree = 4 := by dsimp [f₀]; compute_degree!
  have hff_deg : (f * f).natDegree = 4 := by
    rw [hff_eq, natDegree_map_eq_of_injective hinj (f₀ * f₀), hff_deg0]
  have hff_c2_int : (f₀ * f₀).coeff 2 = (3 : ℤ) ^ 1 * 29 := by
    have hc0 : f₀.coeff 0 = 3 := by simp [f₀, coeff_X]
    have hc1 : f₀.coeff 1 = 9 := by simp [f₀, coeff_X]
    have hc2 : f₀.coeff 2 = 1 := by simp [f₀, coeff_X]
    rw [coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [hc0, hc1, hc2]
    norm_num
  have hff_c2 : (f * f).coeff 2 = algebraMap ℤ (ZLocal 3) ((3 : ℤ) ^ 1 * 29) := by
    rw [hff_eq, coeff_map, hff_c2_int]
  have hff_lead : (f * f).leadingCoeff = 1 := by
    rw [leadingCoeff_mul, hf_lead, map_one, one_mul]
  have hv_ff2 : v ((f * f).coeff 2) = (1 : ℤ) := by
    rw [hff_c2]; exact dvrIntAddVal_algebraMap_pow_mul 3 1 (u := 29) (by decide)
  have hv_ff_lead : v (f * f).leadingCoeff = (0 : ℤ) := by
    rw [hff_lead, v.map_one]; rfl
  have hmm2 : Polynomial.newtonSlopeAt (f * f) v 2 = (-1 / 2 : ℚ) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hff_deg]; decide) hv_ff_lead hv_ff2, hff_deg]
    norm_num
  have h_le_ff : ((-1 / 2 : ℚ) : WithBot ℚ) ≤ newtonIndexOneToN (f * f) v := by
    rw [← hmm2, newtonIndexOneToN_def]
    exact Finset.le_sup (Finset.mem_Icc.mpr ⟨by decide, by rw [hff_deg]; decide⟩)
  refine ⟨by rw [hf_deg], hf0_ne, hf_lead_ne, fun heq ↦ ?_⟩
  rw [heq, h_one_to_n_f, max_self, WithBot.coe_le_coe] at h_le_ff
  norm_num at h_le_ff

private lemma isPrimitive_of_coeff_zero_one {f : ℤ[X]} (hc0 : f.coeff 0 = 1) : f.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have hr0 := hr 0
  rw [hc0] at hr0
  exact isUnit_of_dvd_one hr0

private lemma irreducible_int_of_zmod_deg_le_three {q : ℕ} [Fact q.Prime] {f : ℤ[X]}
    (hfprim : f.IsPrimitive) (hfdeg : f.natDegree ∈ Finset.Icc 1 3)
    (hlead : ¬ (q : ℤ) ∣ f.leadingCoeff)
    (hnot : ∀ x : ZMod q, ¬ (f.map (Int.castRingHom (ZMod q))).IsRoot x) : Irreducible f := by
  have hlead0 : (Int.castRingHom (ZMod q)) f.leadingCoeff ≠ 0 := fun h0 ↦
    hlead (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h0)
  have hdeg_map : (f.map (Int.castRingHom (ZMod q))).natDegree = f.natDegree :=
    natDegree_map_eq_iff.mpr (.inl hlead0)
  exact irreducible_int_of_degree_le_three_zmod hfprim hlead (hdeg_map ▸ hfdeg) hnot

private lemma erratumTwo_q0_irreducible_rat :
    Irreducible ((C 4 * X ^ 3 + C 3 * X + C 1 : ℤ[X]).map (Int.castRingHom ℚ)) := by
  let q₀ : ℤ[X] := C 4 * X ^ 3 + C 3 * X + C 1
  have hq₀_prim : q₀.IsPrimitive := isPrimitive_of_coeff_zero_one (by simp [q₀, coeff_X])
  have hq₀_deg : q₀.natDegree = 3 := by dsimp [q₀]; compute_degree!
  have hq₀_lead : q₀.leadingCoeff = 4 := by
    rw [leadingCoeff, hq₀_deg]; simp [q₀, coeff_X, coeff_one]
  have hq₀_lead5 : ¬ (5 : ℤ) ∣ q₀.leadingCoeff := by rw [hq₀_lead]; decide
  have hq₀_no_root5 : ∀ x : ZMod 5, ¬ (q₀.map (Int.castRingHom (ZMod 5))).IsRoot x := by
    intro x
    rw [IsRoot, eval_map, eval₂_add, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    fin_cases x <;> decide
  have hq₀_irr : Irreducible q₀ :=
    irreducible_int_of_zmod_deg_le_three hq₀_prim (by rw [hq₀_deg]; decide) hq₀_lead5
      hq₀_no_root5
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq₀_prim).mp hq₀_irr

/-- On $\mathbb{Z}_{(2)}$, the non-primitive polynomial $f = 2(4X^3 + 3X + 1)$ satisfies
$\deg f \ge 2$, $f(0) \neq 0$, $0 < s < n/2$ (with $n = 3$, $s = 1$), strict slope maximality at
$s$, $d = 2$, and slope gap $2$, yet $f$ is reducible and has no factor of degree $(n - s)/2 = 1$ or
$n - s = 2$ in $\mathbb{Z}_{(2)}[X]$. -/
theorem erratumTwo_remark_d_eq_two_counterexample :
    let f : (ZLocal 2)[X] :=
      (C 2 * (C 4 * X ^ 3 + C 3 * X + C 1) : ℤ[X]).map (algebraMap ℤ (ZLocal 2))
    let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal 2)
    let s : ℕ := 1
    2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0 ∧ 0 < s ∧ 2 * s < f.natDegree ∧
      (∀ i < f.natDegree, i ≠ s →
        Polynomial.newtonSlopeAt f v i < Polynomial.newtonSlopeAt f v s) ∧
      Polynomial.slopeGcd f v s = 2 ∧ Polynomial.newtonSlopeGap f v s = (2 : ℚ) ∧ ¬ Irreducible f ∧
      ¬ ∃ f₁ : (ZLocal 2)[X], f₁ ∣ f ∧
        (f₁.natDegree = (f.natDegree - s) / 2 ∨ f₁.natDegree = f.natDegree - s) := by
  let q₀ : ℤ[X] := C 4 * X ^ 3 + C 3 * X + C 1
  let f₀ : ℤ[X] := C 2 * q₀
  let f : (ZLocal 2)[X] := f₀.map (algebraMap ℤ (ZLocal 2))
  let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal 2)
  have hinj : Function.Injective (algebraMap ℤ (ZLocal 2)) :=
    IsLocalization.injective (ZLocal 2) (intPrimeIdeal 2).primeCompl_le_nonZeroDivisors
  have hf_deg0 : f₀.natDegree = 3 := by dsimp [f₀, q₀]; compute_degree!
  have hf_deg : f.natDegree = 3 := (natDegree_map_eq_of_injective hinj f₀).trans hf_deg0
  have hf₀_exp : f₀ = C 8 * X ^ 3 + C 6 * X + C 2 := by
    dsimp [f₀, q₀]; simp only [map_ofNat, C_1]; ring
  have hc0 : f.coeff 0 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 1 * 1) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X]
  have hc1 : f.coeff 1 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 1 * 3) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X]
  have hc2 : f.coeff 2 = 0 := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X]
  have hc3 : f.coeff 3 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 3 * 1) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X]
  have hlead : f.leadingCoeff = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 3 * 1) := by
    rw [leadingCoeff, hf_deg, hc3]
  have hf0_ne : f.coeff 0 ≠ 0 := by
    rw [hc0]; exact (map_ne_zero_iff _ hinj).mpr (by decide)
  have hv0 : v (f.coeff 0) = (1 : ℤ) :=
    hc0 ▸ dvrIntAddVal_algebraMap_pow_mul 2 1 (u := 1) (by decide)
  have hv1 : v (f.coeff 1) = (1 : ℤ) :=
    hc1 ▸ dvrIntAddVal_algebraMap_pow_mul 2 1 (u := 3) (by decide)
  have hvn : v f.leadingCoeff = (3 : ℤ) :=
    hlead ▸ dvrIntAddVal_algebraMap_pow_mul 2 3 (u := 1) (by decide)
  have hm0 : Polynomial.newtonSlopeAt f v 0 = (2 / 3 : ℚ) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hf_deg]; decide) hvn hv0, hf_deg]; norm_num
  have hm1 : Polynomial.newtonSlopeAt f v 1 = (1 : ℚ) := by
    rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hf_deg]; decide) hvn hv1, hf_deg]; norm_num
  have hm2 : Polynomial.newtonSlopeAt f v 2 = ⊥ := Polynomial.newtonSlopeAt_of_coeff_eq_zero f v hc2
  have hmax : ∀ i < f.natDegree, i ≠ 1 →
      Polynomial.newtonSlopeAt f v i < Polynomial.newtonSlopeAt f v 1 := by
    intro i hi hne
    have hlt : i < 3 := hf_deg ▸ hi
    interval_cases i
    · rw [hm0, hm1, WithBot.coe_lt_coe]; norm_num
    · exact (hne rfl).elim
    · rw [hm2, hm1]; exact WithBot.bot_lt_coe _
  have hgcd : Polynomial.slopeGcd f v 1 = 2 := by
    rw [Polynomial.slopeGcd_eq_of_eq_coe hv1 hvn, hf_deg]; decide
  have hgap : Polynomial.newtonSlopeGap f v 1 = (2 : ℚ) := by
    rw [Polynomial.newtonSlopeGap_eq_coe_int (by rw [hf_deg]; decide)
      (by rw [hf_deg]; decide) hv0 hv1 hvn, hf_deg, WithBot.coe_eq_coe]
    norm_num
  have hnot_irr : ¬ Irreducible f := by
    intro hirr
    have hmul : f = C (algebraMap ℤ (ZLocal 2) 2) * q₀.map (algebraMap ℤ (ZLocal 2)) := by
      dsimp [f, f₀]; rw [Polynomial.map_mul, map_C]
    have hnu1 : ¬ IsUnit (C (algebraMap ℤ (ZLocal 2) 2)) := fun hu ↦
      (algebraMap_p_irreducible 2).not_isUnit (isUnit_C.mp hu)
    have hq_deg : (q₀.map (algebraMap ℤ (ZLocal 2))).natDegree = 3 := by
      rw [natDegree_map_eq_of_injective hinj q₀]; dsimp [q₀]; compute_degree!
    have hnu2 : ¬ IsUnit (q₀.map (algebraMap ℤ (ZLocal 2))) := fun hu ↦ by
      have h0 := natDegree_eq_zero_of_isUnit hu; omega
    rcases hirr.isUnit_or_isUnit hmul with h1 | h2
    · exact hnu1 h1
    · exact hnu2 h2
  have hno_factor : ¬ ∃ f₁ : (ZLocal 2)[X], f₁ ∣ f ∧
      (f₁.natDegree = (f.natDegree - 1) / 2 ∨ f₁.natDegree = f.natDegree - 1) := by
    rintro ⟨f₁, ⟨f₂, hmul⟩, hdeg1⟩
    rw [hf_deg] at hdeg1
    have hmul_q : f.map (zLocalToRat 2) =
        f₁.map (zLocalToRat 2) * f₂.map (zLocalToRat 2) := by rw [hmul, Polynomial.map_mul]
    have hf_rat : f.map (zLocalToRat 2) = C (2 : ℚ) * q₀.map (Int.castRingHom ℚ) := by
      change (f₀.map (algebraMap ℤ (ZLocal 2))).map (zLocalToRat 2) = _
      rw [map_zLocalToRat_eq_map_intCast 2 f₀]
      dsimp [f₀]
      rw [Polynomial.map_mul, map_C]
      rfl
    rw [hf_rat] at hmul_q
    have hu2 : IsUnit (C (2 : ℚ)) := isUnit_C.mpr (IsUnit.mk0 _ (by norm_num))
    obtain ⟨u, hu⟩ := hu2
    have hassoc : Associated (q₀.map (Int.castRingHom ℚ))
        (C (2 : ℚ) * q₀.map (Int.castRingHom ℚ)) := ⟨u, by rw [hu, mul_comm]⟩
    have hirr_prod := hassoc.irreducible erratumTwo_q0_irreducible_rat
    have hinj_q := zLocalToRat_injective 2
    rcases hirr_prod.isUnit_or_isUnit hmul_q with h1 | h2
    · have hd1 : f₁.natDegree = 0 := by
        rw [← natDegree_map_eq_of_injective hinj_q f₁]
        exact natDegree_eq_zero_of_isUnit h1
      omega
    · have hf1_ne : f₁ ≠ 0 := fun h0 ↦ hf0_ne (by simp [hmul, h0])
      have hf2_ne : f₂ ≠ 0 := fun h0 ↦ hf0_ne (by simp [hmul, h0])
      have hd2 : f₂.natDegree = 0 := by
        rw [← natDegree_map_eq_of_injective hinj_q f₂]
        exact natDegree_eq_zero_of_isUnit h2
      have hsum : f.natDegree = f₁.natDegree + f₂.natDegree := by
        rw [hmul, natDegree_mul hf1_ne hf2_ne]
      omega
  exact ⟨by rw [hf_deg]; decide, hf0_ne, by decide, by rw [hf_deg]; decide,
    hmax, hgcd, hgap, hnot_irr, hno_factor⟩

private lemma erratumThree_factors_irreducible_rat :
    Irreducible ((1 + C 2 * X + C 8 * X ^ 2 : ℤ[X]).map (Int.castRingHom ℚ)) ∧
      Irreducible ((1 - C 4 * X + C 16 * X ^ 2 + C 64 * X ^ 3 : ℤ[X]).map
        (Int.castRingHom ℚ)) := by
  let g₀ : ℤ[X] := 1 + C 2 * X + C 8 * X ^ 2
  let h₀ : ℤ[X] := 1 - C 4 * X + C 16 * X ^ 2 + C 64 * X ^ 3
  have hg_prim : g₀.IsPrimitive := isPrimitive_of_coeff_zero_one (by simp [g₀, coeff_X])
  have hh_prim : h₀.IsPrimitive := isPrimitive_of_coeff_zero_one (by simp [h₀, coeff_X])
  have hg_deg : g₀.natDegree = 2 := by dsimp [g₀]; compute_degree!
  have hh_deg : h₀.natDegree = 3 := by dsimp [h₀]; compute_degree!
  have hg_lead3 : ¬ (3 : ℤ) ∣ g₀.leadingCoeff := by
    have hl : g₀.leadingCoeff = 8 := by rw [leadingCoeff, hg_deg]; simp [g₀, coeff_X, coeff_one]
    rw [hl]; decide
  have hh_lead3 : ¬ (3 : ℤ) ∣ h₀.leadingCoeff := by
    have hl : h₀.leadingCoeff = 64 := by rw [leadingCoeff, hh_deg]; simp [h₀, coeff_X, coeff_one]
    rw [hl]; decide
  have hg_no_root3 : ∀ x : ZMod 3, ¬ (g₀.map (Int.castRingHom (ZMod 3))).IsRoot x := by
    intro x
    rw [IsRoot, eval_map, eval₂_add, eval₂_add, eval₂_one, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    fin_cases x <;> decide
  have hh_no_root3 : ∀ x : ZMod 3, ¬ (h₀.map (Int.castRingHom (ZMod 3))).IsRoot x := by
    intro x
    rw [IsRoot, eval_map, eval₂_add, eval₂_add, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    fin_cases x <;> decide
  have hg_irr := irreducible_int_of_zmod_deg_le_three hg_prim (by rw [hg_deg]; decide) hg_lead3
    hg_no_root3
  have hh_irr := irreducible_int_of_zmod_deg_le_three hh_prim (by rw [hh_deg]; decide) hh_lead3
    hh_no_root3
  exact ⟨(IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg_prim).mp hg_irr,
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hh_prim).mp hh_irr⟩

private lemma isRelPrime_of_irreducible_ne_natDegree {g h : ℚ[X]} (hg : Irreducible g)
    (hh : Irreducible h) (hne : g.natDegree ≠ h.natDegree) : IsRelPrime g h := by
  intro p hpg hph
  by_contra hp_nu
  obtain ⟨u, hu⟩ := hpg
  obtain ⟨w, hw⟩ := hph
  have hu_u : IsUnit u := (hg.isUnit_or_isUnit hu).resolve_left hp_nu
  have hw_u : IsUnit w := (hh.isUnit_or_isUnit hw).resolve_left hp_nu
  have hp_ne : p ≠ 0 := fun h0 ↦ hg.ne_zero (by simp [hu, h0])
  have hu_ne : u ≠ 0 := fun h0 ↦ hg.ne_zero (by simp [hu, h0])
  have hw_ne : w ≠ 0 := fun h0 ↦ hh.ne_zero (by simp [hw, h0])
  have hgp : g.natDegree = p.natDegree := by
    rw [hu, natDegree_mul hp_ne hu_ne, natDegree_eq_zero_of_isUnit hu_u, add_zero]
  have hhp : h.natDegree = p.natDegree := by
    rw [hw, natDegree_mul hp_ne hw_ne, natDegree_eq_zero_of_isUnit hw_u, add_zero]
  exact hne (hgp.trans hhp.symm)

/-- On $\mathbb{Z}_{(2)}$, the primitive polynomial
$f = (1 + 2X + 8X^2)(1 - 4X + 16X^2 + 64X^3)$ satisfies $\deg f \ge 2$, $f(0) \neq 0$, strict
slope maximality at $s = 1$, $d = n - 1 = 4$, and slope gap $4$ (so $(n - s)/d = 1$), yet $f$
is reducible and admits no proper non-unit factor whose degree is a multiple of
$n - 1 = 4$. -/
theorem erratumThree_exampleOne_thmOne_counterexample :
    let g₀ : ℤ[X] := 1 + C 2 * X + C 8 * X ^ 2
    let h₀ : ℤ[X] := 1 - C 4 * X + C 16 * X ^ 2 + C 64 * X ^ 3
    let f : (ZLocal 2)[X] := (g₀ * h₀).map (algebraMap ℤ (ZLocal 2))
    let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal 2)
    let s : ℕ := 1
    f.IsPrimitive ∧ 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0 ∧ s < f.natDegree ∧
      (∀ i < f.natDegree, i ≠ s →
        Polynomial.newtonSlopeAt f v i < Polynomial.newtonSlopeAt f v s) ∧
      Polynomial.slopeGcd f v s = f.natDegree - s ∧
      Polynomial.newtonSlopeGap f v s = ((Polynomial.slopeGcd f v s : ℚ) : WithBot ℚ) ∧
      ¬ Irreducible f ∧
      ¬ ∃ f₁ f₂ : (ZLocal 2)[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
        (f.natDegree - s) ∣ f₁.natDegree := by
  let g₀ : ℤ[X] := 1 + C 2 * X + C 8 * X ^ 2
  let h₀ : ℤ[X] := 1 - C 4 * X + C 16 * X ^ 2 + C 64 * X ^ 3
  let f₀ : ℤ[X] := g₀ * h₀
  let f : (ZLocal 2)[X] := f₀.map (algebraMap ℤ (ZLocal 2))
  let v := IsDiscreteValuationRing.dvrIntAddVal (ZLocal 2)
  have hinj : Function.Injective (algebraMap ℤ (ZLocal 2)) :=
    IsLocalization.injective (ZLocal 2) (intPrimeIdeal 2).primeCompl_le_nonZeroDivisors
  have hf₀_exp : f₀ =
      1 - C 2 * X + C 16 * X ^ 2 + C 64 * X ^ 3 + C 256 * X ^ 4 + C 512 * X ^ 5 := by
    dsimp [f₀, g₀, h₀]; simp only [map_ofNat]; ring
  have hf_deg0 : f₀.natDegree = 5 := by rw [hf₀_exp]; compute_degree!
  have hf_deg : f.natDegree = 5 := (natDegree_map_eq_of_injective hinj f₀).trans hf_deg0
  have hf_prim : f.IsPrimitive := isPrimitive_map_zLocal_of_not_dvd_coeff 2 (i := 0) (by
    rw [show f₀.coeff 0 = 1 by rw [hf₀_exp]; simp [coeff_X]]; decide)
  have hc0 : f.coeff 0 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 0 * 1) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X]
  have hc1 : f.coeff 1 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 1 * (-1)) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X, coeff_one]
  have hc2 : f.coeff 2 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 4 * 1) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X, coeff_one]
  have hc3 : f.coeff 3 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 6 * 1) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X, coeff_one]
  have hc4 : f.coeff 4 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 8 * 1) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X, coeff_one]
  have hc5 : f.coeff 5 = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 9 * 1) := by
    rw [coeff_map, hf₀_exp]; simp [coeff_X, coeff_one]
  have hlead : f.leadingCoeff = algebraMap ℤ (ZLocal 2) ((2 : ℤ) ^ 9 * 1) := by
    rw [leadingCoeff, hf_deg, hc5]
  have hf0_ne : f.coeff 0 ≠ 0 := by rw [hc0]; exact (map_ne_zero_iff _ hinj).mpr (by decide)
  have hv0 : v (f.coeff 0) = (0 : ℤ) :=
    hc0 ▸ dvrIntAddVal_algebraMap_pow_mul 2 0 (u := 1) (by decide)
  have hv1 : v (f.coeff 1) = (1 : ℤ) :=
    hc1 ▸ dvrIntAddVal_algebraMap_pow_mul 2 1 (u := -1) (by decide)
  have hv2 : v (f.coeff 2) = (4 : ℤ) :=
    hc2 ▸ dvrIntAddVal_algebraMap_pow_mul 2 4 (u := 1) (by decide)
  have hv3 : v (f.coeff 3) = (6 : ℤ) :=
    hc3 ▸ dvrIntAddVal_algebraMap_pow_mul 2 6 (u := 1) (by decide)
  have hv4 : v (f.coeff 4) = (8 : ℤ) :=
    hc4 ▸ dvrIntAddVal_algebraMap_pow_mul 2 8 (u := 1) (by decide)
  have hvn : v f.leadingCoeff = (9 : ℤ) :=
    hlead ▸ dvrIntAddVal_algebraMap_pow_mul 2 9 (u := 1) (by decide)
  have hmax : ∀ i < f.natDegree, i ≠ 1 →
      Polynomial.newtonSlopeAt f v i < Polynomial.newtonSlopeAt f v 1 := by
    have hm1 : Polynomial.newtonSlopeAt f v 1 = (2 : ℚ) := by
      rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hf_deg]; decide) hvn hv1, hf_deg]; norm_num
    intro i hi hne
    have hlt : i < 5 := hf_deg ▸ hi
    interval_cases i
    · rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hf_deg]; decide) hvn hv0, hf_deg, hm1,
        WithBot.coe_lt_coe]; norm_num
    · exact (hne rfl).elim
    · rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hf_deg]; decide) hvn hv2, hf_deg, hm1,
        WithBot.coe_lt_coe]; norm_num
    · rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hf_deg]; decide) hvn hv3, hf_deg, hm1,
        WithBot.coe_lt_coe]; norm_num
    · rw [Polynomial.newtonSlopeAt_of_eq_coe (by rw [hf_deg]; decide) hvn hv4, hf_deg, hm1,
        WithBot.coe_lt_coe]; norm_num
  have hgcd : Polynomial.slopeGcd f v 1 = f.natDegree - 1 := by
    rw [Polynomial.slopeGcd_eq_of_eq_coe hv1 hvn, hf_deg]; decide
  have hgap : Polynomial.newtonSlopeGap f v 1 = ((Polynomial.slopeGcd f v 1 : ℚ) : WithBot ℚ) := by
    rw [Polynomial.newtonSlopeGap_eq_coe_int (by rw [hf_deg]; decide) (by rw [hf_deg]; decide)
      hv0 hv1 hvn, hgcd, hf_deg, WithBot.coe_eq_coe]
    norm_num
  have hnot_irr : ¬ Irreducible f := by
    intro hirr
    have hg_deg_loc : (g₀.map (algebraMap ℤ (ZLocal 2))).natDegree = 2 := by
      rw [natDegree_map_eq_of_injective hinj g₀]; dsimp [g₀]; compute_degree!
    have hh_deg_loc : (h₀.map (algebraMap ℤ (ZLocal 2))).natDegree = 3 := by
      rw [natDegree_map_eq_of_injective hinj h₀]; dsimp [h₀]; compute_degree!
    rcases hirr.isUnit_or_isUnit (Polynomial.map_mul (algebraMap ℤ (ZLocal 2))) with h1 | h2
    · have := natDegree_eq_zero_of_isUnit h1; omega
    · have := natDegree_eq_zero_of_isUnit h2; omega
  have hno_factor : ¬ ∃ f₁ f₂ : (ZLocal 2)[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
      (f.natDegree - 1) ∣ f₁.natDegree := by
    rintro ⟨f₁, f₂, hmul, hnu1, hnu2, hdvd⟩
    rw [hf_deg] at hdvd
    have hf1_ne : f₁ ≠ 0 := fun h0 ↦ hf0_ne (by simp [hmul, h0])
    have hf2_ne : f₂ ≠ 0 := fun h0 ↦ hf0_ne (by simp [hmul, h0])
    have hdeg_sum : f.natDegree = f₁.natDegree + f₂.natDegree := by
      rw [hmul, natDegree_mul hf1_ne hf2_ne]
    have hdeg1_pos : 1 ≤ f₁.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have hC := eq_C_of_natDegree_eq_zero h0
      exact hnu1 (hC ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim) _
        ⟨f₂, by conv_lhs => rw [hmul, hC]⟩))
    have hdeg2_pos : 1 ≤ f₂.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have hC := eq_C_of_natDegree_eq_zero h0
      exact hnu2 (hC ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim) _
        ⟨f₁, by conv_lhs => rw [hmul, mul_comm, hC]⟩))
    have hinj_q := zLocalToRat_injective 2
    let g_q := g₀.map (Int.castRingHom ℚ)
    let h_q := h₀.map (Int.castRingHom ℚ)
    let f1_q := f₁.map (zLocalToRat 2)
    let f2_q := f₂.map (zLocalToRat 2)
    have hf1_deg_q : f1_q.natDegree = f₁.natDegree := natDegree_map_eq_of_injective hinj_q f₁
    have hf2_deg_q : f2_q.natDegree = f₂.natDegree := natDegree_map_eq_of_injective hinj_q f₂
    have hg_deg_q : g_q.natDegree = 2 := by
      rw [natDegree_map_eq_of_injective Int.cast_injective g₀]; dsimp [g₀]; compute_degree!
    have hh_deg_q : h_q.natDegree = 3 := by
      rw [natDegree_map_eq_of_injective Int.cast_injective h₀]; dsimp [h₀]; compute_degree!
    have hmul_q : g_q * h_q = f1_q * f2_q := by
      have hL : (f₀.map (algebraMap ℤ (ZLocal 2))).map (zLocalToRat 2) = g_q * h_q := by
        rw [map_zLocalToRat_eq_map_intCast 2 f₀]
        simp [f₀, g_q, h_q, Polynomial.map_mul]
      have hR : (f₀.map (algebraMap ℤ (ZLocal 2))).map (zLocalToRat 2) = f1_q * f2_q := by
        change f.map (zLocalToRat 2) = f1_q * f2_q
        rw [hmul, Polynomial.map_mul]
      exact hL.symm.trans hR
    have hf1_q_ne : f1_q ≠ 0 := fun h0 ↦ hf1_ne ((Polynomial.map_eq_zero_iff hinj_q).mp h0)
    have hf2_q_ne : f2_q ≠ 0 := fun h0 ↦ hf2_ne ((Polynomial.map_eq_zero_iff hinj_q).mp h0)
    obtain ⟨hg_rat_irr, hh_rat_irr⟩ := erratumThree_factors_irreducible_rat
    have hcop_gh : IsRelPrime g_q h_q :=
      isRelPrime_of_irreducible_ne_natDegree hg_rat_irr hh_rat_irr
        (by rw [hg_deg_q, hh_deg_q]; decide)
    have hg_dvd : g_q ∣ f1_q * f2_q := ⟨h_q, hmul_q.symm⟩
    have hh_dvd : h_q ∣ f1_q * f2_q := ⟨g_q, by rw [← hmul_q, mul_comm]⟩
    rcases hg_rat_irr.prime.dvd_or_dvd hg_dvd with hg1 | hg2 <;>
      rcases hh_rat_irr.prime.dvd_or_dvd hh_dvd with hh1 | hh2
    · have hboth : g_q * h_q ∣ f1_q := hcop_gh.mul_dvd hg1 hh1
      have hle := natDegree_le_of_dvd hboth hf1_q_ne
      have hgh_deg : (g_q * h_q).natDegree = 5 := by
        rw [natDegree_mul hg_rat_irr.ne_zero hh_rat_irr.ne_zero, hg_deg_q, hh_deg_q]
      omega
    · have hle1 : 2 ≤ f1_q.natDegree := hg_deg_q ▸ natDegree_le_of_dvd hg1 hf1_q_ne
      have hle2 : 3 ≤ f2_q.natDegree := hh_deg_q ▸ natDegree_le_of_dvd hh2 hf2_q_ne
      have hf1_eq2 : f₁.natDegree = 2 := by omega
      rw [hf1_eq2] at hdvd; omega
    · have hle1 : 3 ≤ f1_q.natDegree := hh_deg_q ▸ natDegree_le_of_dvd hh1 hf1_q_ne
      have hle2 : 2 ≤ f2_q.natDegree := hg_deg_q ▸ natDegree_le_of_dvd hg2 hf2_q_ne
      have hf1_eq3 : f₁.natDegree = 3 := by omega
      rw [hf1_eq3] at hdvd; omega
    · have hboth : g_q * h_q ∣ f2_q := hcop_gh.mul_dvd hg2 hh2
      have hle := natDegree_le_of_dvd hboth hf2_q_ne
      have hgh_deg : (g_q * h_q).natDegree = 5 := by
        rw [natDegree_mul hg_rat_irr.ne_zero hh_rat_irr.ne_zero, hg_deg_q, hh_deg_q]
      omega
  exact ⟨hf_prim, by rw [hf_deg]; decide, hf0_ne, by rw [hf_deg]; decide,
    hmax, hgcd, hgap, hnot_irr, hno_factor⟩

end Errata

end Papers.arxiv_2308_03046
