module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.SubCondLoop1

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Uniformity Testing Algorithm (`SubCondUni`) and Theorem 1.1

Formalization of Algorithm 1 (`\label{algo:subconduni}`, Section 2, `main.tex:436-532`) and
Theorem 1.1 (`\label{thm:subcube-alg-intro}`, `main.tex:143-145`, proved in Appendix A,
`main.tex:1578-1624`) of Xi Chen and Cassandra Marcussen, *"Uniformity Testing over Hypergrids
with Subcube Conditioning"* (`arXiv:2302.09013v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Algorithm construction** (`subCondUniAlg`): recursive subcube-conditioning uniformity tester
  over `Hypergrid m` built via structural recursion on an upper bound `N ≥ Fintype.card ι`:
  1. When Equation `(\ref{equation11})` (`exp(-σ n / 10) ≤ ε / 8`) fails, delegates to the
     unconditional base tester `baseUniformityAlg` (`BaseTester.lean`).
  2. Otherwise runs Loop 1 (`subCondLoop1`, `SubCondLoop1.lean`) followed by Loop 2 over dyadic
     TV scales using majority-amplified recursive calls on restrictions with
     `0 < |stars ρ| ≤ ⌊2 σ n⌋₊`.
- **Correctness and query complexity** (`subCondUniAlg_performance`, `thm_subcube_alg_intro`):
  proves worst-case query complexity `O(m^21 * √n / ε^2 * (log(n m / ε) + 1)^25)`, completeness
  `≥ 2 / 3` on `uniformPMF (Hypergrid m)`, and soundness `≥ 2 / 3` on every `ε`-far distribution
  `p` over `Hypergrid m`.

## Main declarations

- `Papers.arxiv_2302_09013.subCondUniAlg`
- `Papers.arxiv_2302_09013.subCondUniAlg_performance`
- `Papers.arxiv_2302_09013.thm_subcube_alg_intro`

## Source correspondence

- Theorem 1.1 (`\label{thm:subcube-alg-intro}`, `main.tex:143-145`, Appendix A
  `main.tex:1578-1624`): `subCondUniAlg_performance`, `thm_subcube_alg_intro`.
- Section 2, Algorithm 1 (`\label{algo:subconduni}`, `main.tex:442-532`, Equations
  `\ref{eq:defc0}`–`\ref{equation16}`): `subCondUniAlg`.

## Formalization Notes

In Appendix A (`main.tex:1614`), the intermediate display for the Loop 1 sum writes
`O~(m^21 √n / ε)` instead of `O~(m^21 √n / ε^2)`, while Equation `(\ref{equation16})`
(`main.tex:1606`) and Theorem `\ref{thm:subcube-alg-intro}` (`main.tex:144`) state the correct
`1 / ε^2` dependence; our proof verifies the full `m^21 √n / ε^2 * polylog(n m / ε)` bound
unconditionally using the rescaled threshold `δ' = 2^{-(j+1)} √(n / |stars ρ|)` and the guard
`n ≤ 2^(2(j+1)) * |stars ρ|` (which holds automatically whenever
`‖μ(p_{|ρ})‖₂ / (m √n) ≥ 2^{-(j+1)}`).
-/

public section

namespace Papers.arxiv_2302_09013

universe u

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Loop 2 combinator and Algorithm 1 (`subCondUniAlg`) construction -/

section AlgorithmDef

private lemma card_stars_le_of_le_floor {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : Fintype.card ι ≤ N + 1) {ε : ℝ} {k : ℕ}
    (hk : k ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊) : k ≤ N := by
  by_cases hn0 : Fintype.card ι = 0
  · rw [hn0, Nat.cast_zero, mul_zero, Nat.floor_zero] at hk; omega
  · have hσq := subCondSigma_le_quarter ε
    have hn_pos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hn0
    have hlt : (k : ℝ) < (Fintype.card ι : ℝ) := by
      have hfl : (⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ : ℝ) ≤
          2 * subCondSigma ε * (Fintype.card ι : ℝ) :=
        Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (subCondSigma_nonneg ε))
          (Nat.cast_nonneg _))
      have hkr : (k : ℝ) ≤ (⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast hk
      have hnr : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn_pos
      nlinarith
    have hk_lt : k < Fintype.card ι := by exact_mod_cast hlt
    omega

private noncomputable def subCondLoop2Branch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (ε : ℝ)
    (recAlg : ∀ (S : Finset ι),
      0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ →
      ℝ → SubcubeAlg (fun i : S ↦ m i.1))
    (j : Fin (subCondJ2 ε)) (ρ : Restriction m) : SubcubeAlg m :=
  if hguard : 0 < (stars ρ).card ∧
      (stars ρ).card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ then
    SubcubeAlg.majorityVote (subCondR2 ε)
      (SubcubeAlg.restrictTo ρ (recAlg (stars ρ) hguard ((2 : ℝ)⁻¹ ^ (j.1 + 1))))
  else SubcubeAlg.ret true

private noncomputable def subCondLoop2Single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (ε : ℝ)
    (recAlg : ∀ (S : Finset ι),
      0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ →
      ℝ → SubcubeAlg (fun i : S ↦ m i.1))
    (j : Fin (subCondJ2 ε)) : SubcubeAlg m :=
  SubcubeAlg.sampleRandRestriction (subCondSigma ε) (subCondSigma_nonneg ε)
    (subCondSigma_le_one ε) (subCondLoop2Branch m ε recAlg j)

private noncomputable def subCondLoop2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (ε : ℝ)
    (recAlg : ∀ (S : Finset ι),
      0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ →
      ℝ → SubcubeAlg (fun i : S ↦ m i.1)) : SubcubeAlg m :=
  SubcubeAlg.allFin (subCondJ2 ε) fun j ↦
    SubcubeAlg.allFin (subCondS2 ε j.1) fun _ ↦ subCondLoop2Single m ε recAlg j

/-- Fuel-indexed recursive core of Algorithm 1, using structural
recursion on `N ≥ Fintype.card ι`. -/
private noncomputable def subCondUniAlgFuel : (N : ℕ) →
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (m : ι → ℕ) [∀ i, NeZero (m i)] (_hm : ValidSideLengths m),
      Fintype.card ι ≤ N → ℝ → SubcubeAlg m
  | 0, _, _, _, _, _, _, _, hN, _ =>
    absurd (Fintype.card_pos.trans_le hN) (Nat.lt_irrefl 0)
  | N + 1, ι, _, _, _, m, _, hm, hN, ε =>
    let ε₀ := min (max ε 0) (1 / 2)
    let σ := subCondSigma ε
    if Real.exp (-σ * (Fintype.card ι : ℝ) / 10) ≤ ε₀ / 8 then
      let recAlg : ∀ (S : Finset ι),
          0 < S.card ∧ S.card ≤ ⌊2 * σ * (Fintype.card ι : ℝ)⌋₊ →
          ℝ → SubcubeAlg (fun i : S ↦ m i.1) := fun S hguard δ ↦
        have _ : Nonempty S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
        have hcard_le : Fintype.card S ≤ N := by
          rw [Fintype.card_coe]; exact card_stars_le_of_le_floor hN hguard.2
        subCondUniAlgFuel N (fun i : S ↦ m i.1) (hm.sub S) hcard_le δ
      (subCondLoop1 m ε).andThen (subCondLoop2 m ε recAlg)
    else
      baseUniformityAlg m hm ε₀

/-- Main uniformity testing algorithm `SubCondUni` (`\label{algo:subconduni}`, Section 2,
`main.tex:442-482`) over `Hypergrid m` with subcube conditional query access. -/
noncomputable def subCondUniAlg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ValidSideLengths m) (ε : ℝ) : SubcubeAlg m :=
  subCondUniAlgFuel (Fintype.card ι) m hm le_rfl ε

end AlgorithmDef

/-! ### 2. Modular Loop 2 analysis (query cost, completeness, soundness) -/

section Loop2Analysis

private lemma subCondLoop2_queryCost_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (heq11 : Real.exp (-subCondSigma ε * (Fintype.card ι : ℝ) / 10) ≤ ε / 8)
    (recAlg : ∀ (S : Finset ι),
      0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ →
      ℝ → SubcubeAlg (fun i : S ↦ m i.1))
    (hrec_cost : ∀ (S : Finset ι)
      (hguard : 0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊)
      {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ((recAlg S hguard δ).queryCost : ℝ) ≤
        (2 : ℝ) ^ 280 * (maxSide (fun i : S ↦ m i.1) : ℝ) ^ 21 * √(Fintype.card S : ℝ) / δ ^ 2 *
          (Real.log ((Fintype.card S : ℝ) * (maxSide (fun i : S ↦ m i.1) : ℝ) / δ) + 1) ^ 25) :
    ((subCondLoop2 m ε recAlg).queryCost : ℝ) ≤
      (2 : ℝ) ^ 279 * (maxSide m : ℝ) ^ 21 * √(Fintype.card ι : ℝ) / ε ^ 2 *
        (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / ε) + 1) ^ 25 := by
  let n := Fintype.card ι
  let m_max := maxSide m
  let σ := subCondSigma ε
  let r₂ := subCondR2 ε
  let J₂ := subCondJ2 ε
  let L16 := Real.log (16 / ε)
  let L := Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm2 : 2 ≤ m_max := two_le_maxSide m
  have hm_r : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm2
  have hσ_eq := subCondSigma_eq_of_pos_le_half hε0 hε1
  obtain ⟨hσ0, hσ50, _⟩ := subCondSigma_bounds hε0 hε1
  have hL_ge2 : 2 ≤ L := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) * (m_max : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [half_le_log_two]
    have := hlog4.trans (Real.log_le_log (by norm_num) h4)
    dsimp [L]; linarith
  obtain ⟨hL16_ge3, hJ2_ge2, hpowJ2_20, hJ2_ub, hs2_ub, _, hr2_ub, _⟩ :=
    subCond_loop2_param_bounds hε0 hε1
  change (2 : ℝ) ^ J₂ < 20 / ε at hpowJ2_20
  have hσn_ge20 : 20 ≤ σ * (n : ℝ) := by
    have h1 : Real.exp (-σ * (n : ℝ) / 10) ≤ 1 / 16 := heq11.trans (by linarith)
    have h2 : (16 : ℝ) ≤ Real.exp (σ * (n : ℝ) / 10) := by
      rw [show -σ * (n : ℝ) / 10 = -(σ * (n : ℝ) / 10) by ring, Real.exp_neg, ← one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by norm_num), one_mul, one_mul] at h1
      exact h1
    have hexp2 : Real.exp 2 < 16 := by
      have h := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hlt := Real.log_lt_log (Real.exp_pos 2) (hexp2.trans_le h2)
    rw [Real.log_exp, Real.log_exp] at hlt; linarith
  have hsqrt_2σ : √(2 * σ) = √2 / ((2 ^ 25 : ℝ) * L16 ^ 2) := by
    dsimp [σ]
    rw [Real.sqrt_mul (by norm_num), hσ_eq, Real.sqrt_inv, Real.sqrt_mul (by positivity)]
    have h50 : √(2 ^ 50 : ℝ) = (2 ^ 25 : ℝ) := by
      rw [show (2 ^ 50 : ℝ) = ((2 ^ 25 : ℝ)) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have h4 : √(L16 ^ 4) = L16 ^ 2 := by
      rw [show L16 ^ 4 = (L16 ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg L16)]
    rw [h50, h4, div_eq_mul_inv]
  have hC280_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 280 := one_le_pow₀ (by norm_num)
  have hC280_pos : (0 : ℝ) < (2 : ℝ) ^ 280 := by positivity
  have hhalfC : (1 / 2 : ℝ) * (2 : ℝ) ^ 280 = (2 : ℝ) ^ 279 := by
    rw [show (280 : ℕ) = 279 + 1 by rfl, pow_succ]
    generalize (2 : ℝ) ^ 279 = x; ring
  generalize (2 : ℝ) ^ 280 = C280 at hrec_cost hC280_ge1 hC280_pos hhalfC
  have htrial_cost (j : Fin J₂) :
      ((subCondLoop2Single m ε recAlg j).queryCost : ℝ) ≤
        2 * (2 * (r₂ : ℝ) + 1) * C280 * (m_max : ℝ) ^ 21 *
          √(2 * σ * (n : ℝ)) * (2 : ℝ) ^ (2 * (j.1 + 1)) * L ^ 25 := by
    have hbranch (ρ : Restriction m) :
        ((subCondLoop2Branch m ε recAlg j ρ).queryCost : ℝ) ≤
          (2 * (r₂ : ℝ) + 1) * C280 * (m_max : ℝ) ^ 21 *
            √(2 * σ * (n : ℝ)) * (2 : ℝ) ^ (2 * (j.1 + 1)) * L ^ 25 := by
      dsimp [subCondLoop2Branch]; split_ifs with hguard
      · have _ : Nonempty (stars ρ) :=
          Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
        have hεj_pos : 0 < (2 : ℝ)⁻¹ ^ (j.1 + 1) := by positivity
        have hεj_half : (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ 1 / 2 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by omega : 1 ≤ j.1 + 1)).trans_eq (by norm_num)
        have hih := hrec_cost (stars ρ) hguard hεj_pos hεj_half
        let subA := recAlg (stars ρ) hguard ((2 : ℝ)⁻¹ ^ (j.1 + 1))
        have hmaj_r : ((SubcubeAlg.majorityVote r₂ (SubcubeAlg.restrictTo ρ subA)).queryCost : ℝ) ≤
            (2 * (r₂ : ℝ) + 1) * (subA.queryCost : ℝ) := by
          have h1 :=
            (SubcubeAlg.queryCost_majorityVote_le r₂ (SubcubeAlg.restrictTo ρ subA)).trans_eq
              (by rw [SubcubeAlg.queryCost_restrictTo])
          exact_mod_cast h1
        have hk_le_2σn : (Fintype.card (stars ρ) : ℝ) ≤ 2 * σ * (n : ℝ) := by
          rw [Fintype.card_coe]
          exact (Nat.cast_le.mpr hguard.2).trans (Nat.floor_le (by positivity))
        have hm_sub : (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ≤ (m_max : ℝ) := by
          exact_mod_cast maxSide_sub_le m (stars ρ)
        have hlog_sub : Real.log ((Fintype.card (stars ρ) : ℝ) *
            (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) / (2 : ℝ)⁻¹ ^ (j.1 + 1)) + 1 ≤ L := by
          have hpow_le : (2 : ℝ) ^ (j.1 + 1) ≤ 20 / ε := by
            have h1 : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ J₂ := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) j.2
            linarith
          have harg : (Fintype.card (stars ρ) : ℝ) *
              (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) / (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤
              (n : ℝ) * (m_max : ℝ) / ε := by
            rw [inv_pow, div_inv_eq_mul]
            calc (Fintype.card (stars ρ) : ℝ) * (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) *
                    (2 : ℝ) ^ (j.1 + 1)
                ≤ (2 * σ * (n : ℝ)) * (m_max : ℝ) * (20 / ε) :=
                  mul_le_mul (mul_le_mul hk_le_2σn hm_sub (Nat.cast_nonneg _) (by positivity))
                    hpow_le (by positivity) (by positivity)
              _ = (40 * σ) * ((n : ℝ) * (m_max : ℝ) / ε) := by ring
              _ ≤ 1 * ((n : ℝ) * (m_max : ℝ) / ε) :=
                  mul_le_mul_of_nonneg_right (by linarith [hσ50]) (by positivity)
              _ = (n : ℝ) * (m_max : ℝ) / ε := one_mul _
          have hpos : 0 < (Fintype.card (stars ρ) : ℝ) *
              (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) / (2 : ℝ)⁻¹ ^ (j.1 + 1) := by
            have hk1 : (0 : ℝ) < (Fintype.card (stars ρ) : ℝ) := by
              rw [Fintype.card_coe]; exact_mod_cast hguard.1
            have hm1 : (0 : ℝ) < (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) := by
              exact_mod_cast lt_of_lt_of_le (by norm_num) (two_le_maxSide _)
            positivity
          dsimp [L]; linarith [Real.log_le_log hpos harg]
        have hlog_sub_nn : 0 ≤ Real.log ((Fintype.card (stars ρ) : ℝ) *
            (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) / (2 : ℝ)⁻¹ ^ (j.1 + 1)) + 1 := by
          apply add_nonneg (Real.log_nonneg _) zero_le_one
          rw [inv_pow, div_inv_eq_mul]
          have hk1 : (1 : ℝ) ≤ (Fintype.card (stars ρ) : ℝ) := by
            rw [Fintype.card_coe]; exact_mod_cast hguard.1
          have hm1 : (1 : ℝ) ≤ (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) := by
            have h2 : (2 : ℝ) ≤ (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) := by
              exact_mod_cast two_le_maxSide _
            linarith
          have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j.1 + 1) := one_le_pow₀ (by norm_num)
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 hm1) hp1
        have hdiv_pow : ((2 : ℝ)⁻¹ ^ (j.1 + 1)) ^ 2 = ((2 : ℝ) ^ (2 * (j.1 + 1)))⁻¹ := by
          rw [← pow_mul, mul_comm (j.1 + 1) 2, inv_pow]
        have hih_le : (subA.queryCost : ℝ) ≤
            C280 * (m_max : ℝ) ^ 21 * √(2 * σ * (n : ℝ)) *
              (2 : ℝ) ^ (2 * (j.1 + 1)) * L ^ 25 := by
          refine hih.trans ?_
          rw [hdiv_pow, div_inv_eq_mul]
          have hm21 : (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ^ 21 ≤ (m_max : ℝ) ^ 21 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hm_sub 21
          have hsq : √(Fintype.card (stars ρ) : ℝ) ≤ √(2 * σ * (n : ℝ)) :=
            Real.sqrt_le_sqrt hk_le_2σn
          have hL25 := pow_le_pow_left₀ hlog_sub_nn hlog_sub 25
          have h12 : C280 * (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ^ 21 *
              √(Fintype.card (stars ρ) : ℝ) ≤
              C280 * (m_max : ℝ) ^ 21 * √(2 * σ * (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm21 hC280_pos.le) hsq
              (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right h12 (by positivity)) hL25
            (by positivity) (by positivity)
        exact hmaj_r.trans ((mul_le_mul_of_nonneg_left hih_le (by positivity)).trans_eq (by ring))
      · simp only [SubcubeAlg.queryCost_ret, Nat.cast_zero]; positivity
    have hnat := SubcubeAlg.queryCost_sampleRandRestriction_le σ (subCondSigma_nonneg ε)
      (subCondSigma_le_one ε) (subCondLoop2Branch m ε recAlg j)
    obtain ⟨ρ₀, _, hρ₀⟩ := Finset.exists_mem_eq_sup (univ : Finset (Restriction m))
      ⟨allStarsRestriction, mem_univ _⟩ (fun ρ ↦ (subCondLoop2Branch m ε recAlg j ρ).queryCost)
    have hcast : ((subCondLoop2Single m ε recAlg j).queryCost : ℝ) ≤
        1 + ((subCondLoop2Branch m ε recAlg j ρ₀).queryCost : ℝ) := by
      have h1 : (subCondLoop2Single m ε recAlg j).queryCost ≤
          1 + (subCondLoop2Branch m ε recAlg j ρ₀).queryCost := by
        dsimp [subCondLoop2Single]; simpa [hρ₀] using hnat
      exact_mod_cast h1
    have h1_le : 1 ≤ (2 * (r₂ : ℝ) + 1) * C280 * (m_max : ℝ) ^ 21 *
        √(2 * σ * (n : ℝ)) * (2 : ℝ) ^ (2 * (j.1 + 1)) * L ^ 25 := by
      have h1 : (1 : ℝ) ≤ 2 * (r₂ : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ (r₂ : ℝ) from Nat.cast_nonneg r₂]
      have h2 : (1 : ℝ) ≤ √(2 * σ * (n : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have h3 : (1 : ℝ) ≤ (m_max : ℝ) ^ 21 := one_le_pow₀ (by linarith)
      have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j.1 + 1)) := one_le_pow₀ (by norm_num)
      have h5 : (1 : ℝ) ≤ L ^ 25 := one_le_pow₀ (by linarith)
      have ha := one_le_mul_of_one_le_of_one_le h1 hC280_ge1
      have hb := one_le_mul_of_one_le_of_one_le ha h3
      have hc := one_le_mul_of_one_le_of_one_le hb h2
      have hd := one_le_mul_of_one_le_of_one_le hc h4
      exact one_le_mul_of_one_le_of_one_le hd h5
    linarith [hbranch ρ₀]
  have htotal_nat : (subCondLoop2 m ε recAlg).queryCost ≤
      ∑ j : Fin J₂, subCondS2 ε j.1 * (subCondLoop2Single m ε recAlg j).queryCost := by
    dsimp [subCondLoop2]
    refine (SubcubeAlg.queryCost_allFin_le J₂ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (SubcubeAlg.queryCost_allFin_le _ _).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have htotal_r : ((subCondLoop2 m ε recAlg).queryCost : ℝ) ≤
      ∑ j : Fin J₂, (subCondS2 ε j.1 : ℝ) * ((subCondLoop2Single m ε recAlg j).queryCost : ℝ) := by
    exact_mod_cast htotal_nat
  have hsum_pow : ∑ j : Fin J₂, (2 : ℝ) ^ (j.1 + 1) ≤ 40 / ε := by
    calc ∑ j : Fin J₂, (2 : ℝ) ^ (j.1 + 1)
        = ∑ j ∈ Finset.range J₂, (2 : ℝ) ^ (j + 1) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ (k + 1)) J₂
      _ ≤ 2 * (2 : ℝ) ^ J₂ := (sum_pow_two_succ_lt J₂).le
      _ ≤ 40 / ε := by linarith [show 40 / ε = 2 * (20 / ε) by ring]
  have hcoef_half : (256 * (J₂ : ℝ) * (2 * (r₂ : ℝ) + 1) * √(2 * σ) * 40) ≤ 1 / 2 := by
    have hsq2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc 256 * (J₂ : ℝ) * (2 * (r₂ : ℝ) + 1) * √(2 * σ) * 40
        ≤ 256 * (4 * L16) * (128 * L16) * (√2 / ((2 ^ 25 : ℝ) * L16 ^ 2)) * 40 := by
          rw [← hsqrt_2σ]
          have h1 := mul_le_mul hJ2_ub hr2_ub (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 256)
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (2 * σ))
          have h4 := mul_le_mul_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 40)
          linarith
      _ = (5242880 * √2 / (2 ^ 25 : ℝ)) * (L16 ^ 2 / L16 ^ 2) := by ring
      _ = 5242880 * √2 / (2 ^ 25 : ℝ) := by
          rw [div_self (by positivity : L16 ^ 2 ≠ 0), mul_one]
      _ ≤ 5242880 * 2 / (2 ^ 25 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by norm_num))
            (by positivity)
      _ ≤ 1 / 2 := by norm_num
  calc ((subCondLoop2 m ε recAlg).queryCost : ℝ)
      ≤ ∑ j : Fin J₂, (128 * (J₂ : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1))) *
          (2 * (2 * (r₂ : ℝ) + 1) * C280 * (m_max : ℝ) ^ 21 *
            √(2 * σ * (n : ℝ)) * (2 : ℝ) ^ (2 * (j.1 + 1)) * L ^ 25) :=
        htotal_r.trans (Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hs2_ub j) (htrial_cost j) (Nat.cast_nonneg _) (by positivity))
    _ = (256 * (J₂ : ℝ) * (2 * (r₂ : ℝ) + 1) * √(2 * σ)) *
          (C280 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε * L ^ 25) *
          ∑ j : Fin J₂, (2 : ℝ) ^ (j.1 + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * σ),
          show (2 : ℝ) ^ (2 * (j.1 + 1)) = (2 : ℝ) ^ (j.1 + 1) * (2 : ℝ) ^ (j.1 + 1) by
            rw [← pow_add, two_mul]]
        field_simp [hε0.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j.1 + 1))]; ring
    _ ≤ (256 * (J₂ : ℝ) * (2 * (r₂ : ℝ) + 1) * √(2 * σ)) *
          (C280 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε * L ^ 25) * (40 / ε) :=
        mul_le_mul_of_nonneg_left hsum_pow (by positivity)
    _ = (256 * (J₂ : ℝ) * (2 * (r₂ : ℝ) + 1) * √(2 * σ) * 40) *
          (C280 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25) := by ring
    _ ≤ (1 / 2 : ℝ) * (C280 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25) :=
        mul_le_mul_of_nonneg_right hcoef_half (by positivity)
    _ = ((1 / 2 : ℝ) * C280) * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by ring
    _ = (2 : ℝ) ^ 279 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by rw [hhalfC]

private lemma subCondLoop2_rejectProb_uniform_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (recAlg : ∀ (S : Finset ι),
      0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ →
      ℝ → SubcubeAlg (fun i : S ↦ m i.1))
    (hrec_acc : ∀ (S : Finset ι)
      (hguard : 0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊)
      {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      (2 / 3 : ℝ) ≤ (recAlg S hguard δ).acceptProb (uniformPMF (Hypergrid fun i : S ↦ m i.1))) :
    (subCondLoop2 m ε recAlg).rejectProb (uniformPMF (Hypergrid m)) ≤ 1 / 6 := by
  let J₂ := subCondJ2 ε
  let S₂ := ∑ j : Fin J₂, subCondS2 ε j.1
  let r₂ := subCondR2 ε
  let u := uniformPMF (Hypergrid m)
  obtain ⟨_, _, _, _, _, _, _, hexp_r2⟩ := subCond_loop2_param_bounds hε0 hε1
  have hsingle_rej (j : Fin J₂) :
      (subCondLoop2Single m ε recAlg j).rejectProb u ≤ Real.exp (-(2 * (r₂ : ℝ) + 1) / 18) := by
    dsimp [subCondLoop2Single]; rw [rejectProb_sampleRandRestriction]
    refine expectPMF_le_of_le _ fun ρ ↦ ?_
    dsimp [subCondLoop2Branch]; split_ifs with hguard
    · have hεj_pos : 0 < (2 : ℝ)⁻¹ ^ (j.1 + 1) := by positivity
      have hεj_half : (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega : 1 ≤ j.1 + 1)).trans_eq (by norm_num)
      let A := SubcubeAlg.restrictTo ρ (recAlg (stars ρ) hguard ((2 : ℝ)⁻¹ ^ (j.1 + 1)))
      have hsub_acc : (2 / 3 : ℝ) ≤ A.acceptProb u := by
        dsimp [A]
        rw [SubcubeAlg.acceptProb_def, SubcubeAlg.eval_restrictTo, condPMF_uniform,
          ← SubcubeAlg.acceptProb_def]
        exact hrec_acc (stars ρ) hguard hεj_pos hεj_half
      have hmaj := SubcubeAlg.acceptProb_majorityVote_ge r₂ A u hsub_acc
      have hsum := (SubcubeAlg.majorityVote r₂ A).acceptProb_add_rejectProb u
      change (SubcubeAlg.majorityVote r₂ A).rejectProb u ≤ _
      linarith
    · simp only [SubcubeAlg.rejectProb_def, SubcubeAlg.eval_ret, PMF.toProbDist_apply,
        PMF.pure_apply, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  dsimp [subCondLoop2]
  calc (SubcubeAlg.allFin J₂ fun j ↦ SubcubeAlg.allFin (subCondS2 ε j.1)
          fun _ ↦ subCondLoop2Single m ε recAlg j).rejectProb u
      ≤ ∑ j : Fin J₂, (SubcubeAlg.allFin (subCondS2 ε j.1)
          fun _ ↦ subCondLoop2Single m ε recAlg j).rejectProb u :=
        SubcubeAlg.rejectProb_allFin_le u J₂ _
    _ ≤ ∑ j : Fin J₂, ∑ _t : Fin (subCondS2 ε j.1), Real.exp (-(2 * (r₂ : ℝ) + 1) / 18) :=
        Finset.sum_le_sum fun j _ ↦
          (SubcubeAlg.rejectProb_allFin_le u _ _).trans (Finset.sum_le_sum fun _ _ ↦ hsingle_rej j)
    _ = (S₂ : ℝ) * Real.exp (-(2 * (r₂ : ℝ) + 1) / 18) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.sum_mul]
        dsimp [S₂]; push_cast; rfl
    _ ≤ (S₂ : ℝ) * (24 * ((S₂ : ℝ) + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_r2 (Nat.cast_nonneg S₂)
    _ = ((S₂ : ℝ) / ((S₂ : ℝ) + 1)) / 24 := by rw [mul_inv]; ring
    _ ≤ 1 / 24 := div_le_div_of_nonneg_right
        (div_le_one_of_le₀ (by linarith) (by positivity)) (by norm_num)
    _ ≤ 1 / 6 := by norm_num

private lemma subCondLoop2_rejectProb_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (heq11 : Real.exp (-subCondSigma ε * (Fintype.card ι : ℝ) / 10) ≤ ε / 8)
    (recAlg : ∀ (S : Finset ι),
      0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ →
      ℝ → SubcubeAlg (fun i : S ↦ m i.1))
    (hrec_rej : ∀ (S : Finset ι)
      (hguard : 0 < S.card ∧ S.card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊)
      {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ q : PMF (Hypergrid fun i : S ↦ m i.1), δ ≤ tvDistUniform q →
        (2 / 3 : ℝ) ≤ (recAlg S hguard δ).rejectProb q)
    (p : PMF (Hypergrid m))
    (hcase2 : ε / 2 ≤ expectPMF (randRestrictionPMF (subCondSigma ε)
      (subCondSigma_nonneg ε) (subCondSigma_le_one ε) p) (fun ρ ↦ tvDistUniform (condPMF p ρ))) :
    (2 / 3 : ℝ) ≤ (subCondLoop2 m ε recAlg).rejectProb p := by
  have hε₀ : min (max ε 0) (1 / 2) = ε := by rw [max_eq_left hε0.le, min_eq_left hε1]
  let n := Fintype.card ι
  let σ := subCondSigma ε
  let J₂ := subCondJ2 ε
  let S₂ := ∑ j : Fin J₂, subCondS2 ε j.1
  let r₂ := subCondR2 ε
  let L16 := Real.log (16 / ε)
  obtain ⟨hσ0, _, _⟩ := subCondSigma_bounds hε0 hε1
  obtain ⟨_, hJ2_ge2, _, hJ2_ub, _, _, _, hexp_r2⟩ := subCond_loop2_param_bounds hε0 hε1
  have hJ2_pos : (0 : ℝ) < (J₂ : ℝ) := by exact_mod_cast (by omega : 0 < J₂)
  let μ := randRestrictionPMF σ (subCondSigma_nonneg ε) (subCondSigma_le_one ε) p
  let f : Restriction m → ℝ := fun ρ ↦ tvDistUniform (condPMF p ρ)
  have hbuck := exists_dyadic_bucket_prob_ge μ f (fun _ ↦ tvDistUniform_le_one _)
    (by positivity : 0 < ε / 2) hcase2
  have hJ2_eq : Nat.clog 2 ⌈4 / (ε / 2)⌉₊ = J₂ := by
    dsimp [J₂]; rw [subCondJ2_def, hε₀]; congr 2; ring
  obtain ⟨jstar', hjstar'⟩ := hbuck
  let jstar : Fin J₂ := ⟨jstar'.1, hJ2_eq ▸ jstar'.2⟩
  let E_raw : Finset (Restriction m) :=
    univ.filter fun ρ ↦ (2 : ℝ)⁻¹ ^ (jstar.1 + 1) ≤ f ρ
  let E_bad0 : Finset (Restriction m) := univ.filter fun ρ ↦ (stars ρ).card = 0
  let E_badhi : Finset (Restriction m) :=
    univ.filter fun ρ ↦ 2 * σ * (n : ℝ) ≤ ((stars ρ).card : ℝ)
  let E_good : Finset (Restriction m) :=
    univ.filter fun ρ ↦ (2 : ℝ)⁻¹ ^ (jstar.1 + 1) ≤ f ρ ∧
      0 < (stars ρ).card ∧ (stars ρ).card ≤ ⌊2 * σ * (n : ℝ)⌋₊
  have hsub_union : E_raw ⊆ E_good ∪ (E_bad0 ∪ E_badhi) := by
    intro ρ hρ
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h0 : (stars ρ).card = 0
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨mem_univ _, h0⟩))
    · by_cases hhi : 2 * σ * (n : ℝ) ≤ ((stars ρ).card : ℝ)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨mem_univ _, hhi⟩))
      · push Not at hhi
        have hfl : (stars ρ).card ≤ ⌊2 * σ * (n : ℝ)⌋₊ := Nat.le_floor hhi.le
        exact Or.inl (Finset.mem_filter.mpr
          ⟨mem_univ _, (Finset.mem_filter.mp hρ).2, Nat.pos_of_ne_zero h0, hfl⟩)
  have hbad0 : probEvent μ E_bad0 ≤ (ε / 8) ^ 3 := by
    have h1 := probEvent_randRestrictionPMF_stars σ (subCondSigma_nonneg ε)
      (subCondSigma_le_one ε) p (fun S : Finset ι ↦ S.card = 0)
    rw [show E_bad0 = univ.filter fun ρ ↦ (stars ρ).card = 0 from rfl, h1]
    have hσn_nn : 0 ≤ σ * (n : ℝ) := mul_nonneg (subCondSigma_nonneg ε) (Nat.cast_nonneg n)
    calc probEvent (bernoulliSubsetPMF σ (subCondSigma_nonneg ε) (subCondSigma_le_one ε))
            (univ.filter fun S ↦ S.card = 0)
        ≤ Real.exp (-σ * (n : ℝ)) := probEvent_bernoulliSubsetPMF_card_eq_zero_le _ _
      _ ≤ Real.exp (3 * (-σ * (n : ℝ) / 10)) := Real.exp_le_exp.mpr (by
          linarith [show -σ * (n : ℝ) = -(σ * (n : ℝ)) by ring,
            show 3 * (-σ * (n : ℝ) / 10) = -(3 / 10 : ℝ) * (σ * (n : ℝ)) by ring])
      _ = (Real.exp (-σ * (n : ℝ) / 10)) ^ 3 := by
          rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ (ε / 8) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le heq11 3
  have hbadhi : probEvent μ E_badhi ≤ (ε / 8) ^ 3 := by
    have h1 := probEvent_randRestrictionPMF_stars σ (subCondSigma_nonneg ε)
      (subCondSigma_le_one ε) p (fun S : Finset ι ↦ 2 * σ * (n : ℝ) ≤ (S.card : ℝ))
    rw [show E_badhi = univ.filter fun ρ ↦ 2 * σ * (n : ℝ) ≤ ((stars ρ).card : ℝ) from rfl, h1]
    have hσn_nn : 0 ≤ σ * (n : ℝ) := mul_nonneg (subCondSigma_nonneg ε) (Nat.cast_nonneg n)
    calc probEvent (bernoulliSubsetPMF σ (subCondSigma_nonneg ε) (subCondSigma_le_one ε))
            (univ.filter fun S ↦ 2 * σ * (n : ℝ) ≤ (S.card : ℝ))
        ≤ Real.exp (-σ * (n : ℝ) / 3) := probEvent_bernoulliSubsetPMF_card_ge_two_mul_le _ _
      _ ≤ Real.exp (3 * (-σ * (n : ℝ) / 10)) := Real.exp_le_exp.mpr (by
          linarith [show -σ * (n : ℝ) / 3 = -(1 / 3 : ℝ) * (σ * (n : ℝ)) by ring,
            show 3 * (-σ * (n : ℝ) / 10) = -(3 / 10 : ℝ) * (σ * (n : ℝ)) by ring])
      _ = (Real.exp (-σ * (n : ℝ) / 10)) ^ 3 := by
          rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ (ε / 8) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le heq11 3
  have hprob_raw : ε * (2 : ℝ) ^ (jstar.1 + 1) / (8 * (J₂ : ℝ)) ≤ probEvent μ E_raw := by
    have hJ_r : (Nat.clog 2 ⌈4 / (ε / 2)⌉₊ : ℝ) = (J₂ : ℝ) := by exact_mod_cast hJ2_eq
    have h1 : (ε / 2) * (2 : ℝ) ^ (jstar'.1 + 1) / (4 * (Nat.clog 2 ⌈4 / (ε / 2)⌉₊ : ℝ)) =
        ε * (2 : ℝ) ^ (jstar.1 + 1) / (8 * (J₂ : ℝ)) := by
      rw [hJ_r]; dsimp [jstar]; ring
    rw [← h1]; exact hjstar'
  have hbad_small : 2 * (ε / 8) ^ 3 ≤ ε * (2 : ℝ) ^ (jstar.1 + 1) / (16 * (J₂ : ℝ)) := by
    have hJ2_le : (J₂ : ℝ) ≤ 64 / ε := by
      have hL16_le : L16 ≤ 16 / ε := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 16 / ε); dsimp [L16]; linarith
      change (J₂ : ℝ) ≤ 4 * L16 at hJ2_ub
      linarith [show 64 / ε = 4 * (16 / ε) by ring]
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (jstar.1 + 1) := by
      exact_mod_cast (show 2 ^ 1 ≤ 2 ^ (jstar.1 + 1) from
        Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [le_div_iff₀ (by positivity)]
    have h1 : (J₂ : ℝ) * ε ≤ 64 := by
      have := mul_le_mul_of_nonneg_right hJ2_le hε0.le
      rwa [div_mul_cancel₀ _ hε0.ne'] at this
    have h2 : 2 * (ε / 8) ^ 3 * (16 * (J₂ : ℝ)) = (ε ^ 2 / 16) * ((J₂ : ℝ) * ε) := by ring
    rw [h2]
    calc (ε ^ 2 / 16) * ((J₂ : ℝ) * ε) ≤ (ε ^ 2 / 16) * 64 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * ε ^ 2 := by ring
      _ ≤ 2 * ε := by nlinarith
      _ ≤ ε * (2 : ℝ) ^ (jstar.1 + 1) := by nlinarith
  have hunion_le : probEvent μ E_raw ≤
      probEvent μ E_good + probEvent μ E_bad0 + probEvent μ E_badhi := by
    have hsub1 : probEvent μ E_raw ≤ probEvent μ (E_good ∪ (E_bad0 ∪ E_badhi)) := by
      rw [probEvent_def, probEvent_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ μ.toProbDist_nonneg _
    have hu (A B : Finset (Restriction m)) :
        probEvent μ (A ∪ B) ≤ probEvent μ A + probEvent μ B := by
      rw [probEvent_def, probEvent_def, probEvent_def]
      have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := μ.toProbDist)
      have h2 : 0 ≤ ∑ x ∈ A ∩ B, μ.toProbDist x :=
        Finset.sum_nonneg fun _ _ ↦ μ.toProbDist_nonneg _
      linarith
    linarith [hu E_good (E_bad0 ∪ E_badhi), hu E_bad0 E_badhi]
  let p_j : ℝ := ε * (2 : ℝ) ^ (jstar.1 + 1) / (16 * (J₂ : ℝ))
  have hpj_pos : 0 < p_j := by dsimp [p_j]; positivity
  have hprob_good : p_j ≤ probEvent μ E_good := by
    have h2pj : ε * (2 : ℝ) ^ (jstar.1 + 1) / (8 * (J₂ : ℝ)) = 2 * p_j := by dsimp [p_j]; ring
    linarith
  have hexp_le : Real.exp (-(2 * (r₂ : ℝ) + 1) / 18) ≤ 1 / 24 := by
    refine hexp_r2.trans ?_; rw [← one_div, div_le_iff₀ (by positivity)]
    linarith [show (0 : ℝ) ≤ (S₂ : ℝ) from Nat.cast_nonneg S₂]
  have hpt_acc (ρ : Restriction m) :
      (subCondLoop2Branch m ε recAlg jstar ρ).acceptProb p ≤
        1 - (23 / 24 : ℝ) * (if ρ ∈ E_good then (1 : ℝ) else 0) := by
    by_cases hρ : ρ ∈ E_good
    · rcases (Finset.mem_filter.mp hρ).2 with ⟨htv, hk_pos, hk_fl⟩
      have hguard : 0 < (stars ρ).card ∧
          (stars ρ).card ≤ ⌊2 * subCondSigma ε * (Fintype.card ι : ℝ)⌋₊ := ⟨hk_pos, hk_fl⟩
      dsimp [subCondLoop2Branch]
      simp only [hguard, hρ, ↓reduceIte, mul_one]
      have hεj_pos : 0 < (2 : ℝ)⁻¹ ^ (jstar.1 + 1) := by positivity
      have hεj_half : (2 : ℝ)⁻¹ ^ (jstar.1 + 1) ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega : 1 ≤ jstar.1 + 1)).trans_eq (by norm_num)
      let A := SubcubeAlg.restrictTo ρ (recAlg (stars ρ) hguard ((2 : ℝ)⁻¹ ^ (jstar.1 + 1)))
      have hsub_rej : (2 / 3 : ℝ) ≤ A.rejectProb p := by
        dsimp [A]
        rw [SubcubeAlg.rejectProb_def, SubcubeAlg.eval_restrictTo, ← SubcubeAlg.rejectProb_def]
        exact hrec_rej (stars ρ) hguard hεj_pos hεj_half (condPMF p ρ) htv
      have hmaj := SubcubeAlg.rejectProb_majorityVote_ge r₂ A p hsub_rej
      have hsum := (SubcubeAlg.majorityVote r₂ A).acceptProb_add_rejectProb p
      change (SubcubeAlg.majorityVote r₂ A).acceptProb p ≤ _
      linarith
    · simp only [hρ, ↓reduceIte, mul_zero, sub_zero]
      exact (subCondLoop2Branch m ε recAlg jstar ρ).acceptProb_le_one p
  have htrial_acc : (subCondLoop2Single m ε recAlg jstar).acceptProb p ≤
      1 - (23 / 24 : ℝ) * p_j := by
    dsimp [subCondLoop2Single]; rw [acceptProb_sampleRandRestriction]
    refine (expectPMF_mono μ hpt_acc).trans ?_
    rw [expectPMF_sub, expectPMF_const, expectPMF_const_mul, ← probEvent_eq_expectPMF]
    linarith [hprob_good]
  have hstage_acc :
      (SubcubeAlg.allFin (subCondS2 ε jstar.1)
        (fun _ ↦ subCondLoop2Single m ε recAlg jstar)).acceptProb p ≤ 1 / 3 := by
    rw [SubcubeAlg.acceptProb_allFin_const]
    have hsj_ge : 4 / p_j ≤ (subCondS2 ε jstar.1 : ℝ) := by
      rw [subCondS2_def, hε₀]
      have heq : 4 / p_j = 64 * (J₂ : ℝ) / (ε * (2 : ℝ) ^ (jstar.1 + 1)) := by
        dsimp [p_j]; field_simp [hε0.ne', hJ2_pos.ne']; ring
      rw [heq]; exact Nat.le_ceil _
    have hexp_pow : (Real.exp (-(23 / 24 : ℝ) * p_j)) ^ (subCondS2 ε jstar.1) ≤
        Real.exp (-3 : ℝ) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hsj_ge hpj_pos.le
      have h4 : (4 / p_j) * p_j = 4 := by field_simp [hpj_pos.ne']
      linarith
    calc ((subCondLoop2Single m ε recAlg jstar).acceptProb p) ^ (subCondS2 ε jstar.1)
        ≤ (Real.exp (-(23 / 24 : ℝ) * p_j)) ^ (subCondS2 ε jstar.1) :=
          pow_le_pow_left₀ ((subCondLoop2Single m ε recAlg jstar).acceptProb_nonneg p)
            (htrial_acc.trans
              (by linarith [Real.add_one_le_exp (-(23 / 24 : ℝ) * p_j)])) _
      _ ≤ Real.exp (-3 : ℝ) := hexp_pow
      _ ≤ 1 / 8 := exp_neg_three_le_one_eighth
      _ ≤ 1 / 3 := by norm_num
  have hstage_rej : (2 / 3 : ℝ) ≤
      (SubcubeAlg.allFin (subCondS2 ε jstar.1)
        (fun _ ↦ subCondLoop2Single m ε recAlg jstar)).rejectProb p := by
    linarith [(SubcubeAlg.allFin (subCondS2 ε jstar.1)
      (fun _ ↦ subCondLoop2Single m ε recAlg jstar)).acceptProb_add_rejectProb p]
  dsimp [subCondLoop2]
  exact hstage_rej.trans (SubcubeAlg.le_rejectProb_allFin p
    (fun j : Fin J₂ ↦ SubcubeAlg.allFin (subCondS2 ε j.1)
      (fun _ ↦ subCondLoop2Single m ε recAlg j)) jstar)

end Loop2Analysis

/-! ### 3. Base case, inductive proof of `subCondUniAlg_performance`, and Theorem 1.1 -/

section MainTheorem

private lemma baseCase_queryCost_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ValidSideLengths m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hnot : ¬ (Real.exp (-subCondSigma ε * (Fintype.card ι : ℝ) / 10) ≤ ε / 8)) :
    ((baseUniformityAlg m hm ε).queryCost : ℝ) ≤
      (2 : ℝ) ^ 280 * (maxSide m : ℝ) ^ 21 * √(Fintype.card ι : ℝ) / ε ^ 2 *
        (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / ε) + 1) ^ 25 := by
  let n := Fintype.card ι
  let m_max := maxSide m
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hm2 : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast two_le_maxSide m
  have hσ_eq := subCondSigma_eq_of_pos_le_half hε0 hε1
  have hbase := baseUniformityAlg_queryCost_of_not_eq11_polylog m hm hε0
    (hε1.trans (by norm_num)) (by norm_num : (1 : ℝ) ≤ (2 ^ 50 : ℝ))
    (le_of_eq hσ_eq.symm) hnot
  have hlogC : Real.log (2 ^ 50 : ℝ) + 1 ≤ 2 ^ 6 := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hlogC_nn : 0 ≤ Real.log (2 ^ 50 : ℝ) + 1 :=
    add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one
  have hlogC_sq : (Real.log (2 ^ 50 : ℝ) + 1) ^ 2 ≤ (2 ^ 12 : ℝ) := by
    calc (Real.log (2 ^ 50 : ℝ) + 1) ^ 2 ≤ ((2 ^ 6 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlogC_nn hlogC 2
      _ = (2 ^ 12 : ℝ) := by norm_num
  have hsqrt_m_le : √(m_max : ℝ) ≤ (m_max : ℝ) ^ 21 := by
    have h1 : √(m_max : ℝ) ≤ (m_max : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hsqrt_n1 : 1 ≤ √(n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hLε_nn : 0 ≤ Real.log (1 / ε) + 1 :=
    add_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)) zero_le_one
  have hLε_le : Real.log (1 / ε) + 1 ≤ Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1 := by
    have h1 : 1 / ε ≤ (n : ℝ) * (m_max : ℝ) / ε :=
      div_le_div_of_nonneg_right (by nlinarith) hε0.le
    linarith [Real.log_le_log (by positivity) h1]
  have hL_ge1 : 1 ≤ Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) * (m_max : ℝ) / ε by
      rw [le_div_iff₀ hε0]; nlinarith)]
  have hL_pow : (Real.log (1 / ε) + 1) ^ 12 ≤ (Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 25 :=
    (pow_le_pow_left₀ hLε_nn hLε_le 12).trans (pow_le_pow_right₀ hL_ge1 (by norm_num))
  refine hbase.trans ?_
  have hconst : (2 ^ 60 : ℝ) * ((2 ^ 50 : ℝ) ^ 2) * (Real.log (2 ^ 50 : ℝ) + 1) ^ 2 ≤
      (2 : ℝ) ^ 280 := by
    calc (2 ^ 60 : ℝ) * ((2 ^ 50 : ℝ) ^ 2) * (Real.log (2 ^ 50 : ℝ) + 1) ^ 2
        ≤ (2 ^ 60 : ℝ) * ((2 ^ 50 : ℝ) ^ 2) * (2 ^ 12 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogC_sq (by positivity)
      _ = (2 : ℝ) ^ 172 := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ 280 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hm_sqn : √(m_max : ℝ) ≤ (m_max : ℝ) ^ 21 * √(n : ℝ) :=
    hsqrt_m_le.trans (le_mul_of_one_le_right (by positivity) hsqrt_n1)
  have hC_nn : (0 : ℝ) ≤ (2 : ℝ) ^ 280 := by positivity
  generalize (2 : ℝ) ^ 280 = C at hconst hC_nn ⊢
  calc (2 ^ 60 : ℝ) * (2 ^ 50 : ℝ) ^ 2 * (Real.log (2 ^ 50 : ℝ) + 1) ^ 2 *
          √(m_max : ℝ) / ε ^ 2 * (Real.log (1 / ε) + 1) ^ 12
      = ((2 ^ 60 : ℝ) * (2 ^ 50 : ℝ) ^ 2 * (Real.log (2 ^ 50 : ℝ) + 1) ^ 2) *
          (√(m_max : ℝ) / ε ^ 2) * (Real.log (1 / ε) + 1) ^ 12 := by ring
    _ ≤ C * ((m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2) *
          (Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 25 :=
        mul_le_mul (mul_le_mul hconst (div_le_div_of_nonneg_right hm_sqn (sq_nonneg ε))
          (by positivity) hC_nn) hL_pow (by positivity) (by positivity)
    _ = C * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 *
          (Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 25 := by ring

private lemma subCondUniAlgFuel_performance : ∀ (N : ℕ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ValidSideLengths m)
    (hN : Fintype.card ι ≤ N) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
    ((subCondUniAlgFuel N m hm hN ε).queryCost : ℝ) ≤
        (2 : ℝ) ^ 280 * (maxSide m : ℝ) ^ 21 * √(Fintype.card ι : ℝ) / ε ^ 2 *
          (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / ε) + 1) ^ 25 ∧
      (2 / 3 : ℝ) ≤ (subCondUniAlgFuel N m hm hN ε).acceptProb (uniformPMF (Hypergrid m)) ∧
      ∀ p : PMF (Hypergrid m), ε ≤ tvDistUniform p →
        (2 / 3 : ℝ) ≤ (subCondUniAlgFuel N m hm hN ε).rejectProb p
  | 0, _, _, _, _, _, _, _, hN, _, _, _ =>
    absurd (Fintype.card_pos.trans_le hN) (Nat.lt_irrefl 0)
  | N + 1, ι, _, _, _, m, _, hm, hN, ε, hε0, hε1 => by
    have hε₀ : min (max ε 0) (1 / 2) = ε := by rw [max_eq_left hε0.le, min_eq_left hε1]
    let n := Fintype.card ι
    let m_max := maxSide m
    let σ := subCondSigma ε
    let L := Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1
    let recAlg : ∀ (S : Finset ι),
        0 < S.card ∧ S.card ≤ ⌊2 * σ * (n : ℝ)⌋₊ →
        ℝ → SubcubeAlg (fun i : S ↦ m i.1) := fun S hguard δ ↦
      have _ : Nonempty S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
      have hcard_le : Fintype.card S ≤ N := by
        rw [Fintype.card_coe]; exact card_stars_le_of_le_floor hN hguard.2
      subCondUniAlgFuel N (fun i : S ↦ m i.1) (hm.sub S) hcard_le δ
    change let ε₀ := min (max ε 0) (1 / 2)
      let A := if Real.exp (-σ * (n : ℝ) / 10) ≤ ε₀ / 8 then
        (subCondLoop1 m ε).andThen (subCondLoop2 m ε recAlg)
      else baseUniformityAlg m hm ε₀
      (A.queryCost : ℝ) ≤ _ ∧ (2 / 3 : ℝ) ≤ A.acceptProb _ ∧ ∀ p, ε ≤ tvDistUniform p →
        (2 / 3 : ℝ) ≤ A.rejectProb p
    dsimp only
    rw [hε₀]
    by_cases heq11 : Real.exp (-σ * (n : ℝ) / 10) ≤ ε / 8
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq11 h)]
      have hloop1_cost := subCondLoop1_queryCost_le m hε0 hε1
      have hloop2_cost := subCondLoop2_queryCost_le m hε0 hε1 heq11 recAlg
        (fun S hguard δ hδ0 hδ1 ↦ by
          have _ : Nonempty S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
          have hcard_le : Fintype.card S ≤ N := by
            rw [Fintype.card_coe]; exact card_stars_le_of_le_floor hN hguard.2
          exact (subCondUniAlgFuel_performance N (fun i : S ↦ m i.1) (hm.sub S) hcard_le
            hδ0 hδ1).1)
      have hloop1_u := subCondLoop1_rejectProb_uniform_le m hε0 hε1
      have hloop2_u := subCondLoop2_rejectProb_uniform_le m hε0 hε1 recAlg
        (fun S hguard δ hδ0 hδ1 ↦ by
          have _ : Nonempty S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
          have hcard_le : Fintype.card S ≤ N := by
            rw [Fintype.card_coe]; exact card_stars_le_of_le_floor hN hguard.2
          exact (subCondUniAlgFuel_performance N (fun i : S ↦ m i.1) (hm.sub S) hcard_le
            hδ0 hδ1).2.1)
      refine ⟨?_, ?_, ?_⟩
      · have hsum_r : (((subCondLoop1 m ε).andThen (subCondLoop2 m ε recAlg)).queryCost : ℝ) ≤
            ((subCondLoop1 m ε).queryCost : ℝ) + ((subCondLoop2 m ε recAlg).queryCost : ℝ) := by
          exact_mod_cast (subCondLoop1 m ε).queryCost_andThen_le (subCondLoop2 m ε recAlg)
        have hcoef : (2 : ℝ) ^ 276 + (2 : ℝ) ^ 279 ≤ (2 : ℝ) ^ 280 := by
          have h79 : (2 : ℝ) ^ 279 = (2 : ℝ) ^ 276 * (2 : ℝ) ^ 3 := by rw [← pow_add]
          have h80 : (2 : ℝ) ^ 280 = (2 : ℝ) ^ 276 * (2 : ℝ) ^ 4 := by rw [← pow_add]
          rw [h79, h80, show (2 : ℝ) ^ 3 = 8 by norm_num, show (2 : ℝ) ^ 4 = 16 by norm_num]
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 276 := by positivity
          generalize (2 : ℝ) ^ 276 = x at hpos ⊢
          linarith
        have hB_nn : 0 ≤ (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) * (m_max : ℝ) / ε := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
            have hm2 : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast two_le_maxSide m
            rw [le_div_iff₀ hε0]; nlinarith
          have hL_nn : 0 ≤ L := by dsimp [L]; linarith [Real.log_nonneg h1]
          positivity
        set B : ℝ := (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25
        have h1' : ((subCondLoop1 m ε).queryCost : ℝ) ≤ (2 : ℝ) ^ 276 * B := by
          refine hloop1_cost.trans_eq ?_; generalize (2 : ℝ) ^ 276 = C; dsimp [B]; ring
        have h2' : ((subCondLoop2 m ε recAlg).queryCost : ℝ) ≤ (2 : ℝ) ^ 279 * B := by
          refine hloop2_cost.trans_eq ?_; generalize (2 : ℝ) ^ 279 = C; dsimp [B]; ring
        have hgoal : (2 : ℝ) ^ 280 * B =
            (2 : ℝ) ^ 280 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by
          generalize (2 : ℝ) ^ 280 = C; dsimp [B]; ring
        rw [← hgoal]
        calc (((subCondLoop1 m ε).andThen (subCondLoop2 m ε recAlg)).queryCost : ℝ)
            ≤ (2 : ℝ) ^ 276 * B + (2 : ℝ) ^ 279 * B := hsum_r.trans (add_le_add h1' h2')
          _ = ((2 : ℝ) ^ 276 + (2 : ℝ) ^ 279) * B := (add_mul _ _ _).symm
          _ ≤ (2 : ℝ) ^ 280 * B := mul_le_mul_of_nonneg_right hcoef hB_nn
      · let u := uniformPMF (Hypergrid m)
        have htot_rej : ((subCondLoop1 m ε).andThen (subCondLoop2 m ε recAlg)).rejectProb u ≤
            1 / 3 :=
          ((subCondLoop1 m ε).rejectProb_andThen_le (subCondLoop2 m ε recAlg) u).trans
            (by linarith)
        have hsum :=
          ((subCondLoop1 m ε).andThen (subCondLoop2 m ε recAlg)).acceptProb_add_rejectProb u
        linarith
      · intro p hp
        have h14 := lemma1_4 p (subCondSigma_nonneg ε) (subCondSigma_le_one ε)
        by_cases hcase1 : ε / 2 ≤ expectPMF (bernoulliSubsetPMF σ (subCondSigma_nonneg ε)
            (subCondSigma_le_one ε)) (fun S ↦ tvDistUniform (projPMF Sᶜ p))
        · exact (subCondLoop1_rejectProb_ge m hm hε0 hε1 heq11 p hcase1).trans
            ((subCondLoop1 m ε).le_rejectProb_andThen_left (subCondLoop2 m ε recAlg) p)
        · have hcase2 : ε / 2 ≤ expectPMF (randRestrictionPMF σ (subCondSigma_nonneg ε)
              (subCondSigma_le_one ε) p) (fun ρ ↦ tvDistUniform (condPMF p ρ)) := by linarith
          have hrej2 := subCondLoop2_rejectProb_ge m hε0 hε1 heq11 recAlg
            (fun S hguard δ hδ0 hδ1 ↦ by
              have _ : Nonempty S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
              have hcard_le : Fintype.card S ≤ N := by
                rw [Fintype.card_coe]; exact card_stars_le_of_le_floor hN hguard.2
              exact (subCondUniAlgFuel_performance N (fun i : S ↦ m i.1) (hm.sub S) hcard_le
                hδ0 hδ1).2.2) p hcase2
          exact hrej2.trans
            ((subCondLoop1 m ε).le_rejectProb_andThen_right (subCondLoop2 m ε recAlg) p)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq11)]
      have hperf := baseUniformityAlg_performance m hm hε0 (hε1.trans (by norm_num))
      exact ⟨baseCase_queryCost_le m hm hε0 hε1 heq11, hperf.2.1, hperf.2.2⟩

/-- Explicit performance guarantee of `subCondUniAlg` for `ε ∈ (0, 1 / 2]`
(`\label{equation16}`, `main.tex:1606`). -/
theorem subCondUniAlg_performance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ValidSideLengths m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ((subCondUniAlg m hm ε).queryCost : ℝ) ≤
        (2 : ℝ) ^ 280 * (maxSide m : ℝ) ^ 21 * √(Fintype.card ι : ℝ) / ε ^ 2 *
          (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / ε) + 1) ^ 25 ∧
      (2 / 3 : ℝ) ≤ (subCondUniAlg m hm ε).acceptProb (uniformPMF (Hypergrid m)) ∧
      ∀ p : PMF (Hypergrid m), ε ≤ tvDistUniform p →
        (2 / 3 : ℝ) ≤ (subCondUniAlg m hm ε).rejectProb p :=
  subCondUniAlgFuel_performance (Fintype.card ι) m hm le_rfl hε0 hε1

/-- Theorem 1.1 (`\label{thm:subcube-alg-intro}`, `main.tex:143-145`): there exist universal
constants `C > 0` and `c > 0` such that for every finite nonempty hypergrid `Hypergrid m` with
`ValidSideLengths m` and every distance parameter `ε ∈ (0, 1)`, there is a subcube-conditioning
algorithm `A : SubcubeAlg m` making at most
`C * (maxSide m)^21 * √n / ε^2 * (log(n * maxSide m / ε) + 1)^c` queries that accepts
`uniformPMF (Hypergrid m)` with probability at least `2 / 3` and rejects every distribution `p`
with `ε ≤ tvDistUniform p` with probability at least `2 / 3`. -/
theorem thm_subcube_alg_intro :
    ∃ (C : ℝ) (c : ℕ), 0 < C ∧ 0 < c ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (m : ι → ℕ) [∀ i, NeZero (m i)] (_hm : ValidSideLengths m)
        {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1),
        ∃ A : SubcubeAlg m,
          (A.queryCost : ℝ) ≤
              C * (maxSide m : ℝ) ^ 21 * √(Fintype.card ι : ℝ) / ε ^ 2 *
                (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / ε) + 1) ^ c ∧
            (2 / 3 : ℝ) ≤ A.acceptProb (uniformPMF (Hypergrid m)) ∧
            ∀ p : PMF (Hypergrid m), ε ≤ tvDistUniform p → (2 / 3 : ℝ) ≤ A.rejectProb p := by
  refine ⟨(2 : ℝ) ^ 307, 25, by positivity, by norm_num, ?_⟩
  intro ι _ _ _ m _ hm ε hε0 hε1
  let ε' := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'half : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  have hε'_ge : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hperf := subCondUniAlg_performance m hm hε'0 hε'half
  refine ⟨subCondUniAlg m hm ε', ?_, hperf.2.1,
    fun p hp ↦ hperf.2.2 p ((min_le_left _ _).trans hp)⟩
  let n := Fintype.card ι
  let m_max := maxSide m
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hm2 : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast two_le_maxSide m
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1 := by
    have hge1 : 1 ≤ (n : ℝ) * (m_max : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    linarith [Real.log_nonneg hge1]
  have hlog_le : Real.log ((n : ℝ) * (m_max : ℝ) / ε') + 1 ≤
      2 * (Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1) := by
    have h1 : (n : ℝ) * (m_max : ℝ) / ε' ≤ 2 * ((n : ℝ) * (m_max : ℝ) / ε) := by
      calc (n : ℝ) * (m_max : ℝ) / ε' ≤ (n : ℝ) * (m_max : ℝ) / (ε / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hε'_ge
        _ = 2 * ((n : ℝ) * (m_max : ℝ) / ε) := by ring
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    linarith [Real.log_two_lt_d9]
  have hlog'_nn : 0 ≤ Real.log ((n : ℝ) * (m_max : ℝ) / ε') + 1 := by
    have hge1 : 1 ≤ (n : ℝ) * (m_max : ℝ) / ε' := by rw [le_div_iff₀ hε'0]; nlinarith
    linarith [Real.log_nonneg hge1]
  have hpow_le : (Real.log ((n : ℝ) * (m_max : ℝ) / ε') + 1) ^ 25 ≤
      (2 : ℝ) ^ 25 * (Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 25 :=
    (pow_le_pow_left₀ hlog'_nn hlog_le 25).trans_eq (by rw [mul_pow])
  have hε_sq : 1 / ε' ^ 2 ≤ 4 / ε ^ 2 := by
    have hsq : (ε / 2) ^ 2 ≤ ε' ^ 2 := pow_le_pow_left₀ (by positivity) hε'_ge 2
    calc 1 / ε' ^ 2 ≤ 1 / (ε / 2) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
      _ = 4 / ε ^ 2 := by ring
  have h2pow : (2 : ℝ) ^ 280 * 4 * (2 : ℝ) ^ 25 = (2 : ℝ) ^ 307 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]
  have hC280_nn : (0 : ℝ) ≤ (2 : ℝ) ^ 280 := by positivity
  refine hperf.1.trans ?_
  set L' : ℝ := Real.log ((n : ℝ) * (m_max : ℝ) / ε') + 1
  set L : ℝ := Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1
  generalize (2 : ℝ) ^ 280 = C280 at hC280_nn h2pow ⊢
  calc C280 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε' ^ 2 * L' ^ 25
      = (C280 * (m_max : ℝ) ^ 21 * √(n : ℝ)) * (1 / ε' ^ 2) * L' ^ 25 := by ring
    _ ≤ (C280 * (m_max : ℝ) ^ 21 * √(n : ℝ)) * (4 / ε ^ 2) * ((2 : ℝ) ^ 25 * L ^ 25) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hε_sq (by positivity)) hpow_le
          (by positivity) (by positivity)
    _ = (C280 * 4 * (2 : ℝ) ^ 25) * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by ring
    _ = (2 : ℝ) ^ 307 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by rw [h2pow]

end MainTheorem

end Papers.arxiv_2302_09013
