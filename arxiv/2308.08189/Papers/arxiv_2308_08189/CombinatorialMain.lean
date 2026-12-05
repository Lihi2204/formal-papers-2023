module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Nikki Levering, "Minimizing
   the externalities variance in a LCFS-PR $M/G/1$ queue under various constraints",
   arXiv:2308.08189v1, https://arxiv.org/abs/2308.08189. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.MonotoneSelection
public import Papers.arxiv_2308_08189.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Bounds.Defs

import Papers.arxiv_2308_08189.CombinatorialPrelim
import Papers.arxiv_2308_08189.Formulation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Minimization Theorem

Complete formalization of the combinatorial externalities-variance minimization theorem, its
proof via discrete Turán equipartition and parity unimodality, Sundaram comparative statics of
the optimal maximum gap in the residual workload `r`, and sharp discrepancy counterexamples and
repairs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_08189.combinatorial_conv_not_subset_upsilon_m_zero`,
  `Papers.arxiv_2308_08189.combinatorial_conv_not_subset_upsilon_m_pos`:
  counterexamples showing that `convexHull ℝ (gammaSet n x w δ)` is not contained in the
  discrete feasible set `upsilonSet n x w` at both `m = 0` and `m ≥ 1`.
* `Papers.arxiv_2308_08189.combinatorial_min_m_eq_zero_upsilon`,
  `Papers.arxiv_2308_08189.combinatorial_min_m_eq_zero_convexHull`:
  exact optimal solution sets and minimum value when `m = 0` (`0 < w < x`, `1 ≤ n`), proving
  that `Γ_{n+1}` is the exact minimizer set in `Υ` while `convexHull ℝ Γ_{n+1}` is the exact
  minimizer set in both `convexHull ℝ Υ` and `Λ`.
* `Papers.arxiv_2308_08189.exists_admissible_gap_objA_le_objF`,
  `Papers.arxiv_2308_08189.isMinOn_objA_deltaOdd`,
  `Papers.arxiv_2308_08189.isMinOn_objA_deltaEven`,
  `Papers.arxiv_2308_08189.isMinOn_objA_deltaStar_and_printedDeltaStar`,
  `Papers.arxiv_2308_08189.tauU_le_deltaStar_and_printedDeltaStar_of_pos`,
  `Papers.arxiv_2308_08189.deltaStar_zero_remainder`,
  `Papers.arxiv_2308_08189.tauU_le_deltaStar`,
  `Papers.arxiv_2308_08189.printedDeltaStar_counterexample_zero_remainder`:
  reduction of `Υ` to `A(δ; r)`, parity unimodality, admissibility bounds, exact `r = 0`
  characterization `δ* = 1 + ⌊n / (m + 1)⌋ = ⌈(n + 1) / (m + 1)⌉`, and the `n = 4, x = 1, w = 1`
  tie-break counterexample for `printedDeltaStar`.
* `Papers.arxiv_2308_08189.combinatorial_min_m_ge_one`,
  `Papers.arxiv_2308_08189.combinatorial_min_printedDeltaStar_pos_remainder`,
  `Papers.arxiv_2308_08189.combinatorial_not_isMinOn_convexHull_upsilon_m_pos`:
  main combinatorial minimization theorem for `m ≥ 1` (`δ*` and `printedDeltaStar` for `r > 0`),
  Jensen domination of `Υ` over `convexHull ℝ Γ_{δ*}`, and an explicit `n = 7, x = 1, w = 11/5`
  witness showing `Γ_{δ*}` need not minimize `f` over `convexHull ℝ Υ` when `m ≥ 1` and `r > 0`.
* `Papers.arxiv_2308_08189.hasStrictAntitoneDifferencesOn_objA`,
  `Papers.arxiv_2308_08189.monotoneOn_deltaStar`,
  `Papers.arxiv_2308_08189.monotoneOn_printedDeltaStar`:
  strictly antitone differences of `(r, δ) ↦ A(δ; r)` and monotonicity of both `deltaStar` and
  `printedDeltaStar` on `[0, x)`.

## Source correspondence

* `main.tex` (`arXiv:2308.08189v1`):
  - Statement of `\label{thm: main result}` (L533–L579), including `\label{eq: A}` (L540),
    `\label{eq: delta1}`–`\label{eq: delta*}` (L556–L570), and `\label{eq: main result}` (L574).
  - Proof of `\label{thm: main result}` via discrete Turán equipartition, forward differences
    `d₁ A` and `d₂ A = ϕ`, `r = 0` specialization, and Sundaram's monotone selection theorem
    (L698–L754).
-/

public section

namespace Papers.arxiv_2308_08189

open Finset Optimization

/-! ### Local Arithmetic and Structural Helpers -/

private lemma floor_nat_div_two (k : ℕ) : ⌊(k : ℝ) / 2⌋ = ((k / 2 : ℕ) : ℤ) := by
  have h1 : (2 : ℝ) * (((k / 2 : ℕ) : ℤ) : ℝ) ≤ k := by
    exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
  have h2 : (k : ℝ) < (2 : ℝ) * (((k / 2 : ℕ) : ℤ) : ℝ) + 2 := by
    exact_mod_cast (by omega : k < 2 * (k / 2) + 2)
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma ceil_nat_div_two (k : ℕ) : ⌈(k : ℝ) / 2⌉ = (((k + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (2 : ℝ) * ((((k + 1) / 2 : ℕ) : ℤ) : ℝ) - 2 < k := by
    exact_mod_cast (by omega : (2 : ℤ) * (((k + 1) / 2 : ℕ) : ℤ) - 2 < (k : ℤ))
  have h2 : (k : ℝ) ≤ (2 : ℝ) * ((((k + 1) / 2 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 2 * ((k + 1) / 2))
  exact Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma nat_div_two_mul_eq_floor_mul_ceil (k : ℕ) :
    ((k / 2 : ℕ) : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) =
      (⌊(k : ℝ) / 2⌋ : ℝ) * (⌈(k : ℝ) / 2⌉ : ℝ) := by
  rw [floor_nat_div_two, ceil_nat_div_two]; push_cast; rfl

private lemma floor_nat_sub_div_eq {n m δ : ℕ} (hm : 1 ≤ m) (hδn : δ ≤ n) :
    ⌊((n : ℝ) - δ) / m⌋ = (((n - δ) / m : ℕ) : ℤ) := by
  have h1 := Nat.mul_div_le (n - δ) m; have h2 := Nat.lt_mul_div_succ (n - δ) hm
  zify [hδn] at h1 h2; have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr1 : (m : ℝ) * ((((n - δ) / m : ℕ) : ℤ) : ℝ) ≤ (n : ℝ) - δ := by exact_mod_cast h1
  have hr2 : (n : ℝ) - δ < (m : ℝ) * ((((n - δ) / m : ℕ) : ℤ) : ℝ) + m := by exact_mod_cast h2
  exact Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hm0).mpr (by linarith), (div_lt_iff₀ hm0).mpr (by linarith)⟩

private lemma convex_sublevel_objF {n : ℕ} (x c : ℝ) :
    Convex ℝ {v : Fin n → ℝ | objF x v ≤ c} := by
  intro u hu v hv a b ha hb hab
  change objF x (a • u + b • v) ≤ c
  have hle := (convexOn_univ_objF x).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hle
  exact hle.trans ((add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul, hab, one_mul]))

private lemma midpoint_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    {u v : E} (hu : u ∈ s) (hv : v ∈ s) :
    (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ convexHull ℝ s :=
  (convex_convexHull ℝ s) (subset_convexHull ℝ s hu) (subset_convexHull ℝ s hv)
    (by norm_num) (by norm_num) (by norm_num)

private lemma mem_gammaSet_of_eq {n m δ : ℕ} {x w r : ℝ} (hm : quotientM x w = m)
    (hr : remainderR x w = r) (hδ1 : 1 ≤ δ) (hδn : δ ≤ n + 1)
    {Δ : Fin (m + 1) → ℕ} {t : Fin (m + 1)} {j : ℕ}
    (hcfg : IsGammaGapConfig n m δ Δ t)
    (hmid : IsMiddlePoint (gammaPartialSum Δ t.1 + 1) (gammaPartialSum Δ t.1 + δ - 1) j) :
    gammaVec (n := n) x r Δ j ∈ gammaSet n x w δ := by
  subst hm; subst hr
  exact mem_gammaSet_iff.mpr ⟨hδ1, hδn, Δ, t, j, hcfg, hmid, rfl⟩

private lemma eq_ite_of_mem_upsilonSet_of_lt {n : ℕ} {x w : ℝ} {v : Fin n → ℝ}
    (hx : 0 < x) (hwx : w < x) (hv : v ∈ upsilonSet n x w) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ v = fun i : Fin n ↦ if i.1 + 1 = j then w else 0 := by
  obtain ⟨Δ, t, j, -, hsum, hj1, hj2, hveq⟩ := exists_gammaVec_of_mem_upsilonSet hx hv
  revert Δ t
  rw [quotientM_eq_zero_of_lt hx hwx, remainderR_eq_self_of_lt hx hwx]
  intro Δ t hsum hj1 hj2 hveq
  rw [Fin.eq_zero t] at hj1 hj2; rw [Fin.sum_univ_one] at hsum
  simp only [Fin.val_zero, gammaPartialSum_zero, zero_add] at hj1 hj2
  refine ⟨j, hj1, by omega, hveq.trans (funext fun i ↦ ?_)⟩
  rw [gammaVec_apply]; simp

/-! ### Discrete-Domain Convex Hull Counterexamples -/

/-- At `n = 2, x = 1, w = 1 / 2` (`m = 0, r = 1 / 2`), `Γ_3 = Υ = {(1/2, 0), (0, 1/2)}`, whereas
the midpoint `(1/4, 1/4) ∈ convexHull ℝ Γ_3` does not belong to `Υ`. -/
theorem combinatorial_conv_not_subset_upsilon_m_zero :
    quotientM 1 (1 / 2) = 0 ∧ remainderR 1 (1 / 2) = 1 / 2 ∧
      gammaSet 2 1 (1 / 2) 3 = {![(1 / 2 : ℝ), 0], ![0, 1 / 2]} ∧
      upsilonSet 2 1 (1 / 2) = {![(1 / 2 : ℝ), 0], ![0, 1 / 2]} ∧
      ![(1 / 4 : ℝ), 1 / 4] ∈ convexHull ℝ (gammaSet 2 1 (1 / 2) 3) ∧
      ![(1 / 4 : ℝ), 1 / 4] ∉ upsilonSet 2 1 (1 / 2) ∧
      ¬ (convexHull ℝ (gammaSet 2 1 (1 / 2) 3) ⊆ upsilonSet 2 1 (1 / 2)) := by
  have hm : quotientM 1 (1 / 2) = 0 := quotientM_eq_zero_of_lt zero_lt_one (by norm_num)
  have hr : remainderR 1 (1 / 2) = 1 / 2 := remainderR_eq_self_of_lt zero_lt_one (by norm_num)
  have hgamma : gammaSet 2 1 (1 / 2) 3 = {![(1 / 2 : ℝ), 0], ![0, 1 / 2]} := by
    ext v
    rw [mem_gammaSet_succ_of_lt (by omega : 1 ≤ 2) zero_lt_one (by norm_num)]
    simp only [isMiddlePoint_iff_div (by omega : 1 ≤ 2), Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · left; ext i; fin_cases i <;> norm_num
      · right; ext i; fin_cases i <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨by omega, by omega⟩, by ext i; fin_cases i <;> norm_num⟩
      · exact ⟨2, ⟨by omega, by omega⟩, by ext i; fin_cases i <;> norm_num⟩
  have hups : upsilonSet 2 1 (1 / 2) = {![(1 / 2 : ℝ), 0], ![0, 1 / 2]} := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_)
      (hgamma ▸ gammaSet_subset_upsilonSet zero_lt_one (by norm_num))
    obtain ⟨j, hj1, hj2, rfl⟩ := eq_ite_of_mem_upsilonSet_of_lt zero_lt_one (by norm_num) hv
    rw [← hgamma, mem_gammaSet_succ_of_lt (by omega : 1 ≤ 2) zero_lt_one (by norm_num)]
    exact ⟨j, (isMiddlePoint_iff_div (by omega) j).mpr ⟨hj1, hj2⟩, rfl⟩
  have hmem_conv : ![(1 / 4 : ℝ), 1 / 4] ∈ convexHull ℝ (gammaSet 2 1 (1 / 2) 3) := by
    convert midpoint_mem_convexHull (s := gammaSet 2 1 (1 / 2) 3)
      (u := ![(1 / 2 : ℝ), 0]) (v := ![0, 1 / 2]) (by rw [hgamma]; simp) (by rw [hgamma]; simp)
      using 1
    ext i; fin_cases i <;> norm_num
  have hnot_ups : ![(1 / 4 : ℝ), 1 / 4] ∉ upsilonSet 2 1 (1 / 2) := by
    rw [hups, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;> (have := congr_fun h 0; norm_num at this)
  exact ⟨hm, hr, hgamma, hups, hmem_conv, hnot_ups, fun hsub ↦ hnot_ups (hsub hmem_conv)⟩

/-- At `n = 4, x = 1, w = 3 / 2` (`m = 1, r = 1 / 2`), `δ* = printedDeltaStar = 3`, while
`convexHull ℝ (gammaSet 4 1 (3 / 2) 3)` is not contained in `upsilonSet 4 1 (3 / 2)`. -/
theorem combinatorial_conv_not_subset_upsilon_m_pos :
    quotientM 1 (3 / 2) = 1 ∧ remainderR 1 (3 / 2) = 1 / 2 ∧
      deltaStar 4 1 1 (1 / 2) = 3 ∧ printedDeltaStar 4 1 1 (1 / 2) = 3 ∧
      ¬ (convexHull ℝ (gammaSet 4 1 (3 / 2) 3) ⊆ upsilonSet 4 1 (3 / 2)) := by
  have hm : quotientM 1 (3 / 2) = 1 := by
    rw [quotientM_apply, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hr : remainderR 1 (3 / 2) = 1 / 2 := by
    rw [remainderR_apply, ← quotientM_apply, hm]; norm_num
  have hphi : phiFunc 4 1 1 (1 / 2) 1 = -3 ∧ phiFunc 4 1 1 (1 / 2) 2 = 1 / 2 ∧
      phiFunc 4 1 1 (1 / 2) 3 = 4 := by
    simp only [phiFunc_apply, Nat.cast_ofNat, Nat.cast_one]
    rw [Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((4 : ℝ) - 1 - 1) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (3 : ℤ) ≤ ((4 : ℝ) - 1) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (1 : ℤ) ≤ ((4 : ℝ) - 2 - 1) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((4 : ℝ) - 2) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (0 : ℤ) ≤ ((4 : ℝ) - 3 - 1) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (1 : ℤ) ≤ ((4 : ℝ) - 3) / 1 ∧ _)]; norm_num
  obtain ⟨hp1, hp2, hp3⟩ := hphi
  have hodd3 : deltaOdd 4 1 1 (1 / 2) = 3 := by
    rw [deltaOdd_apply]
    refine le_antisymm (Nat.sInf_le ⟨⟨1, by omega⟩, by linarith⟩)
      (le_csInf ⟨3, ⟨1, by omega⟩, by linarith⟩ fun k ⟨⟨q, hq⟩, hk⟩ ↦ ?_)
    by_contra hlt; rw [show k = 1 by omega] at hk; linarith
  have heven2 : deltaEven 4 1 1 (1 / 2) = 2 := by
    rw [deltaEven_apply]
    refine le_antisymm (Nat.sInf_le ⟨by omega, ⟨1, by omega⟩, by linarith⟩)
      (le_csInf ⟨2, by omega, ⟨1, by omega⟩, by linarith⟩ fun k ⟨hk0, ⟨q, hq⟩, _⟩ ↦ by omega)
  have hA3 : objA 4 1 1 (1 / 2) 3 = 3 := by
    rw [objA_apply, hFunc_closed_form, floor_nat_div_two, ceil_nat_div_two]; norm_num
  have hA2 : objA 4 1 1 (1 / 2) 2 = 7 / 2 := by
    rw [objA_apply, hFunc_closed_form, floor_nat_div_two, ceil_nat_div_two]; norm_num
  have hds : deltaStar 4 1 1 (1 / 2) = 3 := by
    rw [deltaStar_def, hodd3, heven2, hA3, hA2]; norm_num
  have hpds : printedDeltaStar 4 1 1 (1 / 2) = 3 := by
    rw [printedDeltaStar_def, hodd3, heven2, hA3, hA2]; norm_num
  refine ⟨hm, hr, hds, hpds, fun hsub ↦ ?_⟩
  have hcfg : IsGammaGapConfig 4 1 3 ![3, 2] 0 := isGammaGapConfig_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> decide, by decide, fun k ↦ by fin_cases k <;> decide,
     rfl, fun i _ j _ ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  have himg : (Icc 1 1).image (gammaPartialSum ![3, 2]) = {3} := by
    rw [Finset.Icc_self, image_singleton, gammaPartialSum_apply]; decide
  have hu₁ : ![(1 / 2 : ℝ), 0, 1, 0] ∈ gammaSet 4 1 (3 / 2) 3 := by
    rw [show ![(1 / 2 : ℝ), 0, 1, 0] = gammaVec 1 (1 / 2) ![3, 2] 1 by
      ext i; rw [gammaVec_apply, himg]; fin_cases i <;> norm_num]
    exact mem_gammaSet_of_eq hm hr (by omega) (by omega) hcfg
      (by rw [Fin.val_zero, gammaPartialSum_zero, zero_add, isMiddlePoint_iff_div (by omega) 1]
          omega)
  have hu₂ : ![0, (1 / 2 : ℝ), 1, 0] ∈ gammaSet 4 1 (3 / 2) 3 := by
    rw [show ![0, (1 / 2 : ℝ), 1, 0] = gammaVec 1 (1 / 2) ![3, 2] 2 by
      ext i; rw [gammaVec_apply, himg]; fin_cases i <;> norm_num]
    exact mem_gammaSet_of_eq hm hr (by omega) (by omega) hcfg
      (by rw [Fin.val_zero, gammaPartialSum_zero, zero_add, isMiddlePoint_iff_div (by omega) 2]
          omega)
  have hmid : ![(1 / 4 : ℝ), 1 / 4, 1, 0] ∈ convexHull ℝ (gammaSet 4 1 (3 / 2) 3) := by
    convert midpoint_mem_convexHull hu₁ hu₂ using 1; ext i; fin_cases i <;> norm_num
  have hups := (mem_upsilonSet_iff_of_pos zero_lt_one (by rw [hr]; norm_num)).mp (hsub hmid)
  have hval := hups.2.2 0
  rw [hr] at hval; norm_num at hval

/-! ### Part 1 (`m = 0`): Exact Minimizer Sets on `Υ`, `convexHull ℝ Υ`, and `Λ` -/

private lemma nat_tri_eq_binomTwoReal (n : ℕ) :
    ((n * (n + 1) / 2 : ℕ) : ℝ) = binomTwoReal (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have hev : 2 ∣ n * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨q * (q + q + 1), by ring⟩
        · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
      rcases hev with ⟨k, hk⟩
      rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring, hk]; omega
    rw [h1, Nat.cast_add, ih]; linarith [binomTwoReal_succ_sub (n + 1)]

private lemma objF_eq_linear_of_mem_lambdaSet_of_le {n : ℕ} {x w : ℝ} {v : Fin n → ℝ}
    (hwx : w ≤ x) (hv : v ∈ lambdaSet n w) :
    objF x v = x * binomTwoReal (n + 1) -
      ∑ i : Fin n, (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) * v i := by
  rcases mem_lambdaSet_iff.mp hv with ⟨hv0, hvw⟩
  let P : Finset (Fin n × Fin n) := univ.filter fun p ↦ p.1 ≤ p.2
  have hlin : ∀ (z : ℝ) (u : Fin n → ℝ), (∀ i, 0 ≤ u i) → ∑ i, u i ≤ z →
      objF z u = (P.card : ℝ) * z -
        ∑ i : Fin n, ((P.filter fun p ↦ i ∈ Icc p.1 p.2).card : ℝ) * u i := by
    intro z u hu0 huz
    have hP : objF z u = ∑ p ∈ P, (z - ∑ i ∈ Icc p.1 p.2, u i) := by
      rw [objF_apply, sum_filter, ← univ_product_univ, sum_product]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← sum_filter]
      refine sum_congr (by ext l; simp) fun l _ ↦ max_eq_left (sub_nonneg.mpr ?_)
      exact (sum_le_univ_sum_of_nonneg hu0).trans huz
    rw [hP, sum_sub_distrib, sum_const, nsmul_eq_mul]; congr 1
    calc ∑ p ∈ P, ∑ i ∈ Icc p.1 p.2, u i
        = ∑ p ∈ P, ∑ i : Fin n, if i ∈ Icc p.1 p.2 then u i else 0 :=
          sum_congr rfl fun p _ ↦ by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ i : Fin n, ∑ p ∈ P, if i ∈ Icc p.1 p.2 then u i else 0 := sum_comm
      _ = ∑ i : Fin n, ((P.filter fun p ↦ i ∈ Icc p.1 p.2).card : ℝ) * u i :=
          sum_congr rfl fun i _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [objF_apply]
  · have h0 := hlin 1 0 (fun _ ↦ le_rfl) (by simp)
    have hs0 := objF_single (n := n) (x := 1) zero_le_one ⟨0, hn_pos⟩ 0
    simp only [Pi.single_zero, min_eq_right zero_le_one, mul_zero, sub_zero, mul_one] at hs0
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, sub_zero, mul_one] at h0
    have hPcard : (P.card : ℝ) = binomTwoReal (n + 1) :=
      h0.symm.trans (hs0.trans (nat_tri_eq_binomTwoReal n))
    have hcoeff : ∀ i : Fin n, ((P.filter fun p ↦ i ∈ Icc p.1 p.2).card : ℝ) =
        (((i.1 + 1) * (n - i.1) : ℕ) : ℝ) := fun i ↦ by
      have hsi := hlin 1 (Pi.single i 1)
        (fun k ↦ by by_cases h : k = i <;> simp [h]) (by simp)
      have hsi' := objF_single (n := n) (x := 1) zero_le_one i 1
      simp only [min_self, mul_one, h0.symm.trans hs0] at hsi hsi'
      rw [sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
        (fun h ↦ absurd (mem_univ i) h), Pi.single_eq_same, mul_one] at hsi
      linarith
    rw [hlin x v hv0 (hvw.trans hwx), hPcard, mul_comm _ x]
    congr 1; exact sum_congr rfl fun i _ ↦ by rw [hcoeff i]

private lemma m_zero_lambdaSet_lower_bound_and_eq_iff {n : ℕ} {x w : ℝ} {v : Fin n → ℝ}
    (hn : 1 ≤ n) (hwx : w ≤ x) (hv : v ∈ lambdaSet n w) :
    let valStar := x * binomTwoReal (n + 1) -
      w * (⌊((n : ℝ) + 1) / 2⌋ : ℝ) * (⌈((n : ℝ) + 1) / 2⌉ : ℝ)
    valStar ≤ objF x v ∧
      (objF x v = valStar ↔
        ∑ i, v i = w ∧ ∀ i : Fin n, v i ≠ 0 → IsMiddlePoint 1 n (i.1 + 1)) := by
  intro valStar
  rcases mem_lambdaSet_iff.mp hv with ⟨hv0, hvw⟩
  set M_nat : ℕ := ((n + 1) / 2) * ((n + 2) / 2)
  set M : ℝ := (⌊((n : ℝ) + 1) / 2⌋ : ℝ) * (⌈((n : ℝ) + 1) / 2⌉ : ℝ)
  have hM_eq : (M_nat : ℝ) = M := by
    dsimp [M_nat, M]
    rw [Nat.cast_mul, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      show n + 2 = (n + 1) + 1 by omega]
    exact nat_div_two_mul_eq_floor_mul_ceil (n + 1)
  have hM_pos : 0 < M := by
    rw [← hM_eq]; exact_mod_cast Nat.mul_pos (by omega : 0 < (n + 1) / 2) (by omega)
  let c : Fin n → ℝ := fun i ↦ (((i.1 + 1) * (n - i.1) : ℕ) : ℝ)
  have hc_le : ∀ i : Fin n, c i ≤ M := fun i ↦ by
    rw [← hM_eq]; dsimp [c, M_nat]
    have hle := middlePoint_mul_le (i_t := 0) (i_next := n + 1) (j := i.1 + 1)
      (by omega) (by omega)
    simpa only [Nat.sub_zero, show n + 1 - (i.1 + 1) = n - i.1 by omega] using
      (Nat.cast_le (α := ℝ)).mpr hle
  have hc_eq_iff : ∀ i : Fin n, c i = M ↔ IsMiddlePoint 1 n (i.1 + 1) := fun i ↦ by
    rw [← hM_eq]; dsimp [c, M_nat]; rw [Nat.cast_inj]
    have heq := middlePoint_mul_eq_iff (i_t := 0) (i_next := n + 1) (j := i.1 + 1)
      (by omega) (by omega)
    simpa only [Nat.sub_zero, zero_add, Nat.add_sub_cancel,
      show n + 1 - (i.1 + 1) = n - i.1 by omega] using heq
  have hdiff : objF x v - valStar =
      (∑ i : Fin n, (M - c i) * v i) + M * (w - ∑ i : Fin n, v i) := by
    rw [objF_eq_linear_of_mem_lambdaSet_of_le hwx hv]
    dsimp [valStar, c, M]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]; ring
  have hterm_nonneg : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ (M - c i) * v i :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hc_le i)) (hv0 i)
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (M - c i) * v i := sum_nonneg hterm_nonneg
  have hrem_nonneg : 0 ≤ M * (w - ∑ i : Fin n, v i) :=
    mul_nonneg hM_pos.le (sub_nonneg.mpr hvw)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨hsum_w, hsupp⟩ ↦ ?_⟩⟩
  · have hsum_w : ∑ i : Fin n, v i = w := by
      rcases mul_eq_zero.mp (by linarith : M * (w - ∑ i : Fin n, v i) = 0) with hM0 | hw_eq <;>
        linarith
    have hall_zero := (sum_eq_zero_iff_of_nonneg hterm_nonneg).mp
      (by linarith : ∑ i : Fin n, (M - c i) * v i = 0)
    refine ⟨hsum_w, fun i hvi ↦ (hc_eq_iff i).mp ?_⟩
    rcases mul_eq_zero.mp (hall_zero i (mem_univ i)) with hMc | hv0'
    · linarith
    · exact absurd hv0' hvi
  · have hs0 : ∑ i : Fin n, (M - c i) * v i = 0 := sum_eq_zero fun i _ ↦ by
      by_cases hvi : v i = 0
      · simp [hvi]
      · rw [(hc_eq_iff i).mpr (hsupp i hvi), sub_self, zero_mul]
    rw [← sub_eq_zero, hdiff, hs0, hsum_w, sub_self, mul_zero, add_zero]

/-- When `m = 0` (`1 ≤ n`, `0 < x`, `0 < w < x`), `Γ_{n + 1}(x, w)` is nonempty, equals the exact
set of minimizers of `objF x` over the discrete domain `Υ`, and attains minimum value
`x * binomTwoReal (n + 1) - w * ⌊(n + 1)/2⌋ * ⌈(n + 1)/2⌉`. -/
theorem combinatorial_min_m_eq_zero_upsilon {n : ℕ} {x w : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (hw0 : 0 < w) (hwx : w < x) :
    (gammaSet n x w (n + 1)).Nonempty ∧
      {v ∈ upsilonSet n x w | IsMinOn (objF x) (upsilonSet n x w) v} =
        gammaSet n x w (n + 1) ∧
      IsLeast (objF x '' upsilonSet n x w)
        (x * binomTwoReal (n + 1) -
          w * (⌊((n : ℝ) + 1) / 2⌋ : ℝ) * (⌈((n : ℝ) + 1) / 2⌉ : ℝ)) := by
  have hwn : w < (n : ℝ) * x :=
    hwx.trans_le (le_mul_of_one_le_left hx.le (Nat.one_le_cast.mpr hn))
  obtain ⟨j₀, hj₀⟩ := exists_isMiddlePoint hn
  let v₀ : Fin n → ℝ := fun i ↦ if i.1 + 1 = j₀ then w else 0
  have hv₀ : v₀ ∈ gammaSet n x w (n + 1) := (mem_gammaSet_succ_of_lt hn hx hwx).mpr ⟨j₀, hj₀, rfl⟩
  have hv₀_ups : v₀ ∈ upsilonSet n x w := gammaSet_subset_upsilonSet hx hw0 hv₀
  have hups_lam : upsilonSet n x w ⊆ lambdaSet n w :=
    (upsilonSet_subset_domains hx hw0.le hwn).2.2
  set valStar := x * binomTwoReal (n + 1) -
    w * (⌊((n : ℝ) + 1) / 2⌋ : ℝ) * (⌈((n : ℝ) + 1) / 2⌉ : ℝ)
  have hv₀_val : objF x v₀ = valStar :=
    objF_eq_of_mem_gammaSet_of_quotientM_eq_zero hx hw0 hwx hv₀
  have hlb : ∀ u ∈ upsilonSet n x w, valStar ≤ objF x u := fun u hu ↦
    (m_zero_lambdaSet_lower_bound_and_eq_iff hn hwx.le (hups_lam hu)).1
  refine ⟨⟨v₀, hv₀⟩, Set.Subset.antisymm ?_ ?_, ⟨⟨v₀, hv₀_ups, hv₀_val⟩, ?_⟩⟩
  · rintro v ⟨hv_ups, hv_min⟩
    have hv_eq : objF x v = valStar :=
      le_antisymm (hv₀_val ▸ isMinOn_iff.mp hv_min v₀ hv₀_ups) (hlb v hv_ups)
    have hsupp :=
      ((m_zero_lambdaSet_lower_bound_and_eq_iff hn hwx.le (hups_lam hv_ups)).2.mp hv_eq).2
    obtain ⟨j, hj1, hj2, rfl⟩ := eq_ite_of_mem_upsilonSet_of_lt hx hwx hv_ups
    let i₀ : Fin n := ⟨j - 1, by omega⟩
    have hi₀_ne : (if i₀.1 + 1 = j then w else 0) ≠ 0 := by
      simp [i₀, show j - 1 + 1 = j by omega, hw0.ne']
    have hmid : IsMiddlePoint 1 n j := by
      simpa only [i₀, show j - 1 + 1 = j by omega] using hsupp i₀ hi₀_ne
    exact (mem_gammaSet_succ_of_lt hn hx hwx).mpr ⟨j, hmid, rfl⟩
  · intro v hv
    exact ⟨gammaSet_subset_upsilonSet hx hw0 hv, isMinOn_iff.mpr fun u hu ↦
      (objF_eq_of_mem_gammaSet_of_quotientM_eq_zero hx hw0 hwx hv).trans_le (hlb u hu)⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hlb u hu

/-- When `m = 0` (`1 ≤ n`, `0 < x`, `0 < w < x`), `convexHull ℝ (gammaSet n x w (n + 1))` is the
exact set of minimizers of `objF x` over both `convexHull ℝ (upsilonSet n x w)` and the full
continuous budget simplex `lambdaSet n w`. -/
theorem combinatorial_min_m_eq_zero_convexHull {n : ℕ} {x w : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (hw0 : 0 < w) (hwx : w < x) :
    {v ∈ convexHull ℝ (upsilonSet n x w) |
        IsMinOn (objF x) (convexHull ℝ (upsilonSet n x w)) v} =
        convexHull ℝ (gammaSet n x w (n + 1)) ∧
      {v ∈ lambdaSet n w | IsMinOn (objF x) (lambdaSet n w) v} =
        convexHull ℝ (gammaSet n x w (n + 1)) := by
  have hwn : w < (n : ℝ) * x :=
    hwx.trans_le (le_mul_of_one_le_left hx.le (Nat.one_le_cast.mpr hn))
  obtain ⟨⟨v₀, hv₀⟩, _, _⟩ := combinatorial_min_m_eq_zero_upsilon hn hx hw0 hwx
  have hgam_ups : gammaSet n x w (n + 1) ⊆ upsilonSet n x w := gammaSet_subset_upsilonSet hx hw0
  have hups_lam : upsilonSet n x w ⊆ lambdaSet n w :=
    (upsilonSet_subset_domains hx hw0.le hwn).2.2
  have hconv_gam_ups : convexHull ℝ (gammaSet n x w (n + 1)) ⊆ convexHull ℝ (upsilonSet n x w) :=
    convexHull_mono hgam_ups
  have hconv_ups_lam : convexHull ℝ (upsilonSet n x w) ⊆ lambdaSet n w :=
    convexHull_min hups_lam (convex_lambdaSet n w)
  set valStar := x * binomTwoReal (n + 1) -
    w * (⌊((n : ℝ) + 1) / 2⌋ : ℝ) * (⌈((n : ℝ) + 1) / 2⌉ : ℝ)
  have hlb_lam : ∀ u ∈ lambdaSet n w, valStar ≤ objF x u := fun u hu ↦
    (m_zero_lambdaSet_lower_bound_and_eq_iff hn hwx.le hu).1
  have hv₀_conv_gam : v₀ ∈ convexHull ℝ (gammaSet n x w (n + 1)) := subset_convexHull ℝ _ hv₀
  have hv₀_val : objF x v₀ = valStar :=
    objF_eq_of_mem_gammaSet_of_quotientM_eq_zero hx hw0 hwx hv₀
  have hconv_gam_le : ∀ v ∈ convexHull ℝ (gammaSet n x w (n + 1)), objF x v ≤ valStar :=
    convexHull_min (fun u hu ↦ (objF_eq_of_mem_gammaSet_of_quotientM_eq_zero hx hw0 hwx hu).le)
      (convex_sublevel_objF x valStar)
  have hlam_min_sub :
      {v ∈ lambdaSet n w | IsMinOn (objF x) (lambdaSet n w) v} ⊆
        convexHull ℝ (gammaSet n x w (n + 1)) := by
    rintro v ⟨hv_lam, hv_min⟩
    rcases mem_lambdaSet_iff.mp hv_lam with ⟨hv0, _⟩
    have hv_eq : objF x v = valStar := le_antisymm
      (hv₀_val ▸ isMinOn_iff.mp hv_min v₀ (hconv_ups_lam (hconv_gam_ups hv₀_conv_gam)))
      (hlb_lam v hv_lam)
    obtain ⟨hsum_w, hsupp⟩ :=
      (m_zero_lambdaSet_lower_bound_and_eq_iff hn hwx.le hv_lam).2.mp hv_eq
    classical
    let Mset : Finset (Fin n) := univ.filter fun i : Fin n ↦ IsMiddlePoint 1 n (i.1 + 1)
    let e : Fin n → (Fin n → ℝ) := fun i k ↦ if k = i then w else 0
    have he_mem : ∀ i ∈ Mset, e i ∈ convexHull ℝ (gammaSet n x w (n + 1)) := fun i hi ↦ by
      apply subset_convexHull ℝ
      rw [mem_gammaSet_succ_of_lt hn hx hwx]
      exact ⟨i.1 + 1, (mem_filter.mp hi).2, funext fun k ↦ by simp [e, Fin.ext_iff]⟩
    have hv_outside : ∀ i : Fin n, i ∉ Mset → v i = 0 := fun i hi ↦ by
      by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, hsupp i hne⟩)
    have hsum_M : ∑ i ∈ Mset, v i = w := by
      rw [← hsum_w]; exact sum_subset (subset_univ Mset) fun i _ hi ↦ hv_outside i hi
    have hw_sum : ∑ i ∈ Mset, (v i / w) = 1 := by
      simp only [div_eq_mul_inv, ← sum_mul, hsum_M, mul_inv_cancel₀ hw0.ne']
    have hv_comb : ∑ i ∈ Mset, (v i / w) • e i = v := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
      by_cases hk : k ∈ Mset
      · rw [sum_eq_single k (fun i _ hik ↦ ?_) (fun h ↦ absurd hk h)]
        · simp [div_mul_cancel₀ _ hw0.ne']
        · split_ifs with hki
          · exact absurd hki.symm hik
          · ring
      · rw [sum_eq_zero (fun i hi ↦ ?_), hv_outside k hk]
        split_ifs with hki
        · exact absurd (hki ▸ hi) hk
        · ring
    rw [← hv_comb]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ ↦ div_nonneg (hv0 i) hw0.le) hw_sum he_mem
  have hconv_gam_min_lam :
      convexHull ℝ (gammaSet n x w (n + 1)) ⊆
        {v ∈ lambdaSet n w | IsMinOn (objF x) (lambdaSet n w) v} := fun v hv ↦
    ⟨hconv_ups_lam (hconv_gam_ups hv),
      isMinOn_iff.mpr fun u hu ↦ (hconv_gam_le v hv).trans (hlb_lam u hu)⟩
  refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm hlam_min_sub hconv_gam_min_lam⟩
  · rintro v ⟨hv_conv, hv_min⟩
    apply hlam_min_sub
    have hv_eq : objF x v = valStar := le_antisymm
      (hv₀_val ▸ isMinOn_iff.mp hv_min v₀ (hconv_gam_ups hv₀_conv_gam))
      (hlb_lam v (hconv_ups_lam hv_conv))
    exact ⟨hconv_ups_lam hv_conv, isMinOn_iff.mpr fun u hu ↦ hv_eq.trans_le (hlb_lam u hu)⟩
  · intro v hv
    exact ⟨hconv_gam_ups hv, isMinOn_iff.mpr fun u hu ↦
      (hconv_gam_le v hv).trans (hlb_lam u (hconv_ups_lam hu))⟩

/-! ### Part 2 (`m ≥ 1`): Gap Reduction, Parity Unimodality, Admissibility, and `r = 0` -/

/-- Every discrete candidate `v ∈ upsilonSet n x w` (`m ≥ 1`) has objective bounded below by
`objA n m x r δ` for an admissible maximum gap `δ ∈ [tauU n m, n + 1 - m]`. -/
theorem exists_admissible_gap_objA_le_objF {n : ℕ} {x w : ℝ} {v : Fin n → ℝ}
    (hx : 0 < x) (hw0 : 0 < w) (hm : 1 ≤ quotientM x w) (hv : v ∈ upsilonSet n x w) :
    ∃ δ ∈ Icc (tauU n (quotientM x w)) (n + 1 - quotientM x w),
      objA n (quotientM x w) x (remainderR x w) δ ≤ objF x v := by
  let m := quotientM x w
  let r := remainderR x w
  have hr0 : 0 ≤ r := zero_le_remainderR hx hw0.le
  have hrx : r < x := remainderR_lt_x hx
  obtain ⟨Δ, t, j, hpos, hsum, hj1, hj2, rfl⟩ := exists_gammaVec_of_mem_upsilonSet hx hv
  obtain ⟨tmax, _, hmax⟩ := exists_max_image univ Δ univ_nonempty
  let δ := Δ tmax
  have htau_le : tauU n m ≤ δ := by
    rw [tauU_apply, Nat.ceil_le, div_le_iff₀ (by positivity)]
    have hc : ((n + 1 : ℕ) : ℝ) ≤ (((m + 1) * δ : ℕ) : ℝ) := by
      exact_mod_cast (hsum ▸ (sum_le_sum fun k _ ↦ hmax k (mem_univ k)).trans (by simp [m, δ]))
    push_cast at hc; linarith
  have hδ_upper : δ ≤ n + 1 - m := by
    have h1 := add_sum_erase univ Δ (mem_univ tmax)
    have h2 : m ≤ ∑ k ∈ univ.erase tmax, Δ k :=
      (by simp [m] : m = ∑ _ ∈ univ.erase tmax, 1).trans_le (sum_le_sum fun k _ ↦ hpos k)
    dsimp [δ]; omega
  refine ⟨δ, mem_Icc.mpr ⟨htau_le, hδ_upper⟩, ?_⟩
  change objA n m x r δ ≤ objF x (gammaVec x r Δ j)
  rw [objF_gammaVec hx hr0 hrx hpos hsum t hj1 hj2, objA_apply]
  have hs_card : (univ.erase tmax).card = m := by simp [card_erase_of_mem (mem_univ tmax), m]
  have hs_ne : (univ.erase tmax).Nonempty := card_pos.mp (by omega)
  have hs_sum : ∑ k ∈ univ.erase tmax, Δ k = n + 1 - δ := by
    have := add_sum_erase univ Δ (mem_univ tmax); dsimp [δ]; omega
  have hturan : hFunc m (n + 1 - δ) + (δ : ℝ) * ((δ : ℝ) - 1) / 2 ≤
      ∑ k : Fin (m + 1), binomTwoReal (Δ k) := by
    rw [← add_sum_erase univ _ (mem_univ tmax), hFunc_apply]
    have h1 := turan_binomTwoReal_le_sum hs_ne Δ hs_card hs_sum
    have h2 : binomTwoReal δ = (δ : ℝ) * ((δ : ℝ) - 1) / 2 := binomTwoReal_def δ
    dsimp [δ] at h2 ⊢; linarith
  have hps_next : gammaPartialSum Δ (t.1 + 1) = gammaPartialSum Δ t.1 + Δ t :=
    gammaPartialSum_succ Δ t.2
  have hj2' : j ≤ gammaPartialSum Δ (t.1 + 1) - 1 := hps_next ▸ hj2
  have hmid_nat : (j - gammaPartialSum Δ t.1) * (gammaPartialSum Δ (t.1 + 1) - j) ≤
      (δ / 2) * ((δ + 1) / 2) := by
    have hle1 := middlePoint_mul_le hj1 hj2'
    rw [hps_next, Nat.add_sub_cancel_left] at hle1
    have hle_max : Δ t ≤ δ := hmax t (mem_univ t)
    rw [hps_next]
    exact hle1.trans (Nat.mul_le_mul (Nat.div_le_div_right hle_max)
      (Nat.div_le_div_right (Nat.add_le_add_right hle_max 1)))
  have hmid_real : ((j : ℝ) - gammaPartialSum Δ t.1) * (gammaPartialSum Δ (t.1 + 1) - j) ≤
      (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ) := by
    rw [← nat_div_two_mul_eq_floor_mul_ceil δ]
    have hc : (((j - gammaPartialSum Δ t.1) * (gammaPartialSum Δ (t.1 + 1) - j) : ℕ) : ℝ) ≤
        (((δ / 2) * ((δ + 1) / 2) : ℕ) : ℝ) := by exact_mod_cast hmid_nat
    have hj_le_next : j ≤ gammaPartialSum Δ (t.1 + 1) := by omega
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hj_le_next] at hc
  linarith [mul_le_mul_of_nonneg_left hturan hx.le, mul_le_mul_of_nonneg_left hmid_real hr0]

private lemma objA_add_two_mul_le {n m : ℕ} {x r : ℝ} (hm : 1 ≤ m) (k q : ℕ)
    (hub : k + 2 * q ≤ n + 1) (hneg : ∀ i < q, phiFunc n m x r (k + 2 * i) ≤ 0) :
    objA n m x r (k + 2 * q) ≤ objA n m x r k := by
  induction q with
  | zero => simp
  | succ q ih =>
    have ih' := ih (by omega) (fun i hi ↦ hneg i (by omega))
    have hstep := objA_add_two_sub (n := n) (x := x) (r := r) hm (δ := k + 2 * q) (by omega)
    have hphi := hneg q (by omega)
    rw [show k + 2 * (q + 1) = k + 2 * q + 2 by ring]
    linarith

private lemma objA_lt_add_two_mul {n m : ℕ} {x r : ℝ} (hm : 1 ≤ m) (hx : 0 < x) (hrx : r < x)
    (d q : ℕ) (hq1 : 1 ≤ q) (hub : d + 2 * q ≤ n + 1) (hpos : 0 < phiFunc n m x r d) :
    objA n m x r d < objA n m x r (d + 2 * q) := by
  induction q, hq1 using Nat.le_induction with
  | base =>
    rw [Nat.mul_one]
    have hstep := objA_add_two_sub (n := n) (x := x) (r := r) hm (δ := d) (by omega)
    linarith
  | succ q _ ih =>
    have ih' := ih (by omega)
    have hstep := objA_add_two_sub (n := n) (x := x) (r := r) hm (δ := d + 2 * q) (by omega)
    have hphi : 0 < phiFunc n m x r (d + 2 * q) :=
      hpos.trans_le ((strictMono_phiFunc hm hx hrx).monotone (by omega))
    rw [show d + 2 * (q + 1) = d + 2 * q + 2 by ring]
    linarith

private lemma objA_parity_unimodal {n m d k : ℕ} {x r : ℝ}
    (hm : 1 ≤ m) (hx : 0 < x) (hrx : r < x)
    (hd_le : d ≤ n + 1) (hk1 : 1 ≤ k) (hk_le : k ≤ n + 1) (hpar : k % 2 = d % 2)
    (hpos : 0 < phiFunc n m x r d)
    (hbelow : ∀ s, 1 ≤ s → s < d → s % 2 = d % 2 → phiFunc n m x r s ≤ 0) :
    objA n m x r d ≤ objA n m x r k ∧ (d < k → objA n m x r d < objA n m x r k) := by
  rcases le_or_gt k d with hkd | hdk
  · refine ⟨?_, fun hlt ↦ absurd hlt (not_lt_of_ge hkd)⟩
    have hd_eq : d = k + 2 * ((d - k) / 2) := by omega
    rw [hd_eq]
    exact objA_add_two_mul_le hm k ((d - k) / 2) (by omega)
      (fun i hi ↦ hbelow (k + 2 * i) (by omega) (by omega) (by omega))
  · have hk_eq : k = d + 2 * ((k - d) / 2) := by omega
    have hlt : objA n m x r d < objA n m x r k := by
      rw [hk_eq]
      exact objA_lt_add_two_mul hm hx hrx d ((k - d) / 2) (by omega) (by omega) hpos
    exact ⟨hlt.le, fun _ ↦ hlt⟩

/-- `deltaOdd n m x r` belongs to `Set.Icc 1 (n + 1 - m)`, minimizes `objA n m x r` over all odd
integers in `Set.Icc 1 (n + 1)`, and strictly beats every larger odd integer in
`Set.Icc 1 (n + 1)`. -/
theorem isMinOn_objA_deltaOdd {n m : ℕ} {x r : ℝ}
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) (hrx : r < x) :
    deltaOdd n m x r ∈ Set.Icc 1 (n + 1 - m) ∧
      Odd (deltaOdd n m x r) ∧
      IsMinOn (objA n m x r) {δ ∈ Set.Icc 1 (n + 1) | Odd δ} (deltaOdd n m x r) ∧
      ∀ k ∈ Set.Icc 1 (n + 1), Odd k → deltaOdd n m x r < k →
        objA n m x r (deltaOdd n m x r) < objA n m x r k := by
  obtain ⟨⟨⟨hodd, hpos⟩, hmin⟩, hle_sub⟩ := isLeast_deltaOdd hm hmn hx hrx
  have hd1 : 1 ≤ deltaOdd n m x r := by rcases hodd with ⟨q, hq⟩; omega
  have hd_ub : deltaOdd n m x r ≤ n + 1 := hle_sub.trans (Nat.sub_le _ _)
  have hbelow : ∀ s, 1 ≤ s → s < deltaOdd n m x r → s % 2 = deltaOdd n m x r % 2 →
      phiFunc n m x r s ≤ 0 := fun s _ hsd hsp ↦ by
    by_contra hgt; push Not at hgt
    exact not_le_of_gt hsd (hmin ⟨Nat.odd_iff.mpr (hsp.trans (Nat.odd_iff.mp hodd)), hgt⟩)
  refine ⟨⟨hd1, hle_sub⟩, hodd, isMinOn_iff.mpr fun k ⟨⟨hk1, hk2⟩, hk_odd⟩ ↦ ?_,
    fun k ⟨hk1, hk2⟩ hk_odd hdk ↦ ?_⟩
  · exact (objA_parity_unimodal hm hx hrx hd_ub hk1 hk2
      ((Nat.odd_iff.mp hk_odd).trans (Nat.odd_iff.mp hodd).symm) hpos hbelow).1
  · exact (objA_parity_unimodal hm hx hrx hd_ub hk1 hk2
      ((Nat.odd_iff.mp hk_odd).trans (Nat.odd_iff.mp hodd).symm) hpos hbelow).2 hdk

/-- `deltaEven n m x r` belongs to `Set.Icc 1 (n + 1 - m)`, minimizes `objA n m x r` over all even
integers in `Set.Icc 1 (n + 1)`, and strictly beats every larger even integer in
`Set.Icc 1 (n + 1)`. -/
theorem isMinOn_objA_deltaEven {n m : ℕ} {x r : ℝ}
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) (hrx : r < x) :
    deltaEven n m x r ∈ Set.Icc 1 (n + 1 - m) ∧
      Even (deltaEven n m x r) ∧
      IsMinOn (objA n m x r) {δ ∈ Set.Icc 1 (n + 1) | Even δ} (deltaEven n m x r) ∧
      ∀ k ∈ Set.Icc 1 (n + 1), Even k → deltaEven n m x r < k →
        objA n m x r (deltaEven n m x r) < objA n m x r k := by
  obtain ⟨⟨⟨hd0, heven, hpos⟩, hmin⟩, hle_sub⟩ := isLeast_deltaEven hm hmn hx hrx
  have hd_ub : deltaEven n m x r ≤ n + 1 := hle_sub.trans (Nat.sub_le _ _)
  have hbelow : ∀ s, 1 ≤ s → s < deltaEven n m x r → s % 2 = deltaEven n m x r % 2 →
      phiFunc n m x r s ≤ 0 := fun s hs1 hsd hsp ↦ by
    by_contra hgt; push Not at hgt
    exact not_le_of_gt hsd (hmin ⟨hs1, Nat.even_iff.mpr (hsp.trans (Nat.even_iff.mp heven)), hgt⟩)
  refine ⟨⟨hd0, hle_sub⟩, heven, isMinOn_iff.mpr fun k ⟨⟨hk1, hk2⟩, hk_ev⟩ ↦ ?_,
    fun k ⟨hk1, hk2⟩ hk_ev hdk ↦ ?_⟩
  · exact (objA_parity_unimodal hm hx hrx hd_ub hk1 hk2
      ((Nat.even_iff.mp hk_ev).trans (Nat.even_iff.mp heven).symm) hpos hbelow).1
  · exact (objA_parity_unimodal hm hx hrx hd_ub hk1 hk2
      ((Nat.even_iff.mp hk_ev).trans (Nat.even_iff.mp heven).symm) hpos hbelow).2 hdk

/-- Both `deltaStar n m x r` and `printedDeltaStar n m x r` belong to `Set.Icc 1 (n + 1 - m)` and
globally minimize `objA n m x r` on `Set.Icc 1 (n + 1)` with common minimum value
`min (objA n m x r (deltaOdd n m x r)) (objA n m x r (deltaEven n m x r))`. -/
theorem isMinOn_objA_deltaStar_and_printedDeltaStar {n m : ℕ} {x r : ℝ}
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) (hrx : r < x) :
    deltaStar n m x r ∈ Set.Icc 1 (n + 1 - m) ∧
      printedDeltaStar n m x r ∈ Set.Icc 1 (n + 1 - m) ∧
      IsMinOn (objA n m x r) (Set.Icc 1 (n + 1)) (deltaStar n m x r) ∧
      IsMinOn (objA n m x r) (Set.Icc 1 (n + 1)) (printedDeltaStar n m x r) ∧
      objA n m x r (deltaStar n m x r) =
        min (objA n m x r (deltaOdd n m x r)) (objA n m x r (deltaEven n m x r)) ∧
      objA n m x r (printedDeltaStar n m x r) =
        min (objA n m x r (deltaOdd n m x r)) (objA n m x r (deltaEven n m x r)) := by
  obtain ⟨hd1_mem, _, hd1_min, _⟩ := isMinOn_objA_deltaOdd hm hmn hx hrx
  obtain ⟨hd2_mem, _, hd2_min, _⟩ := isMinOn_objA_deltaEven hm hmn hx hrx
  have hds_mem : deltaStar n m x r ∈ Set.Icc 1 (n + 1 - m) := by
    rw [deltaStar_def]
    split_ifs
    · exact hd1_mem
    · exact hd2_mem
    · exact max_rec' (· ∈ Set.Icc 1 (n + 1 - m)) hd1_mem hd2_mem
  have hpds_mem : printedDeltaStar n m x r ∈ Set.Icc 1 (n + 1 - m) := by
    rw [printedDeltaStar_def]; split_ifs; exacts [hd1_mem, hd2_mem]
  have hds_val : objA n m x r (deltaStar n m x r) =
      min (objA n m x r (deltaOdd n m x r)) (objA n m x r (deltaEven n m x r)) := by
    rw [deltaStar_def]
    split_ifs with h1 h2
    · exact (min_eq_left h1.le).symm
    · exact (min_eq_right h2.le).symm
    · have heq : objA n m x r (deltaOdd n m x r) = objA n m x r (deltaEven n m x r) := by linarith
      rcases max_choice (deltaOdd n m x r) (deltaEven n m x r) with hmax | hmax <;>
        rw [hmax, heq, min_self]
  have hpds_val : objA n m x r (printedDeltaStar n m x r) =
      min (objA n m x r (deltaOdd n m x r)) (objA n m x r (deltaEven n m x r)) := by
    rw [printedDeltaStar_def]
    split_ifs with h1
    · exact (min_eq_left h1.le).symm
    · exact (min_eq_right (not_lt.mp h1)).symm
  have hmin_le : ∀ k ∈ Set.Icc 1 (n + 1),
      min (objA n m x r (deltaOdd n m x r)) (objA n m x r (deltaEven n m x r)) ≤
        objA n m x r k := fun k hk ↦ by
    rcases Nat.even_or_odd k with hev | hodd
    · exact (min_le_right _ _).trans (isMinOn_iff.mp hd2_min k ⟨hk, hev⟩)
    · exact (min_le_left _ _).trans (isMinOn_iff.mp hd1_min k ⟨hk, hodd⟩)
  exact ⟨hds_mem, hpds_mem,
    isMinOn_iff.mpr fun k hk ↦ hds_val.trans_le (hmin_le k hk),
    isMinOn_iff.mpr fun k hk ↦ hpds_val.trans_le (hmin_le k hk),
    hds_val, hpds_val⟩

private lemma lt_tauU_iff_le_div {n m δ : ℕ} (hm : 1 ≤ m) (hδn : δ ≤ n) :
    δ < tauU n m ↔ δ ≤ (n - δ) / m := by
  have hm0 : 0 < m := by omega
  have h1 : δ < tauU n m ↔ δ * (m + 1) ≤ n := by
    rw [tauU_apply]
    constructor
    · intro hlt
      have hnot : ¬ (((n : ℝ) + 1) / ((m : ℝ) + 1) ≤ (δ : ℝ)) :=
        fun hle ↦ not_le_of_gt hlt (Nat.ceil_le.mpr hle)
      push Not at hnot
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hnot
      have hnat : δ * (m + 1) < n + 1 := by exact_mod_cast hmul
      omega
    · intro hle
      rw [Nat.lt_ceil, lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have hnat : δ * (m + 1) < n + 1 := by omega
      exact_mod_cast hnat
  rw [h1, Nat.le_div_iff_mul_le hm0]
  have : δ * (m + 1) = δ * m + δ := by ring
  omega

private lemma objA_succ_sub_eq_nat_div {n m δ : ℕ} {x r : ℝ} (hm : 1 ≤ m) (hδn : δ ≤ n) :
    objA n m x r (δ + 1) - objA n m x r δ =
      x * ((δ : ℝ) - (((n - δ) / m : ℕ) : ℝ)) -
        r * ((if Odd δ then (δ : ℝ) + 1 else (δ : ℝ)) / 2) := by
  rw [objA_succ_sub hm hδn, floor_nat_sub_div_eq hm hδn, Int.cast_natCast]
  split_ifs <;> ring

/-- For positive remainder `0 < r < x`, `objA n m x r` is strictly decreasing up to `tauU n m`, so
both `deltaStar` and `printedDeltaStar` satisfy the lower admissibility bound `tauU n m ≤ ·`. -/
theorem tauU_le_deltaStar_and_printedDeltaStar_of_pos {n m : ℕ} {x r : ℝ}
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) (hr0 : 0 < r) (hrx : r < x) :
    tauU n m ≤ deltaStar n m x r ∧ tauU n m ≤ printedDeltaStar n m x r := by
  have htau2 : 2 ≤ tauU n m := two_le_tauU_of_lt hmn
  have htau_ub : tauU n m ≤ n + 1 - m := tauU_le_sub_add_one hmn
  have hstrict_step : ∀ δ : ℕ, 1 ≤ δ → δ < tauU n m →
      objA n m x r (δ + 1) < objA n m x r δ := fun δ hδ1 hδ_lt ↦ by
    have hδn : δ ≤ n := by omega
    have hdiv : ((δ : ℝ) - (((n - δ) / m : ℕ) : ℝ)) ≤ 0 :=
      sub_nonpos.mpr (Nat.cast_le.mpr ((lt_tauU_iff_le_div hm hδn).mp hδ_lt))
    have hpar_pos : 0 < (if Odd δ then (δ : ℝ) + 1 else (δ : ℝ)) / 2 := by
      have : (1 : ℝ) ≤ δ := Nat.one_le_cast.mpr hδ1
      split_ifs <;> linarith
    have hdiff := objA_succ_sub_eq_nat_div (x := x) (r := r) hm hδn
    linarith [mul_nonpos_of_nonneg_of_nonpos hx.le hdiv, mul_pos hr0 hpar_pos]
  have htau_lt_below : ∀ k : ℕ, 1 ≤ k → k < tauU n m →
      objA n m x r (tauU n m) < objA n m x r k := by
    intro k hk1 hk_lt
    obtain ⟨q, hq1, hq⟩ : ∃ q, 1 ≤ q ∧ tauU n m = k + q :=
      ⟨tauU n m - k, by omega, by omega⟩
    induction q, hq1 using Nat.le_induction generalizing k with
    | base => rw [hq]; exact hstrict_step k hk1 (by omega)
    | succ q _ ih =>
      exact (ih (k := k + 1) (by omega) (by omega) (by omega)).trans
        (hstrict_step k hk1 (by omega))
  obtain ⟨hds_mem, hpds_mem, hds_min, hpds_min, _, _⟩ :=
    isMinOn_objA_deltaStar_and_printedDeltaStar hm hmn hx hrx
  have htau_mem : tauU n m ∈ Set.Icc 1 (n + 1) := ⟨by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact (htau_lt_below _ hds_mem.1 (lt_of_not_ge hlt)).not_ge
      (isMinOn_iff.mp hds_min _ htau_mem)
  · by_contra hlt
    exact (htau_lt_below _ hpds_mem.1 (lt_of_not_ge hlt)).not_ge
      (isMinOn_iff.mp hpds_min _ htau_mem)

/-- Arithmetic identity `⌈(n + 1)/(m + 1)⌉ = 1 + ⌊n / (m + 1)⌋`. -/
theorem tauU_eq_one_add_div (n m : ℕ) : tauU n m = 1 + n / (m + 1) := by
  have hne : 1 + n / (m + 1) ≠ 0 := (Nat.add_pos_left Nat.zero_lt_one _).ne'
  rw [tauU_apply, Nat.ceil_eq_iff hne]
  have h1 : (n / (m + 1)) * (m + 1) ≤ n := Nat.div_mul_le_self n (m + 1)
  have h2 : n < (m + 1) * (n / (m + 1) + 1) := Nat.lt_mul_div_succ n (Nat.succ_pos m)
  constructor
  · rw [Nat.add_sub_cancel_left, lt_div_iff₀ (by positivity)]
    have hc : (((n / (m + 1)) * (m + 1) : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le h1
    push_cast at hc ⊢; linarith
  · rw [div_le_iff₀ (by positivity)]
    have hc : ((n + 1 : ℕ) : ℝ) ≤ (((1 + n / (m + 1)) * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show n + 1 ≤ (1 + n / (m + 1)) * (m + 1) by
        rw [Nat.add_comm 1, Nat.mul_comm]; exact h2)
    push_cast at hc ⊢; linarith

/-- At zero remainder `r = 0` (`1 ≤ m < n`, `0 < x`), the repaired selector satisfies
`deltaStar n m x 0 = tauU n m = 1 + n / (m + 1)`. -/
theorem deltaStar_zero_remainder {n m : ℕ} {x : ℝ} (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) :
    deltaStar n m x 0 = tauU n m ∧ tauU n m = 1 + n / (m + 1) := by
  refine ⟨?_, tauU_eq_one_add_div n m⟩
  set τ := tauU n m
  have hτ2 : 2 ≤ τ := two_le_tauU_of_lt hmn
  have hτ_ub : τ ≤ n + 1 - m := tauU_le_sub_add_one hmn
  have hstep0 : ∀ δ : ℕ, δ ≤ n →
      objA n m x 0 (δ + 1) - objA n m x 0 δ = x * ((δ : ℝ) - (((n - δ) / m : ℕ) : ℝ)) :=
    fun δ hδn ↦ by simpa using objA_succ_sub_eq_nat_div (x := x) (r := 0) hm hδn
  have hdec_strict : ∀ δ : ℕ, 1 ≤ δ → δ < τ - 1 → objA n m x 0 (δ + 1) < objA n m x 0 δ := by
    intro δ _ hδ_lt
    have hle1 : δ + 1 ≤ (n - (δ + 1)) / m := (lt_tauU_iff_le_div hm (by omega)).mp (by omega)
    have hle2 : (n - (δ + 1)) / m ≤ (n - δ) / m := Nat.div_le_div_right (by omega)
    have hlt_div : ((δ : ℝ) - (((n - δ) / m : ℕ) : ℝ)) < 0 :=
      sub_neg.mpr (Nat.cast_lt.mpr (by omega))
    have := hstep0 δ (by omega)
    nlinarith
  have hbelow_τ1 : ∀ k : ℕ, 1 ≤ k → k < τ - 1 → objA n m x 0 (τ - 1) < objA n m x 0 k := by
    intro k hk1 hk_lt
    obtain ⟨q, hq1, hq⟩ : ∃ q, 1 ≤ q ∧ τ - 1 = k + q := ⟨τ - 1 - k, by omega, by omega⟩
    induction q, hq1 using Nat.le_induction generalizing k with
    | base => rw [hq]; exact hdec_strict k hk1 (by omega)
    | succ q _ ih =>
      exact (ih (k := k + 1) (by omega) (by omega) (by omega)).trans
        (hdec_strict k hk1 (by omega))
  have hτ_le_τ1 : objA n m x 0 τ ≤ objA n m x 0 (τ - 1) := by
    have hle_div : τ - 1 ≤ (n - (τ - 1)) / m :=
      (lt_tauU_iff_le_div hm (by omega)).mp (by omega : τ - 1 < τ)
    have hnonpos : ((τ - 1 : ℕ) : ℝ) - (((n - (τ - 1)) / m : ℕ) : ℝ) ≤ 0 :=
      sub_nonpos.mpr (Nat.cast_le.mpr hle_div)
    have hst := hstep0 (τ - 1) (by omega)
    rw [show τ - 1 + 1 = τ by omega] at hst
    nlinarith
  have hinc_strict : ∀ δ : ℕ, τ ≤ δ → δ ≤ n → objA n m x 0 δ < objA n m x 0 (δ + 1) := by
    intro δ hτδ hδn
    have hgt_div : (n - δ) / m < δ :=
      not_le.mp ((lt_tauU_iff_le_div hm hδn).not.mp (not_lt.mpr hτδ))
    have hpos_div : 0 < (δ : ℝ) - (((n - δ) / m : ℕ) : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr hgt_div)
    have := hstep0 δ hδn
    nlinarith
  have habove_τ : ∀ k : ℕ, τ < k → k ≤ n + 1 → objA n m x 0 τ < objA n m x 0 k := by
    intro k hτk hk_ub
    obtain ⟨q, hq1, rfl⟩ : ∃ q, 1 ≤ q ∧ k = τ + q := ⟨k - τ, by omega, by omega⟩
    induction q, hq1 using Nat.le_induction with
    | base => exact hinc_strict τ le_rfl (by omega)
    | succ q _ ih =>
      exact (ih (by omega) (by omega)).trans (hinc_strict (τ + q) (by omega) (by omega))
  have hother_gt : ∀ k ∈ Set.Icc 1 (n + 1), k ≠ τ - 1 → k ≠ τ →
      objA n m x 0 τ < objA n m x 0 k ∧
        (objA n m x 0 τ = objA n m x 0 (τ - 1) → objA n m x 0 (τ - 1) < objA n m x 0 k) := by
    intro k ⟨hk1, hk2⟩ hne1 hne2
    by_cases hlt : k < τ - 1
    · have hb := hbelow_τ1 k hk1 hlt
      exact ⟨hτ_le_τ1.trans_lt hb, fun _ ↦ hb⟩
    · have ha := habove_τ k (by omega) hk2
      exact ⟨ha, fun heq ↦ heq ▸ ha⟩
  obtain ⟨hd1_mem, hd1_odd, hd1_min, _⟩ := isMinOn_objA_deltaOdd (r := 0) hm hmn hx hx
  obtain ⟨hd2_mem, hd2_ev, hd2_min, _⟩ := isMinOn_objA_deltaEven (r := 0) hm hmn hx hx
  have hd1_Icc : deltaOdd n m x 0 ∈ Set.Icc 1 (n + 1) :=
    ⟨hd1_mem.1, hd1_mem.2.trans (Nat.sub_le _ _)⟩
  have hd2_Icc : deltaEven n m x 0 ∈ Set.Icc 1 (n + 1) :=
    ⟨hd2_mem.1, hd2_mem.2.trans (Nat.sub_le _ _)⟩
  have hτ_Icc : τ ∈ Set.Icc 1 (n + 1) := ⟨by omega, hτ_ub.trans (Nat.sub_le _ _)⟩
  have hτ1_Icc : τ - 1 ∈ Set.Icc 1 (n + 1) := ⟨by omega, (Nat.sub_le τ 1).trans hτ_Icc.2⟩
  rcases Nat.even_or_odd τ with hτ_ev | hτ_odd
  · have hτ1_odd : Odd (τ - 1) := by rcases hτ_ev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    have hd2_eq : deltaEven n m x 0 = τ := by
      by_contra hne
      have hne1 : deltaEven n m x 0 ≠ τ - 1 :=
        fun h ↦ (Nat.not_odd_iff_even.mpr hd2_ev) (h ▸ hτ1_odd)
      exact ((hother_gt _ hd2_Icc hne1 hne).1).not_ge
        (isMinOn_iff.mp hd2_min τ ⟨hτ_Icc, hτ_ev⟩)
    rcases lt_or_eq_of_le hτ_le_τ1 with hlt_τ | heq_τ
    · have hd1_gt : objA n m x 0 τ < objA n m x 0 (deltaOdd n m x 0) := by
        by_cases h1 : deltaOdd n m x 0 = τ - 1
        · exact h1 ▸ hlt_τ
        · have h2 : deltaOdd n m x 0 ≠ τ :=
            fun h ↦ (Nat.not_odd_iff_even.mpr hτ_ev) (h ▸ hd1_odd)
          exact (hother_gt _ hd1_Icc h1 h2).1
      rw [deltaStar_def, hd2_eq]; split_ifs <;> linarith
    · have hd1_eq : deltaOdd n m x 0 = τ - 1 := by
        by_contra hne1
        have hne2 : deltaOdd n m x 0 ≠ τ :=
          fun h ↦ (Nat.not_odd_iff_even.mpr hτ_ev) (h ▸ hd1_odd)
        exact ((hother_gt _ hd1_Icc hne1 hne2).2 heq_τ).not_ge
          (isMinOn_iff.mp hd1_min (τ - 1) ⟨hτ1_Icc, hτ1_odd⟩)
      rw [deltaStar_def, hd1_eq, hd2_eq]
      split_ifs
      · linarith
      · linarith
      · exact max_eq_right (Nat.sub_le τ 1)
  · have hτ1_ev : Even (τ - 1) := by rcases hτ_odd with ⟨q, hq⟩; exact ⟨q, by omega⟩
    have hd1_eq : deltaOdd n m x 0 = τ := by
      by_contra hne
      have hne1 : deltaOdd n m x 0 ≠ τ - 1 :=
        fun h ↦ (Nat.not_odd_iff_even.mpr hτ1_ev) (h ▸ hd1_odd)
      exact ((hother_gt _ hd1_Icc hne1 hne).1).not_ge
        (isMinOn_iff.mp hd1_min τ ⟨hτ_Icc, hτ_odd⟩)
    rcases lt_or_eq_of_le hτ_le_τ1 with hlt_τ | heq_τ
    · have hd2_gt : objA n m x 0 τ < objA n m x 0 (deltaEven n m x 0) := by
        by_cases h1 : deltaEven n m x 0 = τ - 1
        · exact h1 ▸ hlt_τ
        · have h2 : deltaEven n m x 0 ≠ τ :=
            fun h ↦ (Nat.not_odd_iff_even.mpr hd2_ev) (h ▸ hτ_odd)
          exact (hother_gt _ hd2_Icc h1 h2).1
      rw [deltaStar_def, hd1_eq]; split_ifs; linarith
    · have hd2_eq : deltaEven n m x 0 = τ - 1 := by
        by_contra hne1
        have hne2 : deltaEven n m x 0 ≠ τ :=
          fun h ↦ (Nat.not_odd_iff_even.mpr hd2_ev) (h ▸ hτ_odd)
        exact ((hother_gt _ hd2_Icc hne1 hne2).2 heq_τ).not_ge
          (isMinOn_iff.mp hd2_min (τ - 1) ⟨hτ1_Icc, hτ1_ev⟩)
      rw [deltaStar_def, hd1_eq, hd2_eq]
      split_ifs
      · linarith
      · linarith
      · exact max_eq_left (Nat.sub_le τ 1)

/-- Admissibility `tauU n m ≤ deltaStar n m x r ≤ n + 1 - m` across the entire residual range
`0 ≤ r < x` (`1 ≤ m < n`, `0 < x`). -/
theorem tauU_le_deltaStar {n m : ℕ} {x r : ℝ}
    (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) (hr0 : 0 ≤ r) (hrx : r < x) :
    tauU n m ≤ deltaStar n m x r ∧ deltaStar n m x r ≤ n + 1 - m := by
  have hub := (isMinOn_objA_deltaStar_and_printedDeltaStar hm hmn hx hrx).1.2
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact ⟨(deltaStar_zero_remainder hm hmn hx).1.ge, hub⟩
  · exact ⟨(tauU_le_deltaStar_and_printedDeltaStar_of_pos hm hmn hx hr_pos hrx).1, hub⟩

/-- Tie-break counterexample at `n = 4, x = 1, w = 1` (`m = 1, r = 0`): `δ₁ = 3` and `δ₂ = 2` tie
at `A(3) = 4 = A(2)`, so `printedDeltaStar` selects `2 ≠ 3 = τ_u(4, 1)` with `Γ_2 = ∅`, whereas
`deltaStar` selects `3` with `Γ_3` nonempty. -/
theorem printedDeltaStar_counterexample_zero_remainder :
    quotientM 1 1 = 1 ∧ remainderR 1 1 = 0 ∧ tauU 4 1 = 3 ∧
      deltaOdd 4 1 1 0 = 3 ∧ deltaEven 4 1 1 0 = 2 ∧
      objA 4 1 1 0 3 = 4 ∧ objA 4 1 1 0 2 = 4 ∧
      printedDeltaStar 4 1 1 0 = 2 ∧ printedDeltaStar 4 1 1 0 ≠ tauU 4 1 ∧
      gammaSet 4 1 1 (printedDeltaStar 4 1 1 0) = ∅ ∧
      deltaStar 4 1 1 0 = 3 ∧ (gammaSet 4 1 1 (deltaStar 4 1 1 0)).Nonempty := by
  have hm : quotientM 1 1 = 1 := by simp [quotientM_apply]
  have hr : remainderR 1 1 = 0 := by simp [remainderR_apply]
  have htau : tauU 4 1 = 3 := by rw [tauU_eq_one_add_div]
  have hphi : phiFunc 4 1 1 0 1 = -2 ∧ phiFunc 4 1 1 0 2 = 2 ∧ phiFunc 4 1 1 0 3 = 6 := by
    simp only [phiFunc_apply, Nat.cast_ofNat, Nat.cast_one]
    rw [Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((4 : ℝ) - 1 - 1) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (3 : ℤ) ≤ ((4 : ℝ) - 1) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (1 : ℤ) ≤ ((4 : ℝ) - 2 - 1) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((4 : ℝ) - 2) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (0 : ℤ) ≤ ((4 : ℝ) - 3 - 1) / 1 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (1 : ℤ) ≤ ((4 : ℝ) - 3) / 1 ∧ _)]; norm_num
  obtain ⟨hp1, hp2, hp3⟩ := hphi
  have hodd3 : deltaOdd 4 1 1 0 = 3 := by
    rw [deltaOdd_apply]
    refine le_antisymm (Nat.sInf_le ⟨⟨1, by omega⟩, by linarith⟩)
      (le_csInf ⟨3, ⟨1, by omega⟩, by linarith⟩ fun k ⟨⟨q, hq⟩, hk⟩ ↦ ?_)
    by_contra hlt; rw [show k = 1 by omega] at hk; linarith
  have heven2 : deltaEven 4 1 1 0 = 2 := by
    rw [deltaEven_apply]
    refine le_antisymm (Nat.sInf_le ⟨by omega, ⟨1, by omega⟩, by linarith⟩)
      (le_csInf ⟨2, by omega, ⟨1, by omega⟩, by linarith⟩ fun k ⟨hk0, ⟨q, hq⟩, _⟩ ↦ by omega)
  have hA3 : objA 4 1 1 0 3 = 4 := by
    rw [objA_apply, hFunc_closed_form, floor_nat_div_two, ceil_nat_div_two]; norm_num
  have hA2 : objA 4 1 1 0 2 = 4 := by
    rw [objA_apply, hFunc_closed_form, floor_nat_div_two, ceil_nat_div_two]; norm_num
  have hpds : printedDeltaStar 4 1 1 0 = 2 := by
    rw [printedDeltaStar_def, hodd3, heven2, hA3, hA2]; norm_num
  have hds : deltaStar 4 1 1 0 = 3 :=
    (deltaStar_zero_remainder (n := 4) (m := 1) le_rfl (by omega) zero_lt_one).1.trans htau
  have hemp : gammaSet 4 1 1 (printedDeltaStar 4 1 1 0) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    have hne := (gammaSet_nonempty_iff zero_lt_one zero_lt_one (by norm_num)).mp ⟨v, hv⟩
    rw [hm, htau, hpds] at hne; omega
  have hne : (gammaSet 4 1 1 (deltaStar 4 1 1 0)).Nonempty :=
    (gammaSet_nonempty_iff zero_lt_one zero_lt_one (by norm_num)).mpr
      (by rw [hm, htau, hds]; omega)
  exact ⟨hm, hr, htau, hodd3, heven2, hA3, hA2, hpds, by omega, hemp, hds, hne⟩

/-! ### Main Combinatorial Minimization Theorem (`m ≥ 1`) -/

private lemma combinatorial_min_of_admissible_minimizer {n : ℕ} {x w : ℝ} {δ : ℕ}
    (hx : 0 < x) (hw0 : 0 < w) (hwn : w < (n : ℝ) * x) (hm : 1 ≤ quotientM x w)
    (hadm : tauU n (quotientM x w) ≤ δ ∧ δ ≤ n + 1 - quotientM x w)
    (hminA : IsMinOn (objA n (quotientM x w) x (remainderR x w)) (Set.Icc 1 (n + 1)) δ) :
    (gammaSet n x w δ).Nonempty ∧
      (∀ v ∈ gammaSet n x w δ,
        v ∈ upsilonSet n x w ∧ IsMinOn (objF x) (upsilonSet n x w) v ∧
          objF x v = objA n (quotientM x w) x (remainderR x w) δ) ∧
      (∀ v ∈ convexHull ℝ (gammaSet n x w δ),
        v ∈ convexHull ℝ (upsilonSet n x w) ∧
          objF x v ≤ objA n (quotientM x w) x (remainderR x w) δ ∧
          ∀ u ∈ upsilonSet n x w, objF x v ≤ objF x u) ∧
      IsLeast (objF x '' upsilonSet n x w) (objA n (quotientM x w) x (remainderR x w) δ) := by
  have hne : (gammaSet n x w δ).Nonempty := (gammaSet_nonempty_iff hx hw0 hwn).mpr hadm
  have hmn : quotientM x w < n := quotientM_lt_n hx hw0.le hwn
  have htau2 : 2 ≤ tauU n (quotientM x w) := two_le_tauU_of_lt hmn
  have hlb_ups : ∀ u ∈ upsilonSet n x w,
      objA n (quotientM x w) x (remainderR x w) δ ≤ objF x u := fun u hu ↦ by
    obtain ⟨δ', hδ'_mem, hle⟩ := exists_admissible_gap_objA_le_objF hx hw0 hm hu
    rw [mem_Icc] at hδ'_mem
    exact (isMinOn_iff.mp hminA δ' ⟨by omega, hδ'_mem.2.trans (Nat.sub_le _ _)⟩).trans hle
  have hpt : ∀ v ∈ gammaSet n x w δ,
      v ∈ upsilonSet n x w ∧ IsMinOn (objF x) (upsilonSet n x w) v ∧
        objF x v = objA n (quotientM x w) x (remainderR x w) δ := fun v hv ↦ by
    have hv_ups := gammaSet_subset_upsilonSet hx hw0 hv
    have hv_val := objF_eq_objA_of_mem_gammaSet hx hw0 hm hv
    exact ⟨hv_ups, isMinOn_iff.mpr fun u hu ↦ hv_val.trans_le (hlb_ups u hu), hv_val⟩
  have hconv_le : ∀ v ∈ convexHull ℝ (gammaSet n x w δ),
      objF x v ≤ objA n (quotientM x w) x (remainderR x w) δ :=
    convexHull_min (fun u hu ↦ (hpt u hu).2.2.le) (convex_sublevel_objF x _)
  have ⟨v₀, hv₀⟩ := hne
  refine ⟨hne, hpt, fun v hv ↦ ⟨convexHull_mono (gammaSet_subset_upsilonSet hx hw0) hv,
      hconv_le v hv, fun u hu ↦ (hconv_le v hv).trans (hlb_ups u hu)⟩,
    ⟨⟨v₀, (hpt v₀ hv₀).1, (hpt v₀ hv₀).2.2⟩, ?_⟩⟩
  rintro _ ⟨u, hu, rfl⟩; exact hlb_ups u hu

/-- Main combinatorial minimization theorem (`m ≥ 1`, `0 < x`, `0 < w < n x`): for
`δ* = deltaStar n m x r`, `Γ_{δ*}(x, w)` is nonempty, every element of `Γ_{δ*}(x, w)` lies in `Υ`
and globally minimizes `objF x` on `Υ` with minimum value `A(δ*; r)`, and every element of
`convexHull ℝ (Γ_{δ*}(x, w))` lies in `convexHull ℝ Υ` with objective value `≤ A(δ*; r) ≤ f(u)`
for all `u ∈ Υ`. -/
theorem combinatorial_min_m_ge_one {n : ℕ} {x w : ℝ}
    (hx : 0 < x) (hw0 : 0 < w) (hwn : w < (n : ℝ) * x) (hm : 1 ≤ quotientM x w) :
    let δStar := deltaStar n (quotientM x w) x (remainderR x w)
    (tauU n (quotientM x w) ≤ δStar ∧ δStar ≤ n + 1 - quotientM x w) ∧
      (gammaSet n x w δStar).Nonempty ∧
      (∀ v ∈ gammaSet n x w δStar,
        v ∈ upsilonSet n x w ∧ IsMinOn (objF x) (upsilonSet n x w) v ∧
          objF x v = objA n (quotientM x w) x (remainderR x w) δStar) ∧
      (∀ v ∈ convexHull ℝ (gammaSet n x w δStar),
        v ∈ convexHull ℝ (upsilonSet n x w) ∧
          objF x v ≤ objA n (quotientM x w) x (remainderR x w) δStar ∧
          ∀ u ∈ upsilonSet n x w, objF x v ≤ objF x u) ∧
      IsLeast (objF x '' upsilonSet n x w)
        (objA n (quotientM x w) x (remainderR x w) δStar) := by
  intro δStar
  have hmn : quotientM x w < n := quotientM_lt_n hx hw0.le hwn
  have hr0 : 0 ≤ remainderR x w := zero_le_remainderR hx hw0.le
  have hrx : remainderR x w < x := remainderR_lt_x hx
  have hadm := tauU_le_deltaStar hm hmn hx hr0 hrx
  obtain ⟨_, _, hminA, _, _, _⟩ := isMinOn_objA_deltaStar_and_printedDeltaStar hm hmn hx hrx
  obtain ⟨hne, hpt, hconv, hleast⟩ :=
    combinatorial_min_of_admissible_minimizer hx hw0 hwn hm hadm hminA
  exact ⟨hadm, hne, hpt, hconv, hleast⟩

/-- Companion combinatorial minimization theorem for `printedDeltaStar` whenever the residual
mass is strictly positive (`0 < remainderR x w`). -/
theorem combinatorial_min_printedDeltaStar_pos_remainder {n : ℕ} {x w : ℝ}
    (hx : 0 < x) (hw0 : 0 < w) (hwn : w < (n : ℝ) * x) (hm : 1 ≤ quotientM x w)
    (hr0 : 0 < remainderR x w) :
    let δPrint := printedDeltaStar n (quotientM x w) x (remainderR x w)
    (tauU n (quotientM x w) ≤ δPrint ∧ δPrint ≤ n + 1 - quotientM x w) ∧
      (gammaSet n x w δPrint).Nonempty ∧
      (∀ v ∈ gammaSet n x w δPrint,
        v ∈ upsilonSet n x w ∧ IsMinOn (objF x) (upsilonSet n x w) v ∧
          objF x v = objA n (quotientM x w) x (remainderR x w) δPrint) ∧
      (∀ v ∈ convexHull ℝ (gammaSet n x w δPrint),
        v ∈ convexHull ℝ (upsilonSet n x w) ∧
          objF x v ≤ objA n (quotientM x w) x (remainderR x w) δPrint ∧
          ∀ u ∈ upsilonSet n x w, objF x v ≤ objF x u) ∧
      IsLeast (objF x '' upsilonSet n x w)
        (objA n (quotientM x w) x (remainderR x w) δPrint) := by
  intro δPrint
  have hmn : quotientM x w < n := quotientM_lt_n hx hw0.le hwn
  have hrx : remainderR x w < x := remainderR_lt_x hx
  obtain ⟨_, hpds_mem, _, hpds_min, _, _⟩ :=
    isMinOn_objA_deltaStar_and_printedDeltaStar hm hmn hx hrx
  have hadm : tauU n (quotientM x w) ≤ δPrint ∧ δPrint ≤ n + 1 - quotientM x w :=
    ⟨(tauU_le_deltaStar_and_printedDeltaStar_of_pos hm hmn hx hr0 hrx).2, hpds_mem.2⟩
  obtain ⟨hne, hpt, hconv, hleast⟩ :=
    combinatorial_min_of_admissible_minimizer hx hw0 hwn hm hadm hpds_min
  exact ⟨hadm, hne, hpt, hconv, hleast⟩

/-- At `n = 7, x = 1, w = 11 / 5` (`m = 2 ≥ 1, r = 1 / 5 > 0`), `δ* = printedDeltaStar = 3` and
`![0, 1, 0, 0, 1, 1 / 5, 0] ∈ Γ_3` minimizes `objF 1` over `Υ` with value `33 / 5`, whereas the
convex combination `(4 / 5) • ![0, 0, 1, 0, 1, 1 / 5, 0] + (1 / 5) • ![0, 1, 0, 1, 0, 1 / 5, 0]`
belongs to `convexHull ℝ (upsilonSet 7 1 (11 / 5))` with strictly smaller value `32 / 5 < 33 / 5`;
hence `Γ_{δ*}` does not minimize `objF 1` over `convexHull ℝ Υ`. -/
theorem combinatorial_not_isMinOn_convexHull_upsilon_m_pos :
    quotientM 1 (11 / 5) = 2 ∧ remainderR 1 (11 / 5) = 1 / 5 ∧
      deltaStar 7 2 1 (1 / 5) = 3 ∧ printedDeltaStar 7 2 1 (1 / 5) = 3 ∧
      ![0, 1, 0, 0, 1, (1 / 5 : ℝ), 0] ∈ gammaSet 7 1 (11 / 5) 3 ∧
      ![0, (1 / 5 : ℝ), 4 / 5, 1 / 5, 4 / 5, 1 / 5, 0] ∈
        convexHull ℝ (upsilonSet 7 1 (11 / 5)) ∧
      objF 1 ![0, (1 / 5 : ℝ), 4 / 5, 1 / 5, 4 / 5, 1 / 5, 0] = 32 / 5 ∧
      ¬ IsMinOn (objF 1) (convexHull ℝ (upsilonSet 7 1 (11 / 5)))
          ![0, 1, 0, 0, 1, (1 / 5 : ℝ), 0] := by
  have hm : quotientM 1 (11 / 5) = 2 := by
    rw [quotientM_apply, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hr : remainderR 1 (11 / 5) = 1 / 5 := by
    rw [remainderR_apply, ← quotientM_apply, hm]; norm_num
  have hphi : phiFunc 7 2 1 (1 / 5) 1 = -12 / 5 ∧ phiFunc 7 2 1 (1 / 5) 2 = 2 / 5 ∧
      phiFunc 7 2 1 (1 / 5) 3 = 16 / 5 := by
    simp only [phiFunc_apply, Nat.cast_ofNat, Nat.cast_one]
    rw [Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((7 : ℝ) - 1 - 1) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (3 : ℤ) ≤ ((7 : ℝ) - 1) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((7 : ℝ) - 2 - 1) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (1 : ℤ) ≤ ((7 : ℝ) - 3 - 1) / 2 ∧ _),
      Int.floor_eq_iff.mpr (by norm_num : (2 : ℤ) ≤ ((7 : ℝ) - 3) / 2 ∧ _)]; norm_num
  obtain ⟨hp1, hp2, hp3⟩ := hphi
  have hodd3 : deltaOdd 7 2 1 (1 / 5) = 3 := by
    rw [deltaOdd_apply]
    refine le_antisymm (Nat.sInf_le ⟨⟨1, by omega⟩, by linarith⟩)
      (le_csInf ⟨3, ⟨1, by omega⟩, by linarith⟩ fun k ⟨⟨q, hq⟩, hk⟩ ↦ ?_)
    by_contra hlt; rw [show k = 1 by omega] at hk; linarith
  have heven2 : deltaEven 7 2 1 (1 / 5) = 2 := by
    rw [deltaEven_apply]
    refine le_antisymm (Nat.sInf_le ⟨by omega, ⟨1, by omega⟩, by linarith⟩)
      (le_csInf ⟨2, by omega, ⟨1, by omega⟩, by linarith⟩ fun k ⟨hk0, ⟨q, hq⟩, _⟩ ↦ by omega)
  have hA3 : objA 7 2 1 (1 / 5) 3 = 33 / 5 := by
    rw [objA_apply, hFunc_closed_form, floor_nat_div_two, ceil_nat_div_two]; norm_num
  have hA2 : objA 7 2 1 (1 / 5) 2 = 34 / 5 := by
    rw [objA_apply, hFunc_closed_form, floor_nat_div_two, ceil_nat_div_two]; norm_num
  have hds : deltaStar 7 2 1 (1 / 5) = 3 := by
    rw [deltaStar_def, hodd3, heven2, hA3, hA2]; norm_num
  have hpds : printedDeltaStar 7 2 1 (1 / 5) = 3 := by
    rw [printedDeltaStar_def, hodd3, heven2, hA3, hA2]; norm_num
  have himg : (Icc 1 2).image (gammaPartialSum ![2, 3, 3]) = {2, 5} := by
    rw [show (Icc 1 2 : Finset ℕ) = {1, 2} by decide]
    simp only [image_insert, image_singleton, gammaPartialSum_apply]; decide
  have hv1_gam : ![0, 1, 0, 0, 1, (1 / 5 : ℝ), 0] ∈ gammaSet 7 1 (11 / 5) 3 := by
    rw [show ![0, 1, 0, 0, 1, (1 / 5 : ℝ), 0] = gammaVec 1 (1 / 5) ![2, 3, 3] 6 by
      ext i; rw [gammaVec_apply, himg]; fin_cases i <;> norm_num]
    refine mem_gammaSet_of_eq (t := 2) hm hr (by omega) (by omega)
      (isGammaGapConfig_iff.mpr ⟨fun k ↦ by fin_cases k <;> decide, by decide,
        fun k ↦ by fin_cases k <;> decide, by decide,
        fun i _ j _ ↦ by fin_cases i <;> fin_cases j <;> decide⟩) ?_
    rw [show gammaPartialSum ![2, 3, 3] (2 : Fin 3).1 = 5 by rw [gammaPartialSum_apply]; decide,
      isMiddlePoint_iff_div (by omega)]; omega
  have hu₁ : ![0, 0, 1, 0, 1, (1 / 5 : ℝ), 0] ∈ upsilonSet 7 1 (11 / 5) := by
    classical
    rw [mem_upsilonSet_iff_of_pos zero_lt_one (by rw [hr]; norm_num), hm, hr]
    refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> norm_num⟩
    · rw [show (univ.filter fun i : Fin 7 ↦ ![0, 0, 1, 0, 1, (1 / 5 : ℝ), 0] i = 1) = {2, 4} by
        ext i; fin_cases i <;> norm_num]; decide
    · rw [show (univ.filter fun i : Fin 7 ↦ ![0, 0, 1, 0, 1, (1 / 5 : ℝ), 0] i = 1 / 5) = {5} by
        ext i; fin_cases i <;> norm_num]; decide
  have hu₂ : ![0, 1, 0, 1, 0, (1 / 5 : ℝ), 0] ∈ upsilonSet 7 1 (11 / 5) := by
    classical
    rw [mem_upsilonSet_iff_of_pos zero_lt_one (by rw [hr]; norm_num), hm, hr]
    refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> norm_num⟩
    · rw [show (univ.filter fun i : Fin 7 ↦ ![0, 1, 0, 1, 0, (1 / 5 : ℝ), 0] i = 1) = {1, 3} by
        ext i; fin_cases i <;> norm_num]; decide
    · rw [show (univ.filter fun i : Fin 7 ↦ ![0, 1, 0, 1, 0, (1 / 5 : ℝ), 0] i = 1 / 5) = {5} by
        ext i; fin_cases i <;> norm_num]; decide
  have hv2_conv : ![0, (1 / 5 : ℝ), 4 / 5, 1 / 5, 4 / 5, 1 / 5, 0] ∈
      convexHull ℝ (upsilonSet 7 1 (11 / 5)) := by
    have hc := (convex_convexHull ℝ (upsilonSet 7 1 (11 / 5)))
      (subset_convexHull ℝ _ hu₁) (subset_convexHull ℝ _ hu₂)
      (a := 4 / 5) (b := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    convert hc using 1; ext i; fin_cases i <;> norm_num
  have hv2_obj : objF 1 ![0, (1 / 5 : ℝ), 4 / 5, 1 / 5, 4 / 5, 1 / 5, 0] = 32 / 5 := by
    have hIci (k : Fin 7) (g : Fin 7 → ℝ) : ∑ l ∈ Ici k, g l =
        ∑ l : Fin 7, if k ≤ l then g l else 0 := by rw [← sum_filter]; congr 1; ext; simp
    have hIcc (k l : Fin 7) (g : Fin 7 → ℝ) : ∑ i ∈ Icc k l, g i =
        ∑ i : Fin 7, if k ≤ i ∧ i ≤ l then g i else 0 := by rw [← sum_filter]; congr 1; ext; simp
    rw [objF_apply]
    simp only [hIci, hIcc, Fin.sum_univ_seven, Fin.le_iff_val_le_val]
    norm_num
  have hv1_obj : objF 1 ![0, 1, 0, 0, 1, (1 / 5 : ℝ), 0] = 33 / 5 := by
    rw [objF_eq_objA_of_mem_gammaSet zero_lt_one (by norm_num) (by omega) hv1_gam, hm, hr, hA3]
  refine ⟨hm, hr, hds, hpds, hv1_gam, hv2_conv, hv2_obj, fun hmin ↦ ?_⟩
  have hle := isMinOn_iff.mp hmin _ hv2_conv
  linarith

/-! ### Monotonicity of `deltaStar` and `printedDeltaStar` in `r` via Sundaram -/

private lemma floor_mul_ceil_lt_add (a q : ℕ) (ha : 1 ≤ a) (hq1 : 1 ≤ q) :
    (⌊(a : ℝ) / 2⌋ : ℝ) * (⌈(a : ℝ) / 2⌉ : ℝ) <
      (⌊((a + q : ℕ) : ℝ) / 2⌋ : ℝ) * (⌈((a + q : ℕ) : ℝ) / 2⌉ : ℝ) := by
  have hstep : ∀ δ : ℕ, 1 ≤ δ →
      (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ) <
        (⌊((δ + 1 : ℕ) : ℝ) / 2⌋ : ℝ) * (⌈((δ + 1 : ℕ) : ℝ) / 2⌉ : ℝ) := fun δ hδ ↦ by
    have heta := etaFunc_eq_ite δ; rw [etaFunc_apply] at heta
    rw [show ((δ + 1 : ℕ) : ℝ) = (δ : ℝ) + 1 by push_cast; ring]
    have hpos : 0 < (if Even δ then (δ : ℝ) else (δ : ℝ) + 1) / 2 := by
      have : (1 : ℝ) ≤ δ := Nat.one_le_cast.mpr hδ
      split_ifs <;> linarith
    linarith
  induction q, hq1 using Nat.le_induction with
  | base => exact hstep a ha
  | succ q _ ih =>
    rw [show a + (q + 1) = (a + q) + 1 by omega]
    exact ih.trans (hstep (a + q) (by omega))

private lemma strictMonoOn_floor_mul_ceil_Ici_one :
    StrictMonoOn (fun δ : ℕ ↦ (⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ)) (Set.Ici 1) := by
  intro a ha b _ hab
  have hb : b = a + (b - a) := by omega
  rw [hb]; exact floor_mul_ceil_lt_add a (b - a) ha (by omega)

/-- The reduced combinatorial objective `(r, δ) ↦ objA n m x r δ` has strictly antitone
differences on `Set.univ × Set.Ici 1`. -/
theorem hasStrictAntitoneDifferencesOn_objA (n m : ℕ) (x : ℝ) :
    HasStrictAntitoneDifferencesOn (fun (r : ℝ) (δ : ℕ) ↦ objA n m x r δ)
      Set.univ (Set.Ici 1) := by
  have h := hasStrictAntitoneDifferencesOn_sub_id_mul (S := (Set.univ : Set ℝ))
    strictMonoOn_floor_mul_ceil_Ici_one
    (fun δ : ℕ ↦ x * (hFunc m (n + 1 - δ) + (δ : ℝ) * ((δ : ℝ) - 1) / 2))
  rwa [show (fun (r : ℝ) (δ : ℕ) ↦ x * (hFunc m (n + 1 - δ) + (δ : ℝ) * ((δ : ℝ) - 1) / 2) -
        r * ((⌊(δ : ℝ) / 2⌋ : ℝ) * (⌈(δ : ℝ) / 2⌉ : ℝ))) =
      (fun (r : ℝ) (δ : ℕ) ↦ objA n m x r δ) by
    ext r δ; rw [objA_apply, mul_assoc r]] at h

/-- Monotonicity of `deltaStar n m x` in the residual workload `r ∈ [0, x)` (`1 ≤ m < n`,
`0 < x`). -/
theorem monotoneOn_deltaStar {n m : ℕ} {x : ℝ} (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) :
    MonotoneOn (deltaStar n m x) (Set.Ico 0 x) := by
  have hdiff : HasStrictAntitoneDifferencesOn (fun (r : ℝ) (δ : ℕ) ↦ objA n m x r δ)
      (Set.Ico 0 x) (Set.Icc 1 (n + 1)) :=
    (hasStrictAntitoneDifferencesOn_objA n m x).mono (Set.subset_univ _) (fun _ h ↦ h.1)
  refine monotoneOn_of_isMinOn_of_hasStrictAntitoneDifferencesOn hdiff fun r hr ↦ ?_
  obtain ⟨hmem, _, hmin, _, _, _⟩ := isMinOn_objA_deltaStar_and_printedDeltaStar hm hmn hx hr.2
  exact ⟨⟨hmem.1, hmem.2.trans (Nat.sub_le _ _)⟩, hmin⟩

/-- Monotonicity of `printedDeltaStar n m x` in the residual workload `r ∈ [0, x)` (`1 ≤ m < n`,
`0 < x`). -/
theorem monotoneOn_printedDeltaStar {n m : ℕ} {x : ℝ} (hm : 1 ≤ m) (hmn : m < n) (hx : 0 < x) :
    MonotoneOn (printedDeltaStar n m x) (Set.Ico 0 x) := by
  have hdiff : HasStrictAntitoneDifferencesOn (fun (r : ℝ) (δ : ℕ) ↦ objA n m x r δ)
      (Set.Ico 0 x) (Set.Icc 1 (n + 1)) :=
    (hasStrictAntitoneDifferencesOn_objA n m x).mono (Set.subset_univ _) (fun _ h ↦ h.1)
  refine monotoneOn_of_isMinOn_of_hasStrictAntitoneDifferencesOn hdiff fun r hr ↦ ?_
  obtain ⟨_, hmem, _, hmin, _, _⟩ := isMinOn_objA_deltaStar_and_printedDeltaStar hm hmn hx hr.2
  exact ⟨⟨hmem.1, hmem.2.trans (Nat.sub_le _ _)⟩, hmin⟩

end Papers.arxiv_2308_08189
