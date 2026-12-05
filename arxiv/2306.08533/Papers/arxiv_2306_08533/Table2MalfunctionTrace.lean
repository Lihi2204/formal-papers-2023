module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2306_08533.ChenLiuDecoding

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Table II Consecutive-Zero Malfunction Trace, Weight Bounds, and BCH Dimension

This module formalizes the consecutive-zero discrepancy malfunction mechanism illustrated in
Table II and Section 2.1 (`Heuristic 1` and `Heuristic 2`) of Hong-fu Chou, *Early-Stopped
Technique for BCH Decoding Algorithm Under Tolerant Fault Probability* (`arXiv:2306.08533v1`),
together with first-principles algebraic weight lower bounds and generator-polynomial dimension
formulas, under standard Lean axioms.

## Main declarations

* `hammingNorm_single_one`, `hammingNorm_add_single_of_ne_zero`, `bchSyndrome_single_one`,
  `errorLocatorPoly_single_one`, `berlekampMassey_geometric_prefix`: single-bit error syndromes,
  error-locator polynomials, and exact BM state evolution along geometric syndrome prefixes.
* `berlekampMasseyDisc_bchSyndrome_odd_eq_zero`, `berlekampMassey_supercode_malfunction_trace`,
  `binaryBM_supercode_malfunction_trace`, `binaryBM_table2_malfunction_trace`,
  `binaryBM_table2_zero_malfunction_trace`: standard and binary BM supercode malfunction traces
  and the four-iteration Table II specialization (`≠ 0`, `0`, `0`, `≠ 0`).
* `bchSyndrome_zero_ne_zero_of_hammingNorm_two`,
  `berlekampMasseyDisc_two_ne_zero_of_hammingNorm_two`,
  `berlekampMasseyDisc_two_ne_zero_of_hammingNorm_three`,
  `hammingNorm_eq_one_or_four_le_of_berlekampMasseyDisc_two_eq_zero`,
  `hammingNorm_eq_one_or_four_le_of_bch_disc_two_eq_zero`,
  `hammingNorm_eq_one_or_four_le_of_binaryBMDisc_one_eq_zero`: first-principles cubic
  discrepancy identities proving `d₀ ≠ 0, d₁ = 0, d₂ = 0` forces `hammingNorm e = 1` or
  `4 ≤ hammingNorm e`, rigorously justifying `Heuristic 2`'s `v + κ < e` bound.
* `narrowSenseBCHCode_eq_cyclicCodeOfGenPoly_of_dvd_lcm`,
  `finrank_narrowSenseBCHCode_of_lcm_eq`, `finrank_narrowSenseBCHCode_of_dvd_lcm`,
  `bchSyndrome_polyToCodeword`, `polyToCodeword_mem_narrowSenseBCHCode`,
  `bchSyndrome_two_mul_ne_zero_of_hammingNorm_lt`, `exists_gf8_supercode_malfunction_witness`:
  generator-polynomial BCH dimension formulas, low-weight supercode syndrome non-vanishing, and
  a concrete $\mathrm{GF}(2^3)$ witness.
-/

public section

namespace Papers.arxiv_2306_08533

open Finset Polynomial InformationTheory

/-! ### 1. Characteristic-2 Helpers, Single-Bit Errors, and Geometric BM Prefixes -/

section GeometricPrefix

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma charP_two_of_algebra_zmod_two {K : Type*} [Field K] [Algebra (ZMod 2) K] :
    CharP K 2 :=
  ⟨fun n ↦ by
    rw [← CharP.cast_eq_zero_iff (ZMod 2) 2 n, ← map_natCast (algebraMap (ZMod 2) K) n,
      map_eq_zero_iff _ (algebraMap (ZMod 2) K).injective]⟩

private lemma charTwo_two_eq_zero {K : Type*} [Field K] [Algebra (ZMod 2) K] : (2 : K) = 0 := by
  have : CharP K 2 := charP_two_of_algebra_zmod_two
  exact CharP.cast_eq_zero K 2

private lemma charTwo_add_self {K : Type*} [Field K] [Algebra (ZMod 2) K] (x : K) :
    x + x = 0 := by
  rw [← two_mul, charTwo_two_eq_zero, zero_mul]

private lemma charTwo_add_ne_zero_of_ne {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {x y : K} (hxy : x ≠ y) : x + y ≠ 0 := fun hsum ↦ hxy <| by
  calc x = x + (y + y) := by rw [charTwo_add_self, add_zero]
    _ = (x + y) + y := by ring
    _ = y := by rw [hsum, zero_add]

private lemma zmod_two_add_add_cancel {n : ℕ} (u v : Fin n → ZMod 2) : (u + v) + v = u := by
  ext i
  rcases zmod_two_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;>
    (simp only [Pi.add_apply, hu, hv]; decide)

private lemma zmod_two_add_ne_left {n : ℕ} (c : Fin n → ZMod 2) {c' : Fin n → ZMod 2}
    (hc' : c' ≠ 0) : c + c' ≠ c := fun heq ↦ hc' <| funext fun i ↦ by
  have hi := congrFun heq i
  rcases zmod_two_eq_zero_or_one (c i) with hci | hci <;>
    rcases zmod_two_eq_zero_or_one (c' i) with hc'i | hc'i <;>
    simp_all

private lemma coeff_one_sub_C_mul_X_one {K : Type*} [CommRing K] (x : K) :
    (1 - C x * X : K[X]).coeff 1 = -x := by
  rw [← C_1, coeff_sub, coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), coeff_mul_X,
    coeff_C_zero, zero_sub]

private lemma filter_single_one_ne_zero {n : ℕ} (i₀ : Fin n) :
    univ.filter (fun i : Fin n ↦ (Pi.single i₀ 1 : Fin n → ZMod 2) i ≠ 0) = {i₀} := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  by_cases h : i = i₀
  · subst h; simp
  · simp [h]

/-- A single-bit binary vector `(Pi.single i₀ 1 : Fin n → ZMod 2)` has Hamming weight `1`. -/
theorem hammingNorm_single_one {n : ℕ} (i₀ : Fin n) :
    hammingNorm (Pi.single i₀ 1 : Fin n → ZMod 2) = 1 := by
  change (univ.filter (fun i : Fin n ↦ (Pi.single i₀ 1 : Fin n → ZMod 2) i ≠ 0)).card = 1
  rw [filter_single_one_ne_zero, card_singleton]

/-- Adding `Pi.single i₀ 1` at a nonzero coordinate `v i₀ ≠ 0` of a binary vector `v` clears
coordinate `i₀` and decreases `hammingNorm` by `1`. -/
theorem hammingNorm_add_single_of_ne_zero {n : ℕ} {v : Fin n → ZMod 2} {i₀ : Fin n}
    (hvi₀ : v i₀ ≠ 0) :
    hammingNorm (v + (Pi.single i₀ 1 : Fin n → ZMod 2)) + 1 = hammingNorm v := by
  let η : Fin n → ZMod 2 := Pi.single i₀ 1
  have hvi₀_eq : v i₀ = 1 := (zmod_two_eq_zero_or_one (v i₀)).resolve_left hvi₀
  have hfilt : univ.filter (fun i : Fin n ↦ (v + η) i ≠ 0) =
      (univ.filter (fun i : Fin n ↦ v i ≠ 0)).erase i₀ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]; rw [Pi.add_apply]
    by_cases hi : i = i₀
    · subst hi; dsimp only [η]; rw [Pi.single_eq_same, hvi₀_eq]
      exact iff_of_false (by decide) (by simp)
    · dsimp only [η]; rw [Pi.single_eq_of_ne hi, add_zero]
      exact ⟨fun hv ↦ ⟨hi, hv⟩, fun h ↦ h.2⟩
  change (univ.filter (fun i : Fin n ↦ (v + η) i ≠ 0)).card + 1 =
    (univ.filter (fun i : Fin n ↦ v i ≠ 0)).card
  rw [hfilt]; exact card_erase_add_one (mem_filter.mpr ⟨mem_univ i₀, hvi₀⟩)

/-- The `k`-th BCH syndrome of `(Pi.single i₀ 1 : Fin n → ZMod 2)` equals
`(α ^ (i₀ : ℕ)) ^ (k + 1)`. -/
theorem bchSyndrome_single_one {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (i₀ : Fin n) (k : ℕ) :
    bchSyndrome α (Pi.single i₀ 1 : Fin n → ZMod 2) k = (α ^ (i₀ : ℕ)) ^ (k + 1) := by
  rw [bchSyndrome_def,
    sum_eq_single i₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
      (fun h ↦ absurd (mem_univ i₀) h),
    Pi.single_eq_same, map_one, one_mul, mul_comm (k + 1) (i₀ : ℕ), pow_mul]

/-- The error-locator polynomial of `(Pi.single i₀ 1 : Fin n → ZMod 2)` equals
`1 - C (α ^ (i₀ : ℕ)) * X`. -/
theorem errorLocatorPoly_single_one {K : Type*} [Field K] {n : ℕ} (α : K) (i₀ : Fin n) :
    errorLocatorPoly α (Pi.single i₀ 1 : Fin n → ZMod 2) = 1 - C (α ^ (i₀ : ℕ)) * X := by
  rw [errorLocatorPoly_def, filter_single_one_ne_zero, prod_singleton]

/-- Exact Berlekamp--Massey state evolution on any sequence `S : ℕ → K` whose first `M` terms
(`1 ≤ M`) form the nonzero geometric progression `S k = x ^ (k + 1)` (`x ≠ 0`): the initial
discrepancy is `x`, the state at every step `1 ≤ j ≤ M` has connection polynomial
`1 - C x * X` and register length `1`, all intermediate discrepancies `1 ≤ k < M` vanish, and
the `M`-th discrepancy equals `S M - x ^ (M + 1)`. -/
theorem berlekampMassey_geometric_prefix {K : Type*} [Field K] {S : ℕ → K} {x : K}
    (hx : x ≠ 0) {M : ℕ} (hM : 1 ≤ M) (hS : ∀ k < M, S k = x ^ (k + 1)) :
    berlekampMasseyDisc S 0 = x ∧
      (∀ j, 1 ≤ j → j ≤ M → berlekampMasseyRun S j = ⟨1 - C x * X, 1, 1, j, x⟩) ∧
      (∀ k, 1 ≤ k → k < M → berlekampMasseyDisc S k = 0) ∧
      berlekampMasseyDisc S M = S M - x ^ (M + 1) := by
  have hS0 : S 0 = x := by simpa using hS 0 hM
  have hd0_st : (BMState.init K).discrepancy S 0 = x := by rw [BMState.discrepancy_init, hS0]
  have hd0 : berlekampMasseyDisc S 0 = x := by rw [berlekampMasseyDisc_zero, hS0]
  have hst1 : berlekampMasseyRun S 1 = ⟨1 - C x * X, 1, 1, 1, x⟩ := by
    rw [berlekampMasseyRun_succ, berlekampMasseyRun_zero,
      BMState.step_of_discrepancy_ne_zero_of_le (hd0_st ▸ hx) (by simp), hd0_st]
    ext <;> simp
  have hc0 : (1 - C x * X).coeff 0 = 1 := by simp
  have hdisc_at : ∀ k, 1 ≤ k →
      (⟨1 - C x * X, 1, 1, k, x⟩ : BMState K).discrepancy S k = S k - x * S (k - 1) := by
    intro k _; rw [BMState.discrepancy_def]; dsimp only
    rw [sum_range_succ, sum_range_one, hc0, coeff_one_sub_C_mul_X_one, tsub_zero]; ring
  have hrun : ∀ j, 1 ≤ j → j ≤ M → berlekampMasseyRun S j = ⟨1 - C x * X, 1, 1, j, x⟩ := by
    intro j hj1 hjM
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hj1 with _ | hm1
      · obtain rfl : m = 0 := by omega
        exact hst1
      · have ihm := ih (by omega) (by omega)
        have hdm : (berlekampMasseyRun S m).discrepancy S m = 0 := by
          rw [ihm, hdisc_at m (by omega), hS m (by omega), hS (m - 1) (by omega),
            Nat.sub_add_cancel (by omega), ← pow_succ', sub_self]
        rw [berlekampMasseyRun_succ, BMState.step_of_discrepancy_eq_zero hdm, ihm]
  refine ⟨hd0, hrun, fun k hk1 hkM ↦ ?_, ?_⟩
  · rw [berlekampMasseyDisc_def, hrun k hk1 (Nat.le_of_lt hkM), hdisc_at k hk1, hS k hkM,
      hS (k - 1) (by omega), Nat.sub_add_cancel hk1, ← pow_succ', sub_self]
  · rw [berlekampMasseyDisc_def, hrun M hM le_rfl, hdisc_at M hM, hS (M - 1) (by omega),
      Nat.sub_add_cancel hM, ← pow_succ']

end GeometricPrefix

/-! ### 2. Supercode Malfunction Traces and Table II Specialization -/

section MalfunctionTraces

/-- Over characteristic `2`, every odd-indexed standard Berlekamp--Massey discrepancy
`berlekampMasseyDisc (bchSyndrome α r) (2 * m + 1)` of a binary received word `r` vanishes
identically (in particular at `m = 1`, 1-based iteration `4`). -/
theorem berlekampMasseyDisc_bchSyndrome_odd_eq_zero {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (α : K) (r : Fin n → ZMod 2) (m : ℕ) :
    berlekampMasseyDisc (bchSyndrome α r) (2 * m + 1) = 0 := by
  have : CharP K 2 := charP_two_of_algebra_zmod_two
  exact berlekampMasseyDisc_odd_eq_zero_of_charP_two (bchSyndrome_two_mul_add_one_zmod α r) m

/-- **Standard Berlekamp--Massey Characteristic-2 Supercode Malfunction Trace**: for
`c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)` and a supercode codeword
`c' ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * m + 1)` (`1 ≤ m < t`) with
`bchSyndrome α c' (2 * m) ≠ 0`, adding a single-bit error `η = Pi.single i₀ 1` produces
`d₀ = α ^ i₀ ≠ 0`, `2 * m - 1` consecutive zero discrepancies `d₁ = ⋯ = d_{2m-1} = 0`,
`d_{2m} = bchSyndrome α c' (2 * m) ≠ 0`, and early-stopped decoding failure
`bchDecodeStep α (c + (c' + η)) (2 * m) = c + c' ≠ c`. -/
theorem berlekampMassey_supercode_malfunction_trace {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {t m : ℕ} (hm : 1 ≤ m) (hmt : m < t)
    {c c' : Fin n → ZMod 2} (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hc' : c' ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * m + 1))
    (hc'_syn : bchSyndrome α c' (2 * m) ≠ 0) (i₀ : Fin n) :
    let η : Fin n → ZMod 2 := Pi.single i₀ 1
    let ξ := c' + η
    let S := bchSyndrome α (c + ξ)
    c' ∉ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1) ∧
      berlekampMasseyDisc S 0 = α ^ (i₀ : ℕ) ∧ berlekampMasseyDisc S 0 ≠ 0 ∧
      (∀ k, 1 ≤ k → k < 2 * m → berlekampMasseyDisc S k = 0) ∧
      berlekampMasseyDisc S (2 * m) = bchSyndrome α c' (2 * m) ∧
      berlekampMasseyDisc S (2 * m) ≠ 0 ∧ (berlekampMasseyRun S (2 * m)).lfsrLen = 1 ∧
      (berlekampMasseyRun S (2 * m)).connPoly = errorLocatorPoly α η ∧
      bchDecodeStep α (c + ξ) (2 * m) = c + c' ∧ bchDecodeStep α (c + ξ) (2 * m) ≠ c := by
  dsimp only
  set η : Fin n → ZMod 2 := Pi.single i₀ 1
  set ξ : Fin n → ZMod 2 := c' + η
  set S : ℕ → K := bchSyndrome α (c + ξ)
  have hx : α ^ (i₀ : ℕ) ≠ 0 := pow_ne_zero (i₀ : ℕ) (hα.ne_zero (Fin.pos i₀).ne')
  have hc'_not : c' ∉ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1) := fun hmem ↦
    hc'_syn ((mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero.mp hmem) (2 * m) (by omega))
  have hc'_ne : c' ≠ 0 := fun h0 ↦ hc'_syn (by rw [h0, bchSyndrome_zero])
  have hS_lt : ∀ k < 2 * m, S k = (α ^ (i₀ : ℕ)) ^ (k + 1) := fun k hk ↦ by
    dsimp only [S, ξ]
    rw [bchSyndrome_add_eq_of_mem_narrowSenseBCHCode hc _ (by omega),
      bchSyndrome_add_eq_of_mem_narrowSenseBCHCode hc' _ (by omega), bchSyndrome_single_one]
  obtain ⟨hd0, hrun, hzero, hd2m⟩ :=
    berlekampMassey_geometric_prefix hx (by omega : 1 ≤ 2 * m) hS_lt
  have hd2m_eq : berlekampMasseyDisc S (2 * m) = bchSyndrome α c' (2 * m) := by
    rw [hd2m]; dsimp only [S, ξ]
    rw [bchSyndrome_add_eq_of_mem_narrowSenseBCHCode hc _ (by omega),
      bchSyndrome_add, bchSyndrome_single_one, add_sub_cancel_right]
  have hst2m := hrun (2 * m) (by omega) le_rfl
  have hconn : (berlekampMasseyRun S (2 * m)).connPoly = errorLocatorPoly α η := by
    rw [hst2m, errorLocatorPoly_single_one]
  have hdec : bchDecodeStep α (c + ξ) (2 * m) = c + c' := by
    rw [bchDecodeStep_def]
    change (c + (c' + η)) + chienErrorVector α n (berlekampMasseyRun S (2 * m)).connPoly =
      c + c'
    rw [hconn, chienErrorVector_errorLocatorPoly_eq hα η, ← add_assoc c c' η,
      zmod_two_add_add_cancel]
  exact ⟨hc'_not, hd0, hd0 ▸ hx, hzero, hd2m_eq, hd2m_eq ▸ hc'_syn, by rw [hst2m], hconn,
    hdec, hdec ▸ zmod_two_add_ne_left c hc'_ne⟩

/-- **Binary Berlekamp--Massey Supercode Malfunction Trace**: for
`c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)` and a supercode codeword
`c' ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * m + 1)` (`1 ≤ m < t`) with
`bchSyndrome α c' (2 * m) ≠ 0`, the channel error `ξ = c' + Pi.single i₀ 1` yields
`binaryBMDisc` equal to `α ^ i₀ ≠ 0` at `μ = 0`, `0` for `1 ≤ μ < m`, and
`bchSyndrome α c' (2 * m) ≠ 0` at `μ = m`, while stopping at `μ = m` decodes `c + ξ` to
`c + c' ≠ c`. -/
theorem binaryBM_supercode_malfunction_trace {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {t m : ℕ} (hm : 1 ≤ m) (hmt : m < t)
    {c c' : Fin n → ZMod 2} (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hc' : c' ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * m + 1))
    (hc'_syn : bchSyndrome α c' (2 * m) ≠ 0) (i₀ : Fin n) :
    let η : Fin n → ZMod 2 := Pi.single i₀ 1
    let ξ := c' + η
    let S := bchSyndrome α (c + ξ)
    c' ∉ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1) ∧
      binaryBMDisc S 0 = α ^ (i₀ : ℕ) ∧ binaryBMDisc S 0 ≠ 0 ∧
      (∀ μ, 1 ≤ μ → μ < m → binaryBMDisc S μ = 0) ∧
      binaryBMDisc S m = bchSyndrome α c' (2 * m) ∧ binaryBMDisc S m ≠ 0 ∧
      (binaryBMRun S m).lfsrLen = 1 ∧ (binaryBMRun S m).connPoly = errorLocatorPoly α η ∧
      binaryBCHDecodeStep α (c + ξ) m = c + c' ∧ binaryBCHDecodeStep α (c + ξ) m ≠ c := by
  dsimp only
  have : CharP K 2 := charP_two_of_algebra_zmod_two
  set ξ : Fin n → ZMod 2 := c' + Pi.single i₀ 1
  have hS_sq := bchSyndrome_two_mul_add_one_zmod α (c + ξ)
  obtain ⟨hc'_not, hd0, hd0_ne, hzero, hd2m, hd2m_ne, hlen, hconn, hdec, hdec_ne⟩ :=
    berlekampMassey_supercode_malfunction_trace hα hm hmt hc hc' hc'_syn i₀
  have hbm_run := binaryBMRun_eq_berlekampMasseyRun hS_sq m
  have hbm_disc := binaryBMDisc_eq_berlekampMasseyDisc hS_sq
  have hbin_dec : binaryBCHDecodeStep α (c + ξ) m = bchDecodeStep α (c + ξ) (2 * m) := by
    rw [binaryBCHDecodeStep_def, bchDecodeStep_def, hbm_run]
  exact ⟨hc'_not, (hbm_disc 0).trans hd0, (hbm_disc 0).symm ▸ hd0_ne,
    fun μ hμ1 hμm ↦ (hbm_disc μ).trans (hzero (2 * μ) (by omega) (by omega)),
    (hbm_disc m).trans hd2m, (hbm_disc m).symm ▸ hd2m_ne, hbm_run ▸ hlen, hbm_run ▸ hconn,
    hbin_dec.trans hdec, hbin_dec ▸ hdec_ne⟩

/-- **Four-Iteration Consecutive-Zero Binary BM Malfunction Trace (`m = 3`)**: for `4 ≤ t`,
`c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)`, and
`c' ∈ narrowSenseBCHCode (ZMod 2) K n α 7` with `bchSyndrome α c' 6 ≠ 0`, the channel error
`ξ = c' + Pi.single i₀ 1` produces binary BM discrepancies `binaryBMDisc S 0 ≠ 0`,
`binaryBMDisc S 1 = 0`, `binaryBMDisc S 2 = 0`, and `binaryBMDisc S 3 = bchSyndrome α c' 6 ≠ 0`,
and early termination at `μ = 3` decodes `c + ξ` to `c + c' ≠ c`. -/
theorem binaryBM_table2_malfunction_trace {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {t : ℕ} (ht : 4 ≤ t)
    {c c' : Fin n → ZMod 2} (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hc' : c' ∈ narrowSenseBCHCode (ZMod 2) K n α 7)
    (hc'_syn : bchSyndrome α c' 6 ≠ 0) (i₀ : Fin n) :
    let η : Fin n → ZMod 2 := Pi.single i₀ 1
    let ξ := c' + η
    let S := bchSyndrome α (c + ξ)
    binaryBMDisc S 0 = α ^ (i₀ : ℕ) ∧ binaryBMDisc S 0 ≠ 0 ∧
      binaryBMDisc S 1 = 0 ∧ binaryBMDisc S 2 = 0 ∧
      binaryBMDisc S 3 = bchSyndrome α c' 6 ∧ binaryBMDisc S 3 ≠ 0 ∧
      (binaryBMRun S 3).lfsrLen = 1 ∧ (binaryBMRun S 3).connPoly = errorLocatorPoly α η ∧
      binaryBCHDecodeStep α (c + ξ) 3 = c + c' ∧ binaryBCHDecodeStep α (c + ξ) 3 ≠ c := by
  dsimp only
  obtain ⟨-, hd0, hd0_ne, hzero, hd3, hd3_ne, hlen, hconn, hdec, hdec_ne⟩ :=
    binaryBM_supercode_malfunction_trace hα (m := 3) (by decide) (by omega) hc hc' hc'_syn i₀
  exact ⟨hd0, hd0_ne, hzero 1 (by decide) (by decide), hzero 2 (by decide) (by decide),
    hd3, hd3_ne, hlen, hconn, hdec, hdec_ne⟩

/-- All-zero transmitted codeword specialization of the four-iteration binary BM malfunction
trace: for any `c' ∈ narrowSenseBCHCode (ZMod 2) K n α 7` with `bchSyndrome α c' 6 ≠ 0`,
receiving `ξ = c' + Pi.single i₀ 1` produces binary BM discrepancies `≠ 0`, `0`, `0`, `≠ 0` at
iterations `0, 1, 2, 3` and early-stopped output `c' ≠ 0`. -/
theorem binaryBM_table2_zero_malfunction_trace {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {c' : Fin n → ZMod 2}
    (hc' : c' ∈ narrowSenseBCHCode (ZMod 2) K n α 7)
    (hc'_syn : bchSyndrome α c' 6 ≠ 0) (i₀ : Fin n) :
    let η : Fin n → ZMod 2 := Pi.single i₀ 1
    let ξ := c' + η
    let S := bchSyndrome α ξ
    binaryBMDisc S 0 = α ^ (i₀ : ℕ) ∧ binaryBMDisc S 0 ≠ 0 ∧
      binaryBMDisc S 1 = 0 ∧ binaryBMDisc S 2 = 0 ∧
      binaryBMDisc S 3 = bchSyndrome α c' 6 ∧ binaryBMDisc S 3 ≠ 0 ∧
      (binaryBMRun S 3).lfsrLen = 1 ∧ (binaryBMRun S 3).connPoly = errorLocatorPoly α η ∧
      binaryBCHDecodeStep α ξ 3 = c' ∧ binaryBCHDecodeStep α ξ 3 ≠ 0 := by
  dsimp only
  simpa only [zero_add] using binaryBM_table2_malfunction_trace hα (t := 4) (by decide)
    (Submodule.zero_mem _) hc' hc'_syn i₀

end MalfunctionTraces

/-! ### 3. First-Principles Weight-2 and Weight-3 Discrepancy Non-Vanishing (Heuristic 2) -/

section WeightLowerBounds

/-- For any sequence `S : ℕ → K` over a field `K` satisfying `S 0 ≠ 0` and `S 1 = (S 0) ^ 2`,
the standard Berlekamp--Massey discrepancies at `k = 1` and `k = 2` satisfy
`berlekampMasseyDisc S 1 = 0` and `berlekampMasseyDisc S 2 = S 2 - (S 0) ^ 3`. -/
theorem berlekampMasseyDisc_one_and_two_of_sq {K : Type*} [Field K] {S : ℕ → K}
    (hS0 : S 0 ≠ 0) (hS1 : S 1 = (S 0) ^ 2) :
    berlekampMasseyDisc S 1 = 0 ∧ berlekampMasseyDisc S 2 = S 2 - (S 0) ^ 3 := by
  have hpref : ∀ k < 2, S k = (S 0) ^ (k + 1) := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp
    · simpa using hS1
  obtain ⟨-, -, hzero, hd2⟩ := berlekampMassey_geometric_prefix hS0 (by decide : 1 ≤ 2) hpref
  exact ⟨hzero 1 (by decide) (by decide), hd2⟩

private lemma bchSyndrome_eq_sum_filter {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} (α : K) (e : Fin n → ZMod 2) (k : ℕ) :
    bchSyndrome α e k =
      ∑ i ∈ univ.filter (fun i : Fin n ↦ e i ≠ 0), (α ^ (i : ℕ)) ^ (k + 1) := by
  rw [bchSyndrome_def, ← sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ e i ≠ 0)]
  have hzero : ∑ i ∈ univ.filter (fun i : Fin n ↦ ¬ e i ≠ 0),
      algebraMap (ZMod 2) K (e i) * α ^ ((k + 1) * (i : ℕ)) = 0 :=
    sum_eq_zero fun i hi ↦ by rw [not_not.mp (mem_filter.mp hi).2, map_zero, zero_mul]
  rw [hzero, add_zero]
  refine sum_congr rfl fun i hi ↦ ?_
  have hei : e i = 1 := (zmod_two_eq_zero_or_one (e i)).resolve_left (mem_filter.mp hi).2
  rw [hei, map_one, one_mul, mul_comm (k + 1) (i : ℕ), pow_mul]

private lemma pow_ne_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) {i j : Fin n} (hij : i ≠ j) :
    α ^ (i : ℕ) ≠ α ^ (j : ℕ) :=
  fun heq ↦ hij (Fin.ext (hα.injOn_pow (mem_range.mpr i.2) (mem_range.mpr j.2) heq))

/-- For any binary error vector `e : Fin n → ZMod 2` of Hamming weight `2` and primitive `n`-th
root of unity `α ∈ K` over `ZMod 2`, the initial syndrome `bchSyndrome α e 0` is nonzero. -/
theorem bchSyndrome_zero_ne_zero_of_hammingNorm_two {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {e : Fin n → ZMod 2} (he : hammingNorm e = 2) :
    bchSyndrome α e 0 ≠ 0 := by
  change (univ.filter (fun i : Fin n ↦ e i ≠ 0)).card = 2 at he
  obtain ⟨i, j, hij, hfilt⟩ := card_eq_two.mp he
  rw [bchSyndrome_eq_sum_filter, hfilt, sum_pair hij, zero_add, pow_one, pow_one]
  exact charTwo_add_ne_zero_of_ne (pow_ne_of_isPrimitiveRoot hα hij)

/-- **Weight-2 Discrepancy Non-Vanishing**: for any binary vector `e : Fin n → ZMod 2` with
`hammingNorm e = 2` and primitive `n`-th root of unity `α ∈ K` over `ZMod 2`,
`berlekampMasseyDisc (bchSyndrome α e) 2 ≠ 0`. -/
theorem berlekampMasseyDisc_two_ne_zero_of_hammingNorm_two {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {e : Fin n → ZMod 2}
    (he : hammingNorm e = 2) :
    berlekampMasseyDisc (bchSyndrome α e) 2 ≠ 0 := by
  have hd2 := (berlekampMasseyDisc_one_and_two_of_sq
    (bchSyndrome_zero_ne_zero_of_hammingNorm_two hα he)
    (bchSyndrome_two_mul_add_one_zmod α e 0)).2
  obtain ⟨i, j, hij, hfilt⟩ := card_eq_two.mp (he : (univ.filter (fun i ↦ e i ≠ 0)).card = 2)
  have hα0 : α ≠ 0 := hα.ne_zero (Fin.pos i).ne'
  set x : K := α ^ (i : ℕ); set y : K := α ^ (j : ℕ)
  have hcube : (x ^ 3 + y ^ 3) - (x + y) ^ 3 =
      -(2 * (x * y * (x + y)) + x * y * (x + y)) := by ring
  rw [hd2, bchSyndrome_eq_sum_filter, bchSyndrome_eq_sum_filter, hfilt, sum_pair hij,
    sum_pair hij, zero_add, pow_one, pow_one, hcube, charTwo_two_eq_zero, zero_mul, zero_add]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα0) (pow_ne_zero _ hα0))
    (charTwo_add_ne_zero_of_ne (pow_ne_of_isPrimitiveRoot hα hij)))

/-- **Weight-3 Discrepancy Non-Vanishing**: for any binary vector `e : Fin n → ZMod 2` with
`hammingNorm e = 3`, primitive `n`-th root of unity `α ∈ K` over `ZMod 2`, and nonzero initial
syndrome `bchSyndrome α e 0 ≠ 0`, `berlekampMasseyDisc (bchSyndrome α e) 2 ≠ 0`. -/
theorem berlekampMasseyDisc_two_ne_zero_of_hammingNorm_three {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {e : Fin n → ZMod 2}
    (he : hammingNorm e = 3) (hS0 : bchSyndrome α e 0 ≠ 0) :
    berlekampMasseyDisc (bchSyndrome α e) 2 ≠ 0 := by
  have hd2 := (berlekampMasseyDisc_one_and_two_of_sq hS0
    (bchSyndrome_two_mul_add_one_zmod α e 0)).2
  obtain ⟨i, j, l, hij, hil, hjl, hfilt⟩ :=
    card_eq_three.mp (he : (univ.filter (fun i ↦ e i ≠ 0)).card = 3)
  set x : K := α ^ (i : ℕ); set y : K := α ^ (j : ℕ); set z : K := α ^ (l : ℕ)
  have hijl : i ∉ ({j, l} : Finset (Fin n)) := by simp [hij, hil]
  have hcube : (x ^ 3 + (y ^ 3 + z ^ 3)) - (x + (y + z)) ^ 3 =
      -(2 * ((x + y) * (y + z) * (z + x)) + (x + y) * (y + z) * (z + x)) := by ring
  rw [hd2, bchSyndrome_eq_sum_filter, bchSyndrome_eq_sum_filter, hfilt, sum_insert hijl,
    sum_insert hijl, sum_pair hjl, sum_pair hjl, zero_add, pow_one, pow_one, pow_one, hcube,
    charTwo_two_eq_zero, zero_mul, zero_add]
  exact neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (charTwo_add_ne_zero_of_ne (pow_ne_of_isPrimitiveRoot hα hij))
      (charTwo_add_ne_zero_of_ne (pow_ne_of_isPrimitiveRoot hα hjl)))
    (charTwo_add_ne_zero_of_ne (pow_ne_of_isPrimitiveRoot hα hil.symm)))

/-- **First-Principles Weight Dichotomy for `d₀ ≠ 0, d₁ = 0, d₂ = 0`**: for any binary vector
`e : Fin n → ZMod 2` and primitive `n`-th root of unity `α ∈ K`, if
`berlekampMasseyDisc (bchSyndrome α e) 0 ≠ 0` and `berlekampMasseyDisc (bchSyndrome α e) 2 = 0`,
then either `hammingNorm e = 1` or `4 ≤ hammingNorm e`. -/
theorem hammingNorm_eq_one_or_four_le_of_berlekampMasseyDisc_two_eq_zero {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {e : Fin n → ZMod 2}
    (hd0 : berlekampMasseyDisc (bchSyndrome α e) 0 ≠ 0)
    (hd2 : berlekampMasseyDisc (bchSyndrome α e) 2 = 0) :
    hammingNorm e = 1 ∨ 4 ≤ hammingNorm e := by
  have hS0 : bchSyndrome α e 0 ≠ 0 := by rwa [berlekampMasseyDisc_zero] at hd0
  rcases (by omega : hammingNorm e = 0 ∨ hammingNorm e = 1 ∨ hammingNorm e = 2 ∨
      hammingNorm e = 3 ∨ 4 ≤ hammingNorm e) with h0 | h1 | h2 | h3 | h4
  · exact absurd (by rw [hammingNorm_eq_zero.mp h0, bchSyndrome_zero]) hS0
  · exact Or.inl h1
  · exact absurd hd2 (berlekampMasseyDisc_two_ne_zero_of_hammingNorm_two hα h2)
  · exact absurd hd2 (berlekampMasseyDisc_two_ne_zero_of_hammingNorm_three hα h3 hS0)
  · exact Or.inr h4

/-- **Codeword-Coset Weight Dichotomy (`v + κ < e` for `v = 1, κ = 2`)**: for any codeword
`c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)` with `2 ≤ t` and channel error
`e : Fin n → ZMod 2`, if `S = bchSyndrome α (c + e)` satisfies `berlekampMasseyDisc S 0 ≠ 0` and
`berlekampMasseyDisc S 2 = 0`, then `hammingNorm e = 1` or `4 ≤ hammingNorm e`. -/
theorem hammingNorm_eq_one_or_four_le_of_bch_disc_two_eq_zero {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {t : ℕ} (ht : 2 ≤ t)
    {c e : Fin n → ZMod 2} (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hd0 : berlekampMasseyDisc (bchSyndrome α (c + e)) 0 ≠ 0)
    (hd2 : berlekampMasseyDisc (bchSyndrome α (c + e)) 2 = 0) :
    hammingNorm e = 1 ∨ 4 ≤ hammingNorm e := by
  have hS_eq : ∀ k < 3, bchSyndrome α (c + e) k = bchSyndrome α e k := fun k hk ↦
    bchSyndrome_add_eq_of_mem_narrowSenseBCHCode hc e (by omega)
  have hS0_ce : bchSyndrome α (c + e) 0 ≠ 0 := by rwa [berlekampMasseyDisc_zero] at hd0
  have hS0_e : bchSyndrome α e 0 ≠ 0 := by rwa [← hS_eq 0 (by decide)]
  have hd0_e : berlekampMasseyDisc (bchSyndrome α e) 0 ≠ 0 := by rwa [berlekampMasseyDisc_zero]
  have hd2_ce := (berlekampMasseyDisc_one_and_two_of_sq hS0_ce
    (bchSyndrome_two_mul_add_one_zmod α (c + e) 0)).2
  have hd2_e_eq := (berlekampMasseyDisc_one_and_two_of_sq hS0_e
    (bchSyndrome_two_mul_add_one_zmod α e 0)).2
  refine hammingNorm_eq_one_or_four_le_of_berlekampMasseyDisc_two_eq_zero hα hd0_e ?_
  rw [hd2_e_eq, ← hS_eq 2 (by decide), ← hS_eq 0 (by decide), ← hd2_ce, hd2]

/-- Binary BM counterpart of the codeword-coset weight dichotomy: for `2 ≤ t` and
`c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)`, if
`binaryBMDisc (bchSyndrome α (c + e)) 0 ≠ 0` and `binaryBMDisc (bchSyndrome α (c + e)) 1 = 0`,
then `hammingNorm e = 1` or `4 ≤ hammingNorm e`. -/
theorem hammingNorm_eq_one_or_four_le_of_binaryBMDisc_one_eq_zero {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {t : ℕ} (ht : 2 ≤ t)
    {c e : Fin n → ZMod 2} (hc : c ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hd0 : binaryBMDisc (bchSyndrome α (c + e)) 0 ≠ 0)
    (hd1 : binaryBMDisc (bchSyndrome α (c + e)) 1 = 0) :
    hammingNorm e = 1 ∨ 4 ≤ hammingNorm e := by
  have : CharP K 2 := charP_two_of_algebra_zmod_two
  have hbm := binaryBMDisc_eq_berlekampMasseyDisc (bchSyndrome_two_mul_add_one_zmod α (c + e))
  rw [hbm 0, Nat.mul_zero] at hd0
  rw [hbm 1, Nat.mul_one] at hd1
  exact hammingNorm_eq_one_or_four_le_of_bch_disc_two_eq_zero hα ht hc hd0 hd1

end WeightLowerBounds

/-! ### 4. Generator-Polynomial BCH Dimension Helpers and Concrete Malfunction Witness -/

section GeneratorPolyAndWitness

/-- Mutual-containment identification of `narrowSenseBCHCode F K n α δ` with
`TauCeti.cyclicCodeOfGenPoly n g` when `g` vanishes at `α ^ 1, …, α ^ (δ - 1)` and divides the
least common multiple of their minimal polynomials over `F`. -/
theorem narrowSenseBCHCode_eq_cyclicCodeOfGenPoly_of_dvd_lcm {F K : Type*} [Field F]
    [DecidableEq F] [Field K] [Algebra F K] {n : ℕ} {α : K} {δ : ℕ} {g : F[X]}
    (hroots : ∀ j : ℕ, 1 ≤ j → j < δ → aeval (α ^ j) g = 0)
    (hdvd : g ∣ (Ico 1 δ).lcm (fun j ↦ minpoly F (α ^ j))) :
    narrowSenseBCHCode F K n α δ = TauCeti.cyclicCodeOfGenPoly n g :=
  le_antisymm (narrowSenseBCHCode_le_cyclicCodeOfGenPoly hdvd)
    (cyclicCodeOfGenPoly_le_narrowSenseBCHCode hroots)

/-- **Dimension of `narrowSenseBCHCode` from LCM Generator Polynomial**: when the least common
multiple `g = (Finset.Ico 1 δ).lcm (fun j ↦ minpoly F (α ^ j))` divides `X ^ n - 1` (`n ≠ 0`),
the `F`-dimension of `narrowSenseBCHCode F K n α δ` equals `n - g.natDegree`. -/
theorem finrank_narrowSenseBCHCode_of_lcm_eq {F K : Type*} [Field F] [DecidableEq F]
    [Field K] [Algebra F K] {n : ℕ} [NeZero n] {α : K} {δ : ℕ} {g : F[X]}
    (hlcm : (Ico 1 δ).lcm (fun j ↦ minpoly F (α ^ j)) = g) (hg : g ∣ X ^ n - 1) :
    Module.finrank F (narrowSenseBCHCode F K n α δ) = n - g.natDegree := by
  rw [narrowSenseBCHCode_eq_cyclicCodeOfGenPoly, hlcm, TauCeti.finrank_cyclicCodeOfGenPoly hg]

/-- Dimension of `narrowSenseBCHCode F K n α δ` when `g` vanishes on `α ^ 1, …, α ^ (δ - 1)`,
divides `(Finset.Ico 1 δ).lcm (fun j ↦ minpoly F (α ^ j))`, and divides `X ^ n - 1`
(`n ≠ 0`). -/
theorem finrank_narrowSenseBCHCode_of_dvd_lcm {F K : Type*} [Field F] [DecidableEq F]
    [Field K] [Algebra F K] {n : ℕ} [NeZero n] {α : K} {δ : ℕ} {g : F[X]}
    (hroots : ∀ j : ℕ, 1 ≤ j → j < δ → aeval (α ^ j) g = 0)
    (hdvd : g ∣ (Ico 1 δ).lcm (fun j ↦ minpoly F (α ^ j))) (hg : g ∣ X ^ n - 1) :
    Module.finrank F (narrowSenseBCHCode F K n α δ) = n - g.natDegree := by
  rw [narrowSenseBCHCode_eq_cyclicCodeOfGenPoly_of_dvd_lcm hroots hdvd,
    TauCeti.finrank_cyclicCodeOfGenPoly hg]

/-- The `k`-th BCH syndrome of `TauCeti.polyToCodeword n g` for `g : F[X]` with
`g.natDegree < n` equals `Polynomial.aeval (α ^ (k + 1)) g`. -/
theorem bchSyndrome_polyToCodeword {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (α : K) {g : F[X]} (hg : g.natDegree < n) (k : ℕ) :
    bchSyndrome α (TauCeti.polyToCodeword n g) k = aeval (α ^ (k + 1)) g := by
  rw [bchSyndrome_eq_aeval_codewordToPoly,
    TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hg]

/-- When `g : F[X]` has `g.natDegree < n` and vanishes at `α ^ j` for all `1 ≤ j < δ`,
`TauCeti.polyToCodeword n g` belongs to `narrowSenseBCHCode F K n α δ`. -/
theorem polyToCodeword_mem_narrowSenseBCHCode {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} {α : K} {δ : ℕ} {g : F[X]} (hg : g.natDegree < n)
    (hroots : ∀ j : ℕ, 1 ≤ j → j < δ → aeval (α ^ j) g = 0) :
    TauCeti.polyToCodeword n g ∈ narrowSenseBCHCode F K n α δ := by
  rwa [mem_narrowSenseBCHCode_iff, TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hg]

/-- **Supercode Syndrome Non-Vanishing for Low-Weight Codewords**: over `ZMod 2`, any nonzero
codeword `c' ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * m + 1)` (`1 ≤ m`) of Hamming weight
`hammingNorm c' < 2 * m + 3` satisfies `bchSyndrome α c' (2 * m) ≠ 0`. -/
theorem bchSyndrome_two_mul_ne_zero_of_hammingNorm_lt {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {m : ℕ} (hm : 1 ≤ m) {c' : Fin n → ZMod 2}
    (hc' : c' ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * m + 1)) (hc'0 : c' ≠ 0)
    (hwt : hammingNorm c' < 2 * m + 3) :
    bchSyndrome α c' (2 * m) ≠ 0 := by
  intro hsyn_eq
  have hc'_next : c' ∈ narrowSenseBCHCode (ZMod 2) K n α (2 * m + 3) := by
    rw [mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero]
    intro k hk
    rcases (by omega : k < 2 * m ∨ k = 2 * m ∨ k = 2 * m + 1) with hlt | rfl | rfl
    · exact (mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero.mp hc') k (by omega)
    · exact hsyn_eq
    · have hm_zero := (mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero.mp hc') m (by omega)
      rw [bchSyndrome_two_mul_add_one_zmod, hm_zero, sq, zero_mul]
  exact not_le_of_gt hwt
    (le_hammingNorm_of_mem_narrowSenseBCHCode hα (by omega) hc'_next hc'0)

/-- Concrete non-vacuity witness over `GaloisField 2 3` (`n = 7, t = 2, m = 1`): there exist a
primitive `7`-th root of unity `α` and a supercode codeword
`c' ∈ narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 \ narrowSenseBCHCode (ZMod 2)
(GaloisField 2 3) 7 α 5` with `bchSyndrome α c' 2 ≠ 0` such that on `ξ = c' + Pi.single 0 1`,
`binaryBMDisc` is nonzero at `μ = 0` and `μ = 1`, while stopping at `μ = 1` decodes `ξ` to
`c' ≠ 0`. -/
theorem exists_gf8_supercode_malfunction_witness :
    ∃ (α : GaloisField 2 3) (c' : Fin 7 → ZMod 2),
      IsPrimitiveRoot α 7 ∧ c' ∈ narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 ∧
      c' ∉ narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5 ∧ bchSyndrome α c' 2 ≠ 0 ∧
      let S := bchSyndrome α (c' + (Pi.single 0 1 : Fin 7 → ZMod 2))
      binaryBMDisc S 0 ≠ 0 ∧ binaryBMDisc S 1 ≠ 0 ∧ berlekampMasseyDisc S 1 = 0 ∧
      binaryBCHDecodeStep α (c' + (Pi.single 0 1 : Fin 7 → ZMod 2)) 1 = c' ∧
      bchDecodeStep α (c' + (Pi.single 0 1 : Fin 7 → ZMod 2)) 2 = c' ∧ c' ≠ 0 := by
  obtain ⟨α, hα, -⟩ := exists_bch_length_seven_earlyStop_witness
  set g : (ZMod 2)[X] := minpoly (ZMod 2) α
  have hdeg_le : g.natDegree ≤ 3 :=
    (minpoly.natDegree_le (A := ZMod 2) α).trans_eq (GaloisField.finrank 2 (by decide : 3 ≠ 0))
  have hdeg_lt : g.natDegree < 7 := by omega
  let c' : Fin 7 → ZMod 2 := TauCeti.polyToCodeword 7 g
  have hc'0 : c' ≠ 0 := fun h0 ↦ by
    have hcoeff := congrFun h0 ⟨g.natDegree, hdeg_lt⟩
    dsimp only [c'] at hcoeff; rw [TauCeti.polyToCodeword_apply, Pi.zero_apply] at hcoeff
    dsimp only at hcoeff
    rw [← leadingCoeff,
      (minpoly.monic (Algebra.IsIntegral.isIntegral α)).leadingCoeff] at hcoeff
    exact one_ne_zero hcoeff
  have hc'_mem3 : c' ∈ narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 := by
    rw [mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero]
    have hs0 : bchSyndrome α c' 0 = 0 := by
      dsimp only [c']; rw [bchSyndrome_polyToCodeword α hdeg_lt 0, zero_add, pow_one]
      exact minpoly.aeval (ZMod 2) α
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hs0
    · rw [bchSyndrome_two_mul_add_one_zmod α c' 0, hs0, sq, zero_mul]
  have hc'_wt : hammingNorm c' < 5 := by
    refine lt_of_le_of_lt (card_le_card (s := univ.filter (fun i : Fin 7 ↦ c' i ≠ 0))
      (t := {0, 1, 2, 3}) fun i hi ↦ ?_) (by decide)
    by_contra hnot
    have hi_ge : 4 ≤ (i : ℕ) := by fin_cases i <;> simp_all
    refine (mem_filter.mp hi).2 ?_
    dsimp only [c']; rw [TauCeti.polyToCodeword_apply]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hc'_syn2 :=
    bchSyndrome_two_mul_ne_zero_of_hammingNorm_lt hα (m := 1) (by decide) hc'_mem3 hc'0 hc'_wt
  obtain ⟨hc'_not5, -, hd0_ne, -, -, hd1_ne, -, -, hbin_dec, -⟩ :=
    binaryBM_supercode_malfunction_trace hα (t := 2) (m := 1) (by decide) (by decide)
      (Submodule.zero_mem _) hc'_mem3 hc'_syn2 0
  obtain ⟨-, -, -, hstd_zero, -, -, -, -, hstd_dec, -⟩ :=
    berlekampMassey_supercode_malfunction_trace hα (t := 2) (m := 1) (by decide) (by decide)
      (Submodule.zero_mem _) hc'_mem3 hc'_syn2 0
  simp only [zero_add] at hd0_ne hd1_ne hbin_dec hstd_zero hstd_dec
  exact ⟨α, c', hα, hc'_mem3, hc'_not5, hc'_syn2, hd0_ne, hd1_ne,
    hstd_zero 1 (by decide) (by decide), hbin_dec, hstd_dec, hc'0⟩

end GeneratorPolyAndWitness

end Papers.arxiv_2306_08533

end
