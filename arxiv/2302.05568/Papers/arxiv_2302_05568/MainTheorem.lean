module

/- Source paper attribution (adapted work):
   Adapted from: David J. Santana and Luis Rincón, "Ruin probabilities as recurrence sequences
   in a discrete-time risk process", arXiv:2302.05568 (v1), https://arxiv.org/abs/2302.05568v1.
   Copyright (c) 2023 David J. Santana and Luis Rincón, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2302_05568.CharPoly
public import Papers.arxiv_2302_05568.Recurrence

/-!
# Main Theorem, Root Localization, Reduced Recurrence, and Approximations

This module unites the probabilistic recurrence equations (`Recurrence.lean`) with the
characteristic polynomial and confluent Vandermonde theory (`CharPoly.lean`) to establish the
main results of `arXiv:2302.05568v1` (Sections 2, 3, and 4):

1. **Main theorem (Theorem `\label{Main-theorem}`, Eqs. `\label{Solution-psi(u)}`,
   `\label{system2-for-b}`)**:
   For any i.i.d. Gerber–Dickson claim sequence `Y` with bounded-support law `μ` on `{0, ..., m}`
   (`m ≥ 2`, `f(m) > 0`, `μ_Y < 1`), the ultimate ruin probability `ψ(u)` solves the order-`m`
   linear recurrence, has initial values `(ψ(1), ..., ψ(m))` uniquely determined by the invertible
   triangular system `ruinInitMatrix μ m`, and admits a unique confluent exponential-polynomial
   representation `ψ(u) = ∑_{k, j} b_{k, j} u^j z_k^u` for all `u ≥ 1`, together with the
   simple-roots specialization (`\label{Solution-for-simple-roots}`,
   `\label{system-for-b-simple-case}`).
2. **Discussion on the characteristic polynomial (Section 3.1, Items 1–6)**:
   Instantiation of `b_1 = 0` for `z_1 = 1`, Descartes' count of `2` positive roots, Cauchy's
   strict dominance `‖z‖ < z_2` for roots `z ≠ 1, z_2`, Hirst–Macey bound `0 < z_2 < 1`,
   complex-conjugate symmetry of `b_{k, j}` and real-valuedness of `ψ(u)`, and existence of a
   negative root when `m` is odd.
3. **Reduced recurrence equivalence (Section 3.2)**:
   Order-`(m - 1)` closed-form representation via `ruinAltLinearRecurrence μ m` and agreement of
   the non-unit root coefficients with the order-`m` system.
4. **Approximations `\hat{ψ}_1` and `\hat{ψ}_2` (Section 4, Eqs. `\label{Approximation-1}` and
   `\label{Approximation-2}`)**:
   Definitions `ruinApproxOne` and `ruinApproxTwo`, exactness of `ruinApproxTwo` at `u = 1, 2`,
   explicit closed form in `(f(0), f(1), μ_Y)`, and asymptotic convergence `ψ(u) / z_2^u → b_2 ≥ 0`.

## Main declarations

* `Papers.arxiv_2302_05568.canonRuinProb_main_theorem`,
  `Papers.arxiv_2302_05568.gerberDickson_main_theorem`,
  `Papers.arxiv_2302_05568.gerberDickson_simple_roots`
* `Papers.arxiv_2302_05568.signVariations_ruinCharPoly_claim`,
  `Papers.arxiv_2302_05568.card_pos_roots_ruinCharPoly_claim`,
  `Papers.arxiv_2302_05568.existsUnique_pos_root_ruinReducedPoly_claim`,
  `Papers.arxiv_2302_05568.ruinCharPoly_root_localization`,
  `Papers.arxiv_2302_05568.gerberDickson_coeff_one_eq_zero`,
  `Papers.arxiv_2302_05568.gerberDickson_coeff_star_eq_star`,
  `Papers.arxiv_2302_05568.exists_neg_root_ruinCharPoly_claim_of_odd`
* `Papers.arxiv_2302_05568.gerberDickson_alt_main_theorem`
* `Papers.arxiv_2302_05568.ruinApproxOne`, `Papers.arxiv_2302_05568.ruinApproxTwo`,
  `Papers.arxiv_2302_05568.ruinApproxTwo_one`, `Papers.arxiv_2302_05568.ruinApproxTwo_two`,
  `Papers.arxiv_2302_05568.ruinApproxTwo_eq_formula`,
  `Papers.arxiv_2302_05568.tendsto_gerberDicksonRuinProb_div_pos_root`

## Source correspondence

* `Articulo-6.tex` (`arXiv:2302.05568v1`):
  - Section 2 (`\label{Main-theorem}`, `\label{Solution-psi(u)}`, `\label{system2-for-b}`,
    `\label{Solution-for-simple-roots}`, `\label{system-for-b-simple-case}`):
    `gerberDickson_main_theorem`, `gerberDickson_simple_roots`.
  - Section 3.1, Items 1–6: `gerberDickson_coeff_one_eq_zero`, `signVariations_ruinCharPoly_claim`,
    `card_pos_roots_ruinCharPoly_claim`, `existsUnique_pos_root_ruinReducedPoly_claim`,
    `ruinCharPoly_root_localization`, `gerberDickson_coeff_star_eq_star`,
    `exists_neg_root_ruinCharPoly_claim_of_odd`.
  - Section 3.2: `gerberDickson_alt_main_theorem`.
  - Section 4 (`\label{Approximation-1}`, `\label{Approximation-2}`):
    `ruinApproxOne`, `ruinApproxTwo`, `ruinApproxTwo_one`, `ruinApproxTwo_two`,
    `ruinApproxTwo_eq_formula`, `tendsto_gerberDicksonRuinProb_div_pos_root`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped Matrix Topology

namespace Papers.arxiv_2302_05568

/-! ### 1. Characteristic Polynomial Bridges -/

section CharPolyBridges

/-- The characteristic polynomial of `ruinLinearRecurrence μ m` equals
`ruinCharPoly m (ruinRecCoeff μ)`. -/
theorem ruinLinearRecurrence_charPoly_eq (μ : Measure ℕ) (m : ℕ) :
    (ruinLinearRecurrence μ m).charPoly = ruinCharPoly m (ruinRecCoeff μ) :=
  (ruinCharPoly_eq_linearRecurrence_charPoly m (ruinRecCoeff μ)).symm

/-- The characteristic polynomial of `ruinAltLinearRecurrence μ m` equals
`ruinReducedPoly m (fun k ↦ claimTail μ k / claimPmf μ 0)`. -/
theorem ruinAltLinearRecurrence_charPoly_eq (μ : Measure ℕ) (m : ℕ) :
    (ruinAltLinearRecurrence μ m).charPoly =
      ruinReducedPoly m (fun k ↦ claimTail μ k / claimPmf μ 0) :=
  (ruinReducedPoly_eq_linearRecurrence_charPoly m (fun k ↦ claimTail μ k / claimPmf μ 0)).symm

/-- Factorization `(X - 1) * q = p` for the claim law `μ` supported on `{0, ..., m}`. -/
theorem X_sub_one_mul_ruinReducedPoly_claim {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hf0 : claimPmf μ 0 ≠ 0) :
    (X - 1) * ruinReducedPoly m (fun k ↦ claimTail μ k / claimPmf μ 0) =
      ruinCharPoly m (ruinRecCoeff μ) :=
  X_sub_one_mul_ruinReducedPoly hm
    (ruinRecCoeff_zero_eq_one_add_tail hf0)
    (fun _ hk _ ↦ ruinRecCoeff_eq_sub_tail hk)
    (ruinRecCoeff_last_eq_neg_tail hm hsupp)

/-- Sum identity `∑_{k=1}^{m-1} F̄(k) / f(0) = 1 - (1 - μ_Y) / f(0)` for bounded support. -/
theorem sum_claimTail_div_claimPmf_zero_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hf0 : claimPmf μ 0 ≠ 0) :
    ∑ k ∈ Finset.Icc 1 (m - 1), claimTail μ k / claimPmf μ 0 =
      1 - (1 - claimMean μ) / claimPmf μ 0 := by
  have hmean := claimMean_eq_sum_claimTail hsupp
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ', claimTail_zero] at hmean
  have hsum_Icc : ∑ k ∈ Finset.Icc 1 m', claimTail μ k / claimPmf μ 0 =
      (∑ k ∈ Finset.range m', claimTail μ (k + 1)) / claimPmf μ 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k hk; rw [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro k _; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]
  rw [show m' + 1 - 1 = m' by omega, hsum_Icc]
  have htail : ∑ k ∈ Finset.range m', claimTail μ (k + 1) = claimMean μ - (1 - claimPmf μ 0) := by
    linarith
  rw [htail]
  field_simp [hf0]
  ring

/-- Under `μ_Y < 1`, the sum of coefficients `β_k = F̄(k) / f(0)` is strictly less than `1`. -/
theorem sum_claimTail_div_claimPmf_zero_lt_one {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) :
    ∑ k ∈ Finset.Icc 1 (m - 1), claimTail μ k / claimPmf μ 0 < 1 := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  rw [sum_claimTail_div_claimPmf_zero_eq hm hsupp hf0.ne']
  have hpos : 0 < (1 - claimMean μ) / claimPmf μ 0 := div_pos (sub_pos.mpr hmean) hf0
  linarith

/-- Nonvanishing of the constant term of
`((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly` under `f(m) > 0` and `μ_Y < 1`. -/
theorem ruinLinearRecurrence_charPoly_coeff_zero_ne_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.coeff 0 ≠ 0 := by
  rw [LinearRecurrence.charPoly_map, Polynomial.coeff_map, show Complex.ofRealHom =
      (algebraMap ℝ ℂ) from rfl, Complex.coe_algebraMap, Complex.ofReal_ne_zero,
    ruinLinearRecurrence_charPoly_eq, coeff_zero_eq_eval_zero, ruinCharPoly_eval_zero (by omega)]
  exact neg_ne_zero.mpr (ruinRecCoeff_last_neg hm hsupp hfm hmean).ne

/-- Nonvanishing of the constant term of
`((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly` under `f(m) > 0` and `μ_Y < 1`. -/
theorem ruinAltLinearRecurrence_charPoly_coeff_zero_ne_zero {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0)
    (hfm : 0 < claimPmf μ m) (hmean : claimMean μ < 1) :
    ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly.coeff 0 ≠ 0 := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  rw [LinearRecurrence.charPoly_map, Polynomial.coeff_map, show Complex.ofRealHom =
      (algebraMap ℝ ℂ) from rfl, Complex.coe_algebraMap, Complex.ofReal_ne_zero,
    ruinAltLinearRecurrence_charPoly_eq, coeff_zero_eq_eval_zero, ruinReducedPoly_eval_zero hm]
  have htail : 0 < claimTail μ (m - 1) := claimTail_pos_of_lt_of_claimPmf_pos hfm (by omega)
  exact neg_ne_zero.mpr (div_pos htail hf0).ne'

end CharPolyBridges

/-! ### 2. Main Theorem and Simple-Roots Specialization -/

section MainTheoremSection

/-- **Main Theorem (Theorem `\label{Main-theorem}`, canonical measure)**:
For a bounded-support claim distribution `μ` on `{0, ..., m}` (`m ≥ 2`, `f(m) > 0`, `μ_Y < 1`),
`u ↦ canonRuinProb μ (u + 1)` solves `ruinLinearRecurrence μ m`, `(ψ(1), ..., ψ(m))` is the
unique solution of the triangular matrix system `ruinInitMatrix μ m`, and there exists a unique
coefficient vector `b` solving the confluent Vandermonde system `\label{system2-for-b}` such that
`ψ(u) = confluentExpPoly EC.charPoly b u` (`\label{Solution-psi(u)}`) for all `u ≥ 1`. -/
theorem canonRuinProb_main_theorem {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    let E := ruinLinearRecurrence μ m
    let EC := E.map Complex.ofRealHom
    E.IsSolution (fun u ↦ canonRuinProb μ (u + 1)) ∧
    ((ruinInitMatrix μ m).mulVec (fun i : Fin m ↦ canonRuinProb μ (i.1 + 1)) =
      ruinInitRhs μ m ∧ IsUnit (ruinInitMatrix μ m).det) ∧
    (∃! b : RootMultIdx EC.charPoly → ℂ,
      (confluentVandermonde EC.charPoly m).mulVec b =
        (fun i : Fin m ↦ (canonRuinProb μ (i.1 + 1) : ℂ)) ∧
      ∀ u : ℕ, 1 ≤ u → (canonRuinProb μ u : ℂ) = confluentExpPoly EC.charPoly b u) := by
  have hint := integrable_natCast_of_support_le hsupp
  let E := ruinLinearRecurrence μ m
  let EC := E.map Complex.ofRealHom
  have hsol : E.IsSolution (fun u ↦ canonRuinProb μ (u + 1)) :=
    isSolution_ruinLinearRecurrence_canon hm hsupp hmean
  have hsolC : EC.IsSolution (fun u ↦ (canonRuinProb μ (u + 1) : ℂ)) :=
    hsol.map Complex.ofRealHom
  have h0 := ruinLinearRecurrence_charPoly_coeff_zero_ne_zero hm hsupp hfm hmean
  obtain ⟨b₀, ⟨hb₀_mul, hb₀_val⟩, hb₀_uniq⟩ :=
    existsUnique_confluentExpPoly_of_isSolution h0 hsolC
  refine ⟨hsol, ⟨ruinInitMatrix_mulVec_canonRuinProb hint hmean m,
    isUnit_det_ruinInitMatrix hint hmean m⟩, b₀, ⟨?_, fun u hu ↦ ?_⟩, fun b ⟨hb1, hb2⟩ ↦ ?_⟩
  · simpa only [EC, LinearRecurrence.map_order, E, ruinLinearRecurrence_order] using hb₀_mul
  · have := hb₀_val u hu
    rwa [show u - 1 + 1 = u by omega] at this
  · refine hb₀_uniq b ⟨?_, fun u hu ↦ ?_⟩
    · simpa only [EC, LinearRecurrence.map_order, E, ruinLinearRecurrence_order] using hb1
    · rw [show u - 1 + 1 = u by omega]; exact hb2 u hu

/-- **Main Theorem (Theorem `\label{Main-theorem}`, general i.i.d. Gerber–Dickson process)**:
For any i.i.d. Gerber–Dickson risk process `Y` with common bounded-support law `μ` on `{0, ..., m}`
(`m ≥ 2`, `f(m) > 0`, `μ_Y < 1`), the ultimate ruin probability `ψ(u) = gerberDicksonRuinProb P u Y`
satisfies the order-`m` recurrence `\label{Recursive-relation-4}`, its initial values satisfy
`\label{Matrix-system-for-first-values-of-psi}`, and it is uniquely represented by
`\label{Solution-psi(u)}` with coefficients from `\label{system2-for-b}`. -/
theorem gerberDickson_main_theorem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    let E := ruinLinearRecurrence μ m
    let EC := E.map Complex.ofRealHom
    E.IsSolution (fun u ↦ gerberDicksonRuinProb P (u + 1) Y) ∧
    ((ruinInitMatrix μ m).mulVec (fun i : Fin m ↦ gerberDicksonRuinProb P (i.1 + 1) Y) =
      ruinInitRhs μ m ∧ IsUnit (ruinInitMatrix μ m).det) ∧
    (∃! b : RootMultIdx EC.charPoly → ℂ,
      (confluentVandermonde EC.charPoly m).mulVec b =
        (fun i : Fin m ↦ (gerberDicksonRuinProb P (i.1 + 1) Y : ℂ)) ∧
      ∀ u : ℕ, 1 ≤ u →
        (gerberDicksonRuinProb P u Y : ℂ) = confluentExpPoly EC.charPoly b u) := by
  have heq : ∀ u : ℕ, gerberDicksonRuinProb P u Y = canonRuinProb μ u :=
    gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law
  simpa only [heq] using canonRuinProb_main_theorem hm hsupp hfm hmean

/-- **Simple-Roots Closed Form (Eqs. `\label{Solution-for-simple-roots}` and
`\label{system-for-b-simple-case}`)**:
When the characteristic polynomial splits into `m` distinct nonzero complex linear factors
`∏ j, (X - C (z j))`, `gerberDicksonRuinProb P u Y = ∑ k, b k * z k ^ u` for all `u ≥ 1`,
where `b` is the unique solution to `(shiftedVandermonde z).mulVec b = (ψ(1), ..., ψ(m))`. -/
theorem gerberDickson_simple_roots {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1)
    {z : Fin m → ℂ} (hinj : Function.Injective z) (hz0 : ∀ j, z j ≠ 0)
    (hchar : ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly =
      ∏ j : Fin m, (X - C (z j))) :
    ∃! b : Fin m → ℂ,
      (shiftedVandermonde z).mulVec b =
        (fun i : Fin m ↦ (gerberDicksonRuinProb P (i.1 + 1) Y : ℂ)) ∧
      ∀ u : ℕ, 1 ≤ u →
        (gerberDicksonRuinProb P u Y : ℂ) = ∑ k : Fin m, b k * z k ^ u := by
  have heq : ∀ u : ℕ, gerberDicksonRuinProb P u Y = canonRuinProb μ u :=
    gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law
  simp_rw [heq]
  have hsol : ((ruinLinearRecurrence μ m).map Complex.ofRealHom).IsSolution
      (fun u ↦ (canonRuinProb μ (u + 1) : ℂ)) :=
    (isSolution_ruinLinearRecurrence_canon hm hsupp hmean).map Complex.ofRealHom
  obtain ⟨b₀, ⟨hb₀_mul, hb₀_val⟩, hb₀_uniq⟩ :=
    existsUnique_simpleExpPoly_of_isSolution hinj hz0 hchar hsol
  refine ⟨b₀, ⟨hb₀_mul, fun u hu ↦ ?_⟩, fun b ⟨hb1, hb2⟩ ↦ hb₀_uniq b ⟨hb1, fun u hu ↦ ?_⟩⟩
  · have := hb₀_val u hu
    rwa [show u - 1 + 1 = u by omega] at this
  · rw [show u - 1 + 1 = u by omega]; exact hb2 u hu

end MainTheoremSection

/-! ### 3. Section 3.1 (Root Properties) and Section 3.2 (Reduced Recurrence) -/

section DiscussionOnRoots

/-- Section 3.1, Item 2: The characteristic polynomial `ruinCharPoly m (ruinRecCoeff μ)` has
exactly `2` sign variations. -/
theorem signVariations_ruinCharPoly_claim {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    (ruinCharPoly m (ruinRecCoeff μ)).signVariations = 2 :=
  signVariations_ruinCharPoly_eq_two hm
    (one_pos.trans (ruinRecCoeff_zero_gt_one hm hsupp hfm hmean))
    (fun _ hk _ ↦ ruinRecCoeff_nonpos_of_pos hk)
    (ruinRecCoeff_last_neg hm hsupp hfm hmean)

/-- Section 3.1, Item 2: The characteristic polynomial `ruinCharPoly m (ruinRecCoeff μ)` has
exactly `2` positive real roots (counted with multiplicity). -/
theorem card_pos_roots_ruinCharPoly_claim {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    (ruinCharPoly m (ruinRecCoeff μ)).roots.countP (0 < ·) = 2 := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  exact card_pos_roots_ruinCharPoly_eq_two hm
    (X_sub_one_mul_ruinReducedPoly_claim hm hsupp hf0.ne')
    (one_pos.trans (ruinRecCoeff_zero_gt_one hm hsupp hfm hmean))
    (fun _ hk _ ↦ ruinRecCoeff_nonpos_of_pos hk)
    (ruinRecCoeff_last_neg hm hsupp hfm hmean)
    (fun _ _ ↦ div_nonneg (claimTail_nonneg μ _) hf0.le)
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩,
      div_pos (claimTail_pos_of_lt_of_claimPmf_pos hfm (by omega)) hf0⟩
    (sum_claimTail_div_claimPmf_zero_lt_one hm hsupp hmean)

/-- Section 3.1, Item 3: The reduced polynomial `q(y)` associated with `μ` has a unique positive
real root `z₂`. -/
theorem existsUnique_pos_root_ruinReducedPoly_claim {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    ∃! z₂ : ℝ, 0 < z₂ ∧
      (ruinReducedPoly m (fun k ↦ claimTail μ k / claimPmf μ 0)).IsRoot z₂ := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  exact existsUnique_pos_root_ruinReducedPoly hm
    (fun _ _ ↦ div_nonneg (claimTail_nonneg μ _) hf0.le)
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩,
      div_pos (claimTail_pos_of_lt_of_claimPmf_pos hfm (by omega)) hf0⟩

/-- Section 3.1, Items 3–4 (complete root localization for `μ`):
The unique positive root `z₂` of `q(y)` lies in `(0, 1)`; both `1` and `z₂` are simple roots of
`p(y)` over `ℂ`; every root `z ≠ 1` of `p(y)` satisfies `‖z‖ ≤ z₂ < 1`; and every root
`z ∉ {1, z₂}` of `p(y)` satisfies `‖z‖ < z₂`. -/
theorem ruinCharPoly_root_localization {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂)
    (hz₂_root : (ruinReducedPoly m (fun k ↦ claimTail μ k / claimPmf μ 0)).IsRoot z₂) :
    let pC := (ruinCharPoly m (ruinRecCoeff μ)).map Complex.ofRealHom
    (0 < z₂ ∧ z₂ < 1) ∧
    pC.rootMultiplicity (1 : ℂ) = 1 ∧
    pC.rootMultiplicity (z₂ : ℂ) = 1 ∧
    (∀ z : ℂ, pC.IsRoot z → z ≠ 1 → ‖z‖ ≤ z₂ ∧ z₂ < 1) ∧
    (∀ z : ℂ, pC.IsRoot z → z ≠ 1 → z ≠ (z₂ : ℂ) → ‖z‖ < z₂) := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  let β := fun k ↦ claimTail μ k / claimPmf μ 0
  have hβ_pos : ∀ k ∈ Finset.Icc 1 (m - 1), 0 < β k := fun k hk ↦ by
    simp only [Finset.mem_Icc] at hk
    exact div_pos (claimTail_pos_of_lt_of_claimPmf_pos hfm (by omega)) hf0
  have hβ_nn : ∀ k ∈ Finset.Icc 1 (m - 1), 0 ≤ β k := fun k hk ↦ (hβ_pos k hk).le
  have hβ_ex : ∃ k ∈ Finset.Icc 1 (m - 1), 0 < β k :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩,
      hβ_pos 1 (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)⟩
  have hfac := X_sub_one_mul_ruinReducedPoly_claim hm hsupp hf0.ne'
  have hsum := sum_claimTail_div_claimPmf_zero_lt_one hm hsupp hmean
  refine ⟨pos_root_ruinReducedPoly_mem_Ioo hm hβ_nn hsum hz₂_pos hz₂_root,
    rootMultiplicity_one_map_ruinCharPoly_eq_one hfac hsum,
    rootMultiplicity_pos_root_map_ruinCharPoly_eq_one hm hfac hβ_nn hβ_ex hsum hz₂_pos hz₂_root,
    fun z hz hne1 ↦ norm_le_pos_root_and_lt_one_of_isRoot_ruinCharPoly hm hfac hβ_nn hβ_ex hsum
      hz₂_pos hz₂_root hz hne1,
    fun z hz hne1 hnez₂ ↦ ?_⟩
  have hz_q : ((ruinReducedPoly m β).map Complex.ofRealHom).IsRoot z := by
    have h0 := hz.eq_zero
    rw [← hfac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      eval_mul, eval_sub, eval_X, eval_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)
  exact norm_lt_pos_root_of_isRoot_ruinReducedPoly_ne hm hβ_pos hz₂_pos hz₂_root hz_q hnez₂

/-- Section 3.1, Item 1: For the unique confluent representation `b` of `gerberDicksonRuinProb`,
the coefficient `b₁` attached to the simple root `z₁ = 1` vanishes (`b₁ = 0`). -/
theorem gerberDickson_coeff_one_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1)
    {b : RootMultIdx ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly → ℂ}
    (hb : ∀ u : ℕ, 1 ≤ u → (gerberDicksonRuinProb P u Y : ℂ) =
      confluentExpPoly ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly b u) :
    ∃ hmem : (1 : ℂ) ∈ ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.roots.toFinset,
      ∃ hpos : 0 < ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity 1,
        b ⟨⟨1, hmem⟩, ⟨0, hpos⟩⟩ = 0 := by
  have hint := integrable_natCast_of_support_le hsupp
  obtain ⟨z₂, ⟨hz₂_pos, hz₂_root⟩, _⟩ :=
    existsUnique_pos_root_ruinReducedPoly_claim hm hsupp hfm hmean
  have hloc := ruinCharPoly_root_localization hm hsupp hfm hmean hz₂_pos hz₂_root
  have hchar_eq : ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly =
      (ruinCharPoly m (ruinRecCoeff μ)).map Complex.ofRealHom := by
    rw [LinearRecurrence.charPoly_map, ruinLinearRecurrence_charPoly_eq]
  have h1_mult : ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity 1 =
      1 := by
    rw [hchar_eq]; exact hloc.2.1
  have hothers : ∀ z ∈ ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.roots,
      z ≠ 1 → ‖z‖ < 1 := by
    intro z hz hne1
    have hroot : ((ruinCharPoly m (ruinRecCoeff μ)).map Complex.ofRealHom).IsRoot z := by
      rw [← hchar_eq]
      exact (Polynomial.mem_roots
        ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly_monic.ne_zero).mp hz
    have hbd := hloc.2.2.2.1 z hroot hne1
    exact lt_of_le_of_lt hbd.1 hbd.2
  have hw_lim : Tendsto (fun n : ℕ ↦ (gerberDicksonRuinProb P (n + 1) Y : ℂ)) atTop (nhds 0) := by
    have hr := (tendsto_gerberDicksonRuinProb_atTop hY_meas hY_indep hY_law hint hmean).comp
      (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have h0 := confluentCoeff_one_eq_zero_of_tendsto_zero h1_mult hothers hw_lim
    (fun u hu ↦ by
      have := hb u hu
      rwa [show u - 1 + 1 = u by omega])
  refine ⟨_, _, h0⟩

/-- Section 3.1, Item 5: Conjugate symmetry `b_{z̄, j} = conj(b_{z, j})` of the confluent
exponential-polynomial coefficients. -/
theorem gerberDickson_coeff_star_eq_star {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1)
    {b : RootMultIdx ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly → ℂ}
    (hb : ∀ u : ℕ, 1 ≤ u → (gerberDicksonRuinProb P u Y : ℂ) =
      confluentExpPoly ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly b u)
    (z : ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.roots.toFinset)
    (j : Fin (((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity z.1)) :
    ∃ hmem : star z.1 ∈
        ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.roots.toFinset,
      ∃ hj : j.1 < ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity
          (star z.1),
        b ⟨⟨star z.1, hmem⟩, ⟨j.1, hj⟩⟩ = star (b ⟨z, j⟩) := by
  have h0 := ruinLinearRecurrence_charPoly_coeff_zero_ne_zero hm hsupp hfm hmean
  have hb' : ∀ u : ℕ, 1 ≤ u → (gerberDicksonRuinProb P ((u - 1) + 1) Y : ℂ) =
      confluentExpPoly ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly b u :=
    fun u hu ↦ by rw [show u - 1 + 1 = u by omega]; exact hb u hu
  exact ⟨_, _, confluentCoeff_star_eq_star
    (w := fun k ↦ gerberDicksonRuinProb P (k + 1) Y) h0 hb' z j⟩

/-- Section 3.1, Item 6: When `m ≥ 2` is odd and `f(m) > 0`, `ruinCharPoly m (ruinRecCoeff μ)`
has a strictly negative real root. -/
theorem exists_neg_root_ruinCharPoly_claim_of_odd {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hodd : Odd m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    ∃ r : ℝ, r < 0 ∧ (ruinCharPoly m (ruinRecCoeff μ)).IsRoot r := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  exact exists_neg_root_ruinCharPoly_of_odd hm hodd
    (X_sub_one_mul_ruinReducedPoly_claim hm hsupp hf0.ne')
    (div_pos (claimTail_pos_of_lt_of_claimPmf_pos hfm (by omega)) hf0)

private lemma confluentCoeff_alt_eq_of_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1)
    (hfac : (X - 1) * ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly =
      ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly)
    (hmult_eq : ∀ z : ℂ, z ≠ 1 →
      ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity z =
        ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity z)
    (hnot1 : ¬ ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly.IsRoot (1 : ℂ))
    {b₀ : RootMultIdx ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly → ℂ}
    (hb₀_uniq : ∀ b :
        RootMultIdx ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly → ℂ,
      (confluentVandermonde ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly
          ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).order).mulVec b =
        (fun i : Fin ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).order ↦
          (gerberDicksonRuinProb P (i.1 + 1) Y : ℂ)) ∧
      (∀ u : ℕ, 1 ≤ u → (gerberDicksonRuinProb P (u - 1 + 1) Y : ℂ) =
        confluentExpPoly ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly b u) →
      b = b₀)
    {b : RootMultIdx ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly → ℂ}
    (hb : ∀ u : ℕ, 1 ≤ u → (gerberDicksonRuinProb P u Y : ℂ) =
      confluentExpPoly ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly b u)
    (z : ((ruinAltLinearRecurrence μ m).map Complex.ofRealHom).charPoly.roots.toFinset)
    (j : Fin (((ruinAltLinearRecurrence μ m).map
      Complex.ofRealHom).charPoly.rootMultiplicity z.1)) :
    ∃ hmem : z.1 ∈ ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.roots.toFinset,
      ∃ hj : j.1 < ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity z.1,
        b₀ ⟨z, j⟩ = b ⟨⟨z.1, hmem⟩, ⟨j.1, hj⟩⟩ := by
  let EC := (ruinLinearRecurrence μ m).map Complex.ofRealHom
  let ECalt := (ruinAltLinearRecurrence μ m).map Complex.ofRealHom
  have hECalt_ne : ECalt.charPoly ≠ 0 := ECalt.charPoly_monic.ne_zero
  have hEC_ne : EC.charPoly ≠ 0 := EC.charPoly_monic.ne_zero
  have hmem_of : ∀ z' : ECalt.charPoly.roots.toFinset, z'.1 ∈ EC.charPoly.roots.toFinset := by
    intro z'
    have hz1 : z'.1 ≠ 1 := fun h ↦ by
      have hrt := (Polynomial.mem_roots hECalt_ne).mp (Multiset.mem_toFinset.mp z'.2)
      rw [h] at hrt
      exact hnot1 hrt
    have hpos : 0 < EC.charPoly.rootMultiplicity z'.1 := by
      rw [← hmult_eq z'.1 hz1]
      exact (Polynomial.rootMultiplicity_pos hECalt_ne).mpr
        ((Polynomial.mem_roots hECalt_ne).mp (Multiset.mem_toFinset.mp z'.2))
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hEC_ne).mpr ((Polynomial.rootMultiplicity_pos hEC_ne).mp hpos))
  have hj_of : ∀ (z' : ECalt.charPoly.roots.toFinset)
      (j' : Fin (ECalt.charPoly.rootMultiplicity z'.1)),
      j'.1 < EC.charPoly.rootMultiplicity z'.1 := by
    intro z' j'
    have hz1 : z'.1 ≠ 1 := fun h ↦ by
      have hrt := (Polynomial.mem_roots hECalt_ne).mp (Multiset.mem_toFinset.mp z'.2)
      rw [h] at hrt
      exact hnot1 hrt
    rw [← hmult_eq z'.1 hz1]
    exact j'.2
  let b_res : RootMultIdx ECalt.charPoly → ℂ :=
    fun ⟨z', j'⟩ ↦ b ⟨⟨z'.1, hmem_of z'⟩, ⟨j'.1, hj_of z' j'⟩⟩
  obtain ⟨hmem1, hpos1, hb1_zero⟩ :=
    gerberDickson_coeff_one_eq_zero hY_meas hY_indep hY_law hm hsupp hfm hmean hb
  have hmult1 : EC.charPoly.rootMultiplicity (1 : ℂ) = 1 := by
    have hmul_ne : (X - C (1 : ℂ)) * ECalt.charPoly ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero 1) hECalt_ne
    rw [← hfac, show (X - 1 : ℂ[X]) = X - C (1 : ℂ) by simp,
      Polynomial.rootMultiplicity_mul hmul_ne,
      Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero hnot1, add_zero]
  have hb_res_val : ∀ u : ℕ, 1 ≤ u →
      confluentExpPoly ECalt.charPoly b_res u = (gerberDicksonRuinProb P u Y : ℂ) := by
    intro u hu
    rw [hb u hu, confluentExpPoly_def, confluentExpPoly_def]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (RootMultIdx EC.charPoly))
      (fun kj ↦ kj.1.1 = 1)]
    have h1_sum : ∑ kj ∈ Finset.univ.filter (fun kj : RootMultIdx EC.charPoly ↦ kj.1.1 = 1),
        b kj * (u : ℂ) ^ kj.2.1 * kj.1.1 ^ u = 0 := by
      refine Finset.sum_eq_zero fun kj hkj ↦ ?_
      have h1 : kj.1.1 = 1 := (Finset.mem_filter.mp hkj).2
      have hj0 : kj.2.1 = 0 := by
        have hlt := kj.2.2
        have hmult_kj : EC.charPoly.rootMultiplicity kj.1.1 = 1 := by rw [h1, hmult1]
        omega
      have heq_idx : kj = ⟨⟨1, hmem1⟩, ⟨0, hpos1⟩⟩ :=
        Sigma.ext (Subtype.ext h1) ((Fin.heq_ext_iff (by rw [h1])).mpr hj0)
      rw [heq_idx, hb1_zero, zero_mul, zero_mul]
    rw [h1_sum, zero_add]
    symm
    refine Finset.sum_bij
      (fun kj _ ↦ ⟨⟨kj.1.1, hmem_of kj.1⟩, ⟨kj.2.1, hj_of kj.1 kj.2⟩⟩)
      (fun kj _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 ↦ by
        have hrt := (Polynomial.mem_roots hECalt_ne).mp (Multiset.mem_toFinset.mp kj.1.2)
        rw [h1] at hrt
        exact hnot1 hrt⟩)
      (fun ⟨z₁, j₁⟩ _ ⟨z₂, j₂⟩ _ h ↦ by
        have hz : z₁ = z₂ := Subtype.ext (congrArg (fun x ↦ x.1.1) h)
        subst hz
        have hj_eq : j₁.1 = j₂.1 := congrArg (fun x ↦ x.2.1) h
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq)))
      (fun kj hkj ↦ by
        have hz1 : kj.1.1 ≠ 1 := (Finset.mem_filter.mp hkj).2
        have hpos : 0 < ECalt.charPoly.rootMultiplicity kj.1.1 := by
          rw [hmult_eq kj.1.1 hz1]
          exact (Polynomial.rootMultiplicity_pos hEC_ne).mpr
            ((Polynomial.mem_roots hEC_ne).mp (Multiset.mem_toFinset.mp kj.1.2))
        refine ⟨⟨⟨kj.1.1, Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hECalt_ne).mpr
              ((Polynomial.rootMultiplicity_pos hECalt_ne).mp hpos))⟩,
          ⟨kj.2.1, by rw [hmult_eq kj.1.1 hz1]; exact kj.2.2⟩⟩, Finset.mem_univ _, ?_⟩
        exact Sigma.ext (Subtype.ext rfl) ((Fin.heq_ext_iff rfl).mpr rfl))
      (fun _ _ ↦ rfl)
  have hb_res_mul : (confluentVandermonde ECalt.charPoly ECalt.order).mulVec b_res =
      (fun i : Fin ECalt.order ↦ (gerberDicksonRuinProb P (i.1 + 1) Y : ℂ)) := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have h := hb_res_val (i.1 + 1) (Nat.succ_pos i.1)
    rw [confluentExpPoly_def] at h
    refine h.symm ▸ Finset.sum_congr rfl fun kj _ ↦ ?_
    rw [confluentVandermonde_def]
    push_cast
    ring
  have h_eq : b_res = b₀ := hb₀_uniq b_res ⟨hb_res_mul, fun u hu ↦ by
    rw [show u - 1 + 1 = u by omega]
    exact (hb_res_val u hu).symm⟩
  refine ⟨hmem_of z, hj_of z j, ?_⟩
  rw [← h_eq]

/-- Section 3.2: Equivalence of the order-`(m - 1)` reduced recurrence
`ruinAltLinearRecurrence μ m` and the order-`m` recurrence `ruinLinearRecurrence μ m`.
Every `u ↦ gerberDicksonRuinProb P (u + 1) Y` satisfies `ruinAltLinearRecurrence μ m`, the root
multiplicities on `z ≠ 1` coincide, and the unique `(m - 1)`-coefficient representation `b_alt`
on the roots of `q(y)` agrees with the non-unit root coefficients of `ruinLinearRecurrence μ m`. -/
theorem gerberDickson_alt_main_theorem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    let E := ruinLinearRecurrence μ m
    let EC := E.map Complex.ofRealHom
    let Ealt := ruinAltLinearRecurrence μ m
    let ECalt := Ealt.map Complex.ofRealHom
    (X - 1) * ECalt.charPoly = EC.charPoly ∧
    (∀ z : ℂ, z ≠ 1 → ECalt.charPoly.rootMultiplicity z = EC.charPoly.rootMultiplicity z) ∧
    Ealt.IsSolution (fun u ↦ gerberDicksonRuinProb P (u + 1) Y) ∧
    (∃! b_alt : RootMultIdx ECalt.charPoly → ℂ,
      (confluentVandermonde ECalt.charPoly (m - 1)).mulVec b_alt =
        (fun i : Fin (m - 1) ↦ (gerberDicksonRuinProb P (i.1 + 1) Y : ℂ)) ∧
      (∀ u : ℕ, 1 ≤ u →
        (gerberDicksonRuinProb P u Y : ℂ) = confluentExpPoly ECalt.charPoly b_alt u) ∧
      (∀ b : RootMultIdx EC.charPoly → ℂ,
        (∀ u : ℕ, 1 ≤ u →
          (gerberDicksonRuinProb P u Y : ℂ) = confluentExpPoly EC.charPoly b u) →
        ∀ (z : ECalt.charPoly.roots.toFinset) (j : Fin (ECalt.charPoly.rootMultiplicity z.1)),
          ∃ hmem : z.1 ∈ EC.charPoly.roots.toFinset,
            ∃ hj : j.1 < EC.charPoly.rootMultiplicity z.1,
              b_alt ⟨z, j⟩ = b ⟨⟨z.1, hmem⟩, ⟨j.1, hj⟩⟩)) := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  let E := ruinLinearRecurrence μ m
  let EC := E.map Complex.ofRealHom
  let Ealt := ruinAltLinearRecurrence μ m
  let ECalt := Ealt.map Complex.ofRealHom
  have hfac : (X - 1) * ECalt.charPoly = EC.charPoly := by
    rw [LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_map,
      ruinLinearRecurrence_charPoly_eq, ruinAltLinearRecurrence_charPoly_eq,
      ← X_sub_one_mul_ruinReducedPoly_claim hm hsupp hf0.ne']
    simp [Polynomial.map_mul, Polynomial.map_sub]
  have hECalt_ne : ECalt.charPoly ≠ 0 := ECalt.charPoly_monic.ne_zero
  have hmult_eq : ∀ z : ℂ, z ≠ 1 →
      ECalt.charPoly.rootMultiplicity z = EC.charPoly.rootMultiplicity z := by
    intro z hz1
    have hmul_ne : (X - C (1 : ℂ)) * ECalt.charPoly ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero 1) hECalt_ne
    rw [← hfac, show (X - 1 : ℂ[X]) = X - C (1 : ℂ) by simp,
      Polynomial.rootMultiplicity_mul hmul_ne,
      Polynomial.rootMultiplicity_X_sub_C]
    simp [hz1]
  have hnot1 : ¬ ECalt.charPoly.IsRoot (1 : ℂ) := by
    have hsum_lt := sum_claimTail_div_claimPmf_zero_lt_one hm hsupp hmean
    rw [LinearRecurrence.charPoly_map, ruinAltLinearRecurrence_charPoly_eq,
      Polynomial.IsRoot.def, show (1 : ℂ) = Complex.ofRealHom 1 from rfl,
      Polynomial.eval_map_apply, ruinReducedPoly_eval_one, map_sub, map_one]
    have hne : (∑ k ∈ Finset.Icc 1 (m - 1), claimTail μ k / claimPmf μ 0) ≠ 1 := hsum_lt.ne
    intro h0
    have h1 : Complex.ofRealHom (∑ k ∈ Finset.Icc 1 (m - 1), claimTail μ k / claimPmf μ 0) =
        Complex.ofRealHom 1 := by
      simpa using (sub_eq_zero.mp h0).symm
    exact hne (Complex.ofRealHom.injective h1)
  have hsol : Ealt.IsSolution (fun u ↦ gerberDicksonRuinProb P (u + 1) Y) :=
    isSolution_ruinAltLinearRecurrence hY_meas hY_indep hY_law hm hsupp hmean
  have hsolC : ECalt.IsSolution (fun u ↦ (gerberDicksonRuinProb P (u + 1) Y : ℂ)) :=
    hsol.map Complex.ofRealHom
  have h0 := ruinAltLinearRecurrence_charPoly_coeff_zero_ne_zero hm hsupp hfm hmean
  obtain ⟨b₀, ⟨hb₀_mul, hb₀_val⟩, hb₀_uniq⟩ :=
    existsUnique_confluentExpPoly_of_isSolution h0 hsolC
  refine ⟨hfac, hmult_eq, hsol, b₀, ⟨?_, fun u hu ↦ ?_, fun b hb z j ↦ ?_⟩,
      fun b ⟨hb1, hb2, _⟩ ↦ ?_⟩
  · simpa only [ECalt, LinearRecurrence.map_order, Ealt,
      ruinAltLinearRecurrence_order] using hb₀_mul
  · have := hb₀_val u hu
    rwa [show u - 1 + 1 = u by omega] at this
  · exact confluentCoeff_alt_eq_of_eq hY_meas hY_indep hY_law hm hsupp hfm hmean
      hfac hmult_eq hnot1 hb₀_uniq hb z j
  · refine hb₀_uniq b ⟨?_, fun u hu ↦ ?_⟩
    · simpa only [ECalt, LinearRecurrence.map_order, Ealt,
        ruinAltLinearRecurrence_order] using hb1
    · rw [show u - 1 + 1 = u by omega]; exact hb2 u hu

end DiscussionOnRoots

/-! ### 4. Approximations `\hat{ψ}_1` and `\hat{ψ}_2` (Section 4) -/

section Approximations

/-- Leading-root approximation `\hat{ψ}_1(u) = b₂ z₂^u` (Eq. `\label{Approximation-1}`). -/
def ruinApproxOne (b₂ z₂ : ℝ) (u : ℕ) : ℝ :=
  b₂ * z₂ ^ u

/-- Definitional unfolding of `ruinApproxOne`. -/
theorem ruinApproxOne_def (b₂ z₂ : ℝ) (u : ℕ) :
    ruinApproxOne b₂ z₂ u = b₂ * z₂ ^ u :=
  rfl

/-- Two-moment approximation `\hat{ψ}_2(u) = ψ(1) (ψ(2) / ψ(1))^{u - 1}`
(Eq. `\label{Approximation-2}`). -/
noncomputable def ruinApproxTwo (μ : Measure ℕ) (u : ℕ) : ℝ :=
  canonRuinProb μ 1 * (canonRuinProb μ 2 / canonRuinProb μ 1) ^ (u - 1)

/-- Definitional unfolding of `ruinApproxTwo`. -/
theorem ruinApproxTwo_def (μ : Measure ℕ) (u : ℕ) :
    ruinApproxTwo μ u = canonRuinProb μ 1 * (canonRuinProb μ 2 / canonRuinProb μ 1) ^ (u - 1) :=
  rfl

/-- `ruinApproxTwo μ u` written in terms of `gerberDicksonRuinProb P · Y` for any i.i.d. process
with claim law `μ`. -/
theorem ruinApproxTwo_eq_gerberDickson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ}
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (u : ℕ) :
    ruinApproxTwo μ u = gerberDicksonRuinProb P 1 Y *
      (gerberDicksonRuinProb P 2 Y / gerberDicksonRuinProb P 1 Y) ^ (u - 1) := by
  simp_rw [ruinApproxTwo_def, gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]

/-- Exactness of `\hat{ψ}_2(u)` at `u = 1` (Section 4). -/
@[simp]
theorem ruinApproxTwo_one (μ : Measure ℕ) :
    ruinApproxTwo μ 1 = canonRuinProb μ 1 := by
  simp [ruinApproxTwo_def]

/-- Exactness of `\hat{ψ}_2(u)` at `u = 2` whenever `canonRuinProb μ 1 ≠ 0` (Section 4). -/
theorem ruinApproxTwo_two {μ : Measure ℕ} (h1 : canonRuinProb μ 1 ≠ 0) :
    ruinApproxTwo μ 2 = canonRuinProb μ 2 := by
  simp only [ruinApproxTwo_def, Nat.reduceSub, pow_one]
  exact mul_div_cancel₀ _ h1

/-- Explicit formula for `ruinApproxTwo μ u` in terms of `f(0)`, `f(1)`, and `μ_Y`
(Eqs. `\label{psi(1)-formula}`, `\label{psi(2)-formula}`, `\label{Approximation-2}`). -/
theorem ruinApproxTwo_eq_formula {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) (u : ℕ) :
    ruinApproxTwo μ u =
      (1 - (1 - claimMean μ) / claimPmf μ 0) *
        ((1 - ((1 - claimMean μ) / claimPmf μ 0) * ((1 - claimPmf μ 1) / claimPmf μ 0)) /
          (1 - (1 - claimMean μ) / claimPmf μ 0)) ^ (u - 1) := by
  rw [ruinApproxTwo_def, canonRuinProb_one_eq hint hmean, canonRuinProb_two_eq hint hmean]

private lemma rootMultiplicity_eq_in_EC {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) {z₂ : ℝ} (hz₂_pos : 0 < z₂)
    (hz₂_root : (ruinReducedPoly m (fun k ↦ claimTail μ k / claimPmf μ 0)).IsRoot z₂) :
    ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity (z₂ : ℂ) = 1 := by
  have hloc := ruinCharPoly_root_localization hm hsupp hfm hmean hz₂_pos hz₂_root
  rw [LinearRecurrence.charPoly_map, ruinLinearRecurrence_charPoly_eq]
  exact hloc.2.2.1

/-- Asymptotic leading-term theorem justifying `\hat{ψ}_1(u) = b₂ z₂^u` (Section 4):
for the unique positive root `z₂ ∈ (0, 1)` of `q(y)` and its associated coefficient `b₂` in the
confluent representation `\label{Solution-psi(u)}`, `b₂` is real and nonnegative, and
`gerberDicksonRuinProb P u Y / z₂ ^ u → b₂` as `u → ∞`. -/
theorem tendsto_gerberDicksonRuinProb_div_pos_root {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1)
    {z₂ : ℝ} (hz₂_pos : 0 < z₂)
    (hz₂_root : (ruinReducedPoly m (fun k ↦ claimTail μ k / claimPmf μ 0)).IsRoot z₂)
    {b : RootMultIdx ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly → ℂ}
    (hb : ∀ u : ℕ, 1 ≤ u → (gerberDicksonRuinProb P u Y : ℂ) =
      confluentExpPoly ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly b u) :
    ∃ hmem : (z₂ : ℂ) ∈
        ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.roots.toFinset,
      ∃ hpos : 0 < ((ruinLinearRecurrence μ m).map Complex.ofRealHom).charPoly.rootMultiplicity
          (z₂ : ℂ),
        let b₂C := b ⟨⟨(z₂ : ℂ), hmem⟩, ⟨0, hpos⟩⟩
        b₂C.im = 0 ∧ 0 ≤ b₂C.re ∧
          Tendsto (fun u : ℕ ↦ gerberDicksonRuinProb P u Y / z₂ ^ u) atTop (nhds b₂C.re) := by
  let EC := (ruinLinearRecurrence μ m).map Complex.ofRealHom
  have hm2 : EC.charPoly.rootMultiplicity (z₂ : ℂ) = 1 :=
    rootMultiplicity_eq_in_EC hm hsupp hfm hmean hz₂_pos hz₂_root
  have hpos2 : 0 < EC.charPoly.rootMultiplicity (z₂ : ℂ) := by rw [hm2]; exact Nat.zero_lt_one
  have hmem2 : (z₂ : ℂ) ∈ EC.charPoly.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots EC.charPoly_monic.ne_zero).mpr
      ((Polynomial.rootMultiplicity_pos EC.charPoly_monic.ne_zero).mp hpos2))
  let idx₂ : RootMultIdx EC.charPoly := ⟨⟨(z₂ : ℂ), hmem2⟩, ⟨0, hpos2⟩⟩
  obtain ⟨hmem1, hpos1, hb1⟩ :=
    gerberDickson_coeff_one_eq_zero hY_meas hY_indep hY_law hm hsupp hfm hmean hb
  let idx₁ : RootMultIdx EC.charPoly := ⟨⟨1, hmem1⟩, ⟨0, hpos1⟩⟩
  have hb_star := gerberDickson_coeff_star_eq_star hm hsupp hfm hmean hb
    ⟨(z₂ : ℂ), hmem2⟩ ⟨0, hpos2⟩
  obtain ⟨hmem_star, hpos_star, hconj⟩ := hb_star
  have him : (b idx₂).im = 0 := by
    have heq_idx : (⟨⟨star (z₂ : ℂ), hmem_star⟩, ⟨0, hpos_star⟩⟩ : RootMultIdx EC.charPoly) =
        idx₂ :=
      Sigma.ext (Subtype.ext (by simp [idx₂])) ((Fin.heq_ext_iff (by simp [idx₂])).mpr rfl)
    change b ⟨⟨star (z₂ : ℂ), hmem_star⟩, ⟨0, hpos_star⟩⟩ = star (b idx₂) at hconj
    rw [heq_idx] at hconj
    have him' := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at him'
    linarith
  have hloc := ruinCharPoly_root_localization hm hsupp hfm hmean hz₂_pos hz₂_root
  have hchar_eq : EC.charPoly = (ruinCharPoly m (ruinRecCoeff μ)).map Complex.ofRealHom := by
    rw [LinearRecurrence.charPoly_map, ruinLinearRecurrence_charPoly_eq]
  have hz₂_lt1 : z₂ < 1 := hloc.1.2
  have hne12 : idx₁ ≠ idx₂ := by
    intro h
    have := congrArg (fun x : RootMultIdx EC.charPoly ↦ x.1.1) h
    simp only [idx₁, idx₂] at this
    have : (1 : ℝ) = z₂ := by exact_mod_cast this
    linarith
  have hsplit : ∀ n : ℕ, ((gerberDicksonRuinProb P (n + 1) Y / z₂ ^ (n + 1) : ℝ) : ℂ) =
      b idx₂ + ∑ kj ∈ (Finset.univ.erase idx₂).erase idx₁,
        b kj * ((n + 1 : ℕ) : ℂ) ^ kj.2.1 * (kj.1.1 / (z₂ : ℂ)) ^ (n + 1) := fun n ↦ by
    have hval := hb (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    rw [confluentExpPoly_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx₂),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ idx₁⟩),
      hb1, zero_mul, zero_mul, zero_add] at hval
    have hdiv := congrArg (· / ((z₂ : ℂ) ^ (n + 1))) hval
    have hzC_ne : (z₂ : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz₂_pos.ne')
    push_cast
    rw [hdiv, add_div, Finset.sum_div]
    congr 1
    · simp only [idx₂, pow_zero, mul_one]
      exact mul_div_cancel_right₀ _ hzC_ne
    · refine Finset.sum_congr rfl fun kj _ ↦ ?_
      rw [div_pow, Nat.cast_add, Nat.cast_one]
      ring
  have hsum0 : Tendsto (fun n : ℕ ↦ ∑ kj ∈ (Finset.univ.erase idx₂).erase idx₁,
      b kj * ((n + 1 : ℕ) : ℂ) ^ kj.2.1 * (kj.1.1 / (z₂ : ℂ)) ^ (n + 1)) atTop (nhds 0) := by
    have h0 : (0 : ℂ) = ∑ _kj ∈ (Finset.univ.erase idx₂).erase idx₁, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun kj hkj ↦ ?_
    have hne_1 : kj ≠ idx₁ := (Finset.mem_erase.mp hkj).1
    have hne_2 : kj ≠ idx₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hkj).2).1
    have h1_mult : EC.charPoly.rootMultiplicity 1 = 1 := by rw [hchar_eq]; exact hloc.2.1
    have hne1_val : kj.1.1 ≠ 1 := by
      intro h1
      apply hne_1
      rcases kj with ⟨⟨z, hz⟩, ⟨j, hj⟩⟩
      dsimp only at h1; subst h1
      have hj0 : j = 0 := by rw [h1_mult] at hj; omega
      subst hj0; rfl
    have hne2_val : kj.1.1 ≠ (z₂ : ℂ) := by
      intro h2
      apply hne_2
      rcases kj with ⟨⟨z, hz⟩, ⟨j, hj⟩⟩
      dsimp only at h2; subst h2
      have hj0 : j = 0 := by rw [hm2] at hj; omega
      subst hj0; rfl
    have hroot : ((ruinCharPoly m (ruinRecCoeff μ)).map Complex.ofRealHom).IsRoot kj.1.1 := by
      rw [← hchar_eq]
      exact (Polynomial.mem_roots EC.charPoly_monic.ne_zero).mp
        (Multiset.mem_toFinset.mp kj.1.2)
    have hlt_z₂ : ‖kj.1.1‖ < z₂ := hloc.2.2.2.2 kj.1.1 hroot hne1_val hne2_val
    have hlt1 : ‖kj.1.1 / (z₂ : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz₂_pos.le]
      exact (div_lt_one hz₂_pos).mpr hlt_z₂
    have hnorm : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ kj.2.1 *
        (kj.1.1 / (z₂ : ℂ)) ^ (n + 1)) atTop (nhds 0) := by
      have hcomp := (tendsto_pow_mul_geom_zero_aux hlt1 kj.2.1).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using hcomp
    simpa [mul_assoc] using (tendsto_const_nhds (x := b kj)).mul hnorm
  have hlimC : Tendsto (fun n : ℕ ↦ ((gerberDicksonRuinProb P (n + 1) Y / z₂ ^ (n + 1) : ℝ) : ℂ))
      atTop (nhds (b idx₂)) := by
    simp_rw [hsplit]
    simpa using tendsto_const_nhds.add hsum0
  have hlimR_shift : Tendsto (fun n : ℕ ↦ gerberDicksonRuinProb P (n + 1) Y / z₂ ^ (n + 1))
      atTop (nhds (b idx₂).re) := by
    have hre : Tendsto (fun n : ℕ ↦
        Complex.re ((gerberDicksonRuinProb P (n + 1) Y / z₂ ^ (n + 1) : ℝ) : ℂ))
        atTop (nhds (b idx₂).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlimC
    simpa only [Complex.ofReal_re] using hre
  have hlimR : Tendsto (fun u : ℕ ↦ gerberDicksonRuinProb P u Y / z₂ ^ u)
      atTop (nhds (b idx₂).re) :=
    (tendsto_add_atTop_iff_nat 1).mp hlimR_shift
  have hnonneg : 0 ≤ (b idx₂).re :=
    ge_of_tendsto hlimR (Eventually.of_forall fun u ↦
      div_nonneg (gerberDicksonRuinProb_nonneg P u Y) (pow_nonneg hz₂_pos.le u))
  exact ⟨hmem2, hpos2, him, hnonneg, hlimR⟩
where
  tendsto_pow_mul_geom_zero_aux {r : ℂ} (hr : ‖r‖ < 1) (j : ℕ) :
      Tendsto (fun n : ℕ ↦ (n : ℂ) ^ j * r ^ n) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ ↦ ‖(n : ℂ) ^ j * r ^ n‖) = fun n : ℕ ↦ (n : ℝ) ^ j * ‖r‖ ^ n := by
      ext n; simp [norm_pow]
    rw [hnorm]
    exact tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg r) hr

end Approximations

end Papers.arxiv_2302_05568
