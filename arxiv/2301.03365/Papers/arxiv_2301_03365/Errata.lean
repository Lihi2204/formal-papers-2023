module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Localized Bounded Below
   Approximate Schauder Frames are Finite Unions of Approximate Riesz Sequences",
   arXiv:2301.03365, https://arxiv.org/abs/2301.03365v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SchauderFrame.Approximate
public import Papers.arxiv_2301_03365.LocalizedASF
public import Papers.arxiv_2301_03365.WalshHadamard

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Formalization Notes: Genuine-Carrier Counterexamples and Sharp Repaired Statements

Lean-verified counterexamples on `lp (fun _ : ℕ ↦ 𝕜) 2` (`[RCLike 𝕜]`) and repaired theorems for
the compiled mathematical divergences in `LOCALIZED.tex`
(`arXiv:2301.03365v1`). Every declaration lives strictly inside
`namespace Papers.arxiv_2301_03365` and is proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* Line 148 remark on Hilbert-space Riesz representation equivalence:
  - `Papers.arxiv_2301_03365.erratum_line148_mp_counterexample`: the duplicated orthonormal basis
    `n ↦ lp.single 2 (n / 2) 1` on `lp (fun _ : ℕ ↦ 𝕜) 2` with Riesz functionals
    `n ↦ innerSL 𝕜 (τ n)` is a `2`-tight frame, unconditional ASF, and approximate Riesz sequence
    (`IsApproxRieszSequence`), yet is not a Riesz sequence for any `(A, B)`.
  - `Papers.arxiv_2301_03365.erratum_line148_repaired_mp`: repaired forward implication showing
    every symmetric Hilbert-space ARS is a finite union of Riesz sequences
    (`IsFiniteUnionOfRieszSequences`).
  - `Papers.arxiv_2301_03365.erratum_line148_mpr_counterexample`: the blockwise Walsh–Hadamard
    basis `Papers.arxiv_2301_03365.whBasis 𝕜` (from `Papers.arxiv_2301_03365.WalshHadamard`)
    is a `(1 / 4, 9 / 4)`-Riesz basis (and symmetric unconditional ASF under Riesz
    representation), yet admits no finite partition into diagonally dominant subfamilies
    (`¬ IsFiniteUnionOfDiagDominantPairs`, hence `¬ IsApproxRieszSequence`) — and in fact violates
    finite off-diagonal dominance for every `N ≥ 1` and every finite partition of `ℕ`.
  - `Papers.arxiv_2301_03365.erratum_line148_repaired_mpr`: repaired converse characterization
    linking Riesz bases to Hilbert frames and finite unions of Riesz sequences.
* Conjecture  under Definition :
  - `Papers.arxiv_2301_03365.erratum_conjecture_refutation_for`,
    `Papers.arxiv_2301_03365.erratum_conjecture_refutation_finiteUnion`,
    `Papers.arxiv_2301_03365.erratum_conjecture_refutation_pnat`,
    `Papers.arxiv_2301_03365.erratum_conjecture_refutation_finiteUnion_pnat`,
    `Papers.arxiv_2301_03365.erratum_conjecture_refutation_univ`,
    `Papers.arxiv_2301_03365.erratum_conjecture_refutation`: `whBasis 𝕜` refutes
    `BanachFeichtingerConjectureFor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)`, its finite-union form, their
    `1`-indexed `ℕ+` forms, `BanachFeichtingerConjectureUniv`, and `BanachFeichtingerConjecture`
    (whereas Theorem  holds once intrinsic localization is assumed).
* Line 201 equality `inf (a_n - b_n) = inf a_n - sup b_n` in the proof of Theorem :
  - `Papers.arxiv_2301_03365.erratum_line201_counterexample`: explicit `(2, 2)`-localized
    bounded-below unconditional ASF `(τ, f)` on `lp (fun _ : ℕ ↦ 𝕜) 2` for which the LHS of line
    201 on `Q = Set.univ` equals `1` while the RHS equals `1 / 2`.
  - `Papers.arxiv_2301_03365.erratum_line201_repaired_iInf_sub`: sharp repaired inequality
    `(⨅ n, a n) - (⨆ n, b n) ≤ ⨅ n, (a n - b n)`.

## Source correspondence

* `LOCALIZED.tex`: line 148 remark, Conjecture
  under Definition , and line 201 calculation.
* Companion narrative: `Papers/arxiv_2301_03365/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_03365

open Filter Set Topology NormedSpace InnerProductSpace PaperLib.InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Line 148 Remark: Forward & Converse Disproofs and Repairs -/

section Line148

private lemma innerSL_lp_single_div_two_eq_evalCLM (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    innerSL 𝕜 (lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜)) =
      lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2) := by
  ext x
  simp [innerSL_apply_apply, lp.inner_single_left, lp.evalCLM_apply]

private lemma norm_inner_lp_single_sq (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖⟪lp.single (2 : ℝ≥0∞) k (1 : 𝕜), x⟫_𝕜‖ ^ 2 = ‖x k‖ ^ 2 := by
  rw [lp.inner_single_left]
  simp

/-- **Hilbert-space ARS-to-Riesz-sequence counterexample**: on `lp (fun _ : ℕ ↦ 𝕜) 2`,
the duplicated canonical orthonormal basis `τ n := lp.single 2 (n / 2) 1` paired with its Riesz
functionals `n ↦ innerSL 𝕜 (τ n)` is a `2`-tight Hilbert frame, an unconditional approximate
Schauder frame (`S = 2 • id`), and an approximate Riesz sequence (`IsApproxRieszSequence`), yet
fails `IsRieszSequence 𝕜 τ A B` for every `A, B : ℝ` because `τ 0 = τ 1`. -/
theorem erratum_line148_mp_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    ∃ τ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2,
      IsTightFrame 𝕜 τ 2 ∧
        IsUnconditionalApproxSchauderFrame 𝕜 τ (fun n ↦ innerSL 𝕜 (τ n)) ∧
        IsApproxRieszSequence 𝕜 τ (fun n ↦ innerSL 𝕜 (τ n)) ∧
        (∀ A B : ℝ, ¬ IsRieszSequence 𝕜 τ A B) := by
  refine ⟨fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜), ?_, ?_, ?_, ?_⟩
  · refine isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨by norm_num, le_rfl, fun x ↦ ?_⟩)
    simp_rw [norm_inner_lp_single_sq]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum_x : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have htsum_x : (∑' k : ℕ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
      rw [h2] at hn
      simpa [Real.rpow_two] using hn.symm
    have heven : (fun k : ℕ ↦ ‖x ((2 * k) / 2)‖ ^ 2) = fun k : ℕ ↦ ‖x k‖ ^ 2 := by
      ext k
      rw [Nat.mul_div_right k two_pos]
    have hodd : (fun k : ℕ ↦ ‖x ((2 * k + 1) / 2)‖ ^ 2) = fun k : ℕ ↦ ‖x k‖ ^ 2 := by
      ext k
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
    have hsum_e : Summable (fun k : ℕ ↦ ‖x ((2 * k) / 2)‖ ^ 2) := heven ▸ hsum_x
    have hsum_o : Summable (fun k : ℕ ↦ ‖x ((2 * k + 1) / 2)‖ ^ 2) := hodd ▸ hsum_x
    have hsum : Summable (fun n : ℕ ↦ ‖x (n / 2)‖ ^ 2) := hsum_e.even_add_odd hsum_o
    have htsum : (∑' n : ℕ, ‖x (n / 2)‖ ^ 2) = 2 * ‖x‖ ^ 2 := by
      rw [← tsum_even_add_odd (f := fun n ↦ ‖x (n / 2)‖ ^ 2) hsum_e hsum_o,
        heven, hodd, htsum_x, two_mul]
    exact ⟨hsum, htsum.ge, htsum.le⟩
  · have hfn : (fun n : ℕ ↦ innerSL 𝕜 (lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))) =
        fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2) :=
      funext (innerSL_lp_single_div_two_eq_evalCLM 𝕜)
    rw [hfn]
    exact isUnconditionalApproxSchauderFrame_lp_two_dup 𝕜
  · have hfn : (fun n : ℕ ↦ innerSL 𝕜 (lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))) =
        fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2) :=
      funext (innerSL_lp_single_div_two_eq_evalCLM 𝕜)
    rw [hfn]
    exact isApproxRieszSequence_lp_two_dup 𝕜
  · intro A B hr
    have h01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
    have hsum0 : ∑ i ∈ ({0, 1} : Finset ℕ),
        (if i = 0 then (1 : 𝕜) else -1) •
          (lp.single (2 : ℝ≥0∞) (i / 2) (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2) = 0 := by
      rw [Finset.sum_pair h01]
      simp
    have hle := hr.le_norm_sum_sq {0, 1} (fun i ↦ if i = 0 then (1 : 𝕜) else -1)
    rw [hsum0, norm_zero, sq, mul_zero, Finset.sum_pair h01] at hle
    simp only [↓reduceIte, h01.symm, norm_one, norm_neg, one_pow] at hle
    linarith [(isRieszSequence_iff.mp hr).1]

/-- **Repaired Hilbert-space forward ARS theorem**: in a complete Hilbert space `H`, every
approximate Riesz sequence `(τ, fun n ↦ innerSL 𝕜 (τ n))` determined by Riesz representation
decomposes into finitely many Riesz sequences (`IsFiniteUnionOfRieszSequences 𝕜 τ`). -/
theorem erratum_line148_repaired_mp {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {τ : ℕ → H}
    (hr : IsApproxRieszSequence 𝕜 τ (fun n ↦ innerSL 𝕜 (τ n))) :
    IsFiniteUnionOfRieszSequences 𝕜 τ :=
  IsApproxRieszSequence.isFiniteUnionOfRieszSequences hr

/-- **Riesz-basis-to-ARS converse counterexample**: `whBasis 𝕜` is a `(1 / 4, 9 / 4)`-Riesz basis
of `lp (fun _ : ℕ ↦ 𝕜) 2` (and forms an unconditional ASF under Riesz representation), yet
violates diagonal dominance across every finite partition `ℕ = ⋃ j : Fin N, Q j` (`N > 0`): there
always exist `j`, `i ∈ Q j`, and a finite subset `F ⊆ {m ∈ Q j | m ≠ i}` with
`‖whBasis 𝕜 i‖ ^ 2 < ∑ m ∈ F, ‖⟪whBasis 𝕜 i, whBasis 𝕜 m.1⟫_𝕜‖`. Consequently
`¬ IsFiniteUnionOfDiagDominantPairs` and `¬ IsApproxRieszSequence`. -/
theorem erratum_line148_mpr_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    IsRieszBasis 𝕜 (whBasis 𝕜) (1 / 4) (9 / 4) ∧
      IsUnconditionalApproxSchauderFrame 𝕜 (whBasis 𝕜) (fun n ↦ innerSL 𝕜 (whBasis 𝕜 n)) ∧
      (∀ (N : ℕ) (Q : Fin N → Set ℕ), 0 < N → (⋃ j, Q j) = Set.univ →
        ∃ j : Fin N, ∃ i ∈ Q j, ∃ F : Finset {m : ℕ // m ∈ Q j ∧ m ≠ i},
          ‖whBasis 𝕜 i‖ ^ 2 < ∑ m ∈ F, ‖⟪whBasis 𝕜 i, whBasis 𝕜 m.1⟫_𝕜‖) ∧
      ¬ IsFiniteUnionOfDiagDominantPairs 𝕜 (whBasis 𝕜) (fun n ↦ innerSL 𝕜 (whBasis 𝕜 n)) ∧
      ¬ IsApproxRieszSequence 𝕜 (whBasis 𝕜) (fun n ↦ innerSL 𝕜 (whBasis 𝕜 n)) :=
  ⟨whBasis_isRieszBasis 𝕜, whBasis_isUnconditionalApproxSchauderFrame 𝕜,
    whBasis_offDiag_pigeonhole_gt 𝕜, whBasis_not_isFiniteUnionOfDiagDominantPairs 𝕜,
    fun hars ↦ whBasis_not_isFiniteUnionOfDiagDominantPairs 𝕜
      (isApproxRieszSequence_iff.mp hars).2⟩

/-- **Repaired Riesz-basis characterization**: while a Riesz basis need not be an approximate Riesz
sequence (`erratum_line148_mpr_counterexample`), every `(A, B)`-Riesz basis `τ` of `H` is an
`(A, B)`-Hilbert frame with `0 < ⨅ n, ‖τ n‖` and a finite union of Riesz sequences. -/
theorem erratum_line148_repaired_mpr {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {τ : ℕ → H} {A B : ℝ}
    (hb : IsRieszBasis 𝕜 τ A B) :
    IsHilbertFrame 𝕜 τ A B ∧ 0 < ⨅ n : ℕ, ‖τ n‖ ∧ IsFiniteUnionOfRieszSequences 𝕜 τ := by
  have hr : IsRieszSequence 𝕜 τ A B := (isRieszBasis_iff.mp hb).1
  have hA : 0 < A := (isRieszSequence_iff.mp hr).1
  have hpos : 0 < ⨅ n : ℕ, ‖τ n‖ := by
    refine (Real.sqrt_pos.mpr hA).trans_le (le_ciInf fun n ↦ ?_)
    have hsq := hr.le_norm_sum_sq {n} (fun _ ↦ (1 : 𝕜))
    simp only [Finset.sum_singleton, norm_one, one_pow, mul_one, one_smul] at hsq
    rw [← Real.sqrt_sq (norm_nonneg (τ n))]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨hb.isHilbertFrame, hpos, IsRieszSequence.isFiniteUnionOfRieszSequences hr⟩

end Line148

/-! ### 2. Conjecture Refutation Under Diagonal-Dominance Definition of ARS -/

section ConjectureRefutation

/-- **Refutation of the unrestricted Banach-space Feichtinger conjecture on `ℓ²(ℕ, 𝕜)`**: for
every `[RCLike 𝕜]`, `(whBasis 𝕜, fun n ↦ innerSL 𝕜 (whBasis 𝕜 n))` is an unconditional ASF and
bounded-below pair on `lp (fun _ : ℕ ↦ 𝕜) 2` that fails `IsFiniteUnionOfDiagDominantPairs`. -/
theorem erratum_conjecture_refutation_for (𝕜 : Type*) [RCLike 𝕜] :
    ¬ BanachFeichtingerConjectureFor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := fun h ↦
  whBasis_not_isFiniteUnionOfDiagDominantPairs 𝕜 <|
    banachFeichtingerConjectureFor_iff.mp h (whBasis 𝕜)
      (fun n ↦ innerSL 𝕜 (whBasis 𝕜 n))
      (whBasis_isUnconditionalApproxSchauderFrame 𝕜).isApproxSchauderFrame
      (whBasis_isBoundedBelowPair 𝕜)

/-- **Finite-union refutation of the unrestricted conjecture on `ℓ²(ℕ, 𝕜)`**: even allowing finite
unions of approximate Riesz sequences (`IsFiniteUnionOfApproxRieszSequences`), the unrestricted
statement fails on `lp (fun _ : ℕ ↦ 𝕜) 2` as witnessed by `whBasis 𝕜`. -/
theorem erratum_conjecture_refutation_finiteUnion (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∀ (τ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2)
        (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsApproxSchauderFrame 𝕜 τ f → IsBoundedBelowPair 𝕜 τ f →
        IsFiniteUnionOfApproxRieszSequences 𝕜 τ f := fun h ↦
  whBasis_not_isFiniteUnionOfDiagDominantPairs 𝕜
    (isFiniteUnionOfApproxRieszSequences_iff_isFiniteUnionOfDiagDominantPairs.mp
      (h (whBasis 𝕜) (fun n ↦ innerSL 𝕜 (whBasis 𝕜 n))
        (whBasis_isUnconditionalApproxSchauderFrame 𝕜).isApproxSchauderFrame
        (whBasis_isBoundedBelowPair 𝕜)))

/-- **`1`-indexed (`ℕ+`) refutation of the unrestricted conjecture on `ℓ²(ℕ, 𝕜)`**: there exists a
bounded-below approximate Schauder frame on `lp (fun _ : ℕ ↦ 𝕜) 2` failing
`IsApproxRieszSequencePNat`. -/
theorem erratum_conjecture_refutation_pnat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∀ (τ : ℕ+ → lp (fun _ : ℕ ↦ 𝕜) 2)
        (f : ℕ+ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsApproxSchauderFramePNat 𝕜 τ f → IsBoundedBelowPairPNat 𝕜 τ f →
        IsApproxRieszSequencePNat 𝕜 τ f :=
  (banachFeichtingerConjectureFor_iff_pnat 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)).not.mp
    (erratum_conjecture_refutation_for 𝕜)

/-- **`1`-indexed (`ℕ+`) finite-union refutation on `ℓ²(ℕ, 𝕜)`**: there exists a bounded-below
approximate Schauder frame on `lp (fun _ : ℕ ↦ 𝕜) 2` failing
`IsFiniteUnionOfApproxRieszSequencesPNat`. -/
theorem erratum_conjecture_refutation_finiteUnion_pnat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∀ (τ : ℕ+ → lp (fun _ : ℕ ↦ 𝕜) 2)
        (f : ℕ+ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsApproxSchauderFramePNat 𝕜 τ f → IsBoundedBelowPairPNat 𝕜 τ f →
        IsFiniteUnionOfApproxRieszSequencesPNat 𝕜 τ f := by
  intro h
  apply erratum_conjecture_refutation_finiteUnion 𝕜
  intro τ f hf hb
  have hf1 : IsApproxSchauderFramePNat 𝕜 (τ ∘ PNat.natPred) (f ∘ PNat.natPred) := by
    rw [isApproxSchauderFramePNat_iff_zero]
    simpa [Function.comp_def, Nat.natPred_succPNat] using hf
  have hb1 : IsBoundedBelowPairPNat 𝕜 (τ ∘ PNat.natPred) (f ∘ PNat.natPred) := by
    rw [isBoundedBelowPairPNat_iff_zero]
    simpa [Function.comp_def, Nat.natPred_succPNat] using hb
  have hfu := isFiniteUnionOfApproxRieszSequencesPNat_iff_zero.mp (h _ _ hf1 hb1)
  simpa [Function.comp_def, Nat.natPred_succPNat] using hfu

/-- **Universe-polymorphic global refutation of the unrestricted conjecture**: for every
`[RCLike 𝕜]`, `BanachFeichtingerConjectureUniv 𝕜` is false, witnessed by the separable Banach
space `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem erratum_conjecture_refutation_univ.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ¬ BanachFeichtingerConjectureUniv.{u} 𝕜 := by
  intro h
  let _ := (whBasis_isUnconditionalApproxSchauderFrame 𝕜).isApproxSchauderFrame.separableSpace
  exact erratum_conjecture_refutation_for 𝕜
    (banachFeichtingerConjectureUniv_iff.mp h (lp (fun _ : ℕ ↦ 𝕜) 2))

/-- **Global refutation of `BanachFeichtingerConjecture 𝕜`**: false for every `[RCLike 𝕜]` (in
particular `ℝ` and `ℂ`) on `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem erratum_conjecture_refutation (𝕜 : Type) [RCLike 𝕜] :
    ¬ BanachFeichtingerConjecture 𝕜 := fun h ↦
  erratum_conjecture_refutation_univ.{0} 𝕜 (banachFeichtingerConjecture_iff.mp h)

end ConjectureRefutation

/-! ### 3. Line 201 Proof Step (`inf (a_n - b_n) = inf a_n - sup b_n`) Counterexample & Repair -/

section Line201Equality

private noncomputable def errataLine201Primal (𝕜 : Type*) [RCLike 𝕜] :
    ℕ → lp (fun _ : ℕ ↦ 𝕜) 2
  | 0 => (2 : 𝕜) • lp.single (2 : ℝ≥0∞) 0 (1 : 𝕜)
  | 1 => lp.single (2 : ℝ≥0∞) 1 (1 : 𝕜) + (1 / 2 : 𝕜) • lp.single (2 : ℝ≥0∞) 0 (1 : 𝕜)
  | n + 2 => lp.single (2 : ℝ≥0∞) (n + 2) (1 : 𝕜)

private noncomputable def errataLine201Dual (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n

private lemma errataLine201_pair (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    errataLine201Dual 𝕜 n (errataLine201Primal 𝕜 m) =
      if n = 0 ∧ m = 0 then (2 : 𝕜)
      else if n = 0 ∧ m = 1 then (1 / 2 : 𝕜)
      else if n = m then (1 : 𝕜)
      else 0 := by
  simp only [errataLine201Dual, lp.evalCLM_apply]
  rcases m with _ | _ | m
  · rcases n with _ | _ | n <;> simp [errataLine201Primal]
  · rw [errataLine201Primal, lp.coeFn_add, lp.coeFn_smul]
    rcases n with _ | _ | n <;>
      simp [Pi.add_apply, Pi.smul_apply, lp.single_apply]
  · rcases n with _ | _ | n
    · simp [errataLine201Primal]
    · simp [errataLine201Primal]
    · simp only [errataLine201Primal, lp.single_apply, Pi.single_apply,
        Nat.add_eq_zero_iff, Nat.add_right_cancel_iff]
      by_cases hnm : n = m <;> simp [hnm]

private lemma errataLine201_isASF (𝕜 : Type*) [RCLike 𝕜] :
    IsUnconditionalApproxSchauderFrame 𝕜 (errataLine201Primal 𝕜) (errataLine201Dual 𝕜) := by
  let e0 : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single (2 : ℝ≥0∞) 0 (1 : 𝕜)
  let ev0 := lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 0
  let ev1 := lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 1
  let S_clm : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    ContinuousLinearMap.id 𝕜 _ + (ev0 + (1 / 2 : 𝕜) • ev1).smulRight e0
  let S_inv : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    ContinuousLinearMap.id 𝕜 _ - ((1 / 2 : 𝕜) • ev0 + (1 / 4 : 𝕜) • ev1).smulRight e0
  have hL : ∀ x, S_inv (S_clm x) = x := by
    intro x
    ext k
    simp only [S_inv, S_clm, sub_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev0, ev1, lp.evalCLM_apply, e0,
      lp.single_apply, Pi.single_apply]
    rcases k with _ | _ | k
    · simp only [↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, add_zero]
      field_simp
      ring
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero, add_zero, sub_zero]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero, add_zero, sub_zero]
  have hR : ∀ x, S_clm (S_inv x) = x := by
    intro x
    ext k
    simp only [S_inv, S_clm, sub_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev0, ev1, lp.evalCLM_apply, e0,
      lp.single_apply, Pi.single_apply]
    rcases k with _ | _ | k
    · simp only [↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, sub_zero]
      field_simp
      ring
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero, sub_zero, add_zero]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero, sub_zero, add_zero]
  let S : lp (fun _ : ℕ ↦ 𝕜) 2 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    { toLinearMap := S_clm.toLinearMap
      invFun := S_inv
      left_inv := hL
      right_inv := hR
      continuous_toFun := S_clm.continuous
      continuous_invFun := S_inv.continuous }
  refine isUnconditionalApproxSchauderFrame_iff.mpr ⟨S, fun x ↦ ?_⟩
  have hsingle : HasSum (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (x n)) x :=
    lp.hasSum_single (p := 2) (by norm_num) x
  have h0 : HasSum (fun n : ℕ ↦ if n = 0 then x 0 • e0 else 0) (x 0 • e0) :=
    hasSum_ite_eq 0 (x 0 • e0)
  have h1 : HasSum (fun n : ℕ ↦ if n = 1 then ((1 / 2 : 𝕜) * x 1) • e0 else 0)
      (((1 / 2 : 𝕜) * x 1) • e0) :=
    hasSum_ite_eq 1 (((1 / 2 : 𝕜) * x 1) • e0)
  have hsum := (hsingle.add h0).add h1
  have htarget : S x = x + x 0 • e0 + ((1 / 2 : 𝕜) * x 1) • e0 := by
    change S_clm x = _
    simp only [S_clm, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, ev0, ev1,
      lp.evalCLM_apply]
    rw [add_smul, add_assoc]
  rw [htarget]
  refine hsum.congr_fun fun n ↦ ?_
  rcases n with _ | _ | n
  · simp [errataLine201Primal, errataLine201Dual, lp.evalCLM_apply, e0, two_smul, ← lp.single_smul,
      smul_add]
  · simp [errataLine201Primal, errataLine201Dual, lp.evalCLM_apply, e0, ← lp.single_smul,
      smul_add, mul_comm]
  · simp [errataLine201Primal, errataLine201Dual, lp.evalCLM_apply, ← lp.single_smul]

/-- **Counterexample to the infimum-of-difference equality**: on `lp (fun _ : ℕ ↦ 𝕜) 2`,
there exist a bounded-below, intrinsically `(2, 2)`-localized unconditional approximate Schauder
frame `(τ, f)` (`IsUnconditionalApproxSchauderFrame`, `IsApproxSchauderFrame`,
`IsBoundedBelowPair`, `IsLocalizedPairWith 𝕜 2 2`) such that on `Q = Set.univ : Set ℕ`,
`⨅ n : Q, (‖f n.1 (τ n.1)‖ - ∑' m : {m // m ∈ Q ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) = 1`, whereas
`(⨅ n : Q, ‖f n.1 (τ n.1)‖) - (⨆ n : Q, ∑' m : {m // m ∈ Q ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) = 1 / 2`.
Hence `⨅ n, (a n - b n) = (⨅ n, a n) - (⨆ n, b n)` does not hold in general even for localized
bounded-below ASFs. -/
theorem erratum_line201_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (τ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2) (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsUnconditionalApproxSchauderFrame 𝕜 τ f ∧
        IsApproxSchauderFrame 𝕜 τ f ∧
        IsBoundedBelowPair 𝕜 τ f ∧
        IsLocalizedPairWith 𝕜 2 2 τ f ∧
        (⨅ n : (Set.univ : Set ℕ),
            (‖f n.1 (τ n.1)‖ -
              ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) = 1) ∧
        ((⨅ n : (Set.univ : Set ℕ), ‖f n.1 (τ n.1)‖) -
            (⨆ n : (Set.univ : Set ℕ),
              ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) = 1 / 2) ∧
        (⨅ n : (Set.univ : Set ℕ),
            (‖f n.1 (τ n.1)‖ -
              ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) ≠
          (⨅ n : (Set.univ : Set ℕ), ‖f n.1 (τ n.1)‖) -
            (⨆ n : (Set.univ : Set ℕ),
              ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖)) := by
  let τ := errataLine201Primal 𝕜
  let f := errataLine201Dual 𝕜
  have hdiag : ∀ n : ℕ, ‖f n (τ n)‖ = if n = 0 then 2 else 1 := fun n ↦ by
    rcases n with _ | _ | n <;> simp [f, τ, errataLine201_pair, RCLike.norm_ofNat]
  have hoff : ∀ n : (Set.univ : Set ℕ),
      (∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) =
        if n.1 = 0 then (1 / 2 : ℝ) else 0 := fun ⟨n, _⟩ ↦ by
    rcases n with _ | _ | n
    · let m₁ : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ 0} := ⟨1, Set.mem_univ 1, one_ne_zero⟩
      have hsing : (∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ 0}, ‖f 0 (τ m.1)‖) =
          ‖f 0 (τ 1)‖ := by
        refine tsum_eq_single m₁ fun ⟨k, _, hk0⟩ hk_ne ↦ ?_
        have hk1 : k ≠ 1 := fun h ↦ hk_ne (Subtype.ext h)
        simp [f, τ, errataLine201_pair, hk0, hk0.symm, hk1]
      rw [hsing]
      simp [f, τ, errataLine201_pair, RCLike.norm_ofNat]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hz : ∀ m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ 1}, ‖f 1 (τ m.1)‖ = 0 := by
        rintro ⟨k, _, hk1⟩
        simp [f, τ, errataLine201_pair, hk1.symm]
      simp only [hz, tsum_zero]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hz : ∀ m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n + 2},
          ‖f (n + 2) (τ m.1)‖ = 0 := by
        rintro ⟨k, _, hkn⟩
        simp [f, τ, errataLine201_pair, hkn.symm]
      simp only [hz, tsum_zero]
  have hloc : IsLocalizedPairWith 𝕜 2 2 τ f := by
    refine isLocalizedPairWith_iff.mpr ⟨one_lt_two, by norm_num, fun n m ↦ ?_⟩
    rw [errataLine201_pair]
    split_ifs with h00 h01 hnm
    · rcases h00 with ⟨rfl, rfl⟩
      simp [RCLike.norm_ofNat]
    · rcases h01 with ⟨rfl, rfl⟩
      have h12 : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by simp [RCLike.norm_ofNat]
      have hpow : (1 + |((0 : ℕ) : ℝ) - (1 : ℕ)|) ^ (2 : ℝ) = 4 := by norm_num
      rw [h12, hpow]
      norm_num
    · subst hnm
      simp only [sub_self, abs_zero, add_zero, Real.one_rpow, div_one, norm_one]
      norm_num
    · rw [norm_zero]
      positivity
  have hasf := errataLine201_isASF 𝕜
  have hb : IsBoundedBelowPair 𝕜 τ f := isBoundedBelowPair_iff.mpr ⟨1, zero_lt_one, fun n ↦ by
    rw [hdiag n]; split_ifs <;> norm_num⟩
  have hLHS : (⨅ n : (Set.univ : Set ℕ),
      (‖f n.1 (τ n.1)‖ -
        ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖)) = 1 := by
    have hpt : ∀ n : (Set.univ : Set ℕ),
        ‖f n.1 (τ n.1)‖ -
          ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖ =
          if n.1 = 0 then (3 / 2 : ℝ) else 1 := fun ⟨n, hn⟩ ↦ by
      rw [hdiag n, hoff ⟨n, hn⟩]
      split_ifs <;> norm_num
    have hbdd : BddBelow (Set.range fun n : (Set.univ : Set ℕ) ↦
        ‖f n.1 (τ n.1)‖ -
          ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) :=
      ⟨1, Set.forall_mem_range.mpr fun n ↦ by rw [hpt n]; split_ifs <;> norm_num⟩
    refine le_antisymm ?_ (le_ciInf fun n ↦ by rw [hpt n]; split_ifs <;> norm_num)
    exact (ciInf_le hbdd ⟨1, Set.mem_univ 1⟩).trans_eq (by rw [hpt ⟨1, Set.mem_univ 1⟩]; norm_num)
  have hinf_diag : (⨅ n : (Set.univ : Set ℕ), ‖f n.1 (τ n.1)‖) = 1 := by
    have hbdd : BddBelow (Set.range fun n : (Set.univ : Set ℕ) ↦ ‖f n.1 (τ n.1)‖) :=
      ⟨1, Set.forall_mem_range.mpr fun n ↦ by rw [hdiag n.1]; split_ifs <;> norm_num⟩
    refine le_antisymm ?_ (le_ciInf fun n ↦ by rw [hdiag n.1]; split_ifs <;> norm_num)
    exact (ciInf_le hbdd ⟨1, Set.mem_univ 1⟩).trans_eq (by rw [hdiag 1]; norm_num)
  have hsup_off : (⨆ n : (Set.univ : Set ℕ),
      ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) = 1 / 2 := by
    have hbdd : BddAbove (Set.range fun n : (Set.univ : Set ℕ) ↦
        ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) :=
      ⟨1 / 2, Set.forall_mem_range.mpr fun n ↦ by rw [hoff n]; split_ifs <;> norm_num⟩
    refine le_antisymm
      (Real.iSup_le (fun n ↦ by rw [hoff n]; split_ifs <;> norm_num) (by norm_num)) ?_
    have h0 : (∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ 0}, ‖f 0 (τ m.1)‖) = 1 / 2 := by
      simpa using hoff ⟨0, Set.mem_univ 0⟩
    exact h0.symm.le.trans (le_ciSup hbdd ⟨0, Set.mem_univ 0⟩)
  refine ⟨τ, f, hasf, hasf.isApproxSchauderFrame, hb, hloc, hLHS, ?_, ?_⟩
  · rw [hinf_diag, hsup_off]; norm_num
  · rw [hLHS, hinf_diag, hsup_off]; norm_num

/-- **Sharp infimum-of-difference lower bound**: for any nonempty index type `α` and bounded-below
`a : α → ℝ`, bounded-above `b : α → ℝ`, one always has `(⨅ n, a n) - (⨆ n, b n) ≤ ⨅ n, (a n - b n)`.
-/
theorem erratum_line201_repaired_iInf_sub {α : Type*} [Nonempty α] (a b : α → ℝ)
    (ha : BddBelow (Set.range a)) (hb : BddAbove (Set.range b)) :
    (⨅ n, a n) - (⨆ n, b n) ≤ ⨅ n, (a n - b n) :=
  le_ciInf fun n ↦ sub_le_sub (ciInf_le ha n) (le_ciSup hb n)

end Line201Equality

end Papers.arxiv_2301_03365
