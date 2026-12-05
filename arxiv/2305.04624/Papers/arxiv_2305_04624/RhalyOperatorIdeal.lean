module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Patra, Jyoti Rani, Sanjay Kumar
   Mahto, "Spectral properties of the Rhaly operator on weighted null sequence spaces and
   associated operator ideals", arXiv:2305.04624, https://arxiv.org/abs/2305.04624. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.AdditiveSNumber
public import PaperLib.Analysis.SequenceSpace.WeightedC0

import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Operator Ideals Associated with the Rhaly Operator

This module formalizes the $s$-type operator ideal theory of Patra, Rani, and Mahto
(`arXiv:2305.04624` / `arXiv:2305.04624v1`, Section 5) under standard Lean axioms, building on
`PaperLib.Analysis.OperatorIdeal.AdditiveSNumber` and
`PaperLib.Analysis.SequenceSpace.WeightedC0`.

## Main declarations

* `IsMultiplicativeSNumberSequence` and `isMultiplicativeSNumberSequence_approximation`:
  multiplicative $s$-number sequences in the sense of Pietsch.
* `rhalyWeightedC0Domain`, `MemRhalyIdeal`, and `memRhalyIdeal_of_le`: the sequence space
  $\chi_{c_0(r)}$, $s$-type operator ideal membership $\chi_{c_0(r)}^{(s)}$, and monotonicity
  under weight comparison $r_n \le t_n$.
* `rhalyBanachIdeal` and `isClosedBanachIdeal_rhalyBanachIdeal`: proof that $\chi_{c_0(r)}^{(s)}$
  is a Banach operator ideal when $\{a_n\} \in c_0(r)$, and is norm-closed when
  $\{n a_n\} \in c_0(r)$.
* `rhalyQuasiNormVal`, `rhalyIdealQuasiNorm`, `opNorm_le_rhalyIdealQuasiNorm`, and
  `isCompleteBanachIdeal_rhalyIdealQuasiNorm`: the quasi-norm $Q^{(s)}$ ($c = 2$), operator-norm
  domination $\|T\| \le Q^{(s)}(T)$, and completeness of $(\chi_{c_0(r)}^{(s)}, Q^{(s)})$ under
  the repaired joint hypotheses $\{a_n\} \in c_0(r)$ and $\sup_i |a_i| r_i = 1$.
* `exists_rhalyIdealQuasiNorm_witness` and `exists_sup_eq_one_not_banachOperatorIdeal`: joint
  non-vacuity witness and counterexample showing $\sup_i |a_i| r_i = 1$ alone without
  $\{a_n\} \in c_0(r)$ fails to produce a Banach operator ideal.

## Source correspondence

* `Manuscript.tex:774-811` (Section 5 definitions and `\label{lemma12}`):
  `TauCeti.SNumbers.IsSNumberSequence`, `OperatorIdeal.IsAdditiveSNumberSequence`,
  `OperatorIdeal.BanachOperatorIdeal`, `OperatorIdeal.BanachIdealQuasiNorm`,
  `OperatorIdeal.IsClosedBanachIdeal`, `TauCeti.SNumbers.IsSNumberSequence.abs_sub_le`, and
  `IsMultiplicativeSNumberSequence`.
* `Manuscript.tex:812-824`: `rhalyWeightedC0Domain`, `MemRhalyIdeal`, `memRhalyIdeal_of_le`.
* `Manuscript.tex:837-845`: `rhalyBanachIdeal`, `isClosedBanachIdeal_rhalyBanachIdeal`.
* `Manuscript.tex:885-977`: `rhalyQuasiNormVal`, `rhalyIdealQuasiNorm`,
  `opNorm_le_rhalyIdealQuasiNorm`, `isCompleteBanachIdeal_rhalyIdealQuasiNorm`, and
  `exists_sup_eq_one_not_banachOperatorIdeal`.

## Formalization Notes

In `Manuscript.tex:888-891`, the quasi-norm and completeness theorem states only
`sup_i |a_i| r_i = 1` without repeating the hypothesis `{a_n} ∈ c_0(r)` needed for rank-one
operators `x' ⊗ y` to belong to `χ_{c_0(r)}^{(s)}`; `exists_sup_eq_one_not_banachOperatorIdeal`
exhibits `a ≡ 1`, `r ≡ 1` satisfying `sup_i |a_i| r_i = 1` where `χ_{c_0(r)}^{(s)}` excludes
nonzero rank-one operators.
-/

namespace Papers.arxiv_2305_04624

public section

open Filter Topology
open scoped NNReal BigOperators

section SNumberPreliminaries

universe u

/-- A multiplicative `s`-number sequence in the sense of Pietsch: an `s`-number sequence
satisfying `s (T ∘L S) (m + n) ≤ s T m * s S n` (matching 1-based `s_{m + n - 1}`). -/
structure IsMultiplicativeSNumberSequence {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (s : TauCeti.SNumbers.SNumberFamily 𝕜) : Prop
    extends TauCeti.SNumbers.IsSNumberSequence s where
  /-- Mixed-index multiplicativity `s (T ∘L S) (m + n) ≤ s T m * s S n`. -/
  comp_add_le : ∀ {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (T : Y →L[𝕜] Z) (S : X →L[𝕜] Y) (m n : ℕ), s (T ∘L S) (m + n) ≤ s T m * s S n

/-- Unfolding characterization of `IsMultiplicativeSNumberSequence`. -/
theorem isMultiplicativeSNumberSequence_iff {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    (s : TauCeti.SNumbers.SNumberFamily 𝕜) :
    IsMultiplicativeSNumberSequence s ↔
      TauCeti.SNumbers.IsSNumberSequence s ∧
        ∀ {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
          [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
          (T : Y →L[𝕜] Z) (S : X →L[𝕜] Y) (m n : ℕ), s (T ∘L S) (m + n) ≤ s T m * s S n :=
  ⟨fun h ↦ ⟨h.toIsSNumberSequence, h.comp_add_le⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Approximation numbers form a multiplicative `s`-number sequence over every nontrivially
normed field. -/
theorem isMultiplicativeSNumberSequence_approximation {𝕜 : Type u} [NontriviallyNormedField 𝕜] :
    IsMultiplicativeSNumberSequence (TauCeti.SNumbers.approximation (𝕜 := 𝕜)) where
  toIsSNumberSequence := TauCeti.SNumbers.isSNumberSequence_approximation
  comp_add_le T S m n := by
    simpa only [TauCeti.SNumbers.approximation_apply] using
      ContinuousLinearMap.singularValue_comp_add_le_mul T S m n

end SNumberPreliminaries

section IdealMembership

/-- The sequence space `χ_{c_0(r)} = {v : ℕ → ℂ | R_a(v) ∈ c_0(r)}` associated with the Rhaly
matrix for `a : ℕ → ℂ` and positive weight `r : ℕ → ℝ`. -/
def rhalyWeightedC0Domain (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) : Set (ℕ → ℂ) :=
  {v | (fun i ↦ a i * ∑ j ∈ Finset.range (i + 1), v j) ∈
    Set.range (SequenceSpace.weightedC0ToSeqLM ℂ hr)}

/-- Characterization of membership in `rhalyWeightedC0Domain`. -/
@[simp]
theorem mem_rhalyWeightedC0Domain_iff (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (v : ℕ → ℂ) :
    v ∈ rhalyWeightedC0Domain a r hr ↔
      SequenceSpace.MemC0Seq (fun i ↦ (r i : ℂ) * (a i * ∑ j ∈ Finset.range (i + 1), v j)) := by
  rw [rhalyWeightedC0Domain, Set.mem_ofPred_eq, SequenceSpace.range_weightedC0ToSeqLM ℂ hr,
    Set.mem_ofPred_eq, SequenceSpace.memC0Seq_def, SequenceSpace.memC0Seq_def,
    tendsto_zero_iff_norm_tendsto_zero]
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  refine iff_of_eq (congrArg (fun f ↦ Tendsto f atTop (𝓝 0)) (funext fun i ↦ ?_))
  simp [norm_mul, Complex.norm_real]

/-- Characterization of `rhalyWeightedC0Domain` via `SequenceSpace.WeightedC0`. -/
theorem mem_rhalyWeightedC0Domain_iff_weightedC0 (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (v : ℕ → ℂ) :
    v ∈ rhalyWeightedC0Domain a r hr ↔
      ∃ w : SequenceSpace.WeightedC0 r hr ℂ,
        ∀ i, w i = a i * ∑ j ∈ Finset.range (i + 1), v j := by
  rw [rhalyWeightedC0Domain, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun i ↦ by simpa using congrFun hw i⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, funext fun i ↦ ?_⟩
    simpa using hw i

/-- Membership in the `s`-type Rhaly operator class `χ_{c_0(r)}^{(s)}`:
`lim_{i → ∞} ‖a i‖ * sNumberPrefixSum s T (i + 1) * r i = 0`. -/
def MemRhalyIdeal (a : ℕ → ℂ) (r : ℕ → ℝ) (s : TauCeti.SNumbers.SNumberFamily ℂ)
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) : Prop :=
  Tendsto (fun i ↦ ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i) atTop (𝓝 0)

/-- Definitional formula for `MemRhalyIdeal`. -/
theorem memRhalyIdeal_def (a : ℕ → ℂ) (r : ℕ → ℝ) (s : TauCeti.SNumbers.SNumberFamily ℂ)
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) :
    MemRhalyIdeal a r s T ↔
      Tendsto (fun i ↦ ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i)
        atTop (𝓝 0) := by
  rw [MemRhalyIdeal]

/-- Characterization of `MemRhalyIdeal` in terms of `Tendsto`. -/
theorem memRhalyIdeal_iff (a : ℕ → ℂ) (r : ℕ → ℝ) (s : TauCeti.SNumbers.SNumberFamily ℂ)
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) :
    MemRhalyIdeal a r s T ↔
      Tendsto (fun i ↦ ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i)
        atTop (𝓝 0) := by
  rw [MemRhalyIdeal]

/-- Equivalence of `MemRhalyIdeal` with the complex-valued limit
`lim_{i → ∞} a i * (∑_{j ≤ i} s_j(T)) * r i = 0`. -/
theorem memRhalyIdeal_iff_complex (a : ℕ → ℂ) (r : ℕ → ℝ) (s : TauCeti.SNumbers.SNumberFamily ℂ)
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) :
    MemRhalyIdeal a r s T ↔
      Tendsto (fun i ↦
        a i * ((OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) : ℂ) * (r i : ℂ))
        atTop (𝓝 0) := by
  rw [memRhalyIdeal_iff, tendsto_zero_iff_norm_tendsto_zero]
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  refine iff_of_eq (congrArg (fun f ↦ Tendsto f atTop (𝓝 0)) (funext fun i ↦ ?_))
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (OperatorIdeal.sNumberPrefixSum s T (i + 1)).coe_nonneg]

/-- Weight monotonicity for `MemRhalyIdeal`: if `0 < r n` and `r n ≤ t n` for all `n`, then
`χ_{c_0(t)}^{(s)} ⊆ χ_{c_0(r)}^{(s)}`. -/
theorem memRhalyIdeal_of_le (a : ℕ → ℂ) (r t : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hle : ∀ n, r n ≤ t n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : X →L[ℂ] Y} (hT : MemRhalyIdeal a t s T) : MemRhalyIdeal a r s T := by
  rw [memRhalyIdeal_iff] at hT ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun i ↦ ?_) fun i ↦ ?_
  · exact mul_nonneg (mul_nonneg (norm_nonneg _)
      (OperatorIdeal.sNumberPrefixSum s T (i + 1)).coe_nonneg) (hr i).le
  · exact mul_le_mul_of_nonneg_left (hle i)
      (mul_nonneg (norm_nonneg _) (OperatorIdeal.sNumberPrefixSum s T (i + 1)).coe_nonneg)

end IdealMembership

section OperatorIdealStructure

/-- When `a ∈ c_0(r)` and `s` is an additive `s`-number sequence, `χ_{c_0(r)}^{(s)}` forms a
`BanachOperatorIdeal.{0, 0} ℂ`. -/
def rhalyBanachIdeal (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖)) :
    OperatorIdeal.BanachOperatorIdeal.{0, 0} ℂ where
  carrier := {T | MemRhalyIdeal a r s T}
  smulRight_mem f y := by
    rw [Set.mem_ofPred_eq, memRhalyIdeal_iff]
    have hha : Tendsto (fun n ↦ r n * ‖a n‖) atTop (𝓝 0) :=
      (SequenceSpace.memC0Seq_def _).mp ha
    have hmul : Tendsto (fun n ↦ (‖f‖ * ‖y‖) * (r n * ‖a n‖)) atTop (𝓝 ((‖f‖ * ‖y‖) * 0)) :=
      hha.const_mul (‖f‖ * ‖y‖)
    rw [mul_zero] at hmul
    refine hmul.congr fun i ↦ ?_
    rw [OperatorIdeal.sNumberPrefixSum_smulRight hs.toIsSNumberSequence (Nat.succ_pos i) f y]
    simp only [NNReal.coe_mul, coe_nnNorm]
    ring
  add_mem {X Y} _ _ _ _ _ _ {S T} hS hT := by
    rw [Set.mem_ofPred_eq, memRhalyIdeal_iff] at hS hT ⊢
    have hlim : Tendsto (fun i ↦
        2 * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s S (i + 1) : ℝ) * r i) +
          2 * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i))
        atTop (𝓝 (2 * 0 + 2 * 0)) :=
      (hS.const_mul 2).add (hT.const_mul 2)
    rw [mul_zero, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
        (OperatorIdeal.sNumberPrefixSum s (S + T) (i + 1)).coe_nonneg) (hr i).le)
      fun i ↦ ?_
    have hadd : (OperatorIdeal.sNumberPrefixSum s (S + T) (i + 1) : ℝ) ≤
        2 * ((OperatorIdeal.sNumberPrefixSum s S (i + 1) : ℝ) +
          (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ)) := by
      exact_mod_cast OperatorIdeal.sNumberPrefixSum_add_le hs S T (i + 1)
    have hnonneg : 0 ≤ ‖a i‖ * r i := mul_nonneg (norm_nonneg _) (hr i).le
    calc ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (S + T) (i + 1) : ℝ) * r i
        = (‖a i‖ * r i) * (OperatorIdeal.sNumberPrefixSum s (S + T) (i + 1) : ℝ) := by ring
      _ ≤ (‖a i‖ * r i) * (2 * ((OperatorIdeal.sNumberPrefixSum s S (i + 1) : ℝ) +
            (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ))) :=
          mul_le_mul_of_nonneg_left hadd hnonneg
      _ = 2 * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s S (i + 1) : ℝ) * r i) +
            2 * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i) := by ring
  comp_mem {X₀ X Y Y₀} _ _ _ _ _ _ _ _ _ _ _ _ ζ {T} η hT := by
    rw [Set.mem_ofPred_eq, memRhalyIdeal_iff] at hT ⊢
    have hlim : Tendsto (fun i ↦
        (‖ζ‖ * ‖η‖) * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i))
        atTop (𝓝 ((‖ζ‖ * ‖η‖) * 0)) :=
      hT.const_mul (‖ζ‖ * ‖η‖)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
        (OperatorIdeal.sNumberPrefixSum s (ζ ∘L T ∘L η) (i + 1)).coe_nonneg) (hr i).le)
      fun i ↦ ?_
    have hcomp : (OperatorIdeal.sNumberPrefixSum s (ζ ∘L T ∘L η) (i + 1) : ℝ) ≤
        ‖ζ‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * ‖η‖ := by
      exact_mod_cast OperatorIdeal.sNumberPrefixSum_comp_le hs.toIsSNumberSequence ζ T η (i + 1)
    have hnonneg : 0 ≤ ‖a i‖ * r i := mul_nonneg (norm_nonneg _) (hr i).le
    calc ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (ζ ∘L T ∘L η) (i + 1) : ℝ) * r i
        = (‖a i‖ * r i) * (OperatorIdeal.sNumberPrefixSum s (ζ ∘L T ∘L η) (i + 1) : ℝ) := by ring
      _ ≤ (‖a i‖ * r i) * (‖ζ‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * ‖η‖) :=
          mul_le_mul_of_nonneg_left hcomp hnonneg
      _ = (‖ζ‖ * ‖η‖) * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i) := by
          ring

/-- Characterization of operator membership in `rhalyBanachIdeal`. -/
@[simp]
theorem mem_rhalyBanachIdeal_iff (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    T ∈ (rhalyBanachIdeal a r hr s hs ha).carrier ↔ MemRhalyIdeal a r s T := by
  rw [rhalyBanachIdeal]
  exact Iff.rfl

/-- Carrier inclusion for `rhalyBanachIdeal` under weight monotonicity `r n ≤ t n`. -/
theorem rhalyBanachIdeal_carrier_subset_of_le (a : ℕ → ℂ) (r t : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (ht : ∀ n, 0 < t n) (hle : ∀ n, r n ≤ t n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (har : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
    (hat : SequenceSpace.MemC0Seq (fun n ↦ t n * ‖a n‖))
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] :
    (rhalyBanachIdeal a t ht s hs hat).carrier (X := X) (Y := Y) ⊆
      (rhalyBanachIdeal a r hr s hs har).carrier (X := X) (Y := Y) := by
  intro T hT
  rw [mem_rhalyBanachIdeal_iff] at hT ⊢
  exact memRhalyIdeal_of_le a r t hr hle s hT

/-- Equivalence between `{n a_n} ∈ c_0(r)` in 0-based (`n`) and 1-based (`n + 1`) indexing. -/
theorem memC0Seq_mul_succ_iff_mul_nat (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) :
    SequenceSpace.MemC0Seq (fun n ↦ r n * (((n : ℝ) + 1) * ‖a n‖)) ↔
      SequenceSpace.MemC0Seq (fun n ↦ r n * ((n : ℝ) * ‖a n‖)) := by
  simp only [SequenceSpace.memC0Seq_def]
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n ↦ mul_nonneg (hr n) (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))) fun n ↦ ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hr n)
    linarith
  · intro h
    have h2 : Tendsto (fun n ↦ 2 * (r n * ((n : ℝ) * ‖a n‖))) atTop (𝓝 (2 * 0)) := h.const_mul 2
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun n ↦
        mul_nonneg (hr n) (mul_nonneg (by positivity) (norm_nonneg _)))
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc r n * (((n : ℝ) + 1) * ‖a n‖)
        ≤ r n * ((2 * (n : ℝ)) * ‖a n‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn' (norm_nonneg _)) (hr n)
      _ = 2 * (r n * ((n : ℝ) * ‖a n‖)) := by ring

/-- When `{n a_n} ∈ c_0(r)`, necessarily `{a_n} ∈ c_0(r)`. -/
theorem memC0Seq_mul_norm_of_succ {a : ℕ → ℂ} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hna : SequenceSpace.MemC0Seq (fun n ↦ r n * (((n : ℝ) + 1) * ‖a n‖))) :
    SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖) := by
  rw [SequenceSpace.memC0Seq_def] at hna ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hna
    (fun n ↦ mul_nonneg (hr n).le (norm_nonneg _)) fun n ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hr n).le
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Under `{n a_n} ∈ c_0(r)`, every bounded operator belongs to `MemRhalyIdeal a r s`. -/
theorem memRhalyIdeal_of_memC0Seq_mul_succ (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : TauCeti.SNumbers.IsSNumberSequence s)
    (hna : SequenceSpace.MemC0Seq (fun n ↦ r n * (((n : ℝ) + 1) * ‖a n‖)))
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) :
    MemRhalyIdeal a r s T := by
  rw [memRhalyIdeal_iff]
  have hlim : Tendsto (fun i ↦ ‖T‖ * (r i * (((i : ℝ) + 1) * ‖a i‖))) atTop (𝓝 (‖T‖ * 0)) :=
    ((SequenceSpace.memC0Seq_def _).mp hna).const_mul ‖T‖
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun i ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
      (OperatorIdeal.sNumberPrefixSum s T (i + 1)).coe_nonneg) (hr i).le)
    fun i ↦ ?_
  have hle : (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) ≤ ((i : ℝ) + 1) * ‖T‖ := by
    exact_mod_cast OperatorIdeal.sNumberPrefixSum_le_mul_nnnorm hs T (i + 1)
  have hnonneg : 0 ≤ ‖a i‖ * r i := mul_nonneg (norm_nonneg _) (hr i).le
  calc ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i
      = (‖a i‖ * r i) * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) := by ring
    _ ≤ (‖a i‖ * r i) * (((i : ℝ) + 1) * ‖T‖) := mul_le_mul_of_nonneg_left hle hnonneg
    _ = ‖T‖ * (r i * (((i : ℝ) + 1) * ‖a i‖)) := by ring

/-- When `{n a_n} ∈ c_0(r)`, the Banach operator ideal `χ_{c_0(r)}^{(s)}` is norm-closed. -/
theorem isClosedBanachIdeal_rhalyBanachIdeal (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
    (hna : SequenceSpace.MemC0Seq (fun n ↦ r n * (((n : ℝ) + 1) * ‖a n‖))) :
    OperatorIdeal.IsClosedBanachIdeal (rhalyBanachIdeal a r hr s hs ha) := by
  rw [OperatorIdeal.isClosedBanachIdeal_iff]
  intro X Y _ _ _ _ _ _
  have huniv : (rhalyBanachIdeal a r hr s hs ha).carrier (X := X) (Y := Y) = Set.univ := by
    ext T
    simp only [mem_rhalyBanachIdeal_iff, Set.mem_univ, iff_true]
    exact memRhalyIdeal_of_memC0Seq_mul_succ a r hr s hs.toIsSNumberSequence hna T
  rw [huniv]
  exact isClosed_univ

end OperatorIdealStructure

section QuasiNormCompleteness

private lemma bddAbove_range_of_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) : BddAbove (Set.range f) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let B : ℝ := (Finset.range (N + 1)).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) f
  refine ⟨max 1 B, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i < N + 1
  · exact (Finset.le_sup' f (Finset.mem_range.mpr hi)).trans (le_max_right 1 B)
  · have hle : N ≤ i := by omega
    have hlt : f i < 1 := by simpa [Real.dist_eq, sub_zero] using (abs_lt.mp (hN i hle)).2
    exact hlt.le.trans (le_max_left 1 B)

/-- Under `{a_n} ∈ c_0(r)`, the sequence `i ↦ ‖a i‖ * r i` is bounded above. -/
theorem bddAbove_norm_mul_weight {a : ℕ → ℂ} {r : ℕ → ℝ}
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖)) :
    BddAbove (Set.range fun i ↦ ‖a i‖ * r i) := by
  simpa only [mul_comm] using
    bddAbove_range_of_tendsto_zero ((SequenceSpace.memC0Seq_def _).mp ha)

/-- Under `MemRhalyIdeal a r s T`, the quasi-norm terms
`i ↦ ‖a i‖ * sNumberPrefixSum s T (i + 1) * r i` are bounded above, so the supremum `⨆ i, ...`
is genuine (never a totalized `sSup` junk value). -/
theorem bddAbove_rhalyQuasiNorm_terms {a : ℕ → ℂ} {r : ℕ → ℝ}
    {s : TauCeti.SNumbers.SNumberFamily ℂ} {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : X →L[ℂ] Y} (hT : MemRhalyIdeal a r s T) :
    BddAbove (Set.range fun i ↦ ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i) :=
  bddAbove_range_of_tendsto_zero ((memRhalyIdeal_iff a r s T).mp hT)

/-- The quasi-norm functional `Q^{(s)}(T) = ⨆ i, ‖a i‖ * (∑_{j ≤ i} s_j(T)) * r i`. -/
noncomputable def rhalyQuasiNormVal (a : ℕ → ℂ) (r : ℕ → ℝ)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) : ℝ :=
  ⨆ i : ℕ, ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i

/-- Definitional formula for `rhalyQuasiNormVal`. -/
theorem rhalyQuasiNormVal_def (a : ℕ → ℂ) (r : ℕ → ℝ)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) :
    rhalyQuasiNormVal a r s T =
      ⨆ i : ℕ, ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i := by
  rw [rhalyQuasiNormVal]

/-- Complex-norm form of `rhalyQuasiNormVal` matching `sup_i |a_i ∑_{j ≤ i} s_j(T)| r_i`. -/
theorem rhalyQuasiNormVal_eq_ciSup_norm_complex (a : ℕ → ℂ) (r : ℕ → ℝ)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) :
    rhalyQuasiNormVal a r s T =
      ⨆ i : ℕ, ‖a i * ((OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) : ℂ)‖ * r i := by
  rw [rhalyQuasiNormVal_def]
  refine congrArg iSup (funext fun i ↦ ?_)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (OperatorIdeal.sNumberPrefixSum s T (i + 1)).coe_nonneg]

/-- Nonnegativity of `rhalyQuasiNormVal` when `∀ n, 0 ≤ r n`. -/
theorem rhalyQuasiNormVal_nonneg (a : ℕ → ℂ) {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) :
    0 ≤ rhalyQuasiNormVal a r s T :=
  Real.iSup_nonneg fun i ↦
    mul_nonneg (mul_nonneg (norm_nonneg _)
      (OperatorIdeal.sNumberPrefixSum s T (i + 1)).coe_nonneg) (hr i)

/-- Every term of `rhalyQuasiNormVal` is bounded by `rhalyQuasiNormVal` when
`T ∈ χ_{c_0(r)}^{(s)}`. -/
theorem le_rhalyQuasiNormVal {a : ℕ → ℂ} {r : ℕ → ℝ}
    {s : TauCeti.SNumbers.SNumberFamily ℂ} {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : X →L[ℂ] Y} (hT : MemRhalyIdeal a r s T) (i : ℕ) :
    ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i ≤
      rhalyQuasiNormVal a r s T :=
  le_ciSup (bddAbove_rhalyQuasiNorm_terms hT) i

/-- Upper bound for `rhalyQuasiNormVal` from a uniform nonnegative pointwise bound. -/
theorem rhalyQuasiNormVal_le {a : ℕ → ℂ} {r : ℕ → ℝ}
    {s : TauCeti.SNumbers.SNumberFamily ℂ} {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : X →L[ℂ] Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i ≤ C) :
    rhalyQuasiNormVal a r s T ≤ C :=
  Real.iSup_le h hC

private lemma real_mul_iSup_of_nonneg {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℝ}
    (hf : BddAbove (Set.range f)) (hf0 : ∀ i, 0 ≤ f i) :
    (⨆ i : ℕ, c * f i) = c * ⨆ i : ℕ, f i := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  have hcf_bdd : BddAbove (Set.range fun i ↦ c * f i) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨c * M, by rintro _ ⟨i, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) hc⟩
  have hcf0 : ∀ i, 0 ≤ c * f i := fun i ↦ mul_nonneg hc (hf0 i)
  refine le_antisymm ?_ ?_
  · exact Real.iSup_le (fun i ↦ mul_le_mul_of_nonneg_left (le_ciSup hf i) hc)
      (mul_nonneg hc (Real.iSup_nonneg hf0))
  · rw [← le_div_iff₀' hpos]
    refine Real.iSup_le (fun i ↦ (le_div_iff₀' hpos).mpr (le_ciSup hcf_bdd i)) ?_
    exact div_nonneg (Real.iSup_nonneg hcf0) hc

/-- Under `{a_n} ∈ c_0(r)` and `⨆ i, ‖a i‖ * r i = 1`, `Q^{(s)}` defines a genuine
`OperatorIdeal.BanachIdealQuasiNorm` with quasi-triangle constant `2` on `rhalyBanachIdeal`. -/
noncomputable def rhalyIdealQuasiNorm (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
    (hsup : (⨆ i : ℕ, ‖a i‖ * r i) = 1) :
    OperatorIdeal.BanachIdealQuasiNorm (rhalyBanachIdeal a r hr s hs ha) where
  toFun := rhalyQuasiNormVal a r s
  nonneg T := rhalyQuasiNormVal_nonneg a (fun n ↦ (hr n).le) s T
  const := 2
  one_le_const := by norm_num
  map_smulRight {X Y} _ _ _ _ _ _ f y := by
    rw [rhalyQuasiNormVal_def]
    have hterm (i : ℕ) :
        ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (f.smulRight y) (i + 1) : ℝ) * r i =
          (‖f‖ * ‖y‖) * (‖a i‖ * r i) := by
      rw [OperatorIdeal.sNumberPrefixSum_smulRight hs.toIsSNumberSequence (Nat.succ_pos i) f y]
      simp only [NNReal.coe_mul, coe_nnNorm]
      ring
    simp_rw [hterm]
    rw [real_mul_iSup_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg y))
      (bddAbove_norm_mul_weight ha) (fun i ↦ mul_nonneg (norm_nonneg _) (hr i).le),
      hsup, mul_one]
  map_add_le {X Y} _ _ _ _ _ _ {S T} hS hT := by
    rw [mem_rhalyBanachIdeal_iff] at hS hT
    have hnonneg : 0 ≤ 2 * (rhalyQuasiNormVal a r s S + rhalyQuasiNormVal a r s T) :=
      mul_nonneg (by norm_num) (add_nonneg (rhalyQuasiNormVal_nonneg a (fun n ↦ (hr n).le) s S)
        (rhalyQuasiNormVal_nonneg a (fun n ↦ (hr n).le) s T))
    refine rhalyQuasiNormVal_le hnonneg fun i ↦ ?_
    have hadd : (OperatorIdeal.sNumberPrefixSum s (S + T) (i + 1) : ℝ) ≤
        2 * ((OperatorIdeal.sNumberPrefixSum s S (i + 1) : ℝ) +
          (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ)) := by
      exact_mod_cast OperatorIdeal.sNumberPrefixSum_add_le hs S T (i + 1)
    have har : 0 ≤ ‖a i‖ * r i := mul_nonneg (norm_nonneg _) (hr i).le
    calc ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (S + T) (i + 1) : ℝ) * r i
        = (‖a i‖ * r i) * (OperatorIdeal.sNumberPrefixSum s (S + T) (i + 1) : ℝ) := by ring
      _ ≤ (‖a i‖ * r i) * (2 * ((OperatorIdeal.sNumberPrefixSum s S (i + 1) : ℝ) +
            (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ))) :=
          mul_le_mul_of_nonneg_left hadd har
      _ = 2 * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s S (i + 1) : ℝ) * r i +
            ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i) := by ring
      _ ≤ 2 * (rhalyQuasiNormVal a r s S + rhalyQuasiNormVal a r s T) := by
          gcongr
          · exact le_rhalyQuasiNormVal hS i
          · exact le_rhalyQuasiNormVal hT i
  map_comp_le {X₀ X Y Y₀} _ _ _ _ _ _ _ _ _ _ _ _ ζ {T} η hT := by
    rw [mem_rhalyBanachIdeal_iff] at hT
    have hnonneg : 0 ≤ ‖ζ‖ * rhalyQuasiNormVal a r s T * ‖η‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg ζ)
        (rhalyQuasiNormVal_nonneg a (fun n ↦ (hr n).le) s T)) (norm_nonneg η)
    refine rhalyQuasiNormVal_le hnonneg fun i ↦ ?_
    have hcomp : (OperatorIdeal.sNumberPrefixSum s (ζ ∘L T ∘L η) (i + 1) : ℝ) ≤
        ‖ζ‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * ‖η‖ := by
      exact_mod_cast OperatorIdeal.sNumberPrefixSum_comp_le hs.toIsSNumberSequence ζ T η (i + 1)
    have har : 0 ≤ ‖a i‖ * r i := mul_nonneg (norm_nonneg _) (hr i).le
    calc ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (ζ ∘L T ∘L η) (i + 1) : ℝ) * r i
        = (‖a i‖ * r i) * (OperatorIdeal.sNumberPrefixSum s (ζ ∘L T ∘L η) (i + 1) : ℝ) := by ring
      _ ≤ (‖a i‖ * r i) * (‖ζ‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * ‖η‖) :=
          mul_le_mul_of_nonneg_left hcomp har
      _ = ‖ζ‖ * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i) * ‖η‖ := by
          ring
      _ ≤ ‖ζ‖ * rhalyQuasiNormVal a r s T * ‖η‖ := by
          gcongr
          exact le_rhalyQuasiNormVal hT i

/-- Evaluation of `rhalyIdealQuasiNorm`. -/
@[simp]
theorem rhalyIdealQuasiNorm_toFun (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
    (hsup : (⨆ i : ℕ, ‖a i‖ * r i) = 1)
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    (rhalyIdealQuasiNorm a r hr s hs ha hsup).toFun T = rhalyQuasiNormVal a r s T := by
  rw [rhalyIdealQuasiNorm]

/-- Quasi-triangle constant of `rhalyIdealQuasiNorm`. -/
@[simp]
theorem rhalyIdealQuasiNorm_const (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
    (hsup : (⨆ i : ℕ, ‖a i‖ * r i) = 1) :
    (rhalyIdealQuasiNorm a r hr s hs ha hsup).const = 2 := by
  rw [rhalyIdealQuasiNorm]

/-- Direct proof of operator-norm domination `‖T‖ ≤ Q^{(s)}(T)` on `MemRhalyIdeal a r s T` via
`s_1(T) = ‖T‖` and `⨆ i, ‖a i‖ * r i = 1` (paper inequality `(quasi10)`). -/
theorem opNorm_le_rhalyQuasiNormVal (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : TauCeti.SNumbers.IsSNumberSequence s)
    (hsup : (⨆ i : ℕ, ‖a i‖ * r i) = 1)
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : X →L[ℂ] Y} (hT : MemRhalyIdeal a r s T) :
    ‖T‖ ≤ rhalyQuasiNormVal a r s T := by
  by_cases hT0 : ‖T‖ = 0
  · rw [hT0]
    exact rhalyQuasiNormVal_nonneg a (fun n ↦ (hr n).le) s T
  have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
  have hbound (i : ℕ) : ‖a i‖ * r i ≤ rhalyQuasiNormVal a r s T / ‖T‖ := by
    rw [le_div_iff₀ hTpos]
    have hnorm : ‖T‖ ≤ (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) := by
      exact_mod_cast OperatorIdeal.nnnorm_le_sNumberPrefixSum hs T (Nat.succ_pos i)
    calc (‖a i‖ * r i) * ‖T‖
        ≤ (‖a i‖ * r i) * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hnorm (mul_nonneg (norm_nonneg _) (hr i).le)
      _ = ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s T (i + 1) : ℝ) * r i := by ring
      _ ≤ rhalyQuasiNormVal a r s T := le_rhalyQuasiNormVal hT i
  have hq : 0 ≤ rhalyQuasiNormVal a r s T / ‖T‖ :=
    div_nonneg (rhalyQuasiNormVal_nonneg a (fun n ↦ (hr n).le) s T) hTpos.le
  have h1 : (1 : ℝ) ≤ rhalyQuasiNormVal a r s T / ‖T‖ := by
    rw [← hsup]
    exact Real.iSup_le hbound hq
  exact (le_div_iff₀ hTpos).mp h1 |>.trans_eq' (one_mul ‖T‖)

/-- Operator-norm domination `‖T‖ ≤ Q^{(s)}(T)` on `rhalyBanachIdeal`. -/
theorem opNorm_le_rhalyIdealQuasiNorm (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
    (hsup : (⨆ i : ℕ, ‖a i‖ * r i) = 1)
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {T : X →L[ℂ] Y} (hT : T ∈ (rhalyBanachIdeal a r hr s hs ha).carrier) :
    ‖T‖ ≤ (rhalyIdealQuasiNorm a r hr s hs ha hsup).toFun T :=
  OperatorIdeal.BanachIdealQuasiNorm.norm_le_of_mem
    (rhalyIdealQuasiNorm a r hr s hs ha hsup) hT

/-- **Completeness of `(\chi_{c_0(r)}^{(s)}, Q^{(s)})`**: under the repaired hypotheses
`{a_n} ∈ c_0(r)` and `⨆ i, ‖a i‖ * r i = 1`, `rhalyBanachIdeal` is complete under
`rhalyIdealQuasiNorm`. -/
theorem isCompleteBanachIdeal_rhalyIdealQuasiNorm (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
    (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
    (hsup : (⨆ i : ℕ, ‖a i‖ * r i) = 1) :
    OperatorIdeal.IsCompleteBanachIdeal
      (rhalyBanachIdeal a r hr s hs ha)
      (rhalyIdealQuasiNorm a r hr s hs ha hsup) := by
  let I := rhalyBanachIdeal a r hr s hs ha
  let Q := rhalyIdealQuasiNorm a r hr s hs ha hsup
  rw [OperatorIdeal.isCompleteBanachIdeal_iff]
  intro X Y _ _ _ _ _ _ T hmem hcauchy
  have hC : CauchySeq T :=
    OperatorIdeal.BanachIdealQuasiNorm.cauchySeq_of_quasiNorm_cauchy Q hmem hcauchy
  obtain ⟨L, hL_lim⟩ := cauchySeq_tendsto_of_complete hC
  have hpoint (m i : ℕ) :
      Tendsto (fun n ↦ ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (T n - T m) (i + 1) : ℝ) * r i)
        atTop (𝓝 (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (L - T m) (i + 1) : ℝ) * r i)) := by
    have hsub : Tendsto (fun n ↦ T n - T m) atTop (𝓝 (L - T m)) := hL_lim.sub_const (T m)
    have hcont : Continuous (fun A : X →L[ℂ] Y ↦
        ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s A (i + 1) : ℝ) * r i) :=
      ((continuous_const.mul (NNReal.continuous_coe.comp
        (OperatorIdeal.continuous_sNumberPrefixSum hs.toIsSNumberSequence (i + 1)))).mul
        continuous_const)
    exact (hcont.tendsto (L - T m)).comp hsub
  have hlim_bound {ε : ℝ} (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ i : ℕ,
        ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (L - T m) (i + 1) : ℝ) * r i ≤ ε / 2 := by
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm i ↦ le_of_tendsto (hpoint m i) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)⟩
    have hsub_mem : MemRhalyIdeal a r s (T n - T m) :=
      (mem_rhalyBanachIdeal_iff a r hr s hs ha (T n - T m)).mp (I.sub_mem (hmem n) (hmem m))
    have hle : ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (T n - T m) (i + 1) : ℝ) * r i ≤
        Q.toFun (T n - T m) := by
      simpa only [Q, rhalyIdealQuasiNorm_toFun] using le_rhalyQuasiNormVal hsub_mem i
    exact hle.trans (hN n hn m hm).le
  have hL_mem : MemRhalyIdeal a r s L := by
    rw [memRhalyIdeal_iff, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := hlim_bound (half_pos hδ)
    have hTN : MemRhalyIdeal a r s (T N) :=
      (mem_rhalyBanachIdeal_iff a r hr s hs ha (T N)).mp (hmem N)
    rw [memRhalyIdeal_iff, Metric.tendsto_atTop] at hTN
    obtain ⟨M, hM⟩ := hTN (δ / 4) (by positivity)
    refine ⟨M, fun i hi ↦ ?_⟩
    have hnonnegL : 0 ≤ ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s L (i + 1) : ℝ) * r i :=
      mul_nonneg (mul_nonneg (norm_nonneg _)
        (OperatorIdeal.sNumberPrefixSum s L (i + 1)).coe_nonneg) (hr i).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonnegL]
    have hTN_nonneg : 0 ≤ ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (T N) (i + 1) : ℝ) * r i :=
      mul_nonneg (mul_nonneg (norm_nonneg _)
        (OperatorIdeal.sNumberPrefixSum s (T N) (i + 1)).coe_nonneg) (hr i).le
    have hTN_lt : ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (T N) (i + 1) : ℝ) * r i < δ / 4 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hTN_nonneg] using hM i hi
    have hadd : (OperatorIdeal.sNumberPrefixSum s L (i + 1) : ℝ) ≤
        2 * ((OperatorIdeal.sNumberPrefixSum s (L - T N) (i + 1) : ℝ) +
          (OperatorIdeal.sNumberPrefixSum s (T N) (i + 1) : ℝ)) := by
      have heq : L = (L - T N) + T N := by abel
      calc (OperatorIdeal.sNumberPrefixSum s L (i + 1) : ℝ)
          = (OperatorIdeal.sNumberPrefixSum s ((L - T N) + T N) (i + 1) : ℝ) := by rw [← heq]
        _ ≤ 2 * ((OperatorIdeal.sNumberPrefixSum s (L - T N) (i + 1) : ℝ) +
              (OperatorIdeal.sNumberPrefixSum s (T N) (i + 1) : ℝ)) := by
            exact_mod_cast OperatorIdeal.sNumberPrefixSum_add_le hs (L - T N) (T N) (i + 1)
    have har : 0 ≤ ‖a i‖ * r i := mul_nonneg (norm_nonneg _) (hr i).le
    have h1 := hN N le_rfl i
    calc ‖a i‖ * (OperatorIdeal.sNumberPrefixSum s L (i + 1) : ℝ) * r i
        = (‖a i‖ * r i) * (OperatorIdeal.sNumberPrefixSum s L (i + 1) : ℝ) := by ring
      _ ≤ (‖a i‖ * r i) * (2 * ((OperatorIdeal.sNumberPrefixSum s (L - T N) (i + 1) : ℝ) +
            (OperatorIdeal.sNumberPrefixSum s (T N) (i + 1) : ℝ))) :=
          mul_le_mul_of_nonneg_left hadd har
      _ = 2 * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (L - T N) (i + 1) : ℝ) * r i) +
            2 * (‖a i‖ * (OperatorIdeal.sNumberPrefixSum s (T N) (i + 1) : ℝ) * r i) := by ring
      _ < 2 * (δ / 2 / 2) + 2 * (δ / 4) := by linarith
      _ = δ := by ring
  refine ⟨L, (mem_rhalyBanachIdeal_iff a r hr s hs ha L).mpr hL_mem, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlim_bound hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : Q.toFun (T n - L) ≤ ε / 2 := by
    simp only [Q, rhalyIdealQuasiNorm_toFun]
    refine rhalyQuasiNormVal_le (half_pos hε).le fun i ↦ ?_
    have hneg : OperatorIdeal.sNumberPrefixSum s (T n - L) (i + 1) =
        OperatorIdeal.sNumberPrefixSum s (L - T n) (i + 1) := by
      rw [show T n - L = -(L - T n) by abel,
        OperatorIdeal.sNumberPrefixSum_neg hs.toIsSNumberSequence]
    rw [hneg]
    exact hN n hn i
  exact hle.trans_lt (half_lt_self hε)

end QuasiNormCompleteness

section NonVacuityAndErrata

private noncomputable def invSuccComplexSeq : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1)⁻¹

private lemma norm_invSuccComplexSeq (n : ℕ) : ‖invSuccComplexSeq n‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [invSuccComplexSeq, norm_inv]
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Concrete non-vacuity witness showing the repaired hypotheses of `rhalyIdealQuasiNorm` and
`isCompleteBanachIdeal_rhalyIdealQuasiNorm` are jointly satisfiable (even when
`{n a_n} ∉ c_0(r)`). -/
theorem exists_rhalyIdealQuasiNorm_witness :
    ∃ (a : ℕ → ℂ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
      (s : TauCeti.SNumbers.SNumberFamily ℂ) (hs : OperatorIdeal.IsAdditiveSNumberSequence s)
      (ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖))
      (hsup : (⨆ i : ℕ, ‖a i‖ * r i) = 1),
      ¬ SequenceSpace.MemC0Seq (fun n ↦ r n * (((n : ℝ) + 1) * ‖a n‖)) ∧
        OperatorIdeal.IsCompleteBanachIdeal (rhalyBanachIdeal a r hr s hs ha)
          (rhalyIdealQuasiNorm a r hr s hs ha hsup) := by
  let a : ℕ → ℂ := invSuccComplexSeq
  let r : ℕ → ℝ := fun _ ↦ 1
  have hr : ∀ n, 0 < r n := fun _ ↦ zero_lt_one
  let s : TauCeti.SNumbers.SNumberFamily ℂ := TauCeti.SNumbers.approximation
  have hs : OperatorIdeal.IsAdditiveSNumberSequence s :=
    OperatorIdeal.isAdditiveSNumberSequence_approximation
  have ha : SequenceSpace.MemC0Seq (fun n ↦ r n * ‖a n‖) := by
    rw [SequenceSpace.memC0Seq_def]
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [r, a, norm_invSuccComplexSeq, one_div] using hlim
  have hsup : (⨆ i : ℕ, ‖a i‖ * r i) = 1 := by
    have h0 : ‖a 0‖ * r 0 = 1 := by simp [a, r, norm_invSuccComplexSeq]
    refine le_antisymm (Real.iSup_le (fun i ↦ ?_) zero_le_one)
      (h0 ▸ le_ciSup (bddAbove_norm_mul_weight ha) 0)
    rw [norm_invSuccComplexSeq]
    simpa [r, mul_one] using inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hnot : ¬ SequenceSpace.MemC0Seq (fun n ↦ r n * (((n : ℝ) + 1) * ‖a n‖)) := by
    rw [SequenceSpace.memC0Seq_def]
    have hconst : (fun n : ℕ ↦ r n * (((n : ℝ) + 1) * ‖a n‖)) = fun _ ↦ 1 := by
      ext n
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [r, a, norm_invSuccComplexSeq, mul_inv_cancel₀ hpos]
    rw [hconst, tendsto_const_nhds_iff]
    exact one_ne_zero
  exact ⟨a, r, hr, s, hs, ha, hsup, hnot,
    isCompleteBanachIdeal_rhalyIdealQuasiNorm a r hr s hs ha hsup⟩

private lemma ciSup_norm_constOne_mul_constOne_eq_one :
    (⨆ _ : ℕ, ‖(1 : ℂ)‖ * (1 : ℝ)) = 1 := by
  simp [ciSup_const]

/-- For `a ≡ 1`, `r ≡ 1`, and `s = approximation`, the nonzero rank-one operator
`(ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ)` fails `MemRhalyIdeal a r s`. -/
theorem not_memRhalyIdeal_constOne_smulRight :
    ¬ MemRhalyIdeal (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℝ))
        (TauCeti.SNumbers.approximation (𝕜 := ℂ))
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ)) := by
  rw [memRhalyIdeal_iff]
  have hterm : (fun i : ℕ ↦ ‖(1 : ℂ)‖ *
      (OperatorIdeal.sNumberPrefixSum (TauCeti.SNumbers.approximation (𝕜 := ℂ))
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ)) (i + 1) : ℝ) * (1 : ℝ)) =
      fun _ ↦ 1 := by
    ext i
    rw [OperatorIdeal.sNumberPrefixSum_smulRight TauCeti.SNumbers.isSNumberSequence_approximation
      (Nat.succ_pos i) (ContinuousLinearMap.id ℂ ℂ) (1 : ℂ)]
    simp
  rw [hterm, tendsto_const_nhds_iff]
  exact one_ne_zero

/-- **Counterexample to the unguarded quasi-norm / completeness theorem**
(`Manuscript.tex:888-891`): with `a ≡ 1`, `r ≡ 1`, and `s = approximation`, we have
`⨆ i, ‖a i‖ * r i = 1` (and `0 < r i`), yet `{a_n} ∉ c_0(r)` and no
`BanachOperatorIdeal.{0, 0} ℂ` can have carrier `MemRhalyIdeal a r s` because the rank-one
operator `(id ℂ ℂ).smulRight 1` does not satisfy `MemRhalyIdeal a r s`. -/
theorem exists_sup_eq_one_not_banachOperatorIdeal :
    ∃ (a : ℕ → ℂ) (r : ℕ → ℝ) (s : TauCeti.SNumbers.SNumberFamily ℂ),
      (∀ i, 0 < r i) ∧
      OperatorIdeal.IsAdditiveSNumberSequence s ∧
      (⨆ i : ℕ, ‖a i‖ * r i) = 1 ∧
      ¬ SequenceSpace.MemC0Seq (fun i ↦ r i * ‖a i‖) ∧
      ¬ ∃ I : OperatorIdeal.BanachOperatorIdeal.{0, 0} ℂ,
        ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
          [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (T : X →L[ℂ] Y),
          T ∈ I.carrier ↔ MemRhalyIdeal a r s T := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, TauCeti.SNumbers.approximation (𝕜 := ℂ),
    fun _ ↦ zero_lt_one, OperatorIdeal.isAdditiveSNumberSequence_approximation,
    ciSup_norm_constOne_mul_constOne_eq_one, ?_, ?_⟩
  · rw [SequenceSpace.memC0Seq_def]
    simp [tendsto_const_nhds_iff]
  · rintro ⟨I, hI⟩
    have hmem : (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ) ∈ I.carrier :=
      I.smulRight_mem (ContinuousLinearMap.id ℂ ℂ) (1 : ℂ)
    exact not_memRhalyIdeal_constOne_smulRight ((hI _).mp hmem)

end NonVacuityAndErrata

end

end Papers.arxiv_2305_04624
