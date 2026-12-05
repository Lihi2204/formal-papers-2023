module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle", arXiv:2304.03324 (v2),
   https://arxiv.org/abs/2304.03324v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Definitions for Functional `p`-Schauder Frames and Support Uncertainty

Core definitions and API lemmas for `arXiv:2304.03324v2` (*Functional
Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle*, K. Mahesh Krishna),
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): finite
`p`-Schauder frames `(f, τ)` (`1 < p`) on normed spaces over `𝕜` (`[RCLike 𝕜]`), the `ℓ^p` analysis
operator `θ_f`, canonical basis and coordinate functionals on `PiLp`, `ℓ⁰` support cardinality
`‖θ_f x‖₀`, and cross-pairing coherence `max_{j, k} ‖f j (ω k)‖`.

## Main declarations

* `Papers.arxiv_2304_03324.IsPSchauderFrame`: `p`-Schauder frame predicate (`DONOHO-STARK.tex`,
  Definition `\label{PSF}`).
* `Papers.arxiv_2304_03324.analysisOp`: analysis operator
  `θ_f : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)`.
* `Papers.arxiv_2304_03324.isometry_analysisOp_iff_norm_rpow_eq_sum`: equivalence between
  isometry of `θ_f` and the `ℓ^p` norm identity (`DONOHO-STARK.tex`, lines 170–174).
* `Papers.arxiv_2304_03324.stdBasisLp`: canonical basis vectors `δ_j` of `PiLp`.
* `Papers.arxiv_2304_03324.coordFunctionalLp`: coordinate functionals `ζ_j` on `PiLp`.
* `Papers.arxiv_2304_03324.supportCard`: `ℓ⁰` support cardinality `‖θ_f x‖₀`.
* `Papers.arxiv_2304_03324.crossCoherence`: maximum cross-pairing modulus
  `max_{j, k} ‖f j (ω k)‖`.

## Source correspondence

* `DONOHO-STARK.tex`, Section 2, Definition `\label{PSF}` (lines 157–169) and surrounding
  definitions (lines 156–174).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_03324

section PSchauderFrame

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι]

variable (𝕜) in
/-- A pair `(f, τ)` consisting of continuous linear functionals `f : ι → StrongDual 𝕜 X` and
vectors `τ : ι → X` is a `p`-Schauder frame for `X` over `𝕜` (`1 < p`) if:
1. `1 < p`,
2. `‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p` for every `x : X`, and
3. `x = ∑ j : ι, f j x • τ j` for every `x : X`.

This generalizes Definition `\label{PSF}` of `DONOHO-STARK.tex` from `Fin n` on finite-dimensional
Banach spaces to arbitrary finite index types `ι` on normed spaces over `𝕜`. -/
@[expose] def IsPSchauderFrame (p : ℝ) (f : ι → StrongDual 𝕜 X) (τ : ι → X) : Prop :=
  1 < p ∧ (∀ x : X, ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p) ∧
    (∀ x : X, x = ∑ j : ι, f j x • τ j)

variable (𝕜) in
/-- Definitional equation for `IsPSchauderFrame`. -/
theorem isPSchauderFrame_def (p : ℝ) (f : ι → StrongDual 𝕜 X) (τ : ι → X) :
    IsPSchauderFrame 𝕜 p f τ =
      (1 < p ∧ (∀ x : X, ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p) ∧
        (∀ x : X, x = ∑ j : ι, f j x • τ j)) := rfl

/-- Characterization of `IsPSchauderFrame` by `1 < p`, its norm identity, and reconstruction
formula. -/
@[simp, grind =]
theorem isPSchauderFrame_iff {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X} :
    IsPSchauderFrame 𝕜 p f τ ↔
      1 < p ∧ (∀ x : X, ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p) ∧
        (∀ x : X, x = ∑ j : ι, f j x • τ j) := Iff.rfl

/-- The exponent `p` of a `p`-Schauder frame satisfies `1 < p`. -/
theorem IsPSchauderFrame.one_lt {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) : 1 < p := hf.1

/-- Norm-power identity `‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p` for a `p`-Schauder frame. -/
theorem IsPSchauderFrame.norm_rpow_eq_sum {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) (x : X) :
    ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p := hf.2.1 x

/-- Frame reconstruction identity `x = ∑ j : ι, f j x • τ j` for a `p`-Schauder frame. -/
theorem IsPSchauderFrame.reconstruct {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) (x : X) :
    x = ∑ j : ι, f j x • τ j := hf.2.2 x

/-- Symmetric reconstruction identity `∑ j : ι, f j x • τ j = x` for a `p`-Schauder frame. -/
theorem IsPSchauderFrame.sum_smul_eq {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) (x : X) :
    ∑ j : ι, f j x • τ j = x := (hf.2.2 x).symm

/-- Totalness of the analysis functionals of a `p`-Schauder frame: if `f j x = 0` for all `j`,
then `x = 0`. -/
theorem IsPSchauderFrame.eq_zero_of_forall_apply_eq_zero {p : ℝ} {f : ι → StrongDual 𝕜 X}
    {τ : ι → X} (hf : IsPSchauderFrame 𝕜 p f τ) {x : X} (hx : ∀ j : ι, f j x = 0) :
    x = 0 := by
  rw [hf.reconstruct x]
  simp [hx]

/-- Any `p`-Schauder frame on a space containing a nonzero vector has a nonempty index type. -/
theorem IsPSchauderFrame.nonempty_index_of_ne_zero {p : ℝ} {f : ι → StrongDual 𝕜 X}
    {τ : ι → X} (hf : IsPSchauderFrame 𝕜 p f τ) {x : X} (hx : x ≠ 0) :
    Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  apply hx
  exact hf.eq_zero_of_forall_apply_eq_zero fun j ↦ (hempty.false j).elim

/-- For any nonzero vector `x`, at least one frame coefficient `f j x` is nonzero. -/
theorem IsPSchauderFrame.exists_apply_ne_zero {p : ℝ} {f : ι → StrongDual 𝕜 X}
    {τ : ι → X} (hf : IsPSchauderFrame 𝕜 p f τ) {x : X} (hx : x ≠ 0) :
    ∃ j : ι, f j x ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hx (hf.eq_zero_of_forall_apply_eq_zero hall)

/-- Reindexing a `p`-Schauder frame along an equivalence `e : ι' ≃ ι` preserves the
`p`-Schauder frame property. -/
theorem IsPSchauderFrame.reindex {ι' : Type*} [Fintype ι'] {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X} (hf : IsPSchauderFrame 𝕜 p f τ) (e : ι' ≃ ι) :
    IsPSchauderFrame 𝕜 p (f ∘ e) (τ ∘ e) := by
  refine ⟨hf.one_lt, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa [Function.comp_apply, e.sum_comp (fun j ↦ ‖f j x‖ ^ p)] using hf.norm_rpow_eq_sum x
  · simpa [Function.comp_apply, e.sum_comp (fun j ↦ f j x • τ j)] using hf.reconstruct x

/-- Any normed space admitting a finite `p`-Schauder frame `(f, τ)` is finite-dimensional,
since `Set.range τ` spans `X`. -/
theorem IsPSchauderFrame.finiteDimensional {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) : FiniteDimensional 𝕜 X := by
  have hspan : Submodule.span 𝕜 (Set.range τ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [hf.reconstruct x]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfg : (⊤ : Submodule 𝕜 X).FG := hspan ▸ Submodule.fg_span (Set.finite_range τ)
  have hfinTop : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 X) := Module.Finite.iff_fg.mpr hfg
  exact (LinearEquiv.ofTop (⊤ : Submodule 𝕜 X) rfl).finiteDimensional

/-- Any normed space admitting a finite `p`-Schauder frame `(f, τ)` is complete (hence a
finite-dimensional Banach space). -/
theorem IsPSchauderFrame.completeSpace {p : ℝ} {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) : CompleteSpace X := by
  let _ : FiniteDimensional 𝕜 X := hf.finiteDimensional
  exact FiniteDimensional.completeSpace 𝕜 X

end PSchauderFrame

section AnalysisAndLpBasis

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (𝕜) in
/-- The `ℓ^p` analysis operator `θ_f : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)`
associated to a family `f : ι → StrongDual 𝕜 X`, sending `x` to `(f j x)_{j ∈ ι}`. -/
noncomputable def analysisOp (p : ℝ) (f : ι → StrongDual 𝕜 X) :
    X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) :=
  (PiLp.continuousLinearEquiv (ENNReal.ofReal p) 𝕜
    (fun _ : ι ↦ 𝕜)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi f)

variable (𝕜) in
/-- Definitional equation for `analysisOp`. -/
theorem analysisOp_def (p : ℝ) (f : ι → StrongDual 𝕜 X) :
    analysisOp 𝕜 p f =
      (PiLp.continuousLinearEquiv (ENNReal.ofReal p) 𝕜
        (fun _ : ι ↦ 𝕜)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi f) := by rfl

/-- Coordinatewise evaluation `(analysisOp 𝕜 p f x) j = f j x`. -/
@[simp, grind =]
theorem analysisOp_apply (p : ℝ) (f : ι → StrongDual 𝕜 X) (x : X) (j : ι) :
    analysisOp 𝕜 p f x j = f j x := by rfl

/-- For `1 ≤ p`, `‖analysisOp 𝕜 p f x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p`. -/
theorem norm_analysisOp_rpow_eq_sum [Fintype ι] {p : ℝ}
    (hp : 1 ≤ p) (f : ι → StrongDual 𝕜 X) (x : X) :
    ‖analysisOp 𝕜 p f x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [PiLp.norm_eq_sum (by rw [hp_toReal]; exact hp_pos), hp_toReal, one_div,
    Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hp_pos.ne']
  simp

/-- For `1 ≤ p`, the analysis operator `analysisOp 𝕜 p f` is an isometry into
`PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)` if and only if condition (i) of Definition
`\label{PSF}` holds: `‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p` for every `x : X`. -/
theorem isometry_analysisOp_iff_norm_rpow_eq_sum [Fintype ι] {p : ℝ}
    (hp : 1 ≤ p) (f : ι → StrongDual 𝕜 X) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    Isometry (analysisOp 𝕜 p f) ↔ ∀ x : X, ‖x‖ ^ p = ∑ j : ι, ‖f j x‖ ^ p := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨fun hisom x ↦ ?_, fun hnorm ↦ ?_⟩
  · have hnorm_eq : ‖analysisOp 𝕜 p f x‖ = ‖x‖ :=
      hisom.norm_map_of_map_zero (map_zero _) x
    calc
      ‖x‖ ^ p = ‖analysisOp 𝕜 p f x‖ ^ p := by rw [hnorm_eq]
      _ = ∑ j : ι, ‖f j x‖ ^ p := norm_analysisOp_rpow_eq_sum hp f x
  · refine AddMonoidHomClass.isometry_of_norm (analysisOp 𝕜 p f) fun x ↦ ?_
    have h1 : ‖analysisOp 𝕜 p f x‖ ^ p = ‖x‖ ^ p := by
      rw [norm_analysisOp_rpow_eq_sum hp, hnorm x]
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp_pos.ne').mp h1

/-- The analysis operator `θ_f` of a `p`-Schauder frame is an isometry into
`PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)`. -/
theorem IsPSchauderFrame.isometry_analysisOp [Fintype ι] {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X} (hf : IsPSchauderFrame 𝕜 p f τ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hf.one_lt.le⟩
    Isometry (analysisOp 𝕜 p f) :=
  (isometry_analysisOp_iff_norm_rpow_eq_sum hf.one_lt.le f).mpr hf.norm_rpow_eq_sum

variable (𝕜) in
/-- The `j`-th canonical basis vector `δ_j` of `PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)`. -/
public abbrev stdBasisLp [DecidableEq ι] (p : ℝ) (j : ι) :
    PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) :=
  PiLp.single (ENNReal.ofReal p) j (1 : 𝕜)

variable (𝕜) in
/-- Definitional equation for `stdBasisLp`. -/
theorem stdBasisLp_def [DecidableEq ι] (p : ℝ) (j : ι) :
    stdBasisLp 𝕜 p j = PiLp.single (ENNReal.ofReal p) j (1 : 𝕜) := rfl

/-- Coordinatewise evaluation of `stdBasisLp`. -/
theorem stdBasisLp_apply [DecidableEq ι] (p : ℝ) (j i : ι) :
    stdBasisLp 𝕜 p j i = (Pi.single j (1 : 𝕜) : ι → 𝕜) i := by
  simp [PiLp.single_apply, Pi.single_apply]

variable (𝕜) in
/-- The `j`-th coordinate functional `ζ_j` on `PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)`. -/
public abbrev coordFunctionalLp (p : ℝ) (j : ι) :
    StrongDual 𝕜 (PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)) :=
  PiLp.proj (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) j

variable (𝕜) in
/-- Definitional equation for `coordFunctionalLp`. -/
theorem coordFunctionalLp_def (p : ℝ) (j : ι) :
    coordFunctionalLp 𝕜 p j = PiLp.proj (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) j := rfl

/-- Evaluation of `coordFunctionalLp` on a vector in `PiLp`. -/
theorem coordFunctionalLp_apply (p : ℝ) (j : ι)
    (v : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)) :
    coordFunctionalLp 𝕜 p j v = v j := rfl

/-- Biorthogonality between `coordFunctionalLp` and `stdBasisLp`. -/
theorem coordFunctionalLp_stdBasisLp [DecidableEq ι] (p : ℝ) (j i : ι) :
    coordFunctionalLp 𝕜 p j (stdBasisLp 𝕜 p i) = if j = i then 1 else 0 := by
  simp [PiLp.single_apply]

/-- Canonical basis expansion in `PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)`. -/
theorem eq_sum_coordFunctionalLp_smul_stdBasisLp [Fintype ι] [DecidableEq ι] (p : ℝ)
    (v : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)) :
    v = ∑ j : ι, coordFunctionalLp 𝕜 p j v • stdBasisLp 𝕜 p j := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- The canonical basis and coordinate functionals form a `p`-Schauder frame for `PiLp`
whenever `1 < p`. -/
theorem isPSchauderFrame_stdBasisLp [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 1 < p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    IsPSchauderFrame 𝕜 p (coordFunctionalLp (ι := ι) 𝕜 p) (stdBasisLp (ι := ι) 𝕜 p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  refine ⟨hp, fun v ↦ ?_, fun v ↦ eq_sum_coordFunctionalLp_smul_stdBasisLp p v⟩
  have hv : analysisOp 𝕜 p (coordFunctionalLp (ι := ι) 𝕜 p) v = v := by
    ext j; simp
  simpa [hv] using norm_analysisOp_rpow_eq_sum hp.le (coordFunctionalLp (ι := ι) 𝕜 p) v

end AnalysisAndLpBasis

section SupportAndCoherence

variable {𝕜 X ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The `ℓ⁰` support cardinality `‖θ_f x‖₀`, i.e., the number of indices `j : ι` at which
`f j x ≠ 0`. -/
noncomputable def supportCard (f : ι → StrongDual 𝕜 X) (x : X) : ℕ :=
  (Function.support fun j : ι ↦ f j x).ncard

/-- Definitional equation for `supportCard`. -/
theorem supportCard_def (f : ι → StrongDual 𝕜 X) (x : X) :
    supportCard f x = (Function.support fun j : ι ↦ f j x).ncard := by rfl

/-- The support cardinality of the zero vector is `0`. -/
@[simp]
theorem supportCard_zero (f : ι → StrongDual 𝕜 X) :
    supportCard f 0 = 0 := by
  simp [supportCard_def]

/-- `supportCard f x` equals the `Set.ncard` of the coordinate support of `analysisOp 𝕜 p f x`. -/
theorem supportCard_eq_ncard_support_analysisOp (p : ℝ) (f : ι → StrongDual 𝕜 X) (x : X) :
    supportCard f x = (Function.support fun j : ι ↦ analysisOp 𝕜 p f x j).ncard := by
  simp [supportCard_def]

/-- On a finite index type `ι` with decidable scalar equality, `supportCard f x` equals the
cardinality of `Finset.univ.filter (fun j : ι ↦ f j x ≠ 0)`. -/
theorem supportCard_eq_card_filter [Fintype ι] [DecidableEq 𝕜]
    (f : ι → StrongDual 𝕜 X) (x : X) :
    supportCard f x = (Finset.univ.filter fun j : ι ↦ f j x ≠ 0).card := by
  rw [supportCard_def, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

/-- `supportCard f x` is bounded above by `Fintype.card ι`. -/
theorem supportCard_le_card [Fintype ι] (f : ι → StrongDual 𝕜 X) (x : X) :
    supportCard f x ≤ Fintype.card ι := by
  classical
  rw [supportCard_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- For any `p`-Schauder frame and any nonzero `x : X`, `0 < supportCard f x`. -/
theorem IsPSchauderFrame.supportCard_pos [Fintype ι] {p : ℝ} {f : ι → StrongDual 𝕜 X}
    {τ : ι → X} (hf : IsPSchauderFrame 𝕜 p f τ) {x : X} (hx : x ≠ 0) :
    0 < supportCard f x := by
  classical
  rw [supportCard_eq_card_filter]
  obtain ⟨j, hj⟩ := hf.exists_apply_ne_zero hx
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Restricting a sum `∑ j : ι, ‖f j x‖ ^ p` (`0 < p`) to the support of `j ↦ f j x`. -/
theorem sum_norm_rpow_eq_sum_support [Fintype ι] [DecidableEq 𝕜] {p : ℝ} (hp : 0 < p)
    (f : ι → StrongDual 𝕜 X) (x : X) :
    ∑ j : ι, ‖f j x‖ ^ p =
      ∑ j ∈ Finset.univ.filter (fun j : ι ↦ f j x ≠ 0), ‖f j x‖ ^ p := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hfj : f j x = 0 := by
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  simp [hfj, Real.zero_rpow hp.ne']

/-- The maximum cross-pairing modulus `max_{j ∈ ι, k ∈ κ} ‖f j (ω k)‖` between a dual family
`f : ι → StrongDual 𝕜 X` and a primal family `ω : κ → X` (equal to `0` if `ι × κ` is empty). -/
noncomputable def crossCoherence [Fintype ι] [Fintype κ]
    (f : ι → StrongDual 𝕜 X) (ω : κ → X) : ℝ :=
  ((Finset.univ : Finset (ι × κ)).sup fun q ↦ Real.toNNReal ‖f q.1 (ω q.2)‖).toReal

/-- Definitional equation for `crossCoherence`. -/
theorem crossCoherence_def [Fintype ι] [Fintype κ] (f : ι → StrongDual 𝕜 X) (ω : κ → X) :
    crossCoherence f ω =
      ((Finset.univ : Finset (ι × κ)).sup fun q ↦ Real.toNNReal ‖f q.1 (ω q.2)‖).toReal := by rfl

/-- `crossCoherence f ω` is always nonnegative. -/
theorem crossCoherence_nonneg [Fintype ι] [Fintype κ] (f : ι → StrongDual 𝕜 X) (ω : κ → X) :
    0 ≤ crossCoherence f ω :=
  NNReal.coe_nonneg _

/-- Every pairwise pairing norm `‖f j (ω k)‖` is bounded above by `crossCoherence f ω`. -/
theorem norm_apply_le_crossCoherence [Fintype ι] [Fintype κ]
    (f : ι → StrongDual 𝕜 X) (ω : κ → X) (j : ι) (k : κ) :
    ‖f j (ω k)‖ ≤ crossCoherence f ω := by
  have hle : Real.toNNReal ‖f j (ω k)‖ ≤
      (Finset.univ : Finset (ι × κ)).sup fun q ↦ Real.toNNReal ‖f q.1 (ω q.2)‖ :=
    Finset.le_sup (f := fun q : ι × κ ↦ Real.toNNReal ‖f q.1 (ω q.2)‖) (Finset.mem_univ (j, k))
  calc
    ‖f j (ω k)‖ = (Real.toNNReal ‖f j (ω k)‖ : ℝ) := (Real.coe_toNNReal _ (norm_nonneg _)).symm
    _ ≤ crossCoherence f ω := NNReal.coe_le_coe.mpr hle

/-- Upper bounds `crossCoherence f ω ≤ C` for `0 ≤ C` are equivalent to uniform pairwise bounds. -/
@[simp, grind =]
theorem crossCoherence_le_iff [Fintype ι] [Fintype κ] {f : ι → StrongDual 𝕜 X} {ω : κ → X}
    {C : ℝ} (hC : 0 ≤ C) :
    crossCoherence f ω ≤ C ↔ ∀ (j : ι) (k : κ), ‖f j (ω k)‖ ≤ C := by
  rw [crossCoherence_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h j k ↦ ?_, fun h q _ ↦ ?_⟩
  · have hjk := Real.toNNReal_le_iff_le_coe.mp (h (j, k) (Finset.mem_univ _))
    simpa [Real.coe_toNNReal C hC] using hjk
  · exact Real.toNNReal_le_iff_le_coe.mpr (h q.1 q.2)

/-- When `ι` and `κ` are nonempty, `crossCoherence f ω` equals `Finset.univ.sup'` of
`‖f q.1 (ω q.2)‖`. -/
theorem crossCoherence_eq_sup' [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (f : ι → StrongDual 𝕜 X) (ω : κ → X) :
    crossCoherence f ω =
      Finset.univ.sup' Finset.univ_nonempty fun q : ι × κ ↦ ‖f q.1 (ω q.2)‖ := by
  refine le_antisymm ?_ ?_
  · rw [crossCoherence_le_iff (le_trans (norm_nonneg _)
      (Finset.le_sup' (fun q : ι × κ ↦ ‖f q.1 (ω q.2)‖)
        (Finset.mem_univ (Classical.arbitrary (ι × κ)))))]
    intro j k
    exact Finset.le_sup' (fun q : ι × κ ↦ ‖f q.1 (ω q.2)‖) (Finset.mem_univ (j, k))
  · exact Finset.sup'_le _ _ fun q _ ↦ norm_apply_le_crossCoherence f ω q.1 q.2

/-- If `(f, τ)` and `(g, ω)` are `p`-Schauder frames on a space containing a nonzero vector `x`,
then `0 < crossCoherence f ω`. -/
theorem IsPSchauderFrame.crossCoherence_pos [Fintype ι] [Fintype κ] {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X} {g : κ → StrongDual 𝕜 X} {ω : κ → X}
    (hf : IsPSchauderFrame 𝕜 p f τ) (hg : IsPSchauderFrame 𝕜 p g ω)
    {x : X} (hx : x ≠ 0) :
    0 < crossCoherence f ω := by
  by_contra hle
  push Not at hle
  have hzero : ∀ (j : ι) (k : κ), f j (ω k) = 0 := fun j k ↦ by
    have h1 := (norm_apply_le_crossCoherence f ω j k).trans hle
    exact norm_le_zero_iff.mp h1
  have hfx_zero : ∀ j : ι, f j x = 0 := fun j ↦ by
    calc
      f j x = f j (∑ k : κ, g k x • ω k) := by rw [← hg.reconstruct x]
      _ = ∑ k : κ, g k x * f j (ω k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      _ = 0 := by simp [hzero]
  exact hx (hf.eq_zero_of_forall_apply_eq_zero hfx_zero)

end SupportAndCoherence

end Papers.arxiv_2304_03324
