module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Arianne Meijer - van de
   Griend, Veli Mäkinen, "From Bit-Parallelism to Quantum String Matching for Labelled Graphs",
   arXiv:2302.02848, https://arxiv.org/abs/2302.02848. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2302_02848.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplitude Amplification, BBHT Boosting, and Post-Preparation Impossibility Bounds

This module connects state-preparation unitaries on arbitrary finite Hilbert spaces
`EuclideanSpace ℂ ι` to `CslibFrontier`'s Grover and unknown-count search machinery
(`Cslib.Quantum.grover`, `Cslib.Quantum.run_grover_of_weight`, `Cslib.Quantum.randomGrover_search`),
and establishes both the positive amplitude-amplification bounds and the negative impossibility
bounds governing Algorithms 1 and 2 of `arXiv:2302.02848`:

- **Positive bridge (Brassard–Høyer–Mosca–Tapp amplitude amplification + BBHT boosting)**:
  lifting `Cslib.Quantum.grover` via `liftState` shows that iterating
  `Q = reflectAbout ψ ∘ phaseFlip marked` (i.e. `U (2|0⟩⟨0| - I) U† S_marked`) achieves exact
  success probability `sin²((2k + 1) θ)` (`measureProb_ampAmpRun`), and averaging uniformly over
  `k ∈ {0, ..., ⌊√N⌋}` and repeating `c ≥ 1` times gives probability `0` when no branch is marked
  and `≥ 1 - (3/4)^c > 1 - (7/8)^c` when at least one branch is marked.
- **Refutation of uniform solution-count guessing (`main.tex:242, 388–389`)**:
  choosing a guess `K ∈ [0, N]` uniformly and running `⌊(π/4) √(N/K)⌋` iterations yields success
  probability `< 1/8` for `N = 1024, M = 1`, failing `1 - (7/8)^c` for every `c ≥ 1`.
- **Post-preparation impossibility bounds**:
  (1) a decoupled Grover operator whose diffusion acts trivially on the flag register leaves the
  flag measurement probability strictly invariant (`measureProb_decoupled_grover_invariant`);
  (2) any input-independent linear isometry `V` and zero-false-positive measurement satisfies
  `measureProb (V ψ₁) S ≤ ‖ψ₁ - ψ₀‖²` (`measureProb_le_norm_sq_sub_of_zero`);
  (3) even with two-sided error on `c` tensor copies, distinguishing advantage is at most
  `2 c ‖ψ₁ - ψ₀‖` (`abs_measureProb_tensorPow_sub_le`).
-/

public section

namespace Papers.arxiv_2302_02848

open Finset Real

/-! ### Phase Oracle, Reflection, and Amplitude Amplification -/

section AmpAmp

variable {ι : Type*} [Fintype ι]

/-- Phase-flip unitary `|y⟩ ↦ (-1)^{marked y} |y⟩` on `EuclideanSpace ℂ ι`. -/
noncomputable def phaseFlip (marked : ι → Bool) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun y ↦ (if marked y then (-1 : ℂ) else 1) * ψ.ofLp y
  invFun ψ := WithLp.toLp 2 fun y ↦ (if marked y then (-1 : ℂ) else 1) * ψ.ofLp y
  left_inv ψ := by
    ext y
    change (if marked y then (-1 : ℂ) else 1) * ((if marked y then (-1 : ℂ) else 1) * ψ.ofLp y) =
      ψ.ofLp y
    cases marked y <;> simp
  right_inv ψ := by
    ext y
    change (if marked y then (-1 : ℂ) else 1) * ((if marked y then (-1 : ℂ) else 1) * ψ.ofLp y) =
      ψ.ofLp y
    cases marked y <;> simp
  map_add' ψ φ := by
    ext y
    change (if marked y then (-1 : ℂ) else 1) * (ψ.ofLp y + φ.ofLp y) = _
    simp [mul_add]
  map_smul' c ψ := by
    ext y
    change (if marked y then (-1 : ℂ) else 1) * (c * ψ.ofLp y) =
      c * ((if marked y then (-1 : ℂ) else 1) * ψ.ofLp y)
    ring
  norm_map' ψ := by
    have h : ‖(WithLp.toLp 2 fun y ↦ (if marked y then (-1 : ℂ) else 1) * ψ.ofLp y :
        EuclideanSpace ℂ ι)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [norm_mul]
      cases marked y <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

@[simp] theorem phaseFlip_apply (marked : ι → Bool) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (phaseFlip marked ψ).ofLp y = (if marked y then (-1 : ℂ) else 1) * ψ.ofLp y := by
  rfl

@[simp] theorem phaseFlip_ket [DecidableEq ι] (marked : ι → Bool) (x : ι) :
    phaseFlip marked (Cslib.Quantum.ket x) =
      (if marked x then (-1 : ℂ) else 1) • Cslib.Quantum.ket x := by
  ext y
  simp only [phaseFlip_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Reflection `2 |ψ⟩⟨ψ| - I` about the line spanned by `ψ`. -/
noncomputable def reflectAbout (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (ℂ ∙ ψ).reflection

/-- Explicit formula for `reflectAbout ψ` when `‖ψ‖ = 1`: `v ↦ 2 ⟪ψ, v⟫ ψ - v`. -/
theorem reflectAbout_apply_of_norm_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (v : EuclideanSpace ℂ ι) :
    reflectAbout ψ v = ((2 : ℂ) * @inner ℂ _ _ ψ v) • ψ - v := by
  rw [reflectAbout, Submodule.reflection_apply, Submodule.starProjection_singleton, hψ]
  simp only [one_pow, two_smul, ← add_smul]
  congr 2
  push_cast
  ring

/-- Conjugating `reflectAbout φ` by a unitary `U` yields `reflectAbout (U φ)`:
`U (2 |φ⟩⟨φ| - I) U† = 2 |U φ⟩⟨U φ| - I`. -/
theorem reflectAbout_conj {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    {φ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (v : EuclideanSpace ℂ κ) :
    U (reflectAbout φ (U.symm v)) = reflectAbout (U φ) v := by
  have hUφ : ‖U φ‖ = 1 := by rw [U.norm_map, hφ]
  rw [reflectAbout_apply_of_norm_one hφ, reflectAbout_apply_of_norm_one hUφ,
    map_sub, map_smul, U.apply_symm_apply]
  congr 2
  have hinner : @inner ℂ _ _ φ (U.symm v) = @inner ℂ _ _ (U φ) v := by
    simpa [U.apply_symm_apply] using (U.inner_map_map φ (U.symm v)).symm
  rw [hinner]

/-- One amplitude-amplification iterate `Q = (2 |ψ⟩⟨ψ| - I) S_marked`. -/
noncomputable def ampAmpStep (ψ : EuclideanSpace ℂ ι) (marked : ι → Bool) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (phaseFlip marked).trans (reflectAbout ψ)

/-- State after `k` amplitude-amplification iterates starting from `ψ`. -/
noncomputable def ampAmpRun (ψ : EuclideanSpace ℂ ι) (marked : ι → Bool) (k : ℕ) :
    EuclideanSpace ℂ ι :=
  (ampAmpStep ψ marked)^[k] ψ

@[simp] theorem ampAmpRun_zero (ψ : EuclideanSpace ℂ ι) (marked : ι → Bool) :
    ampAmpRun ψ marked 0 = ψ := by
  rfl

@[simp] theorem ampAmpRun_succ (ψ : EuclideanSpace ℂ ι) (marked : ι → Bool) (k : ℕ) :
    ampAmpRun ψ marked (k + 1) = reflectAbout ψ (phaseFlip marked (ampAmpRun ψ marked k)) := by
  simp [ampAmpRun, Function.iterate_succ_apply', ampAmpStep]

/-! ### Bridge to `Cslib.Quantum.Grover` and `Cslib.Quantum.UnknownSearch` -/

/-- Embed the control-`true` subspace of `Cslib.Quantum.State N Unit` into `EuclideanSpace ℂ ι`
along a branch map `f : Fin N → ι`. -/
noncomputable def liftState [DecidableEq ι] {N : ℕ} (f : Fin N → ι)
    (φ : Cslib.Quantum.State N Unit) : EuclideanSpace ℂ ι :=
  ∑ j : Fin N, φ.ofLp (j, true, ()) • Cslib.Quantum.ket (f j)

omit [Fintype ι] in
theorem liftState_apply [DecidableEq ι] {N : ℕ} {f : Fin N → ι} (hf : Function.Injective f)
    (φ : Cslib.Quantum.State N Unit) (y : ι) :
    (liftState f φ).ofLp y =
      if h : ∃ j : Fin N, f j = y then φ.ofLp (Classical.choose h, true, ()) else 0 := by
  have hsum : (liftState f φ).ofLp y =
      ∑ j : Fin N, φ.ofLp (j, true, ()) * (Cslib.Quantum.ket (f j)).ofLp y := by
    simp only [liftState, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hsum]
  by_cases hy : ∃ j : Fin N, f j = y
  · simp only [hy, ↓reduceDIte]
    set j₀ := Classical.choose hy
    have hj₀ : f j₀ = y := Classical.choose_spec hy
    rw [sum_eq_single j₀]
    · simp [Cslib.Quantum.ket_apply, hj₀]
    · intro j _ hne
      have : y ≠ f j := by rw [← hj₀]; exact fun h ↦ hne (hf h.symm)
      simp [Cslib.Quantum.ket_apply, this]
    · simp
  · simp only [hy, ↓reduceDIte]
    refine sum_eq_zero fun j _ ↦ ?_
    have : y ≠ f j := fun h ↦ hy ⟨j, h.symm⟩
    simp [Cslib.Quantum.ket_apply, this]

omit [Fintype ι] in
theorem liftState_apply_self [DecidableEq ι] {N : ℕ} {f : Fin N → ι} (hf : Function.Injective f)
    (φ : Cslib.Quantum.State N Unit) (j : Fin N) :
    (liftState f φ).ofLp (f j) = φ.ofLp (j, true, ()) := by
  have hex : ∃ k : Fin N, f k = f j := ⟨j, rfl⟩
  rw [liftState_apply hf]
  simp only [hex, ↓reduceDIte]
  have heq : Classical.choose hex = j := hf (Classical.choose_spec hex)
  rw [heq]

omit [Fintype ι] in
/-- `liftState f` sends `Cslib.Quantum.uniform N` to `uniformBranchState f`. -/
theorem liftState_uniform [DecidableEq ι] {N : ℕ} {f : Fin N → ι} (hf : Function.Injective f) :
    liftState f (Cslib.Quantum.uniform N) = uniformBranchState f := by
  ext y
  rw [liftState_apply hf, uniformBranchState_apply hf]
  by_cases hy : ∃ j : Fin N, f j = y
  · simp [hy, Cslib.Quantum.uniform]
  · simp [hy]

/-- `liftState f` intertwines `Cslib.Quantum.phaseOracle (marked ∘ f)` with `phaseFlip marked`. -/
theorem liftState_phaseOracle [DecidableEq ι] {N : ℕ} (f : Fin N → ι) (marked : ι → Bool)
    (φ : Cslib.Quantum.State N Unit) :
    liftState f (Cslib.Quantum.phaseOracle (marked ∘ f) φ) =
      phaseFlip marked (liftState f φ) := by
  simp only [liftState, Cslib.Quantum.phaseOracle_apply, Bool.true_and, Function.comp_apply,
    map_sum, map_smul, phaseFlip_ket, smul_smul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- `liftState f` intertwines `Cslib.Quantum.diffusion N` with
`reflectAbout (uniformBranchState f)`. -/
theorem liftState_diffusion [DecidableEq ι] {N : ℕ} (hN : 0 < N) {f : Fin N → ι}
    (hf : Function.Injective f) (φ : Cslib.Quantum.State N Unit) :
    liftState f (Cslib.Quantum.diffusion N φ) =
      reflectAbout (uniformBranchState f) (liftState f φ) := by
  have hnorm : ‖uniformBranchState f‖ = 1 := norm_uniformBranchState hN hf
  rw [reflectAbout_apply_of_norm_one hnorm]
  have hinner : @inner ℂ _ _ (uniformBranchState f) (liftState f φ) =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ∑ j : Fin N, φ.ofLp (j, true, ()) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply]
    have hfilt : ∑ y : ι, (liftState f φ).ofLp y * star ((uniformBranchState f).ofLp y) =
        ∑ y ∈ univ.image f, (liftState f φ).ofLp y * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by
      rw [← sum_filter_add_sum_filter_not univ (fun y ↦ y ∈ univ.image f)]
      have h1 : ∑ y ∈ univ.filter (fun y ↦ y ∈ univ.image f),
          (liftState f φ).ofLp y * star ((uniformBranchState f).ofLp y) =
          ∑ y ∈ univ.image f, (liftState f φ).ofLp y * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by
        rw [filter_mem_eq_inter, univ_inter]
        refine sum_congr rfl fun y hy ↦ ?_
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy
        simp [uniformBranchState_apply hf]
      have h2 : ∑ y ∈ univ.filter (fun y ↦ y ∉ univ.image f),
          (liftState f φ).ofLp y * star ((uniformBranchState f).ofLp y) = 0 := by
        refine sum_eq_zero fun y hy ↦ ?_
        have hny : ¬ ∃ j : Fin N, f j = y := by
          rintro ⟨j, rfl⟩
          exact (mem_filter.mp hy).2 (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
        simp [uniformBranchState_apply hf, hny]
      rw [h1, h2, add_zero]
    rw [hfilt, sum_image (fun a _ b _ hab ↦ hf hab), mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [liftState_apply_self hf, mul_comm]
  have hsq : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hsum_ctrl : (∑ q : Fin N × Bool × Unit,
      if Cslib.Quantum.groverControl q then φ.ofLp q else 0) =
      ∑ j : Fin N, φ.ofLp (j, true, ()) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, sum_singleton,
      Cslib.Quantum.groverControl_mk, ite_true, Bool.false_eq_true, ite_false, add_zero]
  ext y
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner]
  by_cases hy : ∃ j : Fin N, f j = y
  · obtain ⟨j, rfl⟩ := hy
    rw [liftState_apply_self hf, liftState_apply_self hf, uniformBranchState_apply hf,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨j, rfl⟩ h, Cslib.Quantum.diffusion_apply hN, hsum_ctrl]
    simp only [Cslib.Quantum.groverControl_mk, ite_true]
    linear_combination (2 * ∑ k : Fin N, φ.ofLp (k, true, ())) * hsq.symm
  · rw [liftState_apply hf, dite_eq_right_iff.mpr fun h ↦ absurd h hy,
      liftState_apply hf, dite_eq_right_iff.mpr fun h ↦ absurd h hy,
      uniformBranchState_apply hf, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    ring

/-- **Exact correspondence with `Cslib.Quantum.grover`**: `k` iterations of `ampAmpStep` on
`uniformBranchState f` equal the lift of `k` queries of `Cslib.Quantum.grover N` on `marked ∘ f`. -/
theorem liftState_run_grover [DecidableEq ι] {N : ℕ} (hN : 0 < N) {f : Fin N → ι}
    (hf : Function.Injective f) (marked : ι → Bool) (k : ℕ) :
    liftState f (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
        (marked ∘ f) k) =
      ampAmpRun (uniformBranchState f) marked k := by
  induction k with
  | zero =>
    simpa [Cslib.Quantum.run, Cslib.Quantum.grover] using liftState_uniform hf
  | succ k ih =>
    simp only [Cslib.Quantum.run, Cslib.Quantum.grover, LinearIsometryEquiv.coe_toLinearIsometry,
      ampAmpRun_succ]
    rw [liftState_diffusion hN hf, liftState_phaseOracle, ih]

/-- Measuring the marked predicate on `liftState f φ` (when `φ` has zero control-`false`
amplitudes) equals the sum of `Cslib.Quantum.regProb φ j` over marked indices `j`. -/
theorem measureProb_liftState_marked [DecidableEq ι] {N : ℕ} {f : Fin N → ι}
    (hf : Function.Injective f) (marked : ι → Bool) {φ : Cslib.Quantum.State N Unit}
    (hctrl : ∀ j : Fin N, φ.ofLp (j, false, ()) = 0) :
    Cslib.Quantum.measureProb (liftState f φ) (univ.filter fun y ↦ marked y = true) =
      ∑ j with (marked ∘ f) j = true, Cslib.Quantum.regProb φ j := by
  rw [Cslib.Quantum.measureProb]
  have h1 : ∑ y ∈ univ.filter (fun y ↦ marked y = true), ‖(liftState f φ).ofLp y‖ ^ 2 =
      ∑ y ∈ (univ.filter (fun y ↦ marked y = true)) ∩ univ.image f,
        ‖(liftState f φ).ofLp y‖ ^ 2 := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun y ↦ marked y = true)
      (fun y ↦ y ∈ univ.image f)]
    have ha : ∑ y ∈ (univ.filter fun y ↦ marked y = true).filter (fun y ↦ y ∈ univ.image f),
        ‖(liftState f φ).ofLp y‖ ^ 2 =
        ∑ y ∈ (univ.filter fun y ↦ marked y = true) ∩ univ.image f,
          ‖(liftState f φ).ofLp y‖ ^ 2 := by
      rw [filter_mem_eq_inter]
    have hb : ∑ y ∈ (univ.filter fun y ↦ marked y = true).filter (fun y ↦ y ∉ univ.image f),
        ‖(liftState f φ).ofLp y‖ ^ 2 = 0 := by
      refine sum_eq_zero fun y hy ↦ ?_
      have hny : ¬ ∃ j : Fin N, f j = y := by
        rintro ⟨j, rfl⟩
        exact (mem_filter.mp hy).2 (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
      simp [liftState_apply hf, hny]
    linarith
  have himg : (univ.filter fun y ↦ marked y = true) ∩ univ.image f =
      (univ.filter fun j : Fin N ↦ (marked ∘ f) j = true).image f := by
    ext y
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨hy, j, rfl⟩; exact ⟨j, hy, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j, rfl⟩
  rw [h1, himg, sum_image (fun a _ b _ hab ↦ hf hab)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [liftState_apply_self hf, Cslib.Quantum.regProb_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, sum_singleton,
    hctrl j, norm_zero, zero_pow two_ne_zero, add_zero]

/-- **Exact amplitude-amplification success probability** (`main.tex:640`, reusing
`Cslib.Quantum.sum_regProb_run_grover`): after `k` iterates, measuring a marked basis state
succeeds with probability `sin²((2k + 1) θ)` where `sin² θ = M / N`. -/
theorem measureProb_ampAmpRun [DecidableEq ι] {N : ℕ} (hN : 0 < N) {f : Fin N → ι}
    (hf : Function.Injective f) (marked : ι → Bool) (k : ℕ) :
    Cslib.Quantum.measureProb (ampAmpRun (uniformBranchState f) marked k)
        (univ.filter fun y ↦ marked y = true) =
      Real.sin ((2 * k + 1) * Cslib.Quantum.searchAngle N
        (Cslib.BitString.weight (marked ∘ f))) ^ 2 := by
  rw [← liftState_run_grover hN hf, measureProb_liftState_marked hf,
    Cslib.Quantum.sum_regProb_run_grover hN]
  intro j
  simp [Cslib.Quantum.run_grover_of_weight hN]

/-! ### BBHT Random Iteration Count and `c`-Trial Boosting (Appendix C, `main.tex:640–651`) -/

/-- Average single-trial success probability of amplitude amplification when the iteration count
`k` is drawn uniformly from `{0, ..., R - 1}`. -/
noncomputable def bbhtSingleTrialProb (ψ : EuclideanSpace ℂ ι) (marked : ι → Bool) (R : ℕ) : ℝ :=
  (∑ k ∈ range R, Cslib.Quantum.measureProb (ampAmpRun ψ marked k)
    (univ.filter fun y ↦ marked y = true)) / R

/-- Overall success probability of `c` independent trials, returning `true` if at least one trial
succeeds: `1 - (1 - p)^c`. -/
def repeatedSuccessProb (p : ℝ) (c : ℕ) : ℝ :=
  1 - (1 - p) ^ c

@[simp] theorem repeatedSuccessProb_zero (c : ℕ) : repeatedSuccessProb 0 c = 0 := by
  simp [repeatedSuccessProb]

/-- If no branch is marked, BBHT amplitude amplification returns `true` with probability `0`
(so it returns `false` with probability `1`). -/
theorem bbhtSingleTrialProb_eq_zero_of_none [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    {f : Fin N → ι} (hf : Function.Injective f) (marked : ι → Bool) (R : ℕ)
    (hnone : ∀ j : Fin N, marked (f j) = false) :
    bbhtSingleTrialProb (uniformBranchState f) marked R = 0 := by
  have hw : Cslib.BitString.weight (marked ∘ f) = 0 := by
    simp [Cslib.BitString.weight, hnone]
  simp only [bbhtSingleTrialProb, measureProb_ampAmpRun hN hf, hw, Cslib.Quantum.searchAngle_zero,
    mul_zero, Real.sin_zero, zero_pow two_ne_zero, sum_const_zero, zero_div]

/-- For any single-trial success probability `p` with `1 / 4 ≤ p ≤ 1` and any `c : ℕ`,
`c` independent trials succeed with probability at least `1 - (3 / 4)^c`. -/
theorem repeatedSuccessProb_ge_one_sub_three_quarters_pow {p : ℝ} {c : ℕ}
    (hp : 1 / 4 ≤ p) (hp1 : p ≤ 1) :
    1 - (3 / 4 : ℝ) ^ c ≤ repeatedSuccessProb p c := by
  rw [repeatedSuccessProb]
  have hpow : (1 - p) ^ c ≤ (3 / 4 : ℝ) ^ c :=
    pow_le_pow_left₀ (by linarith) (by linarith) c
  linarith

/-- For any `c ≥ 1` and `1 / 4 ≤ p ≤ 1`, `c` independent trials succeed with probability strictly
greater than `1 - (7 / 8)^c`. -/
theorem repeatedSuccessProb_gt_one_sub_seven_eighths_pow {p : ℝ} {c : ℕ}
    (hc : 1 ≤ c) (hp : 1 / 4 ≤ p) (hp1 : p ≤ 1) :
    1 - (7 / 8 : ℝ) ^ c < repeatedSuccessProb p c := by
  have h1 := repeatedSuccessProb_ge_one_sub_three_quarters_pow (c := c) hp hp1
  have hlt : (3 / 4 : ℝ) ^ c < (7 / 8 : ℝ) ^ c :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- Conversely, if `p < 1 / 8`, then for every `c ≥ 1`, `c` independent trials succeed with
probability strictly less than `1 - (7 / 8)^c`. -/
theorem repeatedSuccessProb_lt_one_sub_seven_eighths_pow {p : ℝ} {c : ℕ}
    (hc : 1 ≤ c) (hp : p < 1 / 8) :
    repeatedSuccessProb p c < 1 - (7 / 8 : ℝ) ^ c := by
  rw [repeatedSuccessProb]
  have hgt : (7 / 8 : ℝ) ^ c < (1 - p) ^ c :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
  linarith

/-- Every `bbhtSingleTrialProb` lies in `[0, 1]` for a unit initial state and `0 < R`. -/
theorem bbhtSingleTrialProb_le_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (marked : ι → Bool) {R : ℕ} (hR : 0 < R) :
    bbhtSingleTrialProb ψ marked R ≤ 1 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hnorm : ∀ k, ‖ampAmpRun ψ marked k‖ = 1 := by
    intro k
    induction k with
    | zero => exact hψ
    | succ k ih =>
      rw [ampAmpRun_succ, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ih]
  rw [bbhtSingleTrialProb, div_le_one hRpos]
  calc ∑ k ∈ range R, Cslib.Quantum.measureProb (ampAmpRun ψ marked k)
          (univ.filter fun y ↦ marked y = true)
      ≤ ∑ _k ∈ range R, (1 : ℝ) := by
        refine sum_le_sum fun k _ ↦ ?_
        calc Cslib.Quantum.measureProb (ampAmpRun ψ marked k) _
            ≤ Cslib.Quantum.measureProb (ampAmpRun ψ marked k) univ :=
              Cslib.Quantum.measureProb_le_measureProb_univ _ _
          _ = 1 := by rw [Cslib.Quantum.measureProb_univ, hnorm k, one_pow]
    _ = R := by simp

/-- **BBHT unknown-count amplitude amplification lower bound** (reusing
`Cslib.Quantum.randomGrover_search`): if at least one branch `j : Fin N` is marked, then drawing
`k` uniformly from `{0, ..., ⌊√N⌋}` achieves single-trial success probability at least `1 / 4`. -/
theorem bbhtSingleTrialProb_ge_quarter_of_exists [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    {f : Fin N → ι} (hf : Function.Injective f) (marked : ι → Bool)
    (hex : ∃ j : Fin N, marked (f j) = true) :
    1 / 4 ≤ bbhtSingleTrialProb (uniformBranchState f) marked (Nat.sqrt N + 1) := by
  have hbbht := (Cslib.Quantum.randomGrover_search hN).2.2 (marked ∘ f) hex
  rw [Cslib.Quantum.sum_regProb_run_randomGrover hN (by omega)] at hbbht
  simpa only [bbhtSingleTrialProb, measureProb_ampAmpRun hN hf] using hbbht

/-- **BBHT `c`-trial boosting**: if at least one branch is marked and `c ≥ 1`, then `c`
independent trials with random iteration count in `{0, ..., ⌊√N⌋}` succeed with probability
strictly greater than `1 - (7 / 8)^c` (in fact `≥ 1 - (3 / 4)^c`). -/
theorem bbhtRepeatedProb_gt_one_sub_seven_eighths_pow [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    {f : Fin N → ι} (hf : Function.Injective f) (marked : ι → Bool)
    (hex : ∃ j : Fin N, marked (f j) = true) {c : ℕ} (hc : 1 ≤ c) :
    1 - (7 / 8 : ℝ) ^ c <
      repeatedSuccessProb (bbhtSingleTrialProb (uniformBranchState f) marked (Nat.sqrt N + 1)) c :=
  repeatedSuccessProb_gt_one_sub_seven_eighths_pow hc
    (bbhtSingleTrialProb_ge_quarter_of_exists hN hf marked hex)
    (bbhtSingleTrialProb_le_one (norm_uniformBranchState hN hf) marked (Nat.succ_pos _))

/-! ### Refutation of Uniform Solution-Count Guessing (`main.tex:242, 388–389`) -/

/-- Optimal Grover iteration count assuming `K` solutions out of `N`: `⌊(π/4) √(N/K)⌋` for `K ≥ 1`
and `0` for `K = 0`. -/
noncomputable def optimalGroverIters (N K : ℕ) : ℕ :=
  if K = 0 then 0 else ⌊Real.pi / 4 * Real.sqrt ((N : ℝ) / K)⌋₊

/-- Average single-trial success probability when guessing `K ∈ [0, N]` uniformly at random and
running `optimalGroverIters N K` Grover iterations (`main.tex:242, 388–389`). -/
noncomputable def uniformSolutionGuessProb (N M : ℕ) : ℝ :=
  (∑ K ∈ range (N + 1),
    Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) * Cslib.Quantum.searchAngle N M) ^ 2) /
      (N + 1 : ℝ)

/-- **Refutation of uniform solution-count guessing**: for every `N ≥ 1024` and `M = 1` marked item,
choosing `K ∈ [0, N]` uniformly as a guess for the number of solutions and running the optimal
number of Grover iterations for `K` yields single-trial success probability `< 1 / 8`, and hence
`c`-trial success probability `< 1 - (7 / 8)^c` for every `c ≥ 1`. -/
theorem uniformSolutionGuessProb_lt_one_eighth {N : ℕ} (hN : 1024 ≤ N) :
    uniformSolutionGuessProb N 1 < 1 / 8 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_ge : (32 : ℝ) ≤ Real.sqrt N := by
    rw [show (32 : ℝ) = Real.sqrt 1024 by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hθ0 : 0 ≤ Cslib.Quantum.searchAngle N 1 := Cslib.Quantum.searchAngle_nonneg N 1
  have hsin : Real.sin (Cslib.Quantum.searchAngle N 1) ≤ 1 / 32 := by
    rw [Cslib.Quantum.sin_searchAngle (by omega), Real.sqrt_div (by positivity), Nat.cast_one,
      Real.sqrt_one]
    exact one_div_le_one_div_of_le (by norm_num) hsqrt_ge
  have hθ_lt : Cslib.Quantum.searchAngle N 1 < 1 / 30 := by
    have hθ_le : Cslib.Quantum.searchAngle N 1 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin30 : (1 / 32 : ℝ) < Real.sin (1 / 30) := by
      have hlow := Real.sin_gt_sub_cube (x := (1 / 30 : ℝ)) (by norm_num)
      linarith
    by_contra hge
    push Not at hge
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hθ_le hge
    linarith
  let K₀ : ℕ := N / 16 + 1
  have hK₀_le : K₀ ≤ N + 1 := by omega
  have hterm_large : ∀ K ∈ Ico K₀ (N + 1),
      Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1) ^ 2 ≤ 1 / 16 := by
    intro K hK
    have hK_lo : K₀ ≤ K := (mem_Ico.mp hK).1
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hratio : (N : ℝ) / K < 16 := by
      rw [div_lt_iff₀ hKpos]
      have hnat : N < 16 * K := by omega
      exact_mod_cast hnat
    have hsqrt : Real.sqrt ((N : ℝ) / K) < 4 := by
      have h16 : (4 : ℝ) = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h16]
      exact Real.sqrt_lt_sqrt (by positivity) hratio
    have hfloor : optimalGroverIters N K ≤ 3 := by
      have hKne : K ≠ 0 := by omega
      simp only [optimalGroverIters, hKne, ↓reduceIte]
      have hlt4 : Real.pi / 4 * Real.sqrt ((N : ℝ) / K) < 4 := by
        have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
        nlinarith [Real.sqrt_nonneg ((N : ℝ) / K)]
      have hnat : ⌊Real.pi / 4 * Real.sqrt ((N : ℝ) / K)⌋₊ < 4 :=
        (Nat.floor_lt (by positivity)).mpr hlt4
      omega
    have harg_nonneg : 0 ≤ (2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1 := by positivity
    have harg_le : (2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1 ≤ 1 / 4 := by
      have hf3 : (optimalGroverIters N K : ℝ) ≤ 3 := by exact_mod_cast hfloor
      nlinarith
    have hsin_nonneg : 0 ≤ Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg_nonneg (by linarith [Real.pi_gt_three])
    have hsin_le : Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1) ≤ 1 / 4 :=
      (Real.sin_le harg_nonneg).trans harg_le
    nlinarith
  have hsplit : ∑ K ∈ range (N + 1),
      Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1) ^ 2 =
      (∑ K ∈ range K₀, Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1) ^ 2) +
      (∑ K ∈ Ico K₀ (N + 1), Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1) ^ 2) := by
    rw [← sum_range_add_sum_Ico _ hK₀_le]
  have hpart1 : ∑ K ∈ range K₀,
      Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1) ^ 2 ≤ (K₀ : ℝ) := by
    calc _ ≤ ∑ _K ∈ range K₀, (1 : ℝ) := sum_le_sum fun K _ ↦ Real.sin_sq_le_one _
      _ = (K₀ : ℝ) := by simp
  have hpart2 : ∑ K ∈ Ico K₀ (N + 1),
      Real.sin ((2 * (optimalGroverIters N K : ℝ) + 1) *
        Cslib.Quantum.searchAngle N 1) ^ 2 ≤ ((N + 1 - K₀ : ℕ) : ℝ) * (1 / 16) := by
    calc _ ≤ ∑ _K ∈ Ico K₀ (N + 1), (1 / 16 : ℝ) := sum_le_sum hterm_large
      _ = ((N + 1 - K₀ : ℕ) : ℝ) * (1 / 16) := by simp [Nat.card_Ico]
  have hsub : ((N + 1 - K₀ : ℕ) : ℝ) = (N : ℝ) + 1 - (K₀ : ℝ) := by
    have hcast : ((N + 1 - K₀ : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) - (K₀ : ℝ) := Nat.cast_sub hK₀_le
    rw [hcast, Nat.cast_add, Nat.cast_one]
  have hK₀_bound : (16 : ℝ) * (K₀ : ℝ) ≤ (N : ℝ) + 16 := by
    have hnat : 16 * K₀ ≤ N + 16 := by omega
    exact_mod_cast hnat
  have hN_real : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [uniformSolutionGuessProb, hsplit, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
  rw [hsub] at hpart2
  linarith

end AmpAmp

/-! ### Quantum Post-Preparation Impossibility Bounds -/

section Impossibility

variable {α β ι κ : Type*}

/-- Lifting a unitary `U` on the first register `α` to `U ⊗ I` on `α × β`. -/
noncomputable def actOnFst [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun ψ := WithLp.toLp 2 fun (a, b) ↦ (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', b))).ofLp a
  invFun ψ := WithLp.toLp 2 fun (a, b) ↦ (U.symm (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', b))).ofLp a
  left_inv ψ := by
    ext ⟨a, b⟩
    change (U.symm (WithLp.toLp 2 fun a' ↦
      (U (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', b))).ofLp a')).ofLp a = ψ.ofLp (a, b)
    have h : (WithLp.toLp 2 fun a' ↦
        (U (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', b))).ofLp a') =
        U (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', b)) := rfl
    rw [h, U.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, b⟩
    change (U (WithLp.toLp 2 fun a' ↦
      (U.symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', b))).ofLp a')).ofLp a = ψ.ofLp (a, b)
    have h : (WithLp.toLp 2 fun a' ↦
        (U.symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', b))).ofLp a') =
        U.symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', b)) := rfl
    rw [h, U.apply_symm_apply]
  map_add' ψ φ := by
    ext ⟨a, b⟩
    change (U ((WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', b)) +
      (WithLp.toLp 2 fun a' ↦ φ.ofLp (a', b)))).ofLp a = _
    simp
  map_smul' c ψ := by
    ext ⟨a, b⟩
    change (U (c • (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', b)))).ofLp a = _
    simp
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (a, b) ↦
        (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', b))).ofLp a : EuclideanSpace ℂ (α × β))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun b _ ↦ ?_
      have hslice := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', b)))
      simpa only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using hslice
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Any unitary `U ⊗ I` acting only on the first register preserves the measurement probability of
any predicate depending only on the second register. -/
theorem measureProb_actOnFst_snd_invariant [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ (α × β)) (flag : β → Bool) :
    Cslib.Quantum.measureProb (actOnFst U ψ) (univ.filter fun p ↦ flag p.2 = true) =
      Cslib.Quantum.measureProb ψ (univ.filter fun p ↦ flag p.2 = true) := by
  simp only [Cslib.Quantum.measureProb, sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hb : flag b = true
  · simp only [hb, ↓reduceIte]
    have hslice := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', b)))
    simpa only [EuclideanSpace.norm_sq_eq, actOnFst, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply] using hslice
  · simp [hb]

/-- **Zero amplification for decoupled Grover iterates**: if a diffusion unitary `D` preserves the
measurement probability of the marked set `S = {y | marked y = true}` (for instance, `D = D_J ⊗ I`
acting only on an index register while leaving the flag register untouched), then iterating
`D ∘ phaseFlip marked` any number `k` of times leaves the probability of measuring `S` strictly
unchanged. -/
theorem measureProb_decoupled_grover_invariant [Fintype ι]
    (marked : ι → Bool) (D : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (hD : ∀ φ : EuclideanSpace ℂ ι,
      Cslib.Quantum.measureProb (D φ) (univ.filter fun y ↦ marked y = true) =
        Cslib.Quantum.measureProb φ (univ.filter fun y ↦ marked y = true))
    (ψ : EuclideanSpace ℂ ι) (k : ℕ) :
    Cslib.Quantum.measureProb (((phaseFlip marked).trans D)^[k] ψ)
        (univ.filter fun y ↦ marked y = true) =
      Cslib.Quantum.measureProb ψ (univ.filter fun y ↦ marked y = true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', LinearIsometryEquiv.trans_apply, hD]
    have hphase : ∀ φ : EuclideanSpace ℂ ι,
        Cslib.Quantum.measureProb (phaseFlip marked φ) (univ.filter fun y ↦ marked y = true) =
          Cslib.Quantum.measureProb φ (univ.filter fun y ↦ marked y = true) := by
      intro φ
      rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [phaseFlip_apply, norm_mul]
      cases marked y <;> simp
    rw [hphase, ih]

/-- Coordinate projection of `φ : EuclideanSpace ℂ κ` onto a finite subset `S : Finset κ`. -/
private def projSet [DecidableEq κ] (S : Finset κ) (φ : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun y ↦ if y ∈ S then φ.ofLp y else 0

private theorem norm_sq_projSet [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (φ : EuclideanSpace ℂ κ) :
    ‖projSet S φ‖ ^ 2 = Cslib.Quantum.measureProb φ S := by
  rw [EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb]
  have h : ∑ y : κ, ‖(projSet S φ).ofLp y‖ ^ 2 = ∑ y : κ, if y ∈ S then ‖φ.ofLp y‖ ^ 2 else 0 := by
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ S <;> simp [projSet, hy]
  rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter]

private theorem norm_projSet_le [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (φ : EuclideanSpace ℂ κ) :
    ‖projSet S φ‖ ≤ ‖φ‖ := by
  have hsq : ‖projSet S φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [norm_sq_projSet, ← Cslib.Quantum.measureProb_univ]
    exact Cslib.Quantum.measureProb_le_measureProb_univ φ S
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem projSet_sub [DecidableEq κ] (S : Finset κ) (φ₁ φ₂ : EuclideanSpace ℂ κ) :
    projSet S (φ₁ - φ₂) = projSet S φ₁ - projSet S φ₂ := by
  ext y
  by_cases hy : y ∈ S <;> simp [projSet, hy]

/-- **One-sided post-preparation impossibility bound**: if a linear isometry `V` and accepting
measurement set `S` accept `ψ₀` with probability `0`, then they accept `ψ₁` with probability at
most `‖ψ₁ - ψ₀‖²`. -/
theorem measureProb_le_norm_sq_sub_of_zero [Fintype ι] [Fintype κ]
    (V : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    {ψ₀ ψ₁ : EuclideanSpace ℂ ι} {S : Finset κ}
    (hzero : Cslib.Quantum.measureProb (V ψ₀) S = 0) :
    Cslib.Quantum.measureProb (V ψ₁) S ≤ ‖ψ₁ - ψ₀‖ ^ 2 := by
  classical
  have hp0 : projSet S (V ψ₀) = 0 := by
    have hsq : ‖projSet S (V ψ₀)‖ ^ 2 = 0 := by rw [norm_sq_projSet, hzero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hpeq : projSet S (V ψ₁) = projSet S (V (ψ₁ - ψ₀)) := by
    rw [map_sub, projSet_sub, hp0, sub_zero]
  rw [← norm_sq_projSet, hpeq]
  have hle : ‖projSet S (V (ψ₁ - ψ₀))‖ ≤ ‖ψ₁ - ψ₀‖ :=
    (norm_projSet_le S (V (ψ₁ - ψ₀))).trans_eq (V.norm_map (ψ₁ - ψ₀))
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Two-sided post-preparation impossibility bound**: for any two unit states `ψ₀, ψ₁`, any
linear isometry `V`, and any accepting measurement set `S`, the acceptance probabilities differ by
at most `2 ‖ψ₁ - ψ₀‖`. -/
theorem abs_measureProb_sub_le_two_mul_norm_sub [Fintype ι] [Fintype κ]
    (V : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    {ψ₀ ψ₁ : EuclideanSpace ℂ ι} (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) (S : Finset κ) :
    |Cslib.Quantum.measureProb (V ψ₁) S - Cslib.Quantum.measureProb (V ψ₀) S| ≤
      2 * ‖ψ₁ - ψ₀‖ := by
  classical
  have hbound : ∀ (a b : EuclideanSpace ℂ ι), ‖a‖ = 1 → ‖b‖ = 1 →
      Cslib.Quantum.measureProb (V a) S - Cslib.Quantum.measureProb (V b) S ≤ 2 * ‖a - b‖ := by
    intro a b ha hb
    rw [← norm_sq_projSet, ← norm_sq_projSet]
    have h1 : ‖projSet S (V a)‖ - ‖projSet S (V b)‖ ≤ ‖a - b‖ := by
      calc ‖projSet S (V a)‖ - ‖projSet S (V b)‖
          ≤ ‖projSet S (V a) - projSet S (V b)‖ := norm_sub_norm_le _ _
        _ = ‖projSet S (V (a - b))‖ := by rw [← projSet_sub, ← map_sub]
        _ ≤ ‖V (a - b)‖ := norm_projSet_le S _
        _ = ‖a - b‖ := V.norm_map _
    have h2 : ‖projSet S (V a)‖ + ‖projSet S (V b)‖ ≤ 2 := by
      have ha' : ‖projSet S (V a)‖ ≤ 1 := (norm_projSet_le S _).trans_eq ((V.norm_map a).trans ha)
      have hb' : ‖projSet S (V b)‖ ≤ 1 := (norm_projSet_le S _).trans_eq ((V.norm_map b).trans hb)
      linarith
    calc ‖projSet S (V a)‖ ^ 2 - ‖projSet S (V b)‖ ^ 2
        = (‖projSet S (V a)‖ + ‖projSet S (V b)‖) * (‖projSet S (V a)‖ - ‖projSet S (V b)‖) := by
          ring
      _ ≤ (‖projSet S (V a)‖ + ‖projSet S (V b)‖) * ‖a - b‖ := by
          have : 0 ≤ ‖projSet S (V a)‖ + ‖projSet S (V b)‖ := by positivity
          gcongr
      _ ≤ 2 * ‖a - b‖ := by gcongr
  rw [abs_le]
  refine ⟨?_, hbound ψ₁ ψ₀ h₁ h₀⟩
  have := hbound ψ₀ ψ₁ h₀ h₁
  rw [norm_sub_rev] at this
  linarith

/-- `c`-fold tensor power `ψ^{⊗ c}` on `Fin c → ι`. -/
noncomputable def tensorPow (ψ : EuclideanSpace ℂ ι) (c : ℕ) : EuclideanSpace ℂ (Fin c → ι) :=
  WithLp.toLp 2 fun x ↦ ∏ k : Fin c, ψ.ofLp (x k)

/-- The `c`-fold tensor power of a unit state is a unit state. -/
theorem norm_tensorPow [Fintype ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (c : ℕ) :
    ‖tensorPow ψ c‖ = 1 := by
  have hsq : ‖tensorPow ψ c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hprod : ∑ x : Fin c → ι, ‖(tensorPow ψ c).ofLp x‖ ^ 2 =
        ∑ x : Fin c → ι, ∏ k : Fin c, ‖ψ.ofLp (x k)‖ ^ 2 := by
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [tensorPow, PiLp.toLp_apply, norm_prod, Finset.prod_pow]
    rw [hprod, ← Fintype.prod_sum (fun (_ : Fin c) (y : ι) ↦ ‖ψ.ofLp y‖ ^ 2)]
    have h1 : ∑ y : ι, ‖ψ.ofLp y‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    simp [h1]
  nlinarith [norm_nonneg (tensorPow ψ c)]

private def finSuccFunEquiv (c : ℕ) : (Fin (c + 1) → ι) ≃ ι × (Fin c → ι) where
  toFun x := (x 0, fun k ↦ x k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext
    · simp
    · simp

/-- Subadditivity of Hilbert-space distance under `c`-fold tensor powers of unit states:
`‖ψ₁^{⊗ c} - ψ₀^{⊗ c}‖ ≤ c ‖ψ₁ - ψ₀‖`. -/
theorem norm_tensorPow_sub_le [Fintype ι] {ψ₀ ψ₁ : EuclideanSpace ℂ ι}
    (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) (c : ℕ) :
    ‖tensorPow ψ₁ c - tensorPow ψ₀ c‖ ≤ (c : ℝ) * ‖ψ₁ - ψ₀‖ := by
  induction c with
  | zero =>
    have hzero : tensorPow ψ₁ 0 - tensorPow ψ₀ 0 = 0 := by
      ext x
      simp [tensorPow]
    simp [hzero]
  | succ c ih =>
    let mid : EuclideanSpace ℂ (Fin (c + 1) → ι) :=
      WithLp.toLp 2 fun x ↦ ψ₁.ofLp (x 0) * (tensorPow ψ₀ c).ofLp (fun k ↦ x k.succ)
    have hsplit : ∀ (a b : EuclideanSpace ℂ ι) (φ₁ φ₂ : EuclideanSpace ℂ (Fin c → ι)),
        ‖(WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
            a.ofLp (x 0) * φ₁.ofLp (fun k ↦ x k.succ) : EuclideanSpace ℂ (Fin (c + 1) → ι)) -
          (WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
            b.ofLp (x 0) * φ₂.ofLp (fun k ↦ x k.succ))‖ =
          ‖(WithLp.toLp 2 fun p : ι × (Fin c → ι) ↦
            a.ofLp p.1 * φ₁.ofLp p.2 - b.ofLp p.1 * φ₂.ofLp p.2 :
              EuclideanSpace ℂ (ι × (Fin c → ι)))‖ := by
      intro a b φ₁ φ₂
      have hsq : ‖(WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
            a.ofLp (x 0) * φ₁.ofLp (fun k ↦ x k.succ) : EuclideanSpace ℂ (Fin (c + 1) → ι)) -
          (WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
            b.ofLp (x 0) * φ₂.ofLp (fun k ↦ x k.succ))‖ ^ 2 =
          ‖(WithLp.toLp 2 fun p : ι × (Fin c → ι) ↦
            a.ofLp p.1 * φ₁.ofLp p.2 - b.ofLp p.1 * φ₂.ofLp p.2 :
              EuclideanSpace ℂ (ι × (Fin c → ι)))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv (finSuccFunEquiv c) _ _ fun x ↦ by simp [finSuccFunEquiv]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hprod_norm : ∀ (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ (Fin c → ι)),
        ‖(WithLp.toLp 2 fun p : ι × (Fin c → ι) ↦ u.ofLp p.1 * v.ofLp p.2 :
            EuclideanSpace ℂ (ι × (Fin c → ι)))‖ = ‖u‖ * ‖v‖ := by
      intro u v
      have hsq : ‖(WithLp.toLp 2 fun p : ι × (Fin c → ι) ↦ u.ofLp p.1 * v.ofLp p.2 :
            EuclideanSpace ℂ (ι × (Fin c → ι)))‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_mul_sum]
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun y _ ↦ ?_
        simp [mul_pow]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have htp : ∀ (ψ : EuclideanSpace ℂ ι),
        tensorPow ψ (c + 1) =
          WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
            ψ.ofLp (x 0) * (tensorPow ψ c).ofLp (fun k ↦ x k.succ) := by
      intro ψ
      ext x
      simp [tensorPow, Fin.prod_univ_succ]
    have hterm1 : ‖tensorPow ψ₁ (c + 1) - mid‖ = ‖ψ₁‖ * ‖tensorPow ψ₁ c - tensorPow ψ₀ c‖ := by
      rw [htp ψ₁]
      change ‖(WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
          ψ₁.ofLp (x 0) * (tensorPow ψ₁ c).ofLp (fun k ↦ x k.succ)) -
        (WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
          ψ₁.ofLp (x 0) * (tensorPow ψ₀ c).ofLp (fun k ↦ x k.succ))‖ = _
      rw [hsplit ψ₁ ψ₁ (tensorPow ψ₁ c) (tensorPow ψ₀ c)]
      have hfac : (WithLp.toLp 2 fun p : ι × (Fin c → ι) ↦
            ψ₁.ofLp p.1 * (tensorPow ψ₁ c).ofLp p.2 - ψ₁.ofLp p.1 * (tensorPow ψ₀ c).ofLp p.2 :
              EuclideanSpace ℂ (ι × (Fin c → ι))) =
          WithLp.toLp 2 fun p ↦ ψ₁.ofLp p.1 * (tensorPow ψ₁ c - tensorPow ψ₀ c).ofLp p.2 := by
        ext p; simp [mul_sub]
      rw [hfac, hprod_norm]
    have hterm2 : ‖mid - tensorPow ψ₀ (c + 1)‖ = ‖ψ₁ - ψ₀‖ * ‖tensorPow ψ₀ c‖ := by
      rw [htp ψ₀]
      change ‖(WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
          ψ₁.ofLp (x 0) * (tensorPow ψ₀ c).ofLp (fun k ↦ x k.succ)) -
        (WithLp.toLp 2 fun x : Fin (c + 1) → ι ↦
          ψ₀.ofLp (x 0) * (tensorPow ψ₀ c).ofLp (fun k ↦ x k.succ))‖ = _
      rw [hsplit ψ₁ ψ₀ (tensorPow ψ₀ c) (tensorPow ψ₀ c)]
      have hfac : (WithLp.toLp 2 fun p : ι × (Fin c → ι) ↦
            ψ₁.ofLp p.1 * (tensorPow ψ₀ c).ofLp p.2 - ψ₀.ofLp p.1 * (tensorPow ψ₀ c).ofLp p.2 :
              EuclideanSpace ℂ (ι × (Fin c → ι))) =
          WithLp.toLp 2 fun p ↦ (ψ₁ - ψ₀).ofLp p.1 * (tensorPow ψ₀ c).ofLp p.2 := by
        ext p; simp [sub_mul]
      rw [hfac, hprod_norm]
    calc ‖tensorPow ψ₁ (c + 1) - tensorPow ψ₀ (c + 1)‖
        ≤ ‖tensorPow ψ₁ (c + 1) - mid‖ + ‖mid - tensorPow ψ₀ (c + 1)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖ψ₁‖ * ‖tensorPow ψ₁ c - tensorPow ψ₀ c‖ + ‖ψ₁ - ψ₀‖ * ‖tensorPow ψ₀ c‖ := by
          rw [hterm1, hterm2]
      _ = ‖tensorPow ψ₁ c - tensorPow ψ₀ c‖ + ‖ψ₁ - ψ₀‖ := by
          rw [h₁, one_mul, norm_tensorPow h₀ c, mul_one]
      _ ≤ (c : ℝ) * ‖ψ₁ - ψ₀‖ + ‖ψ₁ - ψ₀‖ := by linarith
      _ = ((c + 1 : ℕ) : ℝ) * ‖ψ₁ - ψ₀‖ := by push_cast; ring

/-- **Two-sided `c`-copy post-preparation impossibility bound**: any linear isometry `V` and
measurement `S` acting on `c` copies `ψ^{⊗ c}` distinguishes two unit states `ψ₀, ψ₁` with
probability gap at most `2 c ‖ψ₁ - ψ₀‖`. -/
theorem abs_measureProb_tensorPow_sub_le [Fintype ι] [Fintype κ] {c : ℕ}
    (V : EuclideanSpace ℂ (Fin c → ι) →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    {ψ₀ ψ₁ : EuclideanSpace ℂ ι} (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) (S : Finset κ) :
    |Cslib.Quantum.measureProb (V (tensorPow ψ₁ c)) S -
        Cslib.Quantum.measureProb (V (tensorPow ψ₀ c)) S| ≤
      2 * (c : ℝ) * ‖ψ₁ - ψ₀‖ := by
  have h1 := abs_measureProb_sub_le_two_mul_norm_sub V (norm_tensorPow h₀ c) (norm_tensorPow h₁ c) S
  have h2 := norm_tensorPow_sub_le h₀ h₁ c
  linarith

end Impossibility

end Papers.arxiv_2302_02848

end
