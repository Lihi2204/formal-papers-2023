module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14229.Proximity

import PaperLib.Combinatorics.BooleanFunction.LinearForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bounded Ball Covering for Biased Mod-$p$ Linear Forms

Formalization of the structural covering result for biased mod-$p$ linear forms on dense subsets
of the Boolean hypercube from Section 2.3 of Thomas Karam's preprint `arXiv:2309.14229v1`.

For any prime `p` and parameters `δ > 0`, `α > 0`, there exist positive integers `B` and `r`
depending only on `p`, `δ`, and `α` (independent of the ambient dimension) such that for every
subset `A ⊆ {0, 1}^ι` of density at least `δ`, the collection of mod-`p` linear forms `φ` whose
distribution on `A` has total variation distance at least `α` from the uniform distribution on
`ZMod p` is covered by at most `B` support-distance balls of radius `r`.

## Main declarations

- `biasedLinearForms`, `biasedLinearForms_def`,
  `mem_biasedLinearForms_iff`, `coe_biasedLinearForms`.
- `exists_supportBall_cover_biased_linearForms`,
  `exists_supportBallFinset_cover_biasedLinearForms`,
  `exists_supportBall_cover_biased_linearForms_fin`.
- `biasedLinearForms_fin_three_zmod_three_witness`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Section 2.3):
  - Proposition on bounded ball covering of biased mod-`p` linear forms:
    `biasedLinearForms`, `exists_supportBall_cover_biased_linearForms`,
    `exists_supportBallFinset_cover_biasedLinearForms`,
    `exists_supportBall_cover_biased_linearForms_fin`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2309_14229

open BooleanCube
/-! ### 1. Biased Mod-$p$ Linear Forms -/

section BiasedLinearForms

variable {ι : Type*}

/-- The finite set of mod-`p` linear forms `φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p` whose
distribution on a nonempty cube subset `A : Finset (ι → Bool)` has total variation distance at
least `α` from the uniform distribution on `ZMod p`. -/
noncomputable def biasedLinearForms [Fintype ι] (p : ℕ) [NeZero p]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (α : ℝ) :
    Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p) := by
  classical
  exact ((Finset.univ : Finset (ι → ZMod p)).filter
    fun c ↦ α ≤ subsetTVUniform A hA (fun x ↦ (linearFormEquivPi p).symm c (cubeVec p x))).image
      (linearFormEquivPi p).symm

/-- Definitional unfolding of `biasedLinearForms`. -/
lemma biasedLinearForms_def [Fintype ι] (p : ℕ) [NeZero p]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (α : ℝ) :
    biasedLinearForms p A hA α = by
      classical
      exact ((Finset.univ : Finset (ι → ZMod p)).filter
        fun c ↦ α ≤ subsetTVUniform A hA
          (fun x ↦ (linearFormEquivPi p).symm c (cubeVec p x))).image
          (linearFormEquivPi p).symm := rfl

/-- Membership characterization for `biasedLinearForms`. -/
@[simp, grind =]
lemma mem_biasedLinearForms_iff [Fintype ι] (p : ℕ) [NeZero p]
    {A : Finset (ι → Bool)} {hA : A.Nonempty} {α : ℝ}
    {φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p} :
    φ ∈ biasedLinearForms p A hA α ↔
      α ≤ subsetTVUniform A hA (fun x ↦ φ (cubeVec p x)) := by
  classical
  rw [biasedLinearForms_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hφ
    refine ⟨linearFormEquivPi p φ, ?_, (linearFormEquivPi p).symm_apply_apply φ⟩
    simpa only [(linearFormEquivPi p).symm_apply_apply φ] using hφ

/-- Coercion of `biasedLinearForms` to `Set`. -/
@[simp]
lemma coe_biasedLinearForms [Fintype ι] (p : ℕ) [NeZero p]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (α : ℝ) :
    (biasedLinearForms p A hA α : Set ((ι → ZMod p) →ₗ[ZMod p] ZMod p)) =
      {φ | α ≤ subsetTVUniform A hA (fun x ↦ φ (cubeVec p x))} := by
  ext φ; simp

end BiasedLinearForms

/-! ### 2. Negentropy Bounds for Biased and Separated Tuples -/

section NegentropyBounds

private lemma pmfNegentropyReal_subsetPushPMF_eq {ι D : Type*} [Countable ι] [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) :
    InformationTheory.pmfNegentropyReal (subsetPushPMF A hA F) =
      InformationTheory.negentropyRVReal F (subsetUniformMeasure A hA) := by
  rw [InformationTheory.negentropyRVReal_def, ← subsetPushPMF_toMeasure_eq_map A hA F,
    InformationTheory.negentropyReal_toMeasure]

private lemma sq_div_two_le_negentropyRVReal_of_le_subsetTVUniform {ι : Type*} [Countable ι]
    {p : ℕ} [Fact p.Prime] {A : Finset (ι → Bool)} {hA : A.Nonempty} {α : ℝ} (hα : 0 < α)
    {φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p}
    (hφ : α ≤ subsetTVUniform A hA (fun x ↦ φ (cubeVec p x))) :
    α ^ 2 / 2 ≤
      InformationTheory.negentropyRVReal (fun x ↦ φ (cubeVec p x))
        (subsetUniformMeasure A hA) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [subsetTVUniform_def] at hφ
  have hsq : α ^ 2 ≤
      (pmfTV (subsetPushPMF A hA (fun x ↦ φ (cubeVec p x)))
        (PMF.uniformFintype (ZMod p))) ^ 2 :=
    pow_le_pow_left₀ hα.le hφ 2
  have hpinsker := pmfTV_uniformFintype_sq_le_two_mul_pmfNegentropyReal
    (subsetPushPMF A hA (fun x ↦ φ (cubeVec p x)))
  rw [pmfNegentropyReal_subsetPushPMF_eq] at hpinsker
  linarith

private lemma subsetNegentropyRVReal_singleton_zmod {ι : Type*} [Finite ι] {p L : ℕ}
    [Fact p.Prime] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (φ : Fin L → (ι → ZMod p) →ₗ[ZMod p] ZMod p) (j : Fin L) :
    InformationTheory.subsetNegentropyRVReal (fun k x ↦ φ k (cubeVec p x))
        (subsetUniformMeasure A hA) {j} =
      InformationTheory.negentropyRVReal (fun x ↦ φ j (cubeVec p x))
        (subsetUniformMeasure A hA) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : (∀ i : ({j} : Finset (Fin L)), ZMod p) ≃ᵐ ZMod p :=
    { toEquiv :=
        { toFun := fun f ↦ f ⟨j, Finset.mem_singleton_self j⟩
          invFun := fun b _ ↦ b
          left_inv := fun f ↦ by ext ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  rw [InformationTheory.subsetNegentropyRVReal_eq_negentropyRVReal]
  have hae : AEMeasurable (fun x (i : ({j} : Finset (Fin L))) ↦ φ i.1 (cubeVec p x))
      (subsetUniformMeasure A hA) := (Measurable.of_discrete).aemeasurable
  rw [← InformationTheory.negentropyRVReal_comp_equiv e hae]; rfl

private lemma mul_le_negentropyRVReal_tuple_of_biased {ι : Type*} [Finite ι] {p L : ℕ}
    [Fact p.Prime] {A : Finset (ι → Bool)} {hA : A.Nonempty} {α : ℝ} (hα : 0 < α)
    (φ : Fin L → (ι → ZMod p) →ₗ[ZMod p] ZMod p)
    (hbiased : ∀ j : Fin L, α ≤ subsetTVUniform A hA (fun x ↦ φ j (cubeVec p x))) :
    (L : ℝ) * (α ^ 2 / 2) ≤
      InformationTheory.negentropyRVReal (fun x j ↦ φ j (cubeVec p x))
        (subsetUniformMeasure A hA) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let P := subsetUniformMeasure A hA
  let U : Fin L → (ι → Bool) → ZMod p := fun j x ↦ φ j (cubeVec p x)
  have hU : ∀ j : Fin L, AEMeasurable (U j) P := fun _ ↦ (Measurable.of_discrete).aemeasurable
  have hsuper := InformationTheory.sum_subsetNegentropyRVReal_le_biUnion hU
    (Finset.univ : Finset (Fin L)) (fun j : Fin L ↦ {j})
    (fun _ _ _ _ hij ↦ Finset.disjoint_singleton.mpr hij)
  have hbi : (Finset.univ : Finset (Fin L)).biUnion (fun j ↦ ({j} : Finset (Fin L))) =
      Finset.univ := by ext j; simp
  rw [hbi, InformationTheory.subsetNegentropyRVReal_univ hU] at hsuper
  calc
    (L : ℝ) * (α ^ 2 / 2) = ∑ _j : Fin L, (α ^ 2 / 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j : Fin L, InformationTheory.negentropyRVReal (U j) P :=
      Finset.sum_le_sum fun j _ ↦
        sq_div_two_le_negentropyRVReal_of_le_subsetTVUniform hα (hbiased j)
    _ = ∑ j : Fin L, InformationTheory.subsetNegentropyRVReal U P {j} :=
      Finset.sum_congr rfl fun j _ ↦ (subsetNegentropyRVReal_singleton_zmod A hA φ j).symm
    _ ≤ InformationTheory.negentropyRVReal (fun x j ↦ U j x) P := hsuper

private lemma negentropyRVReal_tuple_le_of_separated {ι : Type*} [Fintype ι] {p L r : ℕ}
    [Fact p.Prime] {A : Finset (ι → Bool)} (hA : A.Nonempty) {δ ε : ℝ} (hδ : 0 < δ)
    (hδA : δ ≤ subsetDensity A) (hε : 0 < ε)
    (φ : Fin L → (ι → ZMod p) →ₗ[ZMod p] ZMod p)
    (hsep : ∀ a : Fin L → ZMod p, a ≠ 0 → r ≤ #(linearFormSupport (∑ j, a j • φ j)))
    (hr : (1 - (p : ℝ)⁻¹ ^ 2) ^ r ≤ (p : ℝ)⁻¹ ^ L * ε) :
    InformationTheory.negentropyRVReal (fun x j ↦ φ j (cubeVec p x))
        (subsetUniformMeasure A hA) ≤ ε + Real.log δ⁻¹ := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  let Φ : (ι → Bool) → (Fin L → ZMod p) := fun x j ↦ φ j (cubeVec p x)
  rw [← pmfNegentropyReal_subsetPushPMF_eq A hA Φ,
    InformationTheory.pmfNegentropyReal_def, InformationTheory.pmfShannonEntropyReal_def]
  have hcard : Fintype.card (Fin L → ZMod p) = p ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hcard, Nat.cast_pow, Real.log_pow]
  let pA : (Fin L → ZMod p) → ℝ := fun u ↦ ((subsetPushPMF A hA Φ) u).toReal
  have hterm_ge : ∀ u : Fin L → ZMod p,
      pA u * ((L : ℝ) * Real.log (p : ℝ) - ε - Real.log δ⁻¹) ≤ Real.negMulLog (pA u) := by
    intro u
    have hpA_nn : 0 ≤ pA u := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hpA_nn with hpA0 | hpA_pos
    · simp [← hpA0]
    · let q : ℝ := cubeProb (fun x ↦ Φ x = u)
      have hpA_le_q : pA u ≤ δ⁻¹ * q := by
        rw [show pA u = subsetProb A hA (fun x ↦ Φ x = u) from subsetPushPMF_toReal_apply A hA Φ u,
          subsetProb_eq_cubeProb_div_subsetDensity, div_eq_inv_mul]
        have hmono : cubeProb (fun x ↦ x ∈ A ∧ Φ x = u) ≤ q := cubeProb_mono fun _ hx ↦ hx.2
        have hinv : (subsetDensity A)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hδA
        exact mul_le_mul hinv hmono (cubeProb_nonneg _) (inv_nonneg.mpr hδ.le)
      have hq_eq : q = cubeProb (fun x ↦ ∀ j : Fin L, φ j (cubeVec p x) = u j) :=
        cubeProb_congr fun _ ↦ funext_iff
      have hq_abs := cubeProb_linearForms_sub_inv_pow_le φ hsep u
      rw [← hq_eq] at hq_abs
      have hq_le : q ≤ (p : ℝ)⁻¹ ^ L * (1 + ε) := by
        linarith [(abs_le.mp hq_abs).2]
      have hpA_le_rhs : pA u ≤ δ⁻¹ * ((p : ℝ)⁻¹ ^ L * (1 + ε)) :=
        hpA_le_q.trans (mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr hδ.le))
      have hlog_le : Real.log (pA u) ≤ Real.log δ⁻¹ - (L : ℝ) * Real.log (p : ℝ) + ε := by
        have h1 : Real.log (pA u) ≤ Real.log (δ⁻¹ * ((p : ℝ)⁻¹ ^ L * (1 + ε))) :=
          Real.log_le_log hpA_pos hpA_le_rhs
        have h2 : Real.log (δ⁻¹ * ((p : ℝ)⁻¹ ^ L * (1 + ε))) =
            Real.log δ⁻¹ + (-(L : ℝ) * Real.log (p : ℝ) + Real.log (1 + ε)) := by
          rw [Real.log_mul (inv_ne_zero hδ.ne') (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv (p : ℝ)]
          ring
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε)]
      have hmul := mul_le_mul_of_nonneg_left hlog_le hpA_pos.le
      rw [Real.negMulLog]; linarith
  have hsum_ge : (L : ℝ) * Real.log (p : ℝ) - ε - Real.log δ⁻¹ ≤
      ∑ u : Fin L → ZMod p, Real.negMulLog (pA u) := by
    calc
      (L : ℝ) * Real.log (p : ℝ) - ε - Real.log δ⁻¹
          = (∑ u : Fin L → ZMod p, pA u) * ((L : ℝ) * Real.log (p : ℝ) - ε - Real.log δ⁻¹) := by
            rw [PMF.sum_toReal_eq_one, one_mul]
      _ = ∑ u : Fin L → ZMod p, pA u * ((L : ℝ) * Real.log (p : ℝ) - ε - Real.log δ⁻¹) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ u : Fin L → ZMod p, Real.negMulLog (pA u) :=
            Finset.sum_le_sum fun u _ ↦ hterm_ge u
  linarith

private lemma not_exists_separated_biased_tuple (p : ℕ) [Fact p.Prime] {δ α : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) :
    let c : ℝ := α ^ 2 / 2
    let L₀ : ℕ := Nat.floor (2 * Real.log δ⁻¹ / c) + 1
    ∃ r ≥ 1, ∀ {ι : Type*} [Fintype ι] (A : Finset (ι → Bool)) (hδA : δ ≤ subsetDensity A),
      let hA : A.Nonempty := subsetDensity_pos_iff.mp (hδ.trans_le hδA)
      ¬ ∃ φ : Fin L₀ → (ι → ZMod p) →ₗ[ZMod p] ZMod p,
          (∀ j : Fin L₀, α ≤ subsetTVUniform A hA (fun x ↦ φ j (cubeVec p x))) ∧
          (∀ a : Fin L₀ → ZMod p, a ≠ 0 → r ≤ #(linearFormSupport (∑ j, a j • φ j))) := by
  dsimp only
  set c : ℝ := α ^ 2 / 2
  set L₀ : ℕ := Nat.floor (2 * Real.log δ⁻¹ / c) + 1
  have hp_prime : p.Prime := Fact.out
  have hc_pos : 0 < c := by positivity
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
  have hbase_nn : 0 ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by nlinarith
  have hbase_lt : 1 - (p : ℝ)⁻¹ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hinv_pos]
  let ε : ℝ := c * (L₀ : ℝ) / 2
  have hε_pos : 0 < ε := by positivity
  have htend : Filter.Tendsto (fun r : ℕ ↦ (1 - (p : ℝ)⁻¹ ^ 2) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by positivity : 0 < (p : ℝ)⁻¹ ^ L₀ * ε)))
  refine ⟨max r₀ 1, le_max_right r₀ 1, fun A hδA ↦ ?_⟩
  rintro ⟨φ, hbiased, hsep⟩
  let hA : A.Nonempty := subsetDensity_pos_iff.mp (hδ.trans_le hδA)
  have hlower := mul_le_negentropyRVReal_tuple_of_biased hα φ hbiased
  have hupper := negentropyRVReal_tuple_le_of_separated hA hδ hδA hε_pos φ hsep
    (hr₀ (max r₀ 1) (le_max_left r₀ 1)).le
  have hL₀_gt : 2 * Real.log δ⁻¹ / c < (L₀ : ℝ) := by
    simpa [L₀] using Nat.lt_floor_add_one (2 * Real.log δ⁻¹ / c)
  have hlog_lt : Real.log δ⁻¹ < ε := by
    have hmul : 2 * Real.log δ⁻¹ < c * (L₀ : ℝ) := (div_lt_iff₀' hc_pos).mp hL₀_gt
    dsimp only [ε]; linarith
  have hle_half : ε ≤ Real.log δ⁻¹ := by dsimp only [ε, c] at hlower hupper ⊢; linarith
  linarith

end NegentropyBounds

/-! ### 3. Support-Ball Covering Theorems -/

section CoveringTheorems

private lemma exists_linearSpan_cover_of_not_separated_tuple {ι : Type*} [Fintype ι] {p L₀ r : ℕ}
    [Fact p.Prime] (A : Finset (ι → Bool)) (hA : A.Nonempty) (α : ℝ)
    (hno : ¬ ∃ φ : Fin L₀ → (ι → ZMod p) →ₗ[ZMod p] ZMod p,
      (∀ j : Fin L₀, α ≤ subsetTVUniform A hA (fun x ↦ φ j (cubeVec p x))) ∧
      (∀ a : Fin L₀ → ZMod p, a ≠ 0 → r ≤ #(linearFormSupport (∑ j, a j • φ j)))) :
    ∃ Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p),
      #Φ ≤ p ^ (L₀ - 1) ∧
        ∀ ψ₀ : (ι → ZMod p) →ₗ[ZMod p] ZMod p,
          α ≤ subsetTVUniform A hA (fun x ↦ ψ₀ (cubeVec p x)) →
            ∃ ψ ∈ Φ, supportDist ψ ψ₀ ≤ r := by
  classical
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let Good (t : ℕ) (φ : Fin t → (ι → ZMod p) →ₗ[ZMod p] ZMod p) : Prop :=
    (∀ j : Fin t, α ≤ subsetTVUniform A hA (fun x ↦ φ j (cubeVec p x))) ∧
    (∀ a : Fin t → ZMod p, a ≠ 0 → r ≤ #(linearFormSupport (∑ j, a j • φ j)))
  let S : Finset ℕ := (Finset.range (L₀ + 1)).filter fun t ↦
    ∃ φ : Fin t → (ι → ZMod p) →ₗ[ZMod p] ZMod p, Good t φ
  have h0_mem : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ L₀, Fin.elim0, fun j ↦ Fin.elim0 j,
      fun a ha ↦ absurd (Subsingleton.elim a 0) ha⟩
  let t : ℕ := S.max' ⟨0, h0_mem⟩
  have ht_mem : t ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have ht_le_L₀ : t ≤ L₀ :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
  have ht_ne_L₀ : t ≠ L₀ := by
    intro heq; rw [heq] at ht_mem; exact hno (Finset.mem_filter.mp ht_mem).2
  have ht_lt_L₀ : t < L₀ := lt_of_le_of_ne ht_le_L₀ ht_ne_L₀
  obtain ⟨φ, hφ_biased, hφ_sep⟩ := (Finset.mem_filter.mp ht_mem).2
  let Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p) :=
    Finset.univ.image fun a : Fin t → ZMod p ↦ ∑ j : Fin t, a j • φ j
  have hΦ_card : #Φ ≤ p ^ (L₀ - 1) := calc
    #Φ ≤ #(Finset.univ : Finset (Fin t → ZMod p)) := Finset.card_image_le
    _ = p ^ t := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    _ ≤ p ^ (L₀ - 1) := Nat.pow_le_pow_right hp_prime.pos (by omega)
  refine ⟨Φ, hΦ_card, fun ψ₀ hψ₀ ↦ ?_⟩
  by_contra! hfar
  let φ' : Fin (t + 1) → (ι → ZMod p) →ₗ[ZMod p] ZMod p := Fin.snoc φ ψ₀
  have hφ'_biased : ∀ j : Fin (t + 1), α ≤ subsetTVUniform A hA (fun x ↦ φ' j (cubeVec p x)) := by
    intro j; cases j using Fin.lastCases with
    | last => simpa [φ'] using hψ₀
    | cast k => simpa [φ'] using hφ_biased k
  have hφ'_sep : ∀ a : Fin (t + 1) → ZMod p, a ≠ 0 →
      r ≤ #(linearFormSupport (∑ j, a j • φ' j)) := by
    intro a ha
    let aInit : Fin t → ZMod p := Fin.init a
    let aLast : ZMod p := a (Fin.last t)
    have hsum_eq : (∑ j : Fin (t + 1), a j • φ' j) =
        (∑ j : Fin t, aInit j • φ j) + aLast • ψ₀ := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [φ', aInit, Fin.init]
      · simp [φ', aLast]
    rcases eq_or_ne aLast 0 with haLast0 | haLast_ne
    · have haInit_ne : aInit ≠ 0 := fun h0 ↦ ha <| by
        ext j; cases j using Fin.lastCases with
        | last => exact haLast0
        | cast k => exact congrFun h0 k
      rw [hsum_eq, haLast0, zero_smul, add_zero]; exact hφ_sep aInit haInit_ne
    · let b : Fin t → ZMod p := fun j ↦ -(aLast⁻¹ * aInit j)
      let ψ : (ι → ZMod p) →ₗ[ZMod p] ZMod p := ∑ j : Fin t, b j • φ j
      have hψ_mem : ψ ∈ Φ := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      have hcomb_eq : (∑ j : Fin (t + 1), a j • φ' j) = aLast • (ψ₀ - ψ) := by
        rw [hsum_eq, smul_sub, sub_eq_add_neg, add_comm (aLast • ψ₀)]
        congr 1
        simp only [ψ, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, ← neg_smul]
        dsimp only [b]
        rw [mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ haLast_ne, one_mul]
      rw [hcomb_eq, linearFormSupport_smul_of_ne_zero haLast_ne (ψ₀ - ψ),
        ← supportDist_def, supportDist_comm]
      exact (hfar ψ hψ_mem).le
  exact Nat.not_succ_le_self t (Finset.le_max' S (t + 1) <| by
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, φ', hφ'_biased, hφ'_sep⟩)

/-- **Bounded ball covering for biased mod-`p` linear forms**: for every prime `p` and
parameters `δ > 0`, `α > 0`, there exist positive integers `B ≥ 1` and `r ≥ 1` depending only on
`p`, `δ`, and `α` such that for every finite index type `ι` and every subset
`A : Finset (ι → Bool)` with `δ ≤ subsetDensity A`, there exists a set `Φ` of at most `B`
mod-`p` linear forms whose `supportBall`s of radius `r` cover every mod-`p` linear form `φ`
satisfying `α ≤ subsetTVUniform A _ (fun x ↦ φ (cubeVec p x))`. -/
theorem exists_supportBall_cover_biased_linearForms.{u} (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B ≥ 1, ∃ r ≥ 1,
      ∀ {ι : Type u} [Fintype ι] (A : Finset (ι → Bool)) (hδA : δ ≤ subsetDensity A),
        let hA : A.Nonempty := subsetDensity_pos_iff.mp (hδ.trans_le hδA)
        ∃ Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p),
          #Φ ≤ B ∧
            ∀ φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p,
              α ≤ subsetTVUniform A hA (fun x ↦ φ (cubeVec p x)) →
                φ ∈ ⋃ ψ ∈ Φ, supportBall ψ r := by
  have hp_prime : p.Prime := Fact.out
  let L₀ : ℕ := Nat.floor (2 * Real.log δ⁻¹ / (α ^ 2 / 2)) + 1
  obtain ⟨r, hr1, hr_no⟩ := not_exists_separated_biased_tuple p hδ hα
  refine ⟨p ^ (L₀ - 1), Nat.one_le_pow _ _ hp_prime.pos, r, hr1, fun {ι} _ A hδA ↦ ?_⟩
  dsimp only
  let hA : A.Nonempty := subsetDensity_pos_iff.mp (hδ.trans_le hδA)
  obtain ⟨Φ, hΦ_card, hΦ_cov⟩ := exists_linearSpan_cover_of_not_separated_tuple A hA α (hr_no A hδA)
  exact ⟨Φ, hΦ_card, fun φ hφ ↦ let ⟨ψ, hψ, hd⟩ := hΦ_cov φ hφ
    Set.mem_iUnion₂.mpr ⟨ψ, hψ, mem_supportBall_iff.mpr hd⟩⟩

/-- `Finset`-covering formulation of `exists_supportBall_cover_biased_linearForms`:
`biasedLinearForms p A hA α` is contained in `Φ.biUnion (fun ψ ↦ supportBallFinset ψ r)`. -/
theorem exists_supportBallFinset_cover_biasedLinearForms.{u} (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B ≥ 1, ∃ r ≥ 1,
      ∀ {ι : Type u} [Fintype ι] (A : Finset (ι → Bool)) (hδA : δ ≤ subsetDensity A),
        let hA : A.Nonempty := subsetDensity_pos_iff.mp (hδ.trans_le hδA)
        ∃ Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p),
          #Φ ≤ B ∧
            biasedLinearForms p A hA α ⊆
              by classical exact Φ.biUnion (fun ψ ↦ supportBallFinset ψ r) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨B, hB, r, hr, hcov⟩ := exists_supportBall_cover_biased_linearForms.{u} p hδ hα
  refine ⟨B, hB, r, hr, fun {ι} _ A hδA ↦ ?_⟩
  dsimp only
  let hA : A.Nonempty := subsetDensity_pos_iff.mp (hδ.trans_le hδA)
  obtain ⟨Φ, hΦ_card, hΦ_cov⟩ := hcov A hδA
  refine ⟨Φ, hΦ_card, fun φ hφ ↦ ?_⟩
  classical
  rw [mem_biasedLinearForms_iff] at hφ
  obtain ⟨ψ, hψ_mem, hball⟩ := Set.mem_iUnion₂.mp (hΦ_cov φ hφ)
  exact Finset.mem_biUnion.mpr ⟨ψ, hψ_mem, mem_supportBallFinset_iff.mpr
    (mem_supportBall_iff.mp hball)⟩

/-- Specialization of `exists_supportBall_cover_biased_linearForms` to `Fin n`
for all `n : ℕ`. -/
theorem exists_supportBall_cover_biased_linearForms_fin (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B ≥ 1, ∃ r ≥ 1,
      ∀ (n : ℕ) (A : Finset (Fin n → Bool)) (hδA : δ ≤ subsetDensity A),
        let hA : A.Nonempty := subsetDensity_pos_iff.mp (hδ.trans_le hδA)
        ∃ Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
          #Φ ≤ B ∧
            {φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p |
              α ≤ subsetTVUniform A hA (fun x ↦ φ (cubeVec p x))} ⊆
              ⋃ ψ ∈ Φ, supportBall ψ r := by
  obtain ⟨B, hB, r, hr, hcov⟩ := exists_supportBall_cover_biased_linearForms.{0} p hδ hα
  exact ⟨B, hB, r, hr, fun n A hδA ↦ hcov A hδA⟩

end CoveringTheorems

/-! ### 4. Nontrivial Witness -/

section Witnesses

private lemma zmod_three_tv_sum_eq_one_third (a b : ZMod 3) (ha : a ≠ 0) (hb : b ≠ 0) :
    let A : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
    ∑ d : ZMod 3, |((#(A.filter fun x ↦
      a * boolToZMod 3 (x 1) + b * boolToZMod 3 (x 2) = d) : ℝ) / 4) - 1 / 3| = 1 / 3 := by
  dsimp only
  let A : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
  have hcounts : ∀ (u v : ZMod 3), u ≠ 0 → v ≠ 0 →
      ∃ d₀ d₁ d₂ : ZMod 3, d₀ ≠ d₁ ∧ d₀ ≠ d₂ ∧ d₁ ≠ d₂ ∧
        #(A.filter fun x ↦ u * boolToZMod 3 (x 1) + v * boolToZMod 3 (x 2) = d₀) = 2 ∧
        #(A.filter fun x ↦ u * boolToZMod 3 (x 1) + v * boolToZMod 3 (x 2) = d₁) = 1 ∧
        #(A.filter fun x ↦ u * boolToZMod 3 (x 1) + v * boolToZMod 3 (x 2) = d₂) = 1 := by
    decide
  obtain ⟨d₀, d₁, d₂, h01, h02, h12, hc0, hc1, hc2⟩ := hcounts a b ha hb
  have huniv : (Finset.univ : Finset (ZMod 3)) = {d₀, d₁, d₂} := by
    symm
    refine Finset.eq_univ_of_card {d₀, d₁, d₂} ?_
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton, ZMod.card]
  rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, hc0, hc1, hc2]
  norm_num

/-- Concrete `[Nontrivial]` witness on `Fin 3 → Bool` over `ZMod 3`: for the half-cube
`A = {x | x 0 = false}` of density `1 / 2`, `coordForm 3 0` lies in
`biasedLinearForms 3 A hA (1 / 2)`, `coordForm 3 1 + coordForm 3 2` does not, and the `3`-element
set `{0, coordForm 3 0, (2 : ZMod 3) • coordForm 3 0}` covers `biasedLinearForms 3 A hA (1 / 2)`
by support-distance balls of radius `1`. -/
theorem biasedLinearForms_fin_three_zmod_three_witness :
    let A : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
    have hA : A.Nonempty := ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let Φ : Finset ((Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3) :=
      by classical exact {0, coordForm 3 0, (2 : ZMod 3) • coordForm 3 0}
    Nontrivial (Fin 3) ∧
      subsetDensity A = 1 / 2 ∧
      #Φ ≤ 3 ∧
      coordForm 3 0 ∈ biasedLinearForms 3 A hA (1 / 2) ∧
      coordForm 3 1 + coordForm 3 2 ∉ biasedLinearForms 3 A hA (1 / 2) ∧
      ∀ φ ∈ biasedLinearForms 3 A hA (1 / 2), ∃ ψ ∈ Φ, φ ∈ supportBallFinset ψ 1 := by
  dsimp only
  set A : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
  let hA : A.Nonempty := ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let Φ : Finset ((Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3) :=
    by classical exact {0, coordForm 3 0, (2 : ZMod 3) • coordForm 3 0}
  have hA_card : #A = 4 := by decide
  have hA_dens : subsetDensity A = 1 / 2 := by
    rw [subsetDensity_def, hA_card, Fintype.card_fin]; norm_num
  have hΦ_card : #Φ ≤ 3 := by
    classical exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have hTV_eval : ∀ c : Fin 3 → ZMod 3,
      subsetTVUniform A hA (fun x ↦ (linearFormEquivPi 3).symm c (cubeVec 3 x)) =
        ∑ d : ZMod 3, |((#(A.filter fun x ↦
          c 1 * boolToZMod 3 (x 1) + c 2 * boolToZMod 3 (x 2) = d) : ℝ) / 4) - 1 / 3| := by
    intro c
    rw [subsetTVUniform_eq_sum_abs]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [subsetProb_eq_card_filter_div, hA_card, ZMod.card]
    have hfilt : (A.filter fun x ↦ (linearFormEquivPi 3).symm c (cubeVec 3 x) = d) =
        A.filter fun x ↦ c 1 * boolToZMod 3 (x 1) + c 2 * boolToZMod 3 (x 2) = d := by
      refine Finset.filter_congr fun x hx ↦ ?_
      rw [linearFormEquivPi_symm_apply, Fin.sum_univ_three]
      simp [cubeVec_apply, (Finset.mem_filter.mp hx).2]
    rw [hfilt]; norm_num
  have h0_mem : coordForm 3 0 ∈ biasedLinearForms 3 A hA (1 / 2) := by
    rw [mem_biasedLinearForms_iff, subsetTVUniform_eq_sum_abs]
    have hprob0 : subsetProb A hA (fun x ↦ coordForm 3 0 (cubeVec 3 x) = 0) = 1 := by
      rw [subsetProb_eq_card_filter_div,
        Finset.filter_true_of_mem fun x hx ↦ by
          rw [coordForm_apply, cubeVec_apply, (Finset.mem_filter.mp hx).2, boolToZMod_false],
        div_self (by positivity)]
    have hle := Finset.single_le_sum (f := fun d : ZMod 3 ↦
        |subsetProb A hA (fun x ↦ coordForm 3 0 (cubeVec 3 x) = d) -
          (Fintype.card (ZMod 3) : ℝ)⁻¹|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (0 : ZMod 3))
    rw [hprob0] at hle; rw [ZMod.card] at hle ⊢
    linarith [show (1 / 2 : ℝ) ≤ |(1 : ℝ) - ((3 : ℕ) : ℝ)⁻¹| by norm_num]
  have h12_not : coordForm 3 1 + coordForm 3 2 ∉ biasedLinearForms 3 A hA (1 / 2) := by
    rw [mem_biasedLinearForms_iff,
      show coordForm (ι := Fin 3) 3 1 + coordForm 3 2 = (linearFormEquivPi 3).symm ![0, 1, 1] by
        apply LinearMap.ext; intro v; rw [linearFormEquivPi_symm_apply, Fin.sum_univ_three]; simp,
      hTV_eval]
    have hsum := zmod_three_tv_sum_eq_one_third 1 1 (by decide) (by decide)
    dsimp only at hsum
    change ¬ (1 / 2 ≤ ∑ d : ZMod 3, |((#(A.filter fun x ↦
      (1 : ZMod 3) * boolToZMod 3 (x 1) + (1 : ZMod 3) * boolToZMod 3 (x 2) = d) : ℝ) / 4) -
      1 / 3|)
    rw [hsum]; norm_num
  refine ⟨inferInstance, hA_dens, hΦ_card, h0_mem, h12_not, fun φ hφ ↦ ?_⟩
  have hφ_tv : (1 / 2 : ℝ) ≤ subsetTVUniform A hA (fun x ↦ φ (cubeVec 3 x)) :=
    (mem_biasedLinearForms_iff 3).mp hφ
  set c : Fin 3 → ZMod 3 := linearFormEquivPi 3 φ
  have hφ_eq : φ = (linearFormEquivPi 3).symm c := ((linearFormEquivPi 3).symm_apply_apply φ).symm
  have hnot_both : c 1 = 0 ∨ c 2 = 0 := by
    by_contra! hne
    have htv_eq : subsetTVUniform A hA (fun x ↦ φ (cubeVec 3 x)) = 1 / 3 := by
      rw [hφ_eq, hTV_eval]; exact zmod_three_tv_sum_eq_one_third (c 1) (c 2) hne.1 hne.2
    linarith [hφ_tv]
  have hc0 : c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 := by generalize c 0 = v; revert v; decide
  refine ⟨c 0 • coordForm 3 0, ?_, ?_⟩
  · classical rcases hc0 with h | h | h <;> simp [h]
  · rw [mem_supportBallFinset_iff, supportDist_def]
    have h0 : (c 0 • coordForm (ι := Fin 3) 3 0 - φ) (Pi.single 0 1) = 0 := by
      simp [c, linearFormEquivPi_apply]
    have hsupp_le : ∀ (j k : Fin 3), j ≠ 0 → k ≠ 0 → j ≠ k → c j = 0 →
        #(linearFormSupport (c 0 • coordForm 3 0 - φ)) ≤ 1 := by
      intro j k hj0 hk0 hjk hcj
      have hphij : φ (Pi.single j 1) = 0 := by rw [← linearFormEquivPi_apply 3 φ j]; exact hcj
      have hj : (c 0 • coordForm (ι := Fin 3) 3 0 - φ) (Pi.single j 1) = 0 := by simp [hj0, hphij]
      have hsub : linearFormSupport (c 0 • coordForm 3 0 - φ) ⊆ {k} := by
        intro i hi
        rw [mem_linearFormSupport_iff] at hi; rw [Finset.mem_singleton]
        by_contra hik
        have hij_cases : i = 0 ∨ i = j := by
          have hik' : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
          have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          have hjk' : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
          rcases eq_or_ne i.1 0 with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext (by omega))
        rcases hij_cases with rfl | rfl
        · exact hi h0
        · exact hi hj
      exact (Finset.card_le_card hsub).trans (by simp)
    rcases hnot_both with hc1 | hc2
    · exact hsupp_le 1 2 (by decide) (by decide) (by decide) hc1
    · exact hsupp_le 2 1 (by decide) (by decide) (by decide) hc2

end Witnesses

end Papers.arxiv_2309_14229
