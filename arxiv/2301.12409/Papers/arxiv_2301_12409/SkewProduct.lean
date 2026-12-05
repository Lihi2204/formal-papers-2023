module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Huang, Song Shao, and Xiangdong Ye,
"A counterexample on polynomial multiple convergence without commutativity",
arXiv:2301.12409 (staged post-referee revision; initial arXiv date 2023-01-29),
https://arxiv.org/abs/2301.12409. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.Probability.ProductMeasure

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Skew-Product Dynamical System on `𝕋 × {0, 1}^ℤ` and Ergodicity

Formalization of the probability space `(X, 𝒳, μ) = (𝕋 × Σ, ℬ(𝕋) × ℬ(Σ), m × ν)`, the
skew-product transformation `T(y, ω) = (y + α, σ^{g(y)} ω)` (`g = 2 f`), and the ergodicity
half of Proposition 2.1 in Huang, Shao, and Ye (`arXiv:2301.12409`).

## Main declarations

- `Papers.arxiv_2301_12409.Circle`, `Papers.arxiv_2301_12409.circleMeas`: the unit circle
  `AddCircle (1 : ℝ)` and normalized Haar probability measure `AddCircle.haarAddCircle`.
- `Papers.arxiv_2301_12409.ShiftSpace`, `Papers.arxiv_2301_12409.uniformFinTwoMeasure`,
  `Papers.arxiv_2301_12409.shiftMeas`, `Papers.arxiv_2301_12409.twoSidedShift`,
  `Papers.arxiv_2301_12409.shiftPow`: the two-sided Bernoulli `(1/2, 1/2)`-shift on `ℤ → Fin 2`
  and its integer powers.
- `Papers.arxiv_2301_12409.PhaseSpace`, `Papers.arxiv_2301_12409.phaseMeas`,
  `Papers.arxiv_2301_12409.skewMap`: the product probability space `Circle × ShiftSpace` and
  skew-product measurable automorphism `skewMap α hg`.
- `Papers.arxiv_2301_12409.symCylinder`, `Papers.arxiv_2301_12409.coordZeroSet`: symmetric
  cylinder sets and single-coordinate zero cylinders in `ShiftSpace`.
- `Papers.arxiv_2301_12409.measureReal_eq_le_const_div_sqrt_of_localCLT`,
  `Papers.arxiv_2301_12409.tendsto_measureReal_abs_two_mul_le_zero`: `O(n^(-1/2))` point-mass
  decay from `SatisfiesLatticeLocalCLTWith`.

## Source correspondence

`main.tex`:
- Section 2.4 (lines 345–380): `Circle`, `circleMeas`, `ShiftSpace`, `shiftMeas`, `PhaseSpace`,
  `phaseMeas`, `twoSidedShift`, `shiftPow`, `skewMap`, `skewMap_iterate_apply`, `symCylinder`,
  `coordZeroSet`.
- Proposition 2.1 (`\label{prop-zero}`, lines 410–423):
  `measureReal_eq_le_const_div_sqrt_of_localCLT`, `tendsto_measureReal_abs_two_mul_le_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology symmDiff

namespace Papers.arxiv_2301_12409

section Carriers

/-- The unit circle `𝕋 = ℝ / ℤ` modeled as `AddCircle (1 : ℝ)`. -/
abbrev Circle : Type := AddCircle (1 : ℝ)

/-- Normalized Lebesgue/Haar probability measure `m` on `Circle`. -/
noncomputable def circleMeas : Measure Circle := AddCircle.haarAddCircle

lemma circleMeas_def : circleMeas = AddCircle.haarAddCircle := rfl

instance : IsProbabilityMeasure circleMeas :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The canonical irrational element `(Real.sqrt 2 : Circle)` of infinite additive order. -/
noncomputable def irrationalCircleElem : Circle := (Real.sqrt 2 : ℝ)

lemma addOrderOf_irrationalCircleElem : addOrderOf irrationalCircleElem = 0 := by
  have hdense : DenseRange (fun n : ℤ ↦ n • irrationalCircleElem) := by
    rw [irrationalCircleElem, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact irrational_sqrt_two
  exact AddCircle.denseRange_zsmul_iff.mp hdense

instance : NullSingletonClass circleMeas where
  measure_singleton y := by
    have hvol : (volume : Measure Circle) = circleMeas := by
      rw [circleMeas_def, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    have hpre : AddCircle.equivIoc (1 : ℝ) 0 ⁻¹' {AddCircle.equivIoc (1 : ℝ) 0 y} = {y} := by
      ext z; simp [(AddCircle.equivIoc (1 : ℝ) 0).injective.eq_iff]
    have hmp := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)
    rw [← hvol, ← hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      Measure.comap_apply _ Subtype.val_injective (fun _ ↦ measurableSet_Ioc.subtype_image) _
        (measurableSet_singleton _),
      Set.image_singleton, measure_singleton]

/-- The two-sided shift space `Σ = {0, 1}^ℤ` modeled as `ℤ → Fin 2`. -/
abbrev ShiftSpace : Type := ℤ → Fin 2

/-- Uniform `(1/2, 1/2)` probability measure on `Fin 2`. -/
noncomputable def uniformFinTwoMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

lemma uniformFinTwoMeasure_def :
    uniformFinTwoMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := rfl

instance : IsProbabilityMeasure uniformFinTwoMeasure where
  measure_univ := by
    simp only [uniformFinTwoMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

/-- The `(1/2, 1/2)`-Bernoulli product measure `ν` on `ShiftSpace = ℤ → Fin 2`. -/
noncomputable def shiftMeas : Measure ShiftSpace :=
  Measure.infinitePi fun _ : ℤ ↦ uniformFinTwoMeasure

lemma shiftMeas_def :
    shiftMeas = Measure.infinitePi fun _ : ℤ ↦ uniformFinTwoMeasure := rfl

instance : IsProbabilityMeasure shiftMeas :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℤ ↦ uniformFinTwoMeasure))

/-- The product phase space `X = 𝕋 × Σ`. -/
abbrev PhaseSpace : Type := Circle × ShiftSpace

/-- The product probability measure `μ = m × ν` on `PhaseSpace`. -/
noncomputable def phaseMeas : Measure PhaseSpace :=
  circleMeas.prod shiftMeas

lemma phaseMeas_def : phaseMeas = circleMeas.prod shiftMeas := rfl

instance : IsProbabilityMeasure phaseMeas :=
  inferInstanceAs (IsProbabilityMeasure (circleMeas.prod shiftMeas))

/-- Integer shift `q`-power `(σ^q ω)(n) = ω(n + q)` on `ShiftSpace` as a measurable automorphism. -/
def shiftPow (q : ℤ) : ShiftSpace ≃ᵐ ShiftSpace where
  toFun ω n := ω (n + q)
  invFun ω n := ω (n - q)
  left_inv ω := by ext n; simp
  right_inv ω := by ext n; simp
  measurable_toFun := Measurable.of_eval fun n ↦ measurable_pi_apply (n + q)
  measurable_invFun := Measurable.of_eval fun n ↦ measurable_pi_apply (n - q)

/-- Two-sided left shift `(σ ω)(n) = ω(n + 1)` on `ShiftSpace` as a measurable automorphism. -/
abbrev twoSidedShift : ShiftSpace ≃ᵐ ShiftSpace := shiftPow 1

@[simp, grind =]
lemma shiftPow_apply (q : ℤ) (ω : ShiftSpace) (n : ℤ) : shiftPow q ω n = ω (n + q) := rfl

@[simp, grind =]
lemma shiftPow_symm_apply (q : ℤ) (ω : ShiftSpace) (n : ℤ) :
    (shiftPow q).symm ω n = ω (n - q) := rfl

@[simp, grind =]
lemma shiftPow_zero : shiftPow 0 = MeasurableEquiv.refl ShiftSpace := by
  ext ω n; simp

@[simp, grind =]
lemma shiftPow_add (q₁ q₂ : ℤ) (ω : ShiftSpace) :
    shiftPow q₁ (shiftPow q₂ ω) = shiftPow (q₁ + q₂) ω := by
  funext (n : ℤ)
  have hk : n + q₁ + q₂ = n + (q₁ + q₂) := by omega
  exact congrArg ω hk

@[simp, grind =]
lemma shiftPow_symm_eq (q : ℤ) : (shiftPow q).symm = shiftPow (-q) := by
  ext ω (n : ℤ)
  have hk : n - q = n + -q := by omega
  exact congrArg (Fin.val ∘ ω) hk

/-- Integer powers of the two-sided Bernoulli shift preserve `shiftMeas`. -/
theorem measurePreserving_shiftPow (q : ℤ) :
    MeasurePreserving (shiftPow q) shiftMeas shiftMeas where
  measurable := (shiftPow q).measurable
  map_eq := by
    rw [shiftMeas, show ⇑(shiftPow q) = fun ω i ↦ ω (i + q) from rfl,
      Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ add_right_cancel h)]

/-- The two-sided Bernoulli shift preserves `shiftMeas`. -/
theorem measurePreserving_twoSidedShift :
    MeasurePreserving twoSidedShift shiftMeas shiftMeas :=
  measurePreserving_shiftPow 1

/-- Symmetric cylinder set `_{-M}[s]_M = {ω ∈ Σ : ∀ j ∈ [-M, M], ω(j) = s(j)}`. -/
def symCylinder (M : ℕ) (s : Set.Icc (-(M : ℤ)) M → Fin 2) : Set ShiftSpace :=
  {ω | ∀ j : Set.Icc (-(M : ℤ)) M, ω j.1 = s j}

/-- Single-coordinate zero cylinder `[0]_j = {ω ∈ Σ : ω(j) = 0}`. -/
def coordZeroSet (j : ℤ) : Set ShiftSpace :=
  {ω | ω j = 0}

@[simp, grind =]
lemma mem_symCylinder_iff {M : ℕ} {s : Set.Icc (-(M : ℤ)) M → Fin 2} {ω : ShiftSpace} :
    ω ∈ symCylinder M s ↔ ∀ j : Set.Icc (-(M : ℤ)) M, ω j.1 = s j := Iff.rfl

@[simp, grind =]
lemma mem_coordZeroSet_iff {j : ℤ} {ω : ShiftSpace} :
    ω ∈ coordZeroSet j ↔ ω j = 0 := Iff.rfl

lemma measurableSet_symCylinder (M : ℕ) (s : Set.Icc (-(M : ℤ)) M → Fin 2) :
    MeasurableSet (symCylinder M s) := by
  have heq : symCylinder M s = ⋂ j : Set.Icc (-(M : ℤ)) M, {ω : ShiftSpace | ω j.1 = s j} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.1) (measurableSet_singleton _)

lemma measurableSet_coordZeroSet (j : ℤ) : MeasurableSet (coordZeroSet j) :=
  (measurable_pi_apply j) (measurableSet_singleton 0)

/-- Measure of `[0]_j` under `shiftMeas` is `1 / 2`. -/
theorem shiftMeas_coordZeroSet (j : ℤ) : shiftMeas (coordZeroSet j) = 1 / 2 := by
  have hpre : coordZeroSet j = (fun ω : ShiftSpace ↦ ω j) ⁻¹' {0} := rfl
  rw [hpre, shiftMeas, ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 0),
    Measure.infinitePi_map_eval]
  simp [uniformFinTwoMeasure]

/-- Disjoint-shift independence for symmetric cylinders: when `2 * M < |q|`, the shifted cylinder
`(σ^q) ⁻¹' symCylinder M s₂` and `symCylinder M s₁` are `shiftMeas`-independent. -/
theorem shiftMeas_shiftPow_preimage_symCylinder_inter {M : ℕ}
    (s₁ s₂ : Set.Icc (-(M : ℤ)) M → Fin 2) {q : ℤ} (hq : 2 * (M : ℤ) < |q|) :
    shiftMeas ((shiftPow q) ⁻¹' symCylinder M s₂ ∩ symCylinder M s₁) =
      shiftMeas (symCylinder M s₁) * shiftMeas (symCylinder M s₂) := by
  classical
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  let J : Finset ℤ := Finset.Icc (-(M : ℤ) + q) (M + q)
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    rw [Finset.mem_Icc] at hxI hxJ
    rcases le_or_gt 0 q with hq0 | hq0
    · rw [abs_of_nonneg hq0] at hq; omega
    · rw [abs_of_neg hq0] at hq; omega
  let t₁ : ℤ → Set (Fin 2) := fun j ↦
    if hj : j ∈ Set.Icc (-(M : ℤ)) M then {s₁ ⟨j, hj⟩} else Set.univ
  let t₂ : ℤ → Set (Fin 2) := fun j ↦
    if hj : j - q ∈ Set.Icc (-(M : ℤ)) M then {s₂ ⟨j - q, hj⟩} else Set.univ
  have hC1 : symCylinder M s₁ = (I : Set ℤ).pi t₁ := by
    ext ω
    simp only [mem_symCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_Icc, I, t₁]
    refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
    · have hj' : j ∈ Set.Icc (-(M : ℤ)) M := hj
      simp only [hj', ↓reduceDIte, Set.mem_singleton_iff]; exact h ⟨j, hj'⟩
    · have hj' := h j.1 j.2; simp only [j.2, ↓reduceDIte, Set.mem_singleton_iff] at hj'; exact hj'
  have hC2 : (shiftPow q) ⁻¹' symCylinder M s₂ = (J : Set ℤ).pi t₂ := by
    ext ω
    rw [Set.mem_preimage, mem_symCylinder_iff]
    simp only [shiftPow_apply, Set.mem_pi, Finset.mem_coe, Finset.mem_Icc, J, t₂]
    refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
    · have hjq : j - q ∈ Set.Icc (-(M : ℤ)) M := ⟨by omega, by omega⟩
      simp only [hjq, ↓reduceDIte, Set.mem_singleton_iff]
      simpa [sub_add_cancel] using h ⟨j - q, hjq⟩
    · have hj' := h (j.1 + q) ⟨by linarith [j.2.1], by linarith [j.2.2]⟩
      have hsub : j.1 + q - q ∈ Set.Icc (-(M : ℤ)) M := by
        rw [add_sub_cancel_right]; exact j.2
      simp only [hsub, ↓reduceDIte, Set.mem_singleton_iff] at hj'
      simpa [add_sub_cancel_right] using hj'
  let t : ℤ → Set (Fin 2) := fun j ↦ if j ∈ I then t₁ j else t₂ j
  have hInter : (I : Set ℤ).pi t₁ ∩ (J : Set ℤ).pi t₂ = ((I ∪ J : Finset ℤ) : Set ℤ).pi t := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.coe_union, Set.mem_union, Finset.mem_coe, t]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
    · by_cases hjI : j ∈ I
      · simp [hjI, h1 j hjI]
      · simp [hjI, h2 j (hj.resolve_left hjI)]
    · have hj' := h j (Or.inl hj); simpa [hj] using hj'
    · have hjI : j ∉ I := Finset.disjoint_right.mp hdisj hj
      have hj' := h j (Or.inr hj); simpa [hjI] using hj'
  have hmeas_c2 : shiftMeas ((shiftPow q) ⁻¹' symCylinder M s₂) =
      shiftMeas (symCylinder M s₂) :=
    (measurePreserving_shiftPow q).measure_preimage
      (measurableSet_symCylinder M s₂).nullMeasurableSet
  rw [Set.inter_comm, ← hmeas_c2, hC1, hC2, hInter, shiftMeas,
    Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete),
    Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete),
    Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete),
    Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_; simp [t, hj]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjI : j ∉ I := Finset.disjoint_right.mp hdisj hj
    simp [t, hjI]

lemma measurable_shiftPow_fiber {g : Circle → ℤ} (hg : Measurable g) :
    Measurable (fun p : PhaseSpace ↦ shiftPow (g p.1) p.2) := by
  refine Measurable.of_eval fun n ↦ measurable_to_countable' fun b ↦ ?_
  have hpre : (fun p : PhaseSpace ↦ shiftPow (g p.1) p.2 n) ⁻¹' {b} =
      ⋃ z : ℤ, ((g ⁻¹' {z}) ×ˢ ((fun ω : ShiftSpace ↦ ω (n + z)) ⁻¹' {b})) := by
    ext p
    simp only [Set.mem_preimage, shiftPow_apply, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_prod]
    exact ⟨fun h ↦ ⟨g p.1, rfl, h⟩, fun ⟨z, hz, hb⟩ ↦ hz ▸ hb⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun z ↦
    (hg (measurableSet_singleton z)).prod
      ((measurable_pi_apply (n + z)) (measurableSet_singleton b))

/-- Skew-product transformation `T(y, ω) = (y + α, σ^{g(y)} ω)` on `PhaseSpace` as a measurable
automorphism whenever `g : Circle → ℤ` is measurable. -/
def skewMap (α : Circle) {g : Circle → ℤ} (hg : Measurable g) : PhaseSpace ≃ᵐ PhaseSpace where
  toFun p := (p.1 + α, shiftPow (g p.1) p.2)
  invFun p := (p.1 - α, shiftPow (-g (p.1 - α)) p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    Measurable.prodMk (measurable_fst.add measurable_const) (measurable_shiftPow_fiber hg)
  measurable_invFun := by
    have hneg : Measurable (fun y : Circle ↦ -g (y - α)) :=
      (hg.comp (measurable_id.sub measurable_const)).neg
    exact Measurable.prodMk (measurable_fst.sub measurable_const)
      (measurable_shiftPow_fiber hneg)

@[simp, grind =]
lemma skewMap_apply (α : Circle) {g : Circle → ℤ} (hg : Measurable g) (p : PhaseSpace) :
    skewMap α hg p = (p.1 + α, shiftPow (g p.1) p.2) := rfl

@[simp, grind =]
lemma skewMap_symm_apply (α : Circle) {g : Circle → ℤ} (hg : Measurable g) (p : PhaseSpace) :
    (skewMap α hg).symm p = (p.1 - α, shiftPow (-g (p.1 - α)) p.2) := rfl

/-- Forward natural iterates of `skewMap α hg` satisfy `T^n(y, ω) = (y + n • α, σ^{g_n(y)} ω)`. -/
theorem skewMap_iterate_apply (α : Circle) {g : Circle → ℤ} (hg : Measurable g) (n : ℕ)
    (y : Circle) (ω : ShiftSpace) :
    ((skewMap α hg)^[n]) (y, ω) =
      (y + n • α, shiftPow (birkhoffSum (· + α) g n y) ω) := by
  induction n generalizing y ω with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, skewMap_apply, ih, birkhoffSum_succ', shiftPow_add]
    refine Prod.ext ?_ (congrArg (fun z ↦ shiftPow z ω) (add_comm _ _))
    rw [succ_nsmul, add_assoc, add_comm α]

/-- Skew-product transformation `skewMap α hg` preserves `phaseMeas = circleMeas.prod shiftMeas`. -/
theorem measurePreserving_skewMap (α : Circle) {g : Circle → ℤ} (hg : Measurable g) :
    MeasurePreserving (skewMap α hg) phaseMeas phaseMeas where
  measurable := (skewMap α hg).measurable
  map_eq := by
    rw [phaseMeas]
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    symm
    have hpre_meas : MeasurableSet ((skewMap α hg) ⁻¹' (s ×ˢ t)) :=
      (hs.prod ht).preimage (skewMap α hg).measurable
    rw [Measure.map_apply (skewMap α hg).measurable (hs.prod ht),
      Measure.prod_apply hpre_meas]
    have hfib : ∀ y : Circle,
        shiftMeas (Prod.mk y ⁻¹' ((skewMap α hg) ⁻¹' (s ×ˢ t))) =
          s.indicator (fun _ ↦ shiftMeas t) (y + α) := by
      intro y
      by_cases hy : y + α ∈ s
      · have hpre : Prod.mk y ⁻¹' ((skewMap α hg) ⁻¹' (s ×ˢ t)) =
            (shiftPow (g y)) ⁻¹' t := by
          ext ω; simp [hy]
        rw [hpre, (measurePreserving_shiftPow (g y)).measure_preimage ht.nullMeasurableSet,
          Set.indicator_of_mem hy]
      · have hpre : Prod.mk y ⁻¹' ((skewMap α hg) ⁻¹' (s ×ˢ t)) = ∅ := by
          ext ω; simp [hy]
        rw [hpre, measure_empty, Set.indicator_of_notMem hy]
    simp_rw [hfib]
    have hrot : MeasurePreserving (· + α) circleMeas circleMeas := by
      rw [circleMeas]; exact measurePreserving_add_right AddCircle.haarAddCircle α
    have hind_meas : Measurable (s.indicator (fun _ : Circle ↦ shiftMeas t)) :=
      measurable_const.indicator hs
    rw [mul_comm, ← lintegral_indicator_const hs,
      ← hrot.lintegral_comp hind_meas]

end Carriers

section LocalCLTPointBounds

/-- Point-mass upper bound implied by `SatisfiesLatticeLocalCLTWith`: if `S : ℕ → Ω → ℤ` satisfies
the lattice local CLT with variance `v > 0`, there exist `N₀ ≥ 1` and `C > 0` such that for all
`n ≥ N₀` and all `x : ℤ`, `μ.real {ω | S n ω = x} ≤ C / Real.sqrt n`. -/
theorem measureReal_eq_le_const_div_sqrt_of_localCLT
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℤ} {v : ℝ} (hCLT : SatisfiesLatticeLocalCLTWith μ S v) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ n ≥ N₀, ∀ x : ℤ,
      μ.real {ω | S n ω = x} ≤ C / Real.sqrt (n : ℝ) := by
  obtain ⟨hv, hlim⟩ := satisfiesLatticeLocalCLTWith_iff_forall_eventually.mp hCLT
  let c₀ : ℝ := 1 / Real.sqrt (2 * Real.pi * v)
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim c₀ hc₀)
  refine ⟨max N₁ 1, le_max_right N₁ 1, 2 * c₀, by positivity, fun n hn x ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hdiff := (abs_lt.mp (hN₁ n ((le_max_left N₁ 1).trans hn) x)).2
  have hexp_le : Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hmul : Real.sqrt (n : ℝ) * μ.real {ω | S n ω = x} ≤ 2 * c₀ := by
    have h1 : c₀ * Real.exp (-((x : ℝ) ^ 2) / (2 * (n : ℝ) * v)) ≤ c₀ := by nlinarith
    linarith
  exact (le_div_iff₀' hsqrt_pos).mpr hmul

/-- If `S : ℕ → Ω → ℤ` satisfies `SatisfiesLatticeLocalCLTWith`, then for every bound `B : ℕ`,
`μ.real {ω | |2 * S n ω| ≤ B} → 0` as `n → ∞`. -/
theorem tendsto_measureReal_abs_two_mul_le_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℤ} {v : ℝ} (hCLT : SatisfiesLatticeLocalCLTWith μ S v) (B : ℕ) :
    Tendsto (fun n : ℕ ↦ μ.real {ω | |2 * S n ω| ≤ (B : ℤ)}) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀, C, hC, hbound⟩ := measureReal_eq_le_const_div_sqrt_of_localCLT hCLT
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) B
  have hsub : ∀ n : ℕ, {ω | |2 * S n ω| ≤ (B : ℤ)} ⊆ ⋃ j ∈ I, {ω | S n ω = j} := by
    intro n ω hω
    rw [Set.mem_ofPred_eq, abs_le] at hω
    refine Set.mem_iUnion₂.mpr ⟨S n ω, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hle : ∀ n ≥ N₀, μ.real {ω | |2 * S n ω| ≤ (B : ℤ)} ≤
      ((I.card : ℝ) * C) / Real.sqrt (n : ℝ) := by
    intro n hn
    calc μ.real {ω | |2 * S n ω| ≤ (B : ℤ)}
        ≤ μ.real (⋃ j ∈ I, {ω | S n ω = j}) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hsub n))
      _ ≤ ∑ j ∈ I, μ.real {ω | S n ω = j} := measureReal_biUnion_finset_le I _
      _ ≤ ∑ _j ∈ I, (C / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hbound n hn j
      _ = ((I.card : ℝ) * C) / Real.sqrt (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have ht : Tendsto (fun n : ℕ ↦ ((I.card : ℝ) * C) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_ge_atTop N₀).mono fun n hn ↦ hle n hn)

end LocalCLTPointBounds

end Papers.arxiv_2301_12409
