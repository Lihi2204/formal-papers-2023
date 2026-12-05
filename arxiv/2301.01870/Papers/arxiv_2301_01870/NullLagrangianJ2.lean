module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01870.HadamardEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Unit-Cube Periodicity and Null-Lagrangian Property of $J_2$

This module establishes the unit-cube periodicity framework and proves the quadratic
null-Lagrangian identity for the second principal matrix invariant $J_2$ used in Section 2
(proof of Theorem 2.1, `\eqref{J2inv}`) of Yury Grabovsky and Lev
Truskinovsky, *A class of nonlinear elasticity problems with no local but many global minimizers*
(`arXiv:2301.01870v1`), under standard Lean axioms:

1. **Unit period cell and periodicity (`unitCube`, `IsUnitCubePeriodic`)**:
   - Measurability and unit Lebesgue measure (`measurableSet_unitCube`, `volume_unitCube`).
   - Zero mean gradient of Lipschitz $\mathbb{Z}^d$-periodic vector fields
     (`integral_jacobianMatrix_eq_zero_of_isUnitCubePeriodic`).
2. **Quadratic null-Lagrangian identity
  (`integral_j2Invariant_add_jacobianMatrix_of_isUnitCubePeriodic`)**:
   - First proved for $C^2$ periodic maps via Schwarz symmetry of mixed second partial derivatives,
     then extended to general Lipschitz $\mathbb{Z}^d$-periodic maps by smooth bump mollification
     and dominated convergence:
     $$\int_{(0, 1)^d} J_2(\mathbf{H} + D\varphi(x))\, dx = J_2(\mathbf{H}).$$
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Matrix NNReal Topology

section NullLagrangian

/-- The open unit period cell $Q = (0, 1)^d \subset \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1

/-- Definitional formula for `unitCube`. -/
lemma unitCube_def (d : ℕ) :
    unitCube d = Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := rfl

/-- The open unit period cell `(0, 1)^d` is Borel measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- The open unit period cell `(0, 1)^d` has Lebesgue volume `1`. -/
@[simp] theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube]; change (Measure.pi fun _ : Fin d ↦ volume) (Set.univ.pi _) = 1
  rw [Measure.pi_pi]; simp

/-- Periodicity of a map on $\mathbb{R}^d$ with respect to the unit lattice $\mathbb{Z}^d$. -/
def IsUnitCubePeriodic (d : ℕ) (φ : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ i : Fin d, ∀ x : Fin d → ℝ, φ (Function.update x i (x i + 1)) = φ x

/-- Definitional formula for `IsUnitCubePeriodic`. -/
lemma isUnitCubePeriodic_def (d : ℕ) (φ : (Fin d → ℝ) → (Fin d → ℝ)) :
    IsUnitCubePeriodic d φ =
      ∀ i : Fin d, ∀ x : Fin d → ℝ, φ (Function.update x i (x i + 1)) = φ x := rfl

private def halfOpenUnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1

private lemma volume_unitCube_ne_top (d : ℕ) : volume (unitCube d) ≠ ⊤ := by
  rw [volume_unitCube]; exact ENNReal.one_ne_top

private lemma isProbabilityMeasure_restrict_unitCube (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩

private lemma integrable_finset_sum_helper {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_helper {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_helper s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def IsScalarUnitCubePeriodic (d : ℕ) (ψ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ i : Fin d, ∀ x : Fin d → ℝ, ψ (Function.update x i (x i + 1)) = ψ x

private lemma isUnitCubePeriodic_coord {d : ℕ} {φ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hper : IsUnitCubePeriodic d φ) (i : Fin d) : IsScalarUnitCubePeriodic d (fun x ↦ φ x i) :=
  fun k x ↦ congr_fun (hper k x) i

private lemma lipschitzWith_coord {d : ℕ} {K : ℝ≥0} {φ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hL : LipschitzWith K φ) (i : Fin d) : LipschitzWith K (fun x ↦ φ x i) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦
    (dist_le_pi_dist (φ x) (φ y) i).trans (hL.dist_le_mul x y)

private lemma jacobianMatrix_entry_eq_fderiv_coord {d : ℕ} {φ : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : Fin d → ℝ} (hdiff : DifferentiableAt ℝ φ x) (i j : Fin d) :
    jacobianMatrix φ x i j = fderiv ℝ (fun z ↦ φ z i) x (Pi.single j 1) := by
  rw [jacobianMatrix_apply, fderiv_pi (differentiableAt_pi.mp hdiff)]; simp

private lemma fderiv_update_add_one_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : (Fin d → ℝ) → E}
    (hper : ∀ k x, g (Function.update x k (x k + 1)) = g x)
    (hg_diff : Differentiable ℝ g) (k : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ g (Function.update x k (x k + 1)) = fderiv ℝ g x := by
  have hshift : HasFDerivAt (fun z : Fin d → ℝ ↦ Function.update z k (z k + 1))
      (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x := by
    rw [show (fun z : Fin d → ℝ ↦ Function.update z k (z k + 1)) = fun z ↦ z + Pi.single k 1 by
      ext z j; by_cases hj : j = k <;> simp [hj]]
    exact (hasFDerivAt_id x).add_const (Pi.single k 1)
  have h1 := ((hg_diff _).hasFDerivAt.comp x hshift).fderiv
  rw [show g ∘ (fun z : Fin d → ℝ ↦ Function.update z k (z k + 1)) = g from funext (hper k)] at h1
  simpa using h1.symm

private lemma continuous_periodic_bounded {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : (Fin d → ℝ) → E} (hg : Continuous g)
    (hper : ∀ k x, g (Function.update x k (x k + 1)) = g x) :
    ∃ M : ℝ, ∀ x : Fin d → ℝ, ‖g x‖ ≤ M := by
  have hshift_int : ∀ (k : Fin d) (z : ℤ) (x : Fin d → ℝ),
      g (Function.update x k (x k + z)) = g x := by
    intro k z; induction z using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        have hupd : Function.update x k (x k + ((n + 1 : ℤ) : ℝ)) =
            Function.update (Function.update x k (x k + (n : ℤ))) k
              ((Function.update x k (x k + (n : ℤ))) k + 1) := by
          ext j; by_cases hj : j = k <;> simp [hj]; ring
        rw [hupd, hper k, ih]
    | pred n ih =>
        intro x
        have hupd : Function.update x k (x k + ((-n : ℤ) : ℝ)) =
            Function.update (Function.update x k (x k + ((-n - 1 : ℤ) : ℝ))) k
              ((Function.update x k (x k + ((-n - 1 : ℤ) : ℝ))) k + 1) := by
          ext j; by_cases hj : j = k <;> simp [hj]; ring
        have h1 := hper k (Function.update x k (x k + ((-n - 1 : ℤ) : ℝ)))
        rw [← hupd] at h1; rw [← h1, ih]
  have hfold : ∀ (s : Finset (Fin d)) (w : Fin d → ℝ),
      g (fun k ↦ if k ∈ s then Int.fract (w k) else w k) = g w := by
    intro s; induction s using Finset.induction with
    | empty => intro w; simp
    | insert a s ha ih =>
        intro w
        let w' : Fin d → ℝ := fun k ↦ if k ∈ s then Int.fract (w k) else w k
        have hupd : (fun k ↦ if k ∈ insert a s then Int.fract (w k) else w k) =
            Function.update w' a (w' a + (-⌊w a⌋ : ℤ)) := by
          ext k; by_cases hk : k = a
          · subst hk; simp [w', ha, Int.fract, sub_eq_add_neg]
          · simp [w', hk]
        rw [hupd, hshift_int a (-⌊w a⌋) w', ih]
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨M, fun x ↦ by
    rw [show g x = g (fun k ↦ Int.fract (x k)) by simpa using (hfold Finset.univ x).symm]
    exact hM (fun k ↦ Int.fract (x k)) fun k _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩

private lemma integrableOn_unitCube_of_continuous_periodic {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hper : IsScalarUnitCubePeriodic d g) : IntegrableOn g (unitCube d) := by
  obtain ⟨M, hM⟩ := continuous_periodic_bounded hg hper
  exact Measure.integrableOn_of_bounded (volume_unitCube_ne_top d) hg.aestronglyMeasurable
    (M := M) (Eventually.of_forall hM)

private lemma contDiff_one_periodic_lipschitzWith {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) (hper : IsScalarUnitCubePeriodic d g) :
    ∃ L : NNReal, LipschitzWith L g := by
  have hg_diff := hg.differentiable one_ne_zero
  obtain ⟨M, hM⟩ := continuous_periodic_bounded (hg.continuous_fderiv one_ne_zero)
    (fderiv_update_add_one_eq hper hg_diff)
  exact ⟨⟨max M 0, le_max_right M 0⟩, lipschitzWith_of_nnNorm_fderiv_le hg_diff fun x ↦
    Subtype.mk_le_mk.mpr ((hM x).trans (le_max_left M 0))⟩

private lemma mem_halfOpenUnitCube_add_smul_iff {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    x + s • Pi.single j 1 ∈ halfOpenUnitCube d ↔
      (∀ k ≠ j, x k ∈ Set.Ico (0 : ℝ) 1) ∧ x j + s ∈ Set.Ico (0 : ℝ) 1 := by
  simp only [halfOpenUnitCube, Set.mem_pi, mem_univ, forall_true_left, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine ⟨fun h ↦ ⟨fun k hk ↦ by simpa [Pi.single_eq_of_ne hk] using h k,
      by simpa [Pi.single_eq_same] using h j⟩, fun ⟨hk, hj⟩ k ↦ ?_⟩
  by_cases h : k = j
  · subst h; simpa [Pi.single_eq_same] using hj
  · simpa [Pi.single_eq_of_ne h] using hk k h

private lemma integral_translate_eq_of_mem_iff {d : ℕ} {ψ : (Fin d → ℝ) → ℝ}
    {A B : Set (Fin d → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) (v : Fin d → ℝ)
    (hmem : ∀ x, x + v ∈ B ↔ x ∈ A) : ∫ x in A, ψ (x + v) = ∫ y in B, ψ y := by
  rw [← integral_indicator hA, ← integral_indicator hB]
  have heq : (fun x ↦ B.indicator ψ (x + v)) = A.indicator (fun x ↦ ψ (x + v)) := by
    ext x; by_cases hx : x ∈ A
    · simp [indicator_of_mem hx, indicator_of_mem ((hmem x).mpr hx)]
    · simp [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx ((hmem x).mp h))]
  rw [← heq, integral_add_right_eq_self]

private lemma setIntegral_unitCube_shift_eq {d : ℕ} {ψ : (Fin d → ℝ) → ℝ}
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M)
    (hper : IsScalarUnitCubePeriodic d ψ) (j : Fin d) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ x in unitCube d, ψ (x + t • Pi.single j 1) = ∫ x in unitCube d, ψ x := by
  let Q := halfOpenUnitCube d
  have hQ_ae : Q =ᵐ[volume] unitCube d := Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ico.symm
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [← setIntegral_congr_set hQ_ae, ← setIntegral_congr_set hQ_ae]
  let Q₁ : Set (Fin d → ℝ) := Q ∩ {x | x j < 1 - t}
  let Q₂ : Set (Fin d → ℝ) := Q ∩ {x | 1 - t ≤ x j}
  let R₁ : Set (Fin d → ℝ) := Q ∩ {y | t ≤ y j}; let R₂ : Set (Fin d → ℝ) := Q ∩ {y | y j < t}
  have hQ₁ : MeasurableSet Q₁ :=
    hQ_meas.inter (measurableSet_lt (measurable_pi_apply j) measurable_const)
  have hQ₂ : MeasurableSet Q₂ :=
    hQ_meas.inter (measurableSet_le measurable_const (measurable_pi_apply j))
  have hR₁ : MeasurableSet R₁ :=
    hQ_meas.inter (measurableSet_le measurable_const (measurable_pi_apply j))
  have hR₂ : MeasurableSet R₂ :=
    hQ_meas.inter (measurableSet_lt (measurable_pi_apply j) measurable_const)
  have hQ_union : Q = Q₁ ∪ Q₂ := by
    ext x; simp only [Q₁, Q₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ (lt_or_ge (x j) (1 - t)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hR_union : Q = R₁ ∪ R₂ := by
    ext y; simp only [R₁, R₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hy ↦ (le_or_gt t (y j)).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  obtain ⟨M, hM⟩ := hψ_bdd
  have hvolQ : volume Q ≠ ⊤ := by rw [measure_congr hQ_ae]; exact volume_unitCube_ne_top d
  have hint_Q : IntegrableOn ψ Q := Measure.integrableOn_of_bounded hvolQ
    hψ_meas.aestronglyMeasurable (M := M) (Eventually.of_forall hM)
  have hint_shift : IntegrableOn (fun x ↦ ψ (x + t • Pi.single j 1)) Q :=
    Measure.integrableOn_of_bounded hvolQ
      (hψ_meas.comp (measurable_id.add_const _)).aestronglyMeasurable
      (M := M) (Eventually.of_forall fun _ ↦ hM _)
  have hcoord_shift : ∀ (s : ℝ) {P₁ P₂ : ℝ → Prop},
      (∀ u, u + s ∈ Set.Ico (0 : ℝ) 1 ∧ P₂ (u + s) ↔ u ∈ Set.Ico (0 : ℝ) 1 ∧ P₁ u) →
      ∀ x : Fin d → ℝ,
        (x + s • (Pi.single j 1 : Fin d → ℝ) ∈ Q ∧
          P₂ ((x + s • (Pi.single j 1 : Fin d → ℝ)) j)) ↔
        (x ∈ Q ∧ P₁ (x j)) := by
    intro s P₁ P₂ h1d x
    have hj_eq : (x + s • (Pi.single j 1 : Fin d → ℝ)) j = x j + s := by simp
    rw [hj_eq]
    refine ⟨fun ⟨hx, hp⟩ ↦ ?_, fun ⟨hx, hp⟩ ↦ ?_⟩
    · rw [mem_halfOpenUnitCube_add_smul_iff] at hx
      refine ⟨fun k _ ↦ ?_, ((h1d (x j)).mp ⟨hx.2, hp⟩).2⟩
      by_cases h : k = j
      · subst h; exact ((h1d (x k)).mp ⟨hx.2, hp⟩).1
      · exact hx.1 k h
    · rw [mem_halfOpenUnitCube_add_smul_iff]
      exact ⟨⟨fun k _ ↦ hx k (mem_univ k), ((h1d (x j)).mpr ⟨hx j (mem_univ j), hp⟩).1⟩,
        ((h1d (x j)).mpr ⟨hx j (mem_univ j), hp⟩).2⟩
  have hshift₁ : ∫ x in Q₁, ψ (x + t • Pi.single j 1) = ∫ y in R₁, ψ y :=
    integral_translate_eq_of_mem_iff hQ₁ hR₁ (t • Pi.single j 1)
      (hcoord_shift t (P₁ := fun u ↦ u < 1 - t) (P₂ := fun v ↦ t ≤ v) fun u ↦ by
        simp only [Set.mem_Ico]; constructor <;> intro h <;>
          exact ⟨⟨by linarith, by linarith⟩, by linarith⟩)
  have hshift₂ : ∫ x in Q₂, ψ (x + t • Pi.single j 1) = ∫ y in R₂, ψ y := by
    have hcongr : ∫ x in Q₂, ψ (x + t • Pi.single j 1) =
        ∫ x in Q₂, ψ (x + (t - 1) • Pi.single j 1) := by
      refine setIntegral_congr_fun hQ₂ fun x _ ↦ ?_
      have hupd : x + t • Pi.single j 1 =
          Function.update (x + (t - 1) • Pi.single j 1) j (x j + (t - 1) + 1) := by
        ext k; by_cases hk : k = j <;> simp [hk]; ring
      rw [hupd, show x j + (t - 1) = (x + (t - 1) • Pi.single j 1 : Fin d → ℝ) j by simp, hper j]
    rw [hcongr]
    exact integral_translate_eq_of_mem_iff hQ₂ hR₂ ((t - 1) • Pi.single j 1)
      (hcoord_shift (t - 1) (P₁ := fun u ↦ 1 - t ≤ u) (P₂ := fun v ↦ v < t) fun u ↦ by
        simp only [Set.mem_Ico]; constructor <;> intro h <;>
          exact ⟨⟨by linarith, by linarith⟩, by linarith⟩)
  have hQ_disj : Disjoint Q₁ Q₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (show _ < 1 - t from h1.2).not_ge h2.2
  have hR_disj : Disjoint R₁ R₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (show t ≤ _ from h1.2).not_gt h2.2
  nth_rw 1 [hQ_union]; rw [setIntegral_union hQ_disj hQ₂
    (hint_shift.mono_set (hQ_union ▸ subset_union_left))
    (hint_shift.mono_set (hQ_union ▸ subset_union_right)), hshift₁, hshift₂]
  nth_rw 1 [hR_union]; rw [setIntegral_union hR_disj hR₂
    (hint_Q.mono_set (hR_union ▸ subset_union_left))
    (hint_Q.mono_set (hR_union ▸ subset_union_right))]

private lemma setIntegral_unitCube_fderiv_pi_single_eq_zero {d : ℕ} {K : ℝ≥0}
    {ψ : (Fin d → ℝ) → ℝ} (hψ : LipschitzWith K ψ) (hper : IsScalarUnitCubePeriodic d ψ)
    (j : Fin d) : ∫ x in unitCube d, fderiv ℝ ψ x (Pi.single j 1) = 0 := by
  have htend := hψ.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul
    ((integrableOn_const (C := (1 : ℝ)) (volume_unitCube_ne_top d)).integrable_indicator
      (measurableSet_unitCube d)) (Pi.single j 1)
  have hind_eq : ∀ g : (Fin d → ℝ) → ℝ,
      ∫ x, g x * (unitCube d).indicator (fun _ ↦ (1 : ℝ)) x = ∫ x in unitCube d, g x := by
    intro g
    rw [show (fun x ↦ g x * (unitCube d).indicator (fun _ ↦ (1 : ℝ)) x) =
      (unitCube d).indicator g by ext x; by_cases hx : x ∈ unitCube d <;> simp [hx],
      integral_indicator (measurableSet_unitCube d)]
  simp_rw [hind_eq] at htend
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∫ x in unitCube d, t⁻¹ • (ψ (x + t • Pi.single j 1) - ψ x) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨M, hM⟩ := continuous_periodic_bounded hψ.continuous hper
    have hM' : ∀ x, |ψ x| ≤ M := fun x ↦ by simpa [Real.norm_eq_abs] using hM x
    simp only [smul_eq_mul, integral_const_mul]
    have hcont_shift : Continuous fun x ↦ ψ (x + t • Pi.single j 1) :=
      hψ.continuous.comp (continuous_id.add continuous_const)
    rw [integral_sub
      (Measure.integrableOn_of_bounded (volume_unitCube_ne_top d)
        hcont_shift.aestronglyMeasurable (M := M) (Eventually.of_forall fun _ ↦ hM _))
      (Measure.integrableOn_of_bounded (volume_unitCube_ne_top d)
        hψ.continuous.aestronglyMeasurable (M := M) (Eventually.of_forall hM)),
      setIntegral_unitCube_shift_eq hψ.continuous.measurable ⟨M, hM'⟩ hper j ht.1 ht.2,
      sub_self, mul_zero]
  have hline_zero :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  rwa [← integral_congr_ae (by
    filter_upwards [ae_restrict_of_ae hψ.ae_differentiableAt] with x hx
    exact hx.lineDeriv_eq_fderiv)]

/-- For every Lipschitz unit-cube periodic vector field $\varphi : \mathbb{R}^d \to \mathbb{R}^d$,
$\int_{(0, 1)^d} D\varphi(x)\, dx = \mathbf{0}$. -/
theorem integral_jacobianMatrix_eq_zero_of_isUnitCubePeriodic {d : ℕ}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hφ_lip : ∃ L : NNReal, LipschitzWith L φ)
    (hper : IsUnitCubePeriodic d φ) (i j : Fin d) :
    ∫ x in unitCube d, jacobianMatrix φ x i j = 0 := by
  obtain ⟨L, hL⟩ := hφ_lip; rw [integral_congr_ae (by
    filter_upwards [ae_restrict_of_ae hL.ae_differentiableAt] with x hx
    exact jacobianMatrix_entry_eq_fderiv_coord hx i j)]
  exact setIntegral_unitCube_fderiv_pi_single_eq_zero
    (lipschitzWith_coord hL i) (isUnitCubePeriodic_coord hper i) j

private lemma norm_pi_single_le_one {d : ℕ} (j : Fin d) :
    ‖(Pi.single j (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; by_cases hk : k = j <;> simp [hk]

private lemma aestronglyMeasurable_jacobianMatrix_entry {d : ℕ} {K : ℝ≥0}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) (i j : Fin d) :
    AEStronglyMeasurable (fun x ↦ jacobianMatrix φ x i j) volume := by
  have hi := lipschitzWith_coord hL i
  refine (measurable_lineDeriv (𝕜 := ℝ) (v := Pi.single j 1) hi.continuous).aestronglyMeasurable
    |>.congr ?_
  filter_upwards [hL.ae_differentiableAt, hi.ae_differentiableAt] with x hx hx_i
  rw [jacobianMatrix_entry_eq_fderiv_coord hx i j, hx_i.lineDeriv_eq_fderiv]

private lemma norm_jacobianMatrix_entry_le {d : ℕ} {K : ℝ≥0}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) (x : Fin d → ℝ) (i j : Fin d) :
    |jacobianMatrix φ x i j| ≤ K := by
  by_cases hdiff : DifferentiableAt ℝ φ x
  · have h1 := (le_opNorm (fderiv ℝ φ x) (Pi.single j 1)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_le_one j))
    have h4 : |jacobianMatrix φ x i j| ≤ ‖fderiv ℝ φ x (Pi.single j 1)‖ := by
      rw [jacobianMatrix_apply, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ i
    exact h4.trans (h1.trans (norm_fderiv_le_of_lipschitz ℝ hL))
  · simp [jacobianMatrix_apply, fderiv_zero_of_not_differentiableAt hdiff]

private lemma integrableOn_jacobianMatrix_entry {d : ℕ} {K : ℝ≥0}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) (i j : Fin d) :
    IntegrableOn (fun x ↦ jacobianMatrix φ x i j) (unitCube d) :=
  Measure.integrableOn_of_bounded (volume_unitCube_ne_top d)
    (aestronglyMeasurable_jacobianMatrix_entry hL i j) (M := K) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact norm_jacobianMatrix_entry_le hL x i j)

private lemma abs_j2Invariant_le_of_entry_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j : Fin d, |A i j| ≤ B) :
    |j2Invariant A| ≤ (1 / 2 : ℝ) * (((d : ℝ) * B) ^ 2 + (d : ℝ) ^ 2 * B ^ 2) := by
  rw [j2Invariant_def, abs_mul, abs_of_nonneg (by positivity)]
  have htr_abs : |A.trace| ≤ (d : ℝ) * B := by
    rw [Matrix.trace]; exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hA i i).trans (by simp))
  have htr2_abs : |(A * A).trace| ≤ (d : ℝ) ^ 2 * B ^ 2 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
    calc |∑ i : Fin d, ∑ j : Fin d, A i j * A j i|
        ≤ ∑ i : Fin d, |∑ j : Fin d, A i j * A j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j * A j i| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, sq]; exact mul_le_mul (hA i j) (hA j i) (abs_nonneg _) hB
      _ = (d : ℝ) ^ 2 * B ^ 2 := by simp [sq]; ring
  have hsub_abs : |A.trace ^ 2 - (A * A).trace| ≤ ((d : ℝ) * B) ^ 2 + (d : ℝ) ^ 2 * B ^ 2 :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) htr_abs 2) htr2_abs)
  nlinarith

private lemma continuous_jacobianMatrix_entry {d : ℕ} {ψ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hψ : ContDiff ℝ 2 ψ) (a b : Fin d) : Continuous (fun x ↦ jacobianMatrix ψ x a b) := by
  rw [show (fun x ↦ jacobianMatrix ψ x a b) = fun x ↦ fderiv ℝ (fun z ↦ ψ z a) x (Pi.single b 1)
    from funext fun x ↦ jacobianMatrix_entry_eq_fderiv_coord (hψ.differentiable two_ne_zero x) a b]
  exact (((contDiff_pi.mp hψ) a).continuous_fderiv two_ne_zero).clm_apply continuous_const

private lemma integral_j2Invariant_jacobianMatrix_eq_zero_of_contDiff {d : ℕ}
    {ψ : (Fin d → ℝ) → (Fin d → ℝ)} (hψ : ContDiff ℝ 2 ψ) (hper : IsUnitCubePeriodic d ψ) :
    ∫ x in unitCube d, j2Invariant (jacobianMatrix ψ x) = 0 := by
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hcoord : ∀ i : Fin d, ContDiff ℝ 2 (fun x ↦ ψ x i) := fun i ↦ (contDiff_pi.mp hψ) i
  have hper_entry : ∀ a b : Fin d, IsScalarUnitCubePeriodic d (fun x ↦ jacobianMatrix ψ x a b) :=
    fun a b k x ↦ by
      dsimp only; rw [jacobianMatrix_entry_eq_fderiv_coord (hψ_diff _) a b,
        jacobianMatrix_entry_eq_fderiv_coord (hψ_diff _) a b,
        fderiv_update_add_one_eq (fun m y ↦ congr_fun (hper m y) a)
          ((hcoord a).differentiable two_ne_zero) k x]
  have hpair : ∀ i j : Fin d, ∫ x in unitCube d,
      (jacobianMatrix ψ x i i * jacobianMatrix ψ x j j -
        jacobianMatrix ψ x i j * jacobianMatrix ψ x j i) = 0 := by
    intro i j; let ei : Fin d → ℝ := Pi.single i 1; let ej : Fin d → ℝ := Pi.single j 1
    let fi : (Fin d → ℝ) → ℝ := fun x ↦ ψ x i; let fj : (Fin d → ℝ) → ℝ := fun x ↦ ψ x j
    have hfi_c1 : ContDiff ℝ 1 fi := (hcoord i).of_le one_le_two
    have hdfj_c1 : ContDiff ℝ 1 (fderiv ℝ fj) := (hcoord j).fderiv_right (m := 1) le_rfl
    have hdfj_per := fderiv_update_add_one_eq (fun m y ↦ congr_fun (hper m y) j)
      ((hcoord j).differentiable two_ne_zero)
    have hu_c1 : ∀ w₁, ContDiff ℝ 1 (fun z ↦ fi z * fderiv ℝ fj z w₁) :=
      fun _ ↦ hfi_c1.mul (hdfj_c1.clm_apply contDiff_const)
    have hu_per : ∀ w₁, IsScalarUnitCubePeriodic d (fun z ↦ fi z * fderiv ℝ fj z w₁) :=
      fun _ m y ↦ by dsimp only [fi, fj]; rw [congr_fun (hper m y) i, hdfj_per m y]
    have haux : ∀ (w₁ : Fin d → ℝ) (k : Fin d),
        ∫ x in unitCube d, fderiv ℝ (fun z ↦ fi z * fderiv ℝ fj z w₁) x (Pi.single k 1) = 0 := by
      intro w₁ k; obtain ⟨Lu, hLu⟩ := contDiff_one_periodic_lipschitzWith (hu_c1 w₁) (hu_per w₁)
      exact setIntegral_unitCube_fderiv_pi_single_eq_zero hLu (hu_per w₁) k
    have hdiff_eq : ∀ x : Fin d → ℝ,
        fderiv ℝ (fun z ↦ fi z * fderiv ℝ fj z ej) x ei -
          fderiv ℝ (fun z ↦ fi z * fderiv ℝ fj z ei) x ej =
        jacobianMatrix ψ x i i * jacobianMatrix ψ x j j -
          jacobianMatrix ψ x i j * jacobianMatrix ψ x j i := fun x ↦ by
      have hdu := (hfi_c1.differentiable one_ne_zero x).hasFDerivAt.mul
        ((hdfj_c1.clm_apply (contDiff_const (c := ej))).differentiable one_ne_zero x).hasFDerivAt
      have hdv := (hfi_c1.differentiable one_ne_zero x).hasFDerivAt.mul
        ((hdfj_c1.clm_apply (contDiff_const (c := ei))).differentiable one_ne_zero x).hasFDerivAt
      have hdu' : fderiv ℝ (fun z ↦ fi z * fderiv ℝ fj z ej) x =
          fi x • fderiv ℝ (fun x ↦ fderiv ℝ fj x ej) x + fderiv ℝ fj x ej • fderiv ℝ fi x :=
        hdu.fderiv
      have hdv' : fderiv ℝ (fun z ↦ fi z * fderiv ℝ fj z ei) x =
          fi x • fderiv ℝ (fun x ↦ fderiv ℝ fj x ei) x + fderiv ℝ fj x ei • fderiv ℝ fi x :=
        hdv.fderiv
      have hclm : ∀ w : Fin d → ℝ,
          fderiv ℝ (fun y ↦ fderiv ℝ fj y w) x = (fderiv ℝ (fderiv ℝ fj) x).flip w := fun w ↦ by
        simpa using
          ((hdfj_c1.differentiable one_ne_zero x).hasFDerivAt.clm_apply
            (hasFDerivAt_const w x)).fderiv
      rw [hdu', hdv']
      simp only [add_apply, smul_apply, smul_eq_mul, hclm, ContinuousLinearMap.flip_apply]
      rw [((hcoord j).contDiffAt.isSymmSndFDerivAt (by simp)).eq ei ej]
      simp only [jacobianMatrix_entry_eq_fderiv_coord (hψ_diff x), fi, fj, ei, ej]; ring
    have hint_w : ∀ w₁ w₂ : Fin d → ℝ,
        IntegrableOn (fun x ↦ fderiv ℝ (fun z ↦ fi z * fderiv ℝ fj z w₁) x w₂) (unitCube d) :=
      fun w₁ w₂ ↦ integrableOn_unitCube_of_continuous_periodic
        (((hu_c1 w₁).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        (fun m y ↦ by
          rw [fderiv_update_add_one_eq (fun k z ↦ hu_per w₁ k z)
            ((hu_c1 w₁).differentiable one_ne_zero) m y])
    simp_rw [← hdiff_eq]
    rw [integral_sub (hint_w ej ei) (hint_w ei ej), haux ej i, haux ei j, sub_zero]
  have hint_minor : ∀ i j : Fin d, IntegrableOn
      (fun x ↦ jacobianMatrix ψ x i i * jacobianMatrix ψ x j j -
        jacobianMatrix ψ x i j * jacobianMatrix ψ x j i) (unitCube d) := fun i j ↦
    integrableOn_unitCube_of_continuous_periodic
      (((continuous_jacobianMatrix_entry hψ i i).mul (continuous_jacobianMatrix_entry hψ j j)).sub
        ((continuous_jacobianMatrix_entry hψ i j).mul (continuous_jacobianMatrix_entry hψ j i)))
      (fun k x ↦ by
        dsimp only [IsScalarUnitCubePeriodic] at hper_entry
        rw [hper_entry i i k x, hper_entry j j k x, hper_entry i j k x, hper_entry j i k x])
  have hmul2 : 2 * ∫ x in unitCube d, j2Invariant (jacobianMatrix ψ x) = 0 := by
    rw [← integral_const_mul]; simp_rw [two_mul_j2Invariant_eq_sum_lt, integral_const_mul]
    rw [integral_finset_sum_helper _ fun i _ ↦
      integrable_finset_sum_helper _ fun j _ ↦ hint_minor i j]
    refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [integral_finset_sum_helper _ fun j _ ↦ hint_minor i j]
    exact Finset.sum_eq_zero fun j _ ↦ hpair i j
  linarith

private noncomputable def mollifiedBump (d : ℕ) (n : ℕ) : ContDiffBump (0 : Fin d → ℝ) :=
  ⟨1 / ((n : ℝ) + 2), 2 / ((n : ℝ) + 2), by positivity,
    div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

private noncomputable def mollifiedField {d : ℕ} (φ : (Fin d → ℝ) → (Fin d → ℝ)) (n : ℕ)
    (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ((mollifiedBump d n).normed volume ⋆[lsmul ℝ ℝ, volume] fun y ↦ φ y i) x

private lemma contDiff_mollifiedField {d : ℕ} {K : ℝ≥0} {φ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hL : LipschitzWith K φ) (n : ℕ) : ContDiff ℝ 2 (mollifiedField φ n) :=
  contDiff_pi.mpr fun i ↦
    ((mollifiedBump d n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (mollifiedBump d n).contDiff_normed
      (lipschitzWith_coord hL i).continuous.locallyIntegrable (n := ⊤)).of_le (by simp)

private lemma isUnitCubePeriodic_mollifiedField {d : ℕ} {φ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hper : IsUnitCubePeriodic d φ) (n : ℕ) : IsUnitCubePeriodic d (mollifiedField φ n) := by
  intro k x; ext i; dsimp only [mollifiedField, MeasureTheory.convolution]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hsub : Function.update x k (x k + 1) - y = Function.update (x - y) k ((x - y) k + 1) := by
    ext j; by_cases hj : j = k <;> simp [hj]; ring
  dsimp only; rw [hsub, congr_fun (hper k (x - y)) i]

private lemma norm_jacobianMatrix_mollifiedField_le {d : ℕ} {K : ℝ≥0}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) (n : ℕ)
    (x : Fin d → ℝ) (i j : Fin d) : |jacobianMatrix (mollifiedField φ n) x i j| ≤ K := by
  rw [jacobianMatrix_entry_eq_fderiv_coord
    ((contDiff_mollifiedField hL n).differentiable two_ne_zero x) i j, ← Real.norm_eq_abs]
  exact ((lipschitzWith_coord hL i).norm_fderiv_normed_convolution_apply_le (μ := volume)
    (mollifiedBump d n) x (Pi.single j 1)).trans
    (mul_le_of_le_one_right (NNReal.coe_nonneg K) (norm_pi_single_le_one j))

private lemma tendsto_jacobianMatrix_mollifiedField {d : ℕ} {K : ℝ≥0}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) (i j : Fin d) :
    ∀ᵐ x ∂volume, Tendsto (fun n ↦ jacobianMatrix (mollifiedField φ n) x i j)
      atTop (𝓝 (jacobianMatrix φ x i j)) := by
  have hi := lipschitzWith_coord hL i
  have hrOut : Tendsto (fun n : ℕ ↦ (mollifiedBump d n).rOut) atTop (𝓝 0) := by
    simpa [mollifiedBump] using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : ∀ᶠ n : ℕ in atTop, (mollifiedBump d n).rOut ≤ 2 * (mollifiedBump d n).rIn :=
    Eventually.of_forall fun n ↦ by dsimp only [mollifiedBump]; ring_nf; exact le_rfl
  filter_upwards [hi.ae_tendsto_fderiv_normed_convolution_apply hrOut hratio (Pi.single j 1),
    hL.ae_differentiableAt, hi.ae_differentiableAt] with x hx_conv hx hx_i
  simp_rw [fun n ↦ jacobianMatrix_entry_eq_fderiv_coord
    ((contDiff_mollifiedField hL n).differentiable two_ne_zero x) i j,
    jacobianMatrix_entry_eq_fderiv_coord hx i j, ← hx_i.lineDeriv_eq_fderiv]; exact hx_conv

private lemma tendsto_finset_sum_helper {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma tendsto_j2Invariant_of_entry_tendsto {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A₀ : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j : Fin d, Tendsto (fun n ↦ A n i j) atTop (𝓝 (A₀ i j))) :
    Tendsto (fun n ↦ j2Invariant (A n)) atTop (𝓝 (j2Invariant A₀)) := by
  have htr : Tendsto (fun n ↦ (A n).trace) atTop (𝓝 A₀.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact tendsto_finset_sum_helper Finset.univ fun i _ ↦ hA i i
  have htr2 : Tendsto (fun n ↦ (A n * A n).trace) atTop (𝓝 (A₀ * A₀).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact tendsto_finset_sum_helper Finset.univ fun i _ ↦
      tendsto_finset_sum_helper Finset.univ fun j _ ↦ (hA i j).mul (hA j i)
  simpa only [j2Invariant_def] using ((htr.pow 2).sub htr2).const_mul (1 / 2 : ℝ)

private lemma integral_j2Invariant_jacobianMatrix_eq_zero {d : ℕ}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hφ_lip : ∃ L : NNReal, LipschitzWith L φ)
    (hper : IsUnitCubePeriodic d φ) : ∫ x in unitCube d, j2Invariant (jacobianMatrix φ x) = 0 := by
  obtain ⟨L, hL⟩ := hφ_lip; let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_restrict_unitCube d
  let B : ℝ := (1 / 2 : ℝ) * (((d : ℝ) * L) ^ 2 + (d : ℝ) ^ 2 * (L : ℝ) ^ 2)
  have haes_n : ∀ n : ℕ,
      AEStronglyMeasurable (fun x ↦ j2Invariant (jacobianMatrix (mollifiedField φ n) x)) μ := by
    intro n
    have he := fun a b ↦ continuous_jacobianMatrix_entry (contDiff_mollifiedField hL n) a b
    have hcont : Continuous (fun x ↦ j2Invariant (jacobianMatrix (mollifiedField φ n) x)) := by
      simp only [j2Invariant_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ j2Invariant (jacobianMatrix (mollifiedField φ n) x))
      atTop (𝓝 (j2Invariant (jacobianMatrix φ x))) := by
    have hall : ∀ᵐ x ∂μ, ∀ i j : Fin d,
        Tendsto (fun n ↦ jacobianMatrix (mollifiedField φ n) x i j) atTop
          (𝓝 (jacobianMatrix φ x i j)) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      exact ae_restrict_of_ae (tendsto_jacobianMatrix_mollifiedField hL i j)
    filter_upwards [hall] with x hx; exact tendsto_j2Invariant_of_entry_tendsto hx
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (Eventually.of_forall haes_n) (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_j2Invariant_le_of_entry_bound (NNReal.coe_nonneg L)
        (norm_jacobianMatrix_mollifiedField_le hL n x))
    (integrable_const B) hae_lim
  rw [show (fun n ↦ ∫ x, j2Invariant (jacobianMatrix (mollifiedField φ n) x) ∂μ) = fun _ ↦ 0 from
    funext fun n ↦ integral_j2Invariant_jacobianMatrix_eq_zero_of_contDiff
      (contDiff_mollifiedField hL n) (isUnitCubePeriodic_mollifiedField hper n)] at hdom
  simpa [μ] using tendsto_nhds_unique hdom tendsto_const_nhds

private lemma j2Invariant_add {d : ℕ} (H G : Matrix (Fin d) (Fin d) ℝ) :
    j2Invariant (H + G) = j2Invariant H + (H.trace * G.trace - (H * G).trace) + j2Invariant G := by
  have htr : (H + G).trace = H.trace + G.trace := Matrix.trace_add H G
  have hmul : ((H + G) * (H + G)).trace = (H * H).trace + 2 * (H * G).trace + (G * G).trace := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_mul_comm G H]; ring
  rw [j2Invariant_def, j2Invariant_def, j2Invariant_def, htr, hmul]; ring

private lemma entry_abs_le_sum_abs {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |H i j| ≤ ∑ a : Fin d, ∑ b : Fin d, |H a b| :=
  (Finset.single_le_sum (fun b _ ↦ abs_nonneg (H i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (H a b))
      (Finset.mem_univ i))

private lemma integrableOn_j2Invariant_add_jacobianMatrix {d : ℕ} {K : ℝ≥0}
    (H : Matrix (Fin d) (Fin d) ℝ) {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) :
    IntegrableOn (fun x ↦ j2Invariant (H + jacobianMatrix φ x)) (unitCube d) := by
  let M_H : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have haes : AEStronglyMeasurable (fun x ↦ j2Invariant (H + jacobianMatrix φ x)) volume := by
    simp only [j2Invariant_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply]
    have hae1 := fun a b : Fin d ↦ aestronglyMeasurable_jacobianMatrix_entry hL a b; fun_prop
  refine Measure.integrableOn_of_bounded (volume_unitCube_ne_top d) haes
    (M := (1 / 2 : ℝ) * (((d : ℝ) * (M_H + K)) ^ 2 + (d : ℝ) ^ 2 * (M_H + K) ^ 2))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; refine abs_j2Invariant_le_of_entry_bound (by positivity) fun i j ↦ ?_
  rw [Matrix.add_apply]; exact (abs_add_le _ _).trans (add_le_add (entry_abs_le_sum_abs H i j)
    (norm_jacobianMatrix_entry_le hL x i j))

/-- Null-Lagrangian property of $J_2$ on the unit period cell: for every matrix $\mathbf{H}$ and
every Lipschitz unit-cube periodic vector field $\varphi : \mathbb{R}^d \to \mathbb{R}^d$,
$$\int_{(0, 1)^d} J_2(\mathbf{H} + D\varphi(x))\, dx = J_2(\mathbf{H}).$$ -/
theorem integral_j2Invariant_add_jacobianMatrix_of_isUnitCubePeriodic {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) {φ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hφ_lip : ∃ L : NNReal, LipschitzWith L φ) (hper : IsUnitCubePeriodic d φ) :
    ∫ x in unitCube d, j2Invariant (H + jacobianMatrix φ x) = j2Invariant H := by
  obtain ⟨L, hL⟩ := hφ_lip
  have hint_entry := fun i j : Fin d ↦ integrableOn_jacobianMatrix_entry hL i j
  have hint_a := integrable_finset_sum_helper Finset.univ fun i _ ↦
    (hint_entry i i).const_mul (∑ k, H k k)
  have hint_b := integrable_finset_sum_helper Finset.univ fun i _ ↦
    integrable_finset_sum_helper Finset.univ fun j _ ↦ (hint_entry j i).const_mul (H i j)
  have hint_cross : IntegrableOn
      (fun x ↦ H.trace * (jacobianMatrix φ x).trace - (H * jacobianMatrix φ x).trace)
      (unitCube d) := by
    have hsub : IntegrableOn
        (fun x ↦ (∑ i, (∑ k, H k k) * jacobianMatrix φ x i i) -
          (∑ i, ∑ j, H i j * jacobianMatrix φ x j i)) (unitCube d) := hint_a.sub hint_b
    refine hsub.congr_fun (fun x _ ↦ ?_) (measurableSet_unitCube d)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  have hcross_zero : ∫ x in unitCube d,
      (H.trace * (jacobianMatrix φ x).trace - (H * jacobianMatrix φ x).trace) = 0 := by
    have hz := fun i j : Fin d ↦
      integral_jacobianMatrix_eq_zero_of_isUnitCubePeriodic ⟨L, hL⟩ hper i j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [integral_sub hint_a hint_b,
      integral_finset_sum_helper Finset.univ fun i _ ↦ (hint_entry i i).const_mul (∑ k, H k k),
      integral_finset_sum_helper Finset.univ fun i _ ↦
        integrable_finset_sum_helper Finset.univ fun j _ ↦ (hint_entry j i).const_mul (H i j),
      show (∑ i : Fin d, ∫ x in unitCube d, (∑ k : Fin d, H k k) * jacobianMatrix φ x i i) = 0
        from Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hz, mul_zero],
      show (∑ i : Fin d, ∫ x in unitCube d, ∑ j : Fin d, H i j * jacobianMatrix φ x j i) = 0
        from Finset.sum_eq_zero fun i _ ↦ by
          rw [integral_finset_sum_helper Finset.univ fun j _ ↦ (hint_entry j i).const_mul (H i j)]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hz, mul_zero], sub_self]
  have hconst : IntegrableOn (fun _ : Fin d → ℝ ↦ j2Invariant H) (unitCube d) :=
    integrableOn_const (volume_unitCube_ne_top d)
  have hint_j2 : IntegrableOn (fun x ↦ j2Invariant (jacobianMatrix φ x)) (unitCube d) := by
    simpa using integrableOn_j2Invariant_add_jacobianMatrix (0 : Matrix (Fin d) (Fin d) ℝ) hL
  calc ∫ x in unitCube d, j2Invariant (H + jacobianMatrix φ x)
      = ∫ x in unitCube d,
          (j2Invariant H +
            (H.trace * (jacobianMatrix φ x).trace - (H * jacobianMatrix φ x).trace)) +
            j2Invariant (jacobianMatrix φ x) := by
        refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ j2Invariant_add H _
    _ = (∫ x in unitCube d,
          j2Invariant H +
            (H.trace * (jacobianMatrix φ x).trace - (H * jacobianMatrix φ x).trace)) +
          ∫ x in unitCube d, j2Invariant (jacobianMatrix φ x) :=
        integral_add (hconst.add hint_cross) hint_j2
    _ = ((∫ x in unitCube d, j2Invariant H) +
          ∫ x in unitCube d,
            H.trace * (jacobianMatrix φ x).trace - (H * jacobianMatrix φ x).trace) +
          ∫ x in unitCube d, j2Invariant (jacobianMatrix φ x) := by
        rw [integral_add hconst hint_cross]
    _ = j2Invariant H := by
        rw [hcross_zero, integral_j2Invariant_jacobianMatrix_eq_zero ⟨L, hL⟩ hper]
        simp [Measure.real, volume_unitCube]

end NullLagrangian

end Papers.arxiv_2301_01870
