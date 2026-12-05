module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Faria Martins, Frank W Nijhoff, Daniel
   Riccombeni, "The Darboux-KP system as an integrable Chern-Simons multiform theory in infinite
   dimensional space", arXiv:2305.03182 (v1), https://arxiv.org/abs/2305.03182. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2305_03182.GeneratingAction

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Higher-Degree Criticality and the Generating Chern-Simons Multiform Series

This module completes Section 4 (`main.tex:475–537`) of `arXiv:2305.03182v1` on `MiwaSpace ι`
under standard Lean axioms:

* `IsCriticalDarbouxPoint`: closed-cycle `(2n + 1)`-form Chern-Simons criticality under restricted
  variations, matching `IsCriticalDarboux3Point` at `n = 1` (`isCriticalDarbouxPoint_one_iff`) and
  following from `IsDarbouxKPSolution` for every `n ≥ 1`
  (`isCriticalDarbouxPoint_of_isDarbouxKPSolution`).
* `sqPerturbField_critical_higher_not_darbouxKP`: sharp counterexample showing that for every fixed
  `n ≥ 2`, both closed-cycle `(2n + 1)`-action criticality and `\delta\mathrm{d}\mathsf{L}^{(2n+1)}`
  criticality are strictly weaker than `IsDarbouxKPSolution` (contrary to the universal phrasing in
  Section 4, `main.tex:479–481`).
* `generatingCSAction`, `generatingCSCycleAction`, `IsCriticalGeneratingCS`: the generating
  Chern-Simons multiform formal power series `\mathcal{S}_\hbar^{(\infty)}` (`main.tex:526–531`),
  its coefficient-by-coefficient restricted first variation (`generatingCSCycleAction_variation`),
  all-degree compatibility (`generatingCSCycleAction_extDeriv_variation_eq_zero`), and exact
  equivalence `IsCriticalGeneratingCS B hB ↔ IsDarbouxKPSolution B`.
-/

public section

namespace Papers.arxiv_2305_03182

open ContinuousAlternatingMap
open scoped ContDiff Manifold

section DegreeNCriticality

/-- Critical-point condition for the `(2n + 1)`-dimensional Darboux-KP Chern-Simons action under
restricted variations `\delta\boldsymbol{B} = \boldsymbol{\eta}` over all closed `(2n + 1)`-cycles.
-/
def IsCriticalDarbouxPoint {ι : Type} (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : Prop :=
  ∀ (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
    (c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).X (2 * n + 1)),
    (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d (2 * n + 1) (2 * n)).hom c' = 0 →
    HasDerivAt (fun t : ℝ ↦ (TauCeti.integrationCochain (darbouxCSForm n
      (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)))).hom c') 0 0

@[simp] theorem isCriticalDarbouxPoint_iff {ι : Type} (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) :
    IsCriticalDarbouxPoint n B hB ↔
      ∀ (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
        (c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
          SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * n + 1)),
        (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) : SSet).chainComplex
          (ModuleCat.of ℝ ℝ)).d (2 * n + 1) (2 * n)).hom c' = 0 →
        HasDerivAt (fun t : ℝ ↦ (TauCeti.integrationCochain (darbouxCSForm n
          (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)))).hom c') 0 0 := Iff.rfl

/-- At degree `n = 1`, `IsCriticalDarbouxPoint 1` coincides with `IsCriticalDarboux3Point`. -/
theorem isCriticalDarbouxPoint_one_iff {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) :
    IsCriticalDarbouxPoint 1 B hB ↔ IsCriticalDarboux3Point B hB := by
  simp_rw [isCriticalDarbouxPoint_iff, isCriticalDarboux3Point_iff, darbouxCSForm_one]

private lemma miwaSeriesCLM_eq_zero_of_injective_gs {ι : Type*} {k : ℕ}
    (u : BoundedFamily (Fin k → ι))
    (hu : ∀ idx : Fin k → ι, Function.Injective idx → u idx = 0) : miwaSeriesCLM k u = 0 := by
  classical
  ext v
  rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset u 0 v
    (Finset.univ.biUnion fun r : Fin k ↦ (v r).support)
    (fun r ↦ Finset.subset_biUnion_of_mem (fun a ↦ (v a).support) (Finset.mem_univ r)),
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  exact Finset.sum_eq_zero fun idx _ ↦ by
    by_cases hinj : Function.Injective idx
    · rw [hu idx hinj, zero_mul]
    · rw [dXiWedge_eq_zero_of_not_injective hinj 0]; simp

/-- Vanishing of the bulk `(2n + 1)`-form `darbouxVariationBulkForm n` for every Darboux-KP
solution `B` and every `n ≥ 1`. -/
theorem darbouxVariationBulkForm_eq_zero_of_isDarbouxKPSolution {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    {B η : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B)
    (hB : IsUniformlySmoothField B) (hη : IsUniformlySmoothField η) :
    darbouxVariationBulkForm n B hB η hη = 0 := by
  ext x : 1
  rw [darbouxVariationBulkForm_def]
  refine miwaSeriesCLM_eq_zero_of_injective_gs _ fun idx hinj ↦ ?_
  rw [darbouxVariationBulkLp_apply]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) ?_)
  have hne : 2 * (2 % (n + 1)) ≠ 2 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num
    · have : 2 % (n + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      omega
  have hlt : 2 * ((0 + 2) % (n + 1)) < 2 * n + 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · decide
    · rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have h12 : idx ⟨1, by omega⟩ ≠ idx ⟨2, by omega⟩ :=
    hinj.ne (Fin.ext_iff.ne.mpr (by dsimp; omega))
  have h2c : idx ⟨2, by omega⟩ ≠ idx ⟨2 * ((0 + 2) % (n + 1)), hlt⟩ :=
    hinj.ne (Fin.ext_iff.ne.mpr (by dsimp; exact hne.symm))
  have h1c : idx ⟨1, by omega⟩ ≠ idx ⟨2 * ((0 + 2) % (n + 1)), hlt⟩ :=
    hinj.ne (Fin.ext_iff.ne.mpr (by dsimp; omega))
  exact hSol.darbouxResidual_eq_zero x h2c h1c.symm h12.symm

/-- Every Darboux-KP solution is unconditionally a critical point of the `(2n + 1)`-dimensional
Chern-Simons action under restricted variations for every `n ≥ 1`. -/
theorem isCriticalDarbouxPoint_of_isDarbouxKPSolution {ι : Type} {n : ℕ} (hn : 1 ≤ n)
    {B : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B)
    (hB : IsUniformlySmoothField B) : IsCriticalDarbouxPoint n B hB := by
  intro η hη c' hc'
  have hbulk0 := darbouxVariationBulkForm_eq_zero_of_isDarbouxKPSolution hn hSol hB hη
  have hz : (TauCeti.integrationCochain (darbouxVariationBulkForm n B hB η hη :
      TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n + 1))).hom c' = 0 :=
    (TauCeti.integrationCochain_apply _ c').trans <|
      (congrArg (TauCeti.chainIntegral _) (hbulk0 :
        (darbouxVariationBulkForm n B hB η hη :
          TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n + 1)) = 0)).trans
        (TauCeti.chainIntegral_zero_form _)
  simpa [hz] using variation_darbouxCSIntegration_of_cycle n B hB η hη hc'

/-- `expDarbouxField` is a critical point of `darbouxCSAction n` for every `n ≥ 1`. -/
theorem isCriticalDarbouxPoint_expDarbouxField {n : ℕ} (hn : 1 ≤ n) :
    IsCriticalDarbouxPoint n expDarbouxField isUniformlySmoothField_expDarbouxField :=
  isCriticalDarbouxPoint_of_isDarbouxKPSolution hn isDarbouxKPSolution_expDarbouxField
    isUniformlySmoothField_expDarbouxField

end DegreeNCriticality

section StrictWeaknessHigherDegrees

/-- Uniform smoothness of the single-entry off-diagonal field `sqPerturbField`. -/
theorem isUniformlySmoothField_sqPerturbField : IsUniformlySmoothField sqPerturbField :=
  curvatureForm_sq_not_doubleZero_witness.1

private lemma darbouxResidual_sqPerturbField_eq (d r c : ℤ) (x : MiwaSpace ℤ) :
    darbouxResidual sqPerturbField d r c x =
      if d = 0 ∧ r = 1 ∧ c = 2 then Real.cos (x 0) else 0 := by
  have hquad : sqPerturbField r d x * sqPerturbField d c x = 0 := by
    simp only [sqPerturbField_def]
    split_ifs with h1 h2
    · exact absurd (h1.2.symm.trans h2.1) (by decide)
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]
  have hp : partialXi d (sqPerturbField r c) x =
      if d = 0 ∧ r = 1 ∧ c = 2 then Real.cos (x 0) else 0 := by
    by_cases hrc : r = 1 ∧ c = 2
    · have hfn : sqPerturbField r c = Real.sin ∘ miwaCoordCLM 0 :=
        funext fun y ↦ by simp [sqPerturbField_def, hrc]
      have hd : HasFDerivAt (sqPerturbField r c)
          (Real.cos (miwaCoordCLM 0 x) • miwaCoordCLM 0) x := by
        rw [hfn]
        exact (Real.hasDerivAt_sin (miwaCoordCLM 0 x)).comp_hasFDerivAt x
          (miwaCoordCLM 0).hasFDerivAt
      rw [partialXi_def, hd.fderiv, _root_.smul_apply, smul_eq_mul, miwaCoordCLM_apply]
      by_cases hd0 : d = 0
      · simp [hd0, hrc]
      · simp [hd0, hrc, miwaCoordCLM_miwaBasisVec_of_ne (Ne.symm hd0)]
    · have hfn : sqPerturbField r c = fun _ ↦ 0 :=
        funext fun y ↦ by simp [sqPerturbField_def, hrc]
      rw [hfn, partialXi_const]; simp [hrc]
  rw [darbouxResidual_def, hp, hquad, sub_zero]

private lemma bf_prod_apply_gs {α β : Type*} (s : Finset β) (f : β → BoundedFamily α) (a : α) :
    (∏ b ∈ s, f b) a = ∏ b ∈ s, f b a :=
  map_prod ({ toFun := fun g ↦ g a, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } :
    BoundedFamily α →* ℝ) f s

private lemma bf_sum_apply_gs {α β : Type*} (s : Finset β) (f : β → BoundedFamily α) (a : α) :
    (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a :=
  map_sum ({ toFun := fun g ↦ g a, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    BoundedFamily α →+ ℝ) f s

private lemma hasDerivAt_quad0 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v₀ v₁ v₂ : V) : HasDerivAt (fun t : ℝ ↦ v₀ + t • v₁ + (t ^ 2) • v₂) v₁ 0 := by
  convert ((hasDerivAt_const (0 : ℝ) v₀).add ((hasDerivAt_id (0 : ℝ)).smul_const v₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const v₂) using 1 <;> [ (ext t; simp); simp ]

private lemma hasDerivAt_finset_prod_zero {β α : Type*} [DecidableEq β] (s : Finset β)
    (F : β → ℝ → BoundedFamily α) (F₀ F' : β → BoundedFamily α)
    (hF : ∀ r ∈ s, HasDerivAt (F r) (F' r) 0 ∧ F r 0 = F₀ r) :
    HasDerivAt (fun t : ℝ ↦ ∏ r ∈ s, F r t) (∑ r ∈ s, F' r * ∏ q ∈ s.erase r, F₀ q) 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact hasDerivAt_const 0 1
  | @insert a s ha ih =>
    have haF := hF a (Finset.mem_insert_self a s)
    have ih' := ih fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)
    have hmul := haF.1.mul ih'
    have hfn : (fun t ↦ ∏ r ∈ insert a s, F r t) = fun t ↦ F a t * ∏ r ∈ s, F r t :=
      funext fun t ↦ Finset.prod_insert ha
    have hder : (F' a * ∏ r ∈ s, F r 0 + F a 0 * ∑ r ∈ s, F' r * ∏ q ∈ s.erase r, F₀ q) =
        ∑ r ∈ insert a s, F' r * ∏ q ∈ (insert a s).erase r, F₀ q := by
      have hs0 : (∏ r ∈ s, F r 0) = ∏ r ∈ s, F₀ r :=
        Finset.prod_congr rfl fun r hr ↦ (hF r (Finset.mem_insert_of_mem hr)).2
      rw [Finset.sum_insert ha, Finset.erase_insert ha, haF.2, hs0]
      congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have har : a ≠ r := (ne_of_mem_of_not_mem hr ha).symm
      rw [Finset.erase_insert_of_ne har, Finset.prod_insert fun h ↦ ha (Finset.mem_of_mem_erase h)]
      ring
    exact hfn ▸ hder ▸ hmul

/-- Strict weakness of fixed-degree multiform criticality (`n ≥ 2`): for every `n ≥ 2`,
`sqPerturbField` is a critical point of the `(2n + 1)`-dimensional Chern-Simons action AND satisfies
`\delta\mathrm{d}\mathsf{L}^{(2n+1)} = 0` at `t = 0` under all uniformly smooth variations, yet
`darbouxResidual sqPerturbField 0 1 2 0 = 1 ≠ 0` so `sqPerturbField` is not a Darboux-KP solution.
-/
theorem sqPerturbField_critical_higher_not_darbouxKP {n : ℕ} (hn : 2 ≤ n) :
    IsCriticalDarbouxPoint n sqPerturbField isUniformlySmoothField_sqPerturbField ∧
      (∀ (η : ℤ → ℤ → MiwaSpace ℤ → ℝ) (hη : IsUniformlySmoothField η) (x : MiwaSpace ℤ),
        HasDerivAt (fun t : ℝ ↦ extDeriv (darbouxCSForm n
          (fun i j y ↦ sqPerturbField i j y + t * η i j y)
          (isUniformlySmoothField_sqPerturbField.add (hη.smul t))) x) 0 0) ∧
      darbouxResidual sqPerturbField 0 1 2 0 = 1 ∧ ¬ IsDarbouxKPSolution sqPerturbField := by
  have hSq := isUniformlySmoothField_sqPerturbField
  have hCrit : IsCriticalDarbouxPoint n sqPerturbField hSq := by
    intro η hη c' hc'
    have hbulk0 : darbouxVariationBulkForm n sqPerturbField hSq η hη = 0 := by
      ext x : 1
      rw [darbouxVariationBulkForm_def]
      refine miwaSeriesCLM_eq_zero_of_injective_gs _ fun idx hinj ↦ ?_
      rw [darbouxVariationBulkLp_apply]
      by_cases h1 : idx ⟨1, by omega⟩ = 0
      · have h3 : idx ⟨3, by omega⟩ ≠ 0 :=
          h1 ▸ hinj.ne (Fin.ext_iff.ne.mpr (by dsimp; omega))
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨1, by omega⟩) ?_)
        change darbouxResidual sqPerturbField (idx ⟨3, by omega⟩) _ _ x = 0
        rw [darbouxResidual_sqPerturbField_eq, ite_eq_right_iff.mpr (by tauto)]
      · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) ?_)
        change darbouxResidual sqPerturbField (idx ⟨1, by omega⟩) _ _ x = 0
        rw [darbouxResidual_sqPerturbField_eq, ite_eq_right_iff.mpr (by tauto)]
    have hz : (TauCeti.integrationCochain (darbouxVariationBulkForm n sqPerturbField hSq η hη :
        TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ℤ) (MiwaSpace ℤ) ℝ (2 * n + 1))).hom c' = 0 :=
      (TauCeti.integrationCochain_apply _ c').trans <|
        (congrArg (TauCeti.chainIntegral _) (hbulk0 :
          (darbouxVariationBulkForm n sqPerturbField hSq η hη :
            TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ℤ) (MiwaSpace ℤ) ℝ (2 * n + 1)) = 0)).trans
          (TauCeti.chainIntegral_zero_form _)
    simpa [hz] using variation_darbouxCSIntegration_of_cycle n sqPerturbField hSq η hη hc'
  have hExt : ∀ (η : ℤ → ℤ → MiwaSpace ℤ → ℝ) (hη : IsUniformlySmoothField η) (x : MiwaSpace ℤ),
      HasDerivAt (fun t : ℝ ↦ extDeriv (darbouxCSForm n
        (fun i j y ↦ sqPerturbField i j y + t * η i j y) (hSq.add (hη.smul t))) x) 0 0 := by
    intro η hη x
    let drv (r : Fin (n + 1)) : Fin (2 * (n + 1)) := ⟨2 * r.val, by omega⟩
    let row (r : Fin (n + 1)) : Fin (2 * (n + 1)) := ⟨2 * r.val + 1, by omega⟩
    let col (r : Fin (n + 1)) : Fin (2 * (n + 1)) :=
      ⟨2 * ((r.val + 1) % (n + 1)) + 1, by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩
    let pL (F : ℤ → ℤ → MiwaSpace ℤ → ℝ) (hF : IsUniformlySmoothField F) (r : Fin (n + 1)) :=
      boundedFamilyPrecompCLM (fun idx : Fin (2 * (n + 1)) → ℤ ↦
        (idx (drv r), idx (row r), idx (col r))) (hF.partialLpLift x)
    let bL (F : ℤ → ℤ → MiwaSpace ℤ → ℝ) (hF : IsUniformlySmoothField F) (r : Fin (n + 1)) :=
      boundedFamilyPrecompCLM (fun idx : Fin (2 * (n + 1)) → ℤ ↦ (idx (row r), idx (drv r)))
        (hF.lpLift x)
    let bR (F : ℤ → ℤ → MiwaSpace ℤ → ℝ) (hF : IsUniformlySmoothField F) (r : Fin (n + 1)) :=
      boundedFamilyPrecompCLM (fun idx : Fin (2 * (n + 1)) → ℤ ↦ (idx (drv r), idx (col r)))
        (hF.lpLift x)
    let A (r : Fin (n + 1)) :=
      pL sqPerturbField hSq r - bL sqPerturbField hSq r * bR sqPerturbField hSq r
    let B₁ (r : Fin (n + 1)) := pL η hη r - bL sqPerturbField hSq r * bR η hη r -
      bL η hη r * bR sqPerturbField hSq r
    let C (r : Fin (n + 1)) := -(bL η hη r * bR η hη r)
    let F (r : Fin (n + 1)) (t : ℝ) := A r + t • B₁ r + (t ^ 2) • C r
    have hprod_deriv := hasDerivAt_finset_prod_zero (Finset.univ : Finset (Fin (n + 1))) F A B₁
      fun r _ ↦ ⟨hasDerivAt_quad0 (A r) (B₁ r) (C r), by simp [F]⟩
    have hvan : miwaSeriesCLM (2 * (n + 1))
        (∑ r : Fin (n + 1), B₁ r * ∏ q ∈ Finset.univ.erase r, A q) = 0 := by
      refine miwaSeriesCLM_eq_zero_of_injective_gs _ fun idx hinj ↦ ?_
      rw [bf_sum_apply_gs]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [boundedFamily_mul_apply, bf_prod_apply_gs]
      refine mul_eq_zero_of_right _ ?_
      have hrlt := r.isLt
      let s₀ : Fin (n + 1) := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let s₁ : Fin (n + 1) := if r.val ≤ 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hs₀r : s₀ ≠ r := by
        by_cases hr0 : r.val = 0 <;> simp [s₀, hr0, Fin.ext_iff]; omega
      have hs₁r : s₁ ≠ r := by
        by_cases hr1 : r.val ≤ 1 <;> simp [s₁, hr1, Fin.ext_iff] <;> omega
      have hs₀₁ : s₀ ≠ s₁ := by
        by_cases hr0 : r.val = 0 <;> by_cases hr1 : r.val ≤ 1 <;>
          simp [s₀, s₁, hr0, hr1, Fin.ext_iff]
      have hA_eq (q : Fin (n + 1)) :
          A q idx = darbouxResidual sqPerturbField (idx (drv q)) (idx (row q)) (idx (col q)) x := by
        simp only [A, pL, bL, bR, lp.coeFn_sub, Pi.sub_apply, boundedFamily_mul_apply,
          boundedFamilyPrecompCLM_apply, hSq.partialLpLift_apply, hSq.lpLift_apply,
          darbouxResidual_def]
      by_cases h0 : idx (drv s₀) = 0
      · have h1 : idx (drv s₁) ≠ 0 := h0 ▸ hinj.ne
          (Fin.ext_iff.ne.mpr (by intro h; dsimp [drv] at h; exact hs₀₁ (Fin.ext (by omega))))
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hs₁r, Finset.mem_univ _⟩) ?_
        rw [hA_eq, darbouxResidual_sqPerturbField_eq, ite_eq_right_iff.mpr (by tauto)]
      · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hs₀r, Finset.mem_univ _⟩) ?_
        rw [hA_eq, darbouxResidual_sqPerturbField_eq, ite_eq_right_iff.mpr (by tauto)]
    have hcomp := (miwaSeriesCLM (2 * (n + 1))).hasFDerivAt.comp_hasDerivAt 0 hprod_deriv
    rw [hvan] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [extDeriv_darbouxCSForm, darbouxTrCurvPowForm_def]
    congr 1; ext idx
    rw [darbouxTrCurvPowLp_apply, bf_prod_apply_gs]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hpd : partialXi (idx (drv r)) (fun y ↦ sqPerturbField (idx (row r)) (idx (col r)) y +
          t * η (idx (row r)) (idx (col r)) y) x =
        partialXi (idx (drv r)) (sqPerturbField (idx (row r)) (idx (col r))) x +
          t * partialXi (idx (drv r)) (η (idx (row r)) (idx (col r))) x :=
      (partialXi_add ((hSq.contDiff _ _).differentiable (by simp)).differentiableAt
        (((hη.contDiff _ _).differentiable (by simp)).differentiableAt.const_mul t) _).trans
        (congrArg (_ + ·)
          (partialXi_smul ((hη.contDiff _ _).differentiable (by simp)).differentiableAt t _))
    simp only [F, A, B₁, C, pL, bL, bR, darbouxResidual_def, lp.coeFn_add, lp.coeFn_sub,
      lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply, hSq.lpLift_apply,
      hSq.partialLpLift_apply, hη.lpLift_apply, hη.partialLpLift_apply]
    change partialXi (idx (drv r)) (fun y ↦ sqPerturbField (idx (row r)) (idx (col r)) y +
        t * η (idx (row r)) (idx (col r)) y) x - _ = _
    rw [hpd]; ring
  have hres : darbouxResidual sqPerturbField 0 1 2 0 = 1 := by
    rw [darbouxResidual_sqPerturbField_eq]; simp
  have hnotSol : ¬ IsDarbouxKPSolution sqPerturbField := fun hSol ↦ by
    have hz := hSol.darbouxResidual_eq_zero 0 (by decide : (1 : ℤ) ≠ 2)
      (by decide : (2 : ℤ) ≠ 0) (by decide : (1 : ℤ) ≠ 0)
    rw [hres] at hz; norm_num at hz
  exact ⟨hCrit, hExt, hres, hnotSol⟩

end StrictWeaknessHigherDegrees

section GeneratingChernSimonsMultiform

/-- The generating Chern-Simons multiform action formal power series
`\mathcal{S}_\hbar^{(\infty)}[\boldsymbol{B}; \mathcal{V}_\infty] =`
`\sum_{n=1}^\infty \frac{\hbar^n}{n+1} \int_{\mathcal{V}_{2n+1}} \mathsf{L}^{(2n+1)}`
(`main.tex:526–531`) evaluated along a family `V` of smooth singular `(2n + 1)`-chains. -/
noncomputable def generatingCSAction {ι : Type*} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (V : ∀ n : ℕ, TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * n + 1) →₀ ℝ) :
    PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if 1 ≤ n then darbouxCSAction n B hB (V n) / ((n : ℝ) + 1) else 0

@[simp] theorem coeff_zero_generatingCSAction {ι : Type*} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (V : ∀ n : ℕ, TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * n + 1) →₀ ℝ) :
    PowerSeries.coeff 0 (generatingCSAction B hB V) = 0 := by
  simp [generatingCSAction]

@[simp] theorem coeff_succ_generatingCSAction {ι : Type*} (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (V : ∀ k : ℕ, TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * k + 1) →₀ ℝ) :
    PowerSeries.coeff (n + 1) (generatingCSAction B hB V) =
      darbouxCSAction (n + 1) B hB (V (n + 1)) / ((n + 2 : ℝ)) := by
  rw [generatingCSAction, PowerSeries.coeff_mk]
  split_ifs with h
  · push_cast; ring
  · omega

@[simp] theorem generatingCSAction_zero_chain {ι : Type*} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) :
    generatingCSAction B hB (fun _ ↦ 0) = 0 := by
  ext n; simp [generatingCSAction]

@[simp] theorem generatingCSAction_add_chain {ι : Type*} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (V₁ V₂ : ∀ n : ℕ,
      TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * n + 1) →₀ ℝ) :
    generatingCSAction B hB (fun n ↦ V₁ n + V₂ n) =
      generatingCSAction B hB V₁ + generatingCSAction B hB V₂ := by
  ext n
  simp only [generatingCSAction, PowerSeries.coeff_mk, map_add, darbouxCSAction_add_chain]
  split_ifs <;> ring

/-- Simplicial chain-complex formulation of `\mathcal{S}_\hbar^{(\infty)}` paired against a family
`V'` of `(2n + 1)`-chains in `(smoothSingularSubcomplex ...).chainComplex`. -/
noncomputable def generatingCSCycleAction {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (V' : ∀ n : ℕ, ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * n + 1)) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    if 1 ≤ n then
      (TauCeti.integrationCochain (darbouxCSForm n B hB)).hom (V' n) / ((n : ℝ) + 1)
    else 0

theorem generatingCSCycleAction_eq_generatingCSAction {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (V' : ∀ n : ℕ, ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * n + 1)) :
    generatingCSCycleAction B hB V' = generatingCSAction B hB (fun n ↦
      (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
        SSet).chainsLinearEquivFinsupp ℝ (2 * n + 1) (V' n)) := by
  ext n
  simp only [generatingCSCycleAction, generatingCSAction, PowerSeries.coeff_mk, darbouxCSAction_def]
  split_ifs
  · exact congrArg (· / ((n : ℝ) + 1))
      (TauCeti.integrationCochain_apply
        (darbouxCSForm n B hB : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n + 1))
        (V' n))
  · rfl

@[simp] theorem coeff_zero_generatingCSCycleAction {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (V' : ∀ n : ℕ, ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * n + 1)) :
    PowerSeries.coeff 0 (generatingCSCycleAction B hB V') = 0 := by
  simp [generatingCSCycleAction]

@[simp] theorem coeff_succ_generatingCSCycleAction {ι : Type} (n : ℕ)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (V' : ∀ k : ℕ, ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * k + 1)) :
    PowerSeries.coeff (n + 1) (generatingCSCycleAction B hB V') =
      (TauCeti.integrationCochain (darbouxCSForm (n + 1) B hB)).hom (V' (n + 1)) /
        ((n + 2 : ℝ)) := by
  rw [generatingCSCycleAction, PowerSeries.coeff_mk]
  split_ifs with h
  · push_cast; ring
  · omega

/-- Coefficientwise first variation of
`\mathcal{S}_\hbar^{(\infty)}[\boldsymbol{B}; \mathcal{V}_\infty]` on closed `(2n + 1)`-cycles
`V' n`: the `(n + 1)`-st prefactor cancels `\frac{1}{n + 1}` cleanly. -/
theorem generatingCSCycleAction_variation {ι : Type} (n : ℕ) (hn : 1 ≤ n)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
    (V' : ∀ k : ℕ, ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * k + 1))
    (hV' : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).d (2 * n + 1) (2 * n)).hom (V' n) = 0) :
    HasDerivAt (fun t : ℝ ↦ PowerSeries.coeff n (generatingCSCycleAction
        (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) V'))
      ((TauCeti.integrationCochain (darbouxVariationBulkForm n B hB η hη)).hom (V' n)) 0 := by
  have hd := (variation_darbouxCSIntegration_of_cycle n B hB η hη hV').div_const ((n : ℝ) + 1)
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  have heval : (n + 1 : ℝ) *
      (TauCeti.integrationCochain (darbouxVariationBulkForm n B hB η hη)).hom (V' n) /
        ((n : ℝ) + 1) =
      (TauCeti.integrationCochain (darbouxVariationBulkForm n B hB η hη)).hom (V' n) := by
    field_simp [hpos]
  rw [heval] at hd
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [generatingCSCycleAction, PowerSeries.coeff_mk, hn]

/-- Critical-point condition for the generating Chern-Simons multiform action
`\mathcal{S}_\hbar^{(\infty)}[\boldsymbol{B}; \mathcal{V}_\infty]` over all families of closed
`(2n + 1)`-cycles `V'` (`n ≥ 1`) under restricted variations. -/
def IsCriticalGeneratingCS {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n) (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
    (V' : ∀ k : ℕ, ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * k + 1)),
    (∀ k : ℕ, (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
      SSet).chainComplex (ModuleCat.of ℝ ℝ)).d (2 * k + 1) (2 * k)).hom (V' k) = 0) →
    HasDerivAt (fun t : ℝ ↦ PowerSeries.coeff n (generatingCSCycleAction
      (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) V')) 0 0

@[simp] theorem isCriticalGeneratingCS_iff {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) :
    IsCriticalGeneratingCS B hB ↔
      ∀ (n : ℕ) (_hn : 1 ≤ n) (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
        (V' : ∀ k : ℕ, ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
          SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * k + 1)),
        (∀ k : ℕ, (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
          SSet).chainComplex (ModuleCat.of ℝ ℝ)).d (2 * k + 1) (2 * k)).hom (V' k) = 0) →
        HasDerivAt (fun t : ℝ ↦ PowerSeries.coeff n (generatingCSCycleAction
          (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) V')) 0 0 := Iff.rfl

/-- `IsCriticalGeneratingCS B hB` holds iff `IsCriticalDarbouxPoint n B hB` holds at every
degree `n ≥ 1`. -/
theorem isCriticalGeneratingCS_iff_forall_criticalPoint {ι : Type}
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    IsCriticalGeneratingCS B hB ↔ ∀ n : ℕ, 1 ≤ n → IsCriticalDarbouxPoint n B hB := by
  classical
  constructor
  · intro hCrit n hn η hη c' hc'
    let V' : ∀ k : ℕ, ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
        SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * k + 1) :=
      fun k ↦ if h : k = n then h ▸ c' else 0
    have hV' : ∀ k : ℕ, (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
        SSet).chainComplex (ModuleCat.of ℝ ℝ)).d (2 * k + 1) (2 * k)).hom (V' k) = 0 := by
      intro k; by_cases hk : k = n
      · subst hk; simpa [V'] using hc'
      · simp [V', hk]
    have hd := (hCrit n hn η hη V' hV').const_mul ((n : ℝ) + 1)
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_zero] at hd
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    have hVn : V' n = c' := by simp [V']
    simp only [generatingCSCycleAction, PowerSeries.coeff_mk, hn, ↓reduceIte, hVn]
    field_simp [hpos]
  · intro hall n hn η hη V' hV'
    have hd := (hall n hn η hη (V' n) (hV' n)).div_const ((n : ℝ) + 1)
    rw [zero_div] at hd
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [generatingCSCycleAction, PowerSeries.coeff_mk, hn]

/-- Exact equivalence (`main.tex:519–532`): when `ι` has at least `4` elements, criticality of the
generating Chern-Simons multiform action `\mathcal{S}_\hbar^{(\infty)}` is equivalent to
`IsDarbouxKPSolution B`. -/
theorem isCriticalGeneratingCS_iff_isDarbouxKPSolution {ι : Type}
    (h4 : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ∃ u : ι, u ≠ a ∧ u ≠ b ∧ u ≠ c)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    IsCriticalGeneratingCS B hB ↔ IsDarbouxKPSolution B := by
  rw [isCriticalGeneratingCS_iff_forall_criticalPoint]
  exact ⟨fun hall ↦ (isCriticalDarboux3Point_iff_isDarbouxKPSolution h4 B hB).mp
      ((isCriticalDarbouxPoint_one_iff B hB).mp (hall 1 (le_refl 1))),
    fun hSol n hn ↦ isCriticalDarbouxPoint_of_isDarbouxKPSolution hn hSol hB⟩

/-- Unconditional equivalence on `MiwaSpace ℤ`:
`IsCriticalGeneratingCS B hB ↔ IsDarbouxKPSolution B`. -/
theorem isCriticalGeneratingCS_iff_isDarbouxKPSolution_int (B : ℤ → ℤ → MiwaSpace ℤ → ℝ)
    (hB : IsUniformlySmoothField B) : IsCriticalGeneratingCS B hB ↔ IsDarbouxKPSolution B :=
  isCriticalGeneratingCS_iff_isDarbouxKPSolution (fun a b c _ _ _ ↦
    ⟨(a.natAbs + b.natAbs + c.natAbs + 1 : ℤ),
      fun h ↦ by have := congrArg Int.natAbs h; simp at this; omega,
      fun h ↦ by have := congrArg Int.natAbs h; simp at this; omega,
      fun h ↦ by have := congrArg Int.natAbs h; simp at this; omega⟩) B hB

/-- `expDarbouxField` is a critical point of the generating Chern-Simons multiform action
`\mathcal{S}_\hbar^{(\infty)}`. -/
theorem isCriticalGeneratingCS_expDarbouxField :
    IsCriticalGeneratingCS expDarbouxField isUniformlySmoothField_expDarbouxField :=
  (isCriticalGeneratingCS_iff_isDarbouxKPSolution_int _ _).mpr isDarbouxKPSolution_expDarbouxField

/-- All-degree exterior-derivative compatibility for `\mathcal{S}_\hbar^{(\infty)}`
(`main.tex:464–468, 519–532`): on any Darboux-KP solution, every degree `n ≥ 1` term satisfies
`\delta\mathrm{d}\mathsf{L}^{(2n+1)} = 0` at `t = 0`. -/
theorem generatingCSCycleAction_extDeriv_variation_eq_zero {ι : Type*}
    {B η : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B)
    (hB : IsUniformlySmoothField B) (hη : IsUniformlySmoothField η)
    (x : MiwaSpace ι) {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun t : ℝ ↦ extDeriv (darbouxCSForm n
      (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t))) x) 0 0 :=
  variation_extDeriv_darbouxCSForm_eq_zero hn hSol hB hη x

end GeneratingChernSimonsMultiform

end Papers.arxiv_2305_03182
