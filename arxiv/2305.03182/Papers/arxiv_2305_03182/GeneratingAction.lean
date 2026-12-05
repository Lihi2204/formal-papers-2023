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

public import Papers.arxiv_2305_03182.ChernSimonsVariation
public import Papers.arxiv_2305_03182.GeneratingMultiform
public import Papers.arxiv_2305_03182.HigherMultiforms

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# General `(2n + 1)`-Action Restricted First Variations on Miwa Space

Completes Sections 2–4 of `arXiv:2305.03182v1` (`main.tex:354, 464–468`) on `MiwaSpace ι` under
standard Lean axioms:
* Footnote 2 (`main.tex:354`): `extDeriv_chernSimonsForm_zero`
  (`\mathrm{d}CS_1(\boldsymbol{A}) = \mathrm{Tr}(\boldsymbol{F})`).
* Higher-order closure variation (`main.tex:464–468`): `variation_extDeriv_darbouxCSForm_eq_zero`.
* General `(2n + 1)`-form restricted first variation (`darbouxVariationBulkForm`,
  `darbouxVariationBdyForm`, `darbouxVariationBulkForm_eq_trForm_of_subset`,
  `darbouxVariationBdyForm_eq_chernSimonsBoundaryForm_of_subset`, `variation_darbouxCSForm`) and
  action variation (`darbouxCSAction`, `variation_darbouxCSAction`,
  `variation_darbouxCSIntegration_of_cycle`).
-/

public section
namespace Papers.arxiv_2305_03182
open ContinuousAlternatingMap
open scoped ContDiff Manifold

section Footnote2AndHigherClosure
variable {ι : Type*}

/-- Footnote 2 (Section 2, `main.tex:354`): in dimension `1` (`n = 0`),
`\mathrm{d}CS_1(\boldsymbol{A}) = \mathrm{Tr}(\boldsymbol{F}(\boldsymbol{A}))`. -/
theorem extDeriv_chernSimonsForm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : MatrixDiffForm E m 1} (hA : IsSmoothMatrixForm A) :
    extDeriv (chernSimonsForm 0 A) = trForm (curvatureForm A) := by
  rw [extDeriv_chernSimonsForm hA 0, wedgePowMat_one]

private lemma prod_sub_smul_poly {α β : Type*} (s : Finset β)
    (P Q : β → BoundedFamily α) :
    ∃ C : ℕ → BoundedFamily α,
      ∀ t : ℝ, ∏ r ∈ s, (P r - t • Q r) = ∑ k ∈ Finset.range (s.card + 1), (t ^ k) • C k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, fun t ↦ by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨C, hC⟩
    refine ⟨fun k ↦ (if k ≤ s.card then P a * C k else 0) -
        (if 1 ≤ k then Q a * C (k - 1) else 0), fun t ↦ ?_⟩
    have h1 (k : ℕ) : (t ^ k) • C k * (P a - t • Q a) =
        (t ^ k) • (P a * C k) - (t ^ k) • (t • (Q a * C k)) := by
      rw [mul_sub, smul_mul_assoc, smul_mul_assoc, mul_comm (C k) (P a), mul_smul_comm,
        mul_comm (C k) (Q a)]
    have hsplit1 : (∑ k ∈ Finset.range (s.card + 1), (t ^ k) • (P a * C k)) =
        ∑ k ∈ Finset.range (s.card + 2),
          (t ^ k) • (if k ≤ s.card then P a * C k else 0) := by
      symm
      rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        smul_zero, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp hk) h]
    have hsplit2 : (∑ k ∈ Finset.range (s.card + 1), (t ^ k) • (t • (Q a * C k))) =
        ∑ k ∈ Finset.range (s.card + 2),
          (t ^ k) • (if 1 ≤ k then Q a * C (k - 1) else 0) := by
      symm
      rw [Finset.sum_range_succ', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        smul_zero, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [smul_smul, mul_comm (t ^ k) t, ← pow_succ']
    rw [Finset.prod_insert ha, hC t, Finset.card_insert_of_notMem ha,
      mul_comm (P a - t • Q a), Finset.sum_mul]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, hsplit1, hsplit2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub]

/-- Compatibility of exterior-derivative multiform EL equations across all odd degrees `n ≥ 1`
(`main.tex:464–468`): for any Darboux-KP solution `B` and variation `\eta`,
`\delta\mathrm{d}\mathsf{L}^{(2n+1)} = 0` at `t = 0`. -/
theorem variation_extDeriv_darbouxCSForm_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {B η : ι → ι → MiwaSpace ι → ℝ} (hSol : IsDarbouxKPSolution B)
    (hB : IsUniformlySmoothField B) (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    HasDerivAt (fun t : ℝ ↦ extDeriv (darbouxCSForm n
      (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t))) x) 0 0 := by
  let P (r : Fin (n + 1)) : BoundedFamily (Fin (2 * (n + 1)) → ι) :=
    let drv : Fin (2 * (n + 1)) := ⟨2 * r.val, by omega⟩
    let row : Fin (2 * (n + 1)) := ⟨2 * r.val + 1, by omega⟩
    let col : Fin (2 * (n + 1)) := ⟨2 * ((r.val + 1) % (n + 1)) + 1,
      by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩
    boundedFamilyPrecompCLM (fun idx ↦ (idx drv, idx row, idx col)) (hη.partialLpLift x) -
      boundedFamilyPrecompCLM (fun idx ↦ (idx row, idx drv)) (hB.lpLift x) *
        boundedFamilyPrecompCLM (fun idx ↦ (idx drv, idx col)) (hη.lpLift x) -
      boundedFamilyPrecompCLM (fun idx ↦ (idx row, idx drv)) (hη.lpLift x) *
        boundedFamilyPrecompCLM (fun idx ↦ (idx drv, idx col)) (hB.lpLift x)
  let Q (r : Fin (n + 1)) : BoundedFamily (Fin (2 * (n + 1)) → ι) :=
    let drv : Fin (2 * (n + 1)) := ⟨2 * r.val, by omega⟩
    let row : Fin (2 * (n + 1)) := ⟨2 * r.val + 1, by omega⟩
    let col : Fin (2 * (n + 1)) := ⟨2 * ((r.val + 1) % (n + 1)) + 1,
      by have := Nat.mod_lt (r.val + 1) (Fin.pos r); omega⟩
    boundedFamilyPrecompCLM (fun idx ↦ (idx row, idx drv)) (hη.lpLift x) *
      boundedFamilyPrecompCLM (fun idx ↦ (idx drv, idx col)) (hη.lpLift x)
  rcases prod_sub_smul_poly (Finset.univ : Finset (Fin (n + 1))) P Q with ⟨C, hC⟩
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 2),
      (t ^ (n + 1 + k)) • miwaSeriesCLM (2 * (n + 1)) (C k)) 0 0 := by
    rw [show (0 : MiwaSpace ι [⋀^Fin (2 * (n + 1))]→L[ℝ] ℝ) =
        ∑ _k ∈ Finset.range (n + 2), 0 from by simp]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1 + k)) 0 0 := by
      convert hasDerivAt_pow (n + 1 + k) (0 : ℝ) using 1
      rw [zero_pow (by omega), mul_zero]
    simpa only [zero_smul] using hpow.smul_const (miwaSeriesCLM (2 * (n + 1)) (C k))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [extDeriv_darbouxCSForm_perturbation_pow hn hSol hB hη t x]
  change (t ^ (n + 1)) • miwaSeriesCLM (2 * (n + 1)) (∏ r, (P r - t • Q r)) = _
  rw [hC t, _root_.map_sum, Finset.smul_sum]
  exact Finset.sum_congr (by simp) fun k _ ↦ by rw [map_smul, smul_smul, ← pow_add]
end Footnote2AndHigherClosure

section RestrictedVariationGeneral
variable {ι : Type*}

private def csColIdxG (n : ℕ) (s : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * ((s.val + 1) % (n + 1)),
    by have := Nat.mod_lt (s.val + 1) (by positivity : 0 < n + 1); omega⟩

/-- `\ell^\infty` coefficient family for
`\mathrm{Tr}(\boldsymbol{\eta}\wedge\boldsymbol{F}_B^{\wedge n})`. -/
noncomputable def darbouxVariationBulkLp (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) : BoundedFamily (Fin (2 * n + 1) → ι) :=
  boundedFamilyPrecompCLM (fun idx : Fin (2 * n + 1) → ι ↦ (idx 0, idx (csColIdxG n 0)))
      (hη.lpLift x) *
    ∏ r : Fin n,
      (let drv : Fin (2 * n + 1) := ⟨2 * r.val + 1, by omega⟩
       let row : Fin (2 * n + 1) := ⟨2 * r.val + 2, by omega⟩
       let col : Fin (2 * n + 1) := csColIdxG n r.succ
       boundedFamilyPrecompCLM (fun idx : Fin (2 * n + 1) → ι ↦ (idx drv, idx row, idx col))
         (hB.partialLpLift x) -
       boundedFamilyPrecompCLM (fun idx : Fin (2 * n + 1) → ι ↦ (idx row, idx drv))
         (hB.lpLift x) *
       boundedFamilyPrecompCLM (fun idx : Fin (2 * n + 1) → ι ↦ (idx drv, idx col))
         (hB.lpLift x))

@[simp] theorem darbouxVariationBulkLp_apply (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) (idx : Fin (2 * n + 1) → ι) :
    darbouxVariationBulkLp n B hB η hη x idx =
      η (idx 0) (idx ⟨2 * (1 % (n + 1)),
          by have := Nat.mod_lt 1 (by positivity : 0 < n + 1); omega⟩) x *
        ∏ r : Fin n, darbouxResidual B (idx ⟨2 * r.val + 1, by omega⟩)
          (idx ⟨2 * r.val + 2, by omega⟩) (idx ⟨2 * ((r.val + 2) % (n + 1)),
            by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩) x := by
  have hprod : ∀ f : Fin n → BoundedFamily (Fin (2 * n + 1) → ι),
      (∏ r : Fin n, f r) idx = ∏ r : Fin n, f r idx :=
    fun f ↦ map_prod ({ toFun := fun g ↦ g idx, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } :
      BoundedFamily (Fin (2 * n + 1) → ι) →* ℝ) f Finset.univ
  simp only [darbouxVariationBulkLp, boundedFamily_mul_apply, hprod, boundedFamilyPrecompCLM_apply,
    hη.lpLift_apply, lp.coeFn_sub, Pi.sub_apply, hB.partialLpLift_apply, hB.lpLift_apply,
    csColIdxG, Fin.val_zero, zero_add, Fin.val_succ, darbouxResidual_def]

theorem contDiff_darbouxVariationBulkLp (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) : ContDiff ℝ ∞ (darbouxVariationBulkLp n B hB η hη) := by
  let cdL {F : ι → ι → MiwaSpace ι → ℝ} (hF : IsUniformlySmoothField F)
      (g : (Fin (2 * n + 1) → ι) → ι × ι) :
      ContDiff ℝ ∞ fun x ↦ boundedFamilyPrecompCLM g (hF.lpLift x) :=
    (boundedFamilyPrecompCLM g).contDiff.comp hF.contDiff_lpLift
  let cdP (g : (Fin (2 * n + 1) → ι) → ι × ι × ι) :
      ContDiff ℝ ∞ fun x ↦ boundedFamilyPrecompCLM g (hB.partialLpLift x) :=
    (boundedFamilyPrecompCLM g).contDiff.comp hB.contDiff_partialLpLift
  exact (cdL hη _).mul (contDiff_prod fun _ _ ↦ (cdP _).sub ((cdL hB _).mul (cdL hB _)))

/-- Infinite-dimensional bulk `(2n + 1)`-form
`\mathrm{Tr}(\boldsymbol{\eta}\wedge\boldsymbol{F}_B^{\wedge n})` on `MiwaSpace ι`. -/
noncomputable def darbouxVariationBulkForm (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    MiwaSpace ι [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ :=
  miwaSeriesCLM (2 * n + 1) (darbouxVariationBulkLp n B hB η hη x)

theorem darbouxVariationBulkForm_def (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    darbouxVariationBulkForm n B hB η hη x =
      miwaSeriesCLM (2 * n + 1) (darbouxVariationBulkLp n B hB η hη x) := by rfl

theorem contDiff_darbouxVariationBulkForm (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) : ContDiff ℝ ∞ (darbouxVariationBulkForm n B hB η hη) :=
  (miwaSeriesCLM (2 * n + 1)).contDiff.comp (contDiff_darbouxVariationBulkLp n B hB η hη)

private def bdyHeadCol (k : ℕ) (j : Fin (k + 1)) : Fin (2 * (k + 1)) :=
  if hj : 0 < j.val then ⟨2, by have := j.isLt; omega⟩ else ⟨1, by omega⟩

private def bdyMidRow (k : ℕ) (j : Fin (k + 1)) : Fin (2 * (k + 1)) :=
  ⟨2 * j.val + 1, by have := j.isLt; omega⟩

private def bdyMidCol (k : ℕ) (j : Fin (k + 1)) : Fin (2 * (k + 1)) :=
  if hj : j.val < k then ⟨2 * j.val + 3, by omega⟩ else 0

private def bdyFDrv (k : ℕ) (j : Fin (k + 1)) (r : Fin k) : Fin (2 * (k + 1)) :=
  if r.val < j.val then ⟨2 * r.val + 1, by have := r.isLt; omega⟩
  else ⟨2 * r.val + 2, by have := r.isLt; omega⟩

private def bdyFRow (k : ℕ) (j : Fin (k + 1)) (r : Fin k) : Fin (2 * (k + 1)) :=
  if r.val < j.val then ⟨2 * r.val + 2, by have := r.isLt; omega⟩
  else ⟨2 * r.val + 3, by have := r.isLt; omega⟩

private def bdyFCol (k : ℕ) (j : Fin (k + 1)) (r : Fin k) : Fin (2 * (k + 1)) :=
  if hr : r.val < j.val then
    if hrs : r.val + 1 < j.val then ⟨2 * r.val + 4, by have := j.isLt; omega⟩
    else bdyMidRow k j
  else
    if hrk : r.val + 1 < k then ⟨2 * r.val + 5, by omega⟩ else 0

private noncomputable def bdyFFactor {ι : Type*} (k : ℕ) (j : Fin (k + 1))
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (x : MiwaSpace ι)
    (r : Fin k) (b : Bool) : BoundedFamily (Fin (2 * (k + 1)) → ι) :=
  if b then
    -(boundedFamilyPrecompCLM
        (fun idx : Fin (2 * (k + 1)) → ι ↦ (idx (bdyFRow k j r), idx (bdyFDrv k j r)))
        (hB.lpLift x) *
      boundedFamilyPrecompCLM
        (fun idx : Fin (2 * (k + 1)) → ι ↦ (idx (bdyFDrv k j r), idx (bdyFCol k j r)))
        (hB.lpLift x))
  else
    boundedFamilyPrecompCLM
      (fun idx : Fin (2 * (k + 1)) → ι ↦
        (idx (bdyFDrv k j r), idx (bdyFRow k j r), idx (bdyFCol k j r)))
      (hB.partialLpLift x)

private lemma contDiff_bdyFFactor {ι : Type*} (k : ℕ) (j : Fin (k + 1))
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (r : Fin k) (b : Bool) :
    ContDiff ℝ ∞ (fun x ↦ bdyFFactor k j B hB x r b) := by
  cases b
  · exact (boundedFamilyPrecompCLM
      (fun idx : Fin (2 * (k + 1)) → ι ↦
        (idx (bdyFDrv k j r), idx (bdyFRow k j r), idx (bdyFCol k j r)))).contDiff.comp
      hB.contDiff_partialLpLift
  · exact (((boundedFamilyPrecompCLM
        (fun idx : Fin (2 * (k + 1)) → ι ↦
          (idx (bdyFRow k j r), idx (bdyFDrv k j r)))).contDiff.comp hB.contDiff_lpLift).mul
      ((boundedFamilyPrecompCLM
        (fun idx : Fin (2 * (k + 1)) → ι ↦
          (idx (bdyFDrv k j r), idx (bdyFCol k j r)))).contDiff.comp hB.contDiff_lpLift)).neg

/-- `\ell^\infty` coefficient family for the `(2n)`-form boundary term
`\Theta_{2n}(\boldsymbol{B}, \boldsymbol{\eta})` on `MiwaSpace ι`. -/
noncomputable def darbouxVariationBdyLp (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) : BoundedFamily (Fin (2 * n) → ι) :=
  match n with
  | 0 => 0
  | k + 1 =>
    ∑ j : Fin (k + 1), ∑ w : Fin k → Bool,
      (-((k + 2 : ℝ) / (2 + (k : ℝ) +
          ((Finset.univ.filter fun r : Fin k ↦ w r = true).card : ℝ)))) •
        (boundedFamilyPrecompCLM (fun idx : Fin (2 * (k + 1)) → ι ↦
            (idx 0, idx (bdyHeadCol k j))) (hB.lpLift x) *
          boundedFamilyPrecompCLM (fun idx : Fin (2 * (k + 1)) → ι ↦
            (idx (bdyMidRow k j), idx (bdyMidCol k j))) (hη.lpLift x) *
          ∏ r : Fin k, bdyFFactor k j B hB x r (w r))

private lemma bf_prod_applyG {α β : Type*} (s : Finset β) (f : β → BoundedFamily α) (a : α) :
    (∏ b ∈ s, f b) a = ∏ b ∈ s, f b a :=
  map_prod ({ toFun := fun g ↦ g a, map_one' := rfl, map_mul' := fun _ _ ↦ rfl } :
    BoundedFamily α →* ℝ) f s

private lemma bf_sum_applyG {α β : Type*} (s : Finset β) (f : β → BoundedFamily α) (a : α) :
    (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a :=
  map_sum ({ toFun := fun g ↦ g a, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    BoundedFamily α →+ ℝ) f s

private lemma bdyFFactor_applyG {ι : Type*} (k : ℕ) (j : Fin (k + 1))
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (x : MiwaSpace ι)
    (r : Fin k) (b : Bool) (idx : Fin (2 * (k + 1)) → ι) :
    bdyFFactor k j B hB x r b idx =
      if b then
        -(B (idx (bdyFRow k j r)) (idx (bdyFDrv k j r)) x *
          B (idx (bdyFDrv k j r)) (idx (bdyFCol k j r)) x)
      else
        partialXi (idx (bdyFDrv k j r)) (B (idx (bdyFRow k j r)) (idx (bdyFCol k j r))) x := by
  cases b <;> simp only [bdyFFactor, Bool.false_eq_true, ↓reduceIte, lp.coeFn_neg, Pi.neg_apply,
    boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply, hB.lpLift_apply,
    hB.partialLpLift_apply]

private lemma darbouxVariationBdyLp_succ_apply (k : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) (idx : Fin (2 * (k + 1)) → ι) :
    darbouxVariationBdyLp (k + 1) B hB η hη x idx =
      ∑ j : Fin (k + 1), ∑ w : Fin k → Bool,
        (-((k + 2 : ℝ) / (2 + (k : ℝ) +
            ((Finset.univ.filter fun r : Fin k ↦ w r = true).card : ℝ)))) *
          (B (idx 0) (idx (bdyHeadCol k j)) x *
            η (idx (bdyMidRow k j)) (idx (bdyMidCol k j)) x *
            ∏ r : Fin k, bdyFFactor k j B hB x r (w r) idx) := by
  simp only [darbouxVariationBdyLp, bf_sum_applyG, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    boundedFamily_mul_apply, bf_prod_applyG, boundedFamilyPrecompCLM_apply, hB.lpLift_apply,
    hη.lpLift_apply]

theorem contDiff_darbouxVariationBdyLp (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) : ContDiff ℝ ∞ (darbouxVariationBdyLp n B hB η hη) := by
  cases n with
  | zero => exact contDiff_const
  | succ k =>
    refine ContDiff.sum fun j _ ↦ ContDiff.sum fun w _ ↦ ?_
    exact ((((boundedFamilyPrecompCLM _).contDiff.comp hB.contDiff_lpLift).mul
      ((boundedFamilyPrecompCLM _).contDiff.comp hη.contDiff_lpLift)).mul
      (contDiff_prod fun r _ ↦ contDiff_bdyFFactor k j B hB r (w r))).const_smul _

/-- Infinite-dimensional boundary `(2n)`-form `\Theta_{2n}(\boldsymbol{B}, \boldsymbol{\eta})`
on `MiwaSpace ι`. -/
noncomputable def darbouxVariationBdyForm (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
  miwaSeriesCLM (2 * n) (darbouxVariationBdyLp n B hB η hη x)

theorem darbouxVariationBdyForm_def (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    darbouxVariationBdyForm n B hB η hη x =
      miwaSeriesCLM (2 * n) (darbouxVariationBdyLp n B hB η hη x) := by rfl

theorem contDiff_darbouxVariationBdyForm (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) : ContDiff ℝ ∞ (darbouxVariationBdyForm n B hB η hη) :=
  (miwaSeriesCLM (2 * n)).contDiff.comp (contDiff_darbouxVariationBdyLp n B hB η hη)

theorem darbouxVariationBdyForm_zero (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η) :
    darbouxVariationBdyForm 0 B hB η hη = 0 := by
  ext x v; simp [darbouxVariationBdyForm, darbouxVariationBdyLp]

end RestrictedVariationGeneral

section RangeProjectionHelpers
variable {ι : Type*}

private lemma miwaSeriesCLM_range [DecidableEq ι] {k m : ℕ} (e : Fin m ↪ ι)
    (t : BoundedFamily (Fin k → ι)) (x : MiwaSpace ι) (v : Fin k → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    miwaSeriesCLM k t v = ∑ α : Fin k → Fin m, t (e ∘ α) * dXiWedge k (e ∘ α) x v := by
  rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset t x v (Finset.image e Finset.univ) hv]
  have himg : Finset.image (fun α : Fin k → Fin m ↦ e ∘ α) Finset.univ =
      Fintype.piFinset (fun _ : Fin k ↦ Finset.image e Finset.univ) := by
    ext idx; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun ⟨α, hα⟩ r ↦ ⟨α r, congrFun hα r⟩,
      fun h ↦ ⟨fun r ↦ (h r).choose, funext fun r ↦ (h r).choose_spec⟩⟩
  rw [← himg, Finset.sum_image]; exact fun _ _ _ _ h ↦ funext fun r ↦ e.injective (congrFun h r)

private lemma dXiWedge_castG {k₁ k₂ : ℕ} (h : k₁ = k₂) (idx : Fin k₁ → ι) (x : MiwaSpace ι)
    (v : Fin k₂ → MiwaSpace ι) :
    dXiWedge k₁ idx x (v ∘ Fin.cast h) = dXiWedge k₂ (idx ∘ Fin.cast h.symm) x v := by subst h; rfl

private lemma wedge_dXiWedgeG (k l : ℕ) (idx : Fin k → ι) (jdx : Fin l → ι) (x : MiwaSpace ι) :
    (dXiWedge k idx x).wedge (dXiWedge l jdx x) = dXiWedge (k + l) (Fin.append idx jdx) x := by
  apply AltAlgebra.of_injective (k + l); rw [← AltAlgebra.of_mul_of]
  have hcast : ∀ {a b : ℕ} (h : a = b) (u : Fin a → ι),
      AltAlgebra.of a (dXiWedge a u x) = AltAlgebra.of b (dXiWedge b (u ∘ Fin.cast h.symm) x) := by
    intro _ _ h _; subst h; rfl
  induction k with
  | zero =>
    rw [dXiWedge_zero, ← AltAlgebra.one_eq_of_zero, one_mul, Fin.append_left_nil idx jdx rfl]
    exact hcast (Nat.zero_add l).symm _
  | succ k ih =>
    have hcomp : Fin.cons (idx 0) (Fin.append (fun m ↦ idx m.succ) jdx) ∘
        Fin.cast (Nat.add_right_comm k 1 l) = Fin.append idx jdx := by
      rw [← Fin.append_cons]; exact congrArg (Fin.append · jdx) (funext (Fin.cases rfl fun _ ↦ rfl))
    rw [dXiWedge_succ k idx x, AltAlgebra.of_domDomCongr (Nat.add_comm 1 k), ← AltAlgebra.of_mul_of,
      mul_assoc, ih, AltAlgebra.of_mul_of, ← AltAlgebra.of_domDomCongr (Nat.add_comm 1 (k + l)),
      show domDomCongr (finCongr (Nat.add_comm 1 (k + l))) ((dXi (idx 0) x).wedge
        (dXiWedge (k + l) (Fin.append (fun m ↦ idx m.succ) jdx) x)) = dXiWedge (k + l + 1)
          (Fin.cons (idx 0) (Fin.append (fun m ↦ idx m.succ) jdx)) x from by
        rw [dXiWedge_succ]; simp only [Fin.cons_zero, Fin.cons_succ],
      hcast (Nat.add_right_comm k 1 l).symm, hcomp]

private def pairFin2G (α : Type*) : α × α ≃ (Fin 2 → α) where
  toFun p := ![p.1, p.2]; invFun f := (f 0, f 1)
  left_inv _ := rfl; right_inv f := funext fun m ↦ by fin_cases m <;> rfl

private lemma pairFin2G_apply {α : Type*} (p : α × α) : pairFin2G α p = ![p.1, p.2] := rfl

private lemma sum_perm2_sign (g : Fin 2 → Fin 2 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℝ) * g (σ 0) (σ 1) = g 0 1 - g 1 0 := by
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := 0)).symm, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp only [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), Equiv.Perm.decomposeFin'_symm,
    Equiv.Perm.decomposeFin'Symm_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
    Equiv.Perm.decomposeFin'Symm_succ, Equiv.Perm.sign_decomposeFin'Symm, map_one, Fin.succAbove]
  norm_num; ring

private lemma dXi_eq_constG (p : ι) : dXi p = fun _ ↦ dXi p 0 := funext fun _ ↦ by ext v; simp

private lemma extDeriv_smul_dXi_rangeG [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    {f : MiwaSpace ι → ℝ} {x : MiwaSpace ι} (hf : DifferentiableAt ℝ f x) (p : ι)
    {v : Fin 2 → MiwaSpace ι} (hv : (v 0).support ∪ (v 1).support ⊆ Finset.image e Finset.univ) :
    extDeriv (fun y ↦ f y • dXi p y) x v =
      ∑ r : Fin m, partialXi (e r) f x * dXiWedge 2 ![e r, p] x v := by
  let S := Finset.image e Finset.univ
  have hp (i : Fin 2) (hr : (v i).support ⊆ S) :
      fderiv ℝ (fun y ↦ (f y • dXi p y) (i.removeNth v)) x (v i) =
        (∑ j ∈ S, partialXi j f x * v i j) * i.removeNth v 0 p := by
    rw [show (fun y ↦ (f y • dXi p y) (i.removeNth v)) = (i.removeNth v 0 p) • f from
        funext fun y ↦ by simp [ContinuousAlternatingMap.smul_apply, dXi_apply, mul_comm],
      (hf.hasFDerivAt.const_smul _).fderiv, _root_.smul_apply, smul_eq_mul,
      fderiv_apply_eq_sum_partialXi, Finsupp.sum, Finset.sum_subset hr fun _ _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, zero_mul], Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdw (j : ι) : dXiWedge 2 ![j, p] x v = v 0 j * v 1 p - v 1 j * v 0 p := by
    rw [dXiWedge_apply]; simp_rw [Fin.prod_univ_two]
    exact sum_perm2_sign fun a b ↦ v a j * v b p
  rw [extDeriv_apply (hf.fun_smul ((dXi_eq_constG p).symm ▸ differentiableAt_const _)) v,
    Fin.sum_univ_two, ← Finset.sum_image (f := fun j ↦ partialXi j f x * dXiWedge 2 ![j, p] x v)
      fun _ _ _ _ h ↦ e.injective h]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    hp 0 (Finset.subset_union_left.trans hv), hp 1 (Finset.subset_union_right.trans hv), hdw,
    Fin.removeNth_apply, Fin.succAbove, mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
    ← Finset.sum_mul]; norm_num; ring

private noncomputable def deformedCurvCompG (B : ι → ι → MiwaSpace ι → ℝ) (lam : ℝ)
    (a b c : ι) (x : MiwaSpace ι) : ℝ :=
  lam * partialXi a (B b c) x - lam ^ 2 * (B b a x * B a c x)

private noncomputable def rangeProjG {m : ℕ} (e : Fin m ↪ ι) : MiwaSpace ι →L[ℝ] MiwaSpace ι :=
  ∑ r : Fin m, (miwaCoordCLM (e r)).smulRight (miwaBasisVec (e r))

private lemma rangeProjG_apply_coord {m : ℕ} (e : Fin m ↪ ι) (u : MiwaSpace ι) (s : Fin m) :
    rangeProjG e u (e s) = u (e s) := by
  classical
  rw [rangeProjG, _root_.sum_apply, ← Finsupp.applyAddHom_apply, _root_.map_sum,
    Finset.sum_eq_single s (fun r _ hr ↦ by simp [miwaBasisVec_apply_of_ne (e.injective.ne hr)])
      (fun h ↦ absurd (Finset.mem_univ s) h)]
  simp [miwaBasisVec_apply_self]

private lemma rangeProjG_support [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι) (u : MiwaSpace ι) :
    (rangeProjG e u).support ⊆ Finset.image e Finset.univ := by
  intro i hi; by_contra hni; apply Finsupp.mem_support_iff.mp hi
  rw [rangeProjG, _root_.sum_apply, ← Finsupp.applyAddHom_apply, _root_.map_sum]
  exact Finset.sum_eq_zero fun r _ ↦ by
    simp [miwaBasisVec_apply_of_ne (fun h ↦ hni (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h⟩))]

private lemma rangeProjG_eq_self [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι) {u : MiwaSpace ι}
    (hu : u.support ⊆ Finset.image e Finset.univ) : rangeProjG e u = u := by
  ext i; by_cases hi : i ∈ Finset.image e Finset.univ
  · rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; exact rangeProjG_apply_coord e u r
  · rw [Finsupp.notMem_support_iff.mp fun h ↦ hi (rangeProjG_support e u h),
      Finsupp.notMem_support_iff.mp fun h ↦ hi (hu h)]

private def MatrixOnRangeG {m k : ℕ} (e : Fin m ↪ ι) (M : MatrixDiffForm (MiwaSpace ι) m k)
    (x : MiwaSpace ι) (K : (Fin k → Fin m) → Fin m → Fin m → ℝ) : Prop :=
  ∀ a b, (M a b x).compContinuousLinearMap (rangeProjG e) =
    ∑ α : Fin k → Fin m, K α a b • dXiWedge k (e ∘ α) x

private lemma wedge_sum_dXiWedgeG {k l m : ℕ} (e : Fin m ↪ ι) (x : MiwaSpace ι)
    (c₁ : (Fin k → Fin m) → ℝ) (c₂ : (Fin l → Fin m) → ℝ) :
    (∑ α : Fin k → Fin m, c₁ α • dXiWedge k (e ∘ α) x).wedge
        (∑ β : Fin l → Fin m, c₂ β • dXiWedge l (e ∘ β) x) =
      ∑ γ : Fin (k + l) → Fin m,
        (c₁ (γ ∘ Fin.castAdd l) * c₂ (γ ∘ Fin.natAdd k)) • dXiWedge (k + l) (e ∘ γ) x := by
  let W := pairedWedgeCLM (E := MiwaSpace ι) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ)
    (k := k) (l := l) (ContinuousLinearMap.mul ℝ ℝ)
  have hcomp (α : Fin k → Fin m) (β : Fin l → Fin m) :
      e ∘ Fin.append α β = Fin.append (e ∘ α) (e ∘ β) :=
    funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  rw [wedge_def, ← pairedWedgeCLM_apply]; change W _ _ = _
  rw [map_sum W, _root_.sum_apply]
  simp_rw [map_smul, _root_.smul_apply, _root_.map_sum, Finset.smul_sum, map_smul, smul_smul,
    show ∀ α β, W (dXiWedge k (e ∘ α) x) (dXiWedge l (e ∘ β) x) =
      dXiWedge (k + l) (e ∘ Fin.append α β) x from fun α β ↦ by
      simp only [W, pairedWedgeCLM_apply, ← wedge_def, wedge_dXiWedgeG, hcomp]]
  let eApp : (Fin k → Fin m) × (Fin l → Fin m) ≃ (Fin (k + l) → Fin m) :=
    { toFun := fun q ↦ Fin.append q.1 q.2, invFun := fun γ ↦ (γ ∘ Fin.castAdd l, γ ∘ Fin.natAdd k)
      left_inv := fun _ ↦ Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
      right_inv := fun _ ↦ funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i }
  symm; rw [← Equiv.sum_comp eApp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only [eApp, Equiv.coe_fn_mk]
  rw [show Fin.append α β ∘ Fin.castAdd l = α from funext (Fin.append_left α β),
    show Fin.append α β ∘ Fin.natAdd k = β from funext (Fin.append_right α β)]

private lemma matrixOnRangeG_wedgeMat {m k l : ℕ} {e : Fin m ↪ ι}
    {M : MatrixDiffForm (MiwaSpace ι) m k} {N : MatrixDiffForm (MiwaSpace ι) m l}
    {x : MiwaSpace ι} {K₁ : (Fin k → Fin m) → Fin m → Fin m → ℝ}
    {K₂ : (Fin l → Fin m) → Fin m → Fin m → ℝ}
    (p : Fin l) (hK₂ : ∀ β a b, β p ≠ a → K₂ β a b = 0)
    (h₁ : MatrixOnRangeG e M x K₁) (h₂ : MatrixOnRangeG e N x K₂) :
    MatrixOnRangeG e (wedgeMat M N) x (fun γ a b ↦
      K₁ (γ ∘ Fin.castAdd l) a (γ (Fin.natAdd k p)) *
        K₂ (γ ∘ Fin.natAdd k) (γ (Fin.natAdd k p)) b) := by
  intro a b; ext v
  simp only [compContinuousLinearMap_apply, wedgeMat_apply, ContinuousAlternatingMap.sum_apply]
  have hterm (r : Fin m) : ((M a r x).wedge (N r b x)) (rangeProjG e ∘ v) =
      (∑ γ : Fin (k + l) → Fin m, (K₁ (γ ∘ Fin.castAdd l) a r *
        K₂ (γ ∘ Fin.natAdd k) r b) • dXiWedge (k + l) (e ∘ γ) x) v := by
    rw [show ((M a r x).wedge (N r b x)) (rangeProjG e ∘ v) =
        (((M a r x).compContinuousLinearMap (rangeProjG e)).wedge
          ((N r b x).compContinuousLinearMap (rangeProjG e))) v from by
        rw [wedge_compContinuousLinearMap]; rfl,
      h₁ a r, h₂ r b, wedge_sum_dXiWedgeG]
  simp_rw [hterm, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_eq_single (γ (Fin.natAdd k p))
    (fun r _ hr ↦ by rw [hK₂ _ r b (Ne.symm hr), mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]

private lemma trForm_of_matrixOnRangeG [DecidableEq ι] {m k : ℕ} {e : Fin m ↪ ι}
    {M : MatrixDiffForm (MiwaSpace ι) m k} {x : MiwaSpace ι}
    {K : (Fin k → Fin m) → Fin m → Fin m → ℝ}
    (p : Fin k) (hK : ∀ α a b, α p ≠ a → K α a b = 0) (hM : MatrixOnRangeG e M x K)
    (v : Fin k → MiwaSpace ι) (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    trForm M x v = ∑ α : Fin k → Fin m, K α (α p) (α p) * dXiWedge k (e ∘ α) x v := by
  have hev (a b) : M a b x v = ∑ α : Fin k → Fin m, K α a b * dXiWedge k (e ∘ α) x v := by
    have hv' : (fun r ↦ rangeProjG e (v r)) = v := funext fun r ↦ rangeProjG_eq_self e (hv r)
    simpa [compContinuousLinearMap_apply, Function.comp_def, hv',
      ContinuousAlternatingMap.sum_apply, smul_eq_mul] using
      congrArg (fun φ : MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ ↦ φ v) (hM a b)
  rw [trForm_apply, ContinuousAlternatingMap.sum_apply]; simp_rw [hev _ _]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← Finset.sum_mul, Finset.sum_eq_single (α p) (fun _ _ ha ↦ hK α _ _ (Ne.symm ha))
      (fun h ↦ absurd (Finset.mem_univ _) h)]

private lemma matrixOnRangeG_restrictedConn {m : ℕ} (e : Fin m ↪ ι)
    (B : ι → ι → MiwaSpace ι → ℝ) (x : MiwaSpace ι) :
    MatrixOnRangeG e (restrictedConn e B) x
      (fun α a b ↦ if α 0 = a then B (e a) (e b) x else 0) := by
  intro a b; ext v
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin m)).symm, Finset.sum_eq_single a
    (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp [restrictedConn_apply, dXiWedge_apply, rangeProjG_apply_coord]

private lemma matrixOnRangeG_deformedCurvature {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hB : ∀ i j, DifferentiableAt ℝ (B i j) x) (lam : ℝ) :
    MatrixOnRangeG e (deformedCurvature (restrictedConn e B) lam) x
      (fun α a b ↦ if α 1 = a then deformedCurvCompG B lam (e (α 0)) (e a) (e b) x else 0) := by
  classical
  intro a b; ext v
  have hdw (r : Fin m) :
      dXiWedge 2 ![e r, e a] x (rangeProjG e ∘ v) = dXiWedge 2 ![e r, e a] x v := by
    rw [dXiWedge_apply, dXiWedge_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ congr_arg _ (Finset.prod_congr rfl fun s _ ↦ ?_)
    fin_cases s <;> [exact rangeProjG_apply_coord e (v (σ 0)) r;
      exact rangeProjG_apply_coord e (v (σ 1)) a]
  have hquad : (∑ r : Fin m, ContinuousAlternatingMap.wedge (restrictedConn e B a r x)
      (restrictedConn e B r b x) (rangeProjG e ∘ v)) =
      ∑ r : Fin m, (-(B (e a) (e r) x * B (e r) (e b) x)) * dXiWedge 2 ![e r, e a] x v :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp only [restrictedConn_apply, wedge_smul_left, wedge_smul_right,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← dXiWedge_two]
      rw [show ![e a, e r] = ![e r, e a] ∘ Equiv.swap 0 1 by ext i; fin_cases i <;> rfl,
        dXiWedge_comp_perm ![e r, e a] (Equiv.swap 0 1) x, Equiv.Perm.sign_swap (by decide),
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hdw r]; simp; ring
  have hed := extDeriv_smul_dXi_rangeG e (hB (e a) (e b)) (e a) (v := rangeProjG e ∘ v)
    (Finset.union_subset (rangeProjG_support e (v 0)) (rangeProjG_support e (v 1)))
  simp_rw [hdw] at hed
  have hrc : restrictedConn e B a b = fun y ↦ B (e a) (e b) y • dXi (e a) y :=
    funext fun y ↦ by ext w; simp [restrictedConn_apply]
  simp only [compContinuousLinearMap_apply, deformedCurvature_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.sum_apply]
  rw [hrc, hed, hquad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Equiv.sum_comp (pairFin2G (Fin m)), Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun r _ ↦ by
      simp [pairFin2G_apply, hc]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  exact Finset.sum_congr rfl fun r _ ↦ by
    have hc : e ∘ ![r, a] = ![e r, e a] := by ext i; fin_cases i <;> rfl
    simp [deformedCurvCompG, pairFin2G_apply, hc]; ring

private noncomputable def curvPowKernelG (B : ι → ι → MiwaSpace ι → ℝ) (lam : ℝ)
    (x : MiwaSpace ι) {m : ℕ} (e : Fin m ↪ ι) (k : ℕ) (α : Fin (2 * (k + 1)) → Fin m)
    (a b : Fin m) : ℝ :=
  if α 1 = a then ∏ s : Fin (k + 1),
    deformedCurvCompG B lam (e (α ⟨2 * s.val, by omega⟩)) (e (α ⟨2 * s.val + 1, by omega⟩))
      (e (if h : s.val < k then α ⟨2 * s.val + 3, by omega⟩ else b)) x
  else 0

private lemma matrixOnRangeG_wedgePowMat_deformedCurvature {m : ℕ} (e : Fin m ↪ ι)
    {B : ι → ι → MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hB : ∀ i j, DifferentiableAt ℝ (B i j) x) (lam : ℝ) (k : ℕ) :
    MatrixOnRangeG e (wedgePowMat (deformedCurvature (restrictedConn e B) lam) (k + 1)) x
      (curvPowKernelG B lam x e k) := by
  induction k with
  | zero =>
    rw [wedgePowMat_one]; intro a b; rw [matrixOnRangeG_deformedCurvature e hB lam a b]
    exact Finset.sum_congr rfl fun α _ ↦
      congr_arg (· • _) (by by_cases h1 : α 1 = a <;> simp [curvPowKernelG, h1])
  | succ k ih =>
    have hstep := matrixOnRangeG_wedgeMat (1 : Fin 2) (fun β a b h ↦ by simp [h]) ih
      (matrixOnRangeG_deformedCurvature e hB lam)
    intro a b; rw [wedgePowMat_succ, hstep a b]
    refine Finset.sum_congr rfl fun γ _ ↦ congr_arg (· • _) ?_
    have h1' : γ (Fin.castAdd 2 1) = γ 1 := congrArg γ (Fin.ext (by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (k + 1)),
        Nat.mod_eq_of_lt (by omega : 1 < 2 * (k + 1) + 2)]))
    by_cases h1 : γ 1 = a
    · simp only [curvPowKernelG, Function.comp_apply, h1'.trans h1, h1, ↓reduceIte]
      symm; rw [Fin.prod_univ_castSucc]; symm; congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hlt : (s.castSucc).val < k + 1 := s.isLt
        rw [dite_eq_left_of_eq_true (eq_true hlt)]; split_ifs with hs
        · rfl
        · exact congrArg (fun j ↦ deformedCurvCompG B lam _ _ (e (γ j)) x)
            (Fin.ext (by simp; omega))
      · have hnl : ¬(Fin.last (k + 1)).val < k + 1 := by simp
        rw [dite_eq_right_of_eq_false (eq_false hnl)]
        rw [show Fin.natAdd (2 * (k + 1)) (0 : Fin 2) = ⟨2 * (Fin.last (k + 1)).val, by simp⟩ from
            Fin.ext (by simp),
          show Fin.natAdd (2 * (k + 1)) (1 : Fin 2) = ⟨2 * (Fin.last (k + 1)).val + 1, by simp⟩
            from Fin.ext (by simp)]
    · have hne : γ (Fin.castAdd 2 1) ≠ a := fun h ↦ h1 (h1'.symm.trans h)
      simp only [curvPowKernelG, Function.comp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

private noncomputable def leftRightKernel (C B : ι → ι → MiwaSpace ι → ℝ) (lam : ℝ)
    (x : MiwaSpace ι) {m : ℕ} (e : Fin m ↪ ι) (d : ℕ) (α : Fin (1 + 2 * d) → Fin m)
    (u w : Fin m) : ℝ :=
  if α 0 = u then
    C (e u) (e (if h : 0 < d then α ⟨2, by omega⟩ else w)) x *
      ∏ s : Fin d, deformedCurvCompG B lam
        (e (α ⟨2 * s.val + 1, by omega⟩)) (e (α ⟨2 * s.val + 2, by omega⟩))
        (e (if hs : s.val + 1 < d then α ⟨2 * s.val + 4, by omega⟩ else w)) x
  else 0

private lemma matrixOnRangeG_wedgeMat_restrictedConn_wedgePowMat {m : ℕ} (e : Fin m ↪ ι)
    (C B : ι → ι → MiwaSpace ι → ℝ) {x : MiwaSpace ι}
    (hB : ∀ i j, DifferentiableAt ℝ (B i j) x) (lam : ℝ) (d : ℕ) :
    MatrixOnRangeG e (wedgeMat (restrictedConn e C)
      (wedgePowMat (deformedCurvature (restrictedConn e B) lam) d)) x
      (leftRightKernel C B lam x e d) := by
  cases d with
  | zero =>
    intro a b; ext v
    rw [compContinuousLinearMap_apply, wedgePowMat_zero, wedgeMat_oneMat]
    have hm := congrArg (fun φ : MiwaSpace ι [⋀^Fin 1]→L[ℝ] ℝ ↦ φ v)
      (matrixOnRangeG_restrictedConn e C x a b)
    rw [compContinuousLinearMap_apply] at hm
    change (restrictedConn e C a b x) (rangeProjG e ∘ v) = _
    rw [hm]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ ↦ congr_arg (· * _) ?_
    simp [leftRightKernel]
  | succ k =>
    have hm := matrixOnRangeG_wedgeMat (1 : Fin (2 * (k + 1)))
      (fun β a b h ↦ by simp [curvPowKernelG, h]) (matrixOnRangeG_restrictedConn e C x)
      (matrixOnRangeG_wedgePowMat_deformedCurvature e hB lam k)
    intro a b; rw [hm a b]; refine Finset.sum_congr rfl fun α _ ↦ congr_arg (· • _) ?_
    have h0 : α (Fin.castAdd (2 * (k + 1)) 0) = α 0 := congrArg α (Fin.ext rfl)
    by_cases ha : α 0 = a
    · have h2 : α (Fin.natAdd 1 (1 : Fin (2 * (k + 1)))) = α ⟨2, by omega⟩ :=
        congrArg α (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (k + 1))]))
      simp only [leftRightKernel, Function.comp_apply, h0, ha, ↓reduceIte, curvPowKernelG,
        Nat.succ_pos, ↓reduceDIte, h2]
      congr 2; funext s
      rw [show Fin.natAdd 1 ⟨2 * s.val, by omega⟩ = ⟨2 * s.val + 1, by omega⟩ from
          Fin.ext (by simp; omega),
        show Fin.natAdd 1 ⟨2 * s.val + 1, by omega⟩ = ⟨2 * s.val + 2, by omega⟩ from
          Fin.ext (by simp; omega)]
      split_ifs with hs1 hs2 hs2
      · exact congrArg (fun j ↦ deformedCurvCompG B lam _ _ (e (α j)) x) (Fin.ext (by simp; omega))
      · omega
      · omega
      · rfl
    · simp only [leftRightKernel, Function.comp_apply, h0, ha, ↓reduceIte, zero_mul]

private lemma continuous_wedgePowMat_deformedCurvature {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (A : MatrixDiffForm E m 1) (x : E) :
    ∀ k a b, Continuous fun lam : ℝ ↦ wedgePowMat (deformedCurvature A lam) k a b x
  | 0, _, _ => by simp only [Nat.mul_zero, wedgePowMat_zero, oneMat_apply]; exact continuous_const
  | k + 1, a, b => by
    simp only [wedgePowMat_succ, wedgeMat_apply, wedge_def, ← pairedWedgeCLM_apply]
    refine continuous_finsetSum Finset.univ fun r _ ↦
      ((pairedWedgeCLM (E := E) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ)
        (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp
          (continuous_wedgePowMat_deformedCurvature A x k a r)).clm_apply
        (by simp only [deformedCurvature_apply]
            exact (continuous_id.smul continuous_const).add
              ((continuous_pow 2).smul continuous_const))

private lemma continuous_castDiffForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) {φ : ℝ → E → E [⋀^Fin k₁]→L[ℝ] ℝ} {x : E}
    (hφ : Continuous fun lam ↦ φ lam x) : Continuous fun lam ↦ castDiffForm h (φ lam) x := by
  subst h; simpa only [castDiffForm_rfl] using hφ

private lemma continuous_wedgeMat_curves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k l : ℕ} {M : ℝ → MatrixDiffForm E m k} {N : ℝ → MatrixDiffForm E m l} {x : E}
    (hM : ∀ a b, Continuous fun lam ↦ M lam a b x)
    (hN : ∀ a b, Continuous fun lam ↦ N lam a b x) (a b : Fin m) :
    Continuous fun lam ↦ wedgeMat (M lam) (N lam) a b x := by
  simp only [wedgeMat_apply, wedge_def, ← pairedWedgeCLM_apply]
  exact continuous_finsetSum Finset.univ fun r _ ↦
    ((pairedWedgeCLM (E := E) (F₁ := ℝ) (F₂ := ℝ) (F₃ := ℝ)
      (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp (hM a r)).clm_apply (hN r b)

private lemma trForm_bdyTerm_eq [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι) (k : ℕ) (j : Fin (k + 1))
    (B η : ι → ι → MiwaSpace ι → ℝ) {x : MiwaSpace ι}
    (hB : ∀ i l, DifferentiableAt ℝ (B i l) x) (lam : ℝ)
    (v : Fin (2 * (k + 1)) → MiwaSpace ι) (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    castDiffForm (show 1 + (2 * j.1 + (1 + 2 * (k - j.1))) = 2 * (k + 1) by
        have := j.isLt; omega)
      (trForm (wedgeMat (restrictedConn e B)
        (wedgeMat (wedgePowMat (deformedCurvature (restrictedConn e B) lam) j.1)
          (wedgeMat (restrictedConn e η)
            (wedgePowMat (deformedCurvature (restrictedConn e B) lam) (k - j.1)))))) x v =
      ∑ α : Fin (2 * (k + 1)) → Fin m,
        (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
          η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
          ∏ r : Fin k, deformedCurvCompG B lam (e (α (bdyFDrv k j r)))
            (e (α (bdyFRow k j r))) (e (α (bdyFCol k j r))) x) *
          dXiWedge (2 * (k + 1)) (e ∘ α) x v := by
  have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.isLt
  let F := deformedCurvature (restrictedConn e B) lam
  let M₁ := wedgeMat (restrictedConn e B) (wedgePowMat F j.1)
  let M₂ := wedgeMat (restrictedConn e η) (wedgePowMat F (k - j.1))
  have h1 := matrixOnRangeG_wedgeMat_restrictedConn_wedgePowMat e B B hB lam j.1
  have h2 := matrixOnRangeG_wedgeMat_restrictedConn_wedgePowMat e η B hB lam (k - j.1)
  have h12 := matrixOnRangeG_wedgeMat (0 : Fin (1 + 2 * (k - j.1)))
    (fun β a _ h ↦ by simp [leftRightKernel, h]) h1 h2
  let c₁ : Fin ((1 + 2 * j.1) + (1 + 2 * (k - j.1))) → Fin (2 * (k + 1)) :=
    Fin.cast (by omega)
  have htr : castDiffForm (show 1 + (2 * j.1 + (1 + 2 * (k - j.1))) = 2 * (k + 1) by omega)
      (trForm (wedgeMat (restrictedConn e B) (wedgeMat (wedgePowMat F j.1) M₂))) x v =
      trForm (wedgeMat M₁ M₂) x (v ∘ c₁) := by
    rw [castDiffForm_apply]
    convert (trForm_wedgeMat_assoc (restrictedConn e B) (wedgePowMat F j.1) M₂ x (v ∘ c₁)).symm
      using 2
    funext r; rfl
  rw [htr, trForm_of_matrixOnRangeG (0 : Fin ((1 + 2 * j.1) + (1 + 2 * (k - j.1))))
    (fun β a _ h ↦ by
      simp only [leftRightKernel, Function.comp_apply,
        show (Fin.castAdd (1 + 2 * (k - j.1)) (0 : Fin (1 + 2 * j.1))) = 0 from Fin.ext rfl,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h), zero_mul]) h12 (v ∘ c₁) (fun r ↦ hv _)]
  let eCast : (Fin (2 * (k + 1)) → Fin m) ≃
      (Fin ((1 + 2 * j.1) + (1 + 2 * (k - j.1))) → Fin m) :=
    { toFun := (· ∘ c₁), invFun := (· ∘ Fin.cast (by omega)), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eCast]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [eCast, Equiv.coe_fn_mk]
  rw [dXiWedge_castG (show (1 + 2 * j.1) + (1 + 2 * (k - j.1)) = 2 * (k + 1) by omega)]
  have hc {a : Fin ((1 + 2 * j.1) + (1 + 2 * (k - j.1)))} {b : Fin (2 * (k + 1))}
      (h : a.val = b.val) : α (c₁ a) = α b := congrArg α (Fin.ext h)
  have harg : ∀ {p₁ p₂ q₁ q₂ w₁ w₂ : Fin m}, p₁ = p₂ → q₁ = q₂ → w₁ = w₂ →
      deformedCurvCompG B lam (e p₁) (e q₁) (e w₁) x =
        deformedCurvCompG B lam (e p₂) (e q₂) (e w₂) x := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have hzero0 : α (c₁ 0) = α 0 := hc rfl
  have hzero : α (c₁ (Fin.castAdd (1 + 2 * (k - j.1)) 0)) = α 0 := hc rfl
  have hmid : α (c₁ (Fin.natAdd (1 + 2 * j.1) 0)) = α (bdyMidRow k j) :=
    hc (by simp [bdyMidRow]; omega)
  have hhead : (if h : 0 < j.1 then α (c₁ (Fin.castAdd (1 + 2 * (k - j.1)) ⟨2, by omega⟩))
      else α (bdyMidRow k j)) = α (bdyHeadCol k j) := by
    by_cases hj0 : 0 < j.1
    · simp only [hj0, ↓reduceDIte, bdyHeadCol]; exact hc rfl
    · have hjz : j.1 = 0 := by omega
      simp [bdyHeadCol, bdyMidRow, hjz]
  have hmidc : (if h : 0 < k - j.1 then α (c₁ (Fin.natAdd (1 + 2 * j.1) ⟨2, by omega⟩))
      else α 0) = α (bdyMidCol k j) := by
    by_cases hjk : j.1 < k
    · have hkj : 0 < k - j.1 := by omega
      simp only [hkj, hjk, ↓reduceDIte, bdyMidCol]; exact hc (by simp; omega)
    · have hkj : ¬(0 < k - j.1) := by omega
      simp only [hkj, hjk, ↓reduceDIte, bdyMidCol]
  let eSplit : Fin (j.1 + (k - j.1)) ≃ Fin k := finCongr (by omega)
  have hsp := Fin.prod_univ_add (fun i : Fin (j.1 + (k - j.1)) ↦
    let r : Fin k := eSplit i
    deformedCurvCompG B lam (e (α (bdyFDrv k j r))) (e (α (bdyFRow k j r)))
      (e (α (bdyFCol k j r))) x)
  have heq := Fintype.prod_equiv eSplit
    (fun i : Fin (j.1 + (k - j.1)) ↦ let r : Fin k := eSplit i
      deformedCurvCompG B lam (e (α (bdyFDrv k j r))) (e (α (bdyFRow k j r)))
        (e (α (bdyFCol k j r))) x)
    (fun r : Fin k ↦ deformedCurvCompG B lam (e (α (bdyFDrv k j r)))
      (e (α (bdyFRow k j r))) (e (α (bdyFCol k j r))) x)
    (fun _ ↦ rfl)
  have hprod : (∏ r : Fin k, deformedCurvCompG B lam (e (α (bdyFDrv k j r)))
        (e (α (bdyFRow k j r))) (e (α (bdyFCol k j r))) x) =
      (∏ s : Fin j.1, deformedCurvCompG B lam
        (e (α (c₁ (Fin.castAdd (1 + 2 * (k - j.1)) ⟨2 * s.1 + 1, by omega⟩))))
        (e (α (c₁ (Fin.castAdd (1 + 2 * (k - j.1)) ⟨2 * s.1 + 2, by omega⟩))))
        (e (if hs : s.1 + 1 < j.1 then
          α (c₁ (Fin.castAdd (1 + 2 * (k - j.1)) ⟨2 * s.1 + 4, by omega⟩))
          else α (bdyMidRow k j))) x) *
      (∏ t : Fin (k - j.1), deformedCurvCompG B lam
        (e (α (c₁ (Fin.natAdd (1 + 2 * j.1) ⟨2 * t.1 + 1, by omega⟩))))
        (e (α (c₁ (Fin.natAdd (1 + 2 * j.1) ⟨2 * t.1 + 2, by omega⟩))))
        (e (if ht : t.1 + 1 < k - j.1 then
          α (c₁ (Fin.natAdd (1 + 2 * j.1) ⟨2 * t.1 + 4, by omega⟩))
          else α 0)) x) := by
    refine heq.symm.trans (hsp.trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun s _ ↦ ?_)
      (Finset.prod_congr rfl fun t _ ↦ ?_)))
    · have hsval : (eSplit (Fin.castAdd (k - j.1) s)).val = s.1 := rfl
      have hsj : (eSplit (Fin.castAdd (k - j.1) s)).val < j.1 := hsval ▸ s.isLt
      simp only [bdyFDrv, bdyFRow, bdyFCol, hsj, ↓reduceIte, ↓reduceDIte]
      refine harg (hc (by simp [hsval])).symm (hc (by simp [hsval])).symm ?_
      by_cases hs1 : s.1 + 1 < j.1
      · have hs2 : (eSplit (Fin.castAdd (k - j.1) s)).val + 1 < j.1 := by omega
        simp only [hs1, hs2, ↓reduceDIte]; exact (hc (by simp [hsval])).symm
      · have hs2 : ¬((eSplit (Fin.castAdd (k - j.1) s)).val + 1 < j.1) := by omega
        simp only [hs1, hs2, ↓reduceDIte]
    · have htval : (eSplit (Fin.natAdd j.1 t)).val = j.1 + t.1 := rfl
      have htj : ¬((eSplit (Fin.natAdd j.1 t)).val < j.1) := by rw [htval]; omega
      simp only [bdyFDrv, bdyFRow, bdyFCol, htj, ↓reduceIte, ↓reduceDIte]
      refine harg (hc (by simp [htval]; omega)).symm (hc (by simp [htval]; omega)).symm ?_
      by_cases ht1 : t.1 + 1 < k - j.1
      · have ht2 : (eSplit (Fin.natAdd j.1 t)).val + 1 < k := by omega
        simp only [ht1, ht2, ↓reduceDIte]; exact (hc (by simp [htval]; omega)).symm
      · have ht2 : ¬((eSplit (Fin.natAdd j.1 t)).val + 1 < k) := by omega
        simp only [ht1, ht2, ↓reduceDIte]
  simp only [leftRightKernel, Function.comp_apply,
    show (Fin.castAdd (1 + 2 * (k - j.1)) 0 : Fin ((1 + 2 * j.1) + (1 + 2 * (k - j.1)))) = 0 from
      Fin.ext rfl, ↓reduceIte]
  rw [hzero0, hmid, hhead, hmidc, hprod,
    show ((e ∘ α ∘ c₁) ∘ Fin.cast (show 2 * (k + 1) = (1 + 2 * j.1) + (1 + 2 * (k - j.1)) by
        omega)) = e ∘ α from funext fun r ↦ congrArg (e ∘ α) (Fin.ext rfl)]
  ring

end RangeProjectionHelpers

section GeneralVariationTheorems
variable {ι : Type*}

/-- On vectors supported in `Finset.image e Finset.univ`, `darbouxVariationBulkForm n` coincides
with `trForm (wedgeMat (restrictedConn e η) (wedgePowMat (curvatureForm (restrictedConn e B)) n))`.
-/
theorem darbouxVariationBulkForm_eq_trForm_of_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
    (x : MiwaSpace ι) (v : Fin (2 * n + 1) → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    darbouxVariationBulkForm n B hB η hη x v =
      castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
        (trForm (wedgeMat (restrictedConn e η)
          (wedgePowMat (curvatureForm (restrictedConn e B)) n))) x v := by
  have hdiff i j : DifferentiableAt ℝ (B i j) x :=
    ((hB.contDiff i j).differentiable (by simp)).differentiableAt
  have hm := matrixOnRangeG_wedgeMat_restrictedConn_wedgePowMat e η B hdiff 1 n
  rw [deformedCurvature_one] at hm
  rw [castDiffForm_apply, trForm_of_matrixOnRangeG (0 : Fin (1 + 2 * n))
    (fun α a _ h ↦ by simp [leftRightKernel, h]) hm (v ∘ Fin.cast (by omega)) (fun r ↦ hv _)]
  let eCast : (Fin (2 * n + 1) → Fin m) ≃ (Fin (1 + 2 * n) → Fin m) :=
    { toFun := (· ∘ Fin.cast (by omega)), invFun := (· ∘ Fin.cast (by omega)),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eCast, darbouxVariationBulkForm_def, miwaSeriesCLM_range e _ x v hv]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [eCast, Equiv.coe_fn_mk]
  rw [dXiWedge_castG (show 1 + 2 * n = 2 * n + 1 by omega)]
  have hc {a : Fin (1 + 2 * n)} {b : Fin (2 * n + 1)} (h : a.val = b.val) :
      α (Fin.cast (by omega) a) = α b := congrArg α (Fin.ext h)
  have hzero : α (Fin.cast (by omega) (0 : Fin (1 + 2 * n))) = α 0 := hc rfl
  simp only [leftRightKernel, Function.comp_apply, ↓reduceIte, hzero, darbouxVariationBulkLp_apply]
  congr 1
  have hhead : (if h : 0 < n then α (Fin.cast (by omega) (⟨2, by omega⟩ : Fin (1 + 2 * n)))
      else α 0) =
      α ⟨2 * (1 % (n + 1)), by have := Nat.mod_lt 1 (by positivity : 0 < n + 1); omega⟩ := by
    cases n with
    | zero => simp only [Nat.lt_irrefl, ↓reduceDIte]; exact congrArg α (Fin.ext (by simp))
    | succ k =>
      have hmod : 1 % (k + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      exact hc (by simp [hmod])
  have harg : ∀ {p₁ p₂ q₁ q₂ w₁ w₂ : Fin m}, p₁ = p₂ → q₁ = q₂ → w₁ = w₂ →
      partialXi (e p₁) (B (e q₁) (e w₁)) x - B (e q₁) (e p₁) x * B (e p₁) (e w₁) x =
        partialXi (e p₂) (B (e q₂) (e w₂)) x - B (e q₂) (e p₂) x * B (e p₂) (e w₂) x := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have hprod : (∏ s : Fin n, deformedCurvCompG B 1
      (e (α (Fin.cast (show 1 + 2 * n = 2 * n + 1 by omega) ⟨2 * s.val + 1, by omega⟩)))
      (e (α (Fin.cast (show 1 + 2 * n = 2 * n + 1 by omega) ⟨2 * s.val + 2, by omega⟩)))
      (e (if hs : s.val + 1 < n then
        α (Fin.cast (show 1 + 2 * n = 2 * n + 1 by omega) ⟨2 * s.val + 4, by omega⟩)
        else α 0)) x) =
      ∏ r : Fin n, darbouxResidual B (e (α ⟨2 * r.val + 1, by omega⟩))
        (e (α ⟨2 * r.val + 2, by omega⟩)) (e (α ⟨2 * ((r.val + 2) % (n + 1)),
          by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩)) x := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [deformedCurvCompG, one_mul, one_pow, darbouxResidual_def]
    refine harg (hc rfl) (hc rfl) ?_
    split_ifs with hr
    · exact hc (by simp [Nat.mod_eq_of_lt (by omega : r.val + 2 < n + 1)]; omega)
    · have hmod : (r.val + 2) % (n + 1) = 0 := by
        rw [show r.val + 2 = n + 1 by omega, Nat.mod_self]
      have hval : (0 : Fin (1 + 2 * n)).val =
          (⟨2 * ((r.val + 2) % (n + 1)),
            by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩ :
            Fin (2 * n + 1)).val := by
        change (0 : Fin (1 + 2 * n)).val = 2 * ((r.val + 2) % (n + 1)); rw [hmod]; rfl
      exact hc hval
  rw [hhead, hprod]

/-- On vectors supported in `Finset.image e Finset.univ`, `darbouxVariationBdyForm n` coincides
with `chernSimonsBoundaryForm n (restrictedConn e B) (restrictedConn e η)`. -/
theorem darbouxVariationBdyForm_eq_chernSimonsBoundaryForm_of_subset [DecidableEq ι] {m : ℕ}
    (e : Fin m ↪ ι) (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
    (x : MiwaSpace ι) (v : Fin (2 * n) → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    darbouxVariationBdyForm n B hB η hη x v =
      chernSimonsBoundaryForm n (restrictedConn e B) (restrictedConn e η) x v := by
  have hdiff i j : DifferentiableAt ℝ (B i j) x :=
    ((hB.contDiff i j).differentiable (by simp)).differentiableAt
  cases n with
  | zero => rw [darbouxVariationBdyForm_zero, chernSimonsBoundaryForm_zero]
  | succ k =>
    let A := restrictedConn e B; let δA := restrictedConn e η
    have hcont : Continuous fun lam : ℝ ↦ lam • ∑ j : Fin (k + 1),
        castDiffForm (show 1 + (2 * j.1 + (1 + 2 * (k - j.1))) = 2 * (k + 1) by
            have := j.isLt; omega)
          (trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
            (wedgeMat δA (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x :=
      continuous_id.smul (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_castDiffForm (by have := j.isLt; omega) <| by
          simp_rw [trForm_apply]
          exact continuous_finsetSum Finset.univ fun a _ ↦
            continuous_wedgeMat_curves (M := fun _ ↦ A) (fun _ _ ↦ continuous_const)
              (continuous_wedgeMat_curves (continuous_wedgePowMat_deformedCurvature A x j.1)
                (continuous_wedgeMat_curves (M := fun _ ↦ δA) (fun _ _ ↦ continuous_const)
                  (continuous_wedgePowMat_deformedCurvature A x (k - j.1)))) a a)
    have heval : (∫ lam in (0 : ℝ)..1, lam • ∑ j : Fin (k + 1),
        castDiffForm (show 1 + (2 * j.1 + (1 + 2 * (k - j.1))) = 2 * (k + 1) by
            have := j.isLt; omega)
          (trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
            (wedgeMat δA (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x) v =
        ∫ lam in (0 : ℝ)..1, (lam • ∑ j : Fin (k + 1),
          castDiffForm (show 1 + (2 * j.1 + (1 + 2 * (k - j.1))) = 2 * (k + 1) by
              have := j.isLt; omega)
            (trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
              (wedgeMat δA (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x) v :=
      ((ContinuousAlternatingMap.apply ℝ (MiwaSpace ι) ℝ v).intervalIntegral_comp_comm
        (hcont.intervalIntegrable 0 1)).symm
    let g (b : Bool) (j : Fin (k + 1)) (r : Fin k) (α : Fin (2 * (k + 1)) → Fin m) : ℝ :=
      if b then
        -(B (e (α (bdyFRow k j r))) (e (α (bdyFDrv k j r))) x *
          B (e (α (bdyFDrv k j r))) (e (α (bdyFCol k j r))) x)
      else
        partialXi (e (α (bdyFDrv k j r)))
          (B (e (α (bdyFRow k j r))) (e (α (bdyFCol k j r)))) x
    have hfun : (fun lam : ℝ ↦ (lam • ∑ j : Fin (k + 1),
        castDiffForm (show 1 + (2 * j.1 + (1 + 2 * (k - j.1))) = 2 * (k + 1) by
            have := j.isLt; omega)
          (trForm (wedgeMat A (wedgeMat (wedgePowMat (deformedCurvature A lam) j.1)
            (wedgeMat δA (wedgePowMat (deformedCurvature A lam) (k - j.1)))))) x) v) =
        fun lam : ℝ ↦ ∑ j : Fin (k + 1), ∑ w : Fin k → Bool,
          lam ^ (1 + k + (Finset.univ.filter fun r : Fin k ↦ w r = true).card) *
            ∑ α : Fin (2 * (k + 1)) → Fin m, (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
              η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
              ∏ r : Fin k, g (w r) j r α) * dXiWedge (2 * (k + 1)) (e ∘ α) x v := by
      ext lam
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [trForm_bdyTerm_eq e k j B η hdiff lam v hv, Finset.mul_sum]
      have hidx (α : Fin (2 * (k + 1)) → Fin m) :
          (∏ r : Fin k, deformedCurvCompG B lam (e (α (bdyFDrv k j r)))
            (e (α (bdyFRow k j r))) (e (α (bdyFCol k j r))) x) =
          ∑ w : Fin k → Bool, lam ^ (k + (Finset.univ.filter fun r : Fin k ↦ w r = true).card) *
            ∏ r : Fin k, g (w r) j r α := by
        have hbin (r : Fin k) : deformedCurvCompG B lam (e (α (bdyFDrv k j r)))
            (e (α (bdyFRow k j r))) (e (α (bdyFCol k j r))) x =
            ∑ b : Bool, (if b then lam ^ 2 else lam) * g b j r α := by
          rw [Fintype.sum_bool]; simp only [deformedCurvCompG, g, Bool.false_eq_true, ↓reduceIte]
          ring
        simp_rw [hbin, Fintype.prod_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.prod_mul_distrib, show (∏ r : Fin k, if w r then lam ^ 2 else lam) =
            ∏ r : Fin k, lam ^ (1 + if w r = true then 1 else 0) from
            Finset.prod_congr rfl fun r _ ↦ by cases w r <;> simp,
          Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.card_filter]
      simp_rw [hidx, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun α _ ↦ by
        rw [show 1 + k + (Finset.univ.filter fun r : Fin k ↦ w r = true).card =
            (k + (Finset.univ.filter fun r : Fin k ↦ w r = true).card) + 1 by omega, pow_succ]
        ring
    have hint2 (j : Fin (k + 1)) : IntervalIntegrable (fun lam : ℝ ↦ ∑ w : Fin k → Bool,
        lam ^ (1 + k + (Finset.univ.filter fun r : Fin k ↦ w r = true).card) *
          ∑ α : Fin (2 * (k + 1)) → Fin m, (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
            η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
            ∏ r : Fin k, g (w r) j r α) * dXiWedge (2 * (k + 1)) (e ∘ α) x v)
        MeasureTheory.volume 0 1 :=
      (continuous_finsetSum Finset.univ fun _ _ ↦
        (continuous_pow _).mul continuous_const).intervalIntegrable 0 1
    have hint1 (j : Fin (k + 1)) (w : Fin k → Bool) :
        IntervalIntegrable (fun lam : ℝ ↦
          lam ^ (1 + k + (Finset.univ.filter fun r : Fin k ↦ w r = true).card) *
            ∑ α : Fin (2 * (k + 1)) → Fin m, (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
              η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
              ∏ r : Fin k, g (w r) j r α) * dXiWedge (2 * (k + 1)) (e ∘ α) x v)
          MeasureTheory.volume 0 1 :=
      ((continuous_pow _).mul continuous_const).intervalIntegrable 0 1
    have hRHS : -((k + 2 : ℝ)) * ∫ lam in (0 : ℝ)..1, ∑ j : Fin (k + 1), ∑ w : Fin k → Bool,
          lam ^ (1 + k + (Finset.univ.filter fun r : Fin k ↦ w r = true).card) *
            ∑ α : Fin (2 * (k + 1)) → Fin m, (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
              η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
              ∏ r : Fin k, g (w r) j r α) * dXiWedge (2 * (k + 1)) (e ∘ α) x v =
        ∑ α : Fin (2 * (k + 1)) → Fin m,
          (∑ j : Fin (k + 1), ∑ w : Fin k → Bool,
            (-((k + 2 : ℝ) / (2 + (k : ℝ) +
                ((Finset.univ.filter fun r : Fin k ↦ w r = true).card : ℝ)))) *
              (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
                η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
                ∏ r : Fin k, g (w r) j r α)) * dXiWedge (2 * (k + 1)) (e ∘ α) x v := by
      rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hint2 j), Finset.mul_sum]
      rw [show (∑ j : Fin (k + 1), -((k + 2 : ℝ)) * ∫ lam in (0 : ℝ)..1,
            ∑ w : Fin k → Bool,
              lam ^ (1 + k + (Finset.univ.filter fun r : Fin k ↦ w r = true).card) *
                ∑ α : Fin (2 * (k + 1)) → Fin m, (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
                  η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
                  ∏ r : Fin k, g (w r) j r α) * dXiWedge (2 * (k + 1)) (e ∘ α) x v) =
          ∑ j : Fin (k + 1), ∑ w : Fin k → Bool, ∑ α : Fin (2 * (k + 1)) → Fin m,
            (-((k + 2 : ℝ) / (2 + (k : ℝ) +
                ((Finset.univ.filter fun r : Fin k ↦ w r = true).card : ℝ)))) *
              ((B (e (α 0)) (e (α (bdyHeadCol k j))) x *
                η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
                ∏ r : Fin k, g (w r) j r α) * dXiWedge (2 * (k + 1)) (e ∘ α) x v) from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [intervalIntegral.integral_finsetSum (fun w _ ↦ hint1 j w), Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
            zero_pow (by positivity), sub_zero, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          push_cast; ring]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Bool)))
        (t := (Finset.univ : Finset (Fin (2 * (k + 1)) → Fin m)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    have hLHS : darbouxVariationBdyForm (k + 1) B hB η hη x v =
        ∑ α : Fin (2 * (k + 1)) → Fin m,
          (∑ j : Fin (k + 1), ∑ w : Fin k → Bool,
            (-((k + 2 : ℝ) / (2 + (k : ℝ) +
                ((Finset.univ.filter fun r : Fin k ↦ w r = true).card : ℝ)))) *
              (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
                η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x *
                ∏ r : Fin k, g (w r) j r α)) * dXiWedge (2 * (k + 1)) (e ∘ α) x v := by
      rw [darbouxVariationBdyForm_def, miwaSeriesCLM_range e _ x v hv]
      refine Finset.sum_congr rfl fun α _ ↦ congr_arg (· * _) ?_
      rw [darbouxVariationBdyLp_succ_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [Function.comp_apply]
      refine congrArg (fun p : ℝ ↦
          (-((k + 2 : ℝ) / (2 + (k : ℝ) +
              ((Finset.univ.filter fun r : Fin k ↦ w r = true).card : ℝ)))) *
            (B (e (α 0)) (e (α (bdyHeadCol k j))) x *
              η (e (α (bdyMidRow k j))) (e (α (bdyMidCol k j))) x * p))
        (Finset.prod_congr rfl fun r _ ↦ ?_)
      rw [bdyFFactor_applyG]; cases w r <;> rfl
    rw [hLHS, chernSimonsBoundaryForm_succ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      heval, hfun, hRHS]

theorem darbouxVariationBulkForm_one (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η) :
    darbouxVariationBulkForm 1 B hB η hη = darbouxVariationBulk3Form B hB η hη := by
  classical
  ext x v
  let S : Finset ι := Finset.univ.biUnion fun r : Fin 3 ↦ (v r).support
  let e : Fin S.card ↪ ι := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hvS (r : Fin 3) : (v r).support ⊆ Finset.image e Finset.univ := fun i hi ↦
    Finset.mem_image.mpr ⟨S.equivFin ⟨i, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hi⟩⟩,
      Finset.mem_univ _, by simp [e]⟩
  rw [darbouxVariationBulkForm_eq_trForm_of_subset e 1 B hB η hη x v hvS, wedgePowMat_one,
    darbouxVariationBulk3Form_eq_trForm_of_subset e B hB η hη x v hvS]
  simp [castDiffForm_rfl]

theorem darbouxVariationBdyForm_one (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η) :
    darbouxVariationBdyForm 1 B hB η hη = -darbouxVariationBdy2Form B hB η hη := by
  classical
  ext x v
  let S : Finset ι := Finset.univ.biUnion fun r : Fin 2 ↦ (v r).support
  let e : Fin S.card ↪ ι := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hvS (r : Fin 2) : (v r).support ⊆ Finset.image e Finset.univ := fun i hi ↦
    Finset.mem_image.mpr ⟨S.equivFin ⟨i, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hi⟩⟩,
      Finset.mem_univ _, by simp [e]⟩
  rw [darbouxVariationBdyForm_eq_chernSimonsBoundaryForm_of_subset e 1 B hB η hη x v hvS,
    chernSimonsBoundaryForm_one, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    darbouxVariationBdy2Form_eq_trForm_of_subset e B hB η hη x v hvS]

private noncomputable def csPertFactor {ι : Type*} (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) (w : Fin n → Bool) (a : Fin (n + 1))
    (d : Fin 3) : BoundedFamily (Fin (2 * n + 1) → ι) :=
  Fin.cases
    (match d with
     | 0 => boundedFamilyPrecompCLM
       (fun idx : Fin (2 * n + 1) → ι ↦ (idx 0, idx (csColIdxG n 0))) (hB.lpLift x)
     | 1 => boundedFamilyPrecompCLM
       (fun idx : Fin (2 * n + 1) → ι ↦ (idx 0, idx (csColIdxG n 0))) (hη.lpLift x)
     | 2 => 0)
    (fun r ↦
      let drv : Fin (2 * n + 1) := ⟨2 * r.val + 1, by omega⟩
      let row : Fin (2 * n + 1) := ⟨2 * r.val + 2, by omega⟩
      let col : Fin (2 * n + 1) := csColIdxG n r.succ
      let lb := boundedFamilyPrecompCLM (fun idx : Fin (2 * n + 1) → ι ↦ (idx row, idx drv))
      let rb := boundedFamilyPrecompCLM (fun idx : Fin (2 * n + 1) → ι ↦ (idx drv, idx col))
      let pd := boundedFamilyPrecompCLM
        (fun idx : Fin (2 * n + 1) → ι ↦ (idx drv, idx row, idx col))
      if w r then
        match d with
        | 0 => -(lb (hB.lpLift x) * rb (hB.lpLift x))
        | 1 => -(lb (hB.lpLift x) * rb (hη.lpLift x) + lb (hη.lpLift x) * rb (hB.lpLift x))
        | 2 => -(lb (hη.lpLift x) * rb (hη.lpLift x))
      else
        match d with
        | 0 => pd (hB.partialLpLift x)
        | 1 => pd (hη.partialLpLift x)
        | 2 => 0)
    a

private lemma contDiff_csPertFactor {ι : Type*} (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (w : Fin n → Bool) (a : Fin (n + 1)) (d : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ csPertFactor n B hB η hη x w a d) := by
  let cdL {F : ι → ι → MiwaSpace ι → ℝ} (hF : IsUniformlySmoothField F)
      (g : (Fin (2 * n + 1) → ι) → ι × ι) :
      ContDiff ℝ ∞ fun x ↦ boundedFamilyPrecompCLM g (hF.lpLift x) :=
    (boundedFamilyPrecompCLM g).contDiff.comp hF.contDiff_lpLift
  let cdP {F : ι → ι → MiwaSpace ι → ℝ} (hF : IsUniformlySmoothField F)
      (g : (Fin (2 * n + 1) → ι) → ι × ι × ι) :
      ContDiff ℝ ∞ fun x ↦ boundedFamilyPrecompCLM g (hF.partialLpLift x) :=
    (boundedFamilyPrecompCLM g).contDiff.comp hF.contDiff_partialLpLift
  refine Fin.cases ?_ (fun r ↦ ?_) a
  · fin_cases d <;> [exact cdL hB _; exact cdL hη _; exact contDiff_const]
  · cases hw : w r <;> simp only [csPertFactor, Fin.cases_succ, hw, Bool.false_eq_true, ↓reduceIte]
    · fin_cases d <;> [exact cdP hB _; exact cdP hη _; exact contDiff_const]
    · fin_cases d
      · exact ((cdL hB _).mul (cdL hB _)).neg
      · exact (((cdL hB _).mul (cdL hη _)).add ((cdL hη _).mul (cdL hB _))).neg
      · exact ((cdL hη _).mul (cdL hη _)).neg

private lemma hasDerivAt_pow_zero (k : ℕ) :
    HasDerivAt (fun t : ℝ ↦ t ^ k) (if k = 1 then (1 : ℝ) else 0) 0 := by
  convert hasDerivAt_pow k (0 : ℝ) using 1
  rcases k with _ | _ | k <;> simp [pow_succ]

private lemma darbouxCSForm_add_smul_poly (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) :
    ∃ (κ : Type) (_ : Fintype κ) (deg : κ → ℕ)
      (Ψ : κ → MiwaSpace ι → MiwaSpace ι [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ),
      (∀ s, ContDiff ℝ ∞ (Ψ s)) ∧ (∀ (t : ℝ) (x : MiwaSpace ι),
        darbouxCSForm n (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x =
          ∑ s, (t ^ deg s) • Ψ s x) ∧
      (∀ x, (∑ s, (if deg s = 1 then (1 : ℝ) else 0) • Ψ s x) =
        ((n + 1 : ℝ)) • darbouxVariationBulkForm n B hB η hη x +
          extDeriv (darbouxVariationBdyForm n B hB η hη) x) := by
  classical
  let wCoeff (w : Fin n → Bool) : ℝ := (n + 1 : ℝ) / (1 + (n : ℝ) +
    ((Finset.univ.filter fun r : Fin n ↦ w r = true).card : ℝ))
  let Ψ (s : (Fin n → Bool) × (Fin (n + 1) → Fin 3)) (x : MiwaSpace ι) :
      MiwaSpace ι [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ :=
    miwaSeriesCLM (2 * n + 1)
      (wCoeff s.1 • ∏ a : Fin (n + 1), csPertFactor n B hB η hη x s.1 a (s.2 a))
  let deg (s : (Fin n → Bool) × (Fin (n + 1) → Fin 3)) : ℕ := ∑ a : Fin (n + 1), (s.2 a).val
  have hΨ : ∀ s, ContDiff ℝ ∞ (Ψ s) := fun s ↦ (miwaSeriesCLM (2 * n + 1)).contDiff.comp
    ((contDiff_prod fun a _ ↦ contDiff_csPertFactor n B hB η hη s.1 a (s.2 a)).const_smul _)
  have hpoly (t : ℝ) (x : MiwaSpace ι) :
      darbouxCSForm n (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x =
        ∑ s, (t ^ deg s) • Ψ s x := by
    have hlp : darbouxCSLp n (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x =
        ∑ w : Fin n → Bool, wCoeff w • ∏ a : Fin (n + 1),
          ∑ d : Fin 3, (t ^ d.val) • csPertFactor n B hB η hη x w a d := by
      ext idx
      rw [darbouxCSLp_apply, bf_sum_applyG]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bf_prod_applyG, Fin.prod_univ_succ]
      simp_rw [bf_sum_applyG, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        one_mul]
      have hhead : B (idx 0) (idx ⟨2 * (1 % (n + 1)),
            by have := Nat.mod_lt 1 (by positivity : 0 < n + 1); omega⟩) x +
          t * η (idx 0) (idx ⟨2 * (1 % (n + 1)),
            by have := Nat.mod_lt 1 (by positivity : 0 < n + 1); omega⟩) x =
          csPertFactor n B hB η hη x w 0 0 idx + t * csPertFactor n B hB η hη x w 0 1 idx +
            t ^ 2 * csPertFactor n B hB η hη x w 0 2 idx := by
        simp [csPertFactor, csColIdxG, hB.lpLift_apply, hη.lpLift_apply]
      rw [hhead]
      refine congrArg (fun p : ℝ ↦ wCoeff w *
          ((csPertFactor n B hB η hη x w 0 0 idx + t * csPertFactor n B hB η hη x w 0 1 idx +
            t ^ 2 * csPertFactor n B hB η hη x w 0 2 idx) * p))
        (Finset.prod_congr rfl fun r _ ↦ ?_)
      have hpd : partialXi (idx ⟨2 * r.val + 1, by omega⟩)
          (fun y ↦ B (idx ⟨2 * r.val + 2, by omega⟩)
            (idx ⟨2 * ((r.val + 2) % (n + 1)),
              by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩) y +
            t * η (idx ⟨2 * r.val + 2, by omega⟩)
              (idx ⟨2 * ((r.val + 2) % (n + 1)),
                by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩) y) x =
          partialXi (idx ⟨2 * r.val + 1, by omega⟩)
            (B (idx ⟨2 * r.val + 2, by omega⟩)
              (idx ⟨2 * ((r.val + 2) % (n + 1)),
                by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩)) x +
            t * partialXi (idx ⟨2 * r.val + 1, by omega⟩)
              (η (idx ⟨2 * r.val + 2, by omega⟩)
                (idx ⟨2 * ((r.val + 2) % (n + 1)),
                  by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩)) x := by
        have h1 := ((hB.contDiff (idx ⟨2 * r.val + 2, by omega⟩)
          (idx ⟨2 * ((r.val + 2) % (n + 1)),
            by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩)).differentiable
          (by simp)).differentiableAt (x := x)
        have h2 := ((hη.contDiff (idx ⟨2 * r.val + 2, by omega⟩)
          (idx ⟨2 * ((r.val + 2) % (n + 1)),
            by have := Nat.mod_lt (r.val + 2) (by positivity : 0 < n + 1); omega⟩)).differentiable
          (by simp)).differentiableAt (x := x)
        exact (partialXi_add h1 (h2.const_mul t) _).trans (congrArg (_ + ·) (partialXi_smul h2 t _))
      cases hw : w r <;>
        simp only [csPertFactor, Fin.cases_succ, hw, Bool.false_eq_true, ↓reduceIte, csColIdxG,
          Fin.val_succ, boundedFamilyPrecompCLM_apply, boundedFamily_mul_apply, lp.coeFn_neg,
          lp.coeFn_add, lp.coeFn_zero, Pi.neg_apply, Pi.add_apply, Pi.zero_apply,
          hB.lpLift_apply, hη.lpLift_apply, hB.partialLpLift_apply, hη.partialLpLift_apply]
      · rw [hpd, mul_zero, add_zero]
      · ring
    rw [darbouxCSForm_def, hlp, _root_.map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.prod_sum, Finset.smul_sum, _root_.map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hps : (∏ a : Fin (n + 1), (t ^ (d a).val) • csPertFactor n B hB η hη x w a (d a)) =
        (∏ a : Fin (n + 1), t ^ (d a).val) •
          ∏ a : Fin (n + 1), csPertFactor n B hB η hη x w a (d a) := by
      ext idx
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bf_prod_applyG,
        Finset.prod_mul_distrib]
    rw [hps, Finset.prod_pow_eq_pow_sum, smul_comm, map_smul]
  have hderiv (x : MiwaSpace ι) : (∑ s, (if deg s = 1 then (1 : ℝ) else 0) • Ψ s x) =
      ((n + 1 : ℝ)) • darbouxVariationBulkForm n B hB η hη x +
        extDeriv (darbouxVariationBdyForm n B hB η hη) x := by
    ext v
    let S : Finset ι := Finset.univ.biUnion fun r : Fin (2 * n + 1) ↦ (v r).support
    let e : Fin S.card ↪ ι := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hvS (r : Fin (2 * n + 1)) : (v r).support ⊆ Finset.image e Finset.univ := fun i hi ↦
      Finset.mem_image.mpr ⟨S.equivFin ⟨i, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hi⟩⟩,
        Finset.mem_univ _, by simp [e]⟩
    have hd1 : HasDerivAt (fun t : ℝ ↦ darbouxCSForm n
        (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x v)
        ((∑ s, (if deg s = 1 then (1 : ℝ) else 0) • Ψ s x) v) 0 := by
      simp_rw [hpoly _ x, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      exact HasDerivAt.fun_sum fun s _ ↦ (hasDerivAt_pow_zero (deg s)).mul_const (Ψ s x v)
    have hconn (t : ℝ) : restrictedConn e (fun i j y ↦ B i j y + t * η i j y) =
        restrictedConn e B + t • restrictedConn e η := by
      ext a b y w; simp [restrictedConn_apply]; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ darbouxCSForm n
        (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x v)
        ((apply ℝ (MiwaSpace ι) ℝ v) (castDiffForm (show 1 + 2 * n = 2 * n + 1 by omega)
          (((n + 1 : ℝ)) • trForm (wedgeMat (restrictedConn e η)
            (wedgePowMat (curvatureForm (restrictedConn e B)) n))) x +
          extDeriv (chernSimonsBoundaryForm n (restrictedConn e B) (restrictedConn e η)) x)) 0 :=
      HasDerivAt.congr_of_eventuallyEq ((apply ℝ (MiwaSpace ι) ℝ v).hasFDerivAt.comp_hasDerivAt 0
        (variation_chernSimonsForm n (hB.isSmoothMatrixForm_restrictedConn e)
          (hη.isSmoothMatrixForm_restrictedConn e) x))
        (Filter.Eventually.of_forall fun t ↦
          (darbouxCSForm_eq_chernSimonsForm_of_subset e n _ (hB.add (hη.smul t)) x v
            hvS).trans (congrArg (fun M ↦ chernSimonsForm n M x v) (hconn t)))
    have hed : extDeriv (darbouxVariationBdyForm n B hB η hη) x v =
        extDeriv (chernSimonsBoundaryForm n (restrictedConn e B) (restrictedConn e η)) x v := by
      rw [extDeriv_apply ((contDiff_darbouxVariationBdyForm n B hB η hη).differentiable
          (by simp)).differentiableAt v,
        extDeriv_apply (((hB.isSmoothMatrixForm_restrictedConn e).contDiff_chernSimonsBoundaryForm
          (hη.isSmoothMatrixForm_restrictedConn e) n).differentiable (by simp)).differentiableAt v]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show (fun y ↦ darbouxVariationBdyForm n B hB η hη y (i.removeNth v)) =
            fun y ↦ chernSimonsBoundaryForm n (restrictedConn e B) (restrictedConn e η) y
              (i.removeNth v) from funext fun y ↦
            darbouxVariationBdyForm_eq_chernSimonsBoundaryForm_of_subset e n B hB η hη y
              (i.removeNth v) (fun r ↦ hvS (i.succAbove r))]
    simpa only [apply_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, castDiffForm_smul, Pi.smul_apply,
      darbouxVariationBulkForm_eq_trForm_of_subset e n B hB η hη x v hvS, hed] using
      hd1.unique hd2
  exact ⟨(Fin n → Bool) × (Fin (n + 1) → Fin 3), inferInstance, deg, Ψ, hΨ, hpoly, hderiv⟩

/-- Pointwise first variation of `\mathsf{L}^{(2n+1)} = CS_{2n+1}(\boldsymbol{B})` on
`MiwaSpace ι`: `(n + 1)\,\mathrm{Tr}(\boldsymbol{\eta}\wedge\boldsymbol{F}_B^{\wedge n}) +`
`\mathrm{d}\Theta_{2n}(\boldsymbol{B}, \boldsymbol{\eta})`. -/
theorem variation_darbouxCSForm (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    HasDerivAt (fun t : ℝ ↦ darbouxCSForm n
        (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x)
      (((n + 1 : ℝ)) • darbouxVariationBulkForm n B hB η hη x +
        extDeriv (darbouxVariationBdyForm n B hB η hη) x) 0 := by
  rcases darbouxCSForm_add_smul_poly n B hB η hη with ⟨κ, _, deg, Ψ, _, hpoly, hderiv⟩
  simp_rw [hpoly _ x, ← hderiv x]
  exact HasDerivAt.fun_sum fun s _ ↦ (hasDerivAt_pow_zero (deg s)).smul_const (Ψ s x)

/-- The `(2n + 1)`-form Darboux-KP Chern-Simons action
`\int_{\mathcal{V}_{2n+1}} \mathsf{L}^{(2n+1)}` over a smooth singular `(2n + 1)`-chain `c` in
`MiwaSpace ι`. -/
noncomputable def darbouxCSAction (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * n + 1) →₀ ℝ) : ℝ :=
  TauCeti.chainIntegral c (darbouxCSForm n B hB)

theorem darbouxCSAction_def (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * n + 1) →₀ ℝ) :
    darbouxCSAction n B hB c = TauCeti.chainIntegral c (darbouxCSForm n B hB) := by rfl

@[simp] theorem darbouxCSAction_zero_chain (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : darbouxCSAction n B hB 0 = 0 :=
  TauCeti.chainIntegral_zero (I := 𝓘(ℝ, MiwaSpace ι)) (darbouxCSForm n B hB)

@[simp] theorem darbouxCSAction_add_chain (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B)
    (c₁ c₂ : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * n + 1) →₀ ℝ) :
    darbouxCSAction n B hB (c₁ + c₂) = darbouxCSAction n B hB c₁ + darbouxCSAction n B hB c₂ :=
  TauCeti.chainIntegral_add (I := 𝓘(ℝ, MiwaSpace ι)) c₁ c₂ (darbouxCSForm n B hB)

@[simp] theorem darbouxCSAction_smul_chain (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (r : ℝ)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * n + 1) →₀ ℝ) :
    darbouxCSAction n B hB (r • c) = r • darbouxCSAction n B hB c :=
  TauCeti.chainIntegral_smul (I := 𝓘(ℝ, MiwaSpace ι)) r c (darbouxCSForm n B hB)

theorem darbouxCSAction_one (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) 3 →₀ ℝ) :
    darbouxCSAction 1 B hB c = (1 / 3 : ℝ) * darbouxKPAction B hB c := by
  rw [darbouxCSAction_def, darbouxCSForm_one,
    show (darbouxCS3Form B hB : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 3) =
        (1 / 3 : ℝ) • darbouxKPLagrangian3Form B hB from
      funext fun x ↦ darbouxCS3Form_def B hB x]
  have hsm : TauCeti.chainIntegral c ((1 / 3 : ℝ) •
      (darbouxKPLagrangian3Form B hB :
        TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 3)) =
      (1 / 3 : ℝ) • TauCeti.chainIntegral c (darbouxKPLagrangian3Form B hB) :=
    TauCeti.chainIntegral_smul_form c (1 / 3 : ℝ) (darbouxKPLagrangian3Form B hB)
  exact hsm.trans (by rw [darbouxKPAction_def, smul_eq_mul])

private lemma chainIntegral_finset_sumG {k : ℕ}
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) k →₀ ℝ) {κ : Type*} (S : Finset κ)
    (ψ : κ → MiwaSpace ι → MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ) (hψ : ∀ s ∈ S, ContDiff ℝ ∞ (ψ s))
    (a : κ → ℝ) :
    TauCeti.chainIntegral c (fun x ↦ ∑ s ∈ S, a s • ψ s x) =
      ∑ s ∈ S, a s * TauCeti.chainIntegral c (ψ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact TauCeti.chainIntegral_zero_form c
  | @insert i S hi ih =>
    let φ₁ : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ k := a i • ψ i
    let φ₂ : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ k :=
      fun x ↦ ∑ s ∈ S, a s • ψ s x
    have hsm {φ : MiwaSpace ι → MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ} (hφ : ContDiff ℝ ∞ φ) :
        TauCeti.IsSmoothForm 𝓘(ℝ, MiwaSpace ι) 0 φ :=
      TauCeti.isSmoothForm_modelSpace_iff.mpr (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ ∞))
    have h1 := hsm ((hψ i (Finset.mem_insert_self i S)).const_smul (a i))
    have h2 := hsm (ContDiff.sum fun s hs ↦ (hψ s (Finset.mem_insert_of_mem hs)).const_smul (a s))
    rw [Finset.sum_insert hi, ← ih fun s hs ↦ hψ s (Finset.mem_insert_of_mem hs)]
    exact (congrArg (TauCeti.chainIntegral c) (funext fun x ↦ Finset.sum_insert hi :
        (fun x ↦ ∑ s ∈ insert i S, a s • ψ s x :
          TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ k) = φ₁ + φ₂)).trans
      ((TauCeti.chainIntegral_add_form c h1 h2).trans
        (congrArg (· + TauCeti.chainIntegral c φ₂) (TauCeti.chainIntegral_smul_form c _ _)))

/-- First variation of `darbouxCSAction n` over an arbitrary smooth singular `(2n + 1)`-chain
`c` in `MiwaSpace ι`. -/
theorem variation_darbouxCSAction (n : ℕ) (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η)
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) (2 * n + 1) →₀ ℝ) :
    HasDerivAt (fun t : ℝ ↦ darbouxCSAction n
        (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) c)
      ((n + 1 : ℝ) * TauCeti.chainIntegral c (darbouxVariationBulkForm n B hB η hη) +
        TauCeti.chainIntegral c (extDeriv (darbouxVariationBdyForm n B hB η hη))) 0 := by
  rcases darbouxCSForm_add_smul_poly n B hB η hη with ⟨κ, _, deg, Ψ, hΨ, hpoly, hderiv⟩
  let bulk : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n + 1) :=
    darbouxVariationBulkForm n B hB η hη
  let bdy : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n + 1) :=
    extDeriv (darbouxVariationBdyForm n B hB η hη)
  have hsm {φ : MiwaSpace ι → MiwaSpace ι [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ} (hφ : ContDiff ℝ ∞ φ) :
      TauCeti.IsSmoothForm 𝓘(ℝ, MiwaSpace ι) 0 φ :=
    TauCeti.isSmoothForm_modelSpace_iff.mpr (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ ∞))
  have hder_eq : (∑ s, (if deg s = 1 then (1 : ℝ) else 0) * TauCeti.chainIntegral c (Ψ s)) =
      (n + 1 : ℝ) * TauCeti.chainIntegral c bulk + TauCeti.chainIntegral c bdy :=
    (chainIntegral_finset_sumG c Finset.univ Ψ (fun s _ ↦ hΨ s) _).symm.trans
      ((congrArg (TauCeti.chainIntegral c) (funext hderiv :
        (fun x ↦ ∑ s, (if deg s = 1 then (1 : ℝ) else 0) • Ψ s x :
          TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n + 1)) =
        ((n + 1 : ℝ)) • bulk + bdy)).trans
      ((TauCeti.chainIntegral_add_form c
        (hsm ((contDiff_darbouxVariationBulkForm n B hB η hη).const_smul ((n + 1 : ℝ))))
        (hsm (TauCeti.contDiff_extDeriv (contDiff_darbouxVariationBdyForm n B hB η hη)
          (by simp)))).trans
      (congrArg (· + TauCeti.chainIntegral c bdy)
        ((TauCeti.chainIntegral_smul_form c ((n + 1 : ℝ)) bulk).trans (smul_eq_mul _ _)))))
  rw [show (fun t : ℝ ↦ darbouxCSAction n (fun i j y ↦ B i j y + t * η i j y)
      (hB.add (hη.smul t)) c) =
      fun t : ℝ ↦ ∑ s, (t ^ deg s) * TauCeti.chainIntegral c (Ψ s) from funext fun t ↦ by
    rw [darbouxCSAction_def, (by ext x : 1; exact hpoly t x :
      (darbouxCSForm n _ (hB.add (hη.smul t)) :
        TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n + 1)) =
      fun x ↦ ∑ s, (t ^ deg s) • Ψ s x)]
    exact chainIntegral_finset_sumG c Finset.univ Ψ (fun s _ ↦ hΨ s) (fun s ↦ t ^ deg s),
    ← hder_eq]
  exact HasDerivAt.fun_sum fun s _ ↦ (hasDerivAt_pow_zero (deg s)).mul_const _

/-- First variation of `\int_{c'} \mathsf{L}^{(2n+1)}` over any closed smooth singular
`(2n + 1)`-cycle `c'` in `MiwaSpace ι`: Stokes' theorem kills `\mathrm{d}\Theta_{2n}`. -/
theorem variation_darbouxCSIntegration_of_cycle {ι : Type} (n : ℕ)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
    {c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι)
      (MiwaSpace ι) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (2 * n + 1)}
    (hc' : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι)
      (MiwaSpace ι) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d (2 * n + 1) (2 * n)).hom c' = 0) :
    HasDerivAt (fun t : ℝ ↦ (TauCeti.integrationCochain (darbouxCSForm n
        (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)))).hom c')
      ((n + 1 : ℝ) * (TauCeti.integrationCochain (darbouxVariationBulkForm n B hB η hη)).hom c')
      0 := by
  let c := (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι)
    (MiwaSpace ι) : SSet).chainsLinearEquivFinsupp ℝ (2 * n + 1) c'
  have hcoch (φ : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n + 1)) :
      (TauCeti.integrationCochain φ).hom c' = TauCeti.chainIntegral c φ :=
    TauCeti.integrationCochain_apply φ c'
  let ψ : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ (2 * n) :=
    darbouxVariationBdyForm n B hB η hη
  have hψ : TauCeti.IsSmoothForm 𝓘(ℝ, MiwaSpace ι) 1 ψ := TauCeti.isSmoothForm_modelSpace_iff.mpr
    ((contDiff_darbouxVariationBdyForm n B hB η hη).of_le (by simp))
  have hstokes : TauCeti.chainIntegral c (extDeriv (darbouxVariationBdyForm n B hB η hη)) = 0 :=
    (hcoch _).symm.trans ((congrArg (fun (ξ : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι)
        (MiwaSpace ι) ℝ (2 * n + 1)) ↦ (TauCeti.integrationCochain ξ).hom c')
      (funext fun x ↦ (TauCeti.mextDeriv_eq_extDeriv ψ x).symm)).trans
      (TauCeti.integrationCochain_mextDeriv_apply_eq_zero hψ hc'))
  have hfun : (fun t : ℝ ↦ (TauCeti.integrationCochain (darbouxCSForm n
        (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)))).hom c') =
      fun t : ℝ ↦ darbouxCSAction n (fun i j y ↦ B i j y + t * η i j y)
        (hB.add (hη.smul t)) c := funext fun t ↦
    (hcoch _).trans (darbouxCSAction_def n _ (hB.add (hη.smul t)) c).symm
  have hder : (n + 1 : ℝ) * TauCeti.chainIntegral c (darbouxVariationBulkForm n B hB η hη) +
      TauCeti.chainIntegral c (extDeriv (darbouxVariationBdyForm n B hB η hη)) =
      (n + 1 : ℝ) * (TauCeti.integrationCochain (darbouxVariationBulkForm n B hB η hη)).hom c' :=
    by rw [hstokes, add_zero]; exact congrArg ((n + 1 : ℝ) * ·) (hcoch _).symm
  exact hfun ▸ hder ▸ variation_darbouxCSAction n B hB η hη c

end GeneralVariationTheorems
end Papers.arxiv_2305_03182
