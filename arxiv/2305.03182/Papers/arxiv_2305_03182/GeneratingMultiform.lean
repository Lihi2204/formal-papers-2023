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

public import Papers.arxiv_2305_03182.DarbouxChernSimons

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.Geometry.Manifold.ContMDiff.OnSubset
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Restricted Variations, Exact Darboux-KP Criticality, and Coordinate Non-Invariance

Section 4 (`main.tex:475–498`) of `arXiv:2305.03182v1`:
* Restricted first variation of `darbouxCS3Form` and Equation `(4.1)` on closed `3`-cycles.
* Exact equivalence `IsCriticalDarboux3Point B hB ↔ IsDarbouxKPSolution B` via Stokes' theorem
  on small `4`-simplices (`isCriticalDarboux3Point_iff_isDarbouxKPSolution`).
* Nonvanishing-curvature critical point on `expDarbouxField`.
* Coordinate non-invariance under linear coordinate shears (`coordShear`).
-/

public section
namespace Papers.arxiv_2305_03182
open ContinuousAlternatingMap
open scoped ContDiff Manifold

section RestrictedVariation3Form
variable {ι : Type*}

private lemma cdPrecomp {α : Type*} (g : α → ι × ι) {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) :
    ContDiff ℝ ∞ fun x ↦ boundedFamilyPrecompCLM g (hB.lpLift x) :=
  (boundedFamilyPrecompCLM g).contDiff.comp hB.contDiff_lpLift
private lemma cdPrecompPart {α : Type*} (g : α → ι × ι × ι) {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) :
    ContDiff ℝ ∞ fun x ↦ boundedFamilyPrecompCLM g (hB.partialLpLift x) :=
  (boundedFamilyPrecompCLM g).contDiff.comp hB.contDiff_partialLpLift
private lemma miwaSeries_range {k : ℕ} [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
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

/-- `\ell^\infty` coefficient family for the restricted-variation bulk `3`-form. -/
noncomputable def darbouxVariationBulk3Lp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) : BoundedFamily (Fin 3 → ι) :=
  (boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx 0, idx 1, idx 2)) (hB.partialLpLift x) -
    boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx 1, idx 0)) (hB.lpLift x) *
      boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx 0, idx 2)) (hB.lpLift x)) *
    boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx 2, idx 1)) (hη.lpLift x)
@[simp] theorem darbouxVariationBulk3Lp_apply (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) (idx : Fin 3 → ι) :
    darbouxVariationBulk3Lp B hB η hη x idx =
      darbouxResidual B (idx 0) (idx 1) (idx 2) x * η (idx 2) (idx 1) x := by
  simp only [darbouxVariationBulk3Lp, boundedFamily_mul_apply, lp.coeFn_sub, Pi.sub_apply,
    boundedFamilyPrecompCLM_apply, hB.partialLpLift_apply, hB.lpLift_apply, hη.lpLift_apply,
    darbouxResidual_def]
theorem contDiff_darbouxVariationBulk3Lp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) : ContDiff ℝ ∞ (darbouxVariationBulk3Lp B hB η hη) :=
  ((cdPrecompPart (fun idx : Fin 3 → ι ↦ (idx 0, idx 1, idx 2)) hB).sub
    ((cdPrecomp (fun idx : Fin 3 → ι ↦ (idx 1, idx 0)) hB).mul
      (cdPrecomp (fun idx : Fin 3 → ι ↦ (idx 0, idx 2)) hB))).mul
    (cdPrecomp (fun idx : Fin 3 → ι ↦ (idx 2, idx 1)) hη)

/-- Bulk `3`-form `\mathrm{Tr}(\boldsymbol{\eta}\wedge\boldsymbol{F}_B)` on `MiwaSpace ι`. -/
noncomputable def darbouxVariationBulk3Form (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin 3]→L[ℝ] ℝ :=
  miwaSeriesCLM 3 (darbouxVariationBulk3Lp B hB η hη x)
theorem darbouxVariationBulk3Form_def (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    darbouxVariationBulk3Form B hB η hη x =
      miwaSeriesCLM 3 (darbouxVariationBulk3Lp B hB η hη x) := by rfl
theorem contDiff_darbouxVariationBulk3Form (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) : ContDiff ℝ ∞ (darbouxVariationBulk3Form B hB η hη) :=
  (miwaSeriesCLM 3).contDiff.comp (contDiff_darbouxVariationBulk3Lp B hB η hη)
theorem darbouxVariationBulk3Form_eq_sum [Fintype ι] (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    darbouxVariationBulk3Form B hB η hη x = ∑ a : ι, ∑ b : ι, ∑ c : ι,
      ((partialXi a (B b c) x - B b a x * B a c x) * η c b x) • dXiWedge 3 ![a, b, c] x := by
  rw [darbouxVariationBulk3Form_def, miwaSeriesCLM_eq_sum_dXiWedge 3 _ x]
  let e3 : (ι × ι × ι) ≃ (Fin 3 → ι) := ⟨fun t ↦ ![t.1, t.2.1, t.2.2],
    fun idx ↦ (idx 0, idx 1, idx 2), fun _ ↦ rfl, fun idx ↦ by ext m; fin_cases m <;> rfl⟩
  rw [← Equiv.sum_comp e3]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  change darbouxVariationBulk3Lp B hB η hη x ![a, b, c] • dXiWedge 3 ![a, b, c] x = _
  rw [darbouxVariationBulk3Lp_apply, darbouxResidual_def]; rfl
theorem darbouxVariationBulk3Form_basis (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) (p q r : ι) :
    darbouxVariationBulk3Form B hB η hη x ![miwaBasisVec p, miwaBasisVec q, miwaBasisVec r] =
      ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) *
        (darbouxResidual B (![p, q, r] (σ 0)) (![p, q, r] (σ 1)) (![p, q, r] (σ 2)) x *
          η (![p, q, r] (σ 2)) (![p, q, r] (σ 1)) x) := by
  rw [darbouxVariationBulk3Form_def, show (![miwaBasisVec p, miwaBasisVec q, miwaBasisVec r] :
      Fin 3 → MiwaSpace ι) = fun m ↦ miwaBasisVec (![p, q, r] m) from
      funext fun m ↦ by fin_cases m <;> rfl, miwaSeriesCLM_basis]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [Function.comp_apply]

/-- `\ell^\infty` coefficient family for `\mathrm{Tr}(\boldsymbol{B}\wedge\boldsymbol{\eta})`. -/
noncomputable def darbouxVariationBdy2Lp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) : BoundedFamily (Fin 2 → ι) :=
  boundedFamilyPrecompCLM (fun idx : Fin 2 → ι ↦ (idx 0, idx 1)) (hB.lpLift x) *
    boundedFamilyPrecompCLM (fun idx : Fin 2 → ι ↦ (idx 1, idx 0)) (hη.lpLift x)
@[simp] theorem darbouxVariationBdy2Lp_apply (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) (idx : Fin 2 → ι) :
    darbouxVariationBdy2Lp B hB η hη x idx = B (idx 0) (idx 1) x * η (idx 1) (idx 0) x := by
  simp only [darbouxVariationBdy2Lp, boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply,
    hB.lpLift_apply, hη.lpLift_apply]
theorem contDiff_darbouxVariationBdy2Lp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) : ContDiff ℝ ∞ (darbouxVariationBdy2Lp B hB η hη) :=
  (cdPrecomp (fun idx : Fin 2 → ι ↦ (idx 0, idx 1)) hB).mul
    (cdPrecomp (fun idx : Fin 2 → ι ↦ (idx 1, idx 0)) hη)

/-- Boundary `2`-form `\mathrm{Tr}(\boldsymbol{B}\wedge\boldsymbol{\eta})` on `MiwaSpace ι`. -/
noncomputable def darbouxVariationBdy2Form (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin 2]→L[ℝ] ℝ :=
  miwaSeriesCLM 2 (darbouxVariationBdy2Lp B hB η hη x)
theorem darbouxVariationBdy2Form_def (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    darbouxVariationBdy2Form B hB η hη x =
      miwaSeriesCLM 2 (darbouxVariationBdy2Lp B hB η hη x) := by rfl
theorem contDiff_darbouxVariationBdy2Form (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) : ContDiff ℝ ∞ (darbouxVariationBdy2Form B hB η hη) :=
  (miwaSeriesCLM 2).contDiff.comp (contDiff_darbouxVariationBdy2Lp B hB η hη)

private def pairFin2 (m : ℕ) : (Fin m × Fin m) ≃ (Fin 2 → Fin m) :=
  ⟨fun q ↦ ![q.1, q.2], fun α ↦ (α 0, α 1), fun _ ↦ rfl, fun α ↦ by ext i; fin_cases i <;> rfl⟩
private lemma pairFin2_apply (m : ℕ) (p : Fin m × Fin m) : pairFin2 m p = ![p.1, p.2] := rfl

/-- On vectors supported in `Finset.image e Finset.univ`, `darbouxVariationBulk3Form` agrees with
`trForm (wedgeMat (restrictedConn e η) (curvatureForm (restrictedConn e B)))`. -/
theorem darbouxVariationBulk3Form_eq_trForm_of_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) (v : Fin 3 → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    darbouxVariationBulk3Form B hB η hη x v =
      trForm (wedgeMat (restrictedConn e η) (curvatureForm (restrictedConn e B))) x v := by
  have hw (a r : Fin m) (w : Fin 2 → MiwaSpace ι)
      (hw : ∀ s, (w s).support ⊆ Finset.image e Finset.univ) :
      curvatureForm (restrictedConn e B) r a x w =
        (∑ j : Fin m, darbouxResidual B (e j) (e r) (e a) x • dXiWedge 2 ![e j, e r] x) w := by
    rw [curvatureForm_restrictedConn_eq_restrictedCurvEntry_of_subset e B hB r a x w
        (Finset.union_subset (hw 0) (hw 1)), restrictedCurvEntry_def,
      miwaSeries_range e _ x w hw, ← Equiv.sum_comp (pairFin2 m), Fintype.sum_prod_type,
      ContinuousAlternatingMap.sum_apply]
    simp_rw [pairFin2_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [restrictedCurvLp_apply, hs])
      (fun h ↦ absurd (Finset.mem_univ r) h)]
    have hc : e ∘ ![j, r] = ![e j, e r] := funext fun i ↦ by fin_cases i <;> rfl
    simp only [restrictedCurvLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, hc]
    rfl
  have hed : trForm (wedgeMat (restrictedConn e η) (curvatureForm (restrictedConn e B))) x v =
      ∑ a : Fin m, ∑ r : Fin m, ∑ j : Fin m, (η (e a) (e r) x *
        darbouxResidual B (e j) (e r) (e a) x) * dXiWedge 3 ![e a, e j, e r] x v := by
    simp only [trForm_apply, wedgeMat_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show ((restrictedConn e η a r x).wedge (curvatureForm (restrictedConn e B) r a x)) v =
        ((restrictedConn e η a r x).wedge (∑ j : Fin m,
          darbouxResidual B (e j) (e r) (e a) x • dXiWedge 2 ![e j, e r] x)) v by
        simp only [wedge_def, pairedWedge_apply]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦
          congrArg _ (congrArg _ (hw a r _ fun _ ↦ hv _))),
      wedge_def, pairedWedge_sum_right, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← wedge_def, restrictedConn_apply, wedge_smul_left, wedge_smul_right,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      smul_eq_mul, show (dXi (e a) x).wedge (dXiWedge 2 ![e j, e r] x) =
        dXiWedge 3 ![e a, e j, e r] x by rw [dXiWedge_three, dXiWedge_two]]; ring
  let p3 : Fin m × Fin m × Fin m ≃ (Fin 3 → Fin m) :=
    ⟨fun t ↦ ![t.2.2, t.2.1, t.1], fun α ↦ (α 2, α 1, α 0),
     fun _ ↦ rfl, fun α ↦ by ext i; fin_cases i <;> rfl⟩
  have hcyc (a r j : Fin m) : e ∘ ![j, r, a] =
      ![e a, e j, e r] ∘ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) := by
    ext i; fin_cases i <;> rfl
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) : ℝ) = 1 :=
    by rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; norm_num
  rw [hed, darbouxVariationBulk3Form_def, miwaSeries_range e _ x v hv, ← Equiv.sum_comp p3]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  change darbouxVariationBulk3Lp B hB η hη x (e ∘ ![j, r, a]) *
    dXiWedge 3 (e ∘ ![j, r, a]) x v = _
  rw [darbouxVariationBulk3Lp_apply, show (e ∘ ![j, r, a]) 0 = e j from rfl,
    show (e ∘ ![j, r, a]) 1 = e r from rfl, show (e ∘ ![j, r, a]) 2 = e a from rfl, hcyc,
    dXiWedge_comp_perm, hsign, ContinuousAlternatingMap.smul_apply, smul_eq_mul, one_mul]; ring

/-- On vectors supported in `Finset.image e Finset.univ`, `darbouxVariationBdy2Form` agrees with
`trForm (wedgeMat (restrictedConn e B) (restrictedConn e η))`. -/
theorem darbouxVariationBdy2Form_eq_trForm_of_subset [DecidableEq ι] {m : ℕ} (e : Fin m ↪ ι)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) (v : Fin 2 → MiwaSpace ι)
    (hv : ∀ r, (v r).support ⊆ Finset.image e Finset.univ) :
    darbouxVariationBdy2Form B hB η hη x v =
      trForm (wedgeMat (restrictedConn e B) (restrictedConn e η)) x v := by
  rw [darbouxVariationBdy2Form_def, miwaSeries_range e _ x v hv, trForm_apply,
    ContinuousAlternatingMap.sum_apply, ← Equiv.sum_comp (pairFin2 m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [wedgeMat_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show e ∘ pairFin2 m (a, r) = ![e a, e r] from funext fun i ↦ by fin_cases i <;> rfl]
  simp [restrictedConn_apply, wedge_smul_left, wedge_smul_right, ← dXiWedge_two]; ring

private noncomputable def bf2 (u v : Fin 3) (F : BoundedFamily (ι × ι)) :=
  boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx u, idx v)) F
private noncomputable def bf3 (a u v : Fin 3) (dG : BoundedFamily (ι × ι × ι)) :=
  boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx a, idx u, idx v)) dG
private noncomputable def lagrQuad (F : BoundedFamily (ι × ι)) (dG : BoundedFamily (ι × ι × ι)) :
    BoundedFamily (Fin 3 → ι) :=
  (1 / 2 : ℝ) • ((bf2 2 1 F * bf3 0 1 2 dG - bf2 1 2 F * bf3 0 2 1 dG) +
    (bf2 1 0 F * bf3 2 0 1 dG - bf2 0 1 F * bf3 2 1 0 dG) +
    (bf2 0 2 F * bf3 1 2 0 dG - bf2 2 0 F * bf3 1 0 2 dG))
private noncomputable def lagrCub (F G H : BoundedFamily (ι × ι)) : BoundedFamily (Fin 3 → ι) :=
  bf2 2 0 F * bf2 0 1 G * bf2 1 2 H - bf2 2 1 F * bf2 1 0 G * bf2 0 2 H
private lemma cdLagrQuad {F : MiwaSpace ι → BoundedFamily (ι × ι)}
    {dG : MiwaSpace ι → BoundedFamily (ι × ι × ι)} (hF : ContDiff ℝ ∞ F)
    (hdG : ContDiff ℝ ∞ dG) : ContDiff ℝ ∞ fun x ↦ lagrQuad (F x) (dG x) := by
  have hb u v := (boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx u, idx v))).contDiff.comp hF
  have hdb a u v :=
    (boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx a, idx u, idx v))).contDiff.comp hdG
  exact (((((hb 2 1).mul (hdb 0 1 2)).sub ((hb 1 2).mul (hdb 0 2 1))).add
    (((hb 1 0).mul (hdb 2 0 1)).sub ((hb 0 1).mul (hdb 2 1 0)))).add
    (((hb 0 2).mul (hdb 1 2 0)).sub ((hb 2 0).mul (hdb 1 0 2)))).const_smul _
private lemma cdLagrCub {F G H : MiwaSpace ι → BoundedFamily (ι × ι)}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ fun x ↦ lagrCub (F x) (G x) (H x) := by
  have hb (X : MiwaSpace ι → BoundedFamily (ι × ι)) (hX : ContDiff ℝ ∞ X) (u v : Fin 3) :=
    (boundedFamilyPrecompCLM (fun idx : Fin 3 → ι ↦ (idx u, idx v))).contDiff.comp hX
  exact (((hb F hF 2 0).mul (hb G hG 0 1)).mul (hb H hH 1 2)).sub
    (((hb F hF 2 1).mul (hb G hG 1 0)).mul (hb H hH 0 2))
private lemma hasDerivAt_cubic3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v₀ v₁ v₂ v₃ : V) :
    HasDerivAt (fun t : ℝ ↦ v₀ + t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃) v₁ 0 := by
  convert (((hasDerivAt_const (0 : ℝ) v₀).add ((hasDerivAt_id (0 : ℝ)).smul_const v₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const v₂)).add
    ((hasDerivAt_pow 3 (0 : ℝ)).smul_const v₃) using 1 <;> [ (ext t; simp); simp ]

private lemma darbouxCS3Form_add_smul_decomp (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η) :
    ∃ Φ₂ Φ₃ : MiwaSpace ι → MiwaSpace ι [⋀^Fin 3]→L[ℝ] ℝ,
      ContDiff ℝ ∞ Φ₂ ∧ ContDiff ℝ ∞ Φ₃ ∧ ∀ (t : ℝ) (x : MiwaSpace ι),
        darbouxCS3Form (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x =
          darbouxCS3Form B hB x + t • ((2 : ℝ) • darbouxVariationBulk3Form B hB η hη x -
            extDeriv (darbouxVariationBdy2Form B hB η hη) x) +
            (t ^ 2) • Φ₂ x + (t ^ 3) • Φ₃ x := by
  classical
  let L₁ x := lagrQuad (hB.lpLift x) (hη.partialLpLift x) +
    lagrQuad (hη.lpLift x) (hB.partialLpLift x) + lagrCub (hη.lpLift x) (hB.lpLift x)
    (hB.lpLift x) + lagrCub (hB.lpLift x) (hη.lpLift x) (hB.lpLift x) +
    lagrCub (hB.lpLift x) (hB.lpLift x) (hη.lpLift x)
  let L₂ x := lagrQuad (hη.lpLift x) (hη.partialLpLift x) +
    lagrCub (hB.lpLift x) (hη.lpLift x) (hη.lpLift x) + lagrCub (hη.lpLift x) (hB.lpLift x)
    (hη.lpLift x) + lagrCub (hη.lpLift x) (hη.lpLift x) (hB.lpLift x)
  let L₃ x := lagrCub (hη.lpLift x) (hη.lpLift x) (hη.lpLift x)
  have hlp (t : ℝ) (x : MiwaSpace ι) :
      darbouxKPLagrangianLp (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x =
        darbouxKPLagrangianLp B hB x + t • L₁ x + (t ^ 2) • L₂ x + (t ^ 3) • L₃ x := by
    ext idx
    have hp (a u v : Fin 3) : partialXi (idx a)
        (fun y ↦ B (idx u) (idx v) y + t * η (idx u) (idx v) y) x =
        partialXi (idx a) (B (idx u) (idx v)) x + t * partialXi (idx a) (η (idx u) (idx v)) x :=
      (partialXi_add ((hB.contDiff _ _).differentiable (by simp)).differentiableAt
        (((hη.contDiff _ _).differentiable (by simp)).differentiableAt.const_mul t) _).trans
        (congrArg (_ + ·) (partialXi_smul
          ((hη.contDiff _ _).differentiable (by simp)).differentiableAt t _))
    simp only [darbouxKPLagrangianLp_apply, darbouxKPLagrangianComp_def, lp.coeFn_add,
      lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L₁,
      L₂, L₃, lagrQuad, lagrCub, bf2, bf3, boundedFamily_mul_apply, boundedFamilyPrecompCLM_apply,
      hB.lpLift_apply, hB.partialLpLift_apply, hη.lpLift_apply, hη.partialLpLift_apply, hp]; ring
  have hlin (x : MiwaSpace ι) : (1 / 3 : ℝ) • miwaSeriesCLM 3 (L₁ x) =
      (2 : ℝ) • darbouxVariationBulk3Form B hB η hη x -
        extDeriv (darbouxVariationBdy2Form B hB η hη) x := by
    ext v
    let S : Finset ι := Finset.univ.biUnion fun r : Fin 3 ↦ (v r).support
    let e : Fin S.card ↪ ι := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hvS (r : Fin 3) : (v r).support ⊆ Finset.image e Finset.univ := fun i hi ↦
      Finset.mem_image.mpr ⟨S.equivFin ⟨i, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hi⟩⟩,
        Finset.mem_univ _, by simp [e]⟩
    have hd1 : HasDerivAt (fun t : ℝ ↦ darbouxCS3Form (fun i j y ↦ B i j y + t * η i j y)
        (hB.add (hη.smul t)) x v) (((1 / 3 : ℝ) • miwaSeriesCLM 3 (L₁ x)) v) 0 := by
      rw [show (fun t : ℝ ↦ darbouxCS3Form (fun i j y ↦ B i j y + t * η i j y)
          (hB.add (hη.smul t)) x v) = fun t ↦ darbouxCS3Form B hB x v +
          t • (((1 / 3 : ℝ) • miwaSeriesCLM 3 (L₁ x)) v) + t ^ 2 • (((1 / 3 : ℝ) • miwaSeriesCLM 3
          (L₂ x)) v) + t ^ 3 • (((1 / 3 : ℝ) • miwaSeriesCLM 3 (L₃ x)) v) from funext fun t ↦ by
        simp only [darbouxCS3Form_def, darbouxKPLagrangian3Form_def, hlp t x, map_add, map_smul,
          ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        ring]
      exact hasDerivAt_cubic3 _ _ _ _
    have hconn (t : ℝ) : restrictedConn e (fun i j y ↦ B i j y + t * η i j y) =
        restrictedConn e B + t • restrictedConn e η := by
      ext a b y w; simp [restrictedConn_apply]; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ darbouxCS3Form (fun i j y ↦ B i j y + t * η i j y)
        (hB.add (hη.smul t)) x v) ((apply ℝ (MiwaSpace ι) ℝ v)
          ((2 : ℝ) • trForm (wedgeMat (restrictedConn e η) (curvatureForm (restrictedConn e B))) x
            - extDeriv (trForm (wedgeMat (restrictedConn e B) (restrictedConn e η))) x)) 0 :=
      HasDerivAt.congr_of_eventuallyEq ((apply ℝ (MiwaSpace ι) ℝ v).hasFDerivAt.comp_hasDerivAt 0
        (variation_chernSimonsForm_one (hB.isSmoothMatrixForm_restrictedConn e)
          (hη.isSmoothMatrixForm_restrictedConn e) x))
        (Filter.Eventually.of_forall fun t ↦
          (chernSimonsForm_one_restrictedConn_eq_of_subset e _ (hB.add (hη.smul t)) x v
            hvS).symm.trans (congrArg (fun M ↦ chernSimonsForm 1 M x v) (hconn t)))
    have hed : extDeriv (darbouxVariationBdy2Form B hB η hη) x v =
        extDeriv (trForm (wedgeMat (restrictedConn e B) (restrictedConn e η))) x v := by
      rw [extDeriv_apply ((contDiff_darbouxVariationBdy2Form B hB η hη).differentiable
          (by simp)).differentiableAt v,
        extDeriv_apply (((hB.isSmoothMatrixForm_restrictedConn e).wedgeMat
          (hη.isSmoothMatrixForm_restrictedConn e)).contDiff_trForm.differentiable
            (by simp)).differentiableAt v]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show (fun y ↦ darbouxVariationBdy2Form B hB η hη y (i.removeNth v)) =
            fun y ↦ trForm (wedgeMat (restrictedConn e B) (restrictedConn e η)) y (i.removeNth v)
            from funext fun y ↦ darbouxVariationBdy2Form_eq_trForm_of_subset e B hB η hη y
              (i.removeNth v) (fun r ↦ hvS (i.succAbove r))]
    simpa only [apply_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      darbouxVariationBulk3Form_eq_trForm_of_subset e B hB η hη x v hvS, hed] using hd1.unique hd2
  exact ⟨fun x ↦ (1 / 3 : ℝ) • miwaSeriesCLM 3 (L₂ x),
    fun x ↦ (1 / 3 : ℝ) • miwaSeriesCLM 3 (L₃ x),
    ((miwaSeriesCLM 3).contDiff.comp ((((cdLagrQuad hη.contDiff_lpLift
      hη.contDiff_partialLpLift).add (cdLagrCub hB.contDiff_lpLift hη.contDiff_lpLift
      hη.contDiff_lpLift)).add (cdLagrCub hη.contDiff_lpLift hB.contDiff_lpLift
      hη.contDiff_lpLift)).add (cdLagrCub hη.contDiff_lpLift hη.contDiff_lpLift
      hB.contDiff_lpLift))).const_smul _, ((miwaSeriesCLM 3).contDiff.comp
      (cdLagrCub hη.contDiff_lpLift hη.contDiff_lpLift hη.contDiff_lpLift)).const_smul _,
    fun t x ↦ by
      simp only [darbouxCS3Form_def, darbouxKPLagrangian3Form_def, hlp, map_add, map_smul,
        smul_add, smul_comm (1 / 3 : ℝ), hlin x]⟩

/-- Pointwise first variation of `darbouxCS3Form` on `MiwaSpace ι`:
`\delta CS_3(\boldsymbol{B}) = 2\,\mathrm{Tr}(\boldsymbol{\eta}\wedge\boldsymbol{F}_B) -`
`\mathrm{d}\,\mathrm{Tr}(\boldsymbol{B}\wedge\boldsymbol{\eta})`. -/
theorem variation_darbouxCS3Form (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B)
    (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η) (x : MiwaSpace ι) :
    HasDerivAt
      (fun t : ℝ ↦ darbouxCS3Form (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)) x)
      ((2 : ℝ) • darbouxVariationBulk3Form B hB η hη x -
        extDeriv (darbouxVariationBdy2Form B hB η hη) x) 0 := by
  rcases darbouxCS3Form_add_smul_decomp B hB η hη with ⟨Φ₂, Φ₃, _, _, hpoly⟩
  simp_rw [hpoly _ x]; exact hasDerivAt_cubic3 _ _ _ _

private lemma chainInt_add_smul {ι : Type*} {k : ℕ}
    (c : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) k →₀ ℝ) (a : ℝ)
    {φ ψ : MiwaSpace ι → MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    TauCeti.chainIntegral c (fun x ↦ φ x + a • ψ x) =
      TauCeti.chainIntegral c φ + a * TauCeti.chainIntegral c ψ := by
  let φ' : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ k := φ
  let ψ' : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ k := ψ
  have h1 := TauCeti.isSmoothForm_modelSpace_iff.mpr (hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ ∞))
  have h2 : TauCeti.IsSmoothForm 𝓘(ℝ, MiwaSpace ι) 0 (a • ψ') :=
    TauCeti.isSmoothForm_modelSpace_iff.mpr
      ((hψ.const_smul a).of_le (zero_le : (0 : WithTop ℕ∞) ≤ ∞))
  change TauCeti.chainIntegral c (φ' + a • ψ') =
    TauCeti.chainIntegral c φ' + a * TauCeti.chainIntegral c ψ'
  rw [TauCeti.chainIntegral_add_form c h1 h2, TauCeti.chainIntegral_smul_form c a ψ']; rfl

/-- Equation `(4.1)` (`main.tex:489`) over any closed smooth singular `3`-cycle `c'` in
`MiwaSpace ι`. -/
theorem variation_darbouxCS3Integration_of_cycle {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) (η : ι → ι → MiwaSpace ι → ℝ)
    (hη : IsUniformlySmoothField η)
    {c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι)
      (MiwaSpace ι) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 3}
    (hc' : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι)
      (MiwaSpace ι) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d 3 2).hom c' = 0) :
    HasDerivAt (fun t : ℝ ↦ (TauCeti.integrationCochain (darbouxCS3Form
        (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)))).hom c')
      (2 * (TauCeti.integrationCochain (darbouxVariationBulk3Form B hB η hη)).hom c') 0 := by
  rcases darbouxCS3Form_add_smul_decomp B hB η hη with ⟨Φ₂, Φ₃, hΦ₂, hΦ₃, hpoly⟩
  let c := (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι)
    (MiwaSpace ι) : SSet).chainsLinearEquivFinsupp ℝ 3 c'
  let bulk := darbouxVariationBulk3Form B hB η hη; let bdy := darbouxVariationBdy2Form B hB η hη
  have hbulk := contDiff_darbouxVariationBulk3Form B hB η hη
  have hbdy := contDiff_darbouxVariationBdy2Form B hB η hη
  have hed_cd : ContDiff ℝ ∞ (extDeriv bdy) := TauCeti.contDiff_extDeriv (r := ∞) hbdy (by simp)
  have hstokes : TauCeti.chainIntegral c (extDeriv bdy) = 0 :=
    (TauCeti.integrationCochain_apply _ c').symm.trans <| by
      rw [show (extDeriv bdy : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 3) =
        TauCeti.mextDeriv (I := 𝓘(ℝ, MiwaSpace ι)) bdy from
        funext fun x ↦ (TauCeti.mextDeriv_eq_extDeriv bdy x).symm]
      exact TauCeti.integrationCochain_mextDeriv_apply_eq_zero
        (TauCeti.isSmoothForm_modelSpace_iff.mpr (hbdy.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)))
        hc'
  let csT (t : ℝ) : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 3 :=
    darbouxCS3Form (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t))
  refine (hasDerivAt_cubic3 (TauCeti.chainIntegral c (darbouxCS3Form B hB))
    (2 * (TauCeti.integrationCochain bulk).hom c') (TauCeti.chainIntegral c Φ₂)
    (TauCeti.chainIntegral c Φ₃)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  change (TauCeti.integrationCochain (csT t)).hom c' = _
  rw [TauCeti.integrationCochain_apply (csT t) c', show csT t = fun x ↦ (((darbouxCS3Form B hB x +
      (t * 2) • bulk x) + (-t) • extDeriv bdy x) + (t ^ 2) • Φ₂ x) + (t ^ 3) • Φ₃ x from
      funext fun x ↦ by
        dsimp only [csT]; rw [hpoly t x]; ext v; simp [bulk, bdy, sub_eq_add_neg]; ring,
    chainInt_add_smul c (t ^ 3) ((((contDiff_darbouxCS3Form B hB).add (hbulk.const_smul _)).add
      (hed_cd.const_smul _)).add (hΦ₂.const_smul _)) hΦ₃,
    chainInt_add_smul c (t ^ 2) (((contDiff_darbouxCS3Form B hB).add (hbulk.const_smul _)).add
      (hed_cd.const_smul _)) hΦ₂,
    chainInt_add_smul c (-t) ((contDiff_darbouxCS3Form B hB).add (hbulk.const_smul _)) hed_cd,
    chainInt_add_smul c (t * 2) (contDiff_darbouxCS3Form B hB) hbulk, hstokes, mul_zero, add_zero,
    ← TauCeti.integrationCochain_apply (bulk : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι)
      (MiwaSpace ι) ℝ 3) c']
  simp; ring

/-- Finite-truncation Equation `(4.1)` for `restrictedConn e` over any closed smooth singular
`3`-cycle `c'` in `MiwaSpace ι`. -/
theorem variation_restrictedConn_CS3Integration_of_cycle {ι : Type} {m : ℕ} (e : Fin m ↪ ι)
    {B η : ι → ι → MiwaSpace ι → ℝ} (hB : ∀ i j, ContDiff ℝ ∞ (B i j))
    (hη : ∀ i j, ContDiff ℝ ∞ (η i j))
    {c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι)
      (MiwaSpace ι) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 3}
    (hc' : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι)
      (MiwaSpace ι) : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d 3 2).hom c' = 0) :
    HasDerivAt (fun t : ℝ ↦ (TauCeti.integrationCochain (chernSimonsForm 1
        (restrictedConn e (fun i j y ↦ B i j y + t * η i j y)))).hom c')
      (2 * (TauCeti.integrationCochain (trForm (wedgeMat (restrictedConn e η)
        (curvatureForm (restrictedConn e B))))).hom c') 0 := by
  have heq (t : ℝ) : restrictedConn e (fun i j y ↦ B i j y + t * η i j y) =
      restrictedConn e B + t • restrictedConn e η := by
    ext a b x v; simp [restrictedConn_apply]; ring
  simp_rw [heq]; exact variation_chernSimonsIntegration_one_of_cycle
    (isSmoothMatrixForm_restrictedConn e hB) (isSmoothMatrixForm_restrictedConn e hη) hc'
end RestrictedVariation3Form

section CriticalityEquivalence
/-- Critical-point condition for the `3`-dimensional Darboux-KP Chern-Simons action under
restricted variations `\delta\boldsymbol{B} = \boldsymbol{\eta}` over all closed `3`-cycles. -/
def IsCriticalDarboux3Point {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) : Prop :=
  ∀ (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
    (c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).X 3),
    (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d 3 2).hom c' = 0 →
    HasDerivAt (fun t : ℝ ↦ (TauCeti.integrationCochain (darbouxCS3Form
      (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)))).hom c') 0 0

@[simp] theorem isCriticalDarboux3Point_iff {ι : Type} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) :
    IsCriticalDarboux3Point B hB ↔
      ∀ (η : ι → ι → MiwaSpace ι → ℝ) (hη : IsUniformlySmoothField η)
        (c' : ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) :
          SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 3),
        (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) : SSet).chainComplex
          (ModuleCat.of ℝ ℝ)).d 3 2).hom c' = 0 →
        HasDerivAt (fun t : ℝ ↦ (TauCeti.integrationCochain (darbouxCS3Form
          (fun i j y ↦ B i j y + t * η i j y) (hB.add (hη.smul t)))).hom c') 0 0 := Iff.rfl

/-- Every Darboux-KP solution is unconditionally a critical point of the `3`-dimensional
Chern-Simons action under restricted variations. -/
theorem isCriticalDarboux3Point_of_isDarbouxKPSolution {ι : Type} {B : ι → ι → MiwaSpace ι → ℝ}
    (hSol : IsDarbouxKPSolution B) (hB : IsUniformlySmoothField B) :
    IsCriticalDarboux3Point B hB := by
  classical
  intro η hη c' hc'
  have hbulk0 : darbouxVariationBulk3Form B hB η hη = 0 := by
    ext x v; change _ = (0 : ℝ)
    rw [darbouxVariationBulk3Form_def, miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset _ 0 v
      (Finset.univ.biUnion fun r : Fin 3 ↦ (v r).support)
      fun r ↦ Finset.subset_biUnion_of_mem (fun a ↦ (v a).support) (Finset.mem_univ r)]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    by_cases hinj : Function.Injective idx
    · rw [darbouxVariationBulk3Lp_apply, hSol.darbouxResidual_eq_zero x (hinj.ne (by decide))
        (hinj.ne (by decide)) (hinj.ne (by decide)), zero_mul, zero_mul]
    · rw [dXiWedge_eq_zero_of_not_injective hinj 0]; simp
  have hz : (TauCeti.integrationCochain (darbouxVariationBulk3Form B hB η hη :
      TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 3)).hom c' = 0 :=
    (TauCeti.integrationCochain_apply (darbouxVariationBulk3Form B hB η hη :
      TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 3) c').trans <|
      (congrArg (TauCeti.chainIntegral _) (hbulk0 :
        (darbouxVariationBulk3Form B hB η hη :
          TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 3) = 0)).trans
        (TauCeti.chainIntegral_zero_form _)
  simpa [hz] using variation_darbouxCS3Integration_of_cycle B hB η hη hc'

private noncomputable def sinField {ι : Type*} (u c b : ι) (x₀ : MiwaSpace ι)
    (i j : ι) (y : MiwaSpace ι) : ℝ :=
  by classical exact if i = c ∧ j = b then Real.sin (y u - x₀ u) else 0
private lemma usm_sinField {ι : Type*} (u c b : ι) (x₀ : MiwaSpace ι) :
    IsUniformlySmoothField (sinField u c b x₀) := by
  classical
  rw [isUniformlySmoothField_iff]
  let s := lp.singleContinuousLinearMap ℝ (fun _ : ι × ι ↦ ℝ) ⊤ (c, b)
  refine ⟨fun y ↦ s (Real.sin (miwaCoordCLM u y - x₀ u)),
    s.contDiff.comp (Real.contDiff_sin.comp ((miwaCoordCLM u).contDiff.sub contDiff_const)),
    fun y i j ↦ ?_⟩
  simp only [s, lp.singleContinuousLinearMap_apply, lp.single_apply, sinField, miwaCoordCLM_apply]
  by_cases h : i = c ∧ j = b <;> simp [h]
private lemma extDeriv_bulk3_sinField {ι : Type*} (B : ι → ι → MiwaSpace ι → ℝ)
    (hB : IsUniformlySmoothField B) {u a b c : ι} (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (x₀ : MiwaSpace ι) :
    extDeriv (darbouxVariationBulk3Form B hB (sinField u c b x₀) (usm_sinField u c b x₀)) x₀
      ![miwaBasisVec u, miwaBasisVec a, miwaBasisVec b, miwaBasisVec c] =
      darbouxResidual B a b c x₀ := by
  classical
  let η := sinField u c b x₀; let bulk := darbouxVariationBulk3Form B hB η (usm_sinField u c b x₀)
  have hvan {p q r : ι} (hp : p ≠ b ∧ q ≠ b ∧ r ≠ b ∨ p ≠ c ∧ q ≠ c ∧ r ≠ c) (y : MiwaSpace ι) :
      bulk y ![miwaBasisVec p, miwaBasisVec q, miwaBasisVec r] = 0 := by
    rw [darbouxVariationBulk3Form_basis]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hη0 : η (![p, q, r] (σ 2)) (![p, q, r] (σ 1)) y = 0 := by
      simp only [η, sinField, ite_eq_right_iff]; rintro ⟨hc, hb⟩
      rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact absurd hb (by generalize σ 1 = i; fin_cases i <;> simp [h1, h2, h3])
      · exact absurd hc (by generalize σ 2 = i; fin_cases i <;> simp [h1, h2, h3])
    rw [hη0, mul_zero, mul_zero]
  have hdist {p : ι} (hpb : p ≠ b) (hpc : p ≠ c) (y : MiwaSpace ι) :
      bulk y ![miwaBasisVec p, miwaBasisVec b, miwaBasisVec c] =
        darbouxResidual B p b c y * Real.sin (y u - x₀ u) := by
    rw [darbouxVariationBulk3Form_basis, Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
    · simp [η, sinField]
    · intro σ _ hσ; have hη0 : η (![p, b, c] (σ 2)) (![p, b, c] (σ 1)) y = 0 := by
        simp only [η, sinField, ite_eq_right_iff]; rintro ⟨hc, hb⟩
        have h1 : σ 1 = 1 := by revert hb; generalize σ 1 = i; fin_cases i <;> simp [hpb, hbc.symm]
        have h2 : σ 2 = 2 := by revert hc; generalize σ 2 = i; fin_cases i <;> simp [hpc, hbc]
        have h0 : σ 0 = 0 := by
          match h : σ 0 with
          | 0 => rfl | 1 => exact absurd (h.trans h1.symm) (σ.injective.ne (by decide))
          | 2 => exact absurd (h.trans h2.symm) (σ.injective.ne (by decide))
        exact absurd (Equiv.ext fun m ↦ by fin_cases m <;> simp [h0, h1, h2]) hσ
      rw [hη0, mul_zero, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hfd_sin : HasFDerivAt (fun y : MiwaSpace ι ↦ Real.sin (y u - x₀ u))
      (Real.cos (x₀ u - x₀ u) • miwaCoordCLM u) x₀ := by
    simpa only [Function.comp_def, miwaCoordCLM_apply] using
      (Real.hasDerivAt_sin (miwaCoordCLM u x₀ - x₀ u)).comp_hasFDerivAt x₀
        ((miwaCoordCLM u).hasFDerivAt.sub_const (x₀ u))
  have hp_dist {p : ι} (hpb : p ≠ b) (hpc : p ≠ c) (d : ι) :
      partialXi d (fun y ↦ bulk y ![miwaBasisVec p, miwaBasisVec b, miwaBasisVec c]) x₀ =
        darbouxResidual B p b c x₀ * miwaCoordCLM u (miwaBasisVec d) := by
    have hr : DifferentiableAt ℝ (darbouxResidual B p b c) x₀ := by
      rw [show darbouxResidual B p b c = fun y ↦ partialXi p (B b c) y - B b p y * B p c y from
        funext (darbouxResidual_def B p b c)]
      exact ((contDiff_partialXi (hB.contDiff b c) p).sub
        ((hB.contDiff b p).mul (hB.contDiff p c))).differentiable (by simp) |>.differentiableAt
    rw [show (fun y ↦ bulk y ![miwaBasisVec p, miwaBasisVec b, miwaBasisVec c]) =
        fun y ↦ darbouxResidual B p b c y * Real.sin (y u - x₀ u) from funext (hdist hpb hpc),
      partialXi_mul hr hfd_sin.differentiableAt, sub_self, Real.sin_zero, mul_zero, zero_add,
      partialXi_def, hfd_sin.fderiv, _root_.smul_apply, smul_eq_mul, sub_self, Real.cos_zero,
      one_mul]
  let w : Fin 4 → MiwaSpace ι := ![miwaBasisVec u, miwaBasisVec a, miwaBasisVec b, miwaBasisVec c]
  change extDeriv bulk x₀ w = _
  rw [extDeriv_apply ((contDiff_darbouxVariationBulk3Form B hB η _).differentiable
      (by simp)).differentiableAt w, Fin.sum_univ_four]
  simp only [show (0 : Fin 4).removeNth w = ![miwaBasisVec a, miwaBasisVec b, miwaBasisVec c] from
      funext fun i ↦ by fin_cases i <;> rfl,
    show (1 : Fin 4).removeNth w = ![miwaBasisVec u, miwaBasisVec b, miwaBasisVec c] from
      funext fun i ↦ by fin_cases i <;> rfl,
    show (2 : Fin 4).removeNth w = ![miwaBasisVec u, miwaBasisVec a, miwaBasisVec c] from
      funext fun i ↦ by fin_cases i <;> rfl,
    show (3 : Fin 4).removeNth w = ![miwaBasisVec u, miwaBasisVec a, miwaBasisVec b] from
      funext fun i ↦ by fin_cases i <;> rfl]
  change (1 : ℤ) • fderiv ℝ _ x₀ (miwaBasisVec u) + (-1 : ℤ) • fderiv ℝ _ x₀ (miwaBasisVec a) +
    (1 : ℤ) • fderiv ℝ _ x₀ (miwaBasisVec b) + (-1 : ℤ) • fderiv ℝ _ x₀ (miwaBasisVec c) = _
  rw [← partialXi_def, ← partialXi_def, ← partialXi_def, ← partialXi_def,
    (hp_dist hab hac u).trans (by rw [miwaCoordCLM_miwaBasisVec_self, mul_one]),
    (hp_dist hub huc a).trans (by rw [miwaCoordCLM_miwaBasisVec_of_ne hua, mul_zero]),
    (congrArg (partialXi b · x₀) (funext (hvan (Or.inl ⟨hub, hab, hbc.symm⟩)))).trans
      (partialXi_const b 0 x₀),
    (congrArg (partialXi c · x₀) (funext (hvan (Or.inr ⟨huc, hac, hbc⟩)))).trans
      (partialXi_const c 0 x₀)]; norm_num

/-- Converse characterization (`main.tex:491–493`): whenever `ι` has at least `4` elements,
every critical point of `CS_3(B)` under restricted variations is a Darboux-KP solution. -/
theorem isDarbouxKPSolution_of_isCriticalDarboux3Point {ι : Type}
    (h4 : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ∃ u : ι, u ≠ a ∧ u ≠ b ∧ u ≠ c)
    {B : ι → ι → MiwaSpace ι → ℝ} (hB : IsUniformlySmoothField B)
    (hCrit : IsCriticalDarboux3Point B hB) : IsDarbouxKPSolution B := by
  rw [isDarbouxKPSolution_iff]; refine ⟨hB.contDiff, fun x₀ {b c a} hbc hca hba ↦ ?_⟩
  rw [← sub_eq_zero, ← darbouxResidual_def]; by_contra hr
  rcases h4 a b c hba.symm hbc hca.symm with ⟨u, hua, hub, huc⟩
  let η := sinField u c b x₀; let hη := usm_sinField u c b x₀
  let bulk := darbouxVariationBulk3Form B hB η hη
  let bulkR : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 3 := bulk
  let L₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] MiwaSpace ι :=
    ∑ r : Fin 4, (EuclideanSpace.proj r).smulRight (miwaBasisVec (![u, a, b, c] r))
  have hL₀b (r : Fin 4) : L₀ (EuclideanSpace.single r 1) = miwaBasisVec (![u, a, b, c] r) := by
    simp [L₀, _root_.sum_apply]
  have hL₀n {s : EuclideanSpace ℝ (Fin 4)} (hs : s ∈ TauCeti.fullSimplex 4) : ‖L₀ s‖ ≤ 1 := by
    rw [TauCeti.mem_fullSimplex_iff] at hs; simp only [L₀, _root_.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    exact (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun r _ ↦ by
      simp [norm_smul, norm_miwaBasisVec, abs_of_nonneg (hs.1 r)]).trans_le hs.2)
  let ψ : MiwaSpace ι → ℝ := fun y ↦
    extDeriv bulk y ![miwaBasisVec u, miwaBasisVec a, miwaBasisVec b, miwaBasisVec c]
  have hψ_cont : Continuous ψ := (apply ℝ (MiwaSpace ι) ℝ
    ![miwaBasisVec u, miwaBasisVec a, miwaBasisVec b, miwaBasisVec c]).continuous.comp
    (TauCeti.contDiff_extDeriv (r := 0) (contDiff_darbouxVariationBulk3Form B hB η hη)
      (by simp)).continuous
  rcases Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := x₀))
    (|darbouxResidual B a b c x₀| / 2) (half_pos (abs_pos.mpr hr)) with ⟨δ, hδ, hδ_ball⟩
  let ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ
  let g : EuclideanSpace ℝ (Fin 4) → MiwaSpace ι := fun s ↦ x₀ + ε • L₀ s
  have hg_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, MiwaSpace ι) ∞ g :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (L₀.contDiff.const_smul ε))
  let σ : TauCeti.SmoothSimplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) 4 :=
    TauCeti.SmoothSimplex.mk ⟨(TauCeti.fullSimplex 4).domRestrict g,
      hg_cd.continuous.comp continuous_subtype_val⟩
      ((contDiff_const.add (L₀.contDiff.const_smul ε)).contMDiff.contMDiffOnSubset)
  let S := (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) : SSet)
  let C := S.chainComplex (ModuleCat.of ℝ ℝ)
  let c' : C.X 3 := (C.d 4 3).hom ((S.ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom (1 : ℝ))
  have hc' : (C.d 3 2).hom c' = 0 := by
    change (CategoryTheory.CategoryStruct.comp (C.d 4 3) (C.d 3 2)).hom _ = 0
    rw [C.d_comp_d 4 3 2]; simp
  have hint_eq : σ.integral (TauCeti.mextDeriv (I := 𝓘(ℝ, MiwaSpace ι)) bulkR) =
      ∫ s in TauCeti.fullSimplex 4, ε ^ 4 * ψ (g s) := by
    rw [σ.integral_eq_setIntegral_mpullback (TauCeti.mextDeriv (I := 𝓘(ℝ, MiwaSpace ι)) bulkR)
      (g := g) (fun s ↦ by rw [TauCeti.SmoothSimplex.toContinuousMap_mk]; rfl)
      (fun s _ ↦ (hg_cd.mdifferentiable (by simp)).mdifferentiableAt)]
    refine MeasureTheory.setIntegral_congr_fun
      (TauCeti.isClosed_fullSimplex 4).measurableSet fun s _ ↦ ?_
    have hg_fd : fderiv ℝ g s = ε • L₀ := ((L₀.hasFDerivAt.const_smul ε).const_add x₀).fderiv
    rw [TauCeti.mpullback_eq_flat]
    change (TauCeti.mextDeriv (I := 𝓘(ℝ, MiwaSpace ι)) bulkR (g s))
      (fun i ↦ fderiv ℝ g s (EuclideanSpace.single i 1)) = _
    rw [TauCeti.mextDeriv_eq_extDeriv bulk (g s)]
    change (extDeriv bulk (g s)) (fun i ↦ fderiv ℝ g s (EuclideanSpace.single i 1)) = _
    rw [hg_fd, show (fun r : Fin 4 ↦ (ε • L₀) (EuclideanSpace.single r 1)) =
        fun r : Fin 4 ↦ ε • miwaBasisVec (![u, a, b, c] r) from
        funext fun r ↦ by rw [_root_.smul_apply, hL₀b],
      ContinuousAlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
    congr 2; ext m; fin_cases m <;> rfl
  have hint_zero : ∫ s in TauCeti.fullSimplex 4, ψ (g s) = 0 := by
    have h1 := (variation_darbouxCS3Integration_of_cycle B hB η hη hc').unique (hCrit η hη c' hc')
    have hstokes : (TauCeti.integrationCochain bulkR).hom c' =
        σ.integral (TauCeti.mextDeriv (I := 𝓘(ℝ, MiwaSpace ι)) bulkR) := by
      change (CategoryTheory.CategoryStruct.comp (C.d 4 3)
        (TauCeti.integrationCochain bulkR)).hom _ = _
      rw [TauCeti.d_comp_integrationCochain (TauCeti.isSmoothForm_modelSpace_iff.mpr
        ((contDiff_darbouxVariationBulk3Form B hB η hη).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ ∞))), TauCeti.integrationCochain_ιChainComplex,
        one_smul]
    exact (mul_eq_zero.mp (by
      rw [← MeasureTheory.integral_const_mul, ← hint_eq, ← hstokes]; linarith
      )).resolve_left (pow_ne_zero 4 hε_pos.ne')
  have hball (s : EuclideanSpace ℝ (Fin 4)) (hs : s ∈ TauCeti.fullSimplex 4) :
      |ψ (g s) - darbouxResidual B a b c x₀| < |darbouxResidual B a b c x₀| / 2 := by
    have hb := hδ_ball (x := g s) (by
      rw [dist_eq_norm, show g s - x₀ = ε • L₀ s by simp [g], norm_smul,
        Real.norm_of_nonneg hε_pos.le]
      exact (mul_le_mul_of_nonneg_left (hL₀n hs) hε_pos.le).trans_lt
        (by rw [mul_one]; exact half_lt_self hδ))
    dsimp only [ψ] at hb
    rwa [Real.dist_eq, extDeriv_bulk3_sinField B hB hua hub huc hba.symm hbc hca.symm x₀] at hb
  have hvol : 0 < MeasureTheory.volume.real (TauCeti.fullSimplex 4) :=
    ENNReal.toReal_pos (MeasureTheory.Measure.measure_pos_of_nonempty_interior
      MeasureTheory.volume (TauCeti.nonempty_interior_fullSimplex 4)).ne'
      (TauCeti.isCompact_fullSimplex 4).measure_lt_top.ne
  have hint_g : MeasureTheory.IntegrableOn (fun s ↦ ψ (g s)) (TauCeti.fullSimplex 4)
      MeasureTheory.volume := ContinuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex 4)
    (hψ_cont.comp hg_cd.continuous).continuousOn
  have hconst_int := MeasureTheory.integrableOn_const (μ := MeasureTheory.volume)
    (s := TauCeti.fullSimplex 4) (C := darbouxResidual B a b c x₀ / 2)
    (hs := (TauCeti.isCompact_fullSimplex 4).measure_lt_top.ne) (hC := by simp)
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have hm := MeasureTheory.setIntegral_mono_on hint_g hconst_int
      (TauCeti.isClosed_fullSimplex 4).measurableSet fun s hs ↦ by
        have hb := hball s hs; rw [abs_of_neg hr_neg, abs_lt] at hb; linarith
    rw [hint_zero, MeasureTheory.setIntegral_const, smul_eq_mul] at hm
    linarith [mul_neg_of_pos_of_neg hvol (div_neg_of_neg_of_pos hr_neg zero_lt_two)]
  · have hm := MeasureTheory.setIntegral_mono_on hconst_int hint_g
      (TauCeti.isClosed_fullSimplex 4).measurableSet fun s hs ↦ by
        have hb := hball s hs; rw [abs_of_pos hr_pos, abs_lt] at hb; linarith
    rw [hint_zero, MeasureTheory.setIntegral_const, smul_eq_mul] at hm
    linarith [mul_pos hvol (half_pos hr_pos)]

/-- Exact equivalence between restricted `3`-form Chern-Simons criticality and
`IsDarbouxKPSolution` when `ι` has at least `4` elements. -/
theorem isCriticalDarboux3Point_iff_isDarbouxKPSolution {ι : Type}
    (h4 : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ∃ u : ι, u ≠ a ∧ u ≠ b ∧ u ≠ c)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB : IsUniformlySmoothField B) :
    IsCriticalDarboux3Point B hB ↔ IsDarbouxKPSolution B :=
  ⟨isDarbouxKPSolution_of_isCriticalDarboux3Point h4 hB,
    fun hSol ↦ isCriticalDarboux3Point_of_isDarbouxKPSolution hSol hB⟩

/-- Unconditional equivalence on `MiwaSpace ℤ`:
`IsCriticalDarboux3Point B hB ↔ IsDarbouxKPSolution B`. -/
theorem isCriticalDarboux3Point_iff_isDarbouxKPSolution_int (B : ℤ → ℤ → MiwaSpace ℤ → ℝ)
    (hB : IsUniformlySmoothField B) : IsCriticalDarboux3Point B hB ↔ IsDarbouxKPSolution B :=
  isCriticalDarboux3Point_iff_isDarbouxKPSolution (fun a b c _ _ _ ↦
    ⟨(a.natAbs + b.natAbs + c.natAbs + 1 : ℤ),
      fun h ↦ by have := congrArg Int.natAbs h; simp at this; omega,
      fun h ↦ by have := congrArg Int.natAbs h; simp at this; omega,
      fun h ↦ by have := congrArg Int.natAbs h; simp at this; omega⟩) B hB
end CriticalityEquivalence

section NonvanishingCurvatureCriticalPoint
/-- `expDarbouxField` is a critical point of the `3`-dimensional Chern-Simons action. -/
theorem isCriticalDarboux3Point_expDarbouxField :
    IsCriticalDarboux3Point expDarbouxField isUniformlySmoothField_expDarbouxField :=
  isCriticalDarboux3Point_of_isDarbouxKPSolution isDarbouxKPSolution_expDarbouxField
    isUniformlySmoothField_expDarbouxField

/-- Nonvanishing `(0, 0)` curvature entry `(\boldsymbol{F}_{\mathrm{exp}})_{0,0}(e_1, e_0) = 1`.
-/
theorem restrictedCurvEntry_expDarbouxField_zero_zero :
    restrictedCurvEntry expDarbouxField isUniformlySmoothField_expDarbouxField 0 0 0
      ![miwaBasisVec 1, miwaBasisVec 0] = 1 := by
  rw [restrictedCurvEntry_basis expDarbouxField isUniformlySmoothField_expDarbouxField
    (by decide : (1 : ℤ) ≠ 0) 0, darbouxResidual_def]
  have hd : HasFDerivAt (expDarbouxField 0 0)
      (Real.exp (miwaCoordCLM 0 (0 : MiwaSpace ℤ)) • miwaCoordCLM 0) 0 :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt _ (miwaCoordCLM 0).hasFDerivAt |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [expDarbouxField_def])
  rw [partialXi_def, hd.fderiv, _root_.smul_apply, smul_eq_mul,
    miwaCoordCLM_miwaBasisVec_of_ne (by decide : (0 : ℤ) ≠ 1), mul_zero]
  norm_num [expDarbouxField_def, expDarbouxLinear_apply]

/-- Critical point with nonvanishing curvature (`main.tex:483–484`): `expDarbouxField` is
critical for `CS_3` under restricted variations, yet `restrictedCurvEntry ... 0 0 ≠ 0` and on
the `2 × 2` truncation `e = ![0, 1]` its curvature satisfies `(F_B)_{0,0}(e_1, e_0) = 1 ≠ 0`. -/
theorem expDarbouxField_isCritical_with_nonzero_curvature :
    IsCriticalDarboux3Point expDarbouxField isUniformlySmoothField_expDarbouxField ∧
      restrictedCurvEntry expDarbouxField isUniformlySmoothField_expDarbouxField 0 0 ≠ 0 ∧
      ∃ e : Fin 2 ↪ ℤ, e 0 = 0 ∧ e 1 = 1 ∧
        curvatureForm (restrictedConn e expDarbouxField) 0 0 0
          ![miwaBasisVec 1, miwaBasisVec 0] = 1 := by
  let e : Fin 2 ↪ ℤ := ⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  refine ⟨isCriticalDarboux3Point_expDarbouxField, fun h0 ↦ ?_, e, rfl, rfl, ?_⟩
  · have h1 := congrArg (fun f ↦ f 0 ![miwaBasisVec 1, miwaBasisVec 0]) h0
    rw [restrictedCurvEntry_expDarbouxField_zero_zero] at h1; norm_num at h1
  · rw [curvatureForm_restrictedConn_eq_restrictedCurvEntry_of_subset e expDarbouxField
      isUniformlySmoothField_expDarbouxField 0 0 0 ![miwaBasisVec 1, miwaBasisVec 0] (fun i hi ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, support_miwaBasisVec,
        Finset.mem_union, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)]
    exact restrictedCurvEntry_expDarbouxField_zero_zero
end NonvanishingCurvatureCriticalPoint

section CoordinateNonInvariance
/-- Smooth linear coordinate shear diffeomorphism `x ↦ x + x b • e_a` on `MiwaSpace ι` (`a ≠ b`).
-/
noncomputable def coordShear {ι : Type*} {a b : ι} (hab : a ≠ b) :
    MiwaSpace ι ≃L[ℝ] MiwaSpace ι :=
  let s := (miwaCoordCLM b).smulRight (miwaBasisVec a)
  let f := ContinuousLinearMap.id ℝ (MiwaSpace ι) + s
  let g := ContinuousLinearMap.id ℝ (MiwaSpace ι) - s
  { toFun := f, invFun := g, map_add' := f.map_add, map_smul' := f.map_smul
    left_inv := fun x ↦ by simp [f, g, s, miwaBasisVec_apply_of_ne hab]
    right_inv := fun x ↦ by simp [f, g, s, miwaBasisVec_apply_of_ne hab]
    continuous_toFun := f.continuous, continuous_invFun := g.continuous }
theorem coordShear_apply {ι : Type*} {a b : ι} (hab : a ≠ b) (x : MiwaSpace ι) :
    coordShear hab x = x + x b • miwaBasisVec a := by simp [coordShear]
theorem coordShear_symm_apply {ι : Type*} {a b : ι} (hab : a ≠ b) (x : MiwaSpace ι) :
    (coordShear hab).symm x = x - x b • miwaBasisVec a := by
  change (ContinuousLinearMap.id ℝ (MiwaSpace ι) -
    (miwaCoordCLM b).smulRight (miwaBasisVec a)) x = _; simp [_root_.sub_apply]

theorem restrictedConn_not_coord_invariant_of_ne_zero {ι : Type*} {a b : ι} (hab : a ≠ b)
    (B : ι → ι → MiwaSpace ι → ℝ) (hB0 : B a b 0 ≠ 0) (g : MiwaSpace ι → ℝ) :
    TauCeti.mpullback 𝓘(ℝ, MiwaSpace ι) 𝓘(ℝ, MiwaSpace ι) (coordShear hab)
      (fun x ↦ B a b x • dXi a x) ≠ fun x ↦ g x • dXi a x := by
  intro heq
  let φ : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 1 := fun x ↦ B a b x • dXi a x
  have h0 := congrArg (fun ξ : TauCeti.RoughForm 𝓘(ℝ, MiwaSpace ι) (MiwaSpace ι) ℝ 1 ↦
    ξ 0 ![miwaBasisVec b]) (heq.symm.trans (TauCeti.mpullback_eq_flat (coordShear hab :
      MiwaSpace ι → MiwaSpace ι) φ))
  have hfd : fderiv ℝ (coordShear hab : MiwaSpace ι → MiwaSpace ι) 0 = coordShear hab :=
    (coordShear hab).toContinuousLinearMap.hasFDerivAt.fderiv
  change (g 0 • dXi a 0) ![miwaBasisVec b] = (B a b (coordShear hab 0) • dXi a (coordShear hab 0))
    (fun i ↦ fderiv ℝ (coordShear hab : MiwaSpace ι → MiwaSpace ι) 0 (![miwaBasisVec b] i)) at h0
  rw [hfd, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    smul_eq_mul, dXi_apply, dXi_apply, Matrix.cons_val_zero, _root_.map_zero,
    ContinuousLinearEquiv.coe_coe, coordShear_apply, Finsupp.coe_add, Pi.add_apply,
    miwaBasisVec_apply_self, one_smul, miwaBasisVec_apply_of_ne hab.symm, zero_add,
    miwaBasisVec_apply_self, mul_one, mul_zero] at h0; exact hB0 h0.symm

/-- Restricted connection `1`-forms of form `\eqref{eq:B}` are not invariant under general linear
coordinate changes (`main.tex:496–498`). -/
theorem restrictedConn_not_coord_invariant (g : MiwaSpace ℤ → ℝ) :
    TauCeti.mpullback 𝓘(ℝ, MiwaSpace ℤ) 𝓘(ℝ, MiwaSpace ℤ)
      (coordShear (by decide : (0 : ℤ) ≠ 1)) (fun x ↦ expDarbouxField 0 1 x • dXi 0 x) ≠
      fun x ↦ g x • dXi 0 x :=
  restrictedConn_not_coord_invariant_of_ne_zero (by decide : (0 : ℤ) ≠ 1) expDarbouxField
    (by norm_num [expDarbouxField_def, expDarbouxLinear_apply]) g

/-- Neither the Darboux-KP equation nor the critical-point condition is invariant under coordinate
shears (`main.tex:496–498`): pulling `expDarbouxField` back along `coordShear 0 1` yields a
uniformly smooth field `B'` with `darbouxResidual B' 1 0 2 0 = 1 / 4 ≠ 0`, failing both
`IsDarbouxKPSolution B'` and `IsCriticalDarboux3Point B' hB'`. -/
theorem isDarbouxKPSolution_not_coord_invariant :
    let S := coordShear (by decide : (0 : ℤ) ≠ 1)
    let B' : ℤ → ℤ → MiwaSpace ℤ → ℝ := fun i j x ↦ expDarbouxField i j (S x)
    ∃ hB' : IsUniformlySmoothField B', darbouxResidual B' 1 0 2 0 = 1 / 4 ∧
      ¬ IsDarbouxKPSolution B' ∧ ¬ IsCriticalDarboux3Point B' hB' := by
  let S := coordShear (by decide : (0 : ℤ) ≠ 1)
  let B' : ℤ → ℤ → MiwaSpace ℤ → ℝ := fun i j x ↦ expDarbouxField i j (S x)
  have hB' : IsUniformlySmoothField B' := (isUniformlySmoothField_iff _).mpr
    ⟨fun x ↦ isUniformlySmoothField_expDarbouxField.lpLift (S x),
      isUniformlySmoothField_expDarbouxField.contDiff_lpLift.comp S.contDiff,
      fun x i j ↦ isUniformlySmoothField_expDarbouxField.lpLift_apply (S x) i j⟩
  have hres : darbouxResidual B' 1 0 2 0 = 1 / 4 := by
    have h0 : S (0 : MiwaSpace ℤ) = 0 := _root_.map_zero S
    have hcomp := ((((contDiff_expDarbouxField 0 2).differentiable (by simp)).differentiableAt
      (x := S (0 : MiwaSpace ℤ))).hasFDerivAt.comp 0
      (S : MiwaSpace ℤ →L[ℝ] MiwaSpace ℤ).hasFDerivAt)
    have hS1 : (S : MiwaSpace ℤ →L[ℝ] MiwaSpace ℤ) (miwaBasisVec 1) =
        miwaBasisVec 1 + miwaBasisVec 0 := by simp [S, coordShear_apply, miwaBasisVec_apply_self]
    rw [darbouxResidual_def, partialXi_def, show B' 0 2 = expDarbouxField 0 2 ∘ ⇑S from rfl,
      hcomp.fderiv, h0, ContinuousLinearMap.comp_apply, hS1, map_add, ← partialXi_def,
      ← partialXi_def, partialXi_expDarbouxField_of_ne (by decide : (0 : ℤ) ≠ 2) 1 0,
      partialXi_expDarbouxField_of_ne (by decide : (0 : ℤ) ≠ 2) 0 0]
    simp only [B', h0]; norm_num [expDarbouxField_def, expDarbouxLinear_apply, expDarbouxWeight_def]
  have hnotSol : ¬ IsDarbouxKPSolution B' := fun hSol ↦ by
    have hz := hSol.darbouxResidual_eq_zero 0 (by decide : (0 : ℤ) ≠ 2)
      (by decide : (2 : ℤ) ≠ 1) (by decide : (0 : ℤ) ≠ 1)
    rw [hres] at hz; norm_num at hz
  exact ⟨hB', hres, hnotSol, fun hCrit ↦
    hnotSol ((isCriticalDarboux3Point_iff_isDarbouxKPSolution_int B' hB').mp hCrit)⟩
end CoordinateNonInvariance
end Papers.arxiv_2305_03182
