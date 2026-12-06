module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Diffeology.Algebra
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2306_06478.HorizontalForms

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Irrational Torus: Diffeology, De Rham Cohomology, and Obstruction to Horizontally Null Covers

This module computes the De Rham cohomology and cohomological LS-category invariants of the
irrational torus `𝕋_a = DiffeologicalTorus a = ℝ ⧸ (ℤ + a ℤ)` for an irrational real number `a`
from Enrique Macías-Virgós and Reihaneh Mehrabi, *Relative De Rham cohomology in diffeological
spaces* (`arXiv:2306.06478v1`, Section 12):

1. **Generating plot for `DiffeologicalTorus a`**: builds the single-plot generating family
   `irrationalTorusPlot a` on the canonical carrier `Diffeology.DiffeologicalTorus a` using
   `isSubduction_diffeologicalTorus_mk a` and `dSmooth_diffeologicalTorus_mk a` from
   `PaperLib.Geometry.Diffeology.Algebra`.
2. **Differential forms and De Rham cohomology of `DiffeologicalTorus a`**: descends
   `DifferentialForm.dx` along `DiffeologicalTorus.mk a` to a closed 1-form
   `irrationalTorusFormOne a`, proves that every 0-form on `DiffeologicalTorus a` is constant (so
   `d : Ω^0 → Ω^1` is identically zero), shows that `irrationalTorusFormOne a` is non-exact and
   represents a nonzero class in `H^1(DiffeologicalTorus a)`, establishes
   `H^0(DiffeologicalTorus a) ≃ₗ[ℝ] ℝ` and `H^1(DiffeologicalTorus a) ≃ₗ[ℝ] ℝ`, and proves
   vanishing of cohomology in degrees `≥ 2`.
3. **Obstruction to horizontally cohomologically null generating families**: proves that any open
   plot `α : OpenPlot (DiffeologicalTorus a)` whose horizontal pullback annihilates the class of
   `irrationalTorusFormOne a` must pull back `irrationalTorusFormOne a` to `0`, and deduces that
   `DiffeologicalTorus a` admits no generating family of horizontally cohomologically null plots.

## Main declarations

* `Papers.arxiv_2306_06478.irrationalTorusPlot`,
  `Papers.arxiv_2306_06478.isSubduction_irrationalTorusPlot`,
  `Papers.arxiv_2306_06478.isGeneratingFamily_irrationalTorusPlot`.
* `Papers.arxiv_2306_06478.irrationalTorusFormOne`,
  `Papers.arxiv_2306_06478.irrationalTorusFormOne_cohom_ne_zero`,
  `Papers.arxiv_2306_06478.irrationalTorusCohomZeroEquiv`,
  `Papers.arxiv_2306_06478.irrationalTorusCohomOneEquiv`,
  `Papers.arxiv_2306_06478.subsingleton_irrationalTorusCohom_ge_two`.
* `Papers.arxiv_2306_06478.not_exists_horizNull_generatingFamily_irrationalTorus`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 12 (lines 817–824).

## Formalization Notes

In `main.tex:819-823`, the paper states `H^1(𝕋_a) = 0` and `cup 𝕋_a = 0`, citing the Lie algebra
cohomology of the abelian Lie algebra `ℝ`. In fact `H^1(ℝ) ≃ ℝ ≠ 0`, and
`irrationalTorusCohomOneEquiv` and `irrationalTorusFormOne_cohom_ne_zero` prove
`H^1(DiffeologicalTorus a) ≃ₗ[ℝ] ℝ`. See `Papers/arxiv_2306_06478/README.md`
(`## Formalization Notes`, §5).
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### 1. Generating plot and period subgroup lemmas for `DiffeologicalTorus a` -/

private lemma dense_periodGroup {a : ℝ} (ha : Irrational a) :
    Dense (AddSubgroup.closure ({1, a} : Set ℝ) : Set ℝ) := by
  rw [dense_addSubgroupClosure_pair_iff, one_div]
  exact ha.inv

private lemma countable_periodGroup (a : ℝ) :
    (AddSubgroup.closure ({1, a} : Set ℝ) : Set ℝ).Countable := by
  let H : AddSubgroup ℝ :=
    { carrier := Set.range fun p : ℤ × ℤ ↦ (p.1 : ℝ) + (p.2 : ℝ) * a
      add_mem' := by
        rintro _ _ ⟨⟨m₁, n₁⟩, rfl⟩ ⟨⟨m₂, n₂⟩, rfl⟩
        exact ⟨(m₁ + m₂, n₁ + n₂), by push_cast; ring⟩
      zero_mem' := ⟨(0, 0), by simp⟩
      neg_mem' := by
        rintro _ ⟨⟨m, n⟩, rfl⟩
        exact ⟨(-m, -n), by push_cast; ring⟩ }
  have hle : AddSubgroup.closure ({1, a} : Set ℝ) ≤ H := by
    rw [AddSubgroup.closure_le, Set.pair_subset_iff]
    exact ⟨⟨(1, 0), by simp⟩, ⟨(0, 1), by simp⟩⟩
  exact (Set.countable_range _).mono hle

private lemma diffeologicalTorus_mk_eq_iff (a s t : ℝ) :
    DiffeologicalTorus.mk a s = DiffeologicalTorus.mk a t ↔
      s - t ∈ AddSubgroup.closure ({1, a} : Set ℝ) := by
  rw [← sub_eq_zero, ← map_sub, DiffeologicalTorus.mk_eq_zero_iff]

/-- The canonical projection `DiffeologicalTorus.mk a` packaged as an open-domain plot on
`⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))`. -/
@[expose] def irrationalTorusPlot (a : ℝ) : OpenPlot (DiffeologicalTorus a) :=
  OpenPlot.ofPlot (fun t : EuclideanSpace ℝ (Fin 1) ↦ DiffeologicalTorus.mk a (t 0))
    ((dSmooth_diffeologicalTorus_mk a) 1 (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot)

/-- Evaluation formula for `irrationalTorusPlot a`. -/
@[simp]
theorem irrationalTorusPlot_toFun (a : ℝ)
    (t : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))) :
    (irrationalTorusPlot a).toFun t = DiffeologicalTorus.mk a (t.1 0) :=
  rfl

private def topE1EquivReal :
    DDiffeomorph (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) ℝ where
  toFun t := t.1 0
  invFun x := ⟨EuclideanSpace.single (0 : Fin 1) x, trivial⟩
  left_inv t := by
    apply Subtype.ext; ext i; rw [Fin.fin_one_eq_zero i]; simp
  right_inv x := by simp
  dSmooth_toFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.dSmooth.comp dSmooth_subtype_val
  dSmooth_invFun := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hL : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) = ⇑L := by
      funext x; ext i; rw [Fin.fin_one_eq_zero i]; simp [L]
    exact (hL ▸ L.contDiff.dSmooth).subtype_mk fun _ ↦ trivial

/-- The single open-domain plot `irrationalTorusPlot a` is a subduction onto
`DiffeologicalTorus a`. -/
theorem isSubduction_irrationalTorusPlot (a : ℝ) :
    IsSubduction (irrationalTorusPlot a).toFun where
  surjective x := by
    obtain ⟨t, rfl⟩ := (isSubduction_diffeologicalTorus_mk a).surjective x
    exact ⟨topE1EquivReal.symm t,
      congrArg (DiffeologicalTorus.mk a) (topE1EquivReal.apply_symm_apply t)⟩
  dSmooth := (irrationalTorusPlot a).dSmooth_toFun
  locallyLifts {n p} hp := locallyLifts_iff.mpr fun z _ ↦ by
    obtain ⟨v, hv, hzv, -, lift, hlift, hEq⟩ :=
      locallyLifts_iff.mp ((isSubduction_diffeologicalTorus_mk a).locallyLifts hp) z (mem_univ z)
    refine ⟨v, hv, hzv, subset_univ v, topE1EquivReal.symm ∘ lift,
      hlift.dSmooth_comp topE1EquivReal.dSmooth_symm, fun y hy ↦ ?_⟩
    exact (congrArg (DiffeologicalTorus.mk a)
      (topE1EquivReal.apply_symm_apply (lift y))).trans (hEq hy)

/-- The one-element family consisting of `irrationalTorusPlot a` generates the quotient diffeology
of `DiffeologicalTorus a`. -/
theorem isGeneratingFamily_irrationalTorusPlot (a : ℝ) :
    IsGeneratingFamily (fun _ : Fin 1 ↦ irrationalTorusPlot a) :=
  isGeneratingFamily_of_isSubduction (irrationalTorusPlot a) (isSubduction_irrationalTorusPlot a)

/-! ### 2. Differential forms and De Rham cohomology of `DiffeologicalTorus a` -/

private lemma eq_const_of_continuous_countable_range_torus {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Continuous g) (hcnt : (Set.range g).Countable)
    (x y : EuclideanSpace ℝ (Fin m)) : g x = g y := by
  by_contra hne
  have hpre : IsPreconnected (Set.range g) := by
    rw [← Set.image_univ]; exact isPreconnected_univ.image g hg.continuousOn
  have hlt_aux : ∀ u v : ℝ, u < v → u ∈ Set.range g → v ∈ Set.range g → False :=
    fun u v huv hu hv ↦ by
      have hsub : Set.Icc u v ⊆ Set.range g := hpre.Icc_subset hu hv
      have hcntIcc : (Set.Icc u v).Countable := hcnt.mono hsub
      have hle : Cardinal.mk (Set.Icc u v) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hcntIcc
      rw [Cardinal.mk_Icc_real huv] at hle
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_aux (g x) (g y) hlt ⟨x, rfl⟩ ⟨y, rfl⟩
  · exact hlt_aux (g y) (g x) hgt ⟨y, rfl⟩ ⟨x, rfl⟩

private lemma eq_const_of_continuous_mem_periodGroup {a : ℝ} {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Continuous g)
    (hmem : ∀ z, g z ∈ AddSubgroup.closure ({1, a} : Set ℝ))
    (x y : EuclideanSpace ℝ (Fin m)) :
    g x = g y := by
  refine eq_const_of_continuous_countable_range_torus hg ?_ x y
  refine (countable_periodGroup a).mono ?_
  rintro _ ⟨z, rfl⟩
  exact hmem z

/-- The canonical 1-form `DifferentialForm.dx` on `ℝ` is
`(DiffeologicalTorus.mk a)`-horizontal. -/
theorem dx_mem_horizForms_diffeologicalTorus_mk (a : ℝ) :
    DifferentialForm.dx ∈ horizForms 1 (DiffeologicalTorus.mk a) := by
  intro m p₁ p₂ hp₁ hp₂ hcomp
  have hconst : ∀ z, p₁ z - p₂ z = p₁ 0 - p₂ 0 := fun z ↦
    eq_const_of_continuous_mem_periodGroup
      (hp₁.contDiff.continuous.sub hp₂.contDiff.continuous)
      (fun w ↦ (diffeologicalTorus_mk_eq_iff a (p₁ w) (p₂ w)).mp (congrFun hcomp w)) z 0
  let c : ℝ := p₁ 0 - p₂ 0
  have hp_eq : p₁ = fun z ↦ p₂ z + c := funext fun z ↦ by linarith [hconst z]
  ext z v
  rw [DifferentialForm.dx_evalPlot_apply, DifferentialForm.dx_evalPlot_apply, hp_eq,
    fderiv_add_const]

/-- The canonical 1-form on `DiffeologicalTorus a` obtained by descending `DifferentialForm.dx`
along the subduction `DiffeologicalTorus.mk a`. -/
def irrationalTorusFormOne (a : ℝ) : RealDifferentialForm 1 (DiffeologicalTorus a) :=
  (subductionHorizLinearEquiv 1 (isSubduction_diffeologicalTorus_mk a)).symm
    ⟨DifferentialForm.dx, dx_mem_horizForms_diffeologicalTorus_mk a⟩

/-- Pulling back `irrationalTorusFormOne a` along `DiffeologicalTorus.mk a` recovers
`DifferentialForm.dx`. -/
@[simp]
theorem pullback_diffeologicalTorus_mk_formOne (a : ℝ) :
    DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a) (irrationalTorusFormOne a) =
      DifferentialForm.dx :=
  congrArg Subtype.val
    ((subductionHorizLinearEquiv 1 (isSubduction_diffeologicalTorus_mk a)).apply_symm_apply
      ⟨DifferentialForm.dx, dx_mem_horizForms_diffeologicalTorus_mk a⟩)

private lemma subsingleton_realForms_ge_two_torus (k : ℕ) :
    Subsingleton (RealDifferentialForm (k + 2) ℝ) := by
  refine ⟨fun ω₁ ω₂ ↦ ?_⟩
  ext m p hp z v
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) := L ∘ p
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := L.contDiff.comp hp.contDiff
  have hp_eq : p = ⇑proj₀ ∘ f := funext fun y ↦ by simp [proj₀, f, L]
  have hzero : ∀ (ω : RealDifferentialForm (k + 2) ℝ), ω.evalPlot p hp z v = 0 := fun ω ↦ by
    rw [ω.evalPlot_congr (hp₂ := isPlot_reparam proj₀.contDiff.isPlot hf) hp_eq,
      ω.evalPlot_reparam proj₀ proj₀.contDiff.isPlot f hf z]
    let A := ω.evalPlot proj₀ proj₀.contDiff.isPlot (f z)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let w : Fin (k + 2) → EuclideanSpace ℝ (Fin 1) := fun i ↦ fderiv ℝ f z (v i)
    have hw : w = fun i ↦ (w i 0) • e₀ := funext fun i ↦ by
      ext j; rw [Fin.fin_one_eq_zero j]; simp [e₀]
    change A w = 0
    rw [hw]
    change A.toAlternatingMap (fun i ↦ (w i 0) • e₀) = 0
    rw [A.toAlternatingMap.map_smul_univ,
      A.toAlternatingMap.map_eq_zero_of_eq (fun _ ↦ e₀) rfl (Fin.zero_ne_one (n := k)),
      smul_zero]
  rw [hzero ω₁, hzero ω₂]

private def realFormOneCoeffTorus : RealDifferentialForm 1 ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun ω t :=
    ω.evalPlot (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot
      (EuclideanSpace.single (0 : Fin 1) t)
      (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma contDiff_realFormOneCoeffTorus (ω : RealDifferentialForm 1 ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (realFormOneCoeffTorus ω) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let ev : (EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
      (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have heq : realFormOneCoeffTorus ω =
      fun t ↦ ev (ω.evalPlot (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot (L t)) := by
    funext t
    have hLt : L t = EuclideanSpace.single (0 : Fin 1) t := by
      ext i; rw [Fin.fin_one_eq_zero i]; simp [L]
    simp [realFormOneCoeffTorus, ev, hLt]
  rw [heq]
  exact ev.contDiff.comp ((ω.contDiff_evalPlot _ _).comp L.contDiff)

private lemma realFormOne_evalPlot_eq_torus (ω : RealDifferentialForm 1 ℝ) {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → ℝ) (hp : IsPlot p) (z : EuclideanSpace ℝ (Fin m))
    (v : Fin 1 → EuclideanSpace ℝ (Fin m)) :
    ω.evalPlot p hp z v = realFormOneCoeffTorus ω (p z) * fderiv ℝ p z (v 0) := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) := L ∘ p
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := L.contDiff.comp hp.contDiff
  have hp_eq : p = ⇑proj₀ ∘ f := funext fun y ↦ by simp [proj₀, f, L, e₀]
  have hfz : f z = EuclideanSpace.single (0 : Fin 1) (p z) := by
    ext i; rw [Fin.fin_one_eq_zero i]; simp [f, L, e₀]
  have hfderiv : fderiv ℝ f z (v 0) = (fderiv ℝ p z (v 0)) • e₀ := by
    change fderiv ℝ (⇑L ∘ p) z (v 0) = _
    rw [fderiv_comp z L.differentiableAt (hp.contDiff.differentiable (by simp) z), L.fderiv]
    simp [L]
  rw [ω.evalPlot_congr (hp₂ := isPlot_reparam proj₀.contDiff.isPlot hf) hp_eq,
    ω.evalPlot_reparam proj₀ proj₀.contDiff.isPlot f hf z]
  let A := ω.evalPlot proj₀ proj₀.contDiff.isPlot (f z)
  have hv_eq : (fun i : Fin 1 ↦ fderiv ℝ f z (v i)) =
      fun _ ↦ (fderiv ℝ p z (v 0)) • e₀ := by
    funext i; rw [Fin.fin_one_eq_zero i, hfderiv]
  change A (fun i : Fin 1 ↦ fderiv ℝ f z (v i)) = _
  rw [hv_eq]
  change A.toAlternatingMap (fun _ : Fin 1 ↦ (fderiv ℝ p z (v 0)) • e₀) = _
  rw [A.toAlternatingMap.map_smul_univ]
  simp only [Fin.prod_univ_one, smul_eq_mul, A, hfz]
  rw [mul_comm]
  rfl

private lemma realFormOneCoeffTorus_injective : Function.Injective realFormOneCoeffTorus := by
  intro ω₁ ω₂ h
  ext m p hp z v
  rw [realFormOne_evalPlot_eq_torus ω₁, realFormOne_evalPlot_eq_torus ω₂, h]

private lemma realFormOneCoeffTorus_dx :
    realFormOneCoeffTorus DifferentialForm.dx = fun _ ↦ 1 := by
  funext t
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
    (EuclideanSpace.single (0 : Fin 1) t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1
  rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).fderiv]
  simp

/-- Every real differential 0-form on `DiffeologicalTorus a` is constant when `a` is irrational. -/
theorem irrationalTorusZeroForm_const {a : ℝ} (ha : Irrational a)
    (ω : RealDifferentialForm 0 (DiffeologicalTorus a)) :
    ∃ c : ℝ, ω = c • DifferentialForm.one (DiffeologicalTorus a) := by
  let f : DSmoothMap ℝ ℝ :=
    DifferentialForm.zeroFormLinearEquiv ℝ ℝ
      (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a) ω)
  have hf_cont : Continuous (⇑f) := by
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have heq : (⇑f) = (⇑f ∘ ⇑proj₀) ∘ ⇑L := funext fun x ↦ by simp [proj₀, L]
    rw [heq]
    exact ((isPlot_iff_contDiff.mp (f.dSmooth 1 proj₀ proj₀.contDiff.isPlot)).comp
      L.contDiff).continuous
  have hf_eq_on : ∀ d ∈ (AddSubgroup.closure ({1, a} : Set ℝ) : Set ℝ), f d = f 0 :=
    fun d hd ↦ by
      have hq : DiffeologicalTorus.mk a d = DiffeologicalTorus.mk a 0 :=
        (diffeologicalTorus_mk_eq_iff a d 0).mpr (by simpa using hd)
      change (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a) ω).evalPlot
          (fun _ : EuclideanSpace ℝ (Fin 0) ↦ d) isPlot_const 0 ![] =
        (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a) ω).evalPlot
          (fun _ : EuclideanSpace ℝ (Fin 0) ↦ 0) isPlot_const 0 ![]
      simp only [DifferentialForm.pullback_evalPlot]
      have hcomp : DiffeologicalTorus.mk a ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ d) =
          DiffeologicalTorus.mk a ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ 0) :=
        funext fun _ ↦ hq
      exact congrArg (fun A ↦ A ![]) (congrFun (ω.evalPlot_congr hcomp) 0)
  have hf_const : ∀ t : ℝ, f t = f 0 := fun t ↦
    congrFun (Continuous.ext_on (dense_periodGroup ha) hf_cont continuous_const
      (fun d hd ↦ hf_eq_on d hd)) t
  refine ⟨f 0, ?_⟩
  apply (DifferentialForm.zeroFormLinearEquiv (DiffeologicalTorus a) ℝ).injective
  ext x
  obtain ⟨t, rfl⟩ := (isSubduction_diffeologicalTorus_mk a).surjective x
  have hft : f t = DifferentialForm.zeroFormLinearEquiv (DiffeologicalTorus a) ℝ ω
      (DiffeologicalTorus.mk a t) := rfl
  rw [← hft, hf_const t]
  simp [DifferentialForm.one_def]

/-- The exterior derivative vanishes identically on 0-forms of `DiffeologicalTorus a` when `a` is
irrational. -/
theorem irrationalTorusExtDerivZero_eq_zero {a : ℝ} (ha : Irrational a)
    (ω : RealDifferentialForm 0 (DiffeologicalTorus a)) :
    DifferentialForm.extDeriv ω = 0 := by
  obtain ⟨c, rfl⟩ := irrationalTorusZeroForm_const ha ω
  rw [map_smul, DifferentialForm.extDeriv_one, smul_zero]

/-- All real differential forms of degree `≥ 2` on `DiffeologicalTorus a` vanish. -/
theorem subsingleton_irrationalTorusForms_ge_two (a : ℝ) (k : ℕ) :
    Subsingleton (RealDifferentialForm (k + 2) (DiffeologicalTorus a)) := by
  have : Subsingleton (RealDifferentialForm (k + 2) ℝ) := subsingleton_realForms_ge_two_torus k
  exact Function.Injective.subsingleton
    (DifferentialForm.pullback_injective_of_isSubduction (isSubduction_diffeologicalTorus_mk a))

/-- The canonical 1-form `irrationalTorusFormOne a` on `DiffeologicalTorus a` is closed. -/
theorem irrationalTorusFormOne_mem_closedForms (a : ℝ) :
    irrationalTorusFormOne a ∈ DifferentialForm.closedForms 1 (DiffeologicalTorus a) ℝ := by
  have : Subsingleton (RealDifferentialForm 2 (DiffeologicalTorus a)) :=
    subsingleton_irrationalTorusForms_ge_two a 0
  rw [DifferentialForm.mem_closedForms_iff]
  exact Subsingleton.elim _ _

/-- When `a` is irrational, `irrationalTorusFormOne a` is not exact. -/
theorem irrationalTorusFormOne_not_mem_exactForms {a : ℝ} (ha : Irrational a) :
    irrationalTorusFormOne a ∉ DifferentialForm.exactForms 1 (DiffeologicalTorus a) ℝ := by
  rintro ⟨η, hη⟩
  rw [irrationalTorusExtDerivZero_eq_zero ha η] at hη
  have hdx := congrArg (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a)) hη
  rw [map_zero, pullback_diffeologicalTorus_mk_formOne] at hdx
  exact DifferentialForm.dx_ne_zero hdx.symm

/-- When `a` is irrational, the cohomology class
`[irrationalTorusFormOne a] ∈ H^1(DiffeologicalTorus a)` is nonzero. -/
theorem irrationalTorusFormOne_cohom_ne_zero {a : ℝ} (ha : Irrational a) :
    DeRhamCohomology.mk
      ⟨irrationalTorusFormOne a, irrationalTorusFormOne_mem_closedForms a⟩ ≠ 0 := by
  rw [ne_eq, DeRhamCohomology.mk_eq_zero_iff]
  exact irrationalTorusFormOne_not_mem_exactForms ha

/-- All De Rham cohomology groups of `DiffeologicalTorus a` in degree `≥ 2` vanish. -/
theorem subsingleton_irrationalTorusCohom_ge_two (a : ℝ) (k : ℕ) :
    Subsingleton (RealDeRhamCohomology (k + 2) (DiffeologicalTorus a)) := by
  have : Subsingleton (RealDifferentialForm (k + 2) (DiffeologicalTorus a)) :=
    subsingleton_irrationalTorusForms_ge_two a k
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨α, rfl⟩ := DeRhamCohomology.mk_surjective x
  obtain ⟨β, rfl⟩ := DeRhamCohomology.mk_surjective y
  congr 1; exact Subtype.ext (Subsingleton.elim _ _)

/-- `H^0(DiffeologicalTorus a) ≃ₗ[ℝ] ℝ` when `a` is irrational. -/
def irrationalTorusCohomZeroEquiv {a : ℝ} (ha : Irrational a) :
    RealDeRhamCohomology 0 (DiffeologicalTorus a) ≃ₗ[ℝ] ℝ :=
  let eval : RealDeRhamCohomology 0 (DiffeologicalTorus a) →ₗ[ℝ] ℝ :=
    Submodule.liftQ
      ((DifferentialForm.exactForms 0 (DiffeologicalTorus a) ℝ).comap
        (DifferentialForm.closedForms 0 (DiffeologicalTorus a) ℝ).subtype)
      { toFun := fun ω ↦
          DifferentialForm.zeroFormLinearEquiv (DiffeologicalTorus a) ℝ ω.1
            (DiffeologicalTorus.mk a 0)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      fun ω hω ↦ by
        rw [Submodule.mem_comap, Submodule.coe_subtype, DifferentialForm.mem_exactForms_zero_iff]
          at hω
        simp [LinearMap.mem_ker, hω]
  LinearEquiv.ofBijective eval ⟨by
    intro c₁ c₂ h
    rw [← sub_eq_zero]
    have h0 : eval (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨ω, hω⟩ := DeRhamCohomology.mk_surjective (c₁ - c₂)
    rw [← hω] at h0 ⊢
    rw [DeRhamCohomology.mk_eq_zero_iff, DifferentialForm.mem_exactForms_zero_iff]
    obtain ⟨c, hc⟩ := irrationalTorusZeroForm_const ha ω.1
    have hc0 : c = 0 := by
      have h1 : eval (DeRhamCohomology.mk ω) = c := by
        change DifferentialForm.zeroFormLinearEquiv (DiffeologicalTorus a) ℝ ω.1
            (DiffeologicalTorus.mk a 0) = c
        rw [hc]
        simp [DifferentialForm.one_def]
      exact h1.symm.trans h0
    rw [hc, hc0, zero_smul],
    fun r ↦ ⟨r • DeRhamCohomology.one (DiffeologicalTorus a), by
      rw [map_smul, smul_eq_mul]
      change r * (1 : ℝ) = r
      ring⟩⟩

/-- Every 1-form on `DiffeologicalTorus a` is a constant scalar multiple of
`irrationalTorusFormOne a` when `a` is irrational. -/
theorem irrationalTorusFormOne_eq_smul {a : ℝ} (ha : Irrational a)
    (ω : RealDifferentialForm 1 (DiffeologicalTorus a)) :
    ∃ c : ℝ, ω = c • irrationalTorusFormOne a := by
  let f : ℝ → ℝ :=
    realFormOneCoeffTorus (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a) ω)
  have hf_cont : Continuous f := (contDiff_realFormOneCoeffTorus _).continuous
  have hf_per : ∀ d ∈ (AddSubgroup.closure ({1, a} : Set ℝ) : Set ℝ), f d = f 0 :=
    fun d hd ↦ by
      let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      let q₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ proj₀ x + d
      have hq₂ : IsPlot q₂ := (proj₀.contDiff.add contDiff_const).isPlot
      have hcomp : DiffeologicalTorus.mk a ∘ ⇑proj₀ = DiffeologicalTorus.mk a ∘ q₂ :=
        funext fun x ↦ by
          simp only [Function.comp_apply, q₂]
          exact (diffeologicalTorus_mk_eq_iff a (proj₀ x) (proj₀ x + d)).mpr
            (by simpa [sub_add_cancel_left] using
              (AddSubgroup.closure ({1, a} : Set ℝ)).neg_mem hd)
      have hhor := pullback_mem_horizForms (dSmooth_diffeologicalTorus_mk a) ω proj₀ q₂
        proj₀.contDiff.isPlot hq₂ hcomp
      have hval := DFunLike.congr_fun (congrFun hhor (EuclideanSpace.single (0 : Fin 1) 0))
        (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      rw [realFormOne_evalPlot_eq_torus _ q₂ hq₂] at hval
      have hfd : fderiv ℝ q₂ (EuclideanSpace.single (0 : Fin 1) 0)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
        have : fderiv ℝ q₂ (EuclideanSpace.single (0 : Fin 1) 0) = proj₀ := by
          simp [q₂]
        rw [this]; simp [proj₀]
      rw [hfd, mul_one] at hval
      simpa [q₂, proj₀, f, realFormOneCoeffTorus] using hval.symm
  have hf_const : ∀ t : ℝ, f t = f 0 := fun t ↦
    congrFun (Continuous.ext_on (dense_periodGroup ha) hf_cont continuous_const hf_per) t
  refine ⟨f 0, ?_⟩
  apply DifferentialForm.pullback_injective_of_isSubduction (isSubduction_diffeologicalTorus_mk a)
  apply realFormOneCoeffTorus_injective
  funext t
  rw [map_smul, pullback_diffeologicalTorus_mk_formOne, map_smul, Pi.smul_apply,
    realFormOneCoeffTorus_dx, smul_eq_mul, mul_one]
  exact hf_const t

/-- `H^1(DiffeologicalTorus a) ≃ₗ[ℝ] ℝ` when `a` is irrational. -/
def irrationalTorusCohomOneEquiv {a : ℝ} (ha : Irrational a) :
    RealDeRhamCohomology 1 (DiffeologicalTorus a) ≃ₗ[ℝ] ℝ :=
  let eval : RealDeRhamCohomology 1 (DiffeologicalTorus a) →ₗ[ℝ] ℝ :=
    Submodule.liftQ
      ((DifferentialForm.exactForms 1 (DiffeologicalTorus a) ℝ).comap
        (DifferentialForm.closedForms 1 (DiffeologicalTorus a) ℝ).subtype)
      { toFun := fun ω ↦
          (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a) ω.1).evalPlot
            (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.isPlot
            (EuclideanSpace.single (0 : Fin 1) 0)
            (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      fun ω hω ↦ by
        rw [Submodule.mem_comap, Submodule.coe_subtype, DifferentialForm.mem_exactForms_succ_iff]
          at hω
        obtain ⟨η, hη⟩ := hω
        rw [irrationalTorusExtDerivZero_eq_zero ha η] at hη
        simp [LinearMap.mem_ker, ← hη]
  LinearEquiv.ofBijective eval ⟨by
    intro c₁ c₂ h
    rw [← sub_eq_zero]
    have h0 : eval (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨ω, hω⟩ := DeRhamCohomology.mk_surjective (c₁ - c₂)
    rw [← hω] at h0 ⊢
    obtain ⟨c, hc⟩ := irrationalTorusFormOne_eq_smul ha ω.1
    have hc0 : c = 0 := by
      have h1 : eval (DeRhamCohomology.mk ω) = c := by
        change realFormOneCoeffTorus
            (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a) ω.1) 0 = c
        rw [hc, map_smul, pullback_diffeologicalTorus_mk_formOne, map_smul, Pi.smul_apply,
          realFormOneCoeffTorus_dx, smul_eq_mul, mul_one]
      exact h1.symm.trans h0
    rw [DeRhamCohomology.mk_eq_zero_iff, hc, hc0, zero_smul]
    exact Submodule.zero_mem _,
    fun r ↦ ⟨r • DeRhamCohomology.mk
        ⟨irrationalTorusFormOne a, irrationalTorusFormOne_mem_closedForms a⟩, by
      rw [map_smul, smul_eq_mul]
      change r * realFormOneCoeffTorus
        (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a)
          (irrationalTorusFormOne a)) 0 = r
      rw [pullback_diffeologicalTorus_mk_formOne, realFormOneCoeffTorus_dx, mul_one]⟩⟩

/-! ### 3. Obstruction to horizontally cohomologically null generating families -/

private lemma fderiv_univBall_comp_symm_torus {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.ball z r) :
    (fderiv ℝ (OpenPartialHomeomorph.univBall z r)
      ((OpenPartialHomeomorph.univBall z r).symm w)).comp
      (fderiv ℝ (OpenPartialHomeomorph.univBall z r).symm w) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  let φ := OpenPartialHomeomorph.univBall z r
  have hwt : w ∈ φ.target := (OpenPartialHomeomorph.univBall_target z hr).symm ▸ hw
  have hφ_diff : DifferentiableAt ℝ φ (φ.symm w) :=
    (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ (⊤ : ℕ∞) φ).differentiable
      (by simp) (φ.symm w)
  have hsymm_diff : DifferentiableAt ℝ φ.symm w :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ (⊤ : ℕ∞) φ.symm (Metric.ball z r)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hcomp : (φ ∘ φ.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [φ.open_target.mem_nhds hwt] with y hy
    exact φ.right_inv hy
  rw [← fderiv_comp w hφ_diff hsymm_diff, hcomp.fderiv_eq, fderiv_id]

/-- If an open plot `α` of `DiffeologicalTorus a` (`a` irrational) annihilates the class
`[irrationalTorusFormOne a]` in horizontal cohomology `H^1(α)`, then
`α* (irrationalTorusFormOne a) = 0`. -/
theorem pullback_irrationalTorusFormOne_eq_zero_of_horizCohomNull {a : ℝ} (ha : Irrational a)
    (α : OpenPlot (DiffeologicalTorus a))
    (hnull : horizPullbackCohom 1 α.toFun α.dSmooth_toFun
      (DeRhamCohomology.mk
        ⟨irrationalTorusFormOne a, irrationalTorusFormOne_mem_closedForms a⟩) = 0) :
    DifferentialForm.pullback α.dSmooth_toFun (irrationalTorusFormOne a) = 0 := by
  rw [horizPullbackCohom_mk, horizCohomMk_eq_zero_iff, mem_horizExactForms_succ_iff] at hnull
  obtain ⟨g, hg⟩ := hnull
  have hg_eq : DifferentialForm.extDeriv g.1 =
      DifferentialForm.pullback α.dSmooth_toFun (irrationalTorusFormOne a) :=
    congrArg Subtype.val hg
  let G : DSmoothMap α.domain ℝ := DifferentialForm.zeroFormLinearEquiv α.domain ℝ g.1
  have hG_horiz : ∀ x y : α.domain, α.toFun x = α.toFun y → G x = G y := fun x y hxy ↦ by
    have hcomp : α.toFun ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x) =
        α.toFun ∘ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ y) := funext fun _ ↦ hxy
    have hev := g.2 (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x)
      (fun _ : EuclideanSpace ℝ (Fin 0) ↦ y) isPlot_const isPlot_const hcomp
    exact congrArg (fun A ↦ A ![]) (congrFun hev 0)
  ext m p hp z v
  rw [DifferentialForm.zero_evalPlot]
  have hpα : IsPlot (α.toFun ∘ p) := hp.dSmooth_comp α.dSmooth_toFun
  obtain ⟨w, hw, hzw, -, lift, hlift, hqlift⟩ :=
    locallyLifts_iff.mp ((isSubduction_diffeologicalTorus_mk a).locallyLifts hpα) z (mem_univ z)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hw z hzw
  let φ := OpenPartialHomeomorph.univBall z r
  have htarget : φ.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hφw : MapsTo φ univ w := fun y _ ↦
    hball (htarget ▸ φ.map_source (by simp [φ]))
  let fHat : EuclideanSpace ℝ (Fin m) → ℝ := lift ∘ φ
  have hfHat : IsPlot fHat := hlift.isPlot_comp hφw OpenPartialHomeomorph.contDiff_univBall
  have hqf : DiffeologicalTorus.mk a ∘ fHat = (α.toFun ∘ p) ∘ φ :=
    funext fun y ↦ hqlift (hφw (mem_univ y))
  have hpφ : IsPlot (p ∘ φ) := isPlot_reparam hp OpenPartialHomeomorph.contDiff_univBall
  let gHat : EuclideanSpace ℝ (Fin m) → ℝ := ⇑G ∘ (p ∘ φ)
  have hgHat_cd : ContDiff ℝ (⊤ : ℕ∞) gHat := (G.dSmooth m (p ∘ φ) hpφ).contDiff
  have hfHat_cd : ContDiff ℝ (⊤ : ℕ∞) fHat := hfHat.contDiff
  have hfderiv_eq : ∀ y u, fderiv ℝ gHat y u = fderiv ℝ fHat y u := fun y u ↦ by
    have h1 := DFunLike.congr_fun
      (congrFun (congrArg (fun η : RealDifferentialForm 1 α.domain ↦ η.evalPlot (p ∘ φ) hpφ)
        hg_eq) y)
      (fun _ ↦ u)
    have hL : (DifferentialForm.extDeriv g.1).evalPlot (p ∘ φ) hpφ y (fun _ ↦ u) =
        fderiv ℝ gHat y u := by
      have hg_eval : g.1.evalPlot (p ∘ φ) hpφ =
          fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin m)) (Fin 0)
            (gHat x) := by
        have hsymm : (DifferentialForm.zeroFormLinearEquiv α.domain ℝ).symm G = g.1 :=
          (DifferentialForm.zeroFormLinearEquiv α.domain ℝ).symm_apply_apply g.1
        rw [← hsymm]
        rfl
      change _root_.extDeriv (g.1.evalPlot (p ∘ φ) hpφ) y (fun _ ↦ u) = fderiv ℝ gHat y u
      rw [extDeriv_apply ((g.1.contDiff_evalPlot (p ∘ φ) hpφ).differentiable (by simp) y)]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, pow_zero, one_smul, add_zero]
      have hfn : (fun x ↦ g.1.evalPlot (p ∘ φ) hpφ x ((0 : Fin 1).removeNth (fun _ ↦ u))) = gHat :=
        funext fun x ↦ by rw [hg_eval]; rfl
      rw [hfn]
    have hR : (DifferentialForm.pullback α.dSmooth_toFun
        (irrationalTorusFormOne a)).evalPlot (p ∘ φ) hpφ y (fun _ ↦ u) = fderiv ℝ fHat y u := by
      rw [DifferentialForm.pullback_evalPlot]
      have hcomp : α.toFun ∘ (p ∘ φ) = DiffeologicalTorus.mk a ∘ fHat := hqf.symm
      rw [(irrationalTorusFormOne a).evalPlot_congr
        (hp₂ := hfHat.dSmooth_comp (dSmooth_diffeologicalTorus_mk a)) hcomp]
      change (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a)
        (irrationalTorusFormOne a)).evalPlot fHat hfHat y (fun _ ↦ u) = fderiv ℝ fHat y u
      rw [pullback_diffeologicalTorus_mk_formOne, DifferentialForm.dx_evalPlot_apply]
    rw [← hL, ← hR, h1]
  have hdiff_zero : ∀ y, fderiv ℝ (gHat - fHat) y = 0 := fun y ↦ by
    ext u
    have hsub : fderiv ℝ (gHat - fHat) y = fderiv ℝ gHat y - fderiv ℝ fHat y :=
      fderiv_sub (hgHat_cd.differentiable (by simp) y) (hfHat_cd.differentiable (by simp) y)
    rw [hsub]
    simp [hfderiv_eq y u]
  have hgHat_eq : ∀ y, gHat y = fHat y + (gHat 0 - fHat 0) := fun y ↦ by
    have hconst := is_const_of_fderiv_eq_zero
      ((hgHat_cd.sub hfHat_cd).differentiable (by simp)) hdiff_zero y 0
    change gHat y - fHat y = gHat 0 - fHat 0 at hconst
    linarith
  have hfHat_const : ∀ y₁ y₂, fHat y₁ = fHat y₂ := fun y₁ y₂ ↦ by
    by_contra hne
    have hcontra : ∀ u₁ u₂, fHat u₁ < fHat u₂ → False := fun u₁ u₂ hlt ↦ by
      obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_grp⟩ := (dense_periodGroup ha).inter_open_nonempty
        (Set.Ioo 0 (fHat u₂ - fHat u₁)) isOpen_Ioo
        ⟨(fHat u₂ - fHat u₁) / 2, by constructor <;> linarith⟩
      have hpre : IsPreconnected (Set.range fHat) := by
        rw [← Set.image_univ]; exact isPreconnected_univ.image fHat hfHat_cd.continuous.continuousOn
      have hmem_range : fHat u₁ + δ ∈ Set.range fHat :=
        hpre.Icc_subset ⟨u₁, rfl⟩ ⟨u₂, rfl⟩ ⟨by linarith, by linarith⟩
      obtain ⟨u₃, hu₃⟩ := hmem_range
      have hproj : DiffeologicalTorus.mk a (fHat u₃) = DiffeologicalTorus.mk a (fHat u₁) :=
        (diffeologicalTorus_mk_eq_iff a (fHat u₃) (fHat u₁)).mpr (by simpa [hu₃] using hδ_grp)
      have hα_eq : α.toFun (p (φ u₃)) = α.toFun (p (φ u₁)) := by
        have h3 := congrFun hqf u₃
        have h1 := congrFun hqf u₁
        simp only [Function.comp_apply] at h3 h1
        rw [← h3, ← h1, hproj]
      have hg_eq' : gHat u₃ = gHat u₁ := hG_horiz (p (φ u₃)) (p (φ u₁)) hα_eq
      rw [hgHat_eq u₃, hgHat_eq u₁, hu₃] at hg_eq'
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra y₁ y₂ hlt
    · exact hcontra y₂ y₁ hgt
  have hfHat_fderiv_zero : fderiv ℝ fHat (φ.symm z) = 0 := by
    have hconst : fHat = fun _ ↦ fHat 0 := funext fun y ↦ hfHat_const y 0
    rw [hconst, fderiv_const_apply]
  have hω_comp_zero : (DifferentialForm.pullback α.dSmooth_toFun
      (irrationalTorusFormOne a)).evalPlot (p ∘ φ) hpφ (φ.symm z) = 0 := by
    ext w
    rw [DifferentialForm.pullback_evalPlot]
    have hcomp : α.toFun ∘ (p ∘ φ) = DiffeologicalTorus.mk a ∘ fHat := hqf.symm
    rw [(irrationalTorusFormOne a).evalPlot_congr
      (hp₂ := hfHat.dSmooth_comp (dSmooth_diffeologicalTorus_mk a)) hcomp]
    change (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a)
      (irrationalTorusFormOne a)).evalPlot fHat hfHat (φ.symm z) w = 0
    rw [pullback_diffeologicalTorus_mk_formOne, DifferentialForm.dx_evalPlot_apply,
      hfHat_fderiv_zero]
    simp
  have hz_ball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hright : φ (φ.symm z) = z := φ.right_inv (htarget.symm ▸ hz_ball)
  have hrep := (DifferentialForm.pullback α.dSmooth_toFun
    (irrationalTorusFormOne a)).evalPlot_reparam p hp φ OpenPartialHomeomorph.contDiff_univBall
    (φ.symm z)
  have hback : ((DifferentialForm.pullback α.dSmooth_toFun
      (irrationalTorusFormOne a)).evalPlot (p ∘ φ) hpφ (φ.symm z)).compContinuousLinearMap
      (fderiv ℝ φ.symm z) =
      (DifferentialForm.pullback α.dSmooth_toFun (irrationalTorusFormOne a)).evalPlot p hp z := by
    rw [hrep, ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
      hright, fderiv_univBall_comp_symm_torus z hr hz_ball]
    rfl
  rw [← hback, hω_comp_zero]
  rfl

/-- For any irrational `a`, `DiffeologicalTorus a` admits no generating family of horizontally
cohomologically null plots. -/
theorem not_exists_horizNull_generatingFamily_irrationalTorus {a : ℝ} (ha : Irrational a)
    {ι : Type*} (α : ι → OpenPlot (DiffeologicalTorus a)) (hgen : IsGeneratingFamily α) :
    ¬ ∀ i, horizPullbackCohom 1 (α i).toFun (α i).dSmooth_toFun = 0 := by
  intro hnull
  have hpb : ∀ i, DifferentialForm.pullback (α i).dSmooth_toFun (irrationalTorusFormOne a) = 0 :=
    fun i ↦ pullback_irrationalTorusFormOne_eq_zero_of_horizCohomNull ha (α i)
      (by rw [hnull i, LinearMap.zero_apply])
  have hzero : irrationalTorusFormOne a = 0 :=
    eq_zero_of_pullback_eq_zero_of_isGeneratingFamily α hgen hpb
  have hdx := congrArg (DifferentialForm.pullback (dSmooth_diffeologicalTorus_mk a)) hzero
  rw [pullback_diffeologicalTorus_mk_formOne, map_zero] at hdx
  exact DifferentialForm.dx_ne_zero hdx

end Papers.arxiv_2306_06478
