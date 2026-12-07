module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v4), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2303_00156.SurfacePieceInner
public import Papers.arxiv_2303_00156.SurfaceSections

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Pre-Hilbert Space of Multi-Piece Surface Sections (`SurfaceVectorSpace 𝒱`)

Formalizes the pre-Hilbert space $V$ of finite linear combinations of sections over space-like
rectangular pieces (Section 3, Eq. `e.v.1`, and Definition `d.inn.2`) from Adrian P. C. Lim,
*An unitary representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using surfaces in
$\mathbb{R}^4$* (`arXiv:2303.00156v4`), under standard Lean axioms:

- `SurfaceAmbientSpace 𝒱` and `SurfaceVectorSpace 𝒱` (`V`): finitely supported families indexed
  by `(frame, sliceCoord)` with frame evaluation `evalInFrame` (Eq. `e.v.1`).
- $L^2(\text{planeMeasure})$ integrability of zero-extended sections (`memLp_extField`,
  `memLp_toAmbient`) and the sesquilinear pre-inner product `surfaceSesqInner` (Def. `d.inn.2`).
- Frame and slice orthogonality, basis expansion (`surfaceSesqInner_ofBasisCoeff`), and bridge
  to parametrized Wick integrals (`surfaceSesqInner_elemVector_eq_wickSesqIntegral`).
- Canonical embedding `SurfaceSection.toVector` of multi-piece section families into
  `SurfaceVectorSpace 𝒱` with componentwise orthogonality (`surfaceSesqInner_toVector_self`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00156

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ### Ambient Space and `SurfaceVectorSpace 𝒱` (Eq. `e.v.1`) -/

/-- Ambient complex vector space of finitely supported families of sections indexed by
`(frame, sliceCoord)`. -/
abbrev SurfaceAmbientSpace (𝒱 : Type*) [NormedAddCommGroup 𝒱] : Type _ :=
  (SpacelikeFrame × (ℝ × ℝ)) →₀
    (Spacetime → WithLp 2 (TauCeti.Complexification 𝒱))

/-- Ambient representation of a single `SurfacePieceSection 𝒱` at its `(frame, sliceCoord)`
key. -/
def elemAmbient {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (s : SurfacePieceSection 𝒱) : SurfaceAmbientSpace 𝒱 :=
  Finsupp.single (s.frame, s.sliceCoord) s.extField

theorem elemAmbient_def {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (s : SurfacePieceSection 𝒱) :
    elemAmbient s = Finsupp.single (s.frame, s.sliceCoord) s.extField := by rfl

/-- Complex span of elementary piece sections inside `SurfaceAmbientSpace 𝒱`. -/
def surfaceSubmodule (𝒱 : Type*) [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] :
    Submodule ℂ (SurfaceAmbientSpace 𝒱) :=
  Submodule.span ℂ (Set.range (elemAmbient (𝒱 := 𝒱)))

theorem surfaceSubmodule_def (𝒱 : Type*) [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱] :
    surfaceSubmodule 𝒱 = Submodule.span ℂ (Set.range (elemAmbient (𝒱 := 𝒱))) := by rfl

/-- Complex vector space $V$ of finite linear combinations of sections over space-like
rectangular pieces (`main.tex:293`). -/
@[ext]
structure SurfaceVectorSpace (𝒱 : Type*) [NormedAddCommGroup 𝒱]
    [InnerProductSpace ℝ 𝒱] where
  /-- Underlying finitely supported section family in `SurfaceAmbientSpace 𝒱`. -/
  toAmbient : SurfaceAmbientSpace 𝒱
  /-- Membership proof in `surfaceSubmodule 𝒱`. -/
  mem_span : toAmbient ∈ surfaceSubmodule 𝒱

section SurfaceVectorSpaceAlg

variable {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]

instance instZeroSurfaceVectorSpace : Zero (SurfaceVectorSpace 𝒱) :=
  ⟨⟨0, (surfaceSubmodule 𝒱).zero_mem⟩⟩

instance instInhabitedSurfaceVectorSpace : Inhabited (SurfaceVectorSpace 𝒱) :=
  ⟨0⟩

instance instAddSurfaceVectorSpace : Add (SurfaceVectorSpace 𝒱) :=
  ⟨fun u v ↦ ⟨u.toAmbient + v.toAmbient, (surfaceSubmodule 𝒱).add_mem u.mem_span v.mem_span⟩⟩

instance instNegSurfaceVectorSpace : Neg (SurfaceVectorSpace 𝒱) :=
  ⟨fun u ↦ ⟨-u.toAmbient, (surfaceSubmodule 𝒱).neg_mem u.mem_span⟩⟩

instance instSubSurfaceVectorSpace : Sub (SurfaceVectorSpace 𝒱) :=
  ⟨fun u v ↦ ⟨u.toAmbient - v.toAmbient, (surfaceSubmodule 𝒱).sub_mem u.mem_span v.mem_span⟩⟩

instance instSMulNatSurfaceVectorSpace : SMul ℕ (SurfaceVectorSpace 𝒱) :=
  ⟨fun n u ↦ ⟨n • u.toAmbient, (surfaceSubmodule 𝒱).smul_of_tower_mem n u.mem_span⟩⟩

instance instSMulIntSurfaceVectorSpace : SMul ℤ (SurfaceVectorSpace 𝒱) :=
  ⟨fun n u ↦ ⟨n • u.toAmbient, (surfaceSubmodule 𝒱).smul_of_tower_mem n u.mem_span⟩⟩

instance instSMulComplexSurfaceVectorSpace : SMul ℂ (SurfaceVectorSpace 𝒱) :=
  ⟨fun c u ↦ ⟨c • u.toAmbient, (surfaceSubmodule 𝒱).smul_mem c u.mem_span⟩⟩

instance instAddCommGroupSurfaceVectorSpace : AddCommGroup (SurfaceVectorSpace 𝒱) :=
  Function.Injective.addCommGroup SurfaceVectorSpace.toAmbient
    (fun _ _ h ↦ SurfaceVectorSpace.ext h) (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModuleComplexSurfaceVectorSpace : Module ℂ (SurfaceVectorSpace 𝒱) :=
  Function.Injective.module ℂ
    ({ toFun := SurfaceVectorSpace.toAmbient
       map_zero' := by rfl
       map_add' := fun _ _ ↦ by rfl } : SurfaceVectorSpace 𝒱 →+ SurfaceAmbientSpace 𝒱)
    (fun _ _ h ↦ SurfaceVectorSpace.ext h) (fun _ _ ↦ by rfl)

@[simp]
theorem toAmbient_zero : (0 : SurfaceVectorSpace 𝒱).toAmbient = 0 := by rfl

@[simp]
theorem toAmbient_add (u v : SurfaceVectorSpace 𝒱) :
    (u + v).toAmbient = u.toAmbient + v.toAmbient := by rfl

@[simp]
theorem toAmbient_neg (u : SurfaceVectorSpace 𝒱) :
    (-u).toAmbient = -u.toAmbient := by rfl

@[simp]
theorem toAmbient_sub (u v : SurfaceVectorSpace 𝒱) :
    (u - v).toAmbient = u.toAmbient - v.toAmbient := by rfl

@[simp]
theorem toAmbient_smul (c : ℂ) (u : SurfaceVectorSpace 𝒱) :
    (c • u).toAmbient = c • u.toAmbient := by rfl

/-- Elementary vector $(S, f_\alpha \otimes E^\alpha, \{\hat{f}_0, \hat{f}_1\}) \in V$. -/
def elemVector (s : SurfacePieceSection 𝒱) : SurfaceVectorSpace 𝒱 :=
  ⟨elemAmbient s, Submodule.subset_span ⟨s, rfl⟩⟩

@[simp]
theorem toAmbient_elemVector (s : SurfacePieceSection 𝒱) :
    (elemVector s).toAmbient = elemAmbient s := by rfl

/-- Zero Vector Remark (`main.tex:297`): `(S, 0, {f₀, f₁}) = 0` in `V`. -/
theorem elemVector_zero_section (F : SpacelikeFrame) (S : Set Spacetime)
    (hS : IsSpacelikeRectSet F S) :
    elemVector (SurfacePieceSection.zero (𝒱 := 𝒱) F S hS) = 0 := by
  classical
  apply SurfaceVectorSpace.ext
  apply Finsupp.ext
  intro k
  funext x
  rw [toAmbient_elemVector, elemAmbient_def, toAmbient_zero, Finsupp.zero_apply,
    Finsupp.single_apply]
  split_ifs with h
  · simp [SurfacePieceSection.extField_def]
  · rfl

theorem elemVector_eq_zero_of_forall_eq_zero (s : SurfacePieceSection 𝒱)
    (hs : ∀ x ∈ s.surface, s.field x = 0) : elemVector s = 0 := by
  classical
  apply SurfaceVectorSpace.ext
  apply Finsupp.ext
  intro k
  funext x
  rw [toAmbient_elemVector, elemAmbient_def, toAmbient_zero, Finsupp.zero_apply,
    Finsupp.single_apply]
  split_ifs with h
  · by_cases hx : x ∈ s.surface
    · rw [s.extField_of_mem hx, hs x hx]; rfl
    · rw [s.extField_of_notMem hx]; rfl
  · rfl

/-- Total field evaluated in frame `F` at spacetime point `x` (`main.tex:282-286`). -/
def evalInFrame (u : SurfaceVectorSpace 𝒱) (F : SpacelikeFrame) (x : Spacetime) :
    WithLp 2 (TauCeti.Complexification 𝒱) :=
  u.toAmbient.sum fun k φ ↦ @ite _ (k.1 = F) (Classical.propDecidable _) (φ x) 0

theorem evalInFrame_def (u : SurfaceVectorSpace 𝒱) (F : SpacelikeFrame) (x : Spacetime) :
    evalInFrame u F x = u.toAmbient.sum fun k φ ↦
      @ite _ (k.1 = F) (Classical.propDecidable _) (φ x) 0 := by rfl

private theorem evalInFrame_eq_sum_of_subset {u : SurfaceVectorSpace 𝒱}
    {s : Finset (SpacelikeFrame × (ℝ × ℝ))} (hs : u.toAmbient.support ⊆ s)
    (F : SpacelikeFrame) (x : Spacetime) :
    evalInFrame u F x = ∑ k ∈ s,
      @ite _ (k.1 = F) (Classical.propDecidable _) (u.toAmbient k x) 0 := by
  rw [evalInFrame_def, Finsupp.sum]
  refine Finset.sum_subset hs fun k _ hk ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hk]
  simp

@[simp]
theorem evalInFrame_zero (F : SpacelikeFrame) (x : Spacetime) :
    evalInFrame (0 : SurfaceVectorSpace 𝒱) F x = 0 := by
  rw [evalInFrame_def 0 F x, toAmbient_zero, Finsupp.sum_zero_index]

@[simp]
theorem evalInFrame_add (u v : SurfaceVectorSpace 𝒱) (F : SpacelikeFrame) (x : Spacetime) :
    evalInFrame (u + v) F x = evalInFrame u F x + evalInFrame v F x := by
  classical
  let s := u.toAmbient.support ∪ v.toAmbient.support
  have huv : (u + v).toAmbient.support ⊆ s := by
    rw [toAmbient_add]
    exact Finsupp.support_add
  rw [evalInFrame_eq_sum_of_subset huv, evalInFrame_eq_sum_of_subset Finset.subset_union_left,
    evalInFrame_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 = F <;> simp [hk]

@[simp]
theorem evalInFrame_smul (c : ℂ) (u : SurfaceVectorSpace 𝒱) (F : SpacelikeFrame)
    (x : Spacetime) :
    evalInFrame (c • u) F x = c • evalInFrame u F x := by
  classical
  have hcu : (c • u).toAmbient.support ⊆ u.toAmbient.support := by
    rw [toAmbient_smul]
    exact Finsupp.support_smul
  rw [evalInFrame_eq_sum_of_subset hcu, evalInFrame_eq_sum_of_subset Finset.Subset.rfl,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 = F <;> simp [hk]

@[simp]
theorem evalInFrame_elemVector_self (s : SurfacePieceSection 𝒱) (x : Spacetime) :
    evalInFrame (elemVector s) s.frame x = s.extField x := by
  classical
  rw [evalInFrame_def, toAmbient_elemVector s, elemAmbient_def s]
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem evalInFrame_elemVector_ne {s : SurfacePieceSection 𝒱} {F : SpacelikeFrame}
    (hF : s.frame ≠ F) (x : Spacetime) : evalInFrame (elemVector s) F x = 0 := by
  classical
  rw [evalInFrame_def, toAmbient_elemVector, elemAmbient_def, Finsupp.sum_single_index (by simp)]
  simp [hF]

/-- Equation `e.v.1`: linear combination of two pieces with matching frame `F` evaluates in frame
`F` to the linear combination of their zero-extended fields. -/
theorem evalInFrame_linear_comb {s₁ s₂ : SurfacePieceSection 𝒱} {F : SpacelikeFrame}
    (h₁ : s₁.frame = F) (h₂ : s₂.frame = F) (c₁ c₂ : ℂ) (x : Spacetime) :
    evalInFrame (c₁ • elemVector s₁ + c₂ • elemVector s₂) F x =
      c₁ • s₁.extField x + c₂ • s₂.extField x := by
  rw [evalInFrame_add, evalInFrame_smul, evalInFrame_smul, ← h₁, evalInFrame_elemVector_self,
    h₁, ← h₂, evalInFrame_elemVector_self]

theorem evalInFrame_linear_comb_eq_zero_of_notMem {s₁ s₂ : SurfacePieceSection 𝒱}
    {F : SpacelikeFrame} (h₁ : s₁.frame = F) (h₂ : s₂.frame = F) (c₁ c₂ : ℂ)
    {x : Spacetime} (hx : x ∉ s₁.surface ∪ s₂.surface) :
    evalInFrame (c₁ • elemVector s₁ + c₂ • elemVector s₂) F x = 0 := by
  rw [evalInFrame_linear_comb h₁ h₂, s₁.extField_of_notMem (fun h ↦ hx (Or.inl h)),
    s₂.extField_of_notMem (fun h ↦ hx (Or.inr h)), smul_zero, smul_zero, add_zero]

/-- Exact single-key ambient formula when two pieces share both frame and slice coordinate. -/
theorem smul_elemVector_add_smul_elemVector_of_eq_slice {s₁ s₂ : SurfacePieceSection 𝒱}
    (hF : s₁.frame = s₂.frame) (hc : s₁.sliceCoord = s₂.sliceCoord) (c₁ c₂ : ℂ) :
    (c₁ • elemVector s₁ + c₂ • elemVector s₂).toAmbient =
      Finsupp.single (s₁.frame, s₁.sliceCoord) (c₁ • s₁.extField + c₂ • s₂.extField) := by
  rw [toAmbient_add, toAmbient_smul, toAmbient_smul, toAmbient_elemVector, toAmbient_elemVector,
    elemAmbient_def, elemAmbient_def, hF, hc, Finsupp.smul_single, Finsupp.smul_single,
    Finsupp.single_add]

/-! ### $L^2$ Integrability and Complex Pre-Inner Product (`d.inn.2`) -/

theorem memLp_extField (s : SurfacePieceSection 𝒱) (F : SpacelikeFrame) (c : ℝ × ℝ) :
    MemLp s.extField 2 (planeMeasure F c) := by
  obtain ⟨S₀, hS₀_sub, hmS₀, hae⟩ := s.exists_measurable_ae_eq
  have hnm : NullMeasurableSet s.surface (planeMeasure F c) := s.nullMeasurableSet F c
  have hmeas : AEStronglyMeasurable s.extField (planeMeasure F c) := by
    rw [SurfacePieceSection.extField_def, aestronglyMeasurable_indicator_iff₀ hnm,
      Measure.restrict_congr_set (hae F c).2]
    exact (s.continuousOn_field.mono hS₀_sub).aestronglyMeasurable hmS₀
  have hfin : planeMeasure F c s.surface < ⊤ :=
    planeMeasure_lt_top_of_bounded F c s.isRect.isBounded
  obtain ⟨R, hR⟩ := s.bounded_field.subset_closedBall 0
  have hconst : MemLp (s.surface.indicator fun _ : Spacetime ↦ R) 2 (planeMeasure F c) :=
    memLp_indicator_const 2 hnm R (Or.inr hfin.ne)
  refine hconst.mono hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s.surface
  · rw [s.extField_of_mem hx, Set.indicator_of_mem hx]
    have hxR : ‖s.field x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨x, hx, rfl⟩
    exact hxR.trans (le_abs_self R)
  · rw [s.extField_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, norm_zero]

theorem memLp_elemAmbient (s : SurfacePieceSection 𝒱) (k : SpacelikeFrame × (ℝ × ℝ)) :
    MemLp (elemAmbient s k) 2 (planeMeasure k.1 k.2) := by
  classical
  rw [elemAmbient_def, Finsupp.single_apply]
  split_ifs
  · exact memLp_extField s k.1 k.2
  · exact MemLp.zero

theorem memLp_toAmbient (u : SurfaceVectorSpace 𝒱) (k : SpacelikeFrame × (ℝ × ℝ)) :
    MemLp (u.toAmbient k) 2 (planeMeasure k.1 k.2) := by
  have hu : u.toAmbient ∈ surfaceSubmodule 𝒱 := u.mem_span
  rw [surfaceSubmodule_def] at hu
  refine Submodule.span_induction (p := fun a _ ↦ MemLp (a k) 2 (planeMeasure k.1 k.2))
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨s, rfl⟩
    exact memLp_elemAmbient s k
  · exact MemLp.zero
  · intro x y _ _ hx hy
    exact hx.add hy
  · intro c x _ hx
    exact hx.const_smul c

theorem supported_toAmbient (u : SurfaceVectorSpace 𝒱) (k : SpacelikeFrame × (ℝ × ℝ))
    {x : Spacetime} (hx : x ∉ affineSlice k.1 k.2) : u.toAmbient k x = 0 := by
  classical
  have hu : u.toAmbient ∈ surfaceSubmodule 𝒱 := u.mem_span
  rw [surfaceSubmodule_def] at hu
  refine Submodule.span_induction (p := fun a _ ↦ a k x = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨s, rfl⟩
    rw [elemAmbient_def, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact s.extField_of_notMem fun hmem ↦ hx (s.subset_affineSlice hmem)
    · rfl
  · rfl
  · intro a b _ _ ha hb
    change a k x + b k x = 0
    rw [ha, hb, add_zero]
  · intro c a _ ha
    change c • a k x = 0
    rw [ha, smul_zero]

theorem integrable_inner_toAmbient (u v : SurfaceVectorSpace 𝒱)
    (k : SpacelikeFrame × (ℝ × ℝ)) :
    Integrable (fun x ↦ ⟪u.toAmbient k x, v.toAmbient k x⟫_ℂ) (planeMeasure k.1 k.2) := by
  have hu := memLp_toAmbient u k
  have hv := memLp_toAmbient v k
  have hmul : Integrable (fun x ↦ ‖u.toAmbient k x‖ * ‖v.toAmbient k x‖) (planeMeasure k.1 k.2) :=
    hu.norm.integrable_mul hv.norm
  exact hmul.mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦
      norm_inner_le_norm (𝕜 := ℂ) (u.toAmbient k x) (v.toAmbient k x))

private def surfaceInner (u v : SurfaceVectorSpace 𝒱) : ℂ :=
  ∑ k ∈ u.toAmbient.support,
    ∫ x, ⟪u.toAmbient k x, v.toAmbient k x⟫_ℂ ∂(planeMeasure k.1 k.2)

private theorem surfaceInner_eq_sum_of_subset [DecidableEq (SpacelikeFrame × (ℝ × ℝ))]
    {u v : SurfaceVectorSpace 𝒱} {s : Finset (SpacelikeFrame × (ℝ × ℝ))}
    (hs : u.toAmbient.support ∩ v.toAmbient.support ⊆ s) :
    surfaceInner u v =
      ∑ k ∈ s, ∫ x, ⟪u.toAmbient k x, v.toAmbient k x⟫_ℂ ∂(planeMeasure k.1 k.2) := by
  rw [surfaceInner]
  have hzero : ∀ k, k ∉ v.toAmbient.support →
      (∫ x, ⟪u.toAmbient k x, v.toAmbient k x⟫_ℂ ∂(planeMeasure k.1 k.2)) = 0 := fun k hk ↦ by
    have hv0 : v.toAmbient k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [hv0]
  rw [← Finset.sum_subset Finset.inter_subset_left (fun k hk hki ↦
    hzero k (fun hv ↦ hki (Finset.mem_inter.mpr ⟨hk, hv⟩)))]
  refine Finset.sum_subset hs fun k _ hk ↦ ?_
  rw [Finset.mem_inter, not_and_or] at hk
  rcases hk with hk | hk
  · have hu0 : u.toAmbient k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [hu0]
  · exact hzero k hk

/-- `PreInnerProductSpace.Core ℂ` structure on `SurfaceVectorSpace 𝒱`. -/
@[instance_reducible]
def surfacePreInnerCore : PreInnerProductSpace.Core ℂ (SurfaceVectorSpace 𝒱) where
  inner := surfaceInner
  conj_inner_symm x y := by
    classical
    rw [surfaceInner_eq_sum_of_subset (s := y.toAmbient.support ∩ x.toAmbient.support)
        Finset.Subset.rfl,
      surfaceInner_eq_sum_of_subset (s := x.toAmbient.support ∩ y.toAmbient.support)
        Finset.Subset.rfl,
      Finset.inter_comm, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change conj (∫ a, ⟪y.toAmbient k a, x.toAmbient k a⟫_ℂ ∂(planeMeasure k.1 k.2)) = _
    rw [← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    exact inner_conj_symm _ _
  re_inner_nonneg x := by
    change 0 ≤ (surfaceInner x x).re
    rw [surfaceInner, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hint := integrable_inner_toAmbient x x k
    rw [← RCLike.re_to_complex, ← integral_re hint]
    refine MeasureTheory.integral_nonneg fun a ↦ ?_
    exact inner_self_nonneg
  add_left x y z := by
    classical
    let s := (x.toAmbient.support ∪ y.toAmbient.support) ∩ z.toAmbient.support
    have hsxy : (x + y).toAmbient.support ∩ z.toAmbient.support ⊆ s := by
      refine Finset.inter_subset_inter_right ?_
      rw [toAmbient_add]
      exact Finsupp.support_add
    have hsx : x.toAmbient.support ∩ z.toAmbient.support ⊆ s :=
      Finset.inter_subset_inter_right Finset.subset_union_left
    have hsy : y.toAmbient.support ∩ z.toAmbient.support ⊆ s :=
      Finset.inter_subset_inter_right Finset.subset_union_right
    change surfaceInner (x + y) z = surfaceInner x z + surfaceInner y z
    rw [surfaceInner_eq_sum_of_subset hsxy, surfaceInner_eq_sum_of_subset hsx,
      surfaceInner_eq_sum_of_subset hsy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_add (integrable_inner_toAmbient x z k) (integrable_inner_toAmbient y z k)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [toAmbient_add, Finsupp.add_apply, Pi.add_apply, inner_add_left]
  smul_left x y r := by
    classical
    let s := x.toAmbient.support ∩ y.toAmbient.support
    have hsr : (r • x).toAmbient.support ∩ y.toAmbient.support ⊆ s := by
      refine Finset.inter_subset_inter_right ?_
      rw [toAmbient_smul]
      exact Finsupp.support_smul
    change surfaceInner (r • x) y = conj r * surfaceInner x y
    rw [surfaceInner_eq_sum_of_subset hsr, surfaceInner_eq_sum_of_subset Finset.Subset.rfl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_eq_mul, ← integral_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [toAmbient_smul, Finsupp.smul_apply, Pi.smul_apply, inner_smul_left, smul_eq_mul]

/-- Seminormed additive commutative group structure on `SurfaceVectorSpace 𝒱`. -/
instance instSeminormedAddCommGroupSurfaceVectorSpace :
    SeminormedAddCommGroup (SurfaceVectorSpace 𝒱) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (SurfaceVectorSpace 𝒱) _ _ _
    surfacePreInnerCore

/-- Complex pre-inner-product space structure on `SurfaceVectorSpace 𝒱`. -/
instance instInnerProductSpaceSurfaceVectorSpace :
    InnerProductSpace ℂ (SurfaceVectorSpace 𝒱) :=
  @InnerProductSpace.ofCore ℂ (SurfaceVectorSpace 𝒱) _ _ _ surfacePreInnerCore

theorem inner_def (u v : SurfaceVectorSpace 𝒱) :
    ⟪u, v⟫_ℂ = ∑ k ∈ u.toAmbient.support,
      ∫ x, ⟪u.toAmbient k x, v.toAmbient k x⟫_ℂ ∂(planeMeasure k.1 k.2) := by rfl

private theorem inner_eq_sum_inter [DecidableEq (SpacelikeFrame × (ℝ × ℝ))]
    (u v : SurfaceVectorSpace 𝒱) :
    ⟪u, v⟫_ℂ = ∑ k ∈ u.toAmbient.support ∩ v.toAmbient.support,
      ∫ x, ⟪u.toAmbient k x, v.toAmbient k x⟫_ℂ ∂(planeMeasure k.1 k.2) :=
  surfaceInner_eq_sum_of_subset Finset.Subset.rfl

private theorem inner_eq_sum_of_subset [DecidableEq (SpacelikeFrame × (ℝ × ℝ))]
    {u v : SurfaceVectorSpace 𝒱} {s : Finset (SpacelikeFrame × (ℝ × ℝ))}
    (hs : u.toAmbient.support ∩ v.toAmbient.support ⊆ s) :
    ⟪u, v⟫_ℂ = ∑ k ∈ s, ∫ x, ⟪u.toAmbient k x, v.toAmbient k x⟫_ℂ ∂(planeMeasure k.1 k.2) :=
  surfaceInner_eq_sum_of_subset hs

/-- Physics-convention sesquilinear pairing `surfaceSesqInner u v = ⟪v, u⟫_ℂ` from Definition
`d.inn.2`, linear in the first argument and conjugate-linear in the second. -/
def surfaceSesqInner (u v : SurfaceVectorSpace 𝒱) : ℂ := ⟪v, u⟫_ℂ

theorem surfaceSesqInner_def (u v : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner u v = ⟪v, u⟫_ℂ := by rfl

theorem surfaceSesqInner_eq_star_inner (u v : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner u v = star ⟪u, v⟫_ℂ := by
  rw [surfaceSesqInner_def, RCLike.star_def, inner_conj_symm]

@[simp]
theorem surfaceSesqInner_zero_left (v : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner (0 : SurfaceVectorSpace 𝒱) v = 0 := by
  rw [surfaceSesqInner_def 0 v, inner_zero_right]

@[simp]
theorem surfaceSesqInner_zero_right (u : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner u (0 : SurfaceVectorSpace 𝒱) = 0 := by
  rw [surfaceSesqInner_def u 0, inner_zero_left]

@[simp]
theorem surfaceSesqInner_smul_left (c : ℂ) (u v : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner (c • u) v = c * surfaceSesqInner u v := by
  simp [surfaceSesqInner_def, inner_smul_right]

@[simp]
theorem surfaceSesqInner_smul_right (c : ℂ) (u v : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner u (c • v) = star c * surfaceSesqInner u v := by
  simp [surfaceSesqInner_def, inner_smul_left, RCLike.star_def]

@[simp]
theorem surfaceSesqInner_add_left (u₁ u₂ v : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner (u₁ + u₂) v = surfaceSesqInner u₁ v + surfaceSesqInner u₂ v := by
  simp [surfaceSesqInner_def, inner_add_right]

@[simp]
theorem surfaceSesqInner_add_right (u v₁ v₂ : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner u (v₁ + v₂) = surfaceSesqInner u v₁ + surfaceSesqInner u v₂ := by
  simp [surfaceSesqInner_def, inner_add_left]

theorem surfaceSesqInner_sum_left {ι : Type*} (s : Finset ι)
    (u : ι → SurfaceVectorSpace 𝒱) (v : SurfaceVectorSpace 𝒱) :
    surfaceSesqInner (∑ i ∈ s, u i) v = ∑ i ∈ s, surfaceSesqInner (u i) v := by
  rw [surfaceSesqInner_def (∑ i ∈ s, u i) v, inner_sum]
  rfl

theorem surfaceSesqInner_sum_right {ι : Type*} (s : Finset ι)
    (u : SurfaceVectorSpace 𝒱) (v : ι → SurfaceVectorSpace 𝒱) :
    surfaceSesqInner u (∑ j ∈ s, v j) = ∑ j ∈ s, surfaceSesqInner u (v j) := by
  rw [surfaceSesqInner_def u (∑ j ∈ s, v j), sum_inner]
  rfl

/-- Definition `d.inn.2`: vectors on distinct frames are orthogonal. -/
theorem surfaceSesqInner_elemVector_eq_zero_of_frame_ne {s₁ s₂ : SurfacePieceSection 𝒱}
    (hF : s₁.frame ≠ s₂.frame) :
    surfaceSesqInner (elemVector s₁) (elemVector s₂) = 0 := by
  classical
  rw [surfaceSesqInner_def, inner_eq_sum_inter]
  have hinter : (elemVector s₂).toAmbient.support ∩ (elemVector s₁).toAmbient.support = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Finset.mem_inter, toAmbient_elemVector, toAmbient_elemVector, elemAmbient_def,
      elemAmbient_def] at hk
    have hk₂ := Finsupp.support_single_subset hk.1
    have hk₁ := Finsupp.support_single_subset hk.2
    rw [Finset.mem_singleton] at hk₂ hk₁
    exact hF (congrArg Prod.fst (hk₁.symm.trans hk₂))
  rw [hinter, Finset.sum_empty]

/-- Unordered frame-pair orthogonality (`main.tex:326`). -/
theorem surfaceSesqInner_elemVector_eq_zero_of_frame_pair_ne {s₁ s₂ : SurfacePieceSection 𝒱}
    (hF : ({s₁.frame.f₀, s₁.frame.f₁} : Set Spacetime) ≠ {s₂.frame.f₀, s₂.frame.f₁}) :
    surfaceSesqInner (elemVector s₁) (elemVector s₂) = 0 :=
  surfaceSesqInner_elemVector_eq_zero_of_frame_ne (mt (frame_pair_eq_iff _ _).mpr hF)

/-- Vectors on parallel distinct slices of the same frame are orthogonal. -/
theorem surfaceSesqInner_elemVector_eq_zero_of_slice_ne {s₁ s₂ : SurfacePieceSection 𝒱}
    (hc : s₁.sliceCoord ≠ s₂.sliceCoord) :
    surfaceSesqInner (elemVector s₁) (elemVector s₂) = 0 := by
  classical
  rw [surfaceSesqInner_def, inner_eq_sum_inter]
  have hinter : (elemVector s₂).toAmbient.support ∩ (elemVector s₁).toAmbient.support = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Finset.mem_inter, toAmbient_elemVector, toAmbient_elemVector, elemAmbient_def,
      elemAmbient_def] at hk
    have hk₂ := Finsupp.support_single_subset hk.1
    have hk₁ := Finsupp.support_single_subset hk.2
    rw [Finset.mem_singleton] at hk₂ hk₁
    exact hc (congrArg Prod.snd (hk₁.symm.trans hk₂))
  rw [hinter, Finset.sum_empty]

/-- Definition `d.inn.2`: on matching frame and slice coordinate, `surfaceSesqInner` reduces
to the set integral of `WithLp.sesqInner` over `s₁.surface ∩ s₂.surface`. -/
theorem surfaceSesqInner_elemVector_elemVector {s₁ s₂ : SurfacePieceSection 𝒱}
    {F : SpacelikeFrame} {c : ℝ × ℝ} (hF₁ : s₁.frame = F) (hF₂ : s₂.frame = F)
    (hc₁ : s₁.sliceCoord = c) (hc₂ : s₂.sliceCoord = c) :
    surfaceSesqInner (elemVector s₁) (elemVector s₂) =
      ∫ x in s₁.surface ∩ s₂.surface,
        WithLp.sesqInner (s₁.field x) (s₂.field x) ∂(planeMeasure F c) := by
  classical
  have hs : (elemVector s₂).toAmbient.support ∩ (elemVector s₁).toAmbient.support ⊆ {(F, c)} := by
    intro k hk
    rw [Finset.mem_inter, toAmbient_elemVector, elemAmbient_def, hF₂, hc₂] at hk
    exact Finsupp.support_single_subset hk.1
  rw [surfaceSesqInner_def, inner_eq_sum_of_subset hs, Finset.sum_singleton,
    ← MeasureTheory.integral_indicator₀
      ((s₁.nullMeasurableSet F c).inter (s₂.nullMeasurableSet F c))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [toAmbient_elemVector, toAmbient_elemVector, elemAmbient_def, elemAmbient_def, hF₁, hF₂,
    hc₁, hc₂, Finsupp.single_eq_same, Finsupp.single_eq_same]
  by_cases hx₁ : x ∈ s₁.surface <;> by_cases hx₂ : x ∈ s₂.surface
  · simp [hx₁, hx₂, WithLp.sesqInner_def]
  · simp [hx₁, hx₂]
  · simp [hx₁, hx₂]
  · simp [hx₁, hx₂]

theorem surfaceSesqInner_elemVector_eq_zero_of_disjoint {s₁ s₂ : SurfacePieceSection 𝒱}
    (hdisj : Disjoint s₁.surface s₂.surface) :
    surfaceSesqInner (elemVector s₁) (elemVector s₂) = 0 := by
  by_cases hF : s₁.frame = s₂.frame
  · by_cases hc : s₁.sliceCoord = s₂.sliceCoord
    · rw [surfaceSesqInner_elemVector_elemVector hF rfl hc rfl, hdisj.inter_eq,
        MeasureTheory.setIntegral_empty]
    · exact surfaceSesqInner_elemVector_eq_zero_of_slice_ne hc
  · exact surfaceSesqInner_elemVector_eq_zero_of_frame_ne hF

/-- Eq. `d.inn.2` on any rectangular intersection `s₁.surface ∩ s₂.surface =
rectParam Λ a₀ a b₂ b₃ '' Q`, expressed explicitly via `‖wickIntegrand ...‖`. -/
theorem surfaceSesqInner_elemVector_of_rect_inter {s₁ s₂ : SurfacePieceSection 𝒱}
    {F : SpacelikeFrame} {Λ : LorentzGroup4} (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁) {a₀ a : Spacetime} (ha0 : a₀ 0 = 0)
    (ha1 : a₀ 1 = 0) {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hmQ : MeasurableSet Q)
    (hF₁ : s₁.frame = F) (hF₂ : s₂.frame = F)
    (hc₁ : s₁.sliceCoord = frameCoord F a) (hc₂ : s₂.sliceCoord = frameCoord F a)
    (hinter : s₁.surface ∩ s₂.surface = rectParam Λ a₀ a b₂ b₃ '' Q) :
    surfaceSesqInner (elemVector s₁) (elemVector s₂) =
      ∫ p in Q,
        WithLp.sesqInner
          (s₁.field (rectParam Λ a₀ a b₂ b₃ p)) (s₂.field (rectParam Λ a₀ a b₂ b₃ p)) *
          (‖wickIntegrand (rectParam Λ a₀ a b₂ b₃) p‖ : ℂ) := by
  rw [surfaceSesqInner_elemVector_elemVector hF₁ hF₂ hc₁ hc₂, hinter]
  exact setIntegral_planeMeasure_sesqInner_eq_wickIntegrand h₀ h₁ ha0 ha1 hb₂ hb₃ hmQ
    s₁.field s₂.field

/-- Direct identification between `surfaceSesqInner (elemVector s₁) (elemVector s₂)` and the
parametrized integral `wickSesqIntegral` whenever `s₁.surface ∩ s₂.surface =
rectParam Λ a₀ a b₂ b₃ '' Q` with `openUnitSquare ⊆ Q ⊆ unitSquare`. -/
theorem surfaceSesqInner_elemVector_eq_wickSesqIntegral {s₁ s₂ : SurfacePieceSection 𝒱}
    {F : SpacelikeFrame} {Λ : LorentzGroup4} (h₀ : (Λ : Spacetime → Spacetime) e₀ = F.f₀)
    (h₁ : (Λ : Spacetime → Spacetime) e₁ = F.f₁) {a₀ a : Spacetime} (ha0 : a₀ 0 = 0)
    (ha1 : a₀ 1 = 0) {b₂ b₃ : ℝ} (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : openUnitSquare ⊆ Q) (hsub : Q ⊆ unitSquare)
    (hF₁ : s₁.frame = F) (hF₂ : s₂.frame = F)
    (hc₁ : s₁.sliceCoord = frameCoord F a) (hc₂ : s₂.sliceCoord = frameCoord F a)
    (hinter : s₁.surface ∩ s₂.surface = rectParam Λ a₀ a b₂ b₃ '' Q) :
    surfaceSesqInner (elemVector s₁) (elemVector s₂) =
      wickSesqIntegral s₁.frame s₂.frame (rectParam Λ a₀ a b₂ b₃) s₁.field s₂.field := by
  rw [surfaceSesqInner_elemVector_elemVector hF₁ hF₂ hc₁ hc₂, hinter,
    setIntegral_planeMeasure_sesqInner_eq_wickIntegrand_of_subset h₀ h₁ ha0 ha1 hb₂ hb₃
      hopen hsub s₁.field s₂.field,
    wickSesqIntegral_def, hF₁, hF₂, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Basis expansion of Eq. `d.inn.2` (`main.tex:321-326`) for sections `f_α ⊗ E^α` and
`g_β ⊗ E^β` on matching frame and slice. -/
theorem surfaceSesqInner_ofBasisCoeff {ι : Type*} [Fintype ι] {F : SpacelikeFrame}
    {S₁ S₂ : Set Spacetime} (hS₁ : IsSpacelikeRectSet F S₁) (hS₂ : IsSpacelikeRectSet F S₂)
    (b : OrthonormalBasis ι ℝ 𝒱) (f g : ι → Spacetime → ℂ)
    (hcf : ∀ α, ContinuousOn (f α) S₁) (hbf : ∀ α, Bornology.IsBounded (f α '' S₁))
    (hcg : ∀ β, ContinuousOn (g β) S₂) (hbg : ∀ β, Bornology.IsBounded (g β '' S₂))
    {c : ℝ × ℝ} (hc₁ : S₁ ⊆ affineSlice F c) (hc₂ : S₂ ⊆ affineSlice F c) :
    let s₁ := SurfacePieceSection.ofBasisCoeff F S₁ hS₁ b f hcf hbf
    let s₂ := SurfacePieceSection.ofBasisCoeff F S₂ hS₂ b g hcg hbg
    surfaceSesqInner (elemVector s₁) (elemVector s₂) =
      ∑ α, ∑ β,
        (∫ x in S₁ ∩ S₂, f α x * star (g β x) ∂(planeMeasure F c)) *
          ((⟪b α, b β⟫_ℝ : ℝ) : ℂ) := by
  intro s₁ s₂
  have hsc₁ : s₁.sliceCoord = c :=
    SurfacePieceSection.sliceCoord_eq_of_subset (by simpa [s₁] using hc₁)
  have hsc₂ : s₂.sliceCoord = c :=
    SurfacePieceSection.sliceCoord_eq_of_subset (by simpa [s₂] using hc₂)
  rw [surfaceSesqInner_elemVector_elemVector (F := F) (c := c)
    (by simp [s₁]) (by simp [s₂]) hsc₁ hsc₂]
  obtain ⟨S₁₀, hS₁₀_sub, hmS₁₀, hae₁⟩ := hS₁.exists_measurable_ae_eq
  obtain ⟨S₂₀, hS₂₀_sub, hmS₂₀, hae₂⟩ := hS₂.exists_measurable_ae_eq
  have hm12 : MeasurableSet (S₁₀ ∩ S₂₀) := hmS₁₀.inter hmS₂₀
  have hae12 : (S₁ ∩ S₂ : Set Spacetime) =ᵐ[planeMeasure F c] (S₁₀ ∩ S₂₀) :=
    (hae₁ F c).2.inter (hae₂ F c).2
  have hfin12 : planeMeasure F c (S₁₀ ∩ S₂₀) < ⊤ :=
    planeMeasure_lt_top_of_bounded F c
      (hS₁.isBounded.subset (Set.inter_subset_left.trans hS₁₀_sub))
  have hint_prod : ∀ α β : ι,
      IntegrableOn (fun x ↦ f α x * star (g β x)) (S₁₀ ∩ S₂₀) (planeMeasure F c) := by
    intro α β
    have hf_cont : ContinuousOn (fun x ↦ f α x * star (g β x)) (S₁₀ ∩ S₂₀) :=
      ((hcf α).mono (Set.inter_subset_left.trans hS₁₀_sub)).mul
        (Complex.continuous_conj.comp_continuousOn
          ((hcg β).mono (Set.inter_subset_right.trans hS₂₀_sub)))
    obtain ⟨Rf, hRf⟩ := (hbf α).subset_closedBall 0
    obtain ⟨Rg, hRg⟩ := (hbg β).subset_closedBall 0
    have hmem : MemLp (fun x ↦ f α x * star (g β x)) 1
        ((planeMeasure F c).restrict (S₁₀ ∩ S₂₀)) := by
      have hmeas : AEStronglyMeasurable (fun x ↦ f α x * star (g β x))
          ((planeMeasure F c).restrict (S₁₀ ∩ S₂₀)) :=
        hf_cont.aestronglyMeasurable hm12
      have := Fact.mk hfin12
      refine (memLp_const (max 0 Rf * max 0 Rg)).mono hmeas ?_
      filter_upwards [ae_restrict_mem hm12] with x hx
      have hfx : ‖f α x‖ ≤ max 0 Rf := by
        have hxB : f α x ∈ Metric.closedBall (0 : ℂ) Rf :=
          hRf (Set.mem_image_of_mem _ (hS₁₀_sub hx.1))
        rw [Metric.mem_closedBall, dist_zero_right] at hxB
        exact le_max_of_le_right hxB
      have hgx : ‖g β x‖ ≤ max 0 Rg := by
        have hxB : g β x ∈ Metric.closedBall (0 : ℂ) Rg :=
          hRg (Set.mem_image_of_mem _ (hS₂₀_sub hx.2))
        rw [Metric.mem_closedBall, dist_zero_right] at hxB
        exact le_max_of_le_right hxB
      rw [norm_mul, norm_star, Real.norm_of_nonneg (mul_nonneg (le_max_left _ _)
        (le_max_left _ _))]
      exact mul_le_mul hfx hgx (norm_nonneg _) (le_max_left _ _)
    exact memLp_one_iff_integrable.mp hmem
  have hint_term : ∀ α β : ι,
      IntegrableOn (fun x ↦ f α x * star (g β x) * ((⟪b α, b β⟫_ℝ : ℝ) : ℂ))
        (S₁₀ ∩ S₂₀) (planeMeasure F c) :=
    fun α β ↦ (hint_prod α β).mul_const _
  have hint_inner : ∀ α ∈ (Finset.univ : Finset ι),
      IntegrableOn (fun x ↦ ∑ β : ι, f α x * star (g β x) * ((⟪b α, b β⟫_ℝ : ℝ) : ℂ))
        (S₁₀ ∩ S₂₀) (planeMeasure F c) :=
    fun α _ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun β _ ↦ hint_term α β
  have hcongr : Set.EqOn
      (fun x ↦ WithLp.sesqInner (s₁.field x) (s₂.field x))
      (fun x ↦ ∑ α : ι, ∑ β : ι, f α x * star (g β x) * ((⟪b α, b β⟫_ℝ : ℝ) : ℂ))
      (S₁₀ ∩ S₂₀) := by
    intro x _
    simp only [s₁, s₂, SurfacePieceSection.ofBasisCoeff_field, b.complexifyL2_apply]
    exact WithLp.sesqInner_sum_smul_complexificationOfRealLI
      Finset.univ Finset.univ (fun α ↦ f α x) (fun β ↦ g β x) b b
  simp only [s₁, s₂, SurfacePieceSection.ofBasisCoeff_surface]
  rw [MeasureTheory.setIntegral_congr_set hae12,
    MeasureTheory.setIntegral_congr_fun hm12 hcongr,
    MeasureTheory.integral_finsetSum Finset.univ hint_inner]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun β _ ↦ hint_term α β)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [MeasureTheory.setIntegral_congr_set hae12.symm]
  exact MeasureTheory.integral_mul_const _ _

end SurfaceVectorSpaceAlg

/-! ### Multi-Piece `SurfaceSection` Embedding into `SurfaceVectorSpace 𝒱` -/

namespace SurfaceSection

variable {𝒱 : Type*} [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]

/-- Canonical vector in `SurfaceVectorSpace 𝒱` representing a multi-piece section family
$\sum_{u=1}^n (S_u, f^u, \{\hat{f}_0^u, \hat{f}_1^u\})$ (`main.tex:292-294`). -/
def toVector (σ : SurfaceSection 𝒱) : SurfaceVectorSpace 𝒱 :=
  ∑ u : Fin σ.surface.n, elemVector (σ.piece u)

theorem toVector_def (σ : SurfaceSection 𝒱) :
    σ.toVector = ∑ u : Fin σ.surface.n, elemVector (σ.piece u) := by rfl

@[simp]
theorem toVector_ofPiece (s : SurfacePieceSection 𝒱) :
    (ofPiece s).toVector = elemVector s := by
  rw [toVector_def, Fintype.sum_equiv (finCongr (ofPiece_n s))
    (fun u ↦ elemVector ((ofPiece s).piece u)) (fun _ ↦ elemVector s)
    (fun u ↦ congrArg elemVector (SurfacePieceSection.ext
      (by rw [piece_frame]; rfl) (by rw [piece_surface]; rfl) (by rw [piece_field]; rfl))),
    Fin.sum_univ_one]

@[simp]
theorem toVector_zero (S : SpacelikeSurface) :
    (zero (𝒱 := 𝒱) S).toVector = 0 := by
  rw [toVector_def]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  refine elemVector_eq_zero_of_forall_eq_zero _ fun x _ ↦ ?_
  rw [piece_field]
  exact congrFun (zero_fields S (Fin.cast (congrArg SpacelikeSurface.n (zero_surface S)) u)) x

theorem surfaceSesqInner_elemVector_piece_eq_zero_of_ne (σ : SurfaceSection 𝒱)
    {u v : Fin σ.surface.n} (huv : u ≠ v) :
    surfaceSesqInner (elemVector (σ.piece u)) (elemVector (σ.piece v)) = 0 :=
  surfaceSesqInner_elemVector_eq_zero_of_disjoint
    (by simpa only [piece_surface] using σ.surface.pairwiseDisjoint huv)

theorem surfaceSesqInner_toVector (σ₁ σ₂ : SurfaceSection 𝒱) :
    surfaceSesqInner σ₁.toVector σ₂.toVector =
      ∑ u : Fin σ₁.surface.n, ∑ v : Fin σ₂.surface.n,
        surfaceSesqInner (elemVector (σ₁.piece u)) (elemVector (σ₂.piece v)) := by
  rw [toVector_def, toVector_def, surfaceSesqInner_sum_left]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact surfaceSesqInner_sum_right Finset.univ (elemVector (σ₁.piece u)) _

theorem surfaceSesqInner_toVector_self (σ : SurfaceSection 𝒱) :
    surfaceSesqInner σ.toVector σ.toVector =
      ∑ u : Fin σ.surface.n,
        surfaceSesqInner (elemVector (σ.piece u)) (elemVector (σ.piece u)) := by
  rw [surfaceSesqInner_toVector]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single u]
  · intro v _ hvu
    exact σ.surfaceSesqInner_elemVector_piece_eq_zero_of_ne hvu.symm
  · intro hu
    exact absurd (Finset.mem_univ u) hu

end SurfaceSection

end Papers.arxiv_2303_00156
