module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando León-Saavedra, M. del Carmen
   Listán-García, María Pilar Romero de la Rosa, "Classical theorems through convergence
   methods", arXiv:2307.02237, https://arxiv.org/abs/2307.02237. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionSpace.Summability
public import PaperLib.Analysis.SequenceSpace.AlmostConvergence
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.ModulusDensity
public import PaperLib.Order.IdealConvergence
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Linear Summability Methods, Induced Weak Methods, and Classical Examples

Foundational carrier definitions and basic properties from Sections 1–3 of
`arXiv:2307.02237v1` (*Classical theorems through convergence methods*):

* Linear summability methods `R : (ℕ → E) →ₗ.[ℝ] E` (`LinearPMap`), convergence `RConvergesTo`,
  tail invariance `IsTailInvariant`, and regularity `IsRegularMethod`.
* Induced weak summability methods `inducedWeakMethod ρ X` on a real normed space `X` from a real
  method `ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ`, together with regularity preservation
  (`isRegularMethod_inducedWeakMethod`).
* Concrete regular linear summability methods used throughout Sections 2–4:
  `ordinaryMethod`, `idealMethod`, `statisticalMethod`, `almostMethod`, `matrixMethod`, and
  `cesaroStatMethod`, plus the real Silverman–Toeplitz characterizations `isRegularRealMatrix_iff`
  and `isRegularRealMatrix_iff_isRegularMethod`.

## Source correspondence

* Section 1 (`main.tex:131-145`): `RConvergesTo`, `IsTailInvariant`, `IsRegularMethod`.
* Section 2, Proposition 2.1 (`main.tex:163-178`): `InducedWeakConvergesTo`, `inducedWeakMethod`,
  `isRegularMethod_inducedWeakMethod`.
* Section 2, Corollaries 2.4–2.6 (`main.tex:215-253`): `idealMethod`, `statisticalMethod`,
  `IsRegularRealMatrix`, `isRegularRealMatrix_iff`, `isRegularRealMatrix_iff_isRegularMethod`,
  `matrixMethod`, `cesaroMean`, `cesaroStatMethod`.
* Section 3 (`main.tex:340-345`): `almostMethod`.

## Formalization Notes

None in this file; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter PaperLib Topology
open scoped ENNReal

namespace Papers.arxiv_2307_02237

section LinearSummabilityMethod

variable {E : Type*}

/-- Convergence of a sequence `x : ℕ → E` to `L : E` under a linear summability method
`R : (ℕ → E) →ₗ.[ℝ] E`: `x` lies in the domain `R.domain` and `R` assigns limit `L`. -/
def RConvergesTo [AddCommGroup E] [Module ℝ E] (R : (ℕ → E) →ₗ.[ℝ] E) (x : ℕ → E) (L : E) :
    Prop :=
  ∃ hx : x ∈ R.domain, R ⟨x, hx⟩ = L

/-- Definitional unfolding of `RConvergesTo`. -/
theorem rConvergesTo_def [AddCommGroup E] [Module ℝ E] (R : (ℕ → E) →ₗ.[ℝ] E)
    (x : ℕ → E) (L : E) :
    RConvergesTo R x L ↔ ∃ hx : x ∈ R.domain, R ⟨x, hx⟩ = L := Iff.rfl

theorem rConvergesTo_iff [AddCommGroup E] [Module ℝ E] (R : (ℕ → E) →ₗ.[ℝ] E)
    (x : ℕ → E) (L : E) :
    RConvergesTo R x L ↔ ∃ hx : x ∈ R.domain, R ⟨x, hx⟩ = L := Iff.rfl

theorem RConvergesTo.mem_domain [AddCommGroup E] [Module ℝ E] {R : (ℕ → E) →ₗ.[ℝ] E}
    {x : ℕ → E} {L : E} (h : RConvergesTo R x L) : x ∈ R.domain :=
  h.1

theorem RConvergesTo.apply_eq [AddCommGroup E] [Module ℝ E] {R : (ℕ → E) →ₗ.[ℝ] E}
    {x : ℕ → E} {L : E} (h : RConvergesTo R x L) (hx : x ∈ R.domain := h.1) :
    R ⟨x, hx⟩ = L :=
  h.2

theorem RConvergesTo.unique [AddCommGroup E] [Module ℝ E] {R : (ℕ → E) →ₗ.[ℝ] E}
    {x : ℕ → E} {L₁ L₂ : E} (h₁ : RConvergesTo R x L₁) (h₂ : RConvergesTo R x L₂) :
    L₁ = L₂ :=
  h₁.2.symm.trans h₂.2

theorem RConvergesTo.add [AddCommGroup E] [Module ℝ E] {R : (ℕ → E) →ₗ.[ℝ] E}
    {x y : ℕ → E} {Lx Ly : E} (hx : RConvergesTo R x Lx) (hy : RConvergesTo R y Ly) :
    RConvergesTo R (x + y) (Lx + Ly) :=
  ⟨R.domain.add_mem hx.1 hy.1,
    (map_add R.toFun ⟨x, hx.1⟩ ⟨y, hy.1⟩).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩

theorem RConvergesTo.smul [AddCommGroup E] [Module ℝ E] {R : (ℕ → E) →ₗ.[ℝ] E}
    (c : ℝ) {x : ℕ → E} {L : E} (hx : RConvergesTo R x L) :
    RConvergesTo R (c • x) (c • L) :=
  ⟨R.domain.smul_mem c hx.1,
    (map_smul R.toFun c ⟨x, hx.1⟩).trans (congrArg (c • ·) hx.2)⟩

theorem RConvergesTo.neg [AddCommGroup E] [Module ℝ E] {R : (ℕ → E) →ₗ.[ℝ] E}
    {x : ℕ → E} {L : E} (hx : RConvergesTo R x L) :
    RConvergesTo R (-x) (-L) := by
  simpa using hx.smul (-1)

theorem RConvergesTo.sub [AddCommGroup E] [Module ℝ E] {R : (ℕ → E) →ₗ.[ℝ] E}
    {x y : ℕ → E} {Lx Ly : E} (hx : RConvergesTo R x Lx) (hy : RConvergesTo R y Ly) :
    RConvergesTo R (x - y) (Lx - Ly) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem rConvergesTo_zero [AddCommGroup E] [Module ℝ E] (R : (ℕ → E) →ₗ.[ℝ] E) :
    RConvergesTo R 0 0 :=
  ⟨R.domain.zero_mem, map_zero R.toFun⟩

/-- A linear summability method `R` is *tail invariant* if shifting any sequence in `R.domain` by
`n₀` indices remains in `R.domain` with the same `R`-limit. -/
def IsTailInvariant [AddCommGroup E] [Module ℝ E] (R : (ℕ → E) →ₗ.[ℝ] E) : Prop :=
  ∀ (x : ℕ → E) (hx : x ∈ R.domain) (n₀ : ℕ),
    ∃ hshift : (fun n ↦ x (n + n₀)) ∈ R.domain, R ⟨fun n ↦ x (n + n₀), hshift⟩ = R ⟨x, hx⟩

theorem isTailInvariant_def [AddCommGroup E] [Module ℝ E] (R : (ℕ → E) →ₗ.[ℝ] E) :
    IsTailInvariant R ↔
      ∀ (x : ℕ → E) (hx : x ∈ R.domain) (n₀ : ℕ),
        ∃ hshift : (fun n ↦ x (n + n₀)) ∈ R.domain,
          R ⟨fun n ↦ x (n + n₀), hshift⟩ = R ⟨x, hx⟩ := Iff.rfl

/-- A linear summability method `R` on a topological real vector space `E` is *regular* if every
convergent sequence `x → L` is `R`-convergent to `L`. -/
def IsRegularMethod [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (R : (ℕ → E) →ₗ.[ℝ] E) : Prop :=
  ∀ (x : ℕ → E) (L : E), Tendsto x atTop (𝓝 L) → RConvergesTo R x L

theorem isRegularMethod_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (R : (ℕ → E) →ₗ.[ℝ] E) :
    IsRegularMethod R ↔ ∀ (x : ℕ → E) (L : E), Tendsto x atTop (𝓝 L) → RConvergesTo R x L :=
  Iff.rfl

@[simp, grind =]
theorem isRegularMethod_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (R : (ℕ → E) →ₗ.[ℝ] E) :
    IsRegularMethod R ↔ ∀ (x : ℕ → E) (L : E), Tendsto x atTop (𝓝 L) → RConvergesTo R x L :=
  Iff.rfl

end LinearSummabilityMethod

section InducedWeakMethod

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Weak `ρ`-convergence on `X`: a sequence `x : ℕ → X` weakly `ρ`-converges to `x₀ : X` iff for
every continuous linear functional `f : StrongDual ℝ X`, `n ↦ f (x n)` `ρ`-converges to `f x₀`. -/
def InducedWeakConvergesTo (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) (x : ℕ → X) (x₀ : X) : Prop :=
  ∀ f : StrongDual ℝ X, RConvergesTo ρ (fun n ↦ f (x n)) (f x₀)

theorem inducedWeakConvergesTo_def (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) (x : ℕ → X) (x₀ : X) :
    InducedWeakConvergesTo ρ x x₀ ↔
      ∀ f : StrongDual ℝ X, RConvergesTo ρ (fun n ↦ f (x n)) (f x₀) := Iff.rfl

@[simp, grind =]
theorem inducedWeakConvergesTo_iff (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) (x : ℕ → X) (x₀ : X) :
    InducedWeakConvergesTo ρ x x₀ ↔
      ∀ f : StrongDual ℝ X, RConvergesTo ρ (fun n ↦ f (x n)) (f x₀) := Iff.rfl

theorem InducedWeakConvergesTo.unique {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} {x : ℕ → X} {x₀ x₁ : X}
    (h₀ : InducedWeakConvergesTo ρ x x₀) (h₁ : InducedWeakConvergesTo ρ x x₁) : x₀ = x₁ := by
  by_contra hne
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ (x₀ - x₁) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have heq : f x₀ = f x₁ := (h₀ f).unique (h₁ f)
  have hnorm : ‖x₀ - x₁‖ = 0 := by simpa [map_sub, heq] using hf.symm
  exact sub_ne_zero.mpr hne (norm_eq_zero.mp hnorm)

theorem InducedWeakConvergesTo.zero (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) :
    InducedWeakConvergesTo (X := X) ρ 0 0 := fun _ ↦ by
  simp only [Pi.zero_apply, map_zero]
  exact rConvergesTo_zero ρ

theorem InducedWeakConvergesTo.add {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} {x y : ℕ → X} {x₀ y₀ : X}
    (hx : InducedWeakConvergesTo ρ x x₀) (hy : InducedWeakConvergesTo ρ y y₀) :
    InducedWeakConvergesTo ρ (x + y) (x₀ + y₀) := fun f ↦ by
  simp only [Pi.add_apply, map_add]
  exact (hx f).add (hy f)

theorem InducedWeakConvergesTo.smul {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} (c : ℝ) {x : ℕ → X} {x₀ : X}
    (hx : InducedWeakConvergesTo ρ x x₀) :
    InducedWeakConvergesTo ρ (c • x) (c • x₀) := fun f ↦ by
  simp only [Pi.smul_apply, map_smul]
  exact (hx f).smul c

end InducedWeakMethod

/-- The weak linear summability method `(ℕ → X) →ₗ.[ℝ] X` on `X` induced by a real linear
summability method `ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ` via continuous linear functionals `f ∈ X*`. -/
noncomputable def inducedWeakMethod (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] : (ℕ → X) →ₗ.[ℝ] X where
  domain :=
    { carrier := {x : ℕ → X | ∃ x₀ : X, InducedWeakConvergesTo ρ x x₀}
      zero_mem' := ⟨0, InducedWeakConvergesTo.zero ρ⟩
      add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, hx.add hy⟩
      smul_mem' := fun c _ ⟨_, hx⟩ ↦ ⟨_, hx.smul c⟩ }
  toFun :=
    { toFun := fun x ↦ Classical.choose x.2
      map_add' := fun x y ↦
        (@Classical.choose_spec _ (fun x₀ ↦ InducedWeakConvergesTo ρ (x.1 + y.1) x₀)
          ⟨_, (Classical.choose_spec x.2).add (Classical.choose_spec y.2)⟩).unique
          ((Classical.choose_spec x.2).add (Classical.choose_spec y.2))
      map_smul' := fun c x ↦
        (@Classical.choose_spec _ (fun x₀ ↦ InducedWeakConvergesTo ρ (c • x.1) x₀)
          ⟨_, (Classical.choose_spec x.2).smul c⟩).unique
          ((Classical.choose_spec x.2).smul c) }

section InducedWeakMethodProps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[simp, grind =]
theorem rConvergesTo_inducedWeakMethod_iff (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) (x : ℕ → X) (x₀ : X) :
    RConvergesTo (inducedWeakMethod ρ X) x x₀ ↔ InducedWeakConvergesTo ρ x x₀ := by
  refine ⟨fun ⟨hx, heq⟩ ↦ ?_, fun h ↦ ⟨⟨x₀, h⟩, ?_⟩⟩
  · exact heq ▸ Classical.choose_spec hx
  · exact (Classical.choose_spec (⟨x₀, h⟩ : x ∈ (inducedWeakMethod ρ X).domain)).unique h

/-- If `ρ` is a regular linear summability method on `ℝ`, then its induced weak summability method
`inducedWeakMethod ρ X` on any real normed space `X` is regular. -/
theorem isRegularMethod_inducedWeakMethod {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} (hρ : IsRegularMethod ρ) :
    IsRegularMethod (inducedWeakMethod ρ X) := by
  intro x x₀ hx
  rw [rConvergesTo_inducedWeakMethod_iff]
  intro f
  exact hρ (fun n ↦ f (x n)) (f x₀) ((f.continuous.tendsto x₀).comp hx)

end InducedWeakMethodProps

section ConcreteMethods

variable {E : Type*}

/-- Ordinary norm convergence in a real normed space `E` packaged as a linear summability method. -/
noncomputable def ordinaryMethod (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℕ → E) →ₗ.[ℝ] E where
  domain :=
    { carrier := {x : ℕ → E | ∃ L : E, Tendsto x atTop (𝓝 L)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, hx.add hy⟩
      smul_mem' := fun c _ ⟨_, hx⟩ ↦ ⟨_, hx.const_smul c⟩ }
  toFun :=
    { toFun := fun x ↦ Classical.choose x.2
      map_add' := fun x y ↦
        tendsto_nhds_unique
          (Classical.choose_spec (show ∃ L, Tendsto (x.1 + y.1) atTop (𝓝 L) from
            ⟨_, (Classical.choose_spec x.2).add (Classical.choose_spec y.2)⟩))
          ((Classical.choose_spec x.2).add (Classical.choose_spec y.2))
      map_smul' := fun c x ↦
        tendsto_nhds_unique
          (Classical.choose_spec (show ∃ L, Tendsto (c • x.1) atTop (𝓝 L) from
            ⟨_, (Classical.choose_spec x.2).const_smul c⟩))
          ((Classical.choose_spec x.2).const_smul c) }

@[simp, grind =]
theorem rConvergesTo_ordinaryMethod_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) :
    RConvergesTo (ordinaryMethod E) x L ↔ Tendsto x atTop (𝓝 L) := by
  refine ⟨fun ⟨hx, heq⟩ ↦ heq ▸ Classical.choose_spec hx, fun h ↦ ⟨⟨L, h⟩, ?_⟩⟩
  exact tendsto_nhds_unique (Classical.choose_spec (⟨L, h⟩ : x ∈ (ordinaryMethod E).domain)) h

theorem isRegularMethod_ordinaryMethod [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsRegularMethod (ordinaryMethod E) := fun x L hx ↦
  (rConvergesTo_ordinaryMethod_iff x L).mpr hx

/-- Ideal convergence along a proper order ideal `I : Order.Ideal (Set ℕ)` packaged as a linear
summability method on a real normed space `E`. -/
noncomputable def idealMethod (I : Order.Ideal (Set ℕ)) (hI : I.IsProper)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (ℕ → E) →ₗ.[ℝ] E where
  domain :=
    { carrier := {x : ℕ → E | ∃ L : E, Tendsto x I.toFilter (𝓝 L)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, hx.add hy⟩
      smul_mem' := fun c _ ⟨_, hx⟩ ↦ ⟨_, hx.const_smul c⟩ }
  toFun :=
    { toFun := fun x ↦ Classical.choose x.2
      map_add' := fun x y ↦
        Order.Ideal.tendsto_toFilter_unique hI
          (Classical.choose_spec (show ∃ L, Tendsto (x.1 + y.1) I.toFilter (𝓝 L) from
            ⟨_, (Classical.choose_spec x.2).add (Classical.choose_spec y.2)⟩))
          ((Classical.choose_spec x.2).add (Classical.choose_spec y.2))
      map_smul' := fun c x ↦
        Order.Ideal.tendsto_toFilter_unique hI
          (Classical.choose_spec (show ∃ L, Tendsto (c • x.1) I.toFilter (𝓝 L) from
            ⟨_, (Classical.choose_spec x.2).const_smul c⟩))
          ((Classical.choose_spec x.2).const_smul c) }

@[simp, grind =]
theorem rConvergesTo_idealMethod_iff {I : Order.Ideal (Set ℕ)} (hI : I.IsProper)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) (L : E) :
    RConvergesTo (idealMethod I hI E) x L ↔ Tendsto x I.toFilter (𝓝 L) := by
  refine ⟨fun ⟨hx, heq⟩ ↦ heq ▸ Classical.choose_spec hx, fun h ↦ ⟨⟨L, h⟩, ?_⟩⟩
  exact Order.Ideal.tendsto_toFilter_unique hI
    (Classical.choose_spec (⟨L, h⟩ : x ∈ (idealMethod I hI E).domain)) h

theorem isRegularMethod_idealMethod {I : Order.Ideal (Set ℕ)} (hI : I.IsProper)
    (hId : I.IsDAdmissible) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsRegularMethod (idealMethod I hI E) := fun x L hx ↦
  (rConvergesTo_idealMethod_iff hI x L).mpr (hId.tendsto_toFilter_of_tendsto_atTop hx)

/-- Statistical convergence packaged as a linear summability method via
`Order.Ideal.statisticalIdeal`. -/
noncomputable def statisticalMethod (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℕ → E) →ₗ.[ℝ] E :=
  idealMethod Order.Ideal.statisticalIdeal Order.Ideal.instIsProperStatisticalIdeal E

@[simp, grind =]
theorem rConvergesTo_statisticalMethod_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) :
    RConvergesTo (statisticalMethod E) x L ↔ Filter.IsStatisticallyConvergentTo x L := by
  rw [statisticalMethod, rConvergesTo_idealMethod_iff, Order.Ideal.tendsto_toFilter_iff_dist,
    Filter.isStatisticallyConvergentTo_iff_mem_statisticalIdeal]

theorem isRegularMethod_statisticalMethod [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsRegularMethod (statisticalMethod E) := fun x L hx ↦
  (rConvergesTo_statisticalMethod_iff x L).mpr hx.isStatisticallyConvergentTo

/-- Uniform almost convergence packaged as a linear summability method on a real normed space
`E`. -/
noncomputable def almostMethod (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℕ → E) →ₗ.[ℝ] E where
  domain :=
    { carrier := {x : ℕ → E | ∃ L : E, SequenceSpace.IsAlmostConvergentTo x L}
      zero_mem' := ⟨0, SequenceSpace.isAlmostConvergentTo_const 0⟩
      add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, hx.add hy⟩
      smul_mem' := fun c _ ⟨_, hx⟩ ↦ ⟨_, hx.smul c⟩ }
  toFun :=
    { toFun := fun x ↦ Classical.choose x.2
      map_add' := fun x y ↦
        (Classical.choose_spec (show ∃ L, SequenceSpace.IsAlmostConvergentTo (x.1 + y.1) L from
          ⟨_, (Classical.choose_spec x.2).add (Classical.choose_spec y.2)⟩)).unique
          ((Classical.choose_spec x.2).add (Classical.choose_spec y.2))
      map_smul' := fun c x ↦
        (Classical.choose_spec (show ∃ L, SequenceSpace.IsAlmostConvergentTo (c • x.1) L from
          ⟨_, (Classical.choose_spec x.2).smul c⟩)).unique
          ((Classical.choose_spec x.2).smul c) }

@[simp, grind =]
theorem rConvergesTo_almostMethod_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) :
    RConvergesTo (almostMethod E) x L ↔ SequenceSpace.IsAlmostConvergentTo x L := by
  refine ⟨fun ⟨hx, heq⟩ ↦ heq ▸ Classical.choose_spec hx, fun h ↦ ⟨⟨L, h⟩, ?_⟩⟩
  exact (Classical.choose_spec (⟨L, h⟩ : x ∈ (almostMethod E).domain)).unique h

theorem isRegularMethod_almostMethod [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsRegularMethod (almostMethod E) := fun x L hx ↦
  (rConvergesTo_almostMethod_iff x L).mpr (SequenceSpace.IsAlmostConvergentTo.of_tendsto hx)

theorem isTailInvariant_almostMethod [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTailInvariant (almostMethod E) := fun x hx n₀ ↦ by
  have hshift := SequenceSpace.isAlmostConvergentTo_shift (Classical.choose_spec hx) n₀
  have hconv : RConvergesTo (almostMethod E) (fun n ↦ x (n + n₀))
      (Classical.choose hx) := by
    rw [rConvergesTo_almostMethod_iff]
    exact hshift
  exact ⟨hconv.mem_domain, hconv.apply_eq⟩

/-- Real infinite matrix regularity: for every convergent `s : ℕ → ℝ` tending to `L`, each row
series `∑' j, A i j * s j` converges (conditionally / unconditionally in `ℝ` — equivalently
`HasSum` by Silverman–Toeplitz) to `σ i` and `σ i → L`. -/
def IsRegularRealMatrix (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ (s : ℕ → ℝ) (L : ℝ), Tendsto s atTop (𝓝 L) →
    ∃ σ : ℕ → ℝ, (∀ i : ℕ, HasSum (fun j ↦ A i j * s j) (σ i)) ∧ Tendsto σ atTop (𝓝 L)

private noncomputable def realToComplexMatrix (A : ℕ → ℕ → ℝ) : ℕ → ℕ → ℂ :=
  fun i j ↦ (A i j : ℂ)

/-- Real Silverman–Toeplitz characterization via `PaperLib`'s complex
`Summability.isRegularSummabilityMatrix_iff`. -/
theorem isRegularRealMatrix_iff (A : ℕ → ℕ → ℝ) :
    IsRegularRealMatrix A ↔
      (∀ j : ℕ, Tendsto (fun i ↦ A i j) atTop (𝓝 0)) ∧
      (∃ M : ℝ, ∀ i : ℕ, Summable (fun j ↦ |A i j|) ∧ (∑' j, |A i j|) ≤ M) ∧
      Tendsto (fun i ↦ ∑' j, A i j) atTop (𝓝 1) := by
  have hc_iff :
      IsRegularRealMatrix A ↔ Summability.IsRegularSummabilityMatrix (realToComplexMatrix A) := by
    rw [IsRegularRealMatrix, Summability.isRegularSummabilityMatrix_def]
    constructor
    · intro hA s L hs
      have hre : Tendsto (fun j ↦ (s j).re) atTop (𝓝 L.re) :=
        Complex.continuous_re.continuousAt.tendsto.comp hs
      have him : Tendsto (fun j ↦ (s j).im) atTop (𝓝 L.im) :=
        Complex.continuous_im.continuousAt.tendsto.comp hs
      obtain ⟨σ₁, hσ₁_sum, hσ₁_lim⟩ := hA (fun j ↦ (s j).re) L.re hre
      obtain ⟨σ₂, hσ₂_sum, hσ₂_lim⟩ := hA (fun j ↦ (s j).im) L.im him
      refine ⟨fun i ↦ (σ₁ i : ℂ) + (σ₂ i : ℂ) * Complex.I, fun i ↦ ?_, ?_⟩
      · have h1' : HasSum (fun j ↦ ((A i j * (s j).re : ℝ) : ℂ)) (σ₁ i : ℂ) :=
          Complex.ofRealCLM.hasSum (hσ₁_sum i)
        have h2' : HasSum (fun j ↦ (((A i j * (s j).im : ℝ) : ℂ) * Complex.I))
            ((σ₂ i : ℂ) * Complex.I) :=
          (Complex.ofRealCLM.hasSum (hσ₂_sum i)).mul_right Complex.I
        refine (h1'.add h2').congr_fun fun j ↦ ?_
        dsimp [realToComplexMatrix]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← mul_add, Complex.re_add_im]
      · have h1 := (Complex.continuous_ofReal.tendsto _).comp hσ₁_lim
        have h2 := ((Complex.continuous_ofReal.tendsto _).comp hσ₂_lim).mul_const Complex.I
        simpa [Complex.re_add_im L] using h1.add h2
    · intro hC s L hs
      obtain ⟨σ, hσ_sum, hσ_lim⟩ := hC (fun j ↦ (s j : ℂ)) (L : ℂ)
        ((Complex.continuous_ofReal.tendsto _).comp hs)
      refine ⟨fun i ↦ (σ i).re, fun i ↦ ?_, ?_⟩
      · have hre := Complex.reCLM.hasSum (hσ_sum i)
        exact hre.congr_fun fun j ↦ by simp [realToComplexMatrix]
      · exact Complex.continuous_re.continuousAt.tendsto.comp hσ_lim
  rw [hc_iff, Summability.isRegularSummabilityMatrix_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact Complex.continuous_re.continuousAt.tendsto.comp h
    · exact (Complex.continuous_ofReal.tendsto 0).comp h
  · simp only [realToComplexMatrix, Complex.norm_real, Real.norm_eq_abs]
  · constructor
    · intro h
      have hre := Complex.continuous_re.continuousAt.tendsto.comp h
      refine hre.congr fun i ↦ ?_
      dsimp only [Function.comp_apply, realToComplexMatrix]
      rw [← Complex.reCLM_apply]
      by_cases hs : Summable (fun j ↦ (A i j : ℂ))
      · rw [Complex.reCLM.map_tsum hs]
        exact tsum_congr fun j ↦ by simp
      · have hns : ¬ Summable (fun j ↦ A i j) := fun hr ↦ hs (Complex.ofRealCLM.summable hr)
        simp [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns]
    · intro h
      have hc := (Complex.continuous_ofReal.tendsto _).comp h
      refine hc.congr fun i ↦ ?_
      dsimp only [Function.comp_apply, realToComplexMatrix]
      by_cases hs : Summable (fun j ↦ A i j)
      · rw [← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hs]
        rfl
      · have hns : ¬ Summable (fun j ↦ (A i j : ℂ)) := fun hc' ↦ by
          exact hs ((Complex.reCLM.summable hc').congr fun j ↦ by simp)
        simp [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns]

/-- `A`-summability on a real normed space `E` via norm-convergent row partial sums
`∑ j ∈ Finset.range N, A i j • x j → σ i` and `σ i → L`. -/
def IsMatrixConvergentTo [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → ℕ → ℝ) (x : ℕ → E) (L : E) : Prop :=
  ∃ σ : ℕ → E,
    (∀ i : ℕ, Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, A i j • x j) atTop (𝓝 (σ i))) ∧
    Tendsto σ atTop (𝓝 L)

theorem isMatrixConvergentTo_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → ℕ → ℝ) (x : ℕ → E) (L : E) :
    IsMatrixConvergentTo A x L ↔
      ∃ σ : ℕ → E,
        (∀ i : ℕ, Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, A i j • x j) atTop (𝓝 (σ i))) ∧
        Tendsto σ atTop (𝓝 L) := Iff.rfl

/-- Linear summability method induced by an infinite real matrix `A` on `E`. -/
noncomputable def matrixMethod (A : ℕ → ℕ → ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : (ℕ → E) →ₗ.[ℝ] E where
  domain :=
    { carrier := {x : ℕ → E | ∃ L : E, IsMatrixConvergentTo A x L}
      zero_mem' := ⟨0, fun _ ↦ 0, fun _ ↦ by simp, tendsto_const_nhds⟩
      add_mem' := fun ⟨_, σ₁, h₁, hl₁⟩ ⟨_, σ₂, h₂, hl₂⟩ ↦
        ⟨_, σ₁ + σ₂, fun i ↦ by
          simpa only [Pi.add_apply, smul_add, Finset.sum_add_distrib] using (h₁ i).add (h₂ i),
          hl₁.add hl₂⟩
      smul_mem' := fun c _ ⟨_, σ, h, hl⟩ ↦
        ⟨_, c • σ, fun i ↦ by
          simpa only [Pi.smul_apply, smul_comm (A i _), ← Finset.smul_sum] using (h i).const_smul c,
          hl.const_smul c⟩ }
  toFun :=
    { toFun := fun x ↦ Classical.choose x.2
      map_add' := fun x y ↦ by
        obtain ⟨σ₁, h₁, hl₁⟩ := Classical.choose_spec x.2
        obtain ⟨σ₂, h₂, hl₂⟩ := Classical.choose_spec y.2
        obtain ⟨σ, h, hl⟩ := Classical.choose_spec
          (show ∃ L, IsMatrixConvergentTo A (x.1 + y.1) L from
            ⟨_, σ₁ + σ₂, fun i ↦ by
              simpa only [Pi.add_apply, smul_add, Finset.sum_add_distrib] using
                (h₁ i).add (h₂ i),
              hl₁.add hl₂⟩)
        have hσ : σ = σ₁ + σ₂ := funext fun i ↦
          tendsto_nhds_unique (h i) (by
            simpa only [Pi.add_apply, smul_add, Finset.sum_add_distrib] using (h₁ i).add (h₂ i))
        rw [hσ] at hl
        exact tendsto_nhds_unique hl (hl₁.add hl₂)
      map_smul' := fun c x ↦ by
        obtain ⟨σ₁, h₁, hl₁⟩ := Classical.choose_spec x.2
        obtain ⟨σ, h, hl⟩ := Classical.choose_spec
          (show ∃ L, IsMatrixConvergentTo A (c • x.1) L from
            ⟨_, c • σ₁, fun i ↦ by
              simpa only [Pi.smul_apply, smul_comm (A i _), ← Finset.smul_sum] using
                (h₁ i).const_smul c,
              hl₁.const_smul c⟩)
        have hσ : σ = c • σ₁ := funext fun i ↦
          tendsto_nhds_unique (h i) (by
            simpa only [Pi.smul_apply, smul_comm (A i _), ← Finset.smul_sum] using
              (h₁ i).const_smul c)
        rw [hσ] at hl
        exact tendsto_nhds_unique hl (hl₁.const_smul c) }

@[simp, grind =]
theorem rConvergesTo_matrixMethod_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → ℕ → ℝ) (x : ℕ → E) (L : E) :
    RConvergesTo (matrixMethod A E) x L ↔ IsMatrixConvergentTo A x L := by
  refine ⟨fun ⟨hx, heq⟩ ↦ heq ▸ Classical.choose_spec hx, fun ⟨σ, hσ, hL⟩ ↦ ?_⟩
  refine ⟨⟨L, σ, hσ, hL⟩, ?_⟩
  obtain ⟨σ', hσ', hL'⟩ := Classical.choose_spec (⟨L, σ, hσ, hL⟩ : x ∈ (matrixMethod A E).domain)
  have hσ_eq : σ' = σ := funext fun i ↦ tendsto_nhds_unique (hσ' i) (hσ i)
  rw [hσ_eq] at hL'
  exact tendsto_nhds_unique hL' hL

theorem isRegularMethod_matrixMethod_real {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A) :
    IsRegularMethod (matrixMethod A ℝ) := fun x L hx ↦ by
  rw [rConvergesTo_matrixMethod_iff]
  obtain ⟨σ, hsum, hlim⟩ := hA x L hx
  exact ⟨σ, fun i ↦ (hsum i).tendsto_sum_nat.congr fun N ↦ by simp [smul_eq_mul], hlim⟩

private lemma summable_abs_row_of_isRegularMethod_matrix {A : ℕ → ℕ → ℝ}
    (hreg : IsRegularMethod (matrixMethod A ℝ)) (i : ℕ) :
    Summable (fun j : ℕ ↦ |A i j|) := by
  classical
  by_contra h_not_sum
  have h_unbdd : ∀ B : ℝ, ∃ n : ℕ, B ≤ ∑ j ∈ Finset.range n, |A i j| := by
    intro B
    by_contra! h_all
    exact h_not_sum (summable_of_sum_range_le (fun _ ↦ abs_nonneg _) fun n ↦ (h_all n).le)
  have h_step : ∀ (m k : ℕ),
      ∃ n : ℕ, m < n ∧ (k + 1 : ℝ) ≤ ∑ j ∈ Finset.Ico m n, |A i j| := by
    intro m k
    obtain ⟨n, hn⟩ := h_unbdd ((k + 1 : ℝ) + ∑ j ∈ Finset.range (m + 1), |A i j|)
    have hmn : m < n := by
      by_contra! hle
      have hsub : ∑ j ∈ Finset.range n, |A i j| ≤ ∑ j ∈ Finset.range (m + 1), |A i j| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ_of_le hle)) fun _ _ _ ↦ abs_nonneg _
      linarith
    refine ⟨n, hmn, ?_⟩
    have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ |A i j|) hmn.le
    have hsub : ∑ j ∈ Finset.range m, |A i j| ≤ ∑ j ∈ Finset.range (m + 1), |A i j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
        fun _ _ _ ↦ abs_nonneg _
    linarith
  let N : ℕ → ℕ := Nat.rec 0 fun k m ↦ Classical.choose (h_step m k)
  have hN_lt : ∀ k : ℕ, N k < N (k + 1) := fun k ↦ (Classical.choose_spec (h_step (N k) k)).1
  have hN_sum : ∀ k : ℕ, (k + 1 : ℝ) ≤ ∑ j ∈ Finset.Ico (N k) (N (k + 1)), |A i j| :=
    fun k ↦ (Classical.choose_spec (h_step (N k) k)).2
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ hN_lt
  have hex_k : ∀ j : ℕ, ∃ k : ℕ, j < N (k + 1) :=
    fun j ↦ ⟨j, lt_of_le_of_lt (hN_mono.id_le j) (hN_lt j)⟩
  let kf : ℕ → ℕ := fun j ↦ Nat.find (hex_k j)
  have hkf_lt : ∀ j : ℕ, j < N (kf j + 1) := fun j ↦ Nat.find_spec (hex_k j)
  have hkf_le : ∀ j : ℕ, N (kf j) ≤ j := by
    intro j
    by_contra! hlt
    cases hkj : kf j with
    | zero => simp [hkj, N] at hlt
    | succ k' =>
      rw [hkj] at hlt
      exact Nat.find_min (hex_k j) (show k' < kf j by rw [hkj]; exact Nat.lt_succ_self k') hlt
  have hkf_eq : ∀ (m j : ℕ), j ∈ Finset.Ico (N m) (N (m + 1)) → kf j = m := by
    intro m j hj
    rw [Finset.mem_Ico] at hj
    have h1 : kf j < m + 1 := hN_mono.lt_iff_lt.mp (lt_of_le_of_lt (hkf_le j) hj.2)
    have h2 : m < kf j + 1 := hN_mono.lt_iff_lt.mp (lt_of_le_of_lt hj.1 (hkf_lt j))
    omega
  let sgn : ℝ → ℝ := fun r ↦ if 0 ≤ r then 1 else -1
  have hsgn_abs : ∀ r : ℝ, |sgn r| = 1 := fun r ↦ by dsimp [sgn]; split_ifs <;> simp
  have hsgn_mul : ∀ r : ℝ, r * sgn r = |r| := fun r ↦ by
    dsimp [sgn]
    split_ifs with hr
    · rw [mul_one, abs_of_nonneg hr]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hr)]
  let s : ℕ → ℝ := fun j ↦ ((kf j + 1 : ℝ)⁻¹) * sgn (A i j)
  have hs_tendsto : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨N K, fun j hj ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, hsgn_abs, mul_one]
    have hK_le : K ≤ kf j :=
      Nat.lt_succ_iff.mp (hN_mono.lt_iff_lt.mp (lt_of_le_of_lt hj (hkf_lt j)))
    have hpos : (0 : ℝ) < kf j + 1 := by positivity
    rw [abs_of_pos (inv_pos.mpr hpos), inv_eq_one_div, div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at hK
    have hK_cast : (K : ℝ) ≤ kf j := Nat.cast_le.mpr hK_le
    nlinarith
  have hconv := (rConvergesTo_matrixMethod_iff A s 0).mp (hreg s 0 hs_tendsto)
  obtain ⟨σ, hσ_part, -⟩ := hconv
  obtain ⟨M_idx, hM_idx⟩ := Metric.tendsto_atTop.mp (hσ_part i) (1 / 2) (by norm_num)
  have hNm1 : M_idx ≤ N M_idx := hN_mono.id_le M_idx
  have hNm2 : M_idx ≤ N (M_idx + 1) := hNm1.trans (hN_lt M_idx).le
  have hdiff_lt : |(∑ j ∈ Finset.range (N (M_idx + 1)), A i j * s j) -
      (∑ j ∈ Finset.range (N M_idx), A i j * s j)| < 1 := by
    have h1 := hM_idx (N (M_idx + 1)) hNm2
    have h2 := hM_idx (N M_idx) hNm1
    simp only [smul_eq_mul, Real.dist_eq] at h1 h2
    have htr := abs_sub_le (∑ j ∈ Finset.range (N (M_idx + 1)), A i j * s j)
      (σ i) (∑ j ∈ Finset.range (N M_idx), A i j * s j)
    rw [abs_sub_comm (σ i)] at htr
    linarith
  have hdiff_eq : (∑ j ∈ Finset.range (N (M_idx + 1)), A i j * s j) -
      (∑ j ∈ Finset.range (N M_idx), A i j * s j) =
      ∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), A i j * s j := by
    linear_combination -(Finset.sum_range_add_sum_Ico (fun j ↦ A i j * s j) (hN_lt M_idx).le)
  have hblock : ∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), A i j * s j =
      ((M_idx + 1 : ℝ)⁻¹) * ∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), |A i j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : kf j = M_idx := hkf_eq M_idx j hj
    dsimp [s]
    rw [hkj, ← mul_assoc, mul_comm (A i j), mul_assoc, hsgn_mul]
  rw [hdiff_eq, hblock] at hdiff_lt
  have hpos : (0 : ℝ) < M_idx + 1 := by positivity
  have hnonneg : 0 ≤ ((M_idx + 1 : ℝ)⁻¹) * ∑ j ∈ Finset.Ico (N M_idx) (N (M_idx + 1)), |A i j| :=
    mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [abs_of_nonneg hnonneg, inv_mul_eq_div, div_lt_iff₀ hpos, one_mul] at hdiff_lt
  linarith [hN_sum M_idx]

/-- Equivalence between unconditional-row regularity `IsRegularRealMatrix A` and regularity of the
ordered-partial-sum summability method `matrixMethod A ℝ`. -/
theorem isRegularRealMatrix_iff_isRegularMethod (A : ℕ → ℕ → ℝ) :
    IsRegularRealMatrix A ↔ IsRegularMethod (matrixMethod A ℝ) := by
  refine ⟨isRegularMethod_matrixMethod_real, fun hreg s L hs ↦ ?_⟩
  have hrow_abs : ∀ i : ℕ, Summable (fun j : ℕ ↦ |A i j|) :=
    summable_abs_row_of_isRegularMethod_matrix hreg
  have hs_bdd : ∃ B : ℝ, ∀ j : ℕ, |s j| ≤ B := by
    obtain ⟨B, hB⟩ := hs.norm.bddAbove_range
    exact ⟨B, fun j ↦ by simpa only [Real.norm_eq_abs] using hB ⟨j, rfl⟩⟩
  obtain ⟨B, hB⟩ := hs_bdd
  obtain ⟨σ, hσ_part, hσ_lim⟩ := (rConvergesTo_matrixMethod_iff A s L).mp (hreg s L hs)
  refine ⟨σ, fun i ↦ ?_, hσ_lim⟩
  have hsum_row : Summable (fun j : ℕ ↦ A i j * s j) := by
    refine Summable.of_norm_bounded ((hrow_abs i).mul_right B) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
  have hpart' : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, A i j * s j) atTop (𝓝 (σ i)) := by
    simpa only [smul_eq_mul] using hσ_part i
  have heq : ∑' j : ℕ, A i j * s j = σ i :=
    tendsto_nhds_unique hsum_row.hasSum.tendsto_sum_nat hpart'
  exact heq ▸ hsum_row.hasSum

/-- Cesàro arithmetic mean at index `n : ℕ`: `((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), x k`. -/
noncomputable def cesaroMean [AddCommMonoid E] [Module ℝ E] (x : ℕ → E) (n : ℕ) : E :=
  ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), x k

theorem cesaroMean_def [AddCommMonoid E] [Module ℝ E] (x : ℕ → E) (n : ℕ) :
    cesaroMean x n = ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), x k := rfl

theorem cesaroMean_add [AddCommMonoid E] [Module ℝ E] (x y : ℕ → E) :
    cesaroMean (x + y) = cesaroMean x + cesaroMean y := by
  ext n; simp [cesaroMean, Finset.sum_add_distrib, smul_add]

theorem cesaroMean_smul [AddCommMonoid E] [Module ℝ E] (c : ℝ) (x : ℕ → E) :
    cesaroMean (c • x) = c • cesaroMean x := by
  ext n; simp [cesaroMean, ← Finset.smul_sum, smul_comm ((n + 1 : ℝ)⁻¹) c]

/-- Cesàro statistical convergence: `x` is Cesàro statistically convergent to `L` iff the sequence
`cesaroMean x` is statistically convergent to `L`. -/
def IsCesaroStatConvergentTo [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) : Prop :=
  Filter.IsStatisticallyConvergentTo (cesaroMean x) L

theorem isCesaroStatConvergentTo_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) :
    IsCesaroStatConvergentTo x L ↔ Filter.IsStatisticallyConvergentTo (cesaroMean x) L := Iff.rfl

/-- Cesàro statistical convergence packaged as a linear summability method. -/
noncomputable def cesaroStatMethod (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℕ → E) →ₗ.[ℝ] E where
  domain :=
    { carrier := {x : ℕ → E | ∃ L : E, IsCesaroStatConvergentTo x L}
      zero_mem' := ⟨0, by
        have h0 : cesaroMean (0 : ℕ → E) = fun _ ↦ (0 : E) :=
          funext fun n ↦ by simp [cesaroMean]
        rw [isCesaroStatConvergentTo_def, h0]
        exact Filter.isStatisticallyConvergentTo_const 0⟩
      add_mem' := fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦ by
        rw [isCesaroStatConvergentTo_def, ← rConvergesTo_statisticalMethod_iff] at h₁ h₂
        have hadd := (rConvergesTo_statisticalMethod_iff _ _).mp (h₁.add h₂)
        exact ⟨L₁ + L₂, by simpa only [isCesaroStatConvergentTo_def, cesaroMean_add] using hadd⟩
      smul_mem' := fun c _ ⟨L, h⟩ ↦ by
        rw [isCesaroStatConvergentTo_def, ← rConvergesTo_statisticalMethod_iff] at h
        have hsm := (rConvergesTo_statisticalMethod_iff _ _).mp (h.smul c)
        exact ⟨c • L, by simpa only [isCesaroStatConvergentTo_def, cesaroMean_smul] using hsm⟩ }
  toFun :=
    { toFun := fun x ↦ Classical.choose x.2
      map_add' := fun x y ↦ by
        have h₁ := Classical.choose_spec x.2
        have h₂ := Classical.choose_spec y.2
        have hadd' : IsCesaroStatConvergentTo (x.1 + y.1)
            (Classical.choose x.2 + Classical.choose y.2) := by
          rw [isCesaroStatConvergentTo_def, cesaroMean_add, ← rConvergesTo_statisticalMethod_iff]
          exact ((rConvergesTo_statisticalMethod_iff _ _).mpr h₁).add
            ((rConvergesTo_statisticalMethod_iff _ _).mpr h₂)
        exact (Classical.choose_spec (show ∃ L, IsCesaroStatConvergentTo (x.1 + y.1) L from
          ⟨_, hadd'⟩)).unique hadd'
      map_smul' := fun c x ↦ by
        have hx := Classical.choose_spec x.2
        have hsm' : IsCesaroStatConvergentTo (c • x.1) (c • Classical.choose x.2) := by
          rw [isCesaroStatConvergentTo_def, cesaroMean_smul, ← rConvergesTo_statisticalMethod_iff]
          exact ((rConvergesTo_statisticalMethod_iff _ _).mpr hx).smul c
        exact (Classical.choose_spec (show ∃ L, IsCesaroStatConvergentTo (c • x.1) L from
          ⟨_, hsm'⟩)).unique hsm' }

@[simp, grind =]
theorem rConvergesTo_cesaroStatMethod_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) :
    RConvergesTo (cesaroStatMethod E) x L ↔ IsCesaroStatConvergentTo x L := by
  refine ⟨fun ⟨hx, heq⟩ ↦ heq ▸ Classical.choose_spec hx, fun h ↦ ?_⟩
  have hx : ∃ L', IsCesaroStatConvergentTo x L' := ⟨L, h⟩
  exact ⟨hx, (Classical.choose_spec hx).unique h⟩

theorem isRegularMethod_cesaroStatMethod [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsRegularMethod (cesaroStatMethod E) := fun x L hx ↦ by
  rw [rConvergesTo_cesaroStatMethod_iff, IsCesaroStatConvergentTo]
  have hces : Tendsto (cesaroMean x) atTop (𝓝 L) := by
    have h := (SequenceSpace.IsAlmostConvergentTo.of_tendsto hx)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    simpa [cesaroMean, SequenceSpace.cesaroShiftAvg_def, dist_eq_norm] using hM m hm 0
  exact hces.isStatisticallyConvergentTo

end ConcreteMethods

end Papers.arxiv_2307_02237
