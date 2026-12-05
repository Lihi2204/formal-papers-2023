module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Rajabalizadeh, Danial Davarnia,
   "Solving a Class of Cut-Generating Linear Programs via Machine Learning", arXiv:2310.19920,
   https://arxiv.org/abs/2310.19920v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Data.EReal.Basic

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for CGLP Projection and Polar-Cone Classification

Core mathematical carriers, definitions, and immediate simplification lemmas for Sections 1 and 2
of Atefeh Rajabalizadeh and Danial Davarnia, *Solving a Class of Cut-Generating Linear Programs via
Machine Learning* (`arXiv:2310.19920`, INFORMS Journal on Computing, 2023).

## Main declarations

- **Section 1 (Polyhedral Projection & CGLP)**:
  `liftedPolyhedron`, `projBeta`, `projectionCone`, `cglpMaxVal`, `IsOptimalRay`.
- **Section 2 (Polyhedral Cone Support Function, Polar Classification & Faces)**:
  `constraintVec`, `cglpProperCone`, `supportVal`, `IsClassZero`, `IsClassOne`,
  `cglpIndicator`, `normVec`, `normComb`, `coneFace`, `IsNonRedundant`.

## Source correspondence

- `CGLP.tex` lines 240--256 (`\label{prop:projection}` setup)
- `CGLP.tex` lines 321--436 (`\label{sec:classification}` setup)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_19920

open Matrix

/-! ### Section 1: Polyhedral Projection and Cut-Generating Linear Programs -/

section ProjectionDefs

variable {r p q : Type*}

/-- Lifted polyhedral set `S = {(α, β) | A α + B β ≤ γ}` (`CGLP.tex:241`). -/
def liftedPolyhedron [Fintype p] [Fintype q]
    (A : Matrix r p ℝ) (B : Matrix r q ℝ) (γ : r → ℝ) : Set ((p → ℝ) × (q → ℝ)) :=
  {z | A *ᵥ z.1 + B *ᵥ z.2 ≤ γ}

lemma liftedPolyhedron_def [Fintype p] [Fintype q]
    (A : Matrix r p ℝ) (B : Matrix r q ℝ) (γ : r → ℝ) :
    liftedPolyhedron A B γ = {z | A *ᵥ z.1 + B *ᵥ z.2 ≤ γ} := by rfl

@[simp, grind =]
lemma mem_liftedPolyhedron_iff [Fintype p] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {z : (p → ℝ) × (q → ℝ)} :
    z ∈ liftedPolyhedron A B γ ↔ A *ᵥ z.1 + B *ᵥ z.2 ≤ γ := by rfl

/-- Projection `proj_β(S) = {β | ∃ α, (α, β) ∈ S}` onto the `β`-coordinates (`CGLP.tex:242`). -/
def projBeta (S : Set ((p → ℝ) × (q → ℝ))) : Set (q → ℝ) :=
  Prod.snd '' S

lemma projBeta_def (S : Set ((p → ℝ) × (q → ℝ))) : projBeta S = Prod.snd '' S := by rfl

@[simp, grind =]
lemma mem_projBeta_iff {S : Set ((p → ℝ) × (q → ℝ))} {β : q → ℝ} :
    β ∈ projBeta S ↔ ∃ α : p → ℝ, (α, β) ∈ S := by
  rw [projBeta_def]
  exact ⟨fun ⟨z, hz, hβ⟩ ↦ ⟨z.1, hβ ▸ hz⟩, fun ⟨α, hα⟩ ↦ ⟨(α, β), hα, rfl⟩⟩

/-- Projection cone `C = {x ≥ 0 | Aᵀ x = 0}` associated with eliminating `α` (`CGLP.tex:242`). -/
def projectionCone [Fintype r] (A : Matrix r p ℝ) : Set (r → ℝ) :=
  {x | 0 ≤ x ∧ Aᵀ *ᵥ x = 0}

lemma projectionCone_def [Fintype r] (A : Matrix r p ℝ) :
    projectionCone A = {x | 0 ≤ x ∧ Aᵀ *ᵥ x = 0} := by rfl

@[simp, grind =]
lemma mem_projectionCone_iff [Fintype r] {A : Matrix r p ℝ} {x : r → ℝ} :
    x ∈ projectionCone A ↔ 0 ≤ x ∧ Aᵀ *ᵥ x = 0 := by rfl

/-- The origin belongs to `projectionCone A`. -/
theorem zero_mem_projectionCone [Fintype r] (A : Matrix r p ℝ) :
    (0 : r → ℝ) ∈ projectionCone A := by
  rw [mem_projectionCone_iff]
  exact ⟨le_rfl, mulVec_zero _⟩

/-- `projectionCone A` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_projectionCone [Fintype r] {A : Matrix r p ℝ} {t : ℝ} (ht : 0 ≤ t)
    {x : r → ℝ} (hx : x ∈ projectionCone A) :
    t • x ∈ projectionCone A := by
  rw [mem_projectionCone_iff] at hx ⊢
  exact ⟨fun i ↦ mul_nonneg ht (hx.1 i), by rw [mulVec_smul, hx.2, smul_zero]⟩

/-- Extended-real optimal value `max {x ⬝ᵥ (B β̄ - γ) | x ∈ projectionCone A}` of the CGLP
associated with `liftedPolyhedron A B γ` at candidate point `βBar` (`CGLP.tex:243-249`). -/
noncomputable def cglpMaxVal [Fintype r] [Fintype q]
    (A : Matrix r p ℝ) (B : Matrix r q ℝ) (γ : r → ℝ) (βBar : q → ℝ) : EReal :=
  sSup ((fun x : r → ℝ ↦ ((x ⬝ᵥ (B *ᵥ βBar - γ) : ℝ) : EReal)) '' projectionCone A)

lemma cglpMaxVal_def [Fintype r] [Fintype q]
    (A : Matrix r p ℝ) (B : Matrix r q ℝ) (γ : r → ℝ) (βBar : q → ℝ) :
    cglpMaxVal A B γ βBar =
      sSup ((fun x : r → ℝ ↦ ((x ⬝ᵥ (B *ᵥ βBar - γ) : ℝ) : EReal)) '' projectionCone A) := by
  rfl

theorem le_cglpMaxVal [Fintype r] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ}
    {x : r → ℝ} (hx : x ∈ projectionCone A) :
    ((x ⬝ᵥ (B *ᵥ βBar - γ) : ℝ) : EReal) ≤ cglpMaxVal A B γ βBar := by
  rw [cglpMaxVal_def]
  exact le_sSup (Set.mem_image_of_mem _ hx)

theorem cglpMaxVal_le_iff [Fintype r] [Fintype q]
    {A : Matrix r p ℝ} {B : Matrix r q ℝ} {γ : r → ℝ} {βBar : q → ℝ} {z : EReal} :
    cglpMaxVal A B γ βBar ≤ z ↔
      ∀ x ∈ projectionCone A, ((x ⬝ᵥ (B *ᵥ βBar - γ) : ℝ) : EReal) ≤ z := by
  rw [cglpMaxVal_def, sSup_le_iff]
  exact ⟨fun h x hx ↦ h _ (Set.mem_image_of_mem _ hx), fun h _ ⟨x, hx, heq⟩ ↦ heq ▸ h x hx⟩

/-- `cglpMaxVal` is always nonnegative since `0 ∈ projectionCone A`. -/
theorem zero_le_cglpMaxVal [Fintype r] [Fintype q]
    (A : Matrix r p ℝ) (B : Matrix r q ℝ) (γ : r → ℝ) (βBar : q → ℝ) :
    (0 : EReal) ≤ cglpMaxVal A B γ βBar := by
  have h0 := le_cglpMaxVal (B := B) (γ := γ) (βBar := βBar) (zero_mem_projectionCone A)
  simpa using h0

/-- `xBar` is an optimal (unboundedness) ray of a homogeneous maximization problem
`max {x ⬝ᵥ c | x ∈ C}` over a cone `C` if `xBar ∈ C` and `0 < xBar ⬝ᵥ c` (`CGLP.tex:244, 658`). -/
def IsOptimalRay [Fintype r] (C : Set (r → ℝ)) (c : r → ℝ) (xBar : r → ℝ) : Prop :=
  xBar ∈ C ∧ 0 < xBar ⬝ᵥ c

lemma isOptimalRay_def [Fintype r] (C : Set (r → ℝ)) (c : r → ℝ) (xBar : r → ℝ) :
    IsOptimalRay C c xBar = (xBar ∈ C ∧ 0 < xBar ⬝ᵥ c) := by rfl

@[simp, grind =]
lemma isOptimalRay_iff [Fintype r] {C : Set (r → ℝ)} {c : r → ℝ} {xBar : r → ℝ} :
    IsOptimalRay C c xBar ↔ xBar ∈ C ∧ 0 < xBar ⬝ᵥ c := by rfl

end ProjectionDefs

/-! ### Section 2: Polyhedral Cone Support Function, Polar Cone, and Data Classes -/

section ClassificationDefs

/-- Indexed family of `m + n` constraint vectors of the general CGLP cone `C` in `ℝⁿ`: the first
`m` vectors are `a 0, ..., a (m - 1)`, and the last `n` vectors are the negative unit basis vectors
`-e⁰, ..., -eⁿ⁻¹` encoding `x ≥ 0` (`CGLP.tex:321`). -/
noncomputable def constraintVec {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin (m + n) → EuclideanSpace ℝ (Fin n) :=
  Fin.append a (fun j : Fin n ↦ -EuclideanSpace.single j (1 : ℝ))

lemma constraintVec_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    constraintVec a = Fin.append a (fun j : Fin n ↦ -EuclideanSpace.single j (1 : ℝ)) := by rfl

@[simp, grind =]
lemma constraintVec_castAdd {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    constraintVec a (Fin.castAdd n i) = a i := by
  simp [constraintVec]

@[simp, grind =]
lemma constraintVec_natAdd {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    constraintVec a (Fin.natAdd m j) = -EuclideanSpace.single j (1 : ℝ) := by
  simp [constraintVec]

lemma inner_constraintVec_natAdd {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (constraintVec a (Fin.natAdd m j)) x = -x.ofLp j := by
  rw [constraintVec_natAdd, inner_neg_left, EuclideanSpace.inner_single_left]
  simp

/-- General polyhedral CGLP cone `C = {x ∈ ℝⁿ | ∀ i ∈ I, ⟪aⁱ, x⟫ ≤ 0}` bundled as a `ProperCone`
in `EuclideanSpace ℝ (Fin n)` (`CGLP.tex:321`). -/
noncomputable def cglpProperCone {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ProperCone.fgSpan (constraintVec a)).polar

lemma cglpProperCone_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    cglpProperCone a = (ProperCone.fgSpan (constraintVec a)).polar := by rfl

@[simp, grind =]
lemma mem_cglpProperCone_iff {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cglpProperCone a ↔ ∀ i : Fin (m + n), inner ℝ (constraintVec a i) x ≤ 0 := by
  rw [cglpProperCone_def, ProperCone.mem_polar_iff]
  refine ⟨fun h i ↦ h _ (ProperCone.gen_mem_fgSpan (constraintVec a) i), fun h y hy ↦ ?_⟩
  obtain ⟨lam, hlam, rfl⟩ := ProperCone.mem_fgSpan_iff.mp hy
  rw [sum_inner]
  exact Finset.sum_nonpos fun i _ ↦ by
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (h i)

lemma mem_cglpProperCone_iff_split {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cglpProperCone a ↔
      (∀ i : Fin m, inner ℝ (a i) x ≤ 0) ∧ ∀ j : Fin n, 0 ≤ x.ofLp j := by
  rw [mem_cglpProperCone_iff, Fin.forall_fin_add]
  refine and_congr (forall_congr' fun i ↦ by rw [constraintVec_castAdd])
    (forall_congr' fun j ↦ ?_)
  rw [inner_constraintVec_natAdd, neg_nonpos]

/-- The polar cone `C°` of `cglpProperCone a` is the conic hull generated by `constraintVec a`
(`CGLP.tex:332-333, 389`). -/
@[simp]
theorem polar_cglpProperCone {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (cglpProperCone a).polar = ProperCone.fgSpan (constraintVec a) := by
  rw [cglpProperCone_def, ProperCone.polar_polar]

/-- Extended-real support function `z*(c) = max {⟪c, x⟫ | x ∈ C}` of a proper cone `C`
(`CGLP.tex:324`). -/
noncomputable def supportVal {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) : EReal :=
  sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ((inner ℝ c x : ℝ) : EReal)) '' (C : Set _))

lemma supportVal_def {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) :
    supportVal C c =
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ((inner ℝ c x : ℝ) : EReal)) '' (C : Set _)) := by
  rfl

theorem le_supportVal {n : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {c x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    ((inner ℝ c x : ℝ) : EReal) ≤ supportVal C c := by
  rw [supportVal_def]
  exact le_sSup (Set.mem_image_of_mem _ hx)

theorem supportVal_le_iff {n : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {z : EReal} :
    supportVal C c ≤ z ↔ ∀ x ∈ C, ((inner ℝ c x : ℝ) : EReal) ≤ z := by
  rw [supportVal_def, sSup_le_iff]
  exact ⟨fun h x hx ↦ h _ (Set.mem_image_of_mem _ hx), fun h _ ⟨x, hx, heq⟩ ↦ heq ▸ h x hx⟩

theorem zero_le_supportVal {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) :
    (0 : EReal) ≤ supportVal C c := by
  have h0 := le_supportVal (C := C) (c := c) C.zero_mem
  simpa using h0

/-- Objective vector `c ∈ ℝⁿ` belongs to *class-0* if `z*(c) = 0` (`CGLP.tex:327`). -/
def IsClassZero {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) : Prop :=
  supportVal (cglpProperCone a) c = 0

lemma isClassZero_def {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :
    IsClassZero a c = (supportVal (cglpProperCone a) c = 0) := by rfl

@[simp, grind =]
lemma isClassZero_iff {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    IsClassZero a c ↔ supportVal (cglpProperCone a) c = 0 := by rfl

/-- Objective vector `c ∈ ℝⁿ` belongs to *class-1* if `z*(c) = ∞` (`CGLP.tex:327`). -/
def IsClassOne {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) : Prop :=
  supportVal (cglpProperCone a) c = ⊤

lemma isClassOne_def {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :
    IsClassOne a c = (supportVal (cglpProperCone a) c = ⊤) := by rfl

@[simp, grind =]
lemma isClassOne_iff {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    IsClassOne a c ↔ supportVal (cglpProperCone a) c = ⊤ := by rfl

/-- Binary indicator function of the CGLP taking value `0` when `z*(c) = 0` and `1` when
`z*(c) = ∞` (`CGLP.tex:265, 325`). -/
noncomputable def cglpIndicator {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) : ℕ :=
  @ite ℕ (IsClassZero a c) (Classical.propDecidable _) 0 1

lemma cglpIndicator_def {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :
    cglpIndicator a c = @ite ℕ (IsClassZero a c) (Classical.propDecidable _) 0 1 := by rfl

lemma cglpIndicator_of_isClassZero {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} (h : IsClassZero a c) :
    cglpIndicator a c = 0 := by
  rw [cglpIndicator_def]; split_ifs; rfl

lemma cglpIndicator_of_not_isClassZero {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} (h : ¬ IsClassZero a c) :
    cglpIndicator a c = 1 := by
  rw [cglpIndicator_def]; split_ifs; rfl

lemma cglpIndicator_eq_zero_iff {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    cglpIndicator a c = 0 ↔ IsClassZero a c := by
  by_cases h : IsClassZero a c
  · exact ⟨fun _ ↦ h, fun _ ↦ cglpIndicator_of_isClassZero h⟩
  · refine ⟨fun h0 ↦ ?_, fun h' ↦ absurd h' h⟩
    rw [cglpIndicator_of_not_isClassZero h] at h0
    exact absurd h0 one_ne_zero

lemma cglpIndicator_eq_one_iff {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} :
    cglpIndicator a c = 1 ↔ ¬ IsClassZero a c := by
  by_cases h : IsClassZero a c
  · refine ⟨fun h1 _ ↦ ?_, fun hnot ↦ absurd h hnot⟩
    rw [cglpIndicator_of_isClassZero h] at h1
    exact zero_ne_one h1
  · exact ⟨fun _ ↦ h, fun _ ↦ cglpIndicator_of_not_isClassZero h⟩

/-- Euclidean unit normalization `v̄ = v / ‖v‖` for `v ≠ 0` and `0` for `v = 0` (`CGLP.tex:415`). -/
noncomputable def normVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖v‖⁻¹ • v

lemma normVec_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    normVec v = ‖v‖⁻¹ • v := by rfl

@[simp]
lemma normVec_zero {n : ℕ} : normVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [normVec_def]

lemma normVec_of_ne_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (_hv : v ≠ 0) :
    normVec v = ‖v‖⁻¹ • v := by
  rw [normVec_def]

lemma normVec_eq_inv_norm_smul {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    normVec v = ‖v‖⁻¹ • v := by
  rw [normVec_def]

lemma normVec_eq_ite {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    normVec v = @ite _ (v = 0) (Classical.propDecidable _) 0 (‖v‖⁻¹ • v) := by
  classical
  split_ifs with hv
  · subst hv; exact normVec_zero
  · exact normVec_def v

@[simp]
lemma norm_normVec_of_ne_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖normVec v‖ = 1 := by
  rw [normVec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma norm_normVec_le_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖normVec v‖ ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [norm_normVec_of_ne_zero hv]

/-- Normalized linear combination `d(w) = (∑ i, wᵢ aⁱ) / ‖∑ i, wᵢ aⁱ‖` for `w ≠ 0` and `0`
otherwise (`CGLP.tex:390`). -/
noncomputable def normComb {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (w : Fin (m + n) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  normVec (∑ i : Fin (m + n), w i • constraintVec a i)

lemma normComb_def {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (w : Fin (m + n) → ℝ) :
    normComb a w = normVec (∑ i : Fin (m + n), w i • constraintVec a i) := by rfl

@[simp]
lemma normComb_zero {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    normComb a 0 = 0 := by
  simp [normComb_def]

lemma normComb_eq_ite {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (w : Fin (m + n) → ℝ) :
    normComb a w = @ite _ (w = 0) (Classical.propDecidable _) 0
      (normVec (∑ i : Fin (m + n), w i • constraintVec a i)) := by
  classical
  split_ifs with hw
  · subst hw; exact normComb_zero a
  · exact normComb_def a w

lemma normComb_eq_inv_norm_smul_sum {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (w : Fin (m + n) → ℝ) :
    normComb a w =
      ‖∑ i : Fin (m + n), w i • constraintVec a i‖⁻¹ •
        ∑ i : Fin (m + n), w i • constraintVec a i := by
  rw [normComb_def, normVec_def]

/-- Active-constraint restriction `C^J = C ∩ {x ∈ ℝⁿ | ∀ j ∈ J, ⟪aʲ, x⟫ = 0}` (`CGLP.tex:434`). -/
def coneFace {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (J : Finset (Fin (m + n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ cglpProperCone a ∧ ∀ j ∈ J, inner ℝ (constraintVec a j) x = 0}

lemma coneFace_def {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (J : Finset (Fin (m + n))) :
    coneFace a J = {x | x ∈ cglpProperCone a ∧ ∀ j ∈ J, inner ℝ (constraintVec a j) x = 0} := by
  rfl

@[simp, grind =]
lemma mem_coneFace_iff {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {J : Finset (Fin (m + n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coneFace a J ↔ x ∈ cglpProperCone a ∧ ∀ j ∈ J, inner ℝ (constraintVec a j) x = 0 := by
  rfl

@[simp]
lemma coneFace_empty {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    coneFace a ∅ = (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x; simp

lemma zero_mem_coneFace {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (J : Finset (Fin (m + n))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ coneFace a J := by
  rw [mem_coneFace_iff]
  exact ⟨(cglpProperCone a).zero_mem, fun _ _ ↦ inner_zero_right _⟩

lemma coneFace_subset_cglpProperCone {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (J : Finset (Fin (m + n))) :
    coneFace a J ⊆ (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hx ↦ (mem_coneFace_iff.mp hx).1

lemma coneFace_anti {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {J K : Finset (Fin (m + n))} (hJK : J ⊆ K) :
    coneFace a K ⊆ coneFace a J := by
  intro x hx
  rw [mem_coneFace_iff] at hx ⊢
  exact ⟨hx.1, fun j hj ↦ hx.2 j (hJK hj)⟩

/-- Constraint index `jStar ∈ I` is *non-redundant* in `C` if removing `⟪aʲ*, x⟫ ≤ 0` strictly
enlarges the polyhedral cone `C` (`CGLP.tex:420, 554, 565`). -/
def IsNonRedundant {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (jStar : Fin (m + n)) : Prop :=
  {x : EuclideanSpace ℝ (Fin n) |
    ∀ i : Fin (m + n), i ≠ jStar → inner ℝ (constraintVec a i) x ≤ 0} ≠
    (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n)))

lemma isNonRedundant_def {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (jStar : Fin (m + n)) :
    IsNonRedundant a jStar =
      ({x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin (m + n), i ≠ jStar → inner ℝ (constraintVec a i) x ≤ 0} ≠
        (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n)))) := by rfl

theorem isNonRedundant_iff_exists {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {jStar : Fin (m + n)} :
    IsNonRedundant a jStar ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        (∀ i : Fin (m + n), i ≠ jStar → inner ℝ (constraintVec a i) x ≤ 0) ∧
        0 < inner ℝ (constraintVec a jStar) x := by
  rw [isNonRedundant_def]
  refine ⟨fun hne ↦ ?_, fun ⟨x, hle, hgt⟩ heq ↦ ?_⟩
  · by_contra! h
    apply hne
    ext x
    simp only [Set.mem_ofPred, SetLike.mem_coe, mem_cglpProperCone_iff]
    refine ⟨fun hx i ↦ ?_, fun hx i _ ↦ hx i⟩
    by_cases hi : i = jStar
    · subst hi; exact h x hx
    · exact hx i hi
  · have hxC : x ∈ (cglpProperCone a : Set _) := heq ▸ hle
    exact not_le_of_gt hgt (mem_cglpProperCone_iff.mp hxC jStar)

end ClassificationDefs

end Papers.arxiv_2310_19920
