module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Group-Frames for Banach
   Spaces", arXiv:2305.01499 (v1), https://arxiv.org/abs/2305.01499. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01499.MoyalFormula

/-!
# Finite Gabor-Schauder Frames: Adjoint Lattice, Janssen, Wexler-Raz, and Ron-Shen Duality

This module formalizes finite Gabor-Schauder systems and frames over arbitrary subgroups
(lattices) `Λ` of the time-frequency phase space `G × AddChar G ℂ` of a finite abelian group `G`,
the adjoint subgroup `Λ⁰`, commutation of time-frequency shifts with the Gabor-Schauder frame
operator, approximate Schauder frames and canonical dual Gabor-Schauder frames, the Fundamental
Identity of Gabor-Schauder Frames (Schauder-Janssen representation), the Schauder-Wexler-Raz
criterion, and partial Schauder Ron-Shen duality, proved under standard Lean axioms.

## Main declarations

* `FiniteGabor.IsGaborSchauderSystem`, `FiniteGabor.gaborFrameOp`,
  `FiniteGabor.IsGaborSchauderFrame`, `FiniteGabor.isGaborSchauderFrame_iff_isUnit`,
  `FiniteGabor.gaborFrameOp_top`, `FiniteGabor.isGaborSchauderFrame_top_of_apply_ne_zero`,
  `FiniteGabor.isGaborSchauderFrame_top_iff`:
  Gabor-Schauder systems, the Gabor-Schauder frame operator `S_{f, τ, Λ}`, Gabor-Schauder frames,
  and full-lattice characterizations.
* `FiniteGabor.adjointSubgroup`, `FiniteGabor.mem_adjointSubgroup_iff`,
  `FiniteGabor.mem_adjointSubgroup_iff_char_eq`:
  the adjoint subgroup `Λ⁰` of time-frequency shifts commuting with `Λ` and its character pairing
  characterization.
* `FiniteGabor.tfShiftCLM_comp_gaborFrameOp`, `FiniteGabor.tfShiftOp_gaborFrameOp_apply`:
  commutation of `π(μ)` (`μ ∈ Λ`) with `S_{f, τ, Λ}`.
* `FiniteGabor.asfFrameOp`, `FiniteGabor.IsApproximateSchauderFrame`, `FiniteGabor.IsDualASF`,
  `FiniteGabor.isDualASF_canonicalDual`, `FiniteGabor.canonicalDual_gaborSchauderFrame`,
  `FiniteGabor.exists_canonicalDual_gaborSchauderFrame`:
  finite approximate Schauder frames, canonical duals, and Gabor-Schauder structure of the
  canonical dual frame.
* `FiniteGabor.gaborFrameOp_eq_adjointSubgroup`, `FiniteGabor.janssen_representation`:
  the Fundamental Identity of Gabor-Schauder Frames (Schauder-Janssen representation).
* `FiniteGabor.schauder_wexler_raz`, `FiniteGabor.schauder_wexler_raz_ite`:
  the Schauder-Wexler-Raz duality criterion for reconstruction on `EuclideanSpace ℂ G`.
* `FiniteGabor.partial_ron_shen_duality`,
  `FiniteGabor.IsGaborSchauderFrame.linearIndependent_tfShiftOp`:
  partial Schauder Ron-Shen duality (linear independence along the adjoint lattice `Λ⁰`).
* `FiniteGabor.translationSubgroup`, `FiniteGabor.isGaborSchauderFrame_translationSubgroup_zmod2`:
  non-vacuity witness on a genuine proper nontrivial subgroup lattice of
  `ZMod 2 × AddChar (ZMod 2) ℂ`.

## Source correspondence

From `GROUP_BANACH.tex` (arXiv:2305.01499v1), Section 3
(`\label{SECTION3}`, lines 636--642, 682--687, and 701--836):
* Gabor-Schauder systems and frame operator (lines 636--642, 682--687, 705--708):
  `FiniteGabor.gaborSystem`, `FiniteGabor.IsGaborSchauderSystem`, `FiniteGabor.gaborFrameOp`,
  `FiniteGabor.IsGaborSchauderFrame`, `FiniteGabor.gaborFrameOp_top`,
  `FiniteGabor.isGaborSchauderFrame_top_of_apply_ne_zero`.
* Adjoint subgroup `Λ⁰` (lines 701--705):
  `FiniteGabor.adjointSubgroup`, `FiniteGabor.mem_adjointSubgroup_iff_char_eq`.
* Commutation with time-frequency shifts (`\label{GABORCOMMUTES}`, lines 710--724):
  `FiniteGabor.tfShiftCLM_comp_gaborFrameOp`.
* Approximate Schauder frames and canonical dual frame (`\label{CANONICALDUALGABOR}`,
  lines 725--748):
  `FiniteGabor.asfFrameOp`, `FiniteGabor.IsApproximateSchauderFrame`, `FiniteGabor.IsDualASF`,
  `FiniteGabor.isDualASF_canonicalDual`, `FiniteGabor.canonicalDual_gaborSchauderFrame`,
  `FiniteGabor.exists_canonicalDual_gaborSchauderFrame`.
* Fundamental Identity of Gabor-Schauder Frames (`\label{JANSSENTHEOREM}`, lines 750--791):
  `FiniteGabor.gaborFrameOp_eq_adjointSubgroup`, `FiniteGabor.janssen_representation`.
* Schauder-Wexler-Raz criterion (`\label{WEXLERRAZTHEOREM}`,
  lines 793--816):
  `FiniteGabor.schauder_wexler_raz`, `FiniteGabor.schauder_wexler_raz_ite`.
* Partial Schauder Ron-Shen duality (`\label{PARTIALRONSHEN}`, lines 818--835):
  `FiniteGabor.partial_ron_shen_duality`,
  `FiniteGabor.IsGaborSchauderFrame.linearIndependent_tfShiftOp`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2305_01499.FiniteGabor

section GaborSchauderSystem

private lemma nontrivial_euclideanSpace {G : Type*} [Nonempty G] :
    Nontrivial (EuclideanSpace ℂ G) := by
  classical
  obtain ⟨g₀⟩ := ‹Nonempty G›
  refine ⟨EuclideanSpace.single g₀ (1 : ℂ), 0, fun h ↦ ?_⟩
  have h0 : EuclideanSpace.single g₀ (1 : ℂ) g₀ = (0 : EuclideanSpace ℂ G) g₀ :=
    congrArg (fun v : EuclideanSpace ℂ G ↦ v g₀) h
  simp at h0

private lemma nontrivial_endCLM {G : Type*} [Nonempty G] :
    Nontrivial (EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) := by
  have _ := nontrivial_euclideanSpace (G := G)
  obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℂ G)
  refine ⟨ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G), 0, fun h ↦ hx ?_⟩
  simpa using congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x) h

private lemma addChar_mul_conj_self {G : Type*} [AddCommGroup G] [Finite G]
    (ξ : AddChar G ℂ) (g : G) : ξ g * star (ξ g) = 1 := by
  rw [Complex.star_def, ← AddChar.inv_apply_eq_conj]
  have hne : ξ g ≠ 0 := by
    intro h0
    have hn := AddChar.norm_apply ξ g
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact mul_inv_cancel₀ hne

private lemma addChar_conj_mul_self {G : Type*} [AddCommGroup G] [Finite G]
    (ξ : AddChar G ℂ) (g : G) : star (ξ g) * ξ g = 1 := by
  rw [mul_comm, addChar_mul_conj_self]

private lemma addChar_apply_ne_zero {G : Type*} [AddCommGroup G] [Finite G]
    (ξ : AddChar G ℂ) (g : G) : ξ g ≠ 0 := by
  intro h0
  have h1 := addChar_mul_conj_self ξ g
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma tfShiftCLM_ne_zero (lam : G × AddChar G ℂ) :
    tfShiftCLM lam ≠ (0 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) := by
  classical
  intro h0
  have hval : tfShiftCLM lam (EuclideanSpace.single (0 : G) (1 : ℂ)) lam.1 = 0 := by
    rw [h0]
    rfl
  rw [tfShiftCLM_apply, tfShiftOp_single, zero_add, mul_one] at hval
  simp only [PiLp.single_apply, ↓reduceIte] at hval
  exact addChar_apply_ne_zero lam.2 lam.1 hval

private lemma tfShiftOp_symm_toCLM_apply (lam : G × AddChar G ℂ) (x : EuclideanSpace ℂ G) :
    (tfShiftOp lam).symm.toContinuousLinearMap x = (tfShiftOp lam).symm x := by
  rfl

private lemma tfShiftOp_zero_symm_apply (x : EuclideanSpace ℂ G) :
    (tfShiftOp (0 : G × AddChar G ℂ)).symm x = x := by
  rw [LinearIsometryEquiv.symm_apply_eq, tfShiftOp_zero]
  rfl

/-- The Gabor system `({f ∘ π(λ)⁻¹}_{λ ∈ Λ}, {π(λ) τ}_{λ ∈ Λ})` indexed by a subgroup
`Λ ≤ G × AddChar G ℂ`. -/
noncomputable def gaborSystem (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    (Λ → StrongDual ℂ (EuclideanSpace ℂ G)) × (Λ → EuclideanSpace ℂ G) :=
  (fun lam ↦ f.comp (tfShiftOp lam.1).symm.toContinuousLinearMap, fun lam ↦ tfShiftOp lam.1 τ)

/-- Definitional equation for `gaborSystem`. -/
lemma gaborSystem_def (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    gaborSystem Λ f τ =
      (fun lam ↦ f.comp (tfShiftOp lam.1).symm.toContinuousLinearMap,
        fun lam ↦ tfShiftOp lam.1 τ) := by
  rfl

@[simp, grind =]
lemma gaborSystem_fst_apply (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) (lam : Λ)
    (x : EuclideanSpace ℂ G) :
    (gaborSystem Λ f τ).1 lam x = f ((tfShiftOp lam.1).symm x) := by
  rfl

@[simp, grind =]
lemma gaborSystem_snd_apply (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) (lam : Λ) :
    (gaborSystem Λ f τ).2 lam = tfShiftOp lam.1 τ := by
  rfl

/-- A `Λ`-indexed pair `(g, v)` of functionals and vectors on `EuclideanSpace ℂ G` is a
Gabor-Schauder system if it is of the form `gaborSystem Λ f τ` for nonzero `f` and `τ`. -/
def IsGaborSchauderSystem {Λ : AddSubgroup (G × AddChar G ℂ)}
    (g : Λ → StrongDual ℂ (EuclideanSpace ℂ G)) (v : Λ → EuclideanSpace ℂ G) : Prop :=
  ∃ (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G),
    f ≠ 0 ∧ τ ≠ 0 ∧ (g, v) = gaborSystem Λ f τ

/-- Definitional equation for `IsGaborSchauderSystem`. -/
lemma isGaborSchauderSystem_def {Λ : AddSubgroup (G × AddChar G ℂ)}
    (g : Λ → StrongDual ℂ (EuclideanSpace ℂ G)) (v : Λ → EuclideanSpace ℂ G) :
    IsGaborSchauderSystem g v =
      ∃ (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G),
        f ≠ 0 ∧ τ ≠ 0 ∧ (g, v) = gaborSystem Λ f τ := by
  rfl

@[simp, grind =]
lemma isGaborSchauderSystem_gaborSystem_iff (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    IsGaborSchauderSystem (gaborSystem Λ f τ).1 (gaborSystem Λ f τ).2 ↔ f ≠ 0 ∧ τ ≠ 0 := by
  refine ⟨fun ⟨f', τ', hf', hτ', heq⟩ ↦ ?_, fun ⟨hf, hτ⟩ ↦ ⟨f, τ, hf, hτ, rfl⟩⟩
  have h1 := congrArg (fun p : (Λ → StrongDual ℂ (EuclideanSpace ℂ G)) × _ ↦
    p.1 ⟨0, Λ.zero_mem⟩) heq
  have h2 := congrArg (fun p : _ × (Λ → EuclideanSpace ℂ G) ↦ p.2 ⟨0, Λ.zero_mem⟩) heq
  have hf_eq : f = f' := by
    ext x
    have hx := congrArg (fun ψ : StrongDual ℂ (EuclideanSpace ℂ G) ↦ ψ x) h1
    dsimp at hx
    rw [gaborSystem_fst_apply, gaborSystem_fst_apply] at hx
    change f ((tfShiftOp 0).symm x) = f' ((tfShiftOp 0).symm x) at hx
    rwa [tfShiftOp_zero_symm_apply] at hx
  have hτ_eq : τ = τ' := by
    simpa [gaborSystem_snd_apply] using h2
  exact ⟨hf_eq ▸ hf', hτ_eq ▸ hτ'⟩

/-- The Gabor-Schauder frame operator `S_{f, τ, Λ}` on `EuclideanSpace ℂ G`, sending `x` to
`∑_{λ ∈ Λ} f(π(λ)⁻¹ x) • π(λ) τ`. -/
noncomputable def gaborFrameOp (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  ∑' lam : Λ,
    (f.comp (tfShiftOp lam.1).symm.toContinuousLinearMap).smulRight (tfShiftOp lam.1 τ)

/-- Definitional equation for `gaborFrameOp`. -/
lemma gaborFrameOp_def (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    gaborFrameOp Λ f τ = ∑' lam : Λ,
      (f.comp (tfShiftOp lam.1).symm.toContinuousLinearMap).smulRight (tfShiftOp lam.1 τ) := by
  rfl

/-- Finite-sum representation of `gaborFrameOp` when a `Fintype` instance on `Λ` is in scope. -/
lemma gaborFrameOp_eq_sum (Λ : AddSubgroup (G × AddChar G ℂ)) [Fintype Λ]
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    gaborFrameOp Λ f τ = ∑ lam : Λ,
      (f.comp (tfShiftOp lam.1).symm.toContinuousLinearMap).smulRight (tfShiftOp lam.1 τ) := by
  rw [gaborFrameOp_def, tsum_fintype]

@[simp, grind =]
lemma gaborFrameOp_apply (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ x : EuclideanSpace ℂ G) :
    gaborFrameOp Λ f τ x = ∑' lam : Λ, f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ := by
  cases nonempty_fintype Λ
  rw [gaborFrameOp_eq_sum, tsum_fintype, sum_apply]
  rfl

/-- Evaluation of `gaborFrameOp` as an explicit `Finset.univ` sum over `[Fintype Λ]`. -/
lemma gaborFrameOp_apply_fintype (Λ : AddSubgroup (G × AddChar G ℂ)) [Fintype Λ]
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ x : EuclideanSpace ℂ G) :
    gaborFrameOp Λ f τ x = ∑ lam : Λ, f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ := by
  rw [gaborFrameOp_apply, tsum_fintype]

@[simp, grind =]
lemma gaborFrameOp_zero_left (Λ : AddSubgroup (G × AddChar G ℂ)) (τ : EuclideanSpace ℂ G) :
    gaborFrameOp Λ 0 τ = 0 := by
  ext1 x
  simp

@[simp, grind =]
lemma gaborFrameOp_zero_right (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) :
    gaborFrameOp Λ f 0 = 0 := by
  ext1 x
  simp

/-- A Gabor-Schauder system `({f ∘ π(λ)⁻¹}_{λ ∈ Λ}, {π(λ) τ}_{λ ∈ Λ})` is a Gabor-Schauder frame
for `EuclideanSpace ℂ G` if `f ≠ 0`, `τ ≠ 0`, and the Gabor-Schauder frame operator
`gaborFrameOp Λ f τ` is invertible. -/
def IsGaborSchauderFrame (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) : Prop :=
  f ≠ 0 ∧ τ ≠ 0 ∧ IsUnit (gaborFrameOp Λ f τ)

/-- Definitional equation for `IsGaborSchauderFrame`. -/
lemma isGaborSchauderFrame_def (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    IsGaborSchauderFrame Λ f τ = (f ≠ 0 ∧ τ ≠ 0 ∧ IsUnit (gaborFrameOp Λ f τ)) := by
  rfl

@[simp, grind =]
lemma isGaborSchauderFrame_iff (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    IsGaborSchauderFrame Λ f τ ↔ f ≠ 0 ∧ τ ≠ 0 ∧ IsUnit (gaborFrameOp Λ f τ) := by
  rfl

/-- Every Gabor-Schauder frame generates a Gabor-Schauder system. -/
lemma IsGaborSchauderFrame.isGaborSchauderSystem {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    IsGaborSchauderSystem (gaborSystem Λ f τ).1 (gaborSystem Λ f τ).2 :=
  (isGaborSchauderSystem_gaborSystem_iff Λ f τ).2 ⟨h.1, h.2.1⟩

/-- Because `EuclideanSpace ℂ G` is nontrivial, invertibility of `gaborFrameOp Λ f τ`
automatically forces `f ≠ 0` and `τ ≠ 0`. -/
theorem isGaborSchauderFrame_iff_isUnit (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    IsGaborSchauderFrame Λ f τ ↔ IsUnit (gaborFrameOp Λ f τ) := by
  have _ := nontrivial_endCLM (G := G)
  refine ⟨fun h ↦ h.2.2, fun hu ↦ ⟨?_, ?_, hu⟩⟩
  · rintro rfl
    rw [gaborFrameOp_zero_left] at hu
    exact not_isUnit_zero hu
  · rintro rfl
    rw [gaborFrameOp_zero_right] at hu
    exact not_isUnit_zero hu

/-- On the full lattice `⊤ : AddSubgroup (G × AddChar G ℂ)`, the Gabor-Schauder frame operator
coincides with `V_τ ∘L W_f`. -/
theorem gaborFrameOp_top (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    gaborFrameOp ⊤ f τ = gaborSynthesisOp τ ∘L gaborAnalysisOp f := by
  cases nonempty_fintype (⊤ : AddSubgroup (G × AddChar G ℂ))
  ext1 x
  rw [gaborFrameOp_apply_fintype, ContinuousLinearMap.comp_apply, gaborSynthesisOp_apply]
  refine Fintype.sum_equiv AddSubgroup.topEquiv.toEquiv _ _ fun lam ↦ ?_
  simp

/-- If `f τ ≠ 0`, then the full time-frequency lattice `⊤` generates a Gabor-Schauder frame. -/
theorem isGaborSchauderFrame_top_of_apply_ne_zero (f : StrongDual ℂ (EuclideanSpace ℂ G))
    (τ : EuclideanSpace ℂ G) (hfτ : f τ ≠ 0) :
    IsGaborSchauderFrame ⊤ f τ := by
  rw [isGaborSchauderFrame_iff_isUnit, gaborFrameOp_top]
  exact isUnit_gaborSynthesisOp_comp_gaborAnalysisOp f τ hfτ

/-- The full lattice `⊤` yields a Gabor-Schauder frame for `(f, τ)` if and only if `f τ ≠ 0`. -/
theorem isGaborSchauderFrame_top_iff (f : StrongDual ℂ (EuclideanSpace ℂ G))
    (τ : EuclideanSpace ℂ G) :
    IsGaborSchauderFrame ⊤ f τ ↔ f τ ≠ 0 := by
  refine ⟨fun h hf0 ↦ ?_, isGaborSchauderFrame_top_of_apply_ne_zero f τ⟩
  have _ := nontrivial_endCLM (G := G)
  have hu := h.2.2
  rw [gaborFrameOp_top, schauderMoyal, hf0, mul_zero, zero_smul] at hu
  exact not_isUnit_zero hu

end GaborSchauderSystem

section AdjointSubgroup

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma commute_tfShiftOp_symm_of_commute
    {T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G} {μ : G × AddChar G ℂ}
    (hcomm : T ∘L tfShiftCLM μ = tfShiftCLM μ ∘L T) :
    T ∘L (tfShiftOp μ).symm.toContinuousLinearMap =
      (tfShiftOp μ).symm.toContinuousLinearMap ∘L T := by
  calc
    T ∘L (tfShiftOp μ).symm.toContinuousLinearMap
      = ((tfShiftOp μ).symm.toContinuousLinearMap ∘L tfShiftCLM μ) ∘L
          (T ∘L (tfShiftOp μ).symm.toContinuousLinearMap) := by
            rw [tfShiftOp_symm_comp_tfShiftCLM, ContinuousLinearMap.id_comp]
    _ = (tfShiftOp μ).symm.toContinuousLinearMap ∘L (tfShiftCLM μ ∘L T) ∘L
          (tfShiftOp μ).symm.toContinuousLinearMap := by
            simp only [ContinuousLinearMap.comp_assoc]
    _ = (tfShiftOp μ).symm.toContinuousLinearMap ∘L (T ∘L tfShiftCLM μ) ∘L
          (tfShiftOp μ).symm.toContinuousLinearMap := by
            rw [← hcomm]
    _ = (tfShiftOp μ).symm.toContinuousLinearMap ∘L T ∘L
          (tfShiftCLM μ ∘L (tfShiftOp μ).symm.toContinuousLinearMap) := by
            simp only [ContinuousLinearMap.comp_assoc]
    _ = (tfShiftOp μ).symm.toContinuousLinearMap ∘L T := by
            rw [tfShiftCLM_comp_tfShiftOp_symm, ContinuousLinearMap.comp_id]

private lemma tfShiftOp_symm_comp_tfShiftCLM_sub (μ lam : G × AddChar G ℂ) :
    (tfShiftOp μ).symm.toContinuousLinearMap ∘L tfShiftCLM lam =
      (star (μ.2 μ.1) * star (lam.2 (-μ.1))) • tfShiftCLM (lam - μ) := by
  have hadd := tfShiftCLM_add (-μ) lam
  have hsub : -μ + lam = lam - μ := by abel
  rw [hsub] at hadd
  have hmul := congrArg (fun T ↦ star (lam.2 (-μ.1)) • T) hadd
  simp only [Prod.fst_neg, smul_smul, addChar_conj_mul_self, one_smul] at hmul
  rw [tfShiftCLM_symm μ, ContinuousLinearMap.smul_comp, ← hmul, smul_smul]

private lemma tfShiftOp_symm_comp_tfShiftCLM_eq_symm_sub (lam μ : G × AddChar G ℂ) :
    (tfShiftOp lam).symm.toContinuousLinearMap ∘L tfShiftCLM μ =
      (μ.2 μ.1 * lam.2 (-μ.1)) • (tfShiftOp (lam - μ)).symm.toContinuousLinearMap := by
  set c : ℂ := star (μ.2 μ.1) * star (lam.2 (-μ.1))
  set sc : ℂ := μ.2 μ.1 * lam.2 (-μ.1)
  have hsc : sc * c = 1 := by
    dsimp [c, sc]
    calc
      (μ.2 μ.1 * lam.2 (-μ.1)) * (star (μ.2 μ.1) * star (lam.2 (-μ.1)))
        = (μ.2 μ.1 * star (μ.2 μ.1)) * (lam.2 (-μ.1) * star (lam.2 (-μ.1))) := by ring
      _ = 1 := by rw [addChar_mul_conj_self, addChar_mul_conj_self, mul_one]
  set U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
    (tfShiftOp lam).symm.toContinuousLinearMap ∘L tfShiftCLM μ
  set V : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
    (tfShiftOp μ).symm.toContinuousLinearMap ∘L tfShiftCLM lam
  set W : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
    sc • (tfShiftOp (lam - μ)).symm.toContinuousLinearMap
  have hVU : V ∘L U = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
    dsimp [U, V]
    calc
      ((tfShiftOp μ).symm.toContinuousLinearMap ∘L tfShiftCLM lam) ∘L
          ((tfShiftOp lam).symm.toContinuousLinearMap ∘L tfShiftCLM μ)
        = (tfShiftOp μ).symm.toContinuousLinearMap ∘L
            (tfShiftCLM lam ∘L (tfShiftOp lam).symm.toContinuousLinearMap) ∘L tfShiftCLM μ := by
              simp only [ContinuousLinearMap.comp_assoc]
      _ = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
              rw [tfShiftCLM_comp_tfShiftOp_symm, ContinuousLinearMap.id_comp,
                tfShiftOp_symm_comp_tfShiftCLM]
  have hWV : W ∘L V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
    have hV : V = c • tfShiftCLM (lam - μ) := tfShiftOp_symm_comp_tfShiftCLM_sub μ lam
    ext1 x
    rw [hV]
    dsimp [W]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, tfShiftCLM_apply]
    change sc • c • (tfShiftOp (lam - μ)).symm (tfShiftOp (lam - μ) x) = x
    rw [LinearIsometryEquiv.symm_apply_apply, smul_smul, hsc, one_smul]
  calc
    U = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) ∘L U :=
      (ContinuousLinearMap.id_comp U).symm
    _ = (W ∘L V) ∘L U := by rw [hWV]
    _ = W ∘L (V ∘L U) := ContinuousLinearMap.comp_assoc W V U
    _ = W := by rw [hVU, ContinuousLinearMap.comp_id]

private lemma tfShiftCLM_comp_tfShiftOp_symm_eq_symm_sub (lam μ : G × AddChar G ℂ) :
    tfShiftCLM lam ∘L (tfShiftOp μ).symm.toContinuousLinearMap =
      (star (μ.2 μ.1) * star ((-μ.2) lam.1) * (μ - lam).2 (μ - lam).1) •
        (tfShiftOp (μ - lam)).symm.toContinuousLinearMap := by
  have hadd := tfShiftCLM_add lam (-μ)
  have hsub : lam + -μ = -(μ - lam) := by abel
  rw [hsub] at hadd
  have hmul := congrArg (fun T ↦ star ((-μ.2) lam.1) • T) hadd
  simp only [Prod.snd_neg, smul_smul, addChar_conj_mul_self, one_smul] at hmul
  have hsymm := tfShiftCLM_symm (μ - lam)
  have hsymm' := congrArg (fun T ↦ (μ - lam).2 (μ - lam).1 • T) hsymm
  rw [smul_smul, addChar_mul_conj_self, one_smul] at hsymm'
  rw [tfShiftCLM_symm μ, ContinuousLinearMap.comp_smul, ← hmul, ← hsymm', smul_smul, smul_smul,
    mul_assoc]

/-- The adjoint subgroup `Λ⁰ ≤ G × AddChar G ℂ` of a subgroup `Λ`, consisting of all
time-frequency points `μ` whose shift `π(μ)` commutes with `π(λ)` for every `λ ∈ Λ`. -/
def adjointSubgroup (Λ : AddSubgroup (G × AddChar G ℂ)) : AddSubgroup (G × AddChar G ℂ) where
  carrier := {μ | ∀ lam ∈ Λ, tfShiftCLM lam ∘L tfShiftCLM μ = tfShiftCLM μ ∘L tfShiftCLM lam}
  zero_mem' lam _ := by
    rw [tfShiftCLM_zero, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  add_mem' {μ₁ μ₂} h₁ h₂ lam hlam := by
    rw [tfShiftCLM_add μ₁ μ₂, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    congr 1
    calc
      tfShiftCLM lam ∘L (tfShiftCLM μ₁ ∘L tfShiftCLM μ₂)
        = (tfShiftCLM lam ∘L tfShiftCLM μ₁) ∘L tfShiftCLM μ₂ :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (tfShiftCLM μ₁ ∘L tfShiftCLM lam) ∘L tfShiftCLM μ₂ := by rw [h₁ lam hlam]
      _ = tfShiftCLM μ₁ ∘L (tfShiftCLM lam ∘L tfShiftCLM μ₂) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = tfShiftCLM μ₁ ∘L (tfShiftCLM μ₂ ∘L tfShiftCLM lam) := by rw [h₂ lam hlam]
      _ = (tfShiftCLM μ₁ ∘L tfShiftCLM μ₂) ∘L tfShiftCLM lam :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
  neg_mem' {μ} hμ lam hlam := by
    have hinv := commute_tfShiftOp_symm_of_commute (hμ lam hlam)
    have hneg : tfShiftCLM (-μ) = μ.2 μ.1 • (tfShiftOp μ).symm.toContinuousLinearMap := by
      have h := congrArg (fun T ↦ μ.2 μ.1 • T) (tfShiftCLM_symm μ)
      rw [smul_smul, addChar_mul_conj_self, one_smul] at h
      exact h.symm
    rw [hneg, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hinv]

@[simp, grind =]
lemma mem_adjointSubgroup_iff {Λ : AddSubgroup (G × AddChar G ℂ)} {μ : G × AddChar G ℂ} :
    μ ∈ adjointSubgroup Λ ↔
      ∀ lam ∈ Λ, tfShiftCLM lam ∘L tfShiftCLM μ = tfShiftCLM μ ∘L tfShiftCLM lam := by
  rfl

/-- Symplectic character characterization of the adjoint subgroup: `μ ∈ Λ⁰` if and only if
`λ.2 μ.1 = μ.2 λ.1` for every `λ ∈ Λ`. -/
theorem mem_adjointSubgroup_iff_char_eq {Λ : AddSubgroup (G × AddChar G ℂ)}
    {μ : G × AddChar G ℂ} :
    μ ∈ adjointSubgroup Λ ↔ ∀ lam ∈ Λ, lam.2 μ.1 = μ.2 lam.1 := by
  rw [mem_adjointSubgroup_iff]
  refine ⟨fun h lam hlam ↦ ?_, fun h lam hlam ↦ ?_⟩
  · have hcomm := h lam hlam
    rw [tfShiftCLM_comm lam μ] at hcomm
    have hne : tfShiftCLM μ ∘L tfShiftCLM lam ≠ 0 := by
      intro h0
      have hadd := tfShiftCLM_add μ lam
      rw [h0, smul_zero] at hadd
      exact tfShiftCLM_ne_zero (μ + lam) hadd
    have hscalar : star (μ.2 lam.1) * lam.2 μ.1 = 1 := by
      have hsub : (star (μ.2 lam.1) * lam.2 μ.1 - 1) • (tfShiftCLM μ ∘L tfShiftCLM lam) = 0 := by
        rw [sub_smul, one_smul, hcomm, sub_self]
      rcases smul_eq_zero.1 hsub with hc | hT
      · exact sub_eq_zero.1 hc
      · exact absurd hT hne
    calc
      lam.2 μ.1 = (μ.2 lam.1 * star (μ.2 lam.1)) * lam.2 μ.1 := by
        rw [addChar_mul_conj_self, one_mul]
      _ = μ.2 lam.1 * (star (μ.2 lam.1) * lam.2 μ.1) := by ring
      _ = μ.2 lam.1 := by rw [hscalar, mul_one]
  · rw [tfShiftCLM_comm lam μ, h lam hlam, addChar_conj_mul_self, one_smul]

end AdjointSubgroup

section GaborCommutes

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Every time-frequency shift `π(μ)` with `μ ∈ Λ` commutes with the Gabor-Schauder frame operator
`gaborFrameOp Λ f τ`. -/
theorem tfShiftCLM_comp_gaborFrameOp (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G)
    {μ : G × AddChar G ℂ} (hμ : μ ∈ Λ) :
    tfShiftCLM μ ∘L gaborFrameOp Λ f τ = gaborFrameOp Λ f τ ∘L tfShiftCLM μ := by
  cases nonempty_fintype Λ
  suffices hconj :
      (tfShiftOp μ).symm.toContinuousLinearMap ∘L gaborFrameOp Λ f τ ∘L tfShiftCLM μ =
        gaborFrameOp Λ f τ by
    calc
      tfShiftCLM μ ∘L gaborFrameOp Λ f τ
        = tfShiftCLM μ ∘L
            ((tfShiftOp μ).symm.toContinuousLinearMap ∘L gaborFrameOp Λ f τ ∘L tfShiftCLM μ) := by
              rw [hconj]
      _ = (tfShiftCLM μ ∘L (tfShiftOp μ).symm.toContinuousLinearMap) ∘L
            (gaborFrameOp Λ f τ ∘L tfShiftCLM μ) := by
              simp only [ContinuousLinearMap.comp_assoc]
      _ = gaborFrameOp Λ f τ ∘L tfShiftCLM μ := by
              rw [tfShiftCLM_comp_tfShiftOp_symm, ContinuousLinearMap.id_comp]
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, tfShiftOp_symm_toCLM_apply,
    gaborFrameOp_apply_fintype, map_sum, map_smul]
  have hterm : ∀ lam : Λ,
      f ((tfShiftOp lam.1).symm (tfShiftCLM μ x)) • (tfShiftOp μ).symm (tfShiftOp lam.1 τ) =
        f ((tfShiftOp (lam - ⟨μ, hμ⟩).1).symm x) • tfShiftOp (lam - ⟨μ, hμ⟩).1 τ := by
    intro lam
    have h1 := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
      (tfShiftOp_symm_comp_tfShiftCLM_eq_symm_sub lam.1 μ)
    have h2 := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T τ)
      (tfShiftOp_symm_comp_tfShiftCLM_sub μ lam.1)
    simp only [ContinuousLinearMap.comp_apply, tfShiftOp_symm_toCLM_apply,
      smul_apply, tfShiftCLM_apply] at h1 h2
    rw [tfShiftCLM_apply, h1, h2, map_smul, smul_eq_mul, smul_smul]
    have hunit :
        (μ.2 μ.1 * lam.1.2 (-μ.1) * f ((tfShiftOp (lam.1 - μ)).symm x)) *
          (star (μ.2 μ.1) * star (lam.1.2 (-μ.1))) =
        f ((tfShiftOp (lam.1 - μ)).symm x) := by
      calc
        (μ.2 μ.1 * lam.1.2 (-μ.1) * f ((tfShiftOp (lam.1 - μ)).symm x)) *
            (star (μ.2 μ.1) * star (lam.1.2 (-μ.1)))
          = (μ.2 μ.1 * star (μ.2 μ.1)) * (lam.1.2 (-μ.1) * star (lam.1.2 (-μ.1))) *
              f ((tfShiftOp (lam.1 - μ)).symm x) := by ring
        _ = f ((tfShiftOp (lam.1 - μ)).symm x) := by
              rw [addChar_mul_conj_self, addChar_mul_conj_self, mul_one, one_mul]
    rw [hunit]
    rfl
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.subRight (⟨μ, hμ⟩ : Λ)) _ _ fun _ ↦ rfl

/-- Pointwise form of `tfShiftCLM_comp_gaborFrameOp`: for `μ ∈ Λ` and `x`,
`π(μ) (S_{f, τ, Λ} x) = S_{f, τ, Λ} (π(μ) x)`. -/
theorem tfShiftOp_gaborFrameOp_apply (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ x : EuclideanSpace ℂ G)
    {μ : G × AddChar G ℂ} (hμ : μ ∈ Λ) :
    tfShiftOp μ (gaborFrameOp Λ f τ x) = gaborFrameOp Λ f τ (tfShiftOp μ x) := by
  simpa using congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
    (tfShiftCLM_comp_gaborFrameOp Λ f τ hμ)

end GaborCommutes

section ApproximateSchauderFrame

variable {G : Type*} [Fintype G]

/-- The frame operator `S_{f, τ} x = ∑ i, f_i(x) • τ_i` of a finite family of functionals and
vectors on `EuclideanSpace ℂ G`. -/
noncomputable def asfFrameOp {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G) :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  ∑ i : ι, (f i).smulRight (τ i)

/-- Definitional equation for `asfFrameOp`. -/
lemma asfFrameOp_def {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G) :
    asfFrameOp f τ = ∑ i : ι, (f i).smulRight (τ i) := by
  rfl

@[simp, grind =]
lemma asfFrameOp_apply {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G)
    (x : EuclideanSpace ℂ G) :
    asfFrameOp f τ x = ∑ i : ι, f i x • τ i := by
  simp [asfFrameOp]

/-- A finite pair `(f, τ)` is an approximate Schauder frame (ASF) for `EuclideanSpace ℂ G` if its
frame operator `asfFrameOp f τ` is invertible. -/
def IsApproximateSchauderFrame {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G) : Prop :=
  IsUnit (asfFrameOp f τ)

/-- Definitional equation for `IsApproximateSchauderFrame`. -/
lemma isApproximateSchauderFrame_def {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G) :
    IsApproximateSchauderFrame f τ = IsUnit (asfFrameOp f τ) := by
  rfl

@[simp, grind =]
lemma isApproximateSchauderFrame_iff {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G) :
    IsApproximateSchauderFrame f τ ↔ IsUnit (asfFrameOp f τ) := by
  rfl

/-- An approximate Schauder frame `(g, ω)` is a dual ASF for `(f, τ)` if every vector `x`
satisfies both `x = ∑ i, f_i(x) • ω_i` and `x = ∑ i, g_i(x) • τ_i`. -/
def IsDualASF {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G)
    (g : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (ω : ι → EuclideanSpace ℂ G) : Prop :=
  IsApproximateSchauderFrame g ω ∧
    (∀ x : EuclideanSpace ℂ G, x = ∑ i : ι, f i x • ω i) ∧
    (∀ x : EuclideanSpace ℂ G, x = ∑ i : ι, g i x • τ i)

/-- Definitional equation for `IsDualASF`. -/
lemma isDualASF_def {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G)
    (g : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (ω : ι → EuclideanSpace ℂ G) :
    IsDualASF f τ g ω = (IsApproximateSchauderFrame g ω ∧
      (∀ x : EuclideanSpace ℂ G, x = ∑ i : ι, f i x • ω i) ∧
      (∀ x : EuclideanSpace ℂ G, x = ∑ i : ι, g i x • τ i)) := by
  rfl

@[simp, grind =]
lemma isDualASF_iff {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (τ : ι → EuclideanSpace ℂ G)
    (g : ι → StrongDual ℂ (EuclideanSpace ℂ G)) (ω : ι → EuclideanSpace ℂ G) :
    IsDualASF f τ g ω ↔ IsApproximateSchauderFrame g ω ∧
      (∀ x : EuclideanSpace ℂ G, x = ∑ i : ι, f i x • ω i) ∧
      (∀ x : EuclideanSpace ℂ G, x = ∑ i : ι, g i x • τ i) := by
  rfl

/-- The inverse frame operator `S_{f, τ}⁻¹` of an approximate Schauder frame. -/
noncomputable def IsApproximateSchauderFrame.invFrameOp {ι : Type*} [Fintype ι]
    {f : ι → StrongDual ℂ (EuclideanSpace ℂ G)} {τ : ι → EuclideanSpace ℂ G}
    (h : IsApproximateSchauderFrame f τ) :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  ↑(IsUnit.unit ((isApproximateSchauderFrame_iff f τ).1 h))⁻¹

/-- Definitional equation for `IsApproximateSchauderFrame.invFrameOp`. -/
lemma IsApproximateSchauderFrame.invFrameOp_def {ι : Type*} [Fintype ι]
    {f : ι → StrongDual ℂ (EuclideanSpace ℂ G)} {τ : ι → EuclideanSpace ℂ G}
    (h : IsApproximateSchauderFrame f τ) :
    h.invFrameOp = ↑(IsUnit.unit ((isApproximateSchauderFrame_iff f τ).1 h))⁻¹ := by
  rfl

@[simp, grind =]
lemma IsApproximateSchauderFrame.comp_invFrameOp {ι : Type*} [Fintype ι]
    {f : ι → StrongDual ℂ (EuclideanSpace ℂ G)} {τ : ι → EuclideanSpace ℂ G}
    (h : IsApproximateSchauderFrame f τ) :
    asfFrameOp f τ ∘L h.invFrameOp = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def,
    IsApproximateSchauderFrame.invFrameOp_def h]
  exact (IsUnit.unit ((isApproximateSchauderFrame_iff f τ).1 h)).val_inv

@[simp, grind =]
lemma IsApproximateSchauderFrame.invFrameOp_comp {ι : Type*} [Fintype ι]
    {f : ι → StrongDual ℂ (EuclideanSpace ℂ G)} {τ : ι → EuclideanSpace ℂ G}
    (h : IsApproximateSchauderFrame f τ) :
    h.invFrameOp ∘L asfFrameOp f τ = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def,
    IsApproximateSchauderFrame.invFrameOp_def h]
  exact (IsUnit.unit ((isApproximateSchauderFrame_iff f τ).1 h)).inv_val

/-- The canonical dual `({f_i ∘ S_{f, τ}⁻¹}, {S_{f, τ}⁻¹ τ_i})` of an approximate Schauder frame
`(f, τ)` is always a dual approximate Schauder frame for `(f, τ)`. -/
theorem isDualASF_canonicalDual {ι : Type*} [Fintype ι]
    {f : ι → StrongDual ℂ (EuclideanSpace ℂ G)} {τ : ι → EuclideanSpace ℂ G}
    (h : IsApproximateSchauderFrame f τ) :
    IsDualASF f τ (fun i ↦ (f i).comp h.invFrameOp) (fun i ↦ h.invFrameOp (τ i)) := by
  have hop : asfFrameOp (fun i ↦ (f i).comp h.invFrameOp) (fun i ↦ h.invFrameOp (τ i)) =
      h.invFrameOp := by
    ext1 x
    rw [asfFrameOp_apply]
    simp only [ContinuousLinearMap.comp_apply, ← map_smul, ← map_sum, ← asfFrameOp_apply]
    have hx := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
      h.comp_invFrameOp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx
    rw [hx]
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [isApproximateSchauderFrame_iff, hop, IsApproximateSchauderFrame.invFrameOp_def h]
    exact Units.isUnit (IsUnit.unit ((isApproximateSchauderFrame_iff f τ).1 h))⁻¹
  · simp only [← map_smul, ← map_sum, ← asfFrameOp_apply]
    have hx := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
      h.invFrameOp_comp
    exact hx.symm
  · simp only [ContinuousLinearMap.comp_apply, ← asfFrameOp_apply]
    have hx := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
      h.comp_invFrameOp
    exact hx.symm

end ApproximateSchauderFrame

section CanonicalDualGabor

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The inverse frame operator `S_{f, τ, Λ}⁻¹` of a Gabor-Schauder frame. -/
noncomputable def IsGaborSchauderFrame.invFrameOp {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  ↑(IsUnit.unit ((isGaborSchauderFrame_iff Λ f τ).1 h).2.2)⁻¹

/-- Definitional equation for `IsGaborSchauderFrame.invFrameOp`. -/
lemma IsGaborSchauderFrame.invFrameOp_def {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    h.invFrameOp = ↑(IsUnit.unit ((isGaborSchauderFrame_iff Λ f τ).1 h).2.2)⁻¹ := by
  rfl

@[simp, grind =]
lemma IsGaborSchauderFrame.comp_invFrameOp {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    gaborFrameOp Λ f τ ∘L h.invFrameOp = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def,
    IsGaborSchauderFrame.invFrameOp_def h]
  exact (IsUnit.unit ((isGaborSchauderFrame_iff Λ f τ).1 h).2.2).val_inv

@[simp, grind =]
lemma IsGaborSchauderFrame.invFrameOp_comp {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    h.invFrameOp ∘L gaborFrameOp Λ f τ = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def,
    IsGaborSchauderFrame.invFrameOp_def h]
  exact (IsUnit.unit ((isGaborSchauderFrame_iff Λ f τ).1 h).2.2).inv_val

/-- The canonical dual window `ω := S_{f, τ, Λ}⁻¹ τ` of a Gabor-Schauder frame. -/
noncomputable def IsGaborSchauderFrame.canonicalDualWindow {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) : EuclideanSpace ℂ G :=
  h.invFrameOp τ

/-- Definitional equation for `IsGaborSchauderFrame.canonicalDualWindow`. -/
lemma IsGaborSchauderFrame.canonicalDualWindow_def {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    h.canonicalDualWindow = h.invFrameOp τ := by
  rfl

/-- The canonical dual functional `ϕ := f ∘ S_{f, τ, Λ}⁻¹` of a Gabor-Schauder frame. -/
noncomputable def IsGaborSchauderFrame.canonicalDualFunctional {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) : StrongDual ℂ (EuclideanSpace ℂ G) :=
  f.comp h.invFrameOp

/-- Definitional equation for `IsGaborSchauderFrame.canonicalDualFunctional`. -/
lemma IsGaborSchauderFrame.canonicalDualFunctional_def {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    h.canonicalDualFunctional = f.comp h.invFrameOp := by
  rfl

@[simp, grind =]
lemma IsGaborSchauderFrame.canonicalDualFunctional_apply {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) (x : EuclideanSpace ℂ G) :
    h.canonicalDualFunctional x = f (h.invFrameOp x) := by
  rfl

/-- The inverse Gabor-Schauder frame operator commutes with `π(λ)` for every `λ ∈ Λ`. -/
theorem IsGaborSchauderFrame.invFrameOp_comp_tfShiftCLM {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) {lam : G × AddChar G ℂ} (hlam : lam ∈ Λ) :
    h.invFrameOp ∘L tfShiftCLM lam = tfShiftCLM lam ∘L h.invFrameOp := by
  calc
    h.invFrameOp ∘L tfShiftCLM lam
      = h.invFrameOp ∘L tfShiftCLM lam ∘L (gaborFrameOp Λ f τ ∘L h.invFrameOp) := by
          rw [h.comp_invFrameOp, ContinuousLinearMap.comp_id]
    _ = h.invFrameOp ∘L (tfShiftCLM lam ∘L gaborFrameOp Λ f τ) ∘L h.invFrameOp := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = h.invFrameOp ∘L (gaborFrameOp Λ f τ ∘L tfShiftCLM lam) ∘L h.invFrameOp := by
          rw [tfShiftCLM_comp_gaborFrameOp Λ f τ hlam]
    _ = (h.invFrameOp ∘L gaborFrameOp Λ f τ) ∘L (tfShiftCLM lam ∘L h.invFrameOp) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = tfShiftCLM lam ∘L h.invFrameOp := by
          rw [h.invFrameOp_comp, ContinuousLinearMap.id_comp]

/-- Canonical dual synthesis vectors of a Gabor-Schauder frame are generated by time-frequency
shifts of `ω = S_{f, τ, Λ}⁻¹ τ`: `S_{f, τ, Λ}⁻¹ (π(λ) τ) = π(λ) ω` for `λ ∈ Λ`. -/
theorem IsGaborSchauderFrame.invFrameOp_tfShiftOp {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) {lam : G × AddChar G ℂ} (hlam : lam ∈ Λ) :
    h.invFrameOp (tfShiftOp lam τ) = tfShiftOp lam h.canonicalDualWindow := by
  simpa [IsGaborSchauderFrame.canonicalDualWindow_def h] using
    congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T τ)
      (h.invFrameOp_comp_tfShiftCLM hlam)

/-- Canonical dual analysis functionals of a Gabor-Schauder frame are generated by time-frequency
shifts of `ϕ = f ∘ S_{f, τ, Λ}⁻¹`: `f ∘ (π(λ)⁻¹ ∘ S_{f, τ, Λ}⁻¹) = ϕ ∘ π(λ)⁻¹` for `λ ∈ Λ`. -/
theorem IsGaborSchauderFrame.comp_tfShiftOp_symm_invFrameOp {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) {lam : G × AddChar G ℂ} (hlam : lam ∈ Λ) :
    f.comp ((tfShiftOp lam).symm.toContinuousLinearMap ∘L h.invFrameOp) =
      h.canonicalDualFunctional.comp (tfShiftOp lam).symm.toContinuousLinearMap := by
  have hcomm := commute_tfShiftOp_symm_of_commute (h.invFrameOp_comp_tfShiftCLM hlam)
  rw [← hcomm, IsGaborSchauderFrame.canonicalDualFunctional_def h,
    ContinuousLinearMap.comp_assoc]

/-- The Gabor-Schauder frame operator of the canonical dual pair `(ϕ, ω)` equals
`S_{f, τ, Λ}⁻¹`. -/
theorem IsGaborSchauderFrame.gaborFrameOp_canonicalDual {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    gaborFrameOp Λ h.canonicalDualFunctional h.canonicalDualWindow = h.invFrameOp := by
  cases nonempty_fintype Λ
  ext1 x
  rw [gaborFrameOp_apply_fintype]
  have hterm : ∀ lam : Λ,
      h.canonicalDualFunctional ((tfShiftOp lam.1).symm x) •
          tfShiftOp lam.1 h.canonicalDualWindow =
        h.invFrameOp (f ((tfShiftOp lam.1).symm (h.invFrameOp x)) • tfShiftOp lam.1 τ) := by
    intro lam
    have hfun := congrArg (fun ψ : StrongDual ℂ (EuclideanSpace ℂ G) ↦ ψ x)
      (h.comp_tfShiftOp_symm_invFrameOp lam.2).symm
    simp only [ContinuousLinearMap.comp_apply, tfShiftOp_symm_toCLM_apply] at hfun
    rw [hfun, ← h.invFrameOp_tfShiftOp lam.2, map_smul]
  simp_rw [hterm, ← map_sum, ← gaborFrameOp_apply_fintype]
  have hx := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
    h.comp_invFrameOp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx
  rw [hx]

/-- Canonical dual theorem for finite Gabor-Schauder frames: if `(f, τ)` generates a
Gabor-Schauder frame on `Λ`, then `(ϕ, ω) = (f ∘ S_{f, τ, Λ}⁻¹, S_{f, τ, Λ}⁻¹ τ)` generates the
canonical dual Gabor-Schauder frame on `Λ` and satisfies both dual reconstruction identities. -/
theorem canonicalDual_gaborSchauderFrame {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    IsGaborSchauderFrame Λ h.canonicalDualFunctional h.canonicalDualWindow ∧
      (∀ x : EuclideanSpace ℂ G,
        x = ∑' lam : Λ,
          h.canonicalDualFunctional ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ) ∧
      (∀ x : EuclideanSpace ℂ G,
        x = ∑' lam : Λ,
          f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 h.canonicalDualWindow) := by
  cases nonempty_fintype Λ
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [isGaborSchauderFrame_iff_isUnit, h.gaborFrameOp_canonicalDual,
      IsGaborSchauderFrame.invFrameOp_def h]
    exact Units.isUnit (IsUnit.unit ((isGaborSchauderFrame_iff Λ f τ).1 h).2.2)⁻¹
  · rw [tsum_fintype]
    have hterm : ∀ lam : Λ,
        h.canonicalDualFunctional ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ =
          f ((tfShiftOp lam.1).symm (h.invFrameOp x)) • tfShiftOp lam.1 τ := by
      intro lam
      have hfun := congrArg (fun ψ : StrongDual ℂ (EuclideanSpace ℂ G) ↦ ψ x)
        (h.comp_tfShiftOp_symm_invFrameOp lam.2).symm
      simp only [ContinuousLinearMap.comp_apply, tfShiftOp_symm_toCLM_apply] at hfun
      rw [hfun]
    simp_rw [hterm, ← gaborFrameOp_apply_fintype]
    have hx := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
      h.comp_invFrameOp
    exact hx.symm
  · rw [tsum_fintype]
    have hterm : ∀ lam : Λ,
        f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 h.canonicalDualWindow =
          h.invFrameOp (f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ) := by
      intro lam
      rw [← h.invFrameOp_tfShiftOp lam.2, map_smul]
    simp_rw [hterm, ← map_sum, ← gaborFrameOp_apply_fintype]
    have hx := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
      h.invFrameOp_comp
    exact hx.symm

/-- Existential form of the canonical dual Gabor-Schauder frame corollary: for every
Gabor-Schauder frame `(f, τ)` on `Λ`, there exist `ω` and `ϕ` forming a Gabor-Schauder frame on
`Λ` that reconstruct every vector `x` via both dual expansions. -/
theorem exists_canonicalDual_gaborSchauderFrame {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    ∃ (ω : EuclideanSpace ℂ G) (ϕ : StrongDual ℂ (EuclideanSpace ℂ G)),
      IsGaborSchauderFrame Λ ϕ ω ∧
        (∀ x : EuclideanSpace ℂ G,
          x = ∑' lam : Λ, ϕ ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ) ∧
        (∀ x : EuclideanSpace ℂ G,
          x = ∑' lam : Λ, f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 ω) :=
  ⟨h.canonicalDualWindow, h.canonicalDualFunctional, canonicalDual_gaborSchauderFrame h⟩

end CanonicalDualGabor

section JanssenIdentity

private lemma sum_single_Basis {G : Type*} [Fintype G] [DecidableEq G]
    (y : EuclideanSpace ℂ G) :
    y = ∑ g : G, y g • EuclideanSpace.single g (1 : ℂ) := by
  ext h
  simp [Pi.single_apply]

private lemma comp_sum_comp {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (A B : E →L[ℂ] E) (F : ι → E →L[ℂ] E) :
    A ∘L (∑ i ∈ s, F i) ∘L B = ∑ i ∈ s, (A ∘L F i ∘L B) := by
  ext1 x
  simp [sum_apply]

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma hsInner_tfShiftCLM_gaborFrameOp_of_notMem [DecidableEq G]
    (Λ : AddSubgroup (G × AddChar G ℂ)) (f : StrongDual ℂ (EuclideanSpace ℂ G))
    (τ : EuclideanSpace ℂ G) {μ : G × AddChar G ℂ} (hμ : μ ∉ adjointSubgroup Λ) :
    (((Fintype.card G : ℂ)⁻¹) * hsInner (tfShiftCLM μ) (gaborFrameOp Λ f τ)) = 0 := by
  set S := gaborFrameOp Λ f τ
  set c : (G × AddChar G ℂ) → ℂ := fun ν ↦ ((Fintype.card G : ℂ)⁻¹) * hsInner (tfShiftCLM ν) S
  change c μ = 0
  by_contra hc
  apply hμ
  rw [mem_adjointSubgroup_iff_char_eq]
  intro lam hlam
  have hexp := tfShiftCLM_expansion S
  have hcomm : (tfShiftOp lam).symm.toContinuousLinearMap ∘L S ∘L tfShiftCLM lam = S := by
    rw [← tfShiftCLM_comp_gaborFrameOp Λ f τ hlam,
      ← ContinuousLinearMap.comp_assoc, tfShiftOp_symm_comp_tfShiftCLM,
      ContinuousLinearMap.id_comp]
  have hlhs :
      (tfShiftOp lam).symm.toContinuousLinearMap ∘L S ∘L tfShiftCLM lam =
        ∑ ν : G × AddChar G ℂ, (c ν * (ν.2 lam.1 * star (lam.2 ν.1))) • tfShiftCLM ν := by
    conv_lhs => rw [hexp]
    rw [comp_sum_comp]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, tfShiftCLM_conj lam ν,
      smul_smul]
  have hdiff :
      ∑ ν : G × AddChar G ℂ, (c ν * (1 - ν.2 lam.1 * star (lam.2 ν.1))) • tfShiftCLM ν = 0 := by
    have heq :
        ∑ ν : G × AddChar G ℂ, c ν • tfShiftCLM ν =
          ∑ ν : G × AddChar G ℂ, (c ν * (ν.2 lam.1 * star (lam.2 ν.1))) • tfShiftCLM ν := by
      calc
        ∑ ν : G × AddChar G ℂ, c ν • tfShiftCLM ν = S := hexp.symm
        _ = (tfShiftOp lam).symm.toContinuousLinearMap ∘L S ∘L tfShiftCLM lam := hcomm.symm
        _ = ∑ ν : G × AddChar G ℂ, (c ν * (ν.2 lam.1 * star (lam.2 ν.1))) • tfShiftCLM ν := hlhs
    rw [← sub_eq_zero] at heq
    rw [← Finset.sum_sub_distrib] at heq
    refine (Finset.sum_congr rfl fun ν _ ↦ ?_).trans heq
    rw [mul_sub, mul_one, sub_smul]
  have hcoeff := Fintype.linearIndependent_iff.1 (linearIndependent_tfShiftCLM (G := G))
    (fun ν ↦ c ν * (1 - ν.2 lam.1 * star (lam.2 ν.1))) hdiff μ
  have hd : 1 - μ.2 lam.1 * star (lam.2 μ.1) = 0 :=
    (mul_eq_zero.1 hcoeff).resolve_left hc
  have hprod : μ.2 lam.1 * star (lam.2 μ.1) = 1 := (sub_eq_zero.1 hd).symm
  calc
    lam.2 μ.1 = 1 * lam.2 μ.1 := (one_mul _).symm
    _ = (μ.2 lam.1 * star (lam.2 μ.1)) * lam.2 μ.1 := by rw [hprod]
    _ = μ.2 lam.1 * (star (lam.2 μ.1) * lam.2 μ.1) := by ring
    _ = μ.2 lam.1 := by rw [addChar_conj_mul_self, mul_one]

private lemma hsInner_tfShiftCLM_gaborFrameOp_of_mem [DecidableEq G]
    (Λ : AddSubgroup (G × AddChar G ℂ)) (f : StrongDual ℂ (EuclideanSpace ℂ G))
    (τ : EuclideanSpace ℂ G) {μ : G × AddChar G ℂ} (hμ : μ ∈ adjointSubgroup Λ) :
    hsInner (tfShiftCLM μ) (gaborFrameOp Λ f τ) =
      (Nat.card Λ : ℂ) * f ((tfShiftOp μ).symm τ) := by
  cases nonempty_fintype Λ
  rw [hsInner_def]
  have hstep1 : ∀ g : G,
      ⟪tfShiftCLM μ (EuclideanSpace.single g (1 : ℂ)),
        gaborFrameOp Λ f τ (EuclideanSpace.single g (1 : ℂ))⟫_ℂ =
        ∑ lam : Λ, f ((tfShiftOp lam.1).symm (EuclideanSpace.single g (1 : ℂ))) *
          (((tfShiftOp μ).symm (tfShiftOp lam.1 τ)) g) := by
    intro g
    rw [gaborFrameOp_apply_fintype, inner_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [inner_smul_right, tfShiftCLM_apply]
    congr 1
    have hiso :
        ⟪tfShiftOp μ (EuclideanSpace.single g (1 : ℂ)), tfShiftOp lam.1 τ⟫_ℂ =
          ⟪EuclideanSpace.single g (1 : ℂ), (tfShiftOp μ).symm (tfShiftOp lam.1 τ)⟫_ℂ := by
      conv_lhs =>
        rw [← LinearIsometryEquiv.apply_symm_apply (tfShiftOp μ) (tfShiftOp lam.1 τ)]
      exact LinearIsometryEquiv.inner_map_map (tfShiftOp μ) _ _
    rw [hiso, EuclideanSpace.inner_single_left, map_one, one_mul]
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  have hstep2 : ∀ lam : Λ,
      (∑ g : G, f ((tfShiftOp lam.1).symm (EuclideanSpace.single g (1 : ℂ))) *
        (((tfShiftOp μ).symm (tfShiftOp lam.1 τ)) g)) = f ((tfShiftOp μ).symm τ) := by
    intro lam
    set y := (tfShiftOp μ).symm (tfShiftOp lam.1 τ)
    have hsum :
        (∑ g : G, f ((tfShiftOp lam.1).symm (EuclideanSpace.single g (1 : ℂ))) * y g) =
          f ((tfShiftOp lam.1).symm (∑ g : G, y g • EuclideanSpace.single g (1 : ℂ))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rw [hsum, ← sum_single_Basis y]
    have hcomm1 := commute_tfShiftOp_symm_of_commute (hμ lam.1 lam.2)
    have hcomm2 := commute_tfShiftOp_symm_of_commute hcomm1.symm
    have happ := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦
      T (tfShiftOp lam.1 τ)) hcomm2
    simp only [ContinuousLinearMap.comp_apply, tfShiftOp_symm_toCLM_apply] at happ
    dsimp [y]
    rw [← happ, LinearIsometryEquiv.symm_apply_apply]
  simp_rw [hstep2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- Operator form of the Fundamental Identity of Gabor-Schauder Frames (Schauder-Janssen
representation): `S_{f, τ, Λ} = (|Λ| / |G|) • ∑_{μ ∈ Λ⁰} f(π(μ)⁻¹ τ) • π(μ)`. -/
theorem gaborFrameOp_eq_adjointSubgroup (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    gaborFrameOp Λ f τ = ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) •
      ∑' μ : adjointSubgroup Λ, f ((tfShiftOp μ.1).symm τ) • tfShiftCLM μ.1 := by
  classical
  cases nonempty_fintype (adjointSubgroup Λ)
  rw [tsum_fintype, Finset.smul_sum]
  conv_lhs => rw [tfShiftCLM_expansion (gaborFrameOp Λ f τ)]
  have hsplit :
      (∑ μ : G × AddChar G ℂ,
        (((Fintype.card G : ℂ)⁻¹) * hsInner (tfShiftCLM μ) (gaborFrameOp Λ f τ)) •
          tfShiftCLM μ) =
      ∑ μ ∈ Finset.univ.filter (· ∈ adjointSubgroup Λ),
        (((Fintype.card G : ℂ)⁻¹) * hsInner (tfShiftCLM μ) (gaborFrameOp Λ f τ)) •
          tfShiftCLM μ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun μ _ hnot ↦ ?_
    have hμ : μ ∉ adjointSubgroup Λ := fun hm ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
    rw [hsInner_tfShiftCLM_gaborFrameOp_of_notMem Λ f τ hμ, zero_smul]
  rw [hsplit]
  refine Finset.sum_bij (fun μ hμ ↦ ⟨μ, (Finset.mem_filter.1 hμ).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨μ, hμ⟩ _ ↦ ⟨μ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ⟩, rfl⟩) fun μ hμ ↦ ?_
  have hm : μ ∈ adjointSubgroup Λ := (Finset.mem_filter.1 hμ).2
  rw [hsInner_tfShiftCLM_gaborFrameOp_of_mem Λ f τ hm, smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- Fundamental Identity of Gabor-Schauder Frames (Schauder-Janssen representation) in vector and
swapped-frame-operator form: for every `x`,
`S_{f, τ, Λ} x = (|Λ| / |G|) • ∑_{μ ∈ Λ⁰} f(π(μ)⁻¹ τ) • π(μ) x = (|Λ| / |G|) • S_{f, x, Λ⁰} τ`. -/
theorem janssen_representation (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ x : EuclideanSpace ℂ G) :
    gaborFrameOp Λ f τ x = ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) •
        (∑' μ : adjointSubgroup Λ, f ((tfShiftOp μ.1).symm τ) • tfShiftOp μ.1 x) ∧
      gaborFrameOp Λ f τ x = ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) •
        gaborFrameOp (adjointSubgroup Λ) f x τ := by
  cases nonempty_fintype (adjointSubgroup Λ)
  have h1 : gaborFrameOp Λ f τ x = ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) •
      (∑' μ : adjointSubgroup Λ, f ((tfShiftOp μ.1).symm τ) • tfShiftOp μ.1 x) := by
    have happ := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x)
      (gaborFrameOp_eq_adjointSubgroup Λ f τ)
    rw [happ, tsum_fintype, tsum_fintype, smul_apply, sum_apply]
    simp [smul_apply]
  refine ⟨h1, ?_⟩
  rw [h1, gaborFrameOp_apply]

end JanssenIdentity

section WexlerRaz

private lemma card_subgroup_ne_zero {G : Type*} [AddCommGroup G] [Finite G]
    (Λ : AddSubgroup (G × AddChar G ℂ)) :
    (Nat.card Λ : ℂ) ≠ 0 := by
  have hne : Nonempty Λ := ⟨⟨0, Λ.zero_mem⟩⟩
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Schauder-Wexler-Raz criterion: `({f ∘ π(λ)⁻¹}_{λ ∈ Λ}, {π(λ) τ}_{λ ∈ Λ})` reconstructs every
vector `x` on `EuclideanSpace ℂ G` if and only if `f τ = |G| / |Λ|` and `f (π(μ)⁻¹ τ) = 0` for all
nonzero `μ ∈ Λ⁰`. -/
theorem schauder_wexler_raz (Λ : AddSubgroup (G × AddChar G ℂ))
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    (∀ x : EuclideanSpace ℂ G,
      x = ∑' lam : Λ, f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ) ↔
      f τ = (Fintype.card G : ℂ) / (Nat.card Λ : ℂ) ∧
        ∀ μ ∈ adjointSubgroup Λ, μ ≠ 0 → f ((tfShiftOp μ).symm τ) = 0 := by
  classical
  cases nonempty_fintype (adjointSubgroup Λ)
  have hcardG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcardΛ : (Nat.card Λ : ℂ) ≠ 0 := card_subgroup_ne_zero Λ
  have hratio : ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) ≠ 0 := div_ne_zero hcardΛ hcardG
  have hlhs :
      (∀ x : EuclideanSpace ℂ G,
        x = ∑' lam : Λ, f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ) ↔
        gaborFrameOp Λ f τ = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
    refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
    · ext1 x
      rw [gaborFrameOp_apply, ContinuousLinearMap.id_apply, ← h x]
    · rw [← gaborFrameOp_apply]
      simpa using (congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T x) h).symm
  rw [hlhs, gaborFrameOp_eq_adjointSubgroup Λ f τ, tsum_fintype, Finset.smul_sum]
  have hsum_adj :
      (∑ μ : adjointSubgroup Λ,
        ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) •
          (f ((tfShiftOp μ.1).symm τ) • tfShiftCLM μ.1)) =
      ∑ μ : G × AddChar G ℂ,
        (if μ ∈ adjointSubgroup Λ then
          ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) * f ((tfShiftOp μ).symm τ) else 0) •
          tfShiftCLM μ := by
    have hfilt :
        (∑ μ : G × AddChar G ℂ,
          (if μ ∈ adjointSubgroup Λ then
            ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) * f ((tfShiftOp μ).symm τ) else 0) •
            tfShiftCLM μ) =
        ∑ μ ∈ Finset.univ.filter (· ∈ adjointSubgroup Λ),
          (((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) * f ((tfShiftOp μ).symm τ)) •
            tfShiftCLM μ := by
      simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun μ _ ↦ μ.1)
      (fun μ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, μ.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun μ hμ ↦ ⟨⟨μ, (Finset.mem_filter.1 hμ).2⟩, Finset.mem_univ _, rfl⟩) fun μ _ ↦ ?_
    rw [smul_smul]
  have hid :
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) =
        ∑ μ : G × AddChar G ℂ, (if μ = 0 then (1 : ℂ) else 0) • tfShiftCLM μ := by
    simp [Finset.sum_ite_eq']
  rw [hsum_adj, hid]
  have hli :
      (∑ μ : G × AddChar G ℂ,
        (if μ ∈ adjointSubgroup Λ then
          ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) * f ((tfShiftOp μ).symm τ) else 0) •
          tfShiftCLM μ =
        ∑ μ : G × AddChar G ℂ, (if μ = 0 then (1 : ℂ) else 0) • tfShiftCLM μ) ↔
      ∀ μ : G × AddChar G ℂ,
        (if μ ∈ adjointSubgroup Λ then
          ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) * f ((tfShiftOp μ).symm τ) else 0) =
        (if μ = 0 then (1 : ℂ) else 0) := by
    refine ⟨fun heq μ ↦ ?_, fun hcoeff ↦ Finset.sum_congr rfl fun μ _ ↦ by rw [hcoeff μ]⟩
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
    have heq' :
        ∑ ν : G × AddChar G ℂ,
          ((if ν ∈ adjointSubgroup Λ then
              ((Nat.card Λ : ℂ) / (Fintype.card G : ℂ)) * f ((tfShiftOp ν).symm τ) else 0) -
            (if ν = 0 then (1 : ℂ) else 0)) • tfShiftCLM ν = 0 := by
      refine (Finset.sum_congr rfl fun ν _ ↦ ?_).trans heq
      rw [sub_smul]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_tfShiftCLM (G := G))
      _ heq' μ)
  rw [hli]
  refine ⟨fun h ↦ ⟨?_, fun μ hμ hne ↦ ?_⟩, fun ⟨h0, hne⟩ μ ↦ ?_⟩
  · have h0 := h 0
    simp only [(adjointSubgroup Λ).zero_mem, ↓reduceIte, tfShiftOp_zero_symm_apply] at h0
    field_simp at h0 ⊢
    linear_combination h0
  · have hm := h μ
    simp only [hμ, hne, ↓reduceIte] at hm
    exact (mul_eq_zero.1 hm).resolve_left hratio
  · by_cases hm : μ ∈ adjointSubgroup Λ
    · by_cases hz : μ = 0
      · subst hz
        simp only [hm, ↓reduceIte, tfShiftOp_zero_symm_apply, h0]
        field_simp
      · simp [hm, hz, hne μ hm hz]
    · have hz : μ ≠ 0 := fun h0' ↦ hm (h0' ▸ (adjointSubgroup Λ).zero_mem)
      simp [hm, hz]

/-- Kronecker-delta formulation of the Schauder-Wexler-Raz criterion (`f(π(μ)⁻¹ τ) =
(|G| / |Λ|) δ_{μ, 0}` for all `μ ∈ Λ⁰`). -/
theorem schauder_wexler_raz_ite [DecidableEq (G × AddChar G ℂ)]
    (Λ : AddSubgroup (G × AddChar G ℂ)) (f : StrongDual ℂ (EuclideanSpace ℂ G))
    (τ : EuclideanSpace ℂ G) :
    (∀ x : EuclideanSpace ℂ G,
      x = ∑' lam : Λ, f ((tfShiftOp lam.1).symm x) • tfShiftOp lam.1 τ) ↔
      ∀ μ : adjointSubgroup Λ,
        f ((tfShiftOp μ.1).symm τ) =
          if (μ : G × AddChar G ℂ) = 0 then (Fintype.card G : ℂ) / (Nat.card Λ : ℂ) else 0 := by
  rw [schauder_wexler_raz]
  refine ⟨fun ⟨h0, hne⟩ μ ↦ ?_, fun h ↦ ⟨?_, fun μ hμ hne ↦ ?_⟩⟩
  · split_ifs with hz
    · rw [hz, tfShiftOp_zero_symm_apply]
      exact h0
    · exact hne μ.1 μ.2 hz
  · have h0 := h ⟨0, (adjointSubgroup Λ).zero_mem⟩
    dsimp at h0
    rw [tfShiftOp_zero_symm_apply] at h0
    simp only [↓reduceIte] at h0
    exact h0
  · simpa [hne] using h ⟨μ, hμ⟩

end WexlerRaz

section RonShenDuality

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- First half of partial Schauder Ron-Shen duality: if `(f, τ)` generates a Gabor-Schauder frame
on `Λ`, then `{π(μ)⁻¹ τ}_{μ ∈ Λ⁰}` is linearly independent over `ℂ`. -/
theorem IsGaborSchauderFrame.linearIndependent_tfShiftOp_symm {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    LinearIndependent ℂ (fun μ : adjointSubgroup Λ ↦ (tfShiftOp μ.1).symm τ) := by
  classical
  cases nonempty_fintype (adjointSubgroup Λ)
  obtain ⟨_, hrec, _⟩ := canonicalDual_gaborSchauderFrame h
  obtain ⟨hϕ0, hϕ_ne⟩ := (schauder_wexler_raz Λ h.canonicalDualFunctional τ).1 hrec
  have hcardG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcardΛ : (Nat.card Λ : ℂ) ≠ 0 := card_subgroup_ne_zero Λ
  have hϕ_nz : h.canonicalDualFunctional τ ≠ 0 := by
    rw [hϕ0]
    exact div_ne_zero hcardG hcardΛ
  rw [Fintype.linearIndependent_iff]
  intro c hsum lam
  have happ :
      h.canonicalDualFunctional
        (tfShiftOp lam.1 (∑ μ : adjointSubgroup Λ, c μ • (tfShiftOp μ.1).symm τ)) = 0 := by
    rw [hsum, map_zero, map_zero]
  rw [map_sum, map_sum] at happ
  have hterm : ∀ μ : adjointSubgroup Λ,
      h.canonicalDualFunctional (tfShiftOp lam.1 (c μ • (tfShiftOp μ.1).symm τ)) =
        if μ = lam then c lam * h.canonicalDualFunctional τ else 0 := by
    intro μ
    rw [map_smul, map_smul, smul_eq_mul]
    split_ifs with hμ
    · subst hμ
      rw [LinearIsometryEquiv.apply_symm_apply]
    · have hsub_mem : μ.1 - lam.1 ∈ adjointSubgroup Λ :=
        (adjointSubgroup Λ).sub_mem μ.2 lam.2
      have hsub_ne : μ.1 - lam.1 ≠ 0 :=
        sub_ne_zero.2 fun heq ↦ hμ (Subtype.ext heq)
      have hop := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T τ)
        (tfShiftCLM_comp_tfShiftOp_symm_eq_symm_sub lam.1 μ.1)
      simp only [ContinuousLinearMap.comp_apply, tfShiftCLM_apply,
        tfShiftOp_symm_toCLM_apply, smul_apply] at hop
      rw [hop, map_smul, smul_eq_mul, hϕ_ne (μ.1 - lam.1) hsub_mem hsub_ne, mul_zero, mul_zero]
  simp_rw [hterm] at happ
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
  exact (mul_eq_zero.1 happ).resolve_right hϕ_nz

/-- Second half of partial Schauder Ron-Shen duality: if `(f, τ)` generates a Gabor-Schauder frame
on `Λ`, then `{f ∘ π(μ)⁻¹}_{μ ∈ Λ⁰}` is linearly independent over `ℂ`. -/
theorem IsGaborSchauderFrame.linearIndependent_comp_tfShiftOp_symm
    {Λ : AddSubgroup (G × AddChar G ℂ)} {f : StrongDual ℂ (EuclideanSpace ℂ G)}
    {τ : EuclideanSpace ℂ G} (h : IsGaborSchauderFrame Λ f τ) :
    LinearIndependent ℂ
      (fun μ : adjointSubgroup Λ ↦ f.comp (tfShiftOp μ.1).symm.toContinuousLinearMap) := by
  classical
  cases nonempty_fintype (adjointSubgroup Λ)
  obtain ⟨_, _, hrec⟩ := canonicalDual_gaborSchauderFrame h
  obtain ⟨hf0, hf_ne⟩ := (schauder_wexler_raz Λ f h.canonicalDualWindow).1 hrec
  have hcardG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcardΛ : (Nat.card Λ : ℂ) ≠ 0 := card_subgroup_ne_zero Λ
  have hf_nz : f h.canonicalDualWindow ≠ 0 := by
    rw [hf0]
    exact div_ne_zero hcardG hcardΛ
  rw [Fintype.linearIndependent_iff]
  intro d hsum lam
  have happ :
      (∑ μ : adjointSubgroup Λ, d μ • f.comp (tfShiftOp μ.1).symm.toContinuousLinearMap)
        (tfShiftOp lam.1 h.canonicalDualWindow) = 0 := by
    rw [hsum]
    rfl
  rw [sum_apply] at happ
  have hterm : ∀ μ : adjointSubgroup Λ,
      (d μ • f.comp (tfShiftOp μ.1).symm.toContinuousLinearMap)
        (tfShiftOp lam.1 h.canonicalDualWindow) =
        if μ = lam then d lam * f h.canonicalDualWindow else 0 := by
    intro μ
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      tfShiftOp_symm_toCLM_apply, smul_eq_mul]
    split_ifs with hμ
    · subst hμ
      rw [LinearIsometryEquiv.symm_apply_apply]
    · have hsub_mem : μ.1 - lam.1 ∈ adjointSubgroup Λ :=
        (adjointSubgroup Λ).sub_mem μ.2 lam.2
      have hsub_ne : μ.1 - lam.1 ≠ 0 :=
        sub_ne_zero.2 fun heq ↦ hμ (Subtype.ext heq)
      have hop := congrArg
        (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T h.canonicalDualWindow)
        (tfShiftOp_symm_comp_tfShiftCLM_eq_symm_sub μ.1 lam.1)
      simp only [ContinuousLinearMap.comp_apply, tfShiftCLM_apply,
        tfShiftOp_symm_toCLM_apply, smul_apply] at hop
      rw [hop, map_smul, smul_eq_mul, hf_ne (μ.1 - lam.1) hsub_mem hsub_ne, mul_zero, mul_zero]
  simp_rw [hterm] at happ
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
  exact (mul_eq_zero.1 happ).resolve_right hf_nz

/-- Partial Schauder Ron-Shen duality: if `({f ∘ π(λ)⁻¹}_{λ ∈ Λ}, {π(λ) τ}_{λ ∈ Λ})` is a
Gabor-Schauder frame for `EuclideanSpace ℂ G`, then both `{π(μ)⁻¹ τ}_{μ ∈ Λ⁰}` and
`{f ∘ π(μ)⁻¹}_{μ ∈ Λ⁰}` are linearly independent over `ℂ`. -/
theorem partial_ron_shen_duality {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    LinearIndependent ℂ (fun μ : adjointSubgroup Λ ↦ (tfShiftOp μ.1).symm τ) ∧
      LinearIndependent ℂ
        (fun μ : adjointSubgroup Λ ↦ f.comp (tfShiftOp μ.1).symm.toContinuousLinearMap) :=
  ⟨h.linearIndependent_tfShiftOp_symm, h.linearIndependent_comp_tfShiftOp_symm⟩

/-- Forward-shift companion to partial Schauder Ron-Shen duality: if `(f, τ)` generates a
Gabor-Schauder frame on `Λ`, then `{π(μ) τ}_{μ ∈ Λ⁰}` is linearly independent over `ℂ`. -/
theorem IsGaborSchauderFrame.linearIndependent_tfShiftOp {Λ : AddSubgroup (G × AddChar G ℂ)}
    {f : StrongDual ℂ (EuclideanSpace ℂ G)} {τ : EuclideanSpace ℂ G}
    (h : IsGaborSchauderFrame Λ f τ) :
    LinearIndependent ℂ (fun μ : adjointSubgroup Λ ↦ tfShiftOp μ.1 τ) := by
  have hneg := h.linearIndependent_tfShiftOp_symm.comp
    (Equiv.neg (adjointSubgroup Λ)) (Equiv.neg (adjointSubgroup Λ)).injective
  have hunit : ∀ μ : adjointSubgroup Λ, ((-μ.1).2 (-μ.1).1) ≠ 0 :=
    fun μ ↦ addChar_apply_ne_zero (-μ.1).2 (-μ.1).1
  have hsmul := hneg.units_smul fun μ ↦ Units.mk0 ((-μ.1).2 (-μ.1).1) (hunit μ)
  convert hsmul using 1
  ext1 μ
  have hsymm := congrArg (fun T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G ↦ T τ)
    (tfShiftCLM_symm (-μ.1))
  simp only [tfShiftOp_symm_toCLM_apply, smul_apply, neg_neg, tfShiftCLM_apply] at hsymm
  dsimp [Function.comp]
  change tfShiftOp μ.1 τ = ((-μ.1).2 (-μ.1).1) • (tfShiftOp (-μ.1)).symm τ
  rw [hsymm, smul_smul, addChar_mul_conj_self, one_smul]

end RonShenDuality

section NonVacuity

/-- The pure-translation subgroup `G × {0}` inside `G × AddChar G ℂ`, defined as the kernel of
projection onto the second factor. -/
def translationSubgroup (G : Type*) [AddCommGroup G] : AddSubgroup (G × AddChar G ℂ) :=
  (AddMonoidHom.snd G (AddChar G ℂ)).ker

/-- Definitional equation for `translationSubgroup`. -/
lemma translationSubgroup_def (G : Type*) [AddCommGroup G] :
    translationSubgroup G = (AddMonoidHom.snd G (AddChar G ℂ)).ker := by
  rfl

@[simp, grind =]
lemma mem_translationSubgroup_iff {G : Type*} [AddCommGroup G] {lam : G × AddChar G ℂ} :
    lam ∈ translationSubgroup G ↔ lam.2 = 0 := by
  rfl

/-- On the pure-translation subgroup `G × {0}`, the coordinate functional `proj 0` and standard
basis vector `single 0 1` yield the identity Gabor-Schauder frame operator. -/
theorem gaborFrameOp_translationSubgroup_single {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    gaborFrameOp (translationSubgroup G) (EuclideanSpace.proj (0 : G))
      (EuclideanSpace.single (0 : G) (1 : ℂ)) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  cases nonempty_fintype (translationSubgroup G)
  let e : G ≃ translationSubgroup G :=
    { toFun := fun k ↦ ⟨(k, 0), rfl⟩
      invFun := fun lam ↦ lam.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨k, ξ⟩, hξ⟩ ↦ by
        change (⟨(k, 0), rfl⟩ : translationSubgroup G) = ⟨(k, ξ), hξ⟩
        have h0 : ξ = 0 := hξ
        subst h0
        rfl }
  ext1 x
  rw [gaborFrameOp_apply_fintype, ContinuousLinearMap.id_apply]
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  have hterm : ∀ k : G,
      EuclideanSpace.proj (0 : G) ((tfShiftOp (e k).1).symm x) •
          tfShiftOp (e k).1 (EuclideanSpace.single (0 : G) (1 : ℂ)) =
        x k • EuclideanSpace.single k (1 : ℂ) := by
    intro k
    have hp : EuclideanSpace.proj (0 : G) ((tfShiftOp (k, (0 : AddChar G ℂ))).symm x) = x k := by
      change (tfShiftOp (k, (0 : AddChar G ℂ))).symm x 0 = x k
      rw [tfShiftOp_symm_apply, zero_add, AddChar.zero_apply, star_one, one_mul]
    have hs :
        tfShiftOp (k, (0 : AddChar G ℂ)) (EuclideanSpace.single (0 : G) (1 : ℂ)) =
          EuclideanSpace.single k (1 : ℂ) := by
      rw [tfShiftOp_single, zero_add, AddChar.zero_apply, one_mul]
    exact congrArg₂ (· • ·) hp hs
  simp_rw [hterm]
  exact (sum_single_Basis x).symm

/-- Non-vacuity witness on `G = ZMod 2`: `translationSubgroup (ZMod 2)` is a genuine proper
nontrivial subgroup (`⊥ < Λ < ⊤`) on which `(proj 0, single 0 1)` forms a Gabor-Schauder frame. -/
theorem isGaborSchauderFrame_translationSubgroup_zmod2 :
    translationSubgroup (ZMod 2) ≠ ⊥ ∧
      translationSubgroup (ZMod 2) ≠ ⊤ ∧
      IsGaborSchauderFrame (translationSubgroup (ZMod 2))
        (EuclideanSpace.proj (0 : ZMod 2))
        (EuclideanSpace.single (0 : ZMod 2) (1 : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    have hmem : ((1 : ZMod 2), (0 : AddChar (ZMod 2) ℂ)) ∈ translationSubgroup (ZMod 2) := rfl
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have h1 : (1 : ZMod 2) = 0 := congrArg Prod.fst hmem
    exact one_ne_zero h1
  · intro htop
    have hcard : 1 < Fintype.card (AddChar (ZMod 2) ℂ) := by
      rw [card_addChar_eq]
      decide
    have _ : Nontrivial (AddChar (ZMod 2) ℂ) := Fintype.one_lt_card_iff_nontrivial.1 hcard
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : AddChar (ZMod 2) ℂ)
    have hmem : ((0 : ZMod 2), ξ) ∈ translationSubgroup (ZMod 2) := by
      rw [htop]
      trivial
    exact hξ (mem_translationSubgroup_iff.1 hmem)
  · rw [isGaborSchauderFrame_iff_isUnit, gaborFrameOp_translationSubgroup_single,
      ← ContinuousLinearMap.one_def]
    exact isUnit_one

end NonVacuity

end Papers.arxiv_2305_01499.FiniteGabor

end
