module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Group-Frames for Banach
   Spaces", arXiv:2305.01499 (v1), https://arxiv.org/abs/2305.01499. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Finite Gabor-Schauder Frames: Time-Frequency Shifts, Schauder-Moyal Formula, and HS Basis

This module formalizes the foundational finite Gabor analysis on a finite abelian group `G`,
including coordinatewise operations, character orthogonality, modulation and translation operators,
time-frequency shifts `π(k, ξ) = M_ξ T_k`, the full-lattice Gabor analysis and synthesis
operators, the Schauder-Moyal formula and Banach-space inversion formula on `EuclideanSpace ℂ G`,
and the Hilbert-Schmidt orthonormal basis formed by normalized time-frequency shifts, proved under
standard Lean axioms.

## Main declarations

* `FiniteGabor.hadamardMul`, `FiniteGabor.conjVec`: coordinatewise multiplication and complex
  conjugation on `EuclideanSpace ℂ G`.
* `FiniteGabor.card_addChar_eq`, `FiniteGabor.sum_mul_conj_char`, `FiniteGabor.sum_char_mul_conj`,
  `FiniteGabor.charInner_eq_ite`, `FiniteGabor.dualCharInner_eq_ite`:
  character orthogonality and normalized inner-product identities for `AddChar G ℂ`.
* `FiniteGabor.modulationOp`, `FiniteGabor.translationOp`, `FiniteGabor.tfShiftOp`,
  `FiniteGabor.tfShiftCLM`: modulation, translation, and time-frequency shift operators on
  `EuclideanSpace ℂ G`.
* `FiniteGabor.tfShiftCLM_add`, `FiniteGabor.tfShiftCLM_comm`, `FiniteGabor.tfShiftCLM_symm`,
  `FiniteGabor.tfShiftCLM_conj`: commutation and inversion relations for time-frequency shifts.
* `FiniteGabor.gaborAnalysisOp`, `FiniteGabor.gaborSynthesisOp`, `FiniteGabor.schauderMoyal`,
  `FiniteGabor.schauderMoyal_apply`, `FiniteGabor.inversion_formula`,
  `FiniteGabor.isUnit_gaborSynthesisOp_comp_gaborAnalysisOp`:
  Gabor analysis/synthesis operators, the Schauder-Moyal formula, and the Banach-space inversion
  formula.
* `FiniteGabor.hsInner`, `FiniteGabor.HSEnd`, `FiniteGabor.hsInner_tfShiftCLM`,
  `FiniteGabor.orthonormal_tfShift`, `FiniteGabor.tfShiftONB`,
  `FiniteGabor.linearIndependent_tfShiftCLM`, `FiniteGabor.tfShiftCLM_expansion`:
  the Hilbert-Schmidt inner product space of endomorphisms of `EuclideanSpace ℂ G` and the
  orthonormal basis of normalized time-frequency shifts.

## Source correspondence

From `GROUP_BANACH.tex` (arXiv:2305.01499v1), Section 3
(`\label{SECTION3}`, lines 587--700):
* Coordinatewise operations & character orthogonality: `FiniteGabor.hadamardMul`,
  `FiniteGabor.conjVec`,
  `FiniteGabor.card_addChar_eq`, `FiniteGabor.sum_mul_conj_char`, `FiniteGabor.sum_char_mul_conj`,
  `FiniteGabor.charInner_eq_ite`, `FiniteGabor.dualCharInner_eq_ite`.
* Time-frequency shift relations:
  `FiniteGabor.tfShiftCLM_add`, `FiniteGabor.tfShiftCLM_comm`, `FiniteGabor.tfShiftCLM_symm`.
* Schauder-Moyal formula:
  `FiniteGabor.schauderMoyal`, `FiniteGabor.schauderMoyal_apply`.
* Inversion formula:
  `FiniteGabor.inversion_formula`, `FiniteGabor.isUnit_gaborSynthesisOp_comp_gaborAnalysisOp`.
* Hilbert-Schmidt orthonormal basis:
  `FiniteGabor.hsInner_tfShiftCLM`, `FiniteGabor.tfShiftONB`,
  `FiniteGabor.linearIndependent_tfShiftCLM`, `FiniteGabor.tfShiftCLM_expansion`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2305_01499.FiniteGabor

section CoordinateOps

variable {G : Type*}

/-- Coordinatewise product `x · y = (x_g * y_g)_{g ∈ G}` on `EuclideanSpace ℂ G`. -/
noncomputable def hadamardMul (x y : EuclideanSpace ℂ G) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 (fun g ↦ x g * y g)

/-- Definitional equation for `hadamardMul`. -/
lemma hadamardMul_def (x y : EuclideanSpace ℂ G) :
    hadamardMul x y = WithLp.toLp 2 (fun g ↦ x g * y g) := by
  rfl

@[simp, grind =]
lemma hadamardMul_apply (x y : EuclideanSpace ℂ G) (g : G) :
    hadamardMul x y g = x g * y g := by
  rfl

/-- Coordinatewise complex conjugation `x^* = (conj x_g)_{g ∈ G}` on `EuclideanSpace ℂ G`. -/
noncomputable def conjVec (x : EuclideanSpace ℂ G) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 (fun g ↦ star (x g))

/-- Definitional equation for `conjVec`. -/
lemma conjVec_def (x : EuclideanSpace ℂ G) :
    conjVec x = WithLp.toLp 2 (fun g ↦ star (x g)) := by
  rfl

@[simp, grind =]
lemma conjVec_apply (x : EuclideanSpace ℂ G) (g : G) :
    conjVec x g = star (x g) := by
  rfl

end CoordinateOps

section Characters

variable {G : Type*} [AddCommGroup G]

private lemma addChar_add_apply (ξ χ : AddChar G ℂ) (g : G) :
    (ξ + χ) g = ξ g * χ g := by
  rfl

private lemma addChar_neg_apply [Finite G] (ξ : AddChar G ℂ) (g : G) :
    (-ξ) g = star (ξ g) := by
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj, Complex.star_def]

private lemma addChar_mul_conj_self [Finite G] (ξ : AddChar G ℂ) (g : G) :
    ξ g * star (ξ g) = 1 := by
  rw [Complex.star_def, ← AddChar.inv_apply_eq_conj]
  have hne : ξ g ≠ 0 := by
    intro h0
    have hn := AddChar.norm_apply ξ g
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact mul_inv_cancel₀ hne

private lemma addChar_conj_mul_self [Finite G] (ξ : AddChar G ℂ) (g : G) :
    star (ξ g) * ξ g = 1 := by
  rw [mul_comm, addChar_mul_conj_self]

/-- The dual group `AddChar G ℂ` of a finite abelian group `G` has the same cardinality as `G`. -/
lemma card_addChar_eq [Fintype G] : Fintype.card (AddChar G ℂ) = Fintype.card G :=
  AddChar.card_eq

/-- First orthogonality relation for characters of a finite abelian group:
`∑ g : G, ξ g * star (χ g)` equals `|G|` when `ξ = χ` and `0` otherwise. -/
lemma sum_mul_conj_char [Fintype G] (ξ χ : AddChar G ℂ) :
    ∑ g : G, ξ g * star (χ g) = if ξ = χ then (Fintype.card G : ℂ) else 0 := by
  have h1 : ∀ g : G, ξ g * star (χ g) = (ξ - χ) g := by
    intro g
    rw [AddChar.sub_apply, AddChar.map_neg_eq_conj, Complex.star_def]
  simp_rw [h1]
  rw [AddChar.sum_eq_ite]
  simp [sub_eq_zero]

/-- Normalized character orthogonality `(1 / |G|) * ∑ g : G, ξ g * star (χ g) = δ_{ξ, χ}`. -/
lemma charInner_eq_ite [Fintype G] [DecidableEq (AddChar G ℂ)] (ξ χ : AddChar G ℂ) :
    ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, ξ g * star (χ g) = if ξ = χ then 1 else 0 := by
  classical
  rw [sum_mul_conj_char]
  split_ifs with h
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · simp

/-- Second orthogonality relation (dual orthogonality) for characters of a finite abelian group:
`∑ ξ : AddChar G ℂ, ξ g * star (ξ h)` equals `|G|` when `g = h` and `0` otherwise. -/
lemma sum_char_mul_conj [Fintype G] [DecidableEq G] (g h : G) :
    ∑ ξ : AddChar G ℂ, ξ g * star (ξ h) = if g = h then (Fintype.card G : ℂ) else 0 := by
  have h1 : ∀ ξ : AddChar G ℂ, ξ g * star (ξ h) = ξ (g - h) := by
    intro ξ
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, Complex.star_def]
  simp_rw [h1]
  rw [AddChar.sum_apply_eq_ite]
  simp [sub_eq_zero]

/-- Normalized dual character orthogonality
`(1 / |AddChar G ℂ|) * ∑ ξ : AddChar G ℂ, ξ g * star (ξ h) = δ_{g, h}`. -/
lemma dualCharInner_eq_ite [Finite G] [DecidableEq G] (g h : G) :
    ((Fintype.card (AddChar G ℂ) : ℂ)⁻¹) * ∑ ξ : AddChar G ℂ, ξ g * star (ξ h) =
      if g = h then 1 else 0 := by
  cases nonempty_fintype G
  rw [card_addChar_eq, sum_char_mul_conj]
  split_ifs with hgh
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · simp

end Characters

section TimeFrequencyOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The modulation operator `M_ξ` on `EuclideanSpace ℂ G`, defined coordinatewise by
`(M_ξ x) g = ξ g * x g`. It is a linear isometry equivalence since `|ξ g| = 1`. -/
noncomputable def modulationOp (ξ : AddChar G ℂ) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G where
  toFun x := WithLp.toLp 2 (fun g ↦ ξ g * x g)
  invFun x := WithLp.toLp 2 (fun g ↦ star (ξ g) * x g)
  left_inv x := by
    ext g
    change star (ξ g) * (ξ g * x g) = x g
    rw [← mul_assoc, addChar_conj_mul_self, one_mul]
  right_inv x := by
    ext g
    change ξ g * (star (ξ g) * x g) = x g
    rw [← mul_assoc, addChar_mul_conj_self, one_mul]
  map_add' x y := by
    ext g
    change ξ g * (x g + y g) = ξ g * x g + ξ g * y g
    ring
  map_smul' c x := by
    ext g
    change ξ g * (c * x g) = c * (ξ g * x g)
    ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change ‖ξ g * x g‖ ^ 2 = ‖x g‖ ^ 2
    rw [norm_mul, AddChar.norm_apply, one_mul]

/-- Definitional equation for `modulationOp`. -/
lemma modulationOp_def (ξ : AddChar G ℂ) (x : EuclideanSpace ℂ G) :
    modulationOp ξ x = WithLp.toLp 2 (fun g ↦ ξ g * x g) := by
  rfl

@[simp, grind =]
lemma modulationOp_apply (ξ : AddChar G ℂ) (x : EuclideanSpace ℂ G) (g : G) :
    modulationOp ξ x g = ξ g * x g := by
  rfl

@[simp, grind =]
lemma modulationOp_symm_apply (ξ : AddChar G ℂ) (x : EuclideanSpace ℂ G) (g : G) :
    (modulationOp ξ).symm x g = star (ξ g) * x g := by
  rfl

@[simp, grind =]
lemma modulationOp_zero : modulationOp (0 : AddChar G ℂ) = LinearIsometryEquiv.refl ℂ _ := by
  ext x g
  simp

/-- The translation operator `T_k` on `EuclideanSpace ℂ G`, defined coordinatewise by
`(T_k x) g = x (g - k)`. It is a linear isometry equivalence. -/
noncomputable def translationOp (k : G) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G where
  toFun x := WithLp.toLp 2 (fun g ↦ x (g - k))
  invFun x := WithLp.toLp 2 (fun g ↦ x (g + k))
  left_inv x := by
    ext g
    change x (g + k - k) = x g
    rw [add_sub_cancel_right]
  right_inv x := by
    ext g
    change x (g - k + k) = x g
    rw [sub_add_cancel]
  map_add' x y := by
    ext g
    rfl
  map_smul' c x := by
    ext g
    rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight k) _ _ fun _ ↦ rfl

/-- Definitional equation for `translationOp`. -/
lemma translationOp_def (k : G) (x : EuclideanSpace ℂ G) :
    translationOp k x = WithLp.toLp 2 (fun g ↦ x (g - k)) := by
  rfl

@[simp, grind =]
lemma translationOp_apply (k : G) (x : EuclideanSpace ℂ G) (g : G) :
    translationOp k x g = x (g - k) := by
  rfl

@[simp, grind =]
lemma translationOp_symm_apply (k : G) (x : EuclideanSpace ℂ G) (g : G) :
    (translationOp k).symm x g = x (g + k) := by
  rfl

@[simp, grind =]
lemma translationOp_zero : translationOp (0 : G) = LinearIsometryEquiv.refl ℂ _ := by
  ext x g
  simp

/-- The time-frequency shift operator `π(k, ξ) = M_ξ T_k` on `EuclideanSpace ℂ G`, defined
coordinatewise by `(π(k, ξ) x) g = ξ g * x (g - k)`. -/
noncomputable def tfShiftOp (lam : G × AddChar G ℂ) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
  (translationOp lam.1).trans (modulationOp lam.2)

/-- Definitional equation for `tfShiftOp`. -/
lemma tfShiftOp_def (lam : G × AddChar G ℂ) :
    tfShiftOp lam = (translationOp lam.1).trans (modulationOp lam.2) := by
  rfl

@[simp, grind =]
lemma tfShiftOp_apply (lam : G × AddChar G ℂ) (x : EuclideanSpace ℂ G) (g : G) :
    tfShiftOp lam x g = lam.2 g * x (g - lam.1) := by
  rfl

@[simp, grind =]
lemma tfShiftOp_symm_apply (lam : G × AddChar G ℂ) (x : EuclideanSpace ℂ G) (g : G) :
    (tfShiftOp lam).symm x g = star (lam.2 (g + lam.1)) * x (g + lam.1) := by
  rfl

@[simp, grind =]
lemma tfShiftOp_zero : tfShiftOp (0 : G × AddChar G ℂ) = LinearIsometryEquiv.refl ℂ _ := by
  ext x g
  simp

@[simp, grind =]
lemma tfShiftOp_single [DecidableEq G] (lam : G × AddChar G ℂ) (h : G) (a : ℂ) :
    tfShiftOp lam (EuclideanSpace.single h a) =
      EuclideanSpace.single (h + lam.1) (lam.2 (h + lam.1) * a) := by
  ext g
  simp only [tfShiftOp_apply, PiLp.single_apply]
  by_cases hg : g = h + lam.1
  · subst hg
    simp
  · have hsub : g - lam.1 ≠ h := by
      intro heq
      exact hg (eq_add_of_sub_eq heq)
    simp [hg, hsub]

/-- The time-frequency shift operator `π(lam)` viewed as a continuous linear endomorphism of
`EuclideanSpace ℂ G`. -/
noncomputable def tfShiftCLM (lam : G × AddChar G ℂ) :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  (tfShiftOp lam).toContinuousLinearMap

/-- Definitional equation for `tfShiftCLM`. -/
lemma tfShiftCLM_def (lam : G × AddChar G ℂ) :
    tfShiftCLM lam = (tfShiftOp lam).toContinuousLinearMap := by
  rfl

@[simp, grind =]
lemma tfShiftCLM_apply (lam : G × AddChar G ℂ) (x : EuclideanSpace ℂ G) :
    tfShiftCLM lam x = tfShiftOp lam x := by
  rfl

@[simp, grind =]
lemma tfShiftCLM_zero :
    tfShiftCLM (0 : G × AddChar G ℂ) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  ext x g
  simp

/-- Left inverse identity `π(lam)⁻¹ ∘L π(lam) = id` for time-frequency shifts. -/
lemma tfShiftOp_symm_comp_tfShiftCLM (lam : G × AddChar G ℂ) :
    (tfShiftOp lam).symm.toContinuousLinearMap ∘L tfShiftCLM lam =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  ext x g
  simp

/-- Right inverse identity `π(lam) ∘L π(lam)⁻¹ = id` for time-frequency shifts. -/
lemma tfShiftCLM_comp_tfShiftOp_symm (lam : G × AddChar G ℂ) :
    tfShiftCLM lam ∘L (tfShiftOp lam).symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  ext x g
  simp

/-- Projective group law for time-frequency shifts:
`π(lam + mu) = mu.2 lam.1 • (π(lam) ∘L π(mu))`. -/
theorem tfShiftCLM_add (lam mu : G × AddChar G ℂ) :
    tfShiftCLM (lam + mu) = mu.2 lam.1 • (tfShiftCLM lam ∘L tfShiftCLM mu) := by
  ext x g
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    tfShiftCLM_apply, tfShiftOp_apply, PiLp.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    addChar_add_apply]
  have hsub : g - (lam.1 + mu.1) = g - lam.1 - mu.1 := by abel
  have hchi : mu.2 g = mu.2 lam.1 * mu.2 (g - lam.1) := by
    rw [← AddChar.map_add_eq_mul, add_sub_cancel]
  rw [hsub, hchi]
  ring

/-- Commutation relation for time-frequency shifts:
`π(lam) ∘L π(mu) = (star (mu.2 lam.1) * lam.2 mu.1) • (π(mu) ∘L π(lam))`. -/
theorem tfShiftCLM_comm (lam mu : G × AddChar G ℂ) :
    tfShiftCLM lam ∘L tfShiftCLM mu =
      (star (mu.2 lam.1) * lam.2 mu.1) • (tfShiftCLM mu ∘L tfShiftCLM lam) := by
  have h1 := tfShiftCLM_add lam mu
  have h2 := tfShiftCLM_add mu lam
  rw [add_comm] at h1
  have hEq : mu.2 lam.1 • (tfShiftCLM lam ∘L tfShiftCLM mu) =
      lam.2 mu.1 • (tfShiftCLM mu ∘L tfShiftCLM lam) :=
    h1.symm.trans h2
  have hmul := congrArg (fun T ↦ star (mu.2 lam.1) • T) hEq
  rw [smul_smul, smul_smul, addChar_conj_mul_self, one_smul] at hmul
  exact hmul

/-- Inverse formula for time-frequency shifts:
`π(lam)⁻¹ = star (lam.2 lam.1) • π(-lam)`. -/
theorem tfShiftCLM_symm (lam : G × AddChar G ℂ) :
    (tfShiftOp lam).symm.toContinuousLinearMap = star (lam.2 lam.1) • tfShiftCLM (-lam) := by
  ext x g
  change (tfShiftOp lam).symm x g = (star (lam.2 lam.1) • tfShiftCLM (-lam) x) g
  simp only [tfShiftOp_symm_apply, tfShiftCLM_apply, tfShiftOp_apply, PiLp.smul_apply,
    smul_eq_mul, Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add, addChar_neg_apply]
  rw [AddChar.map_add_eq_mul, star_mul']
  ring

/-- Conjugation of one time-frequency shift by another yields a unimodular scalar multiple:
`π(lam)⁻¹ ∘L π(mu) ∘L π(lam) = (mu.2 lam.1 * star (lam.2 mu.1)) • π(mu)`. -/
theorem tfShiftCLM_conj (lam mu : G × AddChar G ℂ) :
    (tfShiftOp lam).symm.toContinuousLinearMap ∘L tfShiftCLM mu ∘L tfShiftCLM lam =
      (mu.2 lam.1 * star (lam.2 mu.1)) • tfShiftCLM mu := by
  rw [tfShiftCLM_comm mu lam]
  simp only [ContinuousLinearMap.comp_smul]
  rw [← ContinuousLinearMap.comp_assoc, tfShiftOp_symm_comp_tfShiftCLM,
    ContinuousLinearMap.id_comp, mul_comm]

end TimeFrequencyOperators

section BasisExpansion

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : EuclideanSpace ℂ ι) :
    y = ∑ h : ι, y h • EuclideanSpace.single h (1 : ℂ) := by
  ext g
  simp [Pi.single_apply]

end BasisExpansion

section SchauderMoyal

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The Gabor analysis operator `W_f : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ (G × AddChar G ℂ)`
associated with a continuous linear functional `f : StrongDual ℂ (EuclideanSpace ℂ G)`, sending
`x` to `(f (π(lam)⁻¹ x))_{lam}`. -/
noncomputable def gaborAnalysisOp (f : StrongDual ℂ (EuclideanSpace ℂ G)) :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ (G × AddChar G ℂ) :=
  (EuclideanSpace.equiv (G × AddChar G ℂ) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun lam : G × AddChar G ℂ ↦
      f.comp (tfShiftOp lam).symm.toContinuousLinearMap)

/-- Definitional equation for `gaborAnalysisOp`. -/
lemma gaborAnalysisOp_def (f : StrongDual ℂ (EuclideanSpace ℂ G)) :
    gaborAnalysisOp f =
      (EuclideanSpace.equiv (G × AddChar G ℂ) ℂ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun lam : G × AddChar G ℂ ↦
          f.comp (tfShiftOp lam).symm.toContinuousLinearMap) := by
  rfl

@[simp, grind =]
lemma gaborAnalysisOp_apply (f : StrongDual ℂ (EuclideanSpace ℂ G)) (x : EuclideanSpace ℂ G)
    (lam : G × AddChar G ℂ) :
    gaborAnalysisOp f x lam = f ((tfShiftOp lam).symm x) := by
  rfl

/-- The Gabor synthesis operator `V_τ : EuclideanSpace ℂ (G × AddChar G ℂ) →L[ℂ] EuclideanSpace ℂ G`
associated with a window vector `τ : EuclideanSpace ℂ G`, sending `a` to
`∑ lam, a lam • π(lam) τ`. -/
noncomputable def gaborSynthesisOp (τ : EuclideanSpace ℂ G) :
    EuclideanSpace ℂ (G × AddChar G ℂ) →L[ℂ] EuclideanSpace ℂ G :=
  ∑ lam : G × AddChar G ℂ, (EuclideanSpace.proj lam).smulRight (tfShiftOp lam τ)

/-- Definitional equation for `gaborSynthesisOp`. -/
lemma gaborSynthesisOp_def (τ : EuclideanSpace ℂ G) :
    gaborSynthesisOp τ =
      ∑ lam : G × AddChar G ℂ, (EuclideanSpace.proj lam).smulRight (tfShiftOp lam τ) := by
  rfl

@[simp, grind =]
lemma gaborSynthesisOp_apply (τ : EuclideanSpace ℂ G)
    (a : EuclideanSpace ℂ (G × AddChar G ℂ)) :
    gaborSynthesisOp τ a = ∑ lam : G × AddChar G ℂ, a lam • tfShiftOp lam τ := by
  simp [gaborSynthesisOp]

/-- The Schauder-Moyal formula in vector form: for every functional `f` and window `τ`,
`∑ lam, f (π(lam)⁻¹ x) • π(lam) τ = (|G| * f τ) • x`. -/
theorem schauderMoyal_apply (f : StrongDual ℂ (EuclideanSpace ℂ G))
    (τ x : EuclideanSpace ℂ G) :
    gaborSynthesisOp τ (gaborAnalysisOp f x) = ((Fintype.card G : ℂ) * f τ) • x := by
  classical
  ext g
  simp only [gaborSynthesisOp_apply, gaborAnalysisOp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hprod :
      (∑ lam : G × AddChar G ℂ, f ((tfShiftOp lam).symm x) * tfShiftOp lam τ g) =
      ∑ k : G, ∑ ξ : AddChar G ℂ,
        f ((tfShiftOp (k, ξ)).symm x) * (ξ g * τ (g - k)) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hprod]
  have hinner : ∀ k : G,
      (∑ ξ : AddChar G ℂ, f ((tfShiftOp (k, ξ)).symm x) * (ξ g * τ (g - k))) =
      (Fintype.card G : ℂ) * (x g * f (EuclideanSpace.single (g - k) (1 : ℂ)) * τ (g - k)) := by
    intro k
    have hexpand : ∀ ξ : AddChar G ℂ,
        f ((tfShiftOp (k, ξ)).symm x) =
          ∑ h : G, (star (ξ (h + k)) * x (h + k)) * f (EuclideanSpace.single h (1 : ℂ)) := by
      intro ξ
      conv_lhs => rw [euclideanSpace_eq_sum_single ((tfShiftOp (k, ξ)).symm x)]
      simp only [map_sum, map_smul, smul_eq_mul, tfShiftOp_symm_apply]
    simp_rw [hexpand, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : ∀ h : G,
        (∑ ξ : AddChar G ℂ,
          star (ξ (h + k)) * x (h + k) * f (EuclideanSpace.single h (1 : ℂ)) *
            (ξ g * τ (g - k))) =
        (∑ ξ : AddChar G ℂ, ξ g * star (ξ (h + k))) *
          (x (h + k) * f (EuclideanSpace.single h (1 : ℂ)) * τ (g - k)) := by
      intro h
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      ring
    simp_rw [hswap, sum_char_mul_conj]
    have hcond : ∀ h : G, (g = h + k) ↔ (h = g - k) := by
      intro h
      constructor
      · intro heq; exact eq_sub_of_add_eq heq.symm
      · intro heq; rw [heq, sub_add_cancel]
    simp_rw [hcond]
    simp [Finset.sum_ite_eq', Finset.mem_univ, sub_add_cancel]
  simp_rw [hinner, ← Finset.mul_sum]
  have hτ : f τ = ∑ k : G, τ (g - k) * f (EuclideanSpace.single (g - k) (1 : ℂ)) := by
    conv_lhs => rw [euclideanSpace_eq_sum_single τ]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact (Fintype.sum_equiv (Equiv.subLeft g) _ _ fun k ↦ rfl).symm
  rw [hτ]
  have hsum : (∑ k : G, x g * f (EuclideanSpace.single (g - k) (1 : ℂ)) * τ (g - k)) =
      (∑ k : G, τ (g - k) * f (EuclideanSpace.single (g - k) (1 : ℂ))) * x g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- The Schauder-Moyal formula in operator form:
`V_τ ∘L W_f = (|G| * f τ) • id`. -/
theorem schauderMoyal (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) :
    gaborSynthesisOp τ ∘L gaborAnalysisOp f =
      ((Fintype.card G : ℂ) * f τ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G) := by
  ext1 x
  exact schauderMoyal_apply f τ x

/-- Inversion formula for finite Gabor-Schauder frames on `EuclideanSpace ℂ G`:
if `f τ ≠ 0`, then every `x` is reconstructed from its Gabor coefficients `f (π(lam)⁻¹ x)`. -/
theorem inversion_formula (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G)
    (hfτ : f τ ≠ 0) (x : EuclideanSpace ℂ G) :
    x = (((Fintype.card G : ℂ) * f τ)⁻¹) •
      ∑ lam : G × AddChar G ℂ, f ((tfShiftOp lam).symm x) • tfShiftOp lam τ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hne : (Fintype.card G : ℂ) * f τ ≠ 0 := mul_ne_zero hcard hfτ
  have hsm := schauderMoyal_apply f τ x
  rw [gaborSynthesisOp_apply] at hsm
  simp only [gaborAnalysisOp_apply] at hsm
  rw [hsm, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- If `f τ ≠ 0`, then the full-lattice Gabor-Schauder frame operator `V_τ ∘L W_f` is invertible
in the endomorphism algebra of `EuclideanSpace ℂ G`. -/
theorem isUnit_gaborSynthesisOp_comp_gaborAnalysisOp
    (f : StrongDual ℂ (EuclideanSpace ℂ G)) (τ : EuclideanSpace ℂ G) (hfτ : f τ ≠ 0) :
    IsUnit (gaborSynthesisOp τ ∘L gaborAnalysisOp f) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hne : (Fintype.card G : ℂ) * f τ ≠ 0 := mul_ne_zero hcard hfτ
  rw [schauderMoyal]
  refine isUnit_iff_exists.mpr ⟨(((Fintype.card G : ℂ) * f τ)⁻¹) •
    ContinuousLinearMap.id ℂ (EuclideanSpace ℂ G), ?_, ?_⟩
  · ext1 x
    change (((Fintype.card G : ℂ) * f τ) • ContinuousLinearMap.id ℂ _)
      ((((Fintype.card G : ℂ) * f τ)⁻¹ • ContinuousLinearMap.id ℂ _) x) = x
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, mul_inv_cancel₀ hne, one_smul]
  · ext1 x
    change (((Fintype.card G : ℂ) * f τ)⁻¹ • ContinuousLinearMap.id ℂ _)
      ((((Fintype.card G : ℂ) * f τ) • ContinuousLinearMap.id ℂ _) x) = x
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, inv_mul_cancel₀ hne, one_smul]

end SchauderMoyal

section HilbertSchmidtBasic

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The Hilbert-Schmidt inner product on continuous linear endomorphisms of `EuclideanSpace ℂ G`,
using Mathlib's conjugate-linear-in-first, linear-in-second convention:
`hsInner T S = ∑ g : G, ⟪T (δ_g), S (δ_g)⟫_ℂ`. -/
noncomputable def hsInner (T S : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) : ℂ :=
  ∑ g : G, ⟪T (EuclideanSpace.single g (1 : ℂ)), S (EuclideanSpace.single g (1 : ℂ))⟫_ℂ

/-- Definitional equation for `hsInner`. -/
lemma hsInner_def (T S : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) :
    hsInner T S =
      ∑ g : G, ⟪T (EuclideanSpace.single g (1 : ℂ)), S (EuclideanSpace.single g (1 : ℂ))⟫_ℂ := by
  rfl

end HilbertSchmidtBasic

section HilbertSchmidt

/-- The Hilbert-Schmidt space `HS(ℂ^{o(G)})` of linear endomorphisms of `EuclideanSpace ℂ G`,
carrying the Hilbert-Schmidt inner product `⟪ofCLM T, ofCLM S⟫_ℂ = hsInner T S`. -/
@[ext]
structure HSEnd (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] where
  /-- The underlying continuous linear endomorphism of `EuclideanSpace ℂ G`. -/
  toCLM : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

namespace HSEnd

/-- Construct an element of `HSEnd G` from a continuous linear endomorphism. -/
def ofCLM (T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) : HSEnd G := ⟨T⟩

@[simp, grind =]
lemma toCLM_ofCLM (T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) :
    (ofCLM T).toCLM = T := by
  rfl

@[simp, grind =]
lemma ofCLM_toCLM (A : HSEnd G) : ofCLM A.toCLM = A := by
  rfl

/-- Canonical equivalence between `HSEnd G` and `EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G`. -/
def toCLMEquiv : HSEnd G ≃ (EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) where
  toFun := toCLM
  invFun := ofCLM
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive group structure on `HSEnd G` induced from endomorphisms. -/
noncomputable instance instAddCommGroup : AddCommGroup (HSEnd G) :=
  toCLMEquiv.addCommGroup

/-- Canonical additive equivalence between `HSEnd G` and
`EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G`. -/
noncomputable def toCLMAddEquiv : HSEnd G ≃+ (EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) where
  toEquiv := toCLMEquiv
  map_add' _ _ := rfl

/-- Complex vector space structure on `HSEnd G` induced from endomorphisms. -/
noncomputable instance instModule : Module ℂ (HSEnd G) :=
  AddEquiv.module ℂ toCLMAddEquiv

@[simp, grind =]
lemma toCLM_zero : (0 : HSEnd G).toCLM = 0 := by rfl

@[simp, grind =]
lemma toCLM_add (A B : HSEnd G) : (A + B).toCLM = A.toCLM + B.toCLM := by rfl

@[simp, grind =]
lemma toCLM_neg (A : HSEnd G) : (-A).toCLM = -A.toCLM := by rfl

@[simp, grind =]
lemma toCLM_sub (A B : HSEnd G) : (A - B).toCLM = A.toCLM - B.toCLM := by rfl

@[simp, grind =]
lemma toCLM_smul (c : ℂ) (A : HSEnd G) : (c • A).toCLM = c • A.toCLM := by rfl

@[simp, grind =]
lemma toCLM_sum {ι : Type*} (s : Finset ι) (f : ι → HSEnd G) :
    (∑ i ∈ s, f i).toCLM = ∑ i ∈ s, (f i).toCLM := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The canonical linear equivalence between `HSEnd G` and `EuclideanSpace ℂ (G × G)` sending an
operator `A` to its matrix of entries `(g, h) ↦ (A.toCLM (δ_g)) h`. -/
noncomputable def toMatrixEquiv : HSEnd G ≃ₗ[ℂ] EuclideanSpace ℂ (G × G) where
  toFun A := WithLp.toLp 2 (fun p : G × G ↦ A.toCLM (EuclideanSpace.single p.1 (1 : ℂ)) p.2)
  invFun M := ofCLM <|
    ∑ g : G, (EuclideanSpace.proj g).smulRight (WithLp.toLp 2 (fun h : G ↦ M (g, h)))
  left_inv A := by
    ext1
    ext x h
    have hx : x = ∑ g : G, x g • EuclideanSpace.single g (1 : ℂ) :=
      euclideanSpace_eq_sum_single x
    conv_rhs => rw [hx]
    simp
  right_inv M := by
    ext p
    simp [PiLp.single_apply]
  map_add' _ _ := by
    ext p
    rfl
  map_smul' _ _ := by
    ext p
    rfl

/-- Pre-Hilbert inner product core on `HSEnd G` via `toMatrixEquiv`. -/
noncomputable instance instInnerProductSpaceCore : InnerProductSpace.Core ℂ (HSEnd G) where
  inner A B := ⟪toMatrixEquiv A, toMatrixEquiv B⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg (𝕜 := ℂ)
  definite _ h := toMatrixEquiv.injective (by simpa [map_zero] using inner_self_eq_zero.1 h)
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]

/-- Hilbert-Schmidt norm on `HSEnd G`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HSEnd G) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- Hilbert-Schmidt `InnerProductSpace ℂ` structure on `HSEnd G`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (HSEnd G) :=
  InnerProductSpace.ofCore _

@[simp, grind =]
lemma inner_eq_hsInner (A B : HSEnd G) : ⟪A, B⟫_ℂ = hsInner A.toCLM B.toCLM := by
  change ⟪toMatrixEquiv A, toMatrixEquiv B⟫_ℂ = hsInner A.toCLM B.toCLM
  simp only [PiLp.inner_apply, hsInner_def, Fintype.sum_prod_type]
  rfl

/-- The inner product of wrapped operators `ofCLM T` and `ofCLM S` in `HSEnd G` equals
`hsInner T S`. -/
@[grind =]
lemma inner_ofCLM (T S : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) :
    ⟪ofCLM T, ofCLM S⟫_ℂ = hsInner T S :=
  inner_eq_hsInner (ofCLM T) (ofCLM S)

/-- `toMatrixEquiv` upgraded to a linear isometry equivalence. -/
noncomputable def toMatrixIsometryEquiv : HSEnd G ≃ₗᵢ[ℂ] EuclideanSpace ℂ (G × G) where
  toLinearEquiv := toMatrixEquiv
  norm_map' A := by
    have hsq : ‖toMatrixEquiv A‖ ^ 2 = ‖A‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      rfl
    have h1 : 0 ≤ ‖toMatrixEquiv A‖ := norm_nonneg _
    have h2 : 0 ≤ ‖A‖ := norm_nonneg _
    nlinarith

/-- Complex dimension of `HSEnd G` equals `|G| * |G|`. -/
lemma finrank_eq : Module.finrank ℂ (HSEnd G) = Fintype.card G * Fintype.card G := by
  rw [toMatrixEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_prod]

end HSEnd

/-- Hilbert-Schmidt orthogonality of time-frequency shifts:
`hsInner (π(lam)) (π(mu))` equals `|G|` when `lam = mu` and `0` otherwise. -/
theorem hsInner_tfShiftCLM (lam mu : G × AddChar G ℂ) :
    hsInner (tfShiftCLM lam) (tfShiftCLM mu) =
      if lam = mu then (Fintype.card G : ℂ) else 0 := by
  rw [hsInner_def]
  have hterm : ∀ g : G,
      ⟪tfShiftCLM lam (EuclideanSpace.single g (1 : ℂ)),
        tfShiftCLM mu (EuclideanSpace.single g (1 : ℂ))⟫_ℂ =
      if lam.1 = mu.1 then mu.2 (g + mu.1) * star (lam.2 (g + lam.1)) else 0 := by
    intro g
    simp only [tfShiftCLM_apply, tfShiftOp_single, mul_one,
      EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases h1 : lam.1 = mu.1
    · simp [h1, mul_comm]
    · have hne : g + lam.1 ≠ g + mu.1 := by
        intro heq
        exact h1 (add_left_cancel heq)
      simp [h1, hne]
  simp_rw [hterm]
  by_cases h1 : lam.1 = mu.1
  · simp only [h1, ↓reduceIte]
    have hshift :
        (∑ g : G, mu.2 (g + mu.1) * star (lam.2 (g + mu.1))) =
        ∑ g : G, mu.2 g * star (lam.2 g) :=
      Fintype.sum_equiv (Equiv.addRight mu.1) _ _ fun _ ↦ rfl
    rw [hshift, sum_mul_conj_char]
    by_cases h2 : lam.2 = mu.2
    · have hlam : lam = mu := Prod.ext h1 h2
      simp [hlam]
    · have hne : lam ≠ mu := fun h ↦ h2 (congrArg Prod.snd h)
      have h2' : mu.2 ≠ lam.2 := Ne.symm h2
      simp [hne, h2']
  · have hne : lam ≠ mu := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h1, hne]

/-- The normalized time-frequency shifts `{ (√|G|)⁻¹ • π(lam) }` form an orthonormal family in
`HSEnd G`. -/
theorem orthonormal_tfShift :
    Orthonormal ℂ (fun lam : G × AddChar G ℂ ↦
      ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) • HSEnd.ofCLM (tfShiftCLM lam)) := by
  rw [orthonormal_iff_ite]
  intro lam mu
  rw [inner_smul_left, inner_smul_right, HSEnd.inner_ofCLM, hsInner_tfShiftCLM]
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card G) : ℂ) * (Real.sqrt (Fintype.card G) : ℂ) =
      (Fintype.card G : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  have hconj : starRingEnd ℂ ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) =
      ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [hconj]
  split_ifs with h
  · rw [← mul_assoc, ← mul_inv, hsq]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · simp

/-- The normalized time-frequency shifts `{ (√|G|)⁻¹ • π(lam) }` form an orthonormal basis of
`HSEnd G`. -/
noncomputable def tfShiftONB : OrthonormalBasis (G × AddChar G ℂ) ℂ (HSEnd G) :=
  (basisOfLinearIndependentOfCardEqFinrank orthonormal_tfShift.linearIndependent (by
    rw [HSEnd.finrank_eq, Fintype.card_prod, card_addChar_eq])).toOrthonormalBasis
    (by
      convert orthonormal_tfShift using 1
      ext lam
      simp [coe_basisOfLinearIndependentOfCardEqFinrank])

@[simp, grind =]
lemma tfShiftONB_apply (lam : G × AddChar G ℂ) :
    tfShiftONB lam = ((Real.sqrt (Fintype.card G) : ℂ)⁻¹) • HSEnd.ofCLM (tfShiftCLM lam) := by
  simp [tfShiftONB]

/-- Hilbert-Schmidt expansion of any linear endomorphism `T` of `EuclideanSpace ℂ G` in the
time-frequency shift basis:
`T = ∑ lam, (|G|⁻¹ * hsInner (π(lam)) T) • π(lam)`. -/
theorem tfShiftCLM_expansion (T : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) :
    T = ∑ lam : G × AddChar G ℂ,
      (((Fintype.card G : ℂ)⁻¹) * hsInner (tfShiftCLM lam) T) • tfShiftCLM lam := by
  have hrepr := (tfShiftONB (G := G)).sum_repr' (HSEnd.ofCLM T)
  have hclm := congrArg HSEnd.toCLM hrepr
  rw [HSEnd.toCLM_ofCLM, HSEnd.toCLM_sum] at hclm
  conv_lhs => rw [← hclm]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card G) : ℂ) * (Real.sqrt (Fintype.card G) : ℂ) =
      (Fintype.card G : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  simp only [tfShiftONB_apply, inner_smul_left, HSEnd.inner_ofCLM, HSEnd.toCLM_smul,
    HSEnd.toCLM_ofCLM, map_inv₀, Complex.conj_ofReal, smul_smul]
  congr 1
  rw [mul_comm _ ((Real.sqrt (Fintype.card G) : ℂ)⁻¹), ← mul_assoc, ← mul_inv, hsq]

end HilbertSchmidt

section LinearIndependence

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The time-frequency shift operators `{ π(lam) }` are linearly independent over `ℂ`. -/
theorem linearIndependent_tfShiftCLM :
    LinearIndependent ℂ (fun lam : G × AddChar G ℂ ↦ tfShiftCLM lam) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Real.sqrt (Fintype.card G) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  have hhs : LinearIndependent ℂ (fun lam : G × AddChar G ℂ ↦ HSEnd.ofCLM (tfShiftCLM lam)) := by
    have h1 := (orthonormal_tfShift (G := G)).linearIndependent.units_smul
      (fun _ ↦ Units.mk0 (Real.sqrt (Fintype.card G) : ℂ) hc)
    convert h1 using 1
    ext lam
    simp [smul_smul]
  let toCLMLin : HSEnd G →ₗ[ℂ] (EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) :=
    { toFun := HSEnd.toCLM
      map_add' := HSEnd.toCLM_add
      map_smul' := HSEnd.toCLM_smul }
  have hinj : Function.Injective toCLMLin := fun _ _ h ↦ HSEnd.ext h
  exact LinearIndependent.map' hhs toCLMLin (LinearMap.ker_eq_bot.2 hinj)

end LinearIndependence

end Papers.arxiv_2305_01499.FiniteGabor

end
