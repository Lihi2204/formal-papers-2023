module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurusch Ebrahimi-Fard, Frederic Patras,
   "Effective Action in Free Probability", arXiv:2305.08871, https://arxiv.org/abs/2305.08871,
   DOI: https://doi.org/10.61102/1024-2953-mprf.2024.30.1.006. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08871.PlanarCalculus

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Change of Variables, Effective Action, and Two-Point Identities

This module formalizes Section 5 and Section 6.1 of Ebrahimi-Fard and Patras, *Effective Action
in Free Probability* (`arXiv:2305.08871v1`), over `TauCeti.WordSeries ι K`.

## Main declarations

- `Papers.arxiv_2305_08871.yField`, `yWord`, `toYSeries`, `toXSeries`, `xInY`:
  formal change of variables `Y^g = ∫ g` for `g ∈ G^1_X` (`substRightAlgEquiv`).
- `Papers.arxiv_2305_08871.diffTrick`, `diffTrick_subst`, `diffTrick_moment`:
  change-of-variables differential identity `\label{difftrick}` relating `∂/∂x_i` and `∂/∂y_i`.
- `Papers.arxiv_2305_08871.conjField`, `cumulant_eq_sum_y_mul_conjField`,
  `partialDeriv_moment_eq_moment_mul_conjField`, `moment_eq_one_add_sum_X_mul_moment_conjField`:
  Section `\label{ssec:conjugate field}`.
- `Papers.arxiv_2305_08871.covMatrix`, `IsRegularConjField`, `effectiveAction`,
  `legendre_L_of_K`, `legendre_K_of_L`, `effectiveAction_and_cumulant_bilinear`,
  `effectiveAction_add_cumulant_in_y`, `effectiveAction_add_cumulant_in_phi`:
  regularity, effective action `L(Φ)` `\label{Lengendre1,Legendre2,Legendre2a}`, non-commutative
  Legendre transform Proposition `\label{prop:Legendre}` (`\eqref{Legendre3,Legendre4}`), and
  `\eqref{Legendre5,Legendre5a}`.
- `Papers.arxiv_2305_08871.hessL_mul_hessK`, `covMatrix_mul_onePIMatrix`,
  `onePIMatrix_mul_covMatrix`, `hessK_mul_hessL`, `partialDeriv_phi_hessK`: two-point correlation
  matrix identities `\eqref{matrix1,matrix1bis,matrix2}` and the 3-point formula `\eqref{3point}`.

## Source correspondence

- `1PI_final-arXiv-1.tex`:
  - Section `\label{sec:changevar}` (`\eqref{newvariables,ztransfrom1,ztransfrom2}`,
    Propositions `\label{prop:cumulant}`, Proposition `\label{prop:Legendre}`,
    `\eqref{Legendre3,Legendre4,Legendre5,Legendre5a}`).
  - Subsection 6.1 (`\eqref{matrix1,matrix1bis,matrix2,3point}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_08871

open Finset TauCeti

/-! ### Section 5: Formal change of variables `Y^g = ∫ g` -/

section ChangeOfVariables

variable {ι K : Type*}

/-- Change-of-variables field `Y^g = (y^g_1, ..., y^g_n) := ∫ g = (x_i g)`. -/
def yField [Semiring K] (g : WordSeries ι K) : ι → WordSeries ι K :=
  intField g

theorem yField_def [Semiring K] (g : WordSeries ι K) :
    yField g = intField g := by
  rfl

@[simp]
theorem yField_apply [Semiring K] (g : WordSeries ι K) (i : ι) :
    yField g i = WordSeries.X i * g := by
  rw [yField_def, intField_apply]

theorem constantCoeff_yField [Semiring K] (g : WordSeries ι K) (i : ι) :
    WordSeries.constantCoeff (yField g i) = 0 := by
  simp

/-- Word monomial in the `Y^g` variables: `y^g_{i₁⋯i_l} := y^g_{i₁} ⋯ y^g_{i_l}`. -/
def yWord [Semiring K] (g : WordSeries ι K) (w : List ι) : WordSeries ι K :=
  (w.map (yField g)).prod

@[simp]
theorem yWord_nil [Semiring K] (g : WordSeries ι K) : yWord g [] = 1 := by
  simp [yWord]

@[simp]
theorem yWord_cons [Semiring K] (g : WordSeries ι K) (i : ι) (w : List ι) :
    yWord g (i :: w) = yField g i * yWord g w := by
  simp [yWord]

@[simp]
theorem yWord_append [Semiring K] (g : WordSeries ι K) (u v : List ι) :
    yWord g (u ++ v) = yWord g u * yWord g v := by
  simp [yWord]

theorem yWord_eq_lift [Semiring K] (g : WordSeries ι K) (w : List ι) :
    yWord g w = FreeMonoid.lift (yField g) (FreeMonoid.ofList w) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [yWord_cons, ih, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of]

theorem coeff_yField_of [DecidableEq ι] [Semiring K] (g : WordSeries ι K) (i j : ι) :
    WordSeries.coeff (FreeMonoid.of j) (yField g i) =
      if j = i then WordSeries.constantCoeff g else 0 := by
  rw [yField_apply, ← mul_one (FreeMonoid.of j), ← coeff_partialDeriv, partialDeriv_X_mul]
  split_ifs <;> simp [WordSeries.constantCoeff_apply]

/-- Linear expansion `y^g_i = x_i + ∑_{w ≠ 1} g_w x_i x_w` when `g ∈ G^1_X`. -/
theorem coeff_yField_of_mem_G1 [Semiring K] (g : WordSeries ι K) (i : ι) (w : FreeMonoid ι) :
    WordSeries.coeff (FreeMonoid.of i * w) (yField g i) = WordSeries.coeff w g := by
  classical
  rw [yField_apply, ← coeff_partialDeriv, partialDeriv_X_mul]
  simp

/-- Rewrite a series `f(x)` as a formal power series `f^g(y)` in the variables `y_i = y^g_i`,
so `f^g ∘ y^g = f`. Defined for `g ∈ G^1` via `substRightAlgEquiv`. -/
def toYSeries [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) : WordSeries ι K ≃ₐ[K] WordSeries ι K :=
  (WordSeries.substRightAlgEquiv g hg).symm

theorem toYSeries_def [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (f : WordSeries ι K) :
    toYSeries g hg f = WordSeries.substRight f (WordSeries.invRight g) :=
  WordSeries.substRightAlgEquiv_symm_apply g hg f

@[simp]
theorem toYSeries_apply [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (f : WordSeries ι K) :
    toYSeries g hg f = WordSeries.substRight f (WordSeries.invRight g) :=
  WordSeries.substRightAlgEquiv_symm_apply g hg f

@[simp]
theorem toYSeries_symm_apply [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (h : WordSeries ι K) :
    (toYSeries g hg).symm h = WordSeries.subst h (yField g) := by
  have hs : (toYSeries g hg).symm h = WordSeries.substRight h g := by
    change WordSeries.substRightAlgEquiv g hg h = WordSeries.substRight h g
    exact WordSeries.substRightAlgEquiv_apply g hg h
  rw [hs, WordSeries.substRight_def]
  congr 1
  funext i
  rw [yField_apply]

/-- Evaluation map `h(y^g) := h ∘ y^g = h ≺ g`. -/
def toXSeries [Fintype ι] [CommSemiring K] (g : WordSeries ι K)
    (h : WordSeries ι K) : WordSeries ι K :=
  WordSeries.subst h (yField g)

theorem toXSeries_def [Fintype ι] [CommSemiring K] (g h : WordSeries ι K) :
    toXSeries g h = WordSeries.subst h (yField g) := by
  rfl

theorem toXSeries_eq_leftPrec [Fintype ι] [CommSemiring K] (g h : WordSeries ι K) :
    toXSeries g h = leftPrec h g := by
  rw [toXSeries_def, yField_def, subst_intField]

theorem toXSeries_toYSeries [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (f : WordSeries ι K) :
    toXSeries g (toYSeries g hg f) = f := by
  rw [toXSeries_eq_leftPrec, leftPrec_def, toYSeries_apply,
    WordSeries.substRight_invRight_substRight f hg]

theorem toYSeries_toXSeries [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (h : WordSeries ι K) :
    toYSeries g hg (toXSeries g h) = h := by
  rw [toXSeries_eq_leftPrec, leftPrec_def, toYSeries_apply,
    WordSeries.substRight_substRight_invRight h hg]

/-- Expansion `z^g_i(y)` of `x_i` in the `y^g` variables: `z^g_i(y^g) = x_i`. -/
def xInY [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (i : ι) : WordSeries ι K :=
  toYSeries g hg (WordSeries.X i)

theorem xInY_def [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (i : ι) :
    xInY g hg i = WordSeries.substRight (WordSeries.X i) (WordSeries.invRight g) := by
  rw [xInY, toYSeries_apply]

@[simp]
theorem constantCoeff_xInY [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (i : ι) :
    WordSeries.constantCoeff (xInY g hg i) = 0 := by
  simp [xInY_def]

@[simp]
theorem subst_xInY_yField [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (i : ι) :
    WordSeries.subst (xInY g hg i) (yField g) = WordSeries.X i :=
  toXSeries_toYSeries g hg (WordSeries.X i)

theorem subst_yField_xInY [Fintype ι] [CommRing K] (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (i : ι) :
    WordSeries.subst (yField g i) (xInY g hg) = WordSeries.X i := by
  rw [yField_apply, WordSeries.subst_mul (fun _ => constantCoeff_xInY g hg _),
    WordSeries.subst_X (fun _ => constantCoeff_xInY g hg _)]
  have hx : xInY g hg i = WordSeries.X i * WordSeries.invRight g := by
    rw [xInY_def, WordSeries.substRight_X]
  have hsub : WordSeries.subst g (xInY g hg) =
      WordSeries.substRight g (WordSeries.invRight g) := by
    rw [WordSeries.substRight_def]
    congr 1
    funext j
    rw [xInY_def, WordSeries.substRight_X]
  rw [hx, hsub, mul_assoc, WordSeries.invRight_mul_substRight hg, mul_one]

/-- Identity `\eqref{eq:speicher}` in the `y = ∫ M` coordinates:
`toYSeries M hM M = 1 + K` and `M(x) = 1 + K(y)`. -/
theorem toYSeries_jointMomentSeries {A : Type*} [Fintype ι] [CommRing K] [Monoid A]
    (φ : A → K) (hφ : φ 1 = 1) (a : ι → A) :
    toYSeries (jointMomentSeries φ a) (by simp [hφ]) (jointMomentSeries φ a) =
      1 + jointRSeries φ a := by
  have hM1 : WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by simp [hφ]
  have hsp : jointMomentSeries φ a =
      toXSeries (jointMomentSeries φ a) (1 + jointRSeries φ a) := by
    rw [toXSeries_eq_leftPrec, leftPrec_def, WordSeries.substRight_add,
      WordSeries.substRight_one]
    exact jointMomentSeries_eq_one_add_substRight_jointRSeries φ hφ a
  calc toYSeries (jointMomentSeries φ a) hM1 (jointMomentSeries φ a)
      = toYSeries (jointMomentSeries φ a) hM1
          (toXSeries (jointMomentSeries φ a) (1 + jointRSeries φ a)) := congrArg _ hsp
    _ = 1 + jointRSeries φ a := toYSeries_toXSeries _ hM1 _

end ChangeOfVariables

/-! ### Section 5.1: Conjugate field and Section 5.2: Effective action -/

section ConjugateField

variable {ι K : Type*}

/-- Proposition `\label{difftrick}`: for any `g ∈ G^1` and `f ∈ R_X`
(writing `f^g := toYSeries g hg f`),
`∂/∂x_i f(x) = g(x) * ((∂_i f^g) ∘ y^g)` and `∂/∂x_i (h ∘ y^g) = g(x) * ((∂_i h) ∘ y^g)`. -/
theorem diffTrick_subst [Fintype ι] [CommRing K] (i : ι) (g h : WordSeries ι K) :
    partialDeriv i (WordSeries.subst h (yField g)) =
      g * WordSeries.subst (partialDeriv i h) (yField g) := by
  rw [yField_def, subst_intField, partialDeriv_leftPrec, shiftedComp_def,
    WordSeries.substRight_def]
  congr 2
  funext j
  rw [intField_apply]

/-- Proposition `\label{difftrick}` for `f(x)` rewritten as `f^g(y^g)`. -/
theorem diffTrick [Fintype ι] [CommRing K] (i : ι) (g : WordSeries ι K)
    (hg : WordSeries.constantCoeff g = 1) (f : WordSeries ι K) :
    partialDeriv i f =
      g * WordSeries.subst (partialDeriv i (toYSeries g hg f)) (yField g) := by
  calc partialDeriv i f
      = partialDeriv i (toXSeries g (toYSeries g hg f)) := by rw [toXSeries_toYSeries]
    _ = g * WordSeries.subst (partialDeriv i (toYSeries g hg f)) (yField g) := by
        rw [toXSeries_def]; exact diffTrick_subst i g (toYSeries g hg f)

/-- Proposition `\label{difftrick}` applied to `(M, K)`:
`∂/∂x_i M(x) = M(x) * ((∂_i K) ∘ y^M)` and `= (1 + K(y^M)) * ((∂_i K) ∘ y^M)`. -/
theorem diffTrick_moment {A : Type*} [Fintype ι] [CommRing K] [Monoid A] (i : ι) (φ : A → K)
    (hφ : φ 1 = 1) (a : ι → A) :
    partialDeriv i (jointMomentSeries φ a) =
      jointMomentSeries φ a *
        WordSeries.subst (partialDeriv i (jointRSeries φ a)) (yField (jointMomentSeries φ a)) ∧
    partialDeriv i (jointMomentSeries φ a) =
      (1 + WordSeries.subst (jointRSeries φ a) (yField (jointMomentSeries φ a))) *
        WordSeries.subst (partialDeriv i (jointRSeries φ a)) (yField (jointMomentSeries φ a)) := by
  have h1 : partialDeriv i (jointMomentSeries φ a) =
      jointMomentSeries φ a *
        WordSeries.subst (partialDeriv i (jointRSeries φ a)) (yField (jointMomentSeries φ a)) := by
    rw [partialDeriv_jointMomentSeries i φ hφ a, shiftedComp_def, WordSeries.substRight_def]
    congr 2
    funext j
    rw [yField_apply]
  refine ⟨h1, ?_⟩
  have hM : jointMomentSeries φ a =
      1 + WordSeries.subst (jointRSeries φ a) (yField (jointMomentSeries φ a)) := by
    calc jointMomentSeries φ a
        = 1 + WordSeries.substRight (jointRSeries φ a) (jointMomentSeries φ a) :=
            jointMomentSeries_eq_one_add_substRight_jointRSeries φ hφ a
      _ = 1 + WordSeries.subst (jointRSeries φ a) (yField (jointMomentSeries φ a)) := by
            rw [WordSeries.substRight_def]
            congr 2
            funext j
            rw [yField_apply]
  conv_lhs => rw [h1]; arg 1; rw [hM]

/-- Definition `\label{def:conjfield}` / `\eqref{phi}`:
the conjugate field `Φ = (φ_1, ..., φ_n)` in the `y`-variables, defined by `φ_i(y) := ∂_{y_i} K(y)`.
Because the `y`-variables are formal indeterminates isomorphic to `x`, `φ_i` lives canonically in
`WordSeries ι K` (representing formal power series in the variables `y₁, ..., yₙ`). -/
def conjField (Kser : WordSeries ι K) : ι → WordSeries ι K :=
  diffField Kser

theorem conjField_def (Kser : WordSeries ι K) :
    conjField Kser = fun i => partialDeriv i Kser := by
  rw [conjField, diffField_def]

@[simp]
theorem conjField_apply (Kser : WordSeries ι K) (i : ι) :
    conjField Kser i = partialDeriv i Kser := by
  rw [conjField_def]

/-- Proposition `\label{prop:cumulant}`: since `K` has no constant term,
`K(y) = ∑ i, y_i * φ_i(y)`. -/
theorem cumulant_eq_sum_y_mul_conjField [Fintype ι] [CommRing K] {Kser : WordSeries ι K}
    (hK0 : WordSeries.constantCoeff Kser = 0) :
    ∑ i : ι, WordSeries.X i * conjField Kser i = Kser := by
  have h := sum_X_mul_partialDeriv Kser
  rw [hK0, map_zero, zero_add] at h
  simpa only [conjField_apply] using h

/-- Proposition `\label{prop:moments}` part 1:
`∂/∂x_i M(x) = M(x) * φ_i(y^M)`. -/
theorem partialDeriv_moment_eq_moment_mul_conjField {A : Type*} [Fintype ι] [CommRing K] [Monoid A]
    (i : ι) (φ : A → K) (hφ : φ 1 = 1) (a : ι → A) :
    partialDeriv i (jointMomentSeries φ a) =
      jointMomentSeries φ a *
        WordSeries.subst (conjField (jointRSeries φ a) i) (yField (jointMomentSeries φ a)) := by
  rw [conjField_apply]
  exact (diffTrick_moment i φ hφ a).1

/-- Proposition `\label{prop:moments}` part 2:
`M(x) = 1 + ∑ i, x_i * M(x) * φ_i(y^M)`. -/
theorem moment_eq_one_add_sum_X_mul_moment_conjField {A : Type*} [Fintype ι] [CommRing K]
    [Monoid A] (φ : A → K) (hφ : φ 1 = 1) (a : ι → A) :
    jointMomentSeries φ a =
      1 + ∑ i : ι, WordSeries.X i * (jointMomentSeries φ a *
        WordSeries.subst (conjField (jointRSeries φ a) i) (yField (jointMomentSeries φ a))) := by
  have hM1 : WordSeries.constantCoeff (jointMomentSeries φ a) = 1 := by simp [hφ]
  have hs := sum_X_mul_partialDeriv (jointMomentSeries φ a)
  rw [hM1, map_one] at hs
  simp_rw [partialDeriv_moment_eq_moment_mul_conjField _ φ hφ a] at hs
  exact hs.symm

/-- Centered cumulant series condition `k^{(1)}_i = 0` for all `i`, i.e., `φ_i(0) = 0`. -/
theorem conjField_constantCoeff_eq_zero_iff [Semiring K] (Kser : WordSeries ι K) :
    (∀ i : ι, WordSeries.constantCoeff (conjField Kser i) = 0) ↔
      ∀ i : ι, WordSeries.coeff (FreeMonoid.of i) Kser = 0 := by
  simp [conjField_apply]

/-- When the noncommutative random variables `a` are centered (`∀ i, φ (a i) = 0`), the
conjugate field `Φ = ∂K` has no constant part. -/
theorem conjField_jointRSeries_constantCoeff_eq_zero_of_centered {A : Type*} [CommRing K]
    [Monoid A] (φ : A → K) (a : ι → A) (ha : ∀ i : ι, φ (a i) = 0) (i : ι) :
    WordSeries.constantCoeff (conjField (jointRSeries φ a) i) = 0 := by
  rw [conjField_apply, constantCoeff_partialDeriv, ← moment_one φ a i]
  simpa [coeff_jointMomentSeries] using ha i

/-- The quadratic linear-part matrix `𝒦_{ij} := k^{(2)}_{ij} = (∂_{y_j} ∂_{y_i} K)|_0`.
Note: `(linearPart (conjField Kser)) i j = coeff (FreeMonoid.of j) (partialDeriv i Kser)
= coeff (FreeMonoid.of i * FreeMonoid.of j) Kser = k^{(2)}_{ij}`. -/
def covMatrix (Kser : WordSeries ι K) : Matrix ι ι K :=
  WordSeries.linearPart (conjField Kser)

theorem covMatrix_def (Kser : WordSeries ι K) :
    covMatrix Kser = WordSeries.linearPart (conjField Kser) := by
  rfl

@[simp]
theorem covMatrix_apply (Kser : WordSeries ι K) (i j : ι) :
    covMatrix Kser i j = WordSeries.coeff (FreeMonoid.ofList [i, j]) Kser := by
  rw [covMatrix_def, WordSeries.linearPart_apply, conjField_apply, coeff_partialDeriv]
  rfl

/-- Definition `\label{def:regular}`: a conjugate field `Φ = ∂K` is regular if and only if
`Φ` has no constant part (`∀ i, φ_i(0) = 0`, i.e., centered `k^{(1)}_i = 0`) and the covariance
matrix `𝒦 = (k^{(2)}_{ij})` is invertible (`IsUnit (covMatrix Kser)`). -/
def IsRegularConjField [Fintype ι] [DecidableEq ι] [Semiring K] (Kser : WordSeries ι K) : Prop :=
  (∀ i : ι, WordSeries.constantCoeff (conjField Kser i) = 0) ∧ IsUnit (covMatrix Kser)

theorem isRegularConjField_iff [Fintype ι] [DecidableEq ι] [Semiring K]
    (Kser : WordSeries ι K) :
    IsRegularConjField Kser ↔
      (∀ i : ι, WordSeries.constantCoeff (conjField Kser i) = 0) ∧
        IsUnit (covMatrix Kser) :=
  Iff.rfl

theorem isRegularConjField_iff_isFormalInvertible [Fintype ι] [DecidableEq ι] [CommRing K]
    (Kser : WordSeries ι K)
    (h0 : ∀ i : ι, WordSeries.constantCoeff (conjField Kser i) = 0) :
    IsRegularConjField Kser ↔ WordSeries.IsFormalInvertible (conjField Kser) := by
  rw [WordSeries.isFormalInvertible_iff_isUnit_linearPart h0, isRegularConjField_iff]
  exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨h0, hu⟩⟩

end ConjugateField

section EffectiveAction

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- Formal inverse coordinates `y_i(Φ)` of the regular conjugate field `Φ = ∂K`:
`yInPhi Kser i` expresses `y_i` as a constant-free formal word series in the variables `Φ`,
so that `subst (conjField Kser i) (yInPhi Kser) = X i` and
`subst (yInPhi Kser i) (conjField Kser) = X i`. -/
def yInPhi (Kser : WordSeries ι K) : ι → WordSeries ι K :=
  WordSeries.formalInv (conjField Kser)

theorem yInPhi_def (Kser : WordSeries ι K) :
    yInPhi Kser = WordSeries.formalInv (conjField Kser) := by
  rfl

@[simp]
theorem constantCoeff_yInPhi (Kser : WordSeries ι K) (i : ι) :
    WordSeries.constantCoeff (yInPhi Kser i) = 0 :=
  WordSeries.constantCoeff_formalInv (conjField Kser) i

theorem subst_conjField_yInPhi {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (i : ι) :
    WordSeries.subst (conjField Kser i) (yInPhi Kser) = WordSeries.X i :=
  WordSeries.subst_formalInv hreg.1 hreg.2 i

theorem subst_yInPhi_conjField {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (i : ι) :
    WordSeries.subst (yInPhi Kser i) (conjField Kser) = WordSeries.X i :=
  WordSeries.formalInv_subst hreg.1 hreg.2 i

/-- Definition `\label{Lengendre1}` / `\eqref{Legendre2}`:
given a regular conjugate field `Φ = ∂K`, the effective action `L(Φ)` (as a formal series in the
`Φ`-variables, without constant term) is defined by `L(Φ) = ∑ i, φ_i * y_i(Φ)`, equivalently
with left planar derivatives `∂_{φ_i} L(Φ) = y_i(Φ)`. -/
def effectiveAction (Kser : WordSeries ι K) : WordSeries ι K :=
  ∑ i : ι, WordSeries.X i * yInPhi Kser i

theorem effectiveAction_def (Kser : WordSeries ι K) :
    effectiveAction Kser = ∑ i : ι, WordSeries.X i * yInPhi Kser i := by
  rfl

@[simp]
theorem constantCoeff_effectiveAction (Kser : WordSeries ι K) :
    WordSeries.constantCoeff (effectiveAction Kser) = 0 := by
  simp [effectiveAction_def]

@[simp]
theorem partialDeriv_effectiveAction (Kser : WordSeries ι K) (i : ι) :
    partialDeriv i (effectiveAction Kser) = yInPhi Kser i := by
  rw [effectiveAction_def]
  have hsum : partialDeriv i (∑ j : ι, WordSeries.X j * yInPhi Kser j) =
      ∑ j : ι, partialDeriv i (WordSeries.X j * yInPhi Kser j) := by
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [sum_insert ha, ih]
  rw [hsum]
  simp_rw [partialDeriv_X_mul]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · simp

/-- The order-`k` 1PI coefficient `ℓ^{(k)}_{i₁⋯i_k} = (∂_{φ_{i_k}} ⋯ ∂_{φ_{i_1}} L)|_{Φ = 0}`
(`\eqref{Legendre2a}`). -/
def onePICoeff (Kser : WordSeries ι K) (w : List ι) : K :=
  WordSeries.constantCoeff (wordDeriv w (effectiveAction Kser))

theorem onePICoeff_def (Kser : WordSeries ι K) (w : List ι) :
    onePICoeff Kser w = WordSeries.constantCoeff (wordDeriv w (effectiveAction Kser)) := by
  rfl

theorem onePICoeff_eq_coeff (Kser : WordSeries ι K) (w : List ι) :
    onePICoeff Kser w = WordSeries.coeff (FreeMonoid.ofList w) (effectiveAction Kser) := by
  rw [onePICoeff_def, constantCoeff_wordDeriv]

theorem onePICoeff_nil (Kser : WordSeries ι K) :
    onePICoeff Kser [] = 0 := by
  simp [onePICoeff_def]

theorem onePICoeff_singleton (Kser : WordSeries ι K) (i : ι) :
    onePICoeff Kser [i] = 0 := by
  rw [onePICoeff_def, wordDeriv_cons, wordDeriv_nil, partialDeriv_effectiveAction,
    constantCoeff_yInPhi]

/-- Equivalence between the derivative formula `∂_{φ_i} L(Φ) = y_i(Φ)` and the bilinear
definition `L(Φ) = ∑ i, φ_i * y_i(Φ)` for constant-free series. -/
theorem effectiveAction_eq_iff_partialDeriv (Kser F : WordSeries ι K)
    (hF0 : WordSeries.constantCoeff F = 0) :
    F = effectiveAction Kser ↔ ∀ i : ι, partialDeriv i F = yInPhi Kser i := by
  constructor
  · rintro rfl i
    exact partialDeriv_effectiveAction Kser i
  · intro h
    apply eq_of_partialDeriv_eq
    · rw [hF0, constantCoeff_effectiveAction]
    · intro i
      rw [h i, partialDeriv_effectiveAction]

/-- Proposition `\label{prop:Legendre}` (`\eqref{Legendre3}`):
`(∂L ∘ ∂K)(y) = y`, i.e., `subst (partialDeriv i (effectiveAction Kser)) (diffField Kser) = X i`. -/
theorem legendre_L_of_K {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (i : ι) :
    WordSeries.subst (partialDeriv i (effectiveAction Kser)) (diffField Kser) =
      WordSeries.X i := by
  rw [partialDeriv_effectiveAction]
  simpa only [conjField] using subst_yInPhi_conjField hreg i

/-- Proposition `\label{prop:Legendre}` (`\eqref{Legendre4}`):
`(∂K ∘ ∂L)(Φ) = Φ`, i.e., `subst (partialDeriv i Kser) (diffField (effectiveAction Kser)) = X i`. -/
theorem legendre_K_of_L {Kser : WordSeries ι K}
    (hreg : IsRegularConjField Kser) (i : ι) :
    WordSeries.subst (partialDeriv i Kser) (diffField (effectiveAction Kser)) =
      WordSeries.X i := by
  have hdiff : diffField (effectiveAction Kser) = yInPhi Kser := by
    funext j
    rw [diffField_apply, partialDeriv_effectiveAction]
  rw [hdiff, ← conjField_apply Kser i]
  exact subst_conjField_yInPhi hreg i

/-- Equations `\eqref{Legendre5}`: `L(Φ) = ∑ i, φ_i * y_i(Φ)` and `K(y) = ∑ i, y_i * φ_i(y)`. -/
theorem effectiveAction_and_cumulant_bilinear (Kser : WordSeries ι K)
    (hK0 : WordSeries.constantCoeff Kser = 0) :
    effectiveAction Kser = ∑ i : ι, WordSeries.X i * yInPhi Kser i ∧
      Kser = ∑ i : ι, WordSeries.X i * conjField Kser i :=
  ⟨rfl, (cumulant_eq_sum_y_mul_conjField hK0).symm⟩

/-- Equation `\eqref{Legendre5a}` in `y`-variables (substituting `Φ = ∂K(y)`):
`L(Φ) + K(y) = ∑ i, (φ_i y_i + y_i φ_i)`. -/
theorem effectiveAction_add_cumulant_in_y {Kser : WordSeries ι K}
    (hK0 : WordSeries.constantCoeff Kser = 0) (hreg : IsRegularConjField Kser) :
    WordSeries.subst (effectiveAction Kser) (conjField Kser) + Kser =
      ∑ i : ι, (conjField Kser i * WordSeries.X i + WordSeries.X i * conjField Kser i) := by
  rw [effectiveAction_def, ← WordSeries.substAlgHom_apply _ hreg.1, map_sum]
  simp only [map_mul, WordSeries.substAlgHom_apply, WordSeries.subst_X hreg.1,
    subst_yInPhi_conjField hreg]
  conv_lhs =>
    rhs
    rw [← cumulant_eq_sum_y_mul_conjField hK0]
  rw [← sum_add_distrib]

/-- Equation `\eqref{Legendre5a}` in `Φ`-variables (substituting `y = ∂L(Φ)`):
`L(Φ) + K(y(Φ)) = ∑ i, (φ_i y_i(Φ) + y_i(Φ) φ_i)`. -/
theorem effectiveAction_add_cumulant_in_phi {Kser : WordSeries ι K}
    (hK0 : WordSeries.constantCoeff Kser = 0) (hreg : IsRegularConjField Kser) :
    effectiveAction Kser + WordSeries.subst Kser (yInPhi Kser) =
      ∑ i : ι, (WordSeries.X i * yInPhi Kser i + yInPhi Kser i * WordSeries.X i) := by
  have hK : WordSeries.subst Kser (yInPhi Kser) =
      ∑ i : ι, yInPhi Kser i * WordSeries.X i := by
    calc WordSeries.subst Kser (yInPhi Kser)
        = WordSeries.subst (∑ i : ι, WordSeries.X i * conjField Kser i) (yInPhi Kser) := by
            rw [cumulant_eq_sum_y_mul_conjField hK0]
      _ = ∑ i : ι, WordSeries.subst (WordSeries.X i) (yInPhi Kser) *
            WordSeries.subst (conjField Kser i) (yInPhi Kser) := by
            rw [← WordSeries.substAlgHom_apply _ (constantCoeff_yInPhi Kser), map_sum]
            simp only [map_mul, WordSeries.substAlgHom_apply]
      _ = ∑ i : ι, yInPhi Kser i * WordSeries.X i := by
            simp only [WordSeries.subst_X (constantCoeff_yInPhi Kser),
              subst_conjField_yInPhi hreg]
  rw [hK, effectiveAction_def, ← sum_add_distrib]

end EffectiveAction

/-! ### Section 6.1: 2-point and 3-point correlation function identities -/

section TwoPointIdentities

variable {ι K : Type*}

/-- Hessian (2-point connected correlation functional) `K(y)_{y_i y_j} = ∂_{y_j} ∂_{y_i} K(y)`. -/
def hessK (Kser : WordSeries ι K) (i j : ι) : WordSeries ι K :=
  partialDeriv j (partialDeriv i Kser)

theorem hessK_def (Kser : WordSeries ι K) (i j : ι) :
    hessK Kser i j = partialDeriv j (partialDeriv i Kser) := by
  rfl

/-- Hessian (2-point 1PI functional) `L(Φ)_{φ_i φ_j} = ∂_{φ_j} ∂_{φ_i} L(Φ)`. -/
def hessL [Fintype ι] [DecidableEq ι] [CommRing K] (Kser : WordSeries ι K) (i j : ι) :
    WordSeries ι K :=
  partialDeriv j (partialDeriv i (effectiveAction Kser))

theorem hessL_def [Fintype ι] [DecidableEq ι] [CommRing K] (Kser : WordSeries ι K) (i j : ι) :
    hessL Kser i j = partialDeriv j (partialDeriv i (effectiveAction Kser)) := by
  rfl

@[simp]
theorem hessL_eq_partialDeriv_yInPhi [Fintype ι] [DecidableEq ι] [CommRing K]
    (Kser : WordSeries ι K) (i j : ι) :
    hessL Kser i j = partialDeriv j (yInPhi Kser i) := by
  rw [hessL_def, partialDeriv_effectiveAction]

@[simp]
theorem constantCoeff_hessK [Semiring K] (Kser : WordSeries ι K) (i j : ι) :
    WordSeries.constantCoeff (hessK Kser i j) = covMatrix Kser i j := by
  rw [hessK_def, constantCoeff_partialDeriv, ← conjField_apply, ← WordSeries.linearPart_apply]
  rfl

theorem constantCoeff_hessL [Fintype ι] [DecidableEq ι] [CommRing K]
    (Kser : WordSeries ι K) (i j : ι) :
    WordSeries.constantCoeff (hessL Kser i j) = onePICoeff Kser [i, j] := by
  rw [hessL_def, onePICoeff_def, wordDeriv_cons, wordDeriv_cons, wordDeriv_nil]

/-- Constant-term agreement: `(K(y)_{y_l y_j})|_{y=0} = (K(y(Φ))_{y_l y_j})|_{Φ=0}`
because `y(0) = 0`. -/
theorem constantCoeff_subst_hessK_yInPhi [Fintype ι] [DecidableEq ι] [CommRing K]
    (Kser : WordSeries ι K) (i j : ι) :
    WordSeries.constantCoeff (WordSeries.subst (hessK Kser i j) (yInPhi Kser)) =
      WordSeries.constantCoeff (hessK Kser i j) := by
  rw [WordSeries.constantCoeff_subst]

/-- Equation `\eqref{matrix1}` (in `Φ`-coordinates, where `y = ∂L(Φ)`):
`∑ l, L(Φ)_{φ_l φ_j} * K(y(Φ))_{y_i y_l} = δ_{j i}`.
Derives from differentiating `φ_i(y(Φ)) = X_i` by `∂_{φ_j}` via the planar chain rule. -/
theorem hessL_mul_hessK [Fintype ι] [DecidableEq ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) (j i : ι) :
    ∑ l : ι, hessL Kser l j * WordSeries.subst (hessK Kser i l) (yInPhi Kser) =
      if j = i then 1 else 0 := by
  have hphi := congrArg (partialDeriv j) (subst_conjField_yInPhi hreg i)
  rw [partialDeriv_X, partialDeriv_subst j _ (constantCoeff_yInPhi Kser)] at hphi
  refine (Finset.sum_congr rfl fun l _ => ?_).trans hphi
  rw [hessL_eq_partialDeriv_yInPhi, conjField_apply, hessK_def]

/-- Dual version of `\eqref{matrix1}` in `y`-coordinates (`Φ = ∂K(y)`):
`∑ l, L(∂K(y))_{φ_l φ_j} * K(y)_{y_i y_l} = δ_{j i}`. -/
theorem hessL_in_y_mul_hessK [Fintype ι] [DecidableEq ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) (j i : ι) :
    ∑ l : ι, WordSeries.subst (hessL Kser l j) (conjField Kser) * hessK Kser i l =
      if j = i then 1 else 0 := by
  have h := congrArg (fun f => WordSeries.subst f (conjField Kser)) (hessL_mul_hessK hreg j i)
  rw [← WordSeries.substAlgHom_apply _ hreg.1, map_sum] at h
  simp only [map_mul, WordSeries.substAlgHom_apply] at h
  have hrhs : WordSeries.subst (if j = i then (1 : WordSeries ι K) else 0) (conjField Kser) =
      if j = i then 1 else 0 := by
    split_ifs <;> simp
  rw [hrhs] at h
  refine (Finset.sum_congr rfl fun l _ => ?_).trans h
  rw [WordSeries.subst_subst _ (constantCoeff_yInPhi Kser) hreg.1]
  have hid : (fun m => WordSeries.subst (yInPhi Kser m) (conjField Kser)) = WordSeries.X :=
    funext (subst_yInPhi_conjField hreg)
  rw [hid, WordSeries.subst_X_self]

/-- Equation `\eqref{matrix2}` (in `y`-coordinates, where `Φ = ∂K(y)`):
`∑ l, K(y)_{y_l y_j} * L(Φ(y))_{φ_i φ_l} = δ_{j i}`. -/
theorem hessK_mul_hessL [Fintype ι] [DecidableEq ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) (j i : ι) :
    ∑ l : ι, hessK Kser l j * WordSeries.subst (hessL Kser i l) (conjField Kser) =
      if j = i then 1 else 0 := by
  have hy := congrArg (partialDeriv j) (subst_yInPhi_conjField hreg i)
  rw [partialDeriv_X, partialDeriv_subst j _ hreg.1] at hy
  refine (Finset.sum_congr rfl fun l _ => ?_).trans hy
  rw [conjField_apply, hessK_def, hessL_eq_partialDeriv_yInPhi]

/-- Dual version of `\eqref{matrix2}` in `Φ`-coordinates (`y = ∂L(Φ)`):
`∑ l, K(y(Φ))_{y_l y_j} * L(Φ)_{φ_i φ_l} = δ_{j i}`. -/
theorem hessK_in_phi_mul_hessL [Fintype ι] [DecidableEq ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) (j i : ι) :
    ∑ l : ι, WordSeries.subst (hessK Kser l j) (yInPhi Kser) * hessL Kser i l =
      if j = i then 1 else 0 := by
  have h := congrArg (fun f => WordSeries.subst f (yInPhi Kser)) (hessK_mul_hessL hreg j i)
  rw [← WordSeries.substAlgHom_apply _ (constantCoeff_yInPhi Kser), map_sum] at h
  simp only [map_mul, WordSeries.substAlgHom_apply] at h
  have hrhs : WordSeries.subst (if j = i then (1 : WordSeries ι K) else 0) (yInPhi Kser) =
      if j = i then 1 else 0 := by
    split_ifs <;> simp
  rw [hrhs] at h
  refine (Finset.sum_congr rfl fun l _ => ?_).trans h
  rw [WordSeries.subst_subst _ hreg.1 (constantCoeff_yInPhi Kser)]
  have hid : (fun m => WordSeries.subst (conjField Kser m) (yInPhi Kser)) = WordSeries.X :=
    funext (subst_conjField_yInPhi hreg)
  rw [hid, WordSeries.subst_X_self]

/-- Equation `\eqref{matrix1bis}`: at the origin `0`, `𝒦 * ℒ = 1` and `ℒ * 𝒦 = 1`, where
`𝒦_{i l} = K(0)_{y_i y_l} = k^{(2)}_{i l}` and `ℒ_{l j} = L(0)_{φ_l φ_j} = ℓ^{(2)}_{l j}`.
Hence `ℒ = 𝒦⁻¹`. -/
def onePIMatrix [Fintype ι] [DecidableEq ι] [CommRing K] (Kser : WordSeries ι K) : Matrix ι ι K :=
  Matrix.of fun l j => onePICoeff Kser [l, j]

theorem onePIMatrix_def [Fintype ι] [DecidableEq ι] [CommRing K] (Kser : WordSeries ι K) :
    onePIMatrix Kser = Matrix.of fun l j => onePICoeff Kser [l, j] := by
  rfl

@[simp]
theorem onePIMatrix_apply [Fintype ι] [DecidableEq ι] [CommRing K]
    (Kser : WordSeries ι K) (l j : ι) :
    onePIMatrix Kser l j = onePICoeff Kser [l, j] := by
  rfl

theorem covMatrix_mul_onePIMatrix [Fintype ι] [DecidableEq ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    covMatrix Kser * onePIMatrix Kser = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h0 := congrArg WordSeries.constantCoeff (hessL_mul_hessK hreg j i)
  rw [map_sum] at h0
  simp only [map_mul, constantCoeff_hessL, constantCoeff_subst_hessK_yInPhi,
    constantCoeff_hessK] at h0
  have hkr : WordSeries.constantCoeff (if j = i then (1 : WordSeries ι K) else 0) =
      if i = j then 1 else 0 := by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [hkr] at h0
  refine (Finset.sum_congr rfl fun l _ => ?_).trans h0
  rw [onePIMatrix_apply, mul_comm]

theorem onePIMatrix_mul_covMatrix [Fintype ι] [DecidableEq ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    onePIMatrix Kser * covMatrix Kser = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h0 := congrArg WordSeries.constantCoeff (hessK_mul_hessL hreg j i)
  rw [map_sum] at h0
  simp only [map_mul, constantCoeff_hessK, WordSeries.constantCoeff_subst,
    constantCoeff_hessL] at h0
  have hkr : WordSeries.constantCoeff (if j = i then (1 : WordSeries ι K) else 0) =
      if i = j then 1 else 0 := by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [hkr] at h0
  refine (Finset.sum_congr rfl fun l _ => ?_).trans h0
  rw [onePIMatrix_apply, mul_comm]

theorem onePIMatrix_eq_inv_covMatrix [Fintype ι] [DecidableEq ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) :
    onePIMatrix Kser = (covMatrix Kser)⁻¹ :=
  Matrix.inv_eq_right_inv (covMatrix_mul_onePIMatrix hreg) |>.symm

/-- Equation `\eqref{3point}`:
`∂/∂φ_k (K(y(Φ))_{y_p y_j}) = - ∑ i l, K(0)_{y_l y_j} • L(Φ)_{φ_i φ_l φ_k} * K(y(Φ))_{y_p y_i}`. -/
theorem partialDeriv_phi_hessK [Fintype ι] [DecidableEq ι] [CommRing K]
    {Kser : WordSeries ι K} (hreg : IsRegularConjField Kser) (p j k : ι) :
    partialDeriv k (WordSeries.subst (hessK Kser p j) (yInPhi Kser)) =
      - ∑ i : ι, ∑ l : ι,
        WordSeries.C (covMatrix Kser l j) *
          (partialDeriv k (hessL Kser i l) * WordSeries.subst (hessK Kser p i) (yInPhi Kser)) := by
  have h0 : ∀ i : ι, partialDeriv k
      (∑ l : ι, WordSeries.subst (hessK Kser l j) (yInPhi Kser) * hessL Kser i l) =
      partialDeriv k (if j = i then (1 : WordSeries ι K) else 0) :=
    fun i => congrArg (partialDeriv k) (hessK_in_phi_mul_hessL hreg j i)
  have hkr : ∀ i : ι,
      partialDeriv k (if j = i then (1 : WordSeries ι K) else 0) = 0 := fun i => by
    split_ifs <;> simp
  have h_eq : ∀ i : ι,
      (∑ l : ι, partialDeriv k (WordSeries.subst (hessK Kser l j) (yInPhi Kser)) * hessL Kser i l) +
        ∑ l : ι, WordSeries.C (covMatrix Kser l j) * partialDeriv k (hessL Kser i l) = 0 := by
    intro i
    have hhi := h0 i
    rw [hkr i] at hhi
    have hsum : partialDeriv k
        (∑ l : ι, WordSeries.subst (hessK Kser l j) (yInPhi Kser) * hessL Kser i l) =
        ∑ l : ι,
          partialDeriv k (WordSeries.subst (hessK Kser l j) (yInPhi Kser) * hessL Kser i l) := by
      induction (univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha, partialDeriv_add]
        congr 1
    rw [hsum] at hhi
    simp_rw [partialDeriv_mul, constantCoeff_subst_hessK_yInPhi, constantCoeff_hessK,
      sum_add_distrib] at hhi
    exact hhi
  have h_mul : ∀ i : ι,
      (∑ l : ι, partialDeriv k (WordSeries.subst (hessK Kser l j) (yInPhi Kser)) * hessL Kser i l) *
          WordSeries.subst (hessK Kser p i) (yInPhi Kser) =
        - (∑ l : ι, WordSeries.C (covMatrix Kser l j) * partialDeriv k (hessL Kser i l)) *
            WordSeries.subst (hessK Kser p i) (yInPhi Kser) := by
    intro i
    have h := eq_neg_of_add_eq_zero_left (h_eq i)
    rw [h]
  have hsum_i := Finset.sum_congr rfl (fun i (_ : i ∈ (univ : Finset ι)) => h_mul i)
  have hLHS : (∑ i : ι,
      (∑ l : ι, partialDeriv k (WordSeries.subst (hessK Kser l j) (yInPhi Kser)) * hessL Kser i l) *
        WordSeries.subst (hessK Kser p i) (yInPhi Kser)) =
      partialDeriv k (WordSeries.subst (hessK Kser p j) (yInPhi Kser)) := by
    simp_rw [sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ l : ι,
        (∑ i : ι,
          partialDeriv k (WordSeries.subst (hessK Kser l j) (yInPhi Kser)) *
            (hessL Kser i l * WordSeries.subst (hessK Kser p i) (yInPhi Kser))) =
        partialDeriv k (WordSeries.subst (hessK Kser l j) (yInPhi Kser)) *
          (if l = p then 1 else 0) := fun l => by
      rw [← mul_sum, hessL_mul_hessK hreg l p]
    simp_rw [hinner]
    rw [Finset.sum_eq_single p]
    · simp
    · intro l _ hlp; simp [hlp]
    · simp
  rw [hLHS] at hsum_i
  rw [hsum_i]
  simp_rw [neg_mul, sum_neg_distrib, sum_mul, mul_assoc]

end TwoPointIdentities

end Papers.arxiv_2305_08871
