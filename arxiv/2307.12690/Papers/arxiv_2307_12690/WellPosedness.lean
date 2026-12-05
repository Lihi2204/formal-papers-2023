module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Keddi, Aicha Nemsi, Abdelfeteh Fareh,
   "On the stability of a double porous elastic system with visco-porous dampings",
   arXiv:2307.12690, https://arxiv.org/abs/2307.12690. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12690.Resolvent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Lumer–Phillips Generation and Well-Posedness (Theorem 1)

This module extends the zero resolvent (`0 ∈ ρ(𝒜)`) to `(0, λ₀)` via Neumann series to prove
m-dissipativity and density of `D(𝒜)` in `ℋ`, constructs the contraction $C_0$-semigroup
`S(t) = e^{t𝒜}` via the Lumer–Phillips theorem, proves Theorem 1 — existence,
uniqueness, and space-time component regularities $C([0,\infty); H^1) \cap C^1([0,\infty); L^2)$
(weak) and $C([0,\infty); H^2) \cap C^1([0,\infty); H^1) \cap C^2([0,\infty); L^2)$ (strong) —
and derives $E'(t) = \langle \mathcal{A} U(t), U(t) \rangle_{\mathcal{H}}$.

## Main declarations

* `isMDissipative_doublePorousOperator`, `dense_operatorDomain`: m-dissipativity via Neumann
  series and density of `D(𝒜)` in `ℋ`.
* `doublePorousSemigroup`, `doublePorousSemigroup_generator_eq`: contraction semigroup generated
  by `𝒜` via Lumer–Phillips.
* `wellPosedness_weak`, `wellPosedness_weak_unique`, `wellPosedness_weak_eq_orbit`,
  `wellPosedness_weak_existsUnique`, `wellPosedness_weak_regularity`: Theorem 1
  weak-solution existence, uniqueness, and $C([0,\infty); H^1) \cap C^1([0,\infty); L^2)$
  component regularity.
* `wellPosedness_strong`, `wellPosedness_strong_unique`, `wellPosedness_strong_eq_orbit`,
  `wellPosedness_strong_existsUnique`, `wellPosedness_strong_regularity`: Theorem 1
  strong-solution existence, uniqueness, and
  $C([0,\infty); H^2) \cap C^1([0,\infty); H^1) \cap C^2([0,\infty); L^2)$ regularity.
* `energy_hasDerivWithinAt_eq`: time derivative of `E(S(t) U₀)` for `U₀ ∈ D(𝒜)`.

## Source correspondence

* `main.tex` (`arXiv:2307.12690`):
  - Section 2 (`\label{B1}`, lines 456–485) — `energy_hasDerivWithinAt_eq`.
  - Section 2 (`\label{TH1}`, Remark 2, lines 603–628, 818–848) —
    `isMDissipative_doublePorousOperator`, `doublePorousSemigroup`, `wellPosedness_weak*`,
    `wellPosedness_strong*`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_12690

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Real Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- The operator `𝒜` is m-dissipative on `ℋ` via Neumann-series resolvent extension from `0`
(Section 2, lines 818–823). -/
theorem isMDissipative_doublePorousOperator (p : DoublePorousParams) :
    TauCeti.Semigroups.IsMDissipative (doublePorousOperator p) := by
  have h0 : (0 : ℝ) ∈ LinearPMap.resolventSet (doublePorousOperator p) :=
    zero_mem_resolventSet_doublePorousOperator p
  set normR0 : ℝ := ‖LinearPMap.resolvent (doublePorousOperator p) (0 : ℝ)‖
  set lam : ℝ := 1 / (2 * (normR0 + 1))
  have hlam : 0 < lam := by positivity
  have hlt : ‖lam - (0 : ℝ)‖ * normR0 < 1 := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hlam]
    dsimp only [lam]
    have hden : 0 < 2 * (normR0 + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hden]
    linarith only [norm_nonneg (LinearPMap.resolvent (doublePorousOperator p) (0 : ℝ))]
  have hlam_res : lam ∈ LinearPMap.resolventSet (doublePorousOperator p) :=
    TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one h0 hlt
  obtain ⟨Rlam, hRlam⟩ := LinearPMap.mem_resolventSet_iff.mp hlam_res
  exact (isDissipative_doublePorousOperator p).isMDissipative hlam
    ((LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub).mp hRlam).1

/-- The operator domain `D(𝒜)` is dense in the energy Hilbert space `ℋ` (Lumer–Phillips
hypothesis, line 574). -/
theorem dense_operatorDomain (p : DoublePorousParams) :
    Dense ((doublePorousOperator p).domain : Set (EnergyState p)) := by
  have hmd := isMDissipative_doublePorousOperator p
  have hdiss := isDissipative_doublePorousOperator p
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos] at hdiss
  have horth : (doublePorousOperator p).domainᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro Z hZ
    rw [Submodule.mem_bot]
    obtain ⟨U, hU⟩ := hmd.smul_sub_surjective zero_lt_one Z
    dsimp only at hU
    rw [one_smul] at hU
    have hperp : ⟪(U : EnergyState p), Z⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ Z).mp hZ (U : EnergyState p) U.2
    rw [← hU, inner_sub_right, real_inner_self_eq_norm_sq] at hperp
    have hnonpos := hdiss U
    rw [real_inner_comm] at hnonpos
    have hsq : ‖(U : EnergyState p)‖ ^ 2 ≤ 0 := by linarith only [hperp, hnonpos]
    have hU0 : (U : EnergyState p) = 0 := norm_le_zero_iff.mp
      (le_of_pow_le_pow_left₀ two_ne_zero (le_refl 0) (by simpa using hsq))
    have hU_sub : U = 0 := Subtype.ext hU0
    rw [← hU, hU_sub, (doublePorousOperator p).map_zero, Submodule.coe_zero, sub_zero]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr horth)

/-- The $C_0$-semigroup of contractions `{S(t) ; t ≥ 0}` on `ℋ` generated by `𝒜` via the
Lumer–Phillips theorem (Section 2, lines 823–825). -/
def doublePorousSemigroup (p : DoublePorousParams) :
    TauCeti.Semigroups.ContractionSemigroup (EnergyState p) :=
  ((isMDissipative_doublePorousOperator p).exists_contractionSemigroup_generator_eq
    (dense_operatorDomain p)).choose

theorem doublePorousSemigroup_generator_eq (p : DoublePorousParams) :
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.generator =
      doublePorousOperator p :=
  ((isMDissipative_doublePorousOperator p).exists_contractionSemigroup_generator_eq
    (dense_operatorDomain p)).choose_spec

/-- **Theorem 1 (`\label{TH1}`, weak mild existence, lines 603–615)**: for every initial state
`U₀ ∈ ℋ`, the semigroup orbit `t ↦ S(t) U₀` is a mild solution of `U_t = 𝒜 U`, `U(0) = U₀`
(uniqueness and component $C([0,\infty); H^1) \cap C^1([0,\infty); L^2)$ regularity are proved in
`wellPosedness_weak_unique` and `wellPosedness_weak_regularity`). -/
theorem wellPosedness_weak (p : DoublePorousParams) (U₀ : EnergyState p) :
    TauCeti.Semigroups.IsMildSolution (doublePorousOperator p) U₀
      (fun t ↦ (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀) := by
  rw [← doublePorousSemigroup_generator_eq p]
  exact (doublePorousSemigroup p).toStronglyContinuousSemigroup.isMildSolution_realOperator U₀

/-- **Theorem 1 (`\label{TH1}`, weak uniqueness, lines 605–606, 823–825)**: any two mild
solutions of `U_t = 𝒜 U` with the same initial state `U₀ ∈ ℋ` agree on `[0, ∞)`. -/
theorem wellPosedness_weak_unique (p : DoublePorousParams) (U₀ : EnergyState p)
    {U V : ℝ → EnergyState p}
    (hU : TauCeti.Semigroups.IsMildSolution (doublePorousOperator p) U₀ U)
    (hV : TauCeti.Semigroups.IsMildSolution (doublePorousOperator p) U₀ V) :
    Set.EqOn U V (Set.Ici 0) := by
  rw [← doublePorousSemigroup_generator_eq p] at hU hV
  exact hU.unique hV

/-- Every mild solution of `U_t = 𝒜 U`, `U(0) = U₀` equals `S(t) U₀` for all `t ≥ 0`. -/
theorem wellPosedness_weak_eq_orbit (p : DoublePorousParams) (U₀ : EnergyState p)
    {U : ℝ → EnergyState p}
    (hU : TauCeti.Semigroups.IsMildSolution (doublePorousOperator p) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    U t = (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀ := by
  rw [← doublePorousSemigroup_generator_eq p] at hU
  exact hU.eq_realOperator ht

/-- **Theorem 1 (`\label{TH1}`, weak existence and uniqueness)**: for every `U₀ ∈ ℋ`, there
exists a unique mild trajectory on `[0, ∞)` satisfying `U_t = 𝒜 U`, `U(0) = U₀`. -/
theorem wellPosedness_weak_existsUnique (p : DoublePorousParams) (U₀ : EnergyState p) :
    ∃! U : Set.Ici (0 : ℝ) → EnergyState p,
      ∃ Uext : ℝ → EnergyState p, (∀ t : Set.Ici (0 : ℝ), U t = Uext t.1) ∧
        TauCeti.Semigroups.IsMildSolution (doublePorousOperator p) U₀ Uext := by
  refine ⟨fun t ↦ (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t.1 U₀,
    ⟨_, fun _ ↦ rfl, wellPosedness_weak p U₀⟩, ?_⟩
  rintro U ⟨Uext, hUeq, hUmild⟩
  ext1 t
  rw [hUeq t]
  exact wellPosedness_weak_eq_orbit p U₀ hUmild t.2

private lemma isClassicalSolution_congr_op {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X →ₗ.[ℝ] X} (h : A = B) {x : X} {u : ℝ → X}
    (hu : TauCeti.Semigroups.IsClassicalSolution A x u) :
    TauCeti.Semigroups.IsClassicalSolution B x u := by
  subst h
  exact hu

private lemma generator_apply_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X →ₗ.[ℝ] X} (h : A = B) {x : X} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h
  rfl

/-- **Theorem 1 (`\label{TH1}`, strong classical existence, lines 616–628 & Remark 2)**: for
every `U₀ ∈ D(𝒜)`, `t ↦ S(t) U₀` is a classical `C¹([0, ∞); ℋ) ∩ C([0, ∞); D(𝒜))` solution of
`U_t = 𝒜 U`, `U(0) = U₀` (uniqueness and `H^2`/`C^1`/`C^2` component regularities are proved in
`wellPosedness_strong_unique` and `wellPosedness_strong_regularity`). -/
theorem wellPosedness_strong (p : DoublePorousParams) (U₀ : (doublePorousOperator p).domain) :
    TauCeti.Semigroups.IsClassicalSolution (doublePorousOperator p) (U₀ : EnergyState p)
      (fun t ↦ (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t
        (U₀ : EnergyState p)) := by
  have hdom : (U₀ : EnergyState p) ∈
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.domain := by
    rw [← (doublePorousSemigroup p).toStronglyContinuousSemigroup.generator_domain,
      doublePorousSemigroup_generator_eq p]
    exact U₀.2
  exact isClassicalSolution_congr_op (doublePorousSemigroup_generator_eq p)
    ((doublePorousSemigroup p).toStronglyContinuousSemigroup.isClassicalSolution_realOperator
      ⟨(U₀ : EnergyState p), hdom⟩)

/-- **Theorem 1 (`\label{TH1}`, strong uniqueness, lines 616–628)**: any two classical solutions
of `U_t = 𝒜 U` with the same initial state `U₀ ∈ ℋ` agree on `[0, ∞)`. -/
theorem wellPosedness_strong_unique (p : DoublePorousParams) (U₀ : EnergyState p)
    {U V : ℝ → EnergyState p}
    (hU : TauCeti.Semigroups.IsClassicalSolution (doublePorousOperator p) U₀ U)
    (hV : TauCeti.Semigroups.IsClassicalSolution (doublePorousOperator p) U₀ V) :
    Set.EqOn U V (Set.Ici 0) := by
  rw [← doublePorousSemigroup_generator_eq p] at hU hV
  exact hU.unique hV

/-- Every classical solution of `U_t = 𝒜 U`, `U(0) = U₀` equals `S(t) U₀` for all `t ≥ 0`. -/
theorem wellPosedness_strong_eq_orbit (p : DoublePorousParams) (U₀ : EnergyState p)
    {U : ℝ → EnergyState p}
    (hU : TauCeti.Semigroups.IsClassicalSolution (doublePorousOperator p) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    U t = (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀ := by
  rw [← doublePorousSemigroup_generator_eq p] at hU
  exact hU.eq_realOperator ht

/-- **Theorem 1 (`\label{TH1}`, strong existence and uniqueness)**: for every `U₀ ∈ D(𝒜)`,
there exists a unique classical trajectory on `[0, ∞)` satisfying `U_t = 𝒜 U`, `U(0) = U₀`. -/
theorem wellPosedness_strong_existsUnique (p : DoublePorousParams)
    (U₀ : (doublePorousOperator p).domain) :
    ∃! U : Set.Ici (0 : ℝ) → EnergyState p,
      ∃ Uext : ℝ → EnergyState p, (∀ t : Set.Ici (0 : ℝ), U t = Uext t.1) ∧
        TauCeti.Semigroups.IsClassicalSolution (doublePorousOperator p) (U₀ : EnergyState p)
          Uext := by
  refine ⟨fun t ↦ (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t.1
      (U₀ : EnergyState p),
    ⟨_, fun _ ↦ rfl, wellPosedness_strong p U₀⟩, ?_⟩
  rintro U ⟨Uext, hUeq, hUclass⟩
  ext1 t
  rw [hUeq t]
  exact wellPosedness_strong_eq_orbit p (U₀ : EnergyState p) hUclass t.2

private def energyProdL (p : DoublePorousParams) : EnergyState p →L[ℝ] EnergyProd :=
  LinearMap.mkContinuous
    { toFun := EnergyState.toProd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (EnergyState.exists_norm_equiv p).choose
    (fun U ↦ ((EnergyState.exists_norm_equiv p).choose_spec.choose_spec.2.2 U).1)

private def energyUL (p : DoublePorousParams) : EnergyState p →L[ℝ] H10Pi :=
  (ContinuousLinearMap.fst ℝ H10Pi _).comp (energyProdL p)

private def energyVL (p : DoublePorousParams) : EnergyState p →L[ℝ] L2Pi :=
  (ContinuousLinearMap.fst ℝ L2Pi _).comp
    ((ContinuousLinearMap.snd ℝ H10Pi _).comp (energyProdL p))

private def energyPhiL (p : DoublePorousParams) : EnergyState p →L[ℝ] H1StarPi :=
  (ContinuousLinearMap.fst ℝ H1StarPi _).comp
    ((ContinuousLinearMap.snd ℝ L2Pi _).comp
      ((ContinuousLinearMap.snd ℝ H10Pi _).comp (energyProdL p)))

private def energyPhiVelL (p : DoublePorousParams) : EnergyState p →L[ℝ] L2StarPi :=
  (ContinuousLinearMap.fst ℝ L2StarPi _).comp
    ((ContinuousLinearMap.snd ℝ H1StarPi _).comp
      ((ContinuousLinearMap.snd ℝ L2Pi _).comp
        ((ContinuousLinearMap.snd ℝ H10Pi _).comp (energyProdL p))))

private def energyPsiL (p : DoublePorousParams) : EnergyState p →L[ℝ] H1StarPi :=
  (ContinuousLinearMap.fst ℝ H1StarPi _).comp
    ((ContinuousLinearMap.snd ℝ L2StarPi _).comp
      ((ContinuousLinearMap.snd ℝ H1StarPi _).comp
        ((ContinuousLinearMap.snd ℝ L2Pi _).comp
          ((ContinuousLinearMap.snd ℝ H10Pi _).comp (energyProdL p)))))

private def energyPsiVelL (p : DoublePorousParams) : EnergyState p →L[ℝ] L2StarPi :=
  (ContinuousLinearMap.snd ℝ H1StarPi _).comp
    ((ContinuousLinearMap.snd ℝ L2StarPi _).comp
      ((ContinuousLinearMap.snd ℝ H1StarPi _).comp
        ((ContinuousLinearMap.snd ℝ L2Pi _).comp
          ((ContinuousLinearMap.snd ℝ H10Pi _).comp (energyProdL p)))))

private lemma energyProdL_apply (p : DoublePorousParams) (E : EnergyState p) :
    energyProdL p E = E.toProd := rfl

private lemma energyUL_apply (p : DoublePorousParams) (E : EnergyState p) :
    energyUL p E = E.toProd.u := (EnergyProd.u_def _).symm

private lemma energyVL_apply (p : DoublePorousParams) (E : EnergyState p) :
    energyVL p E = E.toProd.v := (EnergyProd.v_def _).symm

private lemma energyPhiL_apply (p : DoublePorousParams) (E : EnergyState p) :
    energyPhiL p E = E.toProd.phi := (EnergyProd.phi_def _).symm

private lemma energyPhiVelL_apply (p : DoublePorousParams) (E : EnergyState p) :
    energyPhiVelL p E = E.toProd.phiVel := (EnergyProd.phiVel_def _).symm

private lemma energyPsiL_apply (p : DoublePorousParams) (E : EnergyState p) :
    energyPsiL p E = E.toProd.psi := (EnergyProd.psi_def _).symm

private lemma energyPsiVelL_apply (p : DoublePorousParams) (E : EnergyState p) :
    energyPsiVelL p E = E.toProd.psiVel := (EnergyProd.psiVel_def _).symm

private lemma integral_hasDerivWithinAt_Ici {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {g : ℝ → Y} (hg : ContinuousOn g (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Set.Ici 0) t := by
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.mono (Set.uIcc_of_le ht ▸ Set.Icc_subset_Ici_self)).intervalIntegrable
  rcases ht.eq_or_lt with rfl | ht
  · exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0) ((hg 0 self_mem_Ici).mono Set.Ioi_subset_Ici_self)
  · exact (intervalIntegral.integral_hasDerivAt_right hint
      ((hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      ((hg t ht.le).continuousAt (Ici_mem_nhds ht))).hasDerivWithinAt

private lemma contDiffOn_one_Ici_of_hasDerivWithinAt {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f f' : ℝ → Y}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf' : ContinuousOn f' (Set.Ici 0)) :
    ContDiffOn ℝ 1 f (Set.Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hf t ht).differentiableWithinAt, hf'.congr fun t ht ↦ ?_⟩
  exact (hf t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma contDiffOn_two_Ici_of_hasDerivWithinAt {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f f' f'' : ℝ → Y}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf' : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f' (f'' t) (Set.Ici 0) t)
    (hf'' : ContinuousOn f'' (Set.Ici 0)) :
    ContDiffOn ℝ 2 f (Set.Ici 0) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hf t ht).differentiableWithinAt, by simp, ?_⟩
  exact (contDiffOn_one_Ici_of_hasDerivWithinAt hf' hf'').congr fun t ht ↦
    (hf t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma weak_integral_data (p : DoublePorousParams) (U₀ : EnergyState p)
    {s : ℝ} (hs : 0 ≤ s) :
    let U : ℝ → EnergyState p := fun r ↦
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator r U₀
    ∃ d : OperatorDomainData,
      domainLift p d = ∫ r in Set.Ioc 0 s, U r ∧
      operatorFormula p d = U s - U₀ ∧
      Integrable U (volume.restrict (Set.Ioc 0 s)) := by
  let U : ℝ → EnergyState p := fun r ↦
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator r U₀
  have hmild := wellPosedness_weak p U₀
  have hcont : ContinuousOn U (Set.Ici 0) := hmild.continuousOn
  have hs_mem := hmild.integral_mem_domain hs
  have hs_map := hmild.map_integral_eq_sub hs
  obtain ⟨d, hd⟩ := exists_operatorDomainMk_eq p ⟨∫ r in Set.Ioc 0 s, U r, hs_mem⟩
  refine ⟨d, ?_, ?_, ?_⟩
  · exact (operatorDomainMk_coe p d).symm.trans (congrArg Subtype.val hd.symm)
  · rw [← doublePorousOperator_apply_domainLift p d, ← hd]
    exact hs_map
  · exact ((hcont.mono (Set.uIcc_of_le hs ▸ Set.Icc_subset_Ici_self)).intervalIntegrable).1

private lemma weak_integral_u (p : DoublePorousParams) (U₀ : EnergyState p)
    {s : ℝ} (hs : 0 ≤ s) :
    let U : ℝ → EnergyState p := fun r ↦
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator r U₀
    h10ValL (U s).toProd.u = h10ValL U₀.toProd.u + ∫ r in (0 : ℝ)..s, (U r).toProd.v := by
  let U : ℝ → EnergyState p := fun r ↦
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator r U₀
  obtain ⟨d, hdl, hof, hint⟩ := weak_integral_data p U₀ hs
  have h_u := congrArg (energyUL p) hof
  rw [energyUL_apply, operatorFormula_u, ContinuousLinearMap.map_sub,
    energyUL_apply, energyUL_apply] at h_u
  have h_v := congrArg (energyVL p) hdl
  rw [energyVL_apply, domainLift_v, ← (energyVL p).integral_comp_comm hint] at h_v
  have h_eq : (∫ x in Set.Ioc 0 s, (energyVL p) (U x)) = ∫ r in (0 : ℝ)..s, (U r).toProd.v := by
    rw [← intervalIntegral.integral_of_le hs]
    exact intervalIntegral.integral_congr fun x _ ↦ energyVL_apply p (U x)
  rw [h_eq] at h_v
  have hval := congrArg h10ValL h_u
  rw [ContinuousLinearMap.map_sub, h_v] at hval
  exact eq_add_of_sub_eq' hval.symm

private lemma weak_integral_phi (p : DoublePorousParams) (U₀ : EnergyState p)
    {s : ℝ} (hs : 0 ≤ s) :
    let U : ℝ → EnergyState p := fun r ↦
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator r U₀
    h1StarValL (U s).toProd.phi =
      h1StarValL U₀.toProd.phi + ∫ r in (0 : ℝ)..s, (U r).toProd.phiVel := by
  let U : ℝ → EnergyState p := fun r ↦
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator r U₀
  obtain ⟨d, hdl, hof, hint⟩ := weak_integral_data p U₀ hs
  have h_phi := congrArg (energyPhiL p) hof
  rw [energyPhiL_apply, operatorFormula_phi, ContinuousLinearMap.map_sub,
    energyPhiL_apply, energyPhiL_apply] at h_phi
  have h_pv := congrArg (energyPhiVelL p) hdl
  rw [energyPhiVelL_apply, domainLift_phiVel,
    ← (energyPhiVelL p).integral_comp_comm hint] at h_pv
  have h_eq : (∫ x in Set.Ioc 0 s, (energyPhiVelL p) (U x)) =
      ∫ r in (0 : ℝ)..s, (U r).toProd.phiVel := by
    rw [← intervalIntegral.integral_of_le hs]
    exact intervalIntegral.integral_congr fun x _ ↦ energyPhiVelL_apply p (U x)
  rw [h_eq] at h_pv
  have hval := congrArg h1StarValL h_phi
  rw [ContinuousLinearMap.map_sub, h_pv] at hval
  exact eq_add_of_sub_eq' hval.symm

private lemma weak_integral_psi (p : DoublePorousParams) (U₀ : EnergyState p)
    {s : ℝ} (hs : 0 ≤ s) :
    let U : ℝ → EnergyState p := fun r ↦
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator r U₀
    h1StarValL (U s).toProd.psi =
      h1StarValL U₀.toProd.psi + ∫ r in (0 : ℝ)..s, (U r).toProd.psiVel := by
  let U : ℝ → EnergyState p := fun r ↦
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator r U₀
  obtain ⟨d, hdl, hof, hint⟩ := weak_integral_data p U₀ hs
  have h_psi := congrArg (energyPsiL p) hof
  rw [energyPsiL_apply, operatorFormula_psi, ContinuousLinearMap.map_sub,
    energyPsiL_apply, energyPsiL_apply] at h_psi
  have h_wv := congrArg (energyPsiVelL p) hdl
  rw [energyPsiVelL_apply, domainLift_psiVel,
    ← (energyPsiVelL p).integral_comp_comm hint] at h_wv
  have h_eq : (∫ x in Set.Ioc 0 s, (energyPsiVelL p) (U x)) =
      ∫ r in (0 : ℝ)..s, (U r).toProd.psiVel := by
    rw [← intervalIntegral.integral_of_le hs]
    exact intervalIntegral.integral_congr fun x _ ↦ energyPsiVelL_apply p (U x)
  rw [h_eq] at h_wv
  have hval := congrArg h1StarValL h_psi
  rw [ContinuousLinearMap.map_sub, h_wv] at hval
  exact eq_add_of_sub_eq' hval.symm

/-- For every mild solution `U₀ ∈ ℋ`, the `L²`/`L²_*` values of `(u, φ, ψ)` are differentiable
within `[0, ∞)` with derivatives equal to the velocity components `(v, ϕ, w)`. -/
theorem wellPosedness_weak_hasDerivWithinAt (p : DoublePorousParams) (U₀ : EnergyState p)
    {t : ℝ} (ht : 0 ≤ t) :
    let U : ℝ → EnergyState p := fun s ↦
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator s U₀
    HasDerivWithinAt (fun s ↦ h10ValL (U s).toProd.u) (U t).toProd.v (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ h1StarValL (U s).toProd.phi) (U t).toProd.phiVel (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ h1StarValL (U s).toProd.psi) (U t).toProd.psiVel
      (Set.Ici 0) t := by
  let U : ℝ → EnergyState p := fun s ↦
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator s U₀
  have hcont : ContinuousOn U (Set.Ici 0) := (wellPosedness_weak p U₀).continuousOn
  have hcv : ContinuousOn (fun s ↦ (U s).toProd.v) (Set.Ici 0) :=
    ((energyVL p).continuous.comp_continuousOn hcont).congr fun s _ ↦ (energyVL_apply p (U s)).symm
  have hcp : ContinuousOn (fun s ↦ (U s).toProd.phiVel) (Set.Ici 0) :=
    ((energyPhiVelL p).continuous.comp_continuousOn hcont).congr fun s _ ↦
      (energyPhiVelL_apply p (U s)).symm
  have hcw : ContinuousOn (fun s ↦ (U s).toProd.psiVel) (Set.Ici 0) :=
    ((energyPsiVelL p).continuous.comp_continuousOn hcont).congr fun s _ ↦
      (energyPsiVelL_apply p (U s)).symm
  refine ⟨?_, ?_, ?_⟩
  · exact ((integral_hasDerivWithinAt_Ici hcv ht).const_add (h10ValL U₀.toProd.u)).congr
      (fun s hs ↦ weak_integral_u p U₀ hs) (weak_integral_u p U₀ ht)
  · exact ((integral_hasDerivWithinAt_Ici hcp ht).const_add (h1StarValL U₀.toProd.phi)).congr
      (fun s hs ↦ weak_integral_phi p U₀ hs) (weak_integral_phi p U₀ ht)
  · exact ((integral_hasDerivWithinAt_Ici hcw ht).const_add (h1StarValL U₀.toProd.psi)).congr
      (fun s hs ↦ weak_integral_psi p U₀ hs) (weak_integral_psi p U₀ ht)

/-- **Theorem 1 (`\label{TH1}`, weak component regularity, lines 608–615)**: for any `U₀ ∈ ℋ`,
the mild solution components satisfy `u ∈ C([0, ∞); H¹₀) ∩ C¹([0, ∞); L²)` and
`φ, ψ ∈ C([0, ∞); H¹_*) ∩ C¹([0, ∞); L²_*)`. -/
theorem wellPosedness_weak_regularity (p : DoublePorousParams) (U₀ : EnergyState p) :
    let U : ℝ → EnergyState p := fun t ↦
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀
    ContinuousOn (fun t ↦ (U t).toProd.u) (Set.Ici 0) ∧
    ContDiffOn ℝ 1 (fun t ↦ h10ValL (U t).toProd.u) (Set.Ici 0) ∧
    ContinuousOn (fun t ↦ (U t).toProd.phi) (Set.Ici 0) ∧
    ContDiffOn ℝ 1 (fun t ↦ h1StarValL (U t).toProd.phi) (Set.Ici 0) ∧
    ContinuousOn (fun t ↦ (U t).toProd.psi) (Set.Ici 0) ∧
    ContDiffOn ℝ 1 (fun t ↦ h1StarValL (U t).toProd.psi) (Set.Ici 0) := by
  let U : ℝ → EnergyState p := fun t ↦
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t U₀
  have hcont : ContinuousOn U (Set.Ici 0) := (wellPosedness_weak p U₀).continuousOn
  refine ⟨((energyUL p).continuous.comp_continuousOn hcont).congr fun s _ ↦
      (energyUL_apply p (U s)).symm,
    contDiffOn_one_Ici_of_hasDerivWithinAt
      (fun t ht ↦ (wellPosedness_weak_hasDerivWithinAt p U₀ ht).1)
      (((energyVL p).continuous.comp_continuousOn hcont).congr fun s _ ↦
        (energyVL_apply p (U s)).symm),
    ((energyPhiL p).continuous.comp_continuousOn hcont).congr fun s _ ↦
      (energyPhiL_apply p (U s)).symm,
    contDiffOn_one_Ici_of_hasDerivWithinAt
      (fun t ht ↦ (wellPosedness_weak_hasDerivWithinAt p U₀ ht).2.1)
      (((energyPhiVelL p).continuous.comp_continuousOn hcont).congr fun s _ ↦
        (energyPhiVelL_apply p (U s)).symm),
    ((energyPsiL p).continuous.comp_continuousOn hcont).congr fun s _ ↦
      (energyPsiL_apply p (U s)).symm,
    contDiffOn_one_Ici_of_hasDerivWithinAt
      (fun t ht ↦ (wellPosedness_weak_hasDerivWithinAt p U₀ ht).2.2)
      (((energyPsiVelL p).continuous.comp_continuousOn hcont).congr fun s _ ↦
        (energyPsiVelL_apply p (U s)).symm)⟩

private def realToCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.lsmul ℝ ℝ

private lemma iteratedGradient_one_eq_compLpL (w : H2Pi) :
    TauCeti.Wkp.iteratedGradient 1 w =
      realToCLM.compLpL 2 (volume.restrict (omegaPi : Set ℝ)) (h2Deriv2L w) := by
  apply Lp.ext
  filter_upwards [realToCLM.coeFn_compLpL (μ := volume.restrict (omegaPi : Set ℝ)) (p := 2)
      (h2Deriv2L w), h2Deriv2L_ae w] with x hx1 hx2
  rw [hx1]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change TauCeti.Wkp.iteratedGradient 1 w x v = (h2Deriv2L w x) * v
  rw [hx2]
  have hv := map_smul (TauCeti.Wkp.iteratedGradient 1 w x) v (1 : ℝ)
  simpa only [smul_eq_mul, mul_one, mul_comm] using hv

private lemma continuousOn_H2Pi_of {f : ℝ → H2Pi}
    (hlow : ContinuousOn (fun t ↦ h2LowerL (f t)) (Set.Ici 0))
    (hd2 : ContinuousOn (fun t ↦ h2Deriv2L (f t)) (Set.Ici 0)) :
    ContinuousOn f (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict] at hlow hd2 ⊢
  rw [TauCeti.Wkp.continuous_iff_lowerOrder_iteratedGradient 1]
  refine ⟨?_, ?_⟩
  · have heq : (fun y : Set.Ici (0 : ℝ) ↦ TauCeti.Wkp.lowerOrder 1 ((Set.Ici 0).domRestrict f y)) =
        fun y ↦ h2LowerL (f y.1) := by
      funext y
      exact (h2LowerL_apply (f y.1)).symm
    rw [heq]
    exact hlow
  · have heq : (fun y : Set.Ici (0 : ℝ) ↦
          TauCeti.Wkp.iteratedGradient 1 ((Set.Ici 0).domRestrict f y)) =
        fun y ↦ realToCLM.compLpL 2 (volume.restrict (omegaPi : Set ℝ)) (h2Deriv2L (f y.1)) := by
      funext y
      exact iteratedGradient_one_eq_compLpL (f y.1)
    rw [heq]
    exact (realToCLM.compLpL 2 (volume.restrict (omegaPi : Set ℝ))).continuous.comp hd2

private lemma solve_2x2_first {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b g det : ℝ} (hdet : det ≠ 0) (hdet_eq : det = a * g - b ^ 2) {x y r1 r2 : E}
    (h1 : a • x + b • y = r1) (h2 : b • x + g • y = r2) :
    x = (1 / det) • (g • r1 - b • r2) := by
  rw [← h1, ← h2]
  have hid : g • (a • x + b • y) - b • (b • x + g • y) = det • x := by
    have hcoeff : g * a - b * b = det := by linarith only [hdet_eq, sq b, mul_comm g a]
    have hx : g • (a • x + b • y) - b • (b • x + g • y) = (g * a - b * b) • x := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm b g]
      module
    rw [hx, hcoeff]
  rw [hid, smul_smul, one_div_mul_cancel hdet, one_smul]

private lemma solve_2x2_second {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b g det : ℝ} (hdet : det ≠ 0) (hdet_eq : det = a * g - b ^ 2) {x y r1 r2 : E}
    (h1 : a • x + b • y = r1) (h2 : b • x + g • y = r2) :
    y = (1 / det) • (-b • r1 + a • r2) := by
  rw [← h1, ← h2]
  have hid : (-b) • (a • x + b • y) + a • (b • x + g • y) = det • y := by
    have hcoeff : a * g - b * b = det := by linarith only [hdet_eq, sq b]
    have hy : (-b) • (a • x + b • y) + a • (b • x + g • y) = (a * g - b * b) • y := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        show (-b) * a = -(a * b) from by ring]
      module
    rw [hy, hcoeff]
  rw [hid, smul_smul, one_div_mul_cancel hdet, one_smul]

private lemma strong_domain_low (p : DoublePorousParams) (d : OperatorDomainData)
    (E : EnergyState p) (hd : domainLift p d = E) :
    h2LowerL (d.1 : H2Pi) = (E.toProd.u : H1Pi) ∧
    h2LowerL (d.2.2.1 : H2Pi) = (E.toProd.phi : H1Pi) ∧
    h2LowerL (d.2.2.2.2.1 : H2Pi) = (E.toProd.psi : H1Pi) ∧
    h1ValL (d.2.2.2.1 : H1Pi) = (E.toProd.phiVel : L2Pi) ∧
    h1ValL (d.2.2.2.2.2 : H1Pi) = (E.toProd.psiVel : L2Pi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h2DirichletToH10L_coe]
    exact congrArg Subtype.val ((domainLift_u p d).symm.trans
      (congrArg (fun X : EnergyState p ↦ X.toProd.u) hd))
  · rw [← h2StarToH1StarL_coe]
    exact congrArg Subtype.val ((domainLift_phi p d).symm.trans
      (congrArg (fun X : EnergyState p ↦ X.toProd.phi) hd))
  · rw [← h2StarToH1StarL_coe]
    exact congrArg Subtype.val ((domainLift_psi p d).symm.trans
      (congrArg (fun X : EnergyState p ↦ X.toProd.psi) hd))
  · rw [← h1StarValL_coe]
    exact congrArg Subtype.val ((domainLift_phiVel p d).symm.trans
      (congrArg (fun X : EnergyState p ↦ X.toProd.phiVel) hd))
  · rw [← h1StarValL_coe]
    exact congrArg Subtype.val ((domainLift_psiVel p d).symm.trans
      (congrArg (fun X : EnergyState p ↦ X.toProd.psiVel) hd))

private lemma strong_domain_d2_u (p : DoublePorousParams) (d : OperatorDomainData)
    (E V : EnergyState p) (hd1 : domainLift p d = E) (hd2 : operatorFormula p d = V) :
    h2Deriv2L (d.1 : H2Pi) = (1 / p.mu) • (p.rho • V.toProd.v -
      p.b • h1DerivL (E.toProd.phi : H1Pi) - p.d • h1DerivL (E.toProd.psi : H1Pi)) := by
  obtain ⟨_, hphi_low, hpsi_low, _, _⟩ := strong_domain_low p d E hd1
  have hfv := congrArg (fun X : EnergyState p ↦ p.rho • X.toProd.v) hd2
  have hrho : p.rho * (1 / p.rho) = 1 := mul_one_div_cancel p.rho_pos.ne'
  rw [operatorFormula_v, smul_smul, hrho, one_smul, hphi_low, hpsi_low] at hfv
  have hsum : p.mu • h2Deriv2L (d.1 : H2Pi) = p.rho • V.toProd.v -
      p.b • h1DerivL (E.toProd.phi : H1Pi) - p.d • h1DerivL (E.toProd.psi : H1Pi) := by
    rw [← hfv]
    abel
  have hmu := congrArg (fun g : L2Pi ↦ (1 / p.mu) • g) hsum
  have hmu1 : (1 / p.mu) * p.mu = 1 := one_div_mul_cancel p.mu_pos.ne'
  rwa [smul_smul, hmu1, one_smul] at hmu

private lemma strong_domain_d2_phi (p : DoublePorousParams) (d : OperatorDomainData)
    (E V : EnergyState p) (hd1 : domainLift p d = E) (hd2 : operatorFormula p d = V) :
    p.alpha • h2Deriv2L (d.2.2.1 : H2Pi) + p.beta • h2Deriv2L (d.2.2.2.2.1 : H2Pi) =
      p.kappa1 • (V.toProd.phiVel : L2Pi) + p.b • h10DerivL E.toProd.u +
        p.alpha1 • h1ValL (E.toProd.phi : H1Pi) + p.alpha3 • h1ValL (E.toProd.psi : H1Pi) +
        p.tau1 • (E.toProd.phiVel : L2Pi) + p.tau2 • (E.toProd.psiVel : L2Pi) := by
  obtain ⟨hu_low, hphi_low, hpsi_low, hphiV_eq, hpsiV_eq⟩ := strong_domain_low p d E hd1
  have hu_eq : h2DirichletToH10L d.1 = E.toProd.u :=
    Subtype.ext ((h2DirichletToH10L_coe _).trans hu_low)
  have hfp := congrArg (fun X : EnergyState p ↦ p.kappa1 • (X.toProd.phiVel : L2Pi)) hd2
  have hk1 : p.kappa1 * (1 / p.kappa1) = 1 := mul_one_div_cancel p.kappa1_pos.ne'
  rw [operatorFormula_phiVel, smul_smul, hk1, one_smul,
    hu_eq, hphi_low, hpsi_low, hphiV_eq, hpsiV_eq] at hfp
  rw [← hfp]
  abel

private lemma strong_domain_d2_psi (p : DoublePorousParams) (d : OperatorDomainData)
    (E V : EnergyState p) (hd1 : domainLift p d = E) (hd2 : operatorFormula p d = V) :
    p.beta • h2Deriv2L (d.2.2.1 : H2Pi) + p.gamma • h2Deriv2L (d.2.2.2.2.1 : H2Pi) =
      p.kappa2 • (V.toProd.psiVel : L2Pi) + p.d • h10DerivL E.toProd.u +
        p.alpha3 • h1ValL (E.toProd.phi : H1Pi) + p.alpha2 • h1ValL (E.toProd.psi : H1Pi) +
        p.tau3 • (E.toProd.phiVel : L2Pi) + p.tau4 • (E.toProd.psiVel : L2Pi) := by
  obtain ⟨hu_low, hphi_low, hpsi_low, hphiV_eq, hpsiV_eq⟩ := strong_domain_low p d E hd1
  have hu_eq : h2DirichletToH10L d.1 = E.toProd.u :=
    Subtype.ext ((h2DirichletToH10L_coe _).trans hu_low)
  have hfs := congrArg (fun X : EnergyState p ↦ p.kappa2 • (X.toProd.psiVel : L2Pi)) hd2
  have hk2 : p.kappa2 * (1 / p.kappa2) = 1 := mul_one_div_cancel p.kappa2_pos.ne'
  rw [operatorFormula_psiVel, smul_smul, hk2, one_smul,
    hu_eq, hphi_low, hpsi_low, hphiV_eq, hpsiV_eq] at hfs
  rw [← hfs]
  abel

/-- **Theorem 1 (`\label{TH1}`, strong component regularity, lines 616–628)**: for every
`U₀ ∈ D(𝒜)`, the strong solution `(u, φ, ψ)` lifts continuously on `[0, ∞)` into
`H² ∩ H¹₀ × H²_* × H²_*` and satisfies `u ∈ C([0, ∞); H² ∩ H¹₀) ∩ C¹([0, ∞); H¹₀) ∩ C²([0, ∞); L²)`,
`φ, ψ ∈ C([0, ∞); H²_*) ∩ C¹([0, ∞); H¹_*) ∩ C²([0, ∞); L²_*)`. -/
theorem wellPosedness_strong_regularity (p : DoublePorousParams)
    (U₀ : (doublePorousOperator p).domain) :
    let U : ℝ → EnergyState p := fun t ↦
      (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t (U₀ : EnergyState p)
    (∃ (u₂ : ℝ → H2DirichletPi) (φ₂ ψ₂ : ℝ → H2StarPi),
      (∀ t, 0 ≤ t →
        h2DirichletToH10L (u₂ t) = (U t).toProd.u ∧
        h2StarToH1StarL (φ₂ t) = (U t).toProd.phi ∧
        h2StarToH1StarL (ψ₂ t) = (U t).toProd.psi) ∧
      ContinuousOn u₂ (Set.Ici 0) ∧
      ContinuousOn φ₂ (Set.Ici 0) ∧
      ContinuousOn ψ₂ (Set.Ici 0)) ∧
    ContDiffOn ℝ 1 (fun t ↦ (U t).toProd.u) (Set.Ici 0) ∧
    ContDiffOn ℝ 1 (fun t ↦ (U t).toProd.phi) (Set.Ici 0) ∧
    ContDiffOn ℝ 1 (fun t ↦ (U t).toProd.psi) (Set.Ici 0) ∧
    ContDiffOn ℝ 2 (fun t ↦ h10ValL (U t).toProd.u) (Set.Ici 0) ∧
    ContDiffOn ℝ 2 (fun t ↦ h1StarValL (U t).toProd.phi) (Set.Ici 0) ∧
    ContDiffOn ℝ 2 (fun t ↦ h1StarValL (U t).toProd.psi) (Set.Ici 0) := by
  let S := (doublePorousSemigroup p).toStronglyContinuousSemigroup
  let U : ℝ → EnergyState p := fun t ↦ S.realOperator t (U₀ : EnergyState p)
  let V : ℝ → EnergyState p := fun t ↦ S.realOperator t (doublePorousOperator p U₀)
  have hsol : TauCeti.Semigroups.IsClassicalSolution (doublePorousOperator p) (U₀ : EnergyState p)
      U := wellPosedness_strong p U₀
  have hcontU : ContinuousOn U (Set.Ici 0) := S.realOperator_continuousOn_Ici (U₀ : EnergyState p)
  have hcontV : ContinuousOn V (Set.Ici 0) :=
    S.realOperator_continuousOn_Ici (doublePorousOperator p U₀)
  have hdom0 : (U₀ : EnergyState p) ∈ S.domain := by
    rw [← S.generator_domain, doublePorousSemigroup_generator_eq p]
    exact U₀.2
  have hUV : ∀ (t : ℝ) (ht : 0 ≤ t),
      doublePorousOperator p ⟨U t, hsol.mem_domain ht⟩ = V t := by
    intro t _
    have hdomGen : (U₀ : EnergyState p) ∈ S.generator.domain := S.generator_domain.symm ▸ hdom0
    have hdomGen_t : S.realOperator t (U₀ : EnergyState p) ∈ S.generator.domain :=
      S.generator_domain.symm ▸ S.realOperator_mem_domain hdom0
    have hmap := S.realOperator_generator_map ⟨(U₀ : EnergyState p), hdom0⟩ (s := t)
    have hgen : doublePorousOperator p ⟨U t, hsol.mem_domain ‹_›⟩ =
        S.generator ⟨S.realOperator t (U₀ : EnergyState p), hdomGen_t⟩ :=
      generator_apply_eq (doublePorousSemigroup_generator_eq p).symm _ _
    have hrhs : S.generator ⟨(U₀ : EnergyState p), hdomGen⟩ = doublePorousOperator p U₀ :=
      generator_apply_eq (doublePorousSemigroup_generator_eq p) _ _
    exact hgen.trans (hmap.trans (congrArg (S.realOperator t) hrhs))
  let dFun : ℝ → OperatorDomainData := fun t ↦
    (exists_operatorDomainMk_eq p ⟨U (max t 0), hsol.mem_domain (le_max_right t 0)⟩).choose
  have hdFun : ∀ t, 0 ≤ t →
      domainLift p (dFun t) = U t ∧ operatorFormula p (dFun t) = V t := by
    intro t ht
    have hspec :=
      (exists_operatorDomainMk_eq p ⟨U (max t 0), hsol.mem_domain (le_max_right t 0)⟩).choose_spec
    have hmax : max t 0 = t := max_eq_left ht
    refine ⟨?_, ?_⟩
    · have h1 := congrArg Subtype.val hspec.symm
      rw [operatorDomainMk_coe] at h1
      change domainLift p (dFun t) = U t
      simpa only [dFun, hmax] using h1
    · have h2 := congrArg (doublePorousOperator p) hspec.symm
      rw [doublePorousOperator_apply_domainLift] at h2
      have h3 : doublePorousOperator p
          ⟨U (max t 0), hsol.mem_domain (le_max_right t 0)⟩ = V t := by
        simpa only [hmax] using hUV t ht
      change operatorFormula p (dFun t) = V t
      exact h2.trans h3
  let u₂ : ℝ → H2DirichletPi := fun t ↦ (dFun t).1
  let φ₂ : ℝ → H2StarPi := fun t ↦ (dFun t).2.2.1
  let ψ₂ : ℝ → H2StarPi := fun t ↦ (dFun t).2.2.2.2.1
  have hu2_low : ∀ t ∈ Set.Ici (0 : ℝ),
      h2LowerL (u₂ t : H2Pi) = ((U t).toProd.u : H1Pi) := fun t ht ↦
    (strong_domain_low p (dFun t) (U t) (hdFun t ht).1).1
  have hphi2_low : ∀ t ∈ Set.Ici (0 : ℝ),
      h2LowerL (φ₂ t : H2Pi) = ((U t).toProd.phi : H1Pi) := fun t ht ↦
    (strong_domain_low p (dFun t) (U t) (hdFun t ht).1).2.1
  have hpsi2_low : ∀ t ∈ Set.Ici (0 : ℝ),
      h2LowerL (ψ₂ t : H2Pi) = ((U t).toProd.psi : H1Pi) := fun t ht ↦
    (strong_domain_low p (dFun t) (U t) (hdFun t ht).1).2.2.1
  let R₀ : ℝ → L2Pi := fun t ↦ (1 / p.mu) • (p.rho • (V t).toProd.v -
    p.b • h1DerivL ((U t).toProd.phi : H1Pi) - p.d • h1DerivL ((U t).toProd.psi : H1Pi))
  let R₁ : ℝ → L2Pi := fun t ↦ p.kappa1 • ((V t).toProd.phiVel : L2Pi) +
    p.b • h10DerivL (U t).toProd.u + p.alpha1 • h1ValL ((U t).toProd.phi : H1Pi) +
    p.alpha3 • h1ValL ((U t).toProd.psi : H1Pi) + p.tau1 • ((U t).toProd.phiVel : L2Pi) +
    p.tau2 • ((U t).toProd.psiVel : L2Pi)
  let R₂ : ℝ → L2Pi := fun t ↦ p.kappa2 • ((V t).toProd.psiVel : L2Pi) +
    p.d • h10DerivL (U t).toProd.u + p.alpha3 • h1ValL ((U t).toProd.phi : H1Pi) +
    p.alpha2 • h1ValL ((U t).toProd.psi : H1Pi) + p.tau3 • ((U t).toProd.phiVel : L2Pi) +
    p.tau4 • ((U t).toProd.psiVel : L2Pi)
  have hu2_d2 : ∀ t ∈ Set.Ici (0 : ℝ), h2Deriv2L (u₂ t : H2Pi) = R₀ t := fun t ht ↦
    strong_domain_d2_u p (dFun t) (U t) (V t) (hdFun t ht).1 (hdFun t ht).2
  set det : ℝ := p.alpha * p.gamma - p.beta ^ 2
  have hdet : det ≠ 0 := p.minor_alpha_gamma.ne'
  have hphi2_d2 : ∀ t ∈ Set.Ici (0 : ℝ),
      h2Deriv2L (φ₂ t : H2Pi) = (1 / det) • (p.gamma • R₁ t - p.beta • R₂ t) := fun t ht ↦
    solve_2x2_first hdet rfl
      (strong_domain_d2_phi p (dFun t) (U t) (V t) (hdFun t ht).1 (hdFun t ht).2)
      (strong_domain_d2_psi p (dFun t) (U t) (V t) (hdFun t ht).1 (hdFun t ht).2)
  have hpsi2_d2 : ∀ t ∈ Set.Ici (0 : ℝ),
      h2Deriv2L (ψ₂ t : H2Pi) = (1 / det) • (-p.beta • R₁ t + p.alpha • R₂ t) := fun t ht ↦
    solve_2x2_second hdet rfl
      (strong_domain_d2_phi p (dFun t) (U t) (V t) (hdFun t ht).1 (hdFun t ht).2)
      (strong_domain_d2_psi p (dFun t) (U t) (V t) (hdFun t ht).1 (hdFun t ht).2)
  have hcU_u : ContinuousOn (fun t ↦ (U t).toProd.u) (Set.Ici 0) :=
    ((energyUL p).continuous.comp_continuousOn hcontU).congr fun s _ ↦
      (energyUL_apply p (U s)).symm
  have hcU_phi : ContinuousOn (fun t ↦ (U t).toProd.phi) (Set.Ici 0) :=
    ((energyPhiL p).continuous.comp_continuousOn hcontU).congr fun s _ ↦
      (energyPhiL_apply p (U s)).symm
  have hcU_phiVel : ContinuousOn (fun t ↦ (U t).toProd.phiVel) (Set.Ici 0) :=
    ((energyPhiVelL p).continuous.comp_continuousOn hcontU).congr fun s _ ↦
      (energyPhiVelL_apply p (U s)).symm
  have hcU_psi : ContinuousOn (fun t ↦ (U t).toProd.psi) (Set.Ici 0) :=
    ((energyPsiL p).continuous.comp_continuousOn hcontU).congr fun s _ ↦
      (energyPsiL_apply p (U s)).symm
  have hcU_psiVel : ContinuousOn (fun t ↦ (U t).toProd.psiVel) (Set.Ici 0) :=
    ((energyPsiVelL p).continuous.comp_continuousOn hcontU).congr fun s _ ↦
      (energyPsiVelL_apply p (U s)).symm
  have hcV_u : ContinuousOn (fun t ↦ (V t).toProd.u) (Set.Ici 0) :=
    ((energyUL p).continuous.comp_continuousOn hcontV).congr fun s _ ↦
      (energyUL_apply p (V s)).symm
  have hcV_v : ContinuousOn (fun t ↦ (V t).toProd.v) (Set.Ici 0) :=
    ((energyVL p).continuous.comp_continuousOn hcontV).congr fun s _ ↦
      (energyVL_apply p (V s)).symm
  have hcV_phi : ContinuousOn (fun t ↦ (V t).toProd.phi) (Set.Ici 0) :=
    ((energyPhiL p).continuous.comp_continuousOn hcontV).congr fun s _ ↦
      (energyPhiL_apply p (V s)).symm
  have hcV_phiVel : ContinuousOn (fun t ↦ (V t).toProd.phiVel) (Set.Ici 0) :=
    ((energyPhiVelL p).continuous.comp_continuousOn hcontV).congr fun s _ ↦
      (energyPhiVelL_apply p (V s)).symm
  have hcV_psi : ContinuousOn (fun t ↦ (V t).toProd.psi) (Set.Ici 0) :=
    ((energyPsiL p).continuous.comp_continuousOn hcontV).congr fun s _ ↦
      (energyPsiL_apply p (V s)).symm
  have hcV_psiVel : ContinuousOn (fun t ↦ (V t).toProd.psiVel) (Set.Ici 0) :=
    ((energyPsiVelL p).continuous.comp_continuousOn hcontV).congr fun s _ ↦
      (energyPsiVelL_apply p (V s)).symm
  have hcR0 : ContinuousOn R₀ (Set.Ici 0) := by
    refine (((hcV_v.const_smul p.rho).sub
      ((h1DerivL.comp h1StarSubmodule.subtypeL).continuous.comp_continuousOn hcU_phi |>.const_smul
        p.b)).sub
      ((h1DerivL.comp h1StarSubmodule.subtypeL).continuous.comp_continuousOn hcU_psi |>.const_smul
        p.d)).const_smul (1 / p.mu)
  have hcR1 : ContinuousOn R₁ (Set.Ici 0) := by
    have t1 := (l2StarSubmodule.subtypeL.continuous.comp_continuousOn hcV_phiVel).const_smul
      p.kappa1
    have t2 := (h10DerivL.continuous.comp_continuousOn hcU_u).const_smul p.b
    have t3 := ((h1ValL.comp h1StarSubmodule.subtypeL).continuous.comp_continuousOn
      hcU_phi).const_smul p.alpha1
    have t4 := ((h1ValL.comp h1StarSubmodule.subtypeL).continuous.comp_continuousOn
      hcU_psi).const_smul p.alpha3
    have t5 := (l2StarSubmodule.subtypeL.continuous.comp_continuousOn hcU_phiVel).const_smul p.tau1
    have t6 := (l2StarSubmodule.subtypeL.continuous.comp_continuousOn hcU_psiVel).const_smul p.tau2
    exact ((((t1.add t2).add t3).add t4).add t5).add t6
  have hcR2 : ContinuousOn R₂ (Set.Ici 0) := by
    have t1 := (l2StarSubmodule.subtypeL.continuous.comp_continuousOn hcV_psiVel).const_smul
      p.kappa2
    have t2 := (h10DerivL.continuous.comp_continuousOn hcU_u).const_smul p.d
    have t3 := ((h1ValL.comp h1StarSubmodule.subtypeL).continuous.comp_continuousOn
      hcU_phi).const_smul p.alpha3
    have t4 := ((h1ValL.comp h1StarSubmodule.subtypeL).continuous.comp_continuousOn
      hcU_psi).const_smul p.alpha2
    have t5 := (l2StarSubmodule.subtypeL.continuous.comp_continuousOn hcU_phiVel).const_smul p.tau3
    have t6 := (l2StarSubmodule.subtypeL.continuous.comp_continuousOn hcU_psiVel).const_smul p.tau4
    exact ((((t1.add t2).add t3).add t4).add t5).add t6
  have hc_u2_raw : ContinuousOn (fun t ↦ (u₂ t : H2Pi)) (Set.Ici 0) :=
    continuousOn_H2Pi_of
      ((continuousOn_congr hu2_low).mpr (continuous_subtype_val.comp_continuousOn hcU_u))
      ((continuousOn_congr hu2_d2).mpr hcR0)
  have hc_phi2_raw : ContinuousOn (fun t ↦ (φ₂ t : H2Pi)) (Set.Ici 0) :=
    continuousOn_H2Pi_of
      ((continuousOn_congr hphi2_low).mpr (continuous_subtype_val.comp_continuousOn hcU_phi))
      ((continuousOn_congr hphi2_d2).mpr
        (((hcR1.const_smul p.gamma).sub (hcR2.const_smul p.beta)).const_smul (1 / det)))
  have hc_psi2_raw : ContinuousOn (fun t ↦ (ψ₂ t : H2Pi)) (Set.Ici 0) :=
    continuousOn_H2Pi_of
      ((continuousOn_congr hpsi2_low).mpr (continuous_subtype_val.comp_continuousOn hcU_psi))
      ((continuousOn_congr hpsi2_d2).mpr
        (((hcR1.const_smul (-p.beta)).add (hcR2.const_smul p.alpha)).const_smul (1 / det)))
  have hd_eq : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt U (V t) (Set.Ici 0) t := fun t ht ↦
    (hsol.hasDerivWithinAt ht).congr_deriv (hUV t ht)
  refine ⟨⟨u₂, φ₂, ψ₂, fun t ht ↦ ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Subtype.ext ((h2DirichletToH10L_coe _).trans (hu2_low t ht)),
      Subtype.ext ((h2StarToH1StarL_coe _).trans (hphi2_low t ht)),
      Subtype.ext ((h2StarToH1StarL_coe _).trans (hpsi2_low t ht))⟩
  · rw [continuousOn_iff_continuous_domRestrict] at hc_u2_raw ⊢
    exact hc_u2_raw.subtype_mk _
  · rw [continuousOn_iff_continuous_domRestrict] at hc_phi2_raw ⊢
    exact hc_phi2_raw.subtype_mk _
  · rw [continuousOn_iff_continuous_domRestrict] at hc_psi2_raw ⊢
    exact hc_psi2_raw.subtype_mk _
  · exact contDiffOn_one_Ici_of_hasDerivWithinAt
      (fun t ht ↦ ((energyUL p).hasFDerivAt.comp_hasDerivWithinAt t (hd_eq t ht)).congr
        (fun s _ ↦ (energyUL_apply p (U s)).symm) (energyUL_apply p (U t)).symm |>.congr_deriv
        (energyUL_apply p (V t)))
      hcV_u
  · exact contDiffOn_one_Ici_of_hasDerivWithinAt
      (fun t ht ↦ ((energyPhiL p).hasFDerivAt.comp_hasDerivWithinAt t (hd_eq t ht)).congr
        (fun s _ ↦ (energyPhiL_apply p (U s)).symm) (energyPhiL_apply p (U t)).symm
          |>.congr_deriv (energyPhiL_apply p (V t)))
      hcV_phi
  · exact contDiffOn_one_Ici_of_hasDerivWithinAt
      (fun t ht ↦ ((energyPsiL p).hasFDerivAt.comp_hasDerivWithinAt t (hd_eq t ht)).congr
        (fun s _ ↦ (energyPsiL_apply p (U s)).symm) (energyPsiL_apply p (U t)).symm
          |>.congr_deriv (energyPsiL_apply p (V t)))
      hcV_psi
  · exact contDiffOn_two_Ici_of_hasDerivWithinAt
      (fun t ht ↦ (wellPosedness_weak_hasDerivWithinAt p (U₀ : EnergyState p) ht).1)
      (fun t ht ↦ ((energyVL p).hasFDerivAt.comp_hasDerivWithinAt t (hd_eq t ht)).congr
        (fun s _ ↦ (energyVL_apply p (U s)).symm) (energyVL_apply p (U t)).symm |>.congr_deriv
        (energyVL_apply p (V t)))
      hcV_v
  · exact contDiffOn_two_Ici_of_hasDerivWithinAt
      (fun t ht ↦ (wellPosedness_weak_hasDerivWithinAt p (U₀ : EnergyState p) ht).2.1)
      (fun t ht ↦ ((energyPhiVelL p).hasFDerivAt.comp_hasDerivWithinAt t (hd_eq t ht)).congr
        (fun s _ ↦ (energyPhiVelL_apply p (U s)).symm) (energyPhiVelL_apply p (U t)).symm
          |>.congr_deriv (energyPhiVelL_apply p (V t)))
      hcV_phiVel
  · exact contDiffOn_two_Ici_of_hasDerivWithinAt
      (fun t ht ↦ (wellPosedness_weak_hasDerivWithinAt p (U₀ : EnergyState p) ht).2.2)
      (fun t ht ↦ ((energyPsiVelL p).hasFDerivAt.comp_hasDerivWithinAt t (hd_eq t ht)).congr
        (fun s _ ↦ (energyPsiVelL_apply p (U s)).symm) (energyPsiVelL_apply p (U t)).symm
          |>.congr_deriv (energyPsiVelL_apply p (V t)))
      hcV_psiVel

/-- Time-derivative of the physical energy `E(S(t) U₀)` along a strong solution:
`(d/dt) E(S(t) U₀) = ⟪𝒜 (S(t) U₀), S(t) U₀⟫_ℋ` for every `U₀ ∈ D(𝒜)` and `t ≥ 0`. -/
theorem energy_hasDerivWithinAt_eq (p : DoublePorousParams)
    (U₀ : (doublePorousOperator p).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ energy p
        ((doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator s
          (U₀ : EnergyState p)).toProd)
      ⟪doublePorousOperator p
          ⟨(doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t
              (U₀ : EnergyState p),
            (wellPosedness_strong p U₀).mem_domain ht⟩,
        (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator t
          (U₀ : EnergyState p)⟫_ℝ
      (Set.Ici 0) t := by
  let U : ℝ → EnergyState p := fun s ↦
    (doublePorousSemigroup p).toStronglyContinuousSemigroup.realOperator s (U₀ : EnergyState p)
  have hsol := wellPosedness_strong p U₀
  have hderiv : HasDerivWithinAt U
      (doublePorousOperator p ⟨U t, hsol.mem_domain ht⟩) (Set.Ici 0) t :=
    hsol.hasDerivWithinAt ht
  have hnorm : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖U s‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪doublePorousOperator p ⟨U t, hsol.mem_domain ht⟩, U t⟫_ℝ))
      (Set.Ici 0) t := by
    have hinner := HasDerivWithinAt.inner ℝ hderiv hderiv
    have hcomm : ⟪U t, doublePorousOperator p ⟨U t, hsol.mem_domain ht⟩⟫_ℝ +
        ⟪doublePorousOperator p ⟨U t, hsol.mem_domain ht⟩, U t⟫_ℝ =
        2 * ⟪doublePorousOperator p ⟨U t, hsol.mem_domain ht⟩, U t⟫_ℝ := by
      rw [real_inner_comm (U t)]
      ring
    rw [hcomm] at hinner
    simpa only [real_inner_self_eq_norm_sq] using hinner.const_mul (1 / 2 : ℝ)
  have heq : (fun s ↦ energy p (U s).toProd) = (fun s ↦ (1 / 2 : ℝ) * ‖U s‖ ^ 2) := by
    ext s
    rw [EnergyState.norm_sq_eq]
    ring
  rw [heq]
  convert hnorm using 1
  ring

end Papers.arxiv_2307_12690

end
