module

public import Papers.arxiv_2308_05615.Sectorial

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Semigroups.Identity
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Hadamard Commutator Algebra and Closed-Graph Bounds

Formalizes Section 3 (`revision.tex:181-226, 257-288`) of Bivziuk–Dashkovskiy–Slynko
(`arXiv:2308.05615`): bounded Hadamard formula `\eqref{HF}`, inductive unbounded nested
commutators `{B, A^m}` (with `{B, A^0} = B`, countering `{B, A^0} := A` in
`revision.tex:194`), closed-graph boundedness of `{B, A^m} R_A(lam)`, the resolvent commutator
identity, `\eqref{ComIneq}`, and scalar-shift `A - a I` invariance.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter Topology TauCeti.Semigroups

/-! ### Section 1: Bounded Hadamard Formula `\eqref{HF}` -/

section BoundedHadamard

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Commutator `[D, C] = D C - C D` of bounded linear operators (`revision.tex:140`). -/
def boundedCommutator (D C : X →L[𝕜] X) : X →L[𝕜] X := D.comp C - C.comp D

theorem boundedCommutator_def (D C : X →L[𝕜] X) :
    boundedCommutator D C = D.comp C - C.comp D := by rfl

@[simp] theorem boundedCommutator_apply (D C : X →L[𝕜] X) (x : X) :
    boundedCommutator D C x = D (C x) - C (D x) := by rfl

/-- Bounded nested commutators `{D, C^m}` defined by `{D, C^0} = D` and
`{D, C^{m+1}} = [{D, C^m}, C]` (`revision.tex:188-193`). -/
def boundedNestedCommutator (D C : X →L[𝕜] X) : ℕ → (X →L[𝕜] X)
  | 0 => D
  | m + 1 => boundedCommutator (boundedNestedCommutator D C m) C

@[simp] theorem boundedNestedCommutator_zero (D C : X →L[𝕜] X) :
    boundedNestedCommutator D C 0 = D := by rfl

@[simp] theorem boundedNestedCommutator_succ (D C : X →L[𝕜] X) (m : ℕ) :
    boundedNestedCommutator D C (m + 1) =
      boundedCommutator (boundedNestedCommutator D C m) C := by rfl

/-- Operator-norm bound `‖{D, C^m}‖ ≤ (2 * ‖C‖)^m * ‖D‖`. -/
theorem norm_boundedNestedCommutator_le (D C : X →L[𝕜] X) (m : ℕ) :
    ‖boundedNestedCommutator D C m‖ ≤ (2 * ‖C‖) ^ m * ‖D‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [boundedNestedCommutator_succ, boundedCommutator_def]
    calc ‖(boundedNestedCommutator D C m).comp C - C.comp (boundedNestedCommutator D C m)‖
        ≤ ‖(boundedNestedCommutator D C m).comp C‖ +
            ‖C.comp (boundedNestedCommutator D C m)‖ := norm_sub_le _ _
      _ ≤ ‖boundedNestedCommutator D C m‖ * ‖C‖ + ‖C‖ * ‖boundedNestedCommutator D C m‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ = (2 * ‖C‖) * ‖boundedNestedCommutator D C m‖ := by ring
      _ ≤ (2 * ‖C‖) * ((2 * ‖C‖) ^ m * ‖D‖) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖C‖) ^ (m + 1) * ‖D‖ := by ring

end NormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def mulLeftCLM (C : X →L[𝕜] X) : (X →L[𝕜] X) →L[𝕜] (X →L[𝕜] X) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ C.comp T, map_add' := ContinuousLinearMap.comp_add C,
      map_smul' := ContinuousLinearMap.comp_smul C } ‖C‖ (ContinuousLinearMap.opNorm_comp_le C)

private def mulRightCLM (C : X →L[𝕜] X) : (X →L[𝕜] X) →L[𝕜] (X →L[𝕜] X) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.comp C, map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.add_comp T₁ T₂ C,
      map_smul' := fun c T ↦ by ext x; simp }
    ‖C‖ (fun T ↦ (ContinuousLinearMap.opNorm_comp_le T C).trans_eq (mul_comm _ _))

@[simp] private lemma mulLeftCLM_apply (C T : X →L[𝕜] X) : mulLeftCLM C T = C.comp T := rfl
@[simp] private lemma mulRightCLM_apply (C T : X →L[𝕜] X) : mulRightCLM C T = T.comp C := rfl

private lemma mulLeftCLM_pow_apply (C T : X →L[𝕜] X) (m : ℕ) :
    ((mulLeftCLM C) ^ m) T = (C ^ m).comp T := by
  induction m with
  | zero => ext x; simp [ContinuousLinearMap.one_def]
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      mulLeftCLM_apply, ← ContinuousLinearMap.comp_assoc]
    congr 1; rw [pow_succ', ContinuousLinearMap.mul_def]

private lemma mulRightCLM_pow_apply (C T : X →L[𝕜] X) (m : ℕ) :
    ((mulRightCLM C) ^ m) T = T.comp (C ^ m) := by
  induction m with
  | zero => ext x; simp [ContinuousLinearMap.one_def]
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      mulRightCLM_apply, ContinuousLinearMap.comp_assoc]; rfl

private lemma adCLM_pow_apply (D C : X →L[𝕜] X) (m : ℕ) :
    ((mulRightCLM C - mulLeftCLM C) ^ m) D = boundedNestedCommutator D C m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, sub_apply,
      mulRightCLM_apply, mulLeftCLM_apply, ← boundedCommutator_def, ← boundedNestedCommutator_succ]

private lemma clm_tsum_apply (f : ℕ → (X →L[𝕜] X) →L[𝕜] (X →L[𝕜] X))
    (hf : Summable f) (T : X →L[𝕜] X) : (∑' m : ℕ, f m) T = ∑' m : ℕ, f m T :=
  (ContinuousLinearMap.apply 𝕜 (X →L[𝕜] X) T).map_tsum hf

variable [CompleteSpace X]

/-- Absolute summability of the bounded Hadamard series `∑' m, (t^m / m!) • {D, C^m}`. -/
theorem summable_boundedNestedCommutator_series (D C : X →L[𝕜] X) (t : 𝕜) :
    Summable (fun m : ℕ ↦ (t ^ m / (m.factorial : 𝕜)) • boundedNestedCommutator D C m) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2 * ‖C‖ * ‖t‖)).mul_left
    ‖D‖) fun m ↦ ?_
  rw [norm_smul, norm_div, norm_pow, RCLike.norm_natCast]
  calc (‖t‖ ^ m / (m.factorial : ℝ)) * ‖boundedNestedCommutator D C m‖
      ≤ (‖t‖ ^ m / (m.factorial : ℝ)) * ((2 * ‖C‖) ^ m * ‖D‖) :=
          mul_le_mul_of_nonneg_left (norm_boundedNestedCommutator_le D C m) (by positivity)
    _ = ‖D‖ * ((2 * ‖C‖ * ‖t‖) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring

private lemma exp_mulLeftCLM_apply (C T : X →L[𝕜] X) (t : 𝕜) :
    NormedSpace.exp (t • mulLeftCLM C) T = (NormedSpace.exp (t • C)).comp T := by
  rw [NormedSpace.exp_eq_tsum 𝕜,
    clm_tsum_apply _ (NormedSpace.expSeries_summable' (𝕂 := 𝕜) (t • mulLeftCLM C))]
  simp only [smul_apply, smul_pow, mulLeftCLM_pow_apply]
  rw [show (fun m : ℕ ↦ ((m.factorial : 𝕜)⁻¹) • (t ^ m • (C ^ m).comp T)) =
      fun m : ℕ ↦ mulRightCLM T (((m.factorial : 𝕜)⁻¹) • (t • C) ^ m) by ext m; simp [smul_pow],
    ← (mulRightCLM T).map_tsum (NormedSpace.expSeries_summable' (𝕂 := 𝕜) (t • C)),
    mulRightCLM_apply, NormedSpace.exp_eq_tsum 𝕜 (𝔸 := X →L[𝕜] X)]

private lemma exp_mulRightCLM_apply (C D : X →L[𝕜] X) (t : 𝕜) :
    NormedSpace.exp (t • mulRightCLM C) D = D.comp (NormedSpace.exp (t • C)) := by
  rw [NormedSpace.exp_eq_tsum 𝕜,
    clm_tsum_apply _ (NormedSpace.expSeries_summable' (𝕂 := 𝕜) (t • mulRightCLM C))]
  simp only [smul_apply, smul_pow, mulRightCLM_pow_apply]
  rw [show (fun m : ℕ ↦ ((m.factorial : 𝕜)⁻¹) • (t ^ m • D.comp (C ^ m))) =
      fun m : ℕ ↦ mulLeftCLM D (((m.factorial : 𝕜)⁻¹) • (t • C) ^ m) by ext m; simp [smul_pow],
    ← (mulLeftCLM D).map_tsum (NormedSpace.expSeries_summable' (𝕂 := 𝕜) (t • C)),
    mulLeftCLM_apply, NormedSpace.exp_eq_tsum 𝕜 (𝔸 := X →L[𝕜] X)]

/-- Bounded Hadamard commutator formula `\eqref{HF}` (`revision.tex:182-193`):
`D exp(t C) = exp(t C) ∑' m, (t^m / m!) • {D, C^m}`. -/
theorem hadamard_exp_formula (D C : X →L[𝕜] X) (t : 𝕜) :
    D.comp (NormedSpace.exp (t • C)) =
      (NormedSpace.exp (t • C)).comp
        (∑' m : ℕ, ((t ^ m / (m.factorial : 𝕜)) • boundedNestedCommutator D C m)) := by
  let L := mulLeftCLM C; let R := mulRightCLM C; let ad := R - L
  have hcommLR : Commute L R := by ext T x; simp [ContinuousLinearMap.mul_def, L, R]
  have hexp : NormedSpace.exp (t • R) = NormedSpace.exp (t • L) * NormedSpace.exp (t • ad) := by
    rw [show t • R = t • L + t • ad by rw [← smul_add, add_sub_cancel]]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := 𝕜)
      (((hcommLR.sub_right (Commute.refl L)).smul_left t).smul_right t)
      ((NormedSpace.expSeries_radius_eq_top 𝕜 ((X →L[𝕜] X) →L[𝕜] (X →L[𝕜] X))).symm ▸
        edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top 𝕜 ((X →L[𝕜] X) →L[𝕜] (X →L[𝕜] X))).symm ▸
        edist_lt_top _ _)
  have hexpD := congrArg (fun F ↦ F D) hexp
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, exp_mulRightCLM_apply,
    exp_mulLeftCLM_apply] at hexpD
  refine hexpD.trans ?_; congr 1
  rw [NormedSpace.exp_eq_tsum 𝕜,
    clm_tsum_apply _ (NormedSpace.expSeries_summable' (𝕂 := 𝕜) (t • ad))]
  refine tsum_congr fun m ↦ ?_; dsimp only [ad, R, L]
  simp only [smul_apply, smul_pow, adCLM_pow_apply, smul_smul, div_eq_inv_mul]

end RCLike

end BoundedHadamard

/-! ### Section 2: Inductive Unbounded Nested Commutators `{B, A^m}` -/

section UnboundedCommutators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Pre-domain `\widehat{D}` of the commutator step `[Q, A] = Q A - A Q`
(`revision.tex:197`): `{x : X | x ∈ D(A) ∧ x ∈ D(Q) ∧ A x ∈ D(Q) ∧ Q x ∈ D(A)}`. -/
def commutatorPreDomain (A Q : X →ₗ.[ℂ] X) : Submodule ℂ X where
  carrier := {x : X | ∃ (hxA : x ∈ A.domain) (hxQ : x ∈ Q.domain),
    A ⟨x, hxA⟩ ∈ Q.domain ∧ Q ⟨x, hxQ⟩ ∈ A.domain}
  zero_mem' := ⟨A.domain.zero_mem, Q.domain.zero_mem,
    by change A 0 ∈ Q.domain; rw [A.map_zero]; exact Q.domain.zero_mem,
    by change Q 0 ∈ A.domain; rw [Q.map_zero]; exact A.domain.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hxA, hxQ, hAx, hQx⟩ ⟨hyA, hyQ, hAy, hQy⟩
    exact ⟨A.domain.add_mem hxA hyA, Q.domain.add_mem hxQ hyQ,
      by change A (⟨x, hxA⟩ + ⟨y, hyA⟩) ∈ _; rw [A.map_add]; exact Q.domain.add_mem hAx hAy,
      by change Q (⟨x, hxQ⟩ + ⟨y, hyQ⟩) ∈ _; rw [Q.map_add]; exact A.domain.add_mem hQx hQy⟩
  smul_mem' := by
    rintro c x ⟨hxA, hxQ, hAx, hQx⟩
    exact ⟨A.domain.smul_mem c hxA, Q.domain.smul_mem c hxQ,
      by change A (c • ⟨x, hxA⟩) ∈ _; rw [A.map_smul]; exact Q.domain.smul_mem c hAx,
      by change Q (c • ⟨x, hxQ⟩) ∈ _; rw [Q.map_smul]; exact A.domain.smul_mem c hQx⟩

@[simp] theorem mem_commutatorPreDomain_iff {A Q : X →ₗ.[ℂ] X} {x : X} :
    x ∈ commutatorPreDomain A Q ↔
      ∃ (hxA : x ∈ A.domain) (hxQ : x ∈ Q.domain),
        A ⟨x, hxA⟩ ∈ Q.domain ∧ Q ⟨x, hxQ⟩ ∈ A.domain := by rfl

private lemma pre_mem_A {A Q : X →ₗ.[ℂ] X} {x : X} (hx : x ∈ commutatorPreDomain A Q) :
    x ∈ A.domain := let ⟨h, _⟩ := hx; h
private lemma pre_mem_Q {A Q : X →ₗ.[ℂ] X} {x : X} (hx : x ∈ commutatorPreDomain A Q) :
    x ∈ Q.domain := let ⟨_, h, _⟩ := hx; h
private lemma pre_A_mem_Q {A Q : X →ₗ.[ℂ] X} {x : X} (hx : x ∈ commutatorPreDomain A Q) :
    A ⟨x, pre_mem_A hx⟩ ∈ Q.domain := let ⟨_, _, h, _⟩ := hx; h
private lemma pre_Q_mem_A {A Q : X →ₗ.[ℂ] X} {x : X} (hx : x ∈ commutatorPreDomain A Q) :
    Q ⟨x, pre_mem_Q hx⟩ ∈ A.domain := let ⟨_, _, _, h⟩ := hx; h

/-- Unclosed commutator step `x ↦ Q (A x) - A (Q x)` on `commutatorPreDomain A Q`
(`revision.tex:200-203`). -/
def rawCommutatorStep (A Q : X →ₗ.[ℂ] X) : X →ₗ.[ℂ] X :=
  let liftA (x : commutatorPreDomain A Q) : Q.domain := ⟨A ⟨x, pre_mem_A x.2⟩, pre_A_mem_Q x.2⟩
  let liftQ (x : commutatorPreDomain A Q) : A.domain := ⟨Q ⟨x, pre_mem_Q x.2⟩, pre_Q_mem_A x.2⟩
  LinearPMap.mk (commutatorPreDomain A Q)
    { toFun := fun x ↦ Q (liftA x) - A (liftQ x)
      map_add' := fun x y ↦ by
        rw [show liftA (x + y) = liftA x + liftA y from
            Subtype.ext (A.map_add ⟨x, pre_mem_A x.2⟩ ⟨y, pre_mem_A y.2⟩), Q.map_add,
          show liftQ (x + y) = liftQ x + liftQ y from
            Subtype.ext (Q.map_add ⟨x, pre_mem_Q x.2⟩ ⟨y, pre_mem_Q y.2⟩), A.map_add]; abel
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply,
          show liftA (c • x) = c • liftA x from
            Subtype.ext (A.map_smul c ⟨x, pre_mem_A x.2⟩), Q.map_smul,
          show liftQ (c • x) = c • liftQ x from
            Subtype.ext (Q.map_smul c ⟨x, pre_mem_Q x.2⟩), A.map_smul, smul_sub] }

@[simp] theorem rawCommutatorStep_domain (A Q : X →ₗ.[ℂ] X) :
    (rawCommutatorStep A Q).domain = commutatorPreDomain A Q := by rfl

theorem rawCommutatorStep_apply (A Q : X →ₗ.[ℂ] X) {x : X}
    (hxA : x ∈ A.domain) (hxQ : x ∈ Q.domain)
    (hAx : A ⟨x, hxA⟩ ∈ Q.domain) (hQx : Q ⟨x, hxQ⟩ ∈ A.domain)
    {hx : x ∈ (rawCommutatorStep A Q).domain} :
    rawCommutatorStep A Q ⟨x, hx⟩ = Q ⟨A ⟨x, hxA⟩, hAx⟩ - A ⟨Q ⟨x, hxQ⟩, hQx⟩ := by rfl

/-- Inductive unbounded nested commutators `{B, A^m}` (`revision.tex:194-205`),
with `{B, A^0} := B` (see `erratum1_baseCase_A_counterexample`) and
`{B, A^{m+1}} := closure (rawCommutatorStep A {B, A^m})`. -/
def nestedCommutator (A B : X →ₗ.[ℂ] X) : ℕ → (X →ₗ.[ℂ] X)
  | 0 => B
  | m + 1 => (rawCommutatorStep A (nestedCommutator A B m)).closure

@[simp] theorem nestedCommutator_zero (A B : X →ₗ.[ℂ] X) : nestedCommutator A B 0 = B := by rfl
@[simp] theorem nestedCommutator_succ (A B : X →ₗ.[ℂ] X) (m : ℕ) :
    nestedCommutator A B (m + 1) =
      (rawCommutatorStep A (nestedCommutator A B m)).closure := by rfl

/-- Existence and closability predicate for `{B, A^m}` (`revision.tex:151, 194-206`):
`B` is closed, and for every `m`, `D(A) ≤ D(rawCommutatorStep A {B, A^m})` and
`rawCommutatorStep A {B, A^m}` is closable. -/
def HasNestedCommutators (A B : X →ₗ.[ℂ] X) : Prop :=
  B.IsClosed ∧ ∀ m : ℕ,
    A.domain ≤ (rawCommutatorStep A (nestedCommutator A B m)).domain ∧
      (rawCommutatorStep A (nestedCommutator A B m)).IsClosable

theorem hasNestedCommutators_iff (A B : X →ₗ.[ℂ] X) :
    HasNestedCommutators A B ↔
      B.IsClosed ∧ ∀ m : ℕ,
        A.domain ≤ (rawCommutatorStep A (nestedCommutator A B m)).domain ∧
          (rawCommutatorStep A (nestedCommutator A B m)).IsClosable := by rfl

namespace HasNestedCommutators

variable {A B : X →ₗ.[ℂ] X}

theorem isClosed (hAB : HasNestedCommutators A B) : ∀ m : ℕ, (nestedCommutator A B m).IsClosed
  | 0 => hAB.1
  | m + 1 => (hAB.2 m).2.closure_isClosed

theorem domain_le (hAB : HasNestedCommutators A B) (m : ℕ) :
    A.domain ≤ (nestedCommutator A B m).domain := fun _ hx ↦
  let ⟨_, h, _⟩ := mem_commutatorPreDomain_iff.mp ((hAB.2 m).1 hx); h

theorem maps_domain (hAB : HasNestedCommutators A B) (m : ℕ) {x : X} (hx : x ∈ A.domain) :
    nestedCommutator A B m ⟨x, hAB.domain_le m hx⟩ ∈ A.domain :=
  let ⟨_, _, _, h⟩ := mem_commutatorPreDomain_iff.mp ((hAB.2 m).1 hx); h

theorem a_maps_to_domain (hAB : HasNestedCommutators A B) (m : ℕ) {x : X} (hx : x ∈ A.domain) :
    A ⟨x, hx⟩ ∈ (nestedCommutator A B m).domain :=
  let ⟨_, _, h, _⟩ := mem_commutatorPreDomain_iff.mp ((hAB.2 m).1 hx); h

theorem apply_succ (hAB : HasNestedCommutators A B) (m : ℕ) {x : X} (hx : x ∈ A.domain) :
    nestedCommutator A B (m + 1) ⟨x, hAB.domain_le (m + 1) hx⟩ =
      nestedCommutator A B m ⟨A ⟨x, hx⟩, hAB.a_maps_to_domain m hx⟩ -
        A ⟨nestedCommutator A B m ⟨x, hAB.domain_le m hx⟩, hAB.maps_domain m hx⟩ := by
  have hx_raw := (hAB.2 m).1 hx
  have hval := LinearPMap.apply_comp_inclusion
    (by rw [nestedCommutator_succ]; exact LinearPMap.le_closure _ :
      rawCommutatorStep A (nestedCommutator A B m) ≤ nestedCommutator A B (m + 1)) ⟨x, hx_raw⟩
  rw [rawCommutatorStep_apply A _ hx (hAB.domain_le m hx) (hAB.a_maps_to_domain m hx)
    (hAB.maps_domain m hx) (hx := hx_raw)] at hval
  exact hval.symm

theorem comm_apply (hAB : HasNestedCommutators A B) (m : ℕ) {x : X} (hx : x ∈ A.domain) :
    A ⟨nestedCommutator A B m ⟨x, hAB.domain_le m hx⟩, hAB.maps_domain m hx⟩ =
      nestedCommutator A B m ⟨A ⟨x, hx⟩, hAB.a_maps_to_domain m hx⟩ -
        nestedCommutator A B (m + 1) ⟨x, hAB.domain_le (m + 1) hx⟩ := by
  rw [hAB.apply_succ m hx]; abel

end HasNestedCommutators

/-! ### Section 3: Closed Graph Boundedness `{B, A^m} R_A(lam)` and Resolvent Identity -/

section ResolventCommutator

variable [CompleteSpace X]

/-- Bounded linear operator `{B, A^m} R_A(lam) ∈ L(X)` obtained by the closed graph theorem
from `(nestedCommutator A B m).IsClosed` and `R_A(lam)(X) ⊆ D(A) ⊆ D({B, A^m})`. -/
def nestedCommutatorResolvent (A B : X →ₗ.[ℂ] X) (hAB : HasNestedCommutators A B)
    (m : ℕ) {lam : ℂ} (hlam : lam ∈ A.resolventSet) : X →L[ℂ] X :=
  let mem (y : X) : A.resolvent lam y ∈ (nestedCommutator A B m).domain :=
    hAB.domain_le m (LinearPMap.resolvent_mem_domain hlam y)
  let g : X →ₗ[ℂ] X :=
    { toFun := fun y ↦ nestedCommutator A B m ⟨A.resolvent lam y, mem y⟩
      map_add' := fun y z ↦ by
        rw [show (⟨A.resolvent lam (y + z), mem (y + z)⟩ : (nestedCommutator A B m).domain) =
            ⟨A.resolvent lam y, mem y⟩ + ⟨A.resolvent lam z, mem z⟩ from
          Subtype.ext ((A.resolvent lam).map_add y z), (nestedCommutator A B m).map_add]
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, show (⟨A.resolvent lam (c • y), mem (c • y)⟩ :
            (nestedCommutator A B m).domain) = c • ⟨A.resolvent lam y, mem y⟩ from
          Subtype.ext ((A.resolvent lam).map_smul c y), (nestedCommutator A B m).map_smul] }
  ContinuousLinearMap.ofIsClosedGraph <| by
    let phi : X × X → X × X := fun p ↦ (A.resolvent lam p.1, p.2)
    rw [show (g.graph : Set (X × X)) =
        phi ⁻¹' ((nestedCommutator A B m).graph : Set (X × X)) from by
      ext ⟨y, z⟩
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_graph_iff,
        LinearPMap.mem_graph_iff, phi, g, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun hyz ↦ ⟨⟨A.resolvent lam y, mem y⟩, rfl, hyz.symm⟩,
        fun ⟨w, hw1, hw2⟩ ↦ by rw [show w = ⟨A.resolvent lam y, mem y⟩ from
          Subtype.ext hw1] at hw2; exact hw2.symm⟩]
    exact (hAB.isClosed m).preimage
      (((A.resolvent lam).continuous.comp continuous_fst).prodMk continuous_snd)

@[simp] theorem nestedCommutatorResolvent_apply (A B : X →ₗ.[ℂ] X) (hAB : HasNestedCommutators A B)
    (m : ℕ) {lam : ℂ} (hlam : lam ∈ A.resolventSet) (y : X) :
    nestedCommutatorResolvent A B hAB m hlam y =
      nestedCommutator A B m
        ⟨A.resolvent lam y, hAB.domain_le m (LinearPMap.resolvent_mem_domain hlam y)⟩ := by rfl

/-- Resolvent commutator identity (`revision.tex:257-266, 280-288`): for `x ∈ D(A)` and
`lam ∈ ρ(A)`, `{B, A^m} R_A(lam) x - R_A(lam) ({B, A^m} x) = R_A(lam) ({B, A^{m+1}} R_A(lam) x)`.
-/
theorem nestedCommutatorResolvent_sub_apply (A B : X →ₗ.[ℂ] X) (hAB : HasNestedCommutators A B)
    (m : ℕ) {lam : ℂ} (hlam : lam ∈ A.resolventSet) {x : X} (hx : x ∈ A.domain) :
    nestedCommutatorResolvent A B hAB m hlam x -
        A.resolvent lam (nestedCommutator A B m ⟨x, hAB.domain_le m hx⟩) =
      A.resolvent lam (nestedCommutatorResolvent A B hAB (m + 1) hlam x) := by
  have hy := LinearPMap.resolvent_mem_domain hlam x
  have hQAy : nestedCommutator A B m ⟨A ⟨A.resolvent lam x, hy⟩, hAB.a_maps_to_domain m hy⟩ =
      lam • nestedCommutator A B m ⟨A.resolvent lam x, hAB.domain_le m hy⟩ -
        nestedCommutator A B m ⟨x, hAB.domain_le m hx⟩ := by
    rw [show (⟨A ⟨A.resolvent lam x, hy⟩, hAB.a_maps_to_domain m hy⟩ :
        (nestedCommutator A B m).domain) =
        lam • ⟨A.resolvent lam x, hAB.domain_le m hy⟩ - ⟨x, hAB.domain_le m hx⟩ from
      Subtype.ext (LinearPMap.apply_resolvent hlam x),
      (nestedCommutator A B m).map_sub, (nestedCommutator A B m).map_smul]
  rw [nestedCommutatorResolvent_apply A B hAB (m + 1) hlam x, hAB.apply_succ m hy, hQAy,
    sub_right_comm, (A.resolvent lam).map_sub, LinearPMap.resolvent_smul_sub_apply hlam
      ⟨nestedCommutator A B m ⟨A.resolvent lam x, hAB.domain_le m hy⟩, hAB.maps_domain m hy⟩,
    nestedCommutatorResolvent_apply]

end ResolventCommutator

/-! ### Section 4: Inequality `\eqref{ComIneq}` and Series Summability -/

section Bounds

variable [CompleteSpace X]

/-- Exponential commutator growth bound `\eqref{ComIneq}` (`revision.tex:211-214`):
`‖{B, A^m} R_A(lam)‖ ≤ K₁ η^m / |lam - a|` for all `m ∈ ℕ` and `lam ∈ Σ_{a, φ}`. -/
def HasNestedCommutatorBound (A B : X →ₗ.[ℂ] X) (hAB : HasNestedCommutators A B)
    (a φ K₁ η : ℝ) : Prop :=
  0 < K₁ ∧ 0 < η ∧ ∀ (m : ℕ) {lam : ℂ}, lam ∈ pazySector a φ →
    ∀ (hlam : lam ∈ A.resolventSet),
      ‖nestedCommutatorResolvent A B hAB m hlam‖ ≤ K₁ * η ^ m / ‖lam - (a : ℂ)‖

theorem hasNestedCommutatorBound_iff (A B : X →ₗ.[ℂ] X) (hAB : HasNestedCommutators A B)
    (a φ K₁ η : ℝ) :
    HasNestedCommutatorBound A B hAB a φ K₁ η ↔
      0 < K₁ ∧ 0 < η ∧ ∀ (m : ℕ) {lam : ℂ}, lam ∈ pazySector a φ →
        ∀ (hlam : lam ∈ A.resolventSet),
          ‖nestedCommutatorResolvent A B hAB m hlam‖ ≤ K₁ * η ^ m / ‖lam - (a : ℂ)‖ := by rfl

namespace HasNestedCommutatorBound

variable {A B : X →ₗ.[ℂ] X} {hAB : HasNestedCommutators A B} {a φ K₁ η : ℝ}

theorem k1_pos (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) : 0 < K₁ := hB.1
theorem eta_pos (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) : 0 < η := hB.2.1
theorem norm_le (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) (m : ℕ) {lam : ℂ}
    (hsec : lam ∈ pazySector a φ) (hlam : lam ∈ A.resolventSet) :
    ‖nestedCommutatorResolvent A B hAB m hlam‖ ≤ K₁ * η ^ m / ‖lam - (a : ℂ)‖ :=
  hB.2.2 m hsec hlam

end HasNestedCommutatorBound

private lemma add_one_mem_pazySector {a φ : ℝ} (hφ : Real.pi / 2 < φ) :
    ((a : ℂ) + 1) ∈ pazySector a φ := by
  rw [mem_pazySector_iff]
  have hsub : ((a : ℂ) + 1) - (a : ℂ) = 1 := by ring
  refine ⟨fun h ↦ one_ne_zero (hsub.symm.trans (sub_eq_zero.mpr h)), ?_⟩
  rw [hsub, Complex.arg_one, abs_zero]; linarith [Real.pi_pos]

/-- Pointwise geometric growth bound on `{B, A^m} x` for `x ∈ D(A)`, deduced from
`\eqref{ComIneq}` at `lam = a + 1 ∈ Σ_{a, φ}` using `x = R_A(a + 1)((a + 1) x - A x)`. -/
theorem norm_nestedCommutator_le_of_bound {A B : X →ₗ.[ℂ] X} {hAB : HasNestedCommutators A B}
    {a φ K K₁ η : ℝ} (hA : IsPazySectorial A a φ K)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) (m : ℕ) (x : A.domain) :
    ‖nestedCommutator A B m ⟨x, hAB.domain_le m x.2⟩‖ ≤
      (K₁ * ‖(a + 1 : ℂ) • (x : X) - A x‖) * η ^ m := by
  have hmem : (a + 1 : ℂ) ∈ pazySector a φ := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      add_one_mem_pazySector (a := a) hA.pi_div_two_lt
  have hlam : (a + 1 : ℂ) ∈ A.resolventSet := hA.pazySector_subset hmem
  let y : X := (a + 1 : ℂ) • (x : X) - A x
  rw [show nestedCommutator A B m ⟨x, hAB.domain_le m x.2⟩ =
      nestedCommutatorResolvent A B hAB m hlam y from by
    rw [nestedCommutatorResolvent_apply]
    exact congrArg (nestedCommutator A B m)
      (Subtype.ext (LinearPMap.resolvent_smul_sub_apply hlam x).symm)]
  have hnorm : ‖nestedCommutatorResolvent A B hAB m hlam‖ ≤ K₁ * η ^ m := by
    have hle := hB.norm_le m hmem hlam
    rwa [show (a + 1 : ℂ) - (a : ℂ) = 1 by ring, norm_one, div_one] at hle
  calc ‖nestedCommutatorResolvent A B hAB m hlam y‖
      ≤ ‖nestedCommutatorResolvent A B hAB m hlam‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K₁ * η ^ m) * ‖y‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg y)
    _ = (K₁ * ‖y‖) * η ^ m := by ring

/-- Summability of `∑' m, (t^m / m!) • {B, A^m} x` for every `x ∈ D(A)` and `t : ℝ`. -/
theorem summable_nestedCommutator_series {A B : X →ₗ.[ℂ] X} {hAB : HasNestedCommutators A B}
    {a φ K K₁ η : ℝ} (hA : IsPazySectorial A a φ K)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) (t : ℝ) (x : A.domain) :
    Summable (fun m : ℕ ↦
      (t ^ m / (m.factorial : ℝ)) • nestedCommutator A B m ⟨x, hAB.domain_le m x.2⟩) := by
  let C : ℝ := K₁ * ‖(a + 1 : ℂ) • (x : X) - A x‖
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|t| * η)).mul_left C)
    fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  calc (|t| ^ m / (m.factorial : ℝ)) * ‖nestedCommutator A B m ⟨x, hAB.domain_le m x.2⟩‖
      ≤ (|t| ^ m / (m.factorial : ℝ)) * (C * η ^ m) :=
          mul_le_mul_of_nonneg_left (norm_nestedCommutator_le_of_bound hA hB m x) (by positivity)
    _ = C * ((|t| * η) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring

end Bounds

/-! ### Section 5: Shift `A - a I` Invariance (`WLOG a = 0`, `revision.tex:226`) -/

section SubScalarInvariance

theorem rawCommutatorStep_subScalar (A Q : X →ₗ.[ℂ] X) (a : ℂ) :
    rawCommutatorStep (LinearPMap.subScalar A a) Q = rawCommutatorStep A Q := by
  have hdom : (rawCommutatorStep (LinearPMap.subScalar A a) Q).domain =
      (rawCommutatorStep A Q).domain := by
    ext x
    simp only [rawCommutatorStep_domain, mem_commutatorPreDomain_iff, LinearPMap.subScalar_domain]
    refine ⟨fun ⟨hxA, hxQ, hAx, hQx⟩ ↦ ⟨hxA, hxQ, ?_, hQx⟩,
      fun ⟨hxA, hxQ, hAx, hQx⟩ ↦ ⟨hxA, hxQ, ?_, hQx⟩⟩
    · rw [LinearPMap.subScalar_apply] at hAx
      exact (Submodule.sub_mem_iff_left Q.domain (Q.domain.smul_mem a hxQ)).mp hAx
    · rw [LinearPMap.subScalar_apply]; exact Q.domain.sub_mem hAx (Q.domain.smul_mem a hxQ)
  refine LinearPMap.ext hdom fun x hx1 hx2 ↦ ?_
  obtain ⟨hxA1, hxQ1, hAx1, hQx1⟩ := mem_commutatorPreDomain_iff.mp hx1
  obtain ⟨hxA2, hxQ2, hAx2, hQx2⟩ := mem_commutatorPreDomain_iff.mp hx2
  rw [rawCommutatorStep_apply (LinearPMap.subScalar A a) Q hxA1 hxQ1 hAx1 hQx1 (hx := hx1),
    rawCommutatorStep_apply A Q hxA2 hxQ2 hAx2 hQx2 (hx := hx2),
    show Q ⟨(LinearPMap.subScalar A a) ⟨x, hxA1⟩, hAx1⟩ =
        Q ⟨A ⟨x, hxA2⟩, hAx2⟩ - a • Q ⟨x, hxQ2⟩ from by
      rw [show (⟨(LinearPMap.subScalar A a) ⟨x, hxA1⟩, hAx1⟩ : Q.domain) =
          ⟨A ⟨x, hxA2⟩, hAx2⟩ - a • ⟨x, hxQ2⟩ from
        Subtype.ext (LinearPMap.subScalar_apply A a ⟨x, hxA1⟩), Q.map_sub, Q.map_smul],
    LinearPMap.subScalar_apply A a ⟨Q ⟨x, hxQ1⟩, hQx1⟩]; abel

theorem nestedCommutator_subScalar (A B : X →ₗ.[ℂ] X) (a : ℂ) (m : ℕ) :
    nestedCommutator (LinearPMap.subScalar A a) B m = nestedCommutator A B m := by
  induction m with
  | zero => simp
  | succ m ih => rw [nestedCommutator_succ, nestedCommutator_succ, ih, rawCommutatorStep_subScalar]

theorem hasNestedCommutators_subScalar_iff (A B : X →ₗ.[ℂ] X) (a : ℂ) :
    HasNestedCommutators (LinearPMap.subScalar A a) B ↔ HasNestedCommutators A B := by
  simp only [hasNestedCommutators_iff, LinearPMap.subScalar_domain, nestedCommutator_subScalar,
    rawCommutatorStep_subScalar]

theorem hasNestedCommutators_subScalar {A B : X →ₗ.[ℂ] X}
    (hAB : HasNestedCommutators A B) (a : ℂ) :
    HasNestedCommutators (LinearPMap.subScalar A a) B :=
  (hasNestedCommutators_subScalar_iff A B a).mpr hAB

section Complete

variable [CompleteSpace X]

theorem nestedCommutatorResolvent_subScalar {A B : X →ₗ.[ℂ] X}
    (hAB : HasNestedCommutators A B) (a : ℂ) (m : ℕ) {lam : ℂ}
    (hlam : lam + a ∈ A.resolventSet) :
    nestedCommutatorResolvent (LinearPMap.subScalar A a) B
        (hasNestedCommutators_subScalar hAB a) m
        (TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr hlam) =
      nestedCommutatorResolvent A B hAB m hlam := by
  ext y
  rw [nestedCommutatorResolvent_apply, nestedCommutatorResolvent_apply]
  have hres := TauCeti.LinearPMap.resolvent_subScalar hlam
  exact (LinearPMap.dExt_iff.mp (nestedCommutator_subScalar A B a m)).2 (by dsimp only; rw [hres])

theorem hasNestedCommutatorBound_subScalar {A B : X →ₗ.[ℂ] X}
    {hAB : HasNestedCommutators A B} {a φ K₁ η : ℝ}
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) :
    HasNestedCommutatorBound (LinearPMap.subScalar A (a : ℂ)) B
      (hasNestedCommutators_subScalar hAB (a : ℂ)) 0 φ K₁ η := by
  refine ⟨hB.k1_pos, hB.eta_pos, fun m {lam} hsec hlam ↦ ?_⟩
  have hlam' : lam + (a : ℂ) ∈ A.resolventSet :=
    TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp hlam
  have hsec' : lam + (a : ℂ) ∈ pazySector a φ := by
    rw [mem_pazySector_iff, Complex.ofReal_zero, sub_zero] at hsec
    rw [mem_pazySector_iff]
    exact ⟨fun h ↦ hsec.1 (by simpa [add_sub_cancel_right] using congrArg (· - (a : ℂ)) h),
      by simpa [add_sub_cancel_right] using hsec.2⟩
  rw [nestedCommutatorResolvent_subScalar hAB (a : ℂ) m hlam']
  simpa [add_sub_cancel_right, Complex.ofReal_zero, sub_zero] using hB.norm_le m hsec' hlam'

end Complete

end SubScalarInvariance

end UnboundedCommutators

/-! ### Section 6: Erratum #1 Counterexample (`revision.tex:194`) -/

section Erratum1

private lemma isClosed_toPMap_top {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : (T.toLinearMap.toPMap ⊤).IsClosed := by
  rw [LinearPMap.IsClosed, show ((T.toLinearMap.toPMap ⊤).graph : Set (X × X)) =
      (fun p : X × X ↦ p.2 - T p.1) ⁻¹' {0} from by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨w, hw1, hw2⟩ ↦ by
        rw [← hw2, show (T.toLinearMap.toPMap ⊤) w = T x from by rw [← hw1]; rfl, sub_self],
      fun h ↦ ⟨⟨x, Submodule.mem_top⟩, rfl, (sub_eq_zero.mp h).symm⟩⟩]
  exact isClosed_singleton.preimage (continuous_snd.sub (T.continuous.comp continuous_fst))

private lemma neg_id_sector_norm_le {lam : ℂ} (hlam : lam ∈ pazySector 0 (3 * Real.pi / 4)) :
    ‖lam‖ ≤ Real.sqrt 2 * ‖lam + 1‖ := by
  rw [mem_pazySector_iff, Complex.ofReal_zero, sub_zero] at hlam
  have hcos_gt : -(Real.sqrt 2 / 2) < Real.cos lam.arg := by
    have hlt := Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlam.2
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four] at hlt
    rwa [Real.cos_abs] at hlt
  rw [Complex.cos_arg hlam.1] at hcos_gt
  have hre : -(Real.sqrt 2 / 2) * ‖lam‖ < lam.re :=
    (lt_div_iff₀ (norm_pos_iff.mpr hlam.1)).mp hcos_gt
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq' : (‖lam‖ / Real.sqrt 2) ^ 2 ≤ ‖lam + 1‖ ^ 2 := by
    rw [div_pow, hsqrt2_sq]
    have hlam_sq : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hadd_sq : ‖lam + 1‖ ^ 2 = (lam.re + 1) ^ 2 + lam.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
    have hdiv2 : 2 * (‖lam‖ / Real.sqrt 2) = Real.sqrt 2 * ‖lam‖ := by
      rw [← mul_div_assoc, div_eq_iff hsqrt2_pos.ne']; nlinarith [Real.mul_self_sqrt zero_le_two]
    nlinarith [sq_nonneg (‖lam‖ / Real.sqrt 2 - 1),
      show (‖lam‖ / Real.sqrt 2 - 1) ^ 2 = ‖lam‖ ^ 2 / 2 - Real.sqrt 2 * ‖lam‖ + 1 by
        rw [sub_sq, div_pow, hsqrt2_sq]; linarith]
  exact ((div_le_iff₀ hsqrt2_pos).mp ((abs_le_of_sq_le_sq' hsq' (norm_nonneg _)).2)).trans_eq
    (mul_comm _ _)

private lemma neg_id_isPazySectorial :
    IsPazySectorial ((-ContinuousLinearMap.id ℂ ℂ).toLinearMap.toPMap ⊤)
      0 (3 * Real.pi / 4) (Real.sqrt 2) := by
  let A : ℂ →ₗ.[ℂ] ℂ := (-ContinuousLinearMap.id ℂ ℂ).toLinearMap.toPMap ⊤
  have hres_at : ∀ lam ∈ pazySector 0 (3 * Real.pi / 4),
      LinearPMap.IsResolventAt A lam ((lam + 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ) := by
    intro lam hlam
    have hne : lam + 1 ≠ 0 := fun h0 ↦ (mem_pazySector_iff.mp hlam).1
      (norm_le_zero_iff.mp (by simpa [h0] using neg_id_sector_norm_le hlam))
    refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
    · change lam • ((lam + 1)⁻¹ • y) - (-((lam + 1)⁻¹ • y)) = y
      simp only [smul_eq_mul, sub_neg_eq_add]; field_simp
    · change (lam + 1)⁻¹ • (lam • (x : ℂ) - (-(x : ℂ))) = (x : ℂ)
      simp only [smul_eq_mul, sub_neg_eq_add]; field_simp
  rw [isPazySectorial_iff]
  refine ⟨isClosed_toPMap_top _, by simp, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by positivity, fun lam hlam ↦ (hres_at lam hlam).mem_resolventSet, fun lam hlam ↦ ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt (hres_at lam hlam), norm_smul,
    ContinuousLinearMap.norm_id, mul_one, norm_inv]
  have hlam0 : lam ≠ 0 := (mem_pazySector_iff.mp hlam).1
  have hadd_pos : 0 < ‖lam + 1‖ := norm_pos_iff.mpr fun h0 ↦
    hlam0 (norm_le_zero_iff.mp (by simpa [h0] using neg_id_sector_norm_le hlam))
  rw [Complex.ofReal_zero, sub_zero, inv_eq_one_div,
    div_le_div_iff₀ hadd_pos (norm_pos_iff.mpr hlam0), one_mul]
  exact neg_id_sector_norm_le hlam

/-- Erratum #1 counterexample (`revision.tex:194`):
On `X = ℂ` with `A = -I` and `B = 2 I`, starting `{Q_m}` at `Q₀ := A` instead of `B` satisfies
all hypotheses of Lemma 1 (`A` is sectorial, `B` is closed with `B D(A) ⊆ D(A)`, `Q_m` are
closed on `ℂ` with `Q_{m+1} = 0`, and `\eqref{ComIneq}` holds with `K₁ = √2`, `η = 1`), yet at
`t = 1`, `x = 1`, `B (T_1 1) = 2 * exp(-1) ≠ -exp(-1) = T_1 (∑' m, (1^m / m!) • Q_m 1)`. -/
theorem erratum1_baseCase_A_counterexample :
    let A : ℂ →ₗ.[ℂ] ℂ := (-ContinuousLinearMap.id ℂ ℂ).toLinearMap.toPMap ⊤
    let B : ℂ →ₗ.[ℂ] ℂ := ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ).toLinearMap.toPMap ⊤
    let Q : ℕ → (ℂ →ₗ.[ℂ] ℂ) := Nat.rec A (fun _ q ↦ (rawCommutatorStep A q).closure)
    ∃ (hA : IsPazySectorial A 0 (3 * Real.pi / 4) (Real.sqrt 2))
      (hBdom : A.domain ≤ B.domain) (hQdom : ∀ m : ℕ, A.domain ≤ (Q m).domain),
      B.IsClosed ∧
      (∀ m : ℕ, A.domain ≤ (rawCommutatorStep A (Q m)).domain ∧
        (rawCommutatorStep A (Q m)).IsClosable ∧ (Q m).IsClosed) ∧
      (∀ (m : ℕ) {lam : ℂ}, lam ∈ pazySector 0 (3 * Real.pi / 4) →
        ∀ (hlam : lam ∈ A.resolventSet) (y : ℂ),
          ‖Q m ⟨A.resolvent lam y, hQdom m (LinearPMap.resolvent_mem_domain hlam y)⟩‖ ≤
            (Real.sqrt 2 * (1 : ℝ) ^ m / ‖lam - (0 : ℝ)‖) * ‖y‖) ∧
      B ⟨(semigroupOfPazy A hA).realOperator 1 1,
          hBdom (semigroupOfPazy_apply_mem_domain A hA zero_lt_one 1)⟩ =
        2 * Complex.exp (-1) ∧
      (semigroupOfPazy A hA).realOperator 1
          (∑' m : ℕ, ((1 : ℝ) ^ m / (m.factorial : ℝ)) •
            Q m ⟨1, hQdom m Submodule.mem_top⟩) =
        -Complex.exp (-1) ∧
      B ⟨(semigroupOfPazy A hA).realOperator 1 1,
          hBdom (semigroupOfPazy_apply_mem_domain A hA zero_lt_one 1)⟩ ≠
        (semigroupOfPazy A hA).realOperator 1
          (∑' m : ℕ, ((1 : ℝ) ^ m / (m.factorial : ℝ)) •
            Q m ⟨1, hQdom m Submodule.mem_top⟩) := by
  intro A B Q
  have hA := neg_id_isPazySectorial
  let Z : ℂ →ₗ.[ℂ] ℂ := (0 : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤
  have hZ_cl : Z.IsClosed := isClosed_toPMap_top 0
  have hstepAA : rawCommutatorStep A A = Z :=
    LinearPMap.ext (by ext x; simp [A, Z]) fun x _ _ ↦ sub_self _
  have hstepAZ : rawCommutatorStep A Z = Z :=
    LinearPMap.ext (by ext x; simp [A, Z]) fun x _ _ ↦ by change (0 : ℂ) - (-0) = 0; simp
  have hZ_closure : Z.closure = Z :=
    (LinearPMap.le_of_le_graph (by
      rw [← hZ_cl.isClosable.graph_closure_eq_closure_graph,
        hZ_cl.submodule_topologicalClosure_eq])).antisymm (LinearPMap.le_closure _)
  have hQ_eq : ∀ m : ℕ, Q (m + 1) = Z := fun m ↦ by
    induction m with
    | zero => change (rawCommutatorStep A A).closure = Z; rw [hstepAA, hZ_closure]
    | succ m ih =>
      change (rawCommutatorStep A (Q (m + 1))).closure = Z; rw [ih, hstepAZ, hZ_closure]
  have hQdom : ∀ m : ℕ, A.domain ≤ (Q m).domain := fun m ↦ by
    cases m with | zero => exact le_rfl | succ m => rw [hQ_eq m]; exact fun _ _ ↦ Submodule.mem_top
  have hBdom : A.domain ≤ B.domain := fun _ _ ↦ Submodule.mem_top
  have hid : (StronglyContinuousSemigroup.id ℂ).IsComplexLinear :=
    (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun _ _ _ ↦ by simp
  have hgen : ((StronglyContinuousSemigroup.id ℂ).expShift 1).complexGenerator
      (hid.expShift 1) = A := by
    have hid_gen : (StronglyContinuousSemigroup.id ℂ).complexGenerator hid =
        (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ :=
      (StronglyContinuousSemigroup.id ℂ).complexGenerator_eq_of_generator_eq_restrictScalars hid
        (by rw [StronglyContinuousSemigroup.id_generator_eq_zero]
            exact LinearPMap.ext (by ext x; simp) fun x _ _ ↦ by
              rw [LinearPMap.restrictScalars_apply]; simp)
    rw [StronglyContinuousSemigroup.complexGenerator_expShift _ hid 1, hid_gen]
    exact LinearPMap.ext (by simp [A]) fun x _ _ ↦ by rw [LinearPMap.subScalar_apply]; simp [A]
  have hS_real (z : ℂ) : (semigroupOfPazy A hA).realOperator 1 z = Complex.exp (-1) * z := by
    rw [← semigroupOfPazy_eq_of_complexGenerator (hid.expShift 1) hA hgen,
      StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ _ _ zero_le_one,
      StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply_apply]
    simp [Complex.ofReal_exp, mul_comm]
  have htsum : (∑' m : ℕ, ((1 : ℝ) ^ m / (m.factorial : ℝ)) •
      Q m ⟨1, hQdom m Submodule.mem_top⟩) = -1 := by
    rw [tsum_eq_single 0 fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [(LinearPMap.dExt_iff.mp (hQ_eq k)).2 (x := ⟨1, hQdom (k + 1) Submodule.mem_top⟩)
        (y := ⟨1, Submodule.mem_top⟩) rfl]; simp [Z]]
    simp [Q, A]
  have hL : B ⟨(semigroupOfPazy A hA).realOperator 1 1,
      hBdom (semigroupOfPazy_apply_mem_domain A hA zero_lt_one 1)⟩ = 2 * Complex.exp (-1) := by
    change (2 : ℂ) * ((semigroupOfPazy A hA).realOperator 1 1) = 2 * Complex.exp (-1)
    rw [hS_real, mul_one]
  have hR : (semigroupOfPazy A hA).realOperator 1
      (∑' m : ℕ, ((1 : ℝ) ^ m / (m.factorial : ℝ)) • Q m ⟨1, hQdom m Submodule.mem_top⟩) =
      -Complex.exp (-1) := by rw [htsum, hS_real, mul_neg, mul_one]
  refine ⟨hA, hBdom, hQdom, isClosed_toPMap_top _, fun m ↦ ?_, fun m {lam} hsec hlam y ↦ ?_,
    hL, hR, ?_⟩
  · cases m with
    | zero =>
      exact ⟨fun x hx ↦ ⟨hx, hx, Submodule.mem_top, Submodule.mem_top⟩,
        by change (rawCommutatorStep A A).IsClosable; rw [hstepAA]; exact hZ_cl.isClosable,
        isClosed_toPMap_top _⟩
    | succ m =>
      rw [hQ_eq m]
      exact ⟨fun x hx ↦ ⟨hx, Submodule.mem_top, Submodule.mem_top, Submodule.mem_top⟩,
        by rw [hstepAZ]; exact hZ_cl.isClosable, hZ_cl⟩
  · cases m with
    | zero =>
      change ‖-(A.resolvent lam y)‖ ≤ (Real.sqrt 2 * (1 : ℝ) ^ 0 / ‖lam - (0 : ℝ)‖) * ‖y‖
      rw [pow_zero, mul_one, Complex.ofReal_zero, norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hA.norm_resolvent_le hsec) (norm_nonneg y))
    | succ m =>
      rw [(LinearPMap.dExt_iff.mp (hQ_eq m)).2
        (x := ⟨A.resolvent lam y, hQdom (m + 1) (LinearPMap.resolvent_mem_domain hlam y)⟩)
        (y := ⟨A.resolvent lam y, Submodule.mem_top⟩) rfl,
        show Z ⟨A.resolvent lam y, Submodule.mem_top⟩ = 0 from rfl, norm_zero]
      positivity
  · intro heq; rw [hL, hR] at heq
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero (-1))
      (by linear_combination heq : (3 : ℂ) * Complex.exp (-1) = 0)

end Erratum1

end Papers.arxiv_2308_05615
end
