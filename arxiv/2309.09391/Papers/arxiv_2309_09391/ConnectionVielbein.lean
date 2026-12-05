module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Dennis Xavier, "Towards a dual
   formulation of quantum gravity via metric-curvature bijections", arXiv:2309.09391 (v1),
   https://arxiv.org/abs/2309.09391v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09391.RadialRecoveryMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bijection Between Radial Spin Connections and Vielbeins

Formalizes Section 6 (`\label{cl2}`, Theorem 2 `\label{th2}`) of `arXiv:2309.09391v1`,
establishing the bijection between `C^∞` skew-adjoint Fock–Schwinger torsionless spin
connections on a star-convex open neighborhood `U ∋ 0` and `C^∞` invertible vielbeins
satisfying the radial gauge conditions `\eqref{one}`–`\eqref{three}`.

## Main declarations

* `Papers.arxiv_2309_09391.IsRadialVielbeinOne`,
  `Papers.arxiv_2309_09391.IsRadialVielbeinTwo`,
  `Papers.arxiv_2309_09391.IsRadialVielbeinThree`: radial vielbein gauge conditions
  `\eqref{one}`–`\eqref{three}`.
* `Papers.arxiv_2309_09391.vielbeinCLM_zero_eq_id`: `e(0) = I` from `\eqref{one}`.
* `Papers.arxiv_2309_09391.connComponent_leviCivitaSpinConn_curryLeft_id`: radial contraction
  of the Levi-Civita spin connection under `\eqref{one}` and `\eqref{two}`.
* `Papers.arxiv_2309_09391.isFockSchwingerForm_leviCivitaSpinConn_iff`: equivalence between
  the Fock–Schwinger gauge for `leviCivitaSpinConn e` and `\eqref{three}`.
* `Papers.arxiv_2309_09391.vielbeinFromSpinConn_leviCivitaSpinConn`: left inverse identity
  `e(ω(e)) = e`.
* `Papers.arxiv_2309_09391.isRadialVielbeinThree_vielbeinFromSpinConn`: gauge conditions
  `\eqref{one}`–`\eqref{three}` and right inverse `ω(e(ω)) = ω` (`\eqref{yuz}`).
* `Papers.arxiv_2309_09391.spinConnVielbeinEquiv`: Theorem 2 bijection on `U`.

## Source correspondence

* `main.tex` (`arXiv:2309.09391v1`), Section 6 (`\label{cl2}`,
  Theorem 2 `\label{th2}`, eqs. `\eqref{one}`–`\eqref{three}`, `\eqref{yuz}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped RealInnerProductSpace Topology

section RadialVielbeinConditions

/-- First radial vielbein gauge condition `\eqref{one}` (`x^μ e^a_μ(x) = x^a`). -/
def IsRadialVielbeinOne {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, e x ![x] = x

theorem isRadialVielbeinOne_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsRadialVielbeinOne e U = (∀ x ∈ U, e x ![x] = x) :=
  (rfl)

@[simp]
theorem isRadialVielbeinOne_iff {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsRadialVielbeinOne e U ↔ ∀ x ∈ U, e x ![x] = x :=
  Iff.rfl

/-- Matrix-component form of `\eqref{one}`: `∑ μ, x μ * e^a_μ(x) = x a`. -/
theorem isRadialVielbeinOne_iff_matrix {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsRadialVielbeinOne e U ↔
      ∀ x ∈ U, ∀ a : Fin d, ∑ μ : Fin d, x μ * vielbeinMatrix e x a μ = x a := by
  rw [isRadialVielbeinOne_iff]
  refine forall₂_congr fun x _ ↦ ?_
  have hcomp : ∀ a : Fin d, (e x ![x]) a = ∑ μ : Fin d, x μ * vielbeinMatrix e x a μ := by
    intro a
    rw [← vielbeinCLM_apply, ← toEuclideanCLM_vielbeinMatrix, Matrix.toEuclideanCLM_apply_apply]
    simp only [vielbeinMatrix_apply]
    exact Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
  exact ⟨fun h a ↦ by rw [← hcomp a, h], fun h ↦ PiLp.ext fun a ↦ by rw [hcomp a, h a]⟩

/-- Second radial vielbein gauge condition `\eqref{two}` (`x^a e^a_μ(x) = x^μ`). -/
def IsRadialVielbeinTwo {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, (vielbeinCLM e x).adjoint x = x

theorem isRadialVielbeinTwo_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsRadialVielbeinTwo e U = (∀ x ∈ U, (vielbeinCLM e x).adjoint x = x) :=
  (rfl)

@[simp]
theorem isRadialVielbeinTwo_iff {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsRadialVielbeinTwo e U ↔ ∀ x ∈ U, (vielbeinCLM e x).adjoint x = x :=
  Iff.rfl

/-- Matrix-component form of `\eqref{two}`: `∑ a, x a * e^a_μ(x) = x μ`. -/
theorem isRadialVielbeinTwo_iff_matrix {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsRadialVielbeinTwo e U ↔
      ∀ x ∈ U, ∀ μ : Fin d, ∑ a : Fin d, x a * vielbeinMatrix e x a μ = x μ := by
  rw [isRadialVielbeinTwo_iff]
  refine forall₂_congr fun x _ ↦ ?_
  have hcomp : ∀ μ : Fin d, ((vielbeinCLM e x).adjoint x) μ =
      ∑ a : Fin d, x a * vielbeinMatrix e x a μ := by
    intro μ
    rw [← toEuclideanCLM_vielbeinMatrix, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  exact ⟨fun h μ ↦ by rw [← hcomp μ, h], fun h ↦ PiLp.ext fun μ ↦ by rw [hcomp μ, h μ]⟩

/-- Third radial vielbein gauge condition `\eqref{three}`
(`i_a L_{\mathfrak r} e^b = i_b L_{\mathfrak r} e^a`). -/
def IsRadialVielbeinThree {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, ∀ a b : Fin d,
    (lieDerivForm (id : E d → E d) (vielbeinForm e b) x).curryLeft (dualVec e x a) =
      (lieDerivForm (id : E d → E d) (vielbeinForm e a) x).curryLeft (dualVec e x b)

theorem isRadialVielbeinThree_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsRadialVielbeinThree e U =
      (∀ x ∈ U, ∀ a b : Fin d,
        (lieDerivForm (id : E d → E d) (vielbeinForm e b) x).curryLeft (dualVec e x a) =
          (lieDerivForm (id : E d → E d) (vielbeinForm e a) x).curryLeft (dualVec e x b)) :=
  (rfl)

@[simp]
theorem isRadialVielbeinThree_iff {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsRadialVielbeinThree e U ↔
      ∀ x ∈ U, ∀ a b : Fin d,
        (lieDerivForm (id : E d → E d) (vielbeinForm e b) x).curryLeft (dualVec e x a) =
          (lieDerivForm (id : E d → E d) (vielbeinForm e a) x).curryLeft (dualVec e x b) :=
  Iff.rfl

private lemma fderiv_vielbeinCLM_apply {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : DifferentiableAt ℝ e x) (u v : E d) :
    (fderiv ℝ (vielbeinCLM e) x u) v = (fderiv ℝ e x u) ![v] := by
  let L :=
    ContinuousLinearEquiv.toContinuousLinearMap
      (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d) (0 : Fin 1)).symm.toContinuousLinearEquiv
  have heq : vielbeinCLM e = fun y ↦ L (e y) := funext fun y ↦ vielbeinCLM_def e y
  have hf : fderiv ℝ (vielbeinCLM e) x = L.comp (fderiv ℝ e x) := by
    rw [heq]
    exact (L.hasFDerivAt.comp x he.hasFDerivAt).fderiv
  rw [hf, ContinuousLinearMap.comp_apply]
  change ((ofSubsingleton ℝ (E d) (E d) (0 : Fin 1)).symm (fderiv ℝ e x u)) v =
    (fderiv ℝ e x u) ![v]
  rw [ofSubsingleton_symm_apply_apply]
  congr 1; ext i; fin_cases i; rfl

private lemma fderiv_vielbeinForm_apply {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : DifferentiableAt ℝ e x) (b : Fin d) (u v : E d) :
    (fderiv ℝ (vielbeinForm e b) x u) ![v] = ((fderiv ℝ e x u) ![v]) b := by
  let P : (E d [⋀^Fin 1]→L[ℝ] E d) →L[ℝ] (E d [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E d) (E d) ℝ (Fin 1)
      (EuclideanSpace.proj b)
  have heq : vielbeinForm e b = fun y ↦ P (e y) := funext fun y ↦ vielbeinForm_def e b y
  have hf : fderiv ℝ (vielbeinForm e b) x = P.comp (fderiv ℝ e x) := by
    rw [heq]
    exact (P.hasFDerivAt.comp x he.hasFDerivAt).fderiv
  rw [hf, ContinuousLinearMap.comp_apply]
  rfl

/-- Equivalence between `\eqref{three}` and the CLM symmetry identity
`e(x)^* ∘ (x · ∇e)(x) = ((x · ∇e)(x))^* ∘ e(x)` (`e^a_{[\mu} (\mathfrak r e^a)_{\nu]} = 0`,
`main.tex:552`). -/
theorem isRadialVielbeinThree_iff_skew {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (he : DifferentiableOn ℝ e U)
    (hinv : IsInvertibleVielbein e U) :
    IsRadialVielbeinThree e U ↔
      ∀ x ∈ U, (vielbeinCLM e x).adjoint ∘L fderiv ℝ (vielbeinCLM e) x x =
        (fderiv ℝ (vielbeinCLM e) x x).adjoint ∘L vielbeinCLM e x := by
  rw [isRadialVielbeinThree_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hdx := he.differentiableAt (hUo.mem_nhds hx)
  have hinvx : IsUnit (vielbeinCLM e x) := (isInvertibleVielbein_iff e U).mp hinv x hx
  have hlhs : ∀ a b : Fin d,
      (lieDerivForm (id : E d → E d) (vielbeinForm e b) x).curryLeft (dualVec e x a) ![] =
        (fderiv ℝ (vielbeinCLM e) x x (dualVec e x a)) b + if b = a then 1 else 0 := by
    intro a b
    have hcons : Matrix.vecCons (dualVec e x a) (![] : Fin 0 → E d) = ![dualVec e x a] := by
      ext i; fin_cases i; rfl
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, hcons, lieDerivForm_id_apply,
      one_smul, fderiv_vielbeinForm_apply hdx b x (dualVec e x a),
      fderiv_vielbeinCLM_apply hdx x (dualVec e x a), ← vielbeinForm_apply,
      vielbeinForm_dualVec hinvx b a]
  have hcomp_iff :
      (∀ a b : Fin d,
        (lieDerivForm (id : E d → E d) (vielbeinForm e b) x).curryLeft (dualVec e x a) =
          (lieDerivForm (id : E d → E d) (vielbeinForm e a) x).curryLeft (dualVec e x b)) ↔
      ∀ a b : Fin d,
        (fderiv ℝ (vielbeinCLM e) x x (dualVec e x a)) b =
          (fderiv ℝ (vielbeinCLM e) x x (dualVec e x b)) a := by
    refine forall₂_congr fun a b ↦ ⟨fun h ↦ ?_, fun h ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
    · have h0 := congrArg (fun β : E d [⋀^Fin 0]→L[ℝ] ℝ ↦ β ![]) h
      rw [hlhs a b, hlhs b a] at h0
      linarith
        [show (if b = a then (1 : ℝ) else 0) = if a = b then 1 else 0 by simp only [eq_comm]]
    · have hv : v = ![] := funext fun i ↦ Fin.elim0 i
      rw [hv, hlhs a b, hlhs b a, h]
      simp only [eq_comm]
  rw [hcomp_iff]
  have hinner_eq : ∀ u w : E d,
      ⟪vielbeinCLM e x u, fderiv ℝ (vielbeinCLM e) x x w⟫ =
        ∑ a : Fin d, ∑ b : Fin d, (vielbeinCLM e x u) a * (vielbeinCLM e x w) b *
          (fderiv ℝ (vielbeinCLM e) x x (dualVec e x b)) a := by
    intro u w
    have hu : vielbeinCLM e x u =
        ∑ a : Fin d, (vielbeinCLM e x u) a • EuclideanSpace.basisFun (Fin d) ℝ a :=
      eq_sum_basisFun (vielbeinCLM e x u)
    have hw : w = ∑ b : Fin d, (vielbeinCLM e x w) b • dualVec e x b := by
      simpa only [vielbeinForm_apply, vielbeinCLM_apply] using
        eq_sum_vielbeinForm_smul_dualVec hinvx w
    conv_lhs => rw [hu, hw]
    simp only [_root_.map_sum, _root_.map_smul]
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      EuclideanSpace.basisFun_inner]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  constructor
  · intro hsym
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    conv_rhs => rw [real_inner_comm]
    rw [hinner_eq u w, hinner_eq w u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hsym a b]
    ring
  · intro hclm a b
    have h0 := congrArg (fun T : E d →L[ℝ] E d ↦
      ⟪dualVec e x a, T (dualVec e x b)⟫) hclm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      vielbeinCLM_dualVec hinvx, EuclideanSpace.basisFun_inner] at h0
    rw [real_inner_comm, EuclideanSpace.basisFun_inner] at h0
    exact h0.symm

end RadialVielbeinConditions

section LeviCivitaRadialProperties

private lemma eq_of_connComponent_eq {d : ℕ}
    {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} {x : E d}
    (h : ∀ a b : Fin d, connComponent ω₁ a b x = connComponent ω₂ a b x) :
    ω₁ x = ω₂ x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ContinuousLinearMap.ext fun y ↦
    PiLp.ext fun i ↦ ?_
  conv_lhs => rw [eq_sum_basisFun y]
  conv_rhs => rw [eq_sum_basisFun y]
  simp only [_root_.map_sum, _root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hc := congrArg (fun β ↦ β v) (h i b)
  simp only [connComponent_apply] at hc
  rw [hc]

private lemma extDeriv_finset_sum {d k : ℕ} {F ι : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : Finset ι) {ω : ι → E d → E d [⋀^Fin k]→L[ℝ] F} {x : E d}
    (hω : ∀ i ∈ s, DifferentiableAt ℝ (ω i) x) :
    extDeriv (fun y ↦ ∑ i ∈ s, ω i y) x = ∑ i ∈ s, extDeriv (ω i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (extDeriv_const (0 : E d [⋀^Fin k]→L[ℝ] F)) x
  | @insert a s has ih =>
    have ha : DifferentiableAt ℝ (ω a) x := hω a (Finset.mem_insert_self a s)
    have hs : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, ω i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hω i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, ω i y) = ω a + fun y ↦ ∑ i ∈ s, ω i y :=
      funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ by simp [Finset.sum_insert has]
    rw [hfun, extDeriv_add ha hs, ih fun i hi ↦ hω i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert has]

private lemma contDiffOn_leviCivitaSpinConn_of_succ {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {n : ℕ∞} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    (he : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) e U) (hinv : IsInvertibleVielbein e U) :
    ContDiffOn ℝ n (leviCivitaSpinConn e) U := by
  have he_n : ContDiffOn ℝ n e U := he.of_le le_self_add
  have hcomp : ∀ a b : Fin d, ContDiffOn ℝ n (connComponent (leviCivitaSpinConn e) a b) U := by
    intro a b
    have hdc : ∀ c : Fin d, ContDiffOn ℝ n (extDeriv (vielbeinForm e c)) U := fun c ↦
      contDiffOn_extDeriv_of_succ hUo (contDiffOn_vielbeinForm he c)
    have hda := contDiffOn_dualVec he_n hinv a
    have hdb := contDiffOn_dualVec he_n hinv b
    have hflat : ContDiffOn ℝ n
        (fun x : E d ↦
          ∑ c : Fin d,
            extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b] •
              vielbeinForm e c x) U := by
      refine ContDiffOn.sum fun c _ ↦ ?_
      have h1 := contDiffOn_curryLeft (hdc c) hda
      have h2 := contDiffOn_curryLeft h1 hdb
      let ev0 : (E d [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ (E d) ℝ 0
      have h3 : ContDiffOn ℝ n
          (fun x ↦ extDeriv (vielbeinForm e c) x ![dualVec e x a, dualVec e x b]) U := by
        refine (ev0.contDiff.comp_contDiffOn h2).congr fun x _ ↦ ?_
        have hvec : Matrix.vecCons (dualVec e x a) (Matrix.vecCons (dualVec e x b) 0) =
            ![dualVec e x a, dualVec e x b] := by ext i; fin_cases i <;> rfl
        simp only [Function.comp_apply, ev0, ContinuousAlternatingMap.apply_apply,
          ContinuousAlternatingMap.curryLeft_apply_apply, hvec]
      exact h3.smul (contDiffOn_vielbeinForm he_n c)
    have hcurA := contDiffOn_curryLeft (hdc a) hdb
    have hcurB := contDiffOn_curryLeft (hdc b) hda
    have hres :=
      (contDiffOn_const : ContDiffOn ℝ n (fun _ ↦ (1 / 2 : ℝ)) U).smul
        ((hflat.neg.add hcurA).sub hcurB)
    exact hres.congr fun x _ ↦ connComponent_leviCivitaSpinConn e a b x
  let g : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) := fun x ↦ ∑ a : Fin d, ∑ b : Fin d,
    ContinuousLinearMap.compContinuousAlternatingMap
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((EuclideanSpace.proj b).smulRight (EuclideanSpace.basisFun (Fin d) ℝ a)))
      (connComponent (leviCivitaSpinConn e) a b x)
  have hrecon : leviCivitaSpinConn e = g := by
    funext x
    refine eq_of_connComponent_eq (ω₁ := leviCivitaSpinConn e) (ω₂ := g) fun i j ↦ ?_
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    simp only [g, connComponent_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, _root_.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.coe_proj, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrecon]
  refine ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  exact contDiffOn_compCLM _ (hcomp a b)

/-- Normalization at the origin (`e(0) = I`, `main.tex:445`) from `\eqref{one}`. -/
theorem vielbeinCLM_zero_eq_id {d : ℕ} {U : Set (E d)} (hU0 : (0 : E d) ∈ U) (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (he : DifferentiableAt ℝ e 0)
    (h1 : IsRadialVielbeinOne e U) :
    vielbeinCLM e 0 = .id ℝ (E d) := by
  let L :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d) (0 : Fin 1)).symm.toContinuousLinearEquiv
  have hcont : ContinuousAt (vielbeinCLM e) 0 := by
    have hfun : vielbeinCLM e = fun y ↦ L (e y) := funext fun y ↦ vielbeinCLM_def e y
    rw [hfun]
    exact L.continuous.continuousAt.comp he.continuousAt
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv_cont : ContinuousAt (fun t : ℝ ↦ t • v) 0 := continuousAt_id.smul continuousAt_const
  have htend_smul : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_smul] using hv_cont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_val : Tendsto (fun t : ℝ ↦ vielbeinCLM e (t • v) v) (𝓝[>] (0 : ℝ))
      (𝓝 (vielbeinCLM e 0 v)) :=
    ((ContinuousLinearMap.apply ℝ (E d) v).continuous.continuousAt.comp hcont).tendsto.comp
      htend_smul
  have hev_eq : (fun t : ℝ ↦ vielbeinCLM e (t • v) v) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ v := by
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t • v ∈ U := htend_smul (hUo.mem_nhds hU0)
    filter_upwards [self_mem_nhdsWithin, hmem] with t htpos htU
    have htv : vielbeinCLM e (t • v) (t • v) = t • v := by
      rw [vielbeinCLM_apply]
      exact h1 (t • v) htU
    rw [map_smul] at htv
    exact (smul_right_inj htpos.ne').mp htv
  exact tendsto_nhds_unique htend_val (tendsto_const_nhds.congr' hev_eq.symm)

/-- Radial contraction of `leviCivitaSpinConn e` under `\eqref{one}` and `\eqref{two}`. -/
theorem connComponent_leviCivitaSpinConn_curryLeft_id {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (he : ContDiffOn ℝ 2 e U)
    (hinv : IsInvertibleVielbein e U) (h1 : IsRadialVielbeinOne e U)
    (h2 : IsRadialVielbeinTwo e U) {x : E d} (hx : x ∈ U) (a b : Fin d) :
    2 • connComponent (leviCivitaSpinConn e) a b x ![x] =
      (lieDerivForm (id : E d → E d) (vielbeinForm e b) x).curryLeft (dualVec e x a) ![] -
        (lieDerivForm (id : E d → E d) (vielbeinForm e a) x).curryLeft (dualVec e x b) ![] := by
  have hinvx : IsUnit (vielbeinCLM e x) := (isInvertibleVielbein_iff e U).mp hinv x hx
  let ea := dualVec e x a
  let eb := dualVec e x b
  let α : E d → E d [⋀^Fin 1]→L[ℝ] ℝ := fun y ↦ ∑ c : Fin d, y c • vielbeinForm e c y
  let toForm : (E d →L[ℝ] ℝ) →L[ℝ] (E d [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousLinearEquiv.toContinuousLinearMap
      (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  let L_inner : E d →L[ℝ] (E d [⋀^Fin 1]→L[ℝ] ℝ) :=
    toForm.comp (innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)
  have hα_eq : α =ᶠ[𝓝 x] L_inner := by
    filter_upwards [hUo.mem_nhds hx] with y hy
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    have hsum : ∑ c : Fin d, y c * (e y v) c = ⟪y, vielbeinCLM e y (v 0)⟫ := by
      conv_lhs => rw [hv]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, vielbeinCLM_apply]
      exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    have hinner : ⟪y, vielbeinCLM e y (v 0)⟫ = ⟪y, v 0⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, h2 y hy]
    simp only [α, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, vielbeinForm_apply]
    change ∑ c : Fin d, y c * (e y v) c = innerSL ℝ y (v 0)
    rw [innerSL_apply_apply, hsum, hinner]
  have hdα_zero : extDeriv α x ![ea, eb] = 0 := by
    rw [hα_eq.extDeriv_eq, ContinuousLinearMap.extDeriv_eq,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
    have hL_ev : ∀ u w : E d, L_inner u (fun _ ↦ w) = ⟪u, w⟫ := fun u w ↦ by
      change innerSL ℝ u w = ⟪u, w⟫
      rw [innerSL_apply_apply]
    rw [hL_ev, hL_ev, real_inner_comm, sub_self]
  have hdα_expand : extDeriv α x ![ea, eb] =
      (∑ c : Fin d, x c * extDeriv (vielbeinForm e c) x ![ea, eb]) + (ea b - eb a) := by
    have hterm_diff : ∀ c ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y : E d ↦ y c • vielbeinForm e c y) x := fun c _ ↦ by
      have hvc : DifferentiableAt ℝ (vielbeinForm e c) x :=
        ((contDiffOn_vielbeinForm he c).differentiableOn (by norm_num)).differentiableAt
          (hUo.mem_nhds hx)
      exact (EuclideanSpace.proj (𝕜 := ℝ) c).differentiableAt.smul hvc
    have hα_sum : extDeriv α x =
        ∑ c : Fin d, extDeriv (fun y : E d ↦ y c • vielbeinForm e c y) x :=
      extDeriv_finset_sum Finset.univ hterm_diff
    rw [hα_sum, ContinuousAlternatingMap.sum_apply]
    have hexp_c : ∀ c : Fin d,
        extDeriv (fun y : E d ↦ y c • vielbeinForm e c y) x ![ea, eb] =
          x c * extDeriv (vielbeinForm e c) x ![ea, eb] +
            (ea c * vielbeinForm e c x ![eb] - eb c * vielbeinForm e c x ![ea]) := by
      intro c
      have hproj : DifferentiableAt ℝ (fun y : E d ↦ y c) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) c).differentiableAt
      have hvc : DifferentiableAt ℝ (vielbeinForm e c) x :=
        ((contDiffOn_vielbeinForm he c).differentiableOn (by norm_num)).differentiableAt
          (hUo.mem_nhds hx)
      rw [show (fun y : E d ↦ y c • vielbeinForm e c y) =
          (fun y : E d ↦ y c) • vielbeinForm e c from rfl,
        extDeriv_function_smul hproj hvc, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
      have hfproj : fderiv ℝ (fun y : E d ↦ y c) x = EuclideanSpace.proj (𝕜 := ℝ) c :=
        (EuclideanSpace.proj (𝕜 := ℝ) c).fderiv
      have hconst_ea : (fun _ : Fin 1 ↦ ea) = ![ea] := funext fun i ↦ by fin_cases i; rfl
      have hconst_eb : (fun _ : Fin 1 ↦ eb) = ![eb] := funext fun i ↦ by fin_cases i; rfl
      simp only [ContinuousLinearMap.smulRight_apply, hfproj, EuclideanSpace.coe_proj,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hconst_ea, hconst_eb]
    simp only [hexp_c, ea, eb, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      vielbeinForm_dualVec hinvx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hsum_x : -(∑ c : Fin d, x c * extDeriv (vielbeinForm e c) x ![ea, eb]) = ea b - eb a := by
    linarith [hdα_zero, hdα_expand]
  have hcartan : ∀ c : Fin d, ∀ w : E d,
      (extDeriv (vielbeinForm e c) x).curryLeft x ![w] =
        (lieDerivForm (id : E d → E d) (vielbeinForm e c) x).curryLeft w ![] - w c := by
    intro c w
    have hvc : DifferentiableAt ℝ (vielbeinForm e c) x :=
      ((contDiffOn_vielbeinForm he c).differentiableOn (by norm_num)).differentiableAt
        (hUo.mem_nhds hx)
    have hlie : lieDerivForm (id : E d → E d) (vielbeinForm e c) x =
        (extDeriv (vielbeinForm e c) x).curryLeft x +
          extDeriv (fun y ↦ (vielbeinForm e c y).curryLeft y) x := by
      simpa only [id_eq] using lieDerivForm_eq_curryLeft_extDeriv_add hvc differentiableAt_id
    have hcur_eq : (fun y : E d ↦ (vielbeinForm e c y).curryLeft y) =ᶠ[𝓝 x]
        fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (E d) (Fin 0) (y c) := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      refine ContinuousAlternatingMap.ext fun v ↦ ?_
      have hv : v = ![] := funext fun i ↦ Fin.elim0 i
      have hcons : Matrix.vecCons y (![] : Fin 0 → E d) = ![y] := by ext i; fin_cases i; rfl
      rw [hv, ContinuousAlternatingMap.curryLeft_apply_apply]
      change vielbeinForm e c y (Matrix.vecCons y ![]) = y c
      rw [hcons, vielbeinForm_apply, h1 y hy]
    have hdcur : extDeriv (fun y : E d ↦ (vielbeinForm e c y).curryLeft y) x ![w] = w c := by
      rw [hcur_eq.extDeriv_eq, extDeriv_constOfIsEmpty]
      change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) c) x) w = w c
      rw [ContinuousLinearMap.fderiv, EuclideanSpace.coe_proj]
    have hlie_w := congrArg (fun β : E d [⋀^Fin 1]→L[ℝ] ℝ ↦ β ![w]) hlie
    rw [ContinuousAlternatingMap.add_apply, hdcur] at hlie_w
    have hcons : Matrix.vecCons w (![] : Fin 0 → E d) = ![w] := by ext i; fin_cases i; rfl
    conv_rhs => rw [ContinuousAlternatingMap.curryLeft_apply_apply, hcons]
    linarith
  have hswap : ∀ η : E d [⋀^Fin 2]→L[ℝ] ℝ, ∀ u w : E d,
      η.curryLeft u ![w] = -(η.curryLeft w ![u]) := by
    intro η u w
    have hcons1 : Matrix.vecCons u ![w] = ![u, w] := rfl
    have hcons2 : Matrix.vecCons w ![u] = ![w, u] := rfl
    have hperm : ![u, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, u] := by ext i; fin_cases i <;> rfl
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, hcons1,
      ContinuousAlternatingMap.curryLeft_apply_apply, hcons2, ← hperm]
    change η ![u, w] = -(η.toAlternatingMap (![u, w] ∘ Equiv.swap (0 : Fin 2) 1))
    rw [η.toAlternatingMap.map_swap ![u, w] (by decide : (0 : Fin 2) ≠ 1), neg_neg]
    rfl
  rw [two_nsmul, ← two_mul, connComponent_leviCivitaSpinConn]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul, vielbeinForm_apply, h1 x hx]
  have hmul : 2 * ((1 / 2 : ℝ) * (-(∑ c : Fin d,
      extDeriv (vielbeinForm e c) x ![ea, eb] * x c) +
      (extDeriv (vielbeinForm e a) x).curryLeft eb ![x] -
      (extDeriv (vielbeinForm e b) x).curryLeft ea ![x])) =
      -(∑ c : Fin d, x c * extDeriv (vielbeinForm e c) x ![ea, eb]) -
        (extDeriv (vielbeinForm e a) x).curryLeft x ![eb] +
        (extDeriv (vielbeinForm e b) x).curryLeft x ![ea] := by
    have hcomm : ∑ c : Fin d, extDeriv (vielbeinForm e c) x ![ea, eb] * x c =
        ∑ c : Fin d, x c * extDeriv (vielbeinForm e c) x ![ea, eb] :=
      Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    rw [hcomm, hswap (extDeriv (vielbeinForm e a) x) eb x,
      hswap (extDeriv (vielbeinForm e b) x) ea x]
    ring
  rw [hmul, hsum_x, hcartan a eb, hcartan b ea]
  ring

/-- Equivalence between Fock–Schwinger gauge for `leviCivitaSpinConn e` and `\eqref{three}`
under `\eqref{one}` and `\eqref{two}` (`main.tex:534`). -/
theorem isFockSchwingerForm_leviCivitaSpinConn_iff {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (he : ContDiffOn ℝ 2 e U)
    (hinv : IsInvertibleVielbein e U) (h1 : IsRadialVielbeinOne e U)
    (h2 : IsRadialVielbeinTwo e U) :
    IsFockSchwingerForm (leviCivitaSpinConn e) U ↔ IsRadialVielbeinThree e U := by
  rw [isFockSchwingerForm_iff, isRadialVielbeinThree_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hpt : (leviCivitaSpinConn e x).curryLeft x = 0 ↔
      ∀ a b : Fin d, 2 • connComponent (leviCivitaSpinConn e) a b x ![x] = 0 := by
    constructor
    · intro h a b
      have h0 : (leviCivitaSpinConn e x) ![x] = 0 := by
        have hcons : Matrix.vecCons x (![] : Fin 0 → E d) = ![x] := by ext i; fin_cases i; rfl
        have h' := congrArg (fun β : E d [⋀^Fin 0]→L[ℝ] (E d →L[ℝ] E d) ↦ β ![]) h
        rwa [ContinuousAlternatingMap.curryLeft_apply_apply, hcons] at h'
      simp only [connComponent_apply, h0, zero_apply, PiLp.zero_apply, smul_zero]
    · intro h
      refine ContinuousAlternatingMap.ext fun v ↦ ContinuousLinearMap.ext fun y ↦
        PiLp.ext fun a ↦ ?_
      have hv : v = ![] := funext fun i ↦ Fin.elim0 i
      have hcons : Matrix.vecCons x (![] : Fin 0 → E d) = ![x] := by ext i; fin_cases i; rfl
      rw [hv, ContinuousAlternatingMap.curryLeft_apply_apply]
      change ((leviCivitaSpinConn e x) (Matrix.vecCons x ![])) y a = 0
      rw [hcons, eq_sum_basisFun y, _root_.map_sum]
      simp only [_root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have h2b : 2 • connComponent (leviCivitaSpinConn e) a b x ![x] = 0 := h a b
      rw [two_nsmul, ← two_mul, mul_eq_zero] at h2b
      have hcomp0 : connComponent (leviCivitaSpinConn e) a b x ![x] = 0 :=
        h2b.resolve_left two_ne_zero
      rw [connComponent_apply] at hcomp0
      rw [hcomp0, mul_zero]
  rw [hpt]
  refine forall₂_congr fun a b ↦ ?_
  rw [connComponent_leviCivitaSpinConn_curryLeft_id hUo he hinv h1 h2 hx a b, sub_eq_zero]
  exact ⟨fun h ↦ ContinuousAlternatingMap.ext fun v ↦ by
      have hv : v = ![] := funext fun i ↦ Fin.elim0 i; rw [hv, h],
    fun h ↦ congrArg (fun β : E d [⋀^Fin 0]→L[ℝ] ℝ ↦ β ![]) h⟩

/-- Left inverse identity (`main.tex:523`, `\eqref{ewc}` ∘ `\eqref{sc}` = id):
`vielbeinFromSpinConn (leviCivitaSpinConn e) x = e x` on star-convex open `U ∋ 0`. -/
theorem vielbeinFromSpinConn_leviCivitaSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U) {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    (he : ContDiffOn ℝ 2 e U) (hinv : IsInvertibleVielbein e U) (h1 : IsRadialVielbeinOne e U)
    (h2 : IsRadialVielbeinTwo e U) (h3 : IsRadialVielbeinThree e U) {x : E d}
    (hx : x ∈ U) :
    vielbeinFromSpinConn (leviCivitaSpinConn e) x = e x := by
  let ω := leviCivitaSpinConn e
  have hω_C1 : ContDiffOn ℝ (1 : ℕ∞) ω U :=
    contDiffOn_leviCivitaSpinConn_of_succ hUo
      (by simpa only [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 from by norm_cast] using he) hinv
  have hfs : IsFockSchwingerForm ω U :=
    (isFockSchwingerForm_leviCivitaSpinConn_iff hUo he hinv h1 h2).mpr h3
  have htor : IsTorsionlessWith ω e U :=
    isTorsionlessWith_leviCivitaSpinConn hUo (he.differentiableOn (by norm_num)) hinv
  let e' := vielbeinFromSpinConn ω
  have he'_C1 : ContDiffOn ℝ (1 : ℕ∞) e' U := contDiffOn_vielbeinFromSpinConn hs hUo hω_C1
  have hdiff : DifferentiableOn ℝ (e' - e) U :=
    (he'_C1.differentiableOn one_ne_zero).sub (he.differentiableOn (by norm_num))
  have hl : ∀ y ∈ U, lieDerivForm (id : E d → E d) (e' - e) y = 0 := by
    intro y hy
    have he'y : DifferentiableAt ℝ e' y :=
      (he'_C1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hy)
    have hey : DifferentiableAt ℝ e y :=
      (he.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hy)
    have hsub : e' - e = e' + (-1 : ℝ) • e :=
      funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ by simp [sub_eq_add_neg]
    rw [hsub, lieDerivForm_add he'y (hey.const_smul _), lieDerivForm_smul, Pi.smul_apply]
    suffices h_eq : lieDerivForm (id : E d → E d) e' y = lieDerivForm (id : E d → E d) e y by
      rw [h_eq]; simp
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, lieDerivForm_id_vielbeinFromSpinConn hs hUo hω_C1 hy (v 0)]
    have hcart : lieDerivForm (id : E d → E d) e y =
        (extDeriv e y).curryLeft y + extDeriv (fun z ↦ (e z).curryLeft z) y := by
      simpa only [id_eq] using lieDerivForm_eq_curryLeft_extDeriv_add hey differentiableAt_id
    have hde : (extDeriv e y).curryLeft y ![v 0] = ω y ![v 0] y := by
      have ht := congrArg (fun β : E d [⋀^Fin 2]→L[ℝ] E d ↦ β ![y, v 0])
        ((isTorsionlessWith_iff ω e U).mp htor y hy)
      rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
        pairedWedge_apply_one_one] at ht
      have hfsy : ω y ![y] = 0 := by
        have hcons : Matrix.vecCons y (![] : Fin 0 → E d) = ![y] := by ext i; fin_cases i; rfl
        have h0 := congrArg (fun β : E d [⋀^Fin 0]→L[ℝ] (E d →L[ℝ] E d) ↦ β ![])
          ((isFockSchwingerForm_iff ω U).mp hfs y hy)
        rwa [ContinuousAlternatingMap.curryLeft_apply_apply, hcons] at h0
      simp only [appMul_apply, hfsy, zero_apply, zero_sub, h1 y hy] at ht
      have hcons : Matrix.vecCons y ![v 0] = ![y, v 0] := rfl
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, hcons]
      exact (eq_neg_of_add_eq_zero_left ht).trans (neg_neg _)
    have hcur_eq : (fun z : E d ↦ (e z).curryLeft z) =ᶠ[𝓝 y]
        fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (E d) (Fin 0) z := by
      filter_upwards [hUo.mem_nhds hy] with z hz
      refine ContinuousAlternatingMap.ext fun w ↦ ?_
      have hw : w = ![] := funext fun i ↦ Fin.elim0 i
      have hcons : Matrix.vecCons z (![] : Fin 0 → E d) = ![z] := by ext i; fin_cases i; rfl
      rw [hw, ContinuousAlternatingMap.curryLeft_apply_apply]
      change e z (Matrix.vecCons z ![]) = z
      rw [hcons, h1 z hz]
    have hcur_der : extDeriv (fun z : E d ↦ (e z).curryLeft z) y ![v 0] = v 0 := by
      rw [hcur_eq.extDeriv_eq, extDeriv_constOfIsEmpty]
      change (fderiv ℝ (fun z : E d ↦ z) y) (v 0) = v 0
      rw [fderiv_fun_id, ContinuousLinearMap.id_apply]
    rw [hcart, ContinuousAlternatingMap.add_apply, hde, hcur_der, add_comm]
  exact sub_eq_zero.mp (eq_zero_of_lieDerivForm_id_eq_zero hs hUo hdiff hl hx)

/-- Gauge conditions `\eqref{one}`–`\eqref{three}` and right-inverse identity
`leviCivitaSpinConn (vielbeinFromSpinConn ω) x = ω x` (`\eqref{yuz}`, `main.tex:526-536`). -/
theorem isRadialVielbeinThree_vielbeinFromSpinConn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {ω : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (hω : ContDiffOn ℝ 2 ω U)
    (hskew : IsSkewAdjointForm ω U) (hfs : IsFockSchwingerForm ω U)
    (htors : IsTorsionlessWith ω (vielbeinFromSpinConn ω) U)
    (hinv : IsInvertibleVielbein (vielbeinFromSpinConn ω) U) :
    IsRadialVielbeinOne (vielbeinFromSpinConn ω) U ∧
      IsRadialVielbeinTwo (vielbeinFromSpinConn ω) U ∧
      IsRadialVielbeinThree (vielbeinFromSpinConn ω) U ∧
      ∀ x ∈ U, leviCivitaSpinConn (vielbeinFromSpinConn ω) x = ω x := by
  have he_C2 := contDiffOn_vielbeinFromSpinConn hs hUo (n := 2) hω
  have h1 : IsRadialVielbeinOne (vielbeinFromSpinConn ω) U := fun _ hx ↦
    vielbeinFromSpinConn_curryLeft hs hfs hx
  have h2 : IsRadialVielbeinTwo (vielbeinFromSpinConn ω) U := fun _ hx ↦
    vielbeinFromSpinConn_adjoint_apply hs hskew hx
  have hlc : ∀ x ∈ U, leviCivitaSpinConn (vielbeinFromSpinConn ω) x = ω x := fun _ hx ↦
    (eq_leviCivitaSpinConn_of_isTorsionlessWith hUo hskew htors
      (he_C2.differentiableOn (by norm_num)) hinv hx).symm
  have hfs_lc : IsFockSchwingerForm (leviCivitaSpinConn (vielbeinFromSpinConn ω)) U :=
    (isFockSchwingerForm_iff _ _).mpr fun x hx ↦ by
      rw [hlc x hx]; exact (isFockSchwingerForm_iff ω U).mp hfs x hx
  exact ⟨h1, h2, (isFockSchwingerForm_leviCivitaSpinConn_iff hUo he_C2 hinv h1 h2).mp hfs_lc,
    hlc⟩

end LeviCivitaRadialProperties

section EquivalenceTheoremTwo

private lemma eqOn_vielbeinFromSpinConn_of_eqOn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U)
    {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn ω₁ ω₂ U) :
    EqOn (vielbeinFromSpinConn ω₁) (vielbeinFromSpinConn ω₂) U := fun x hx ↦ by
  rw [vielbeinFromSpinConn_def, vielbeinFromSpinConn_def]
  have hint_eq : (∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω₁ (t • x)) x) =
      ∫ t in (0 : ℝ)..1, t • evalSpinConnCLM d (ω₂ (t • x)) x := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [h (mem_starConvex_ray hs hx ht)]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [vielbeinOfCLM_apply, _root_.add_apply, ContinuousLinearMap.id_apply, hint_eq]

private lemma eqOn_leviCivitaSpinConn_of_eqOn {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    EqOn (leviCivitaSpinConn e₁) (leviCivitaSpinConn e₂) U := fun x hx ↦ by
  have hev : e₁ =ᶠ[𝓝 x] e₂ := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, h⟩
  have hform : ∀ c : Fin d, vielbeinForm e₁ c =ᶠ[𝓝 x] vielbeinForm e₂ c := fun c ↦
    hev.mono fun y hy ↦ by simp only [vielbeinForm_def, hy]
  have hclm : vielbeinCLM e₁ x = vielbeinCLM e₂ x := by
    simp only [vielbeinCLM_def, h hx]
  have hdual : ∀ c : Fin d, dualVec e₁ x c = dualVec e₂ x c := fun c ↦ by
    simp only [dualVec_def, hclm]
  refine eq_of_connComponent_eq fun a b ↦ ?_
  simp only [connComponent_leviCivitaSpinConn, (hform _).extDeriv_eq, hdual,
    (hform _).eq_of_nhds]

private lemma extend_eval_eqOn {α β : Type*} [Zero β] {U : Set α} (f : α → β) :
    EqOn (Function.extend Subtype.val (fun x : U ↦ f x.1) 0) f U := fun x hx ↦
  Subtype.val_injective.extend_apply _ (0 : α → β) ⟨x, hx⟩

private lemma isSkewAdjointForm_congr {k d : ℕ} {U : Set (E d)}
    {α₁ α₂ : E d → E d [⋀^Fin k]→L[ℝ] (E d →L[ℝ] E d)} (h : EqOn α₁ α₂ U) :
    IsSkewAdjointForm α₁ U ↔ IsSkewAdjointForm α₂ U := by
  simp only [isSkewAdjointForm_iff]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private lemma isFockSchwingerForm_congr {k d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (E d)} {α₁ α₂ : E d → E d [⋀^Fin (k + 1)]→L[ℝ] F}
    (h : EqOn α₁ α₂ U) :
    IsFockSchwingerForm α₁ U ↔ IsFockSchwingerForm α₂ U := by
  simp only [isFockSchwingerForm_iff]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private lemma isTorsionlessWith_congr {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {ω₁ ω₂ : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (hω : EqOn ω₁ ω₂ U) (he : EqOn e₁ e₂ U) :
    IsTorsionlessWith ω₁ e₁ U ↔ IsTorsionlessWith ω₂ e₂ U := by
  simp only [isTorsionlessWith_iff]
  have hfwd : ∀ {ωa ωb : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)}
      {ea eb : E d → E d [⋀^Fin 1]→L[ℝ] E d},
      EqOn ωa ωb U → EqOn ea eb U →
      (∀ x ∈ U, extDeriv ea x + pairedWedge appMul appMul.continuous₂ (ωa x) (ea x) = 0) →
      (∀ x ∈ U, extDeriv eb x + pairedWedge appMul appMul.continuous₂ (ωb x) (eb x) = 0) :=
    fun {ωa ωb ea eb} hω' he' h x hx ↦ by
      have hev : ea =ᶠ[𝓝 x] eb := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, he'⟩
      rw [← hev.extDeriv_eq, ← hω' hx, ← he' hx]
      exact h x hx
  exact ⟨hfwd hω he, hfwd hω.symm he.symm⟩

private lemma isInvertibleVielbein_congr {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsInvertibleVielbein e₁ U ↔ IsInvertibleVielbein e₂ U := by
  simp only [isInvertibleVielbein_iff, vielbeinCLM_def]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private lemma isRadialVielbeinOne_congr {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsRadialVielbeinOne e₁ U ↔ IsRadialVielbeinOne e₂ U := by
  simp only [isRadialVielbeinOne_iff]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private lemma isRadialVielbeinTwo_congr {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsRadialVielbeinTwo e₁ U ↔ IsRadialVielbeinTwo e₂ U := by
  simp only [isRadialVielbeinTwo_iff, vielbeinCLM_def]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private lemma isRadialVielbeinThree_congr {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsRadialVielbeinThree e₁ U ↔ IsRadialVielbeinThree e₂ U := by
  simp only [isRadialVielbeinThree_iff]
  have hfwd : ∀ {ea eb : E d → E d [⋀^Fin 1]→L[ℝ] E d}, EqOn ea eb U →
      (∀ x ∈ U, ∀ a b : Fin d,
        (lieDerivForm (id : E d → E d) (vielbeinForm ea b) x).curryLeft (dualVec ea x a) =
          (lieDerivForm (id : E d → E d) (vielbeinForm ea a) x).curryLeft (dualVec ea x b)) →
      (∀ x ∈ U, ∀ a b : Fin d,
        (lieDerivForm (id : E d → E d) (vielbeinForm eb b) x).curryLeft (dualVec eb x a) =
          (lieDerivForm (id : E d → E d) (vielbeinForm eb a) x).curryLeft (dualVec eb x b)) := by
    intro ea eb h' hres x hx a b
    have hev : ea =ᶠ[𝓝 x] eb := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, h'⟩
    have hform : ∀ c : Fin d, vielbeinForm ea c =ᶠ[𝓝 x] vielbeinForm eb c := fun c ↦
      hev.mono fun y hy ↦ by simp only [vielbeinForm_def, hy]
    have hlie : ∀ c : Fin d,
        lieDerivForm (id : E d → E d) (vielbeinForm ea c) x =
          lieDerivForm (id : E d → E d) (vielbeinForm eb c) x := fun c ↦ by
      simp only [lieDerivForm_id_eq, (hform c).fderiv_eq, (hform c).eq_of_nhds]
    have hdual : ∀ c : Fin d, dualVec ea x c = dualVec eb x c := fun c ↦ by
      simp only [dualVec_def, vielbeinCLM_def, h' hx]
    rw [← hlie b, ← hlie a, ← hdual a, ← hdual b]
    exact hres x hx a b
  exact ⟨hfwd h, hfwd h.symm⟩

/-- Theorem 2: on any star-convex open neighborhood `U ∋ 0`, `C^∞` skew-adjoint
Fock–Schwinger torsionless spin connections on `U` are in bijection via `vielbeinFromSpinConn`
and `leviCivitaSpinConn` with `C^∞` invertible vielbeins on `U` satisfying
`\eqref{one}`–`\eqref{three}`. -/
def spinConnVielbeinEquiv {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U) :
    { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
          IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
          IsFockSchwingerForm (Function.extend Subtype.val ω 0) U ∧
          IsTorsionlessWith (Function.extend Subtype.val ω 0)
            (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U ∧
          IsInvertibleVielbein (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U } ≃
      { e : U → E d [⋀^Fin 1]→L[ℝ] E d //
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val e 0) U ∧
            IsInvertibleVielbein (Function.extend Subtype.val e 0) U ∧
            IsRadialVielbeinOne (Function.extend Subtype.val e 0) U ∧
            IsRadialVielbeinTwo (Function.extend Subtype.val e 0) U ∧
            IsRadialVielbeinThree (Function.extend Subtype.val e 0) U } where
  toFun ω :=
    ⟨fun x : U ↦ vielbeinFromSpinConn (Function.extend Subtype.val ω.1 0) x.1, by
      have heq :=
        extend_eval_eqOn (vielbeinFromSpinConn (Function.extend Subtype.val ω.1 0)) (U := U)
      have hω_C2 : ContDiffOn ℝ 2 (Function.extend Subtype.val ω.1 0) U :=
        ω.2.1.of_le (by norm_num)
      have hmap_C := contDiffOn_vielbeinFromSpinConn hs hUo (n := ⊤) ω.2.1
      have hprop := isRadialVielbeinThree_vielbeinFromSpinConn hs hUo hω_C2 ω.2.2.1 ω.2.2.2.1
        ω.2.2.2.2.1 ω.2.2.2.2.2
      exact ⟨hmap_C.congr heq, (isInvertibleVielbein_congr heq).mpr ω.2.2.2.2.2,
        (isRadialVielbeinOne_congr heq).mpr hprop.1,
        (isRadialVielbeinTwo_congr heq).mpr hprop.2.1,
        (isRadialVielbeinThree_congr hUo heq).mpr hprop.2.2.1⟩⟩
  invFun e :=
    ⟨fun x : U ↦ leviCivitaSpinConn (Function.extend Subtype.val e.1 0) x.1, by
      have heq :=
        extend_eval_eqOn (leviCivitaSpinConn (Function.extend Subtype.val e.1 0)) (U := U)
      have he_C2 : ContDiffOn ℝ 2 (Function.extend Subtype.val e.1 0) U :=
        e.2.1.of_le (by norm_num)
      have hω_C := contDiffOn_leviCivitaSpinConn hUo e.2.1 e.2.2.1
      have hsk := isSkewAdjointForm_leviCivitaSpinConn (Function.extend Subtype.val e.1 0) U
      have hfs := (isFockSchwingerForm_leviCivitaSpinConn_iff hUo he_C2 e.2.2.1 e.2.2.2.1
        e.2.2.2.2.1).mpr e.2.2.2.2.2
      have hrec : EqOn (vielbeinFromSpinConn (Function.extend Subtype.val
          (fun x : U ↦ leviCivitaSpinConn (Function.extend Subtype.val e.1 0) x.1) 0))
          (Function.extend Subtype.val e.1 0) U := fun x hx ↦ by
        rw [eqOn_vielbeinFromSpinConn_of_eqOn hs heq hx]
        exact vielbeinFromSpinConn_leviCivitaSpinConn hs hUo he_C2 e.2.2.1 e.2.2.2.1
          e.2.2.2.2.1 e.2.2.2.2.2 hx
      have htor := isTorsionlessWith_leviCivitaSpinConn hUo
        (he_C2.differentiableOn (by norm_num)) e.2.2.1
      exact ⟨hω_C.congr heq, (isSkewAdjointForm_congr heq).mpr hsk,
        (isFockSchwingerForm_congr heq).mpr hfs,
        (isTorsionlessWith_congr hUo heq hrec).mpr htor,
        (isInvertibleVielbein_congr hrec).mpr e.2.2.1⟩⟩
  left_inv ω := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq :=
      extend_eval_eqOn (vielbeinFromSpinConn (Function.extend Subtype.val ω.1 0)) (U := U)
    have hω_C2 : ContDiffOn ℝ 2 (Function.extend Subtype.val ω.1 0) U :=
      ω.2.1.of_le (by norm_num)
    have hprop := isRadialVielbeinThree_vielbeinFromSpinConn hs hUo hω_C2 ω.2.2.1 ω.2.2.2.1
      ω.2.2.2.2.1 ω.2.2.2.2.2
    rw [eqOn_leviCivitaSpinConn_of_eqOn hUo heq x.2, hprop.2.2.2 x.1 x.2,
      Subtype.val_injective.extend_apply ω.1
        (0 : E d → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d)) x]
  right_inv e := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq :=
      extend_eval_eqOn (leviCivitaSpinConn (Function.extend Subtype.val e.1 0)) (U := U)
    have he_C2 : ContDiffOn ℝ 2 (Function.extend Subtype.val e.1 0) U :=
      e.2.1.of_le (by norm_num)
    rw [eqOn_vielbeinFromSpinConn_of_eqOn hs heq x.2,
      vielbeinFromSpinConn_leviCivitaSpinConn hs hUo he_C2 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1
        e.2.2.2.2.2 x.2,
      Subtype.val_injective.extend_apply e.1 (0 : E d → E d [⋀^Fin 1]→L[ℝ] E d) x]

private theorem spinConnVielbeinEquiv_apply_aux {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (ω : { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
          IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
          IsFockSchwingerForm (Function.extend Subtype.val ω 0) U ∧
          IsTorsionlessWith (Function.extend Subtype.val ω 0)
            (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U ∧
          IsInvertibleVielbein (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U })
    (x : U) :
    (spinConnVielbeinEquiv hs hUo ω).1 x =
      vielbeinFromSpinConn (Function.extend Subtype.val ω.1 0) x.1 :=
  rfl

/-- Pointwise forward evaluation of `spinConnVielbeinEquiv`. -/
@[simp]
theorem spinConnVielbeinEquiv_apply {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U)
    (ω : { ω : U → E d [⋀^Fin 1]→L[ℝ] (E d →L[ℝ] E d) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val ω 0) U ∧
          IsSkewAdjointForm (Function.extend Subtype.val ω 0) U ∧
          IsFockSchwingerForm (Function.extend Subtype.val ω 0) U ∧
          IsTorsionlessWith (Function.extend Subtype.val ω 0)
            (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U ∧
          IsInvertibleVielbein (vielbeinFromSpinConn (Function.extend Subtype.val ω 0)) U })
    (x : U) :
    (spinConnVielbeinEquiv hs hUo ω).1 x =
      vielbeinFromSpinConn (Function.extend Subtype.val ω.1 0) x.1 :=
  spinConnVielbeinEquiv_apply_aux hs hUo ω x

private theorem spinConnVielbeinEquiv_symm_apply_aux {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (e : { e : U → E d [⋀^Fin 1]→L[ℝ] E d //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val e 0) U ∧
          IsInvertibleVielbein (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinOne (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinTwo (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinThree (Function.extend Subtype.val e 0) U })
    (x : U) :
    ((spinConnVielbeinEquiv hs hUo).symm e).1 x =
      leviCivitaSpinConn (Function.extend Subtype.val e.1 0) x.1 :=
  rfl

/-- Pointwise inverse evaluation of `spinConnVielbeinEquiv`. -/
@[simp]
theorem spinConnVielbeinEquiv_symm_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (e : { e : U → E d [⋀^Fin 1]→L[ℝ] E d //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val e 0) U ∧
          IsInvertibleVielbein (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinOne (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinTwo (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinThree (Function.extend Subtype.val e 0) U })
    (x : U) :
    ((spinConnVielbeinEquiv hs hUo).symm e).1 x =
      leviCivitaSpinConn (Function.extend Subtype.val e.1 0) x.1 :=
  spinConnVielbeinEquiv_symm_apply_aux hs hUo e x

end EquivalenceTheoremTwo

end Papers.arxiv_2309_09391
