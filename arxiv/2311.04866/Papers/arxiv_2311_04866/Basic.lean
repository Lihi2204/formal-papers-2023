module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. I. Efimov, A. P. Petravchuk, M. S.
   Sydorov, "Centralizers of Jacobian derivations", arXiv:2311.04866v1,
   https://arxiv.org/abs/2311.04866v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneAutomorphism
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jacobian Derivations, Divergence, and Lie Brackets in $W_2(\mathbb{K})$

Foundational definitions and commutator calculus on the Lie algebra
$W_2(\mathbb{K}) = \mathrm{Der}_{\mathbb{K}}(\mathbb{K}[x, y])$ of polynomial vector fields in
two variables, formalized on `Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)`.

## Main declarations

- `Papers.«arxiv-2311.04866».jacobianDeriv`: the Jacobian derivation $D_f(h) = \det J(f, h)$
  associated with $f \in \mathbb{K}[x, y]$.
- `Papers.«arxiv-2311.04866».divergence`: the divergence $\mathrm{div}(T) = \partial_x(T(x)) +
  \partial_y(T(y))$ of a derivation $T \in W_2(\mathbb{K})$.
- `Papers.«arxiv-2311.04866».centralizer`: the Lie centralizer $C_{W_2(\mathbb{K})}(D)$ as a
  $\mathbb{K}$-Lie subalgebra and $\ker(D)$-module.
- `Papers.«arxiv-2311.04866».IsClosedPolynomial`,
  `Papers.«arxiv-2311.04866».IsGenerativeClosedFor`: closed and generative closed bivariate
  polynomials.
- `Papers.«arxiv-2311.04866».commutator_smul_smul`: commutator formula $[f D_1, g D_2]$
  (Lemma 1(1)).
- `Papers.«arxiv-2311.04866».exists_jacobianDeriv_eq_of_divergence_eq_zero`: divergence-free
  derivations in characteristic zero admit polynomial potentials (Lemma 1(3)).
- `Papers.«arxiv-2311.04866».commutator_jacobianDeriv_of_apply_eq_mul`: commutator $[T, D_f]$ when
  $T(f) = \lambda f$ (Lemma 2).
- `Papers.«arxiv-2311.04866».commutator_jacobianDeriv_of_apply_eq_mul_expanded`: expanded identity
  $[T, D_f] = f D_\lambda + (\lambda - \mathrm{div}(T)) D_f$ (Remark 1).

## Source correspondence

- Section 1 (`main.tex:105-153`): `jacobianDeriv`, `divergence`, `centralizer`,
  `IsClosedPolynomial`, `IsGenerativeClosedFor`.
- Lemma 1(1) (`\label{lem1}`, `main.tex:157-161`): `commutator_smul_smul`.
- Lemma 1(3) (`\label{lem1}`, `main.tex:166`): `exists_jacobianDeriv_eq_of_divergence_eq_zero`.
- Lemma 2 (`\label{lem2}`, `main.tex:171-220`): `commutator_jacobianDeriv_of_apply_eq_mul`.
- Remark 1 (`\label{rem1}`, `main.tex:222-226`):
  `commutator_jacobianDeriv_of_apply_eq_mul_expanded`.
-/

@[expose] public section

namespace Papers.arxiv_2311_04866

open MvPolynomial
open scoped Polynomial

section BasicDefs

variable {K : Type*} [CommRing K]

/-- The Jacobian derivation $D_f \in W_2(\mathbb{K})$ associated with a bivariate polynomial
$f \in \mathbb{K}[x, y]$, defined by $D_f(h) = \det J(f, h) = f'_x h'_y - f'_y h'_x$. -/
noncomputable def jacobianDeriv (f : MvPolynomial (Fin 2) K) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  pderiv 0 f • pderiv 1 - pderiv 1 f • pderiv 0

/-- Definitional expansion of `jacobianDeriv`. -/
theorem jacobianDeriv_def (f : MvPolynomial (Fin 2) K) :
    jacobianDeriv f = pderiv 0 f • pderiv 1 - pderiv 1 f • pderiv 0 := rfl

/-- Component-level formula $D_f(h) = f'_x h'_y - f'_y h'_x$. -/
@[simp, grind =]
theorem jacobianDeriv_apply (f h : MvPolynomial (Fin 2) K) :
    jacobianDeriv f h = pderiv 0 f * pderiv 1 h - pderiv 1 f * pderiv 0 h := by
  simp [jacobianDeriv]

/-- Any two derivations on `MvPolynomial (Fin 2) K` agreeing on `X 0` and `X 1` are equal. -/
theorem derivation_fin2_ext
    {D₁ D₂ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (h₀ : D₁ (X 0) = D₂ (X 0)) (h₁ : D₁ (X 1) = D₂ (X 1)) : D₁ = D₂ := by
  refine derivation_ext fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁

/-- Every derivation $T \in W_2(\mathbb{K})$ decomposes uniquely as
$T = T(x)\,\partial_x + T(y)\,\partial_y$. -/
theorem derivation_fin2_eq_sum
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    T = T (X 0) • pderiv 0 + T (X 1) • pderiv 1 := by
  refine derivation_fin2_ext ?_ ?_
  · simp
  · simp

/-- Evaluation formula $T(h) = T(x)\,h'_x + T(y)\,h'_y$ for $T \in W_2(\mathbb{K})$. -/
theorem derivation_fin2_apply
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (h : MvPolynomial (Fin 2) K) :
    T h = T (X 0) * pderiv 0 h + T (X 1) * pderiv 1 h := by
  conv_lhs => rw [derivation_fin2_eq_sum T]
  simp

theorem jacobianDeriv_X_zero (f : MvPolynomial (Fin 2) K) :
    jacobianDeriv f (X 0) = -pderiv 1 f := by
  simp

theorem jacobianDeriv_X_one (f : MvPolynomial (Fin 2) K) :
    jacobianDeriv f (X 1) = pderiv 0 f := by
  simp

theorem jacobianDeriv_self (f : MvPolynomial (Fin 2) K) :
    jacobianDeriv f f = 0 := by
  rw [jacobianDeriv_apply]; ring

@[simp]
theorem jacobianDeriv_C (c : K) :
    jacobianDeriv (C c : MvPolynomial (Fin 2) K) = 0 :=
  derivation_fin2_ext (by simp) (by simp)

@[simp]
theorem jacobianDeriv_add (f g : MvPolynomial (Fin 2) K) :
    jacobianDeriv (f + g) = jacobianDeriv f + jacobianDeriv g :=
  derivation_fin2_ext (by simp; ring) (by simp)

@[simp]
theorem jacobianDeriv_neg (f : MvPolynomial (Fin 2) K) :
    jacobianDeriv (-f) = -jacobianDeriv f :=
  derivation_fin2_ext (by simp) (by simp)

@[simp]
theorem jacobianDeriv_sub (f g : MvPolynomial (Fin 2) K) :
    jacobianDeriv (f - g) = jacobianDeriv f - jacobianDeriv g :=
  derivation_fin2_ext (by simp; ring) (by simp)

@[simp]
theorem jacobianDeriv_C_mul (c : K) (f : MvPolynomial (Fin 2) K) :
    jacobianDeriv (C c * f) = c • jacobianDeriv f :=
  derivation_fin2_ext (by simp [Algebra.smul_def]) (by simp [Algebra.smul_def])

/-- Product rule $D_{fg} = f D_g + g D_f$ for Jacobian derivations. -/
theorem jacobianDeriv_mul (f g : MvPolynomial (Fin 2) K) :
    jacobianDeriv (f * g) = f • jacobianDeriv g + g • jacobianDeriv f :=
  derivation_fin2_ext (by simp; ring) (by simp)

/-- Chain rule $D_{\theta(p)} = \theta'(p) D_p$ for univariate polynomial composition. -/
theorem jacobianDeriv_aeval (θ : K[X]) (p : MvPolynomial (Fin 2) K) :
    jacobianDeriv (Polynomial.aeval p θ) =
      Polynomial.aeval p (Polynomial.derivative θ) • jacobianDeriv p := by
  induction θ using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp [map_add, jacobianDeriv_add, ihP, ihQ, add_smul]
  | monomial n c =>
    cases n with
    | zero =>
      simp
    | succ n =>
      refine derivation_fin2_ext ?_ ?_
      · simp [Polynomial.aeval_monomial, Algebra.smul_def]
        ring
      · simp [Polynomial.aeval_monomial, Algebra.smul_def]
        ring

/-- Commutator identity $[D_f, D_g] = D_{D_f(g)}$ for Jacobian derivations. -/
theorem commutator_jacobianDeriv (f g : MvPolynomial (Fin 2) K) :
    ⁅jacobianDeriv f, jacobianDeriv g⁆ = jacobianDeriv (jacobianDeriv f g) := by
  refine derivation_fin2_ext ?_ ?_
  · simp [Derivation.commutator_apply, pderiv_comm (0 : Fin 2) 1]
    ring
  · simp [Derivation.commutator_apply, pderiv_comm (0 : Fin 2) 1]
    ring

/-- The divergence $\mathrm{div}(T) = P'_x + Q'_y$ of a derivation
$T = P \partial_x + Q \partial_y \in W_2(\mathbb{K})$. -/
noncomputable def divergence
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    MvPolynomial (Fin 2) K :=
  pderiv 0 (T (X 0)) + pderiv 1 (T (X 1))

/-- Definitional formula for `divergence`. -/
theorem divergence_def
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    divergence T = pderiv 0 (T (X 0)) + pderiv 1 (T (X 1)) := rfl

@[simp]
theorem divergence_zero :
    divergence (0 : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) = 0 := by
  simp [divergence]

@[simp]
theorem divergence_add
    (T₁ T₂ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    divergence (T₁ + T₂) = divergence T₁ + divergence T₂ := by
  simp [divergence]
  ring

@[simp]
theorem divergence_neg
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    divergence (-T) = -divergence T := by
  simp [divergence]
  ring

@[simp]
theorem divergence_sub
    (T₁ T₂ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    divergence (T₁ - T₂) = divergence T₁ - divergence T₂ := by
  simp [divergence]
  ring

@[simp]
theorem divergence_C_mul (c : K)
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    divergence (c • T) = c • divergence T := by
  simp [divergence, Algebra.smul_def]
  ring

/-- Product rule $\mathrm{div}(h T) = h\,\mathrm{div}(T) + T(h)$. -/
theorem divergence_smul (h : MvPolynomial (Fin 2) K)
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    divergence (h • T) = h * divergence T + T h := by
  simp only [divergence, smul_apply, smul_eq_mul, pderiv_mul]
  rw [derivation_fin2_apply T h]
  ring

/-- Every Jacobian derivation $D_f$ is divergence-free: $\mathrm{div}(D_f) = 0$. -/
@[simp]
theorem divergence_jacobianDeriv (f : MvPolynomial (Fin 2) K) :
    divergence (jacobianDeriv f) = 0 := by
  simp [divergence, pderiv_comm (0 : Fin 2) 1]

/-- A polynomial $p \in \mathbb{K}[x, y]$ is *closed* if $\mathbb{K}[p]$ is integrally closed in
$\mathbb{K}[x, y]$. -/
def IsClosedPolynomial (p : MvPolynomial (Fin 2) K) : Prop :=
  IsIntegrallyClosedIn (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
    (MvPolynomial (Fin 2) K)

@[simp, grind =]
theorem isClosedPolynomial_iff (p : MvPolynomial (Fin 2) K) :
    IsClosedPolynomial p ↔
      IsIntegrallyClosedIn (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
        (MvPolynomial (Fin 2) K) := Iff.rfl

/-- A closed polynomial $p \in \mathbb{K}[x, y]$ is a *generative closed polynomial* for
$f \in \mathbb{K}[x, y]$ if $f = \theta(p)$ for some univariate polynomial $\theta(t) \in
\mathbb{K}[t]$. -/
def IsGenerativeClosedFor (p f : MvPolynomial (Fin 2) K) : Prop :=
  IsClosedPolynomial p ∧ ∃ θ : K[X], Polynomial.aeval p θ = f

@[simp, grind =]
theorem isGenerativeClosedFor_iff (p f : MvPolynomial (Fin 2) K) :
    IsGenerativeClosedFor p f ↔
      IsClosedPolynomial p ∧ ∃ θ : K[X], Polynomial.aeval p θ = f := Iff.rfl

end BasicDefs

section CentralizerDef

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- The centralizer $C_{\mathrm{Der}_K(R)}(D) = \{T \in \mathrm{Der}_K(R) \mid [T, D] = 0\}$ as
a `K`-Lie subalgebra of `Derivation K R R`. -/
def centralizer (D : Derivation K R R) : LieSubalgebra K (Derivation K R R) where
  carrier := {T | ⁅T, D⁆ = 0}
  zero_mem' := zero_lie D
  add_mem' {T₁ T₂} h₁ h₂ := by
    change ⁅T₁ + T₂, D⁆ = 0
    rw [add_lie, h₁, h₂, add_zero]
  smul_mem' c {T} hT := by
    change ⁅c • T, D⁆ = 0
    rw [smul_lie, hT, smul_zero]
  lie_mem' {T₁ T₂} h₁ h₂ := by
    change ⁅⁅T₁, T₂⁆, D⁆ = 0
    have hjac := lie_jacobi T₁ T₂ D
    have h2 : ⁅T₂, D⁆ = 0 := h₂
    have h1 : ⁅T₁, D⁆ = 0 := h₁
    rw [h2, lie_zero, zero_add, ← lie_skew D T₁, h1, neg_zero, lie_zero, zero_add] at hjac
    exact neg_eq_zero.mp (by rw [lie_skew]; exact hjac)

theorem centralizer_def (D : Derivation K R R) :
    (centralizer D : Set (Derivation K R R)) = {T | ⁅T, D⁆ = 0} := rfl

@[simp, grind =]
theorem mem_centralizer_iff (D T : Derivation K R R) :
    T ∈ centralizer D ↔ ⁅T, D⁆ = 0 := Iff.rfl

/-- Every derivation commutes with itself. -/
theorem self_mem_centralizer (D : Derivation K R R) : D ∈ centralizer D :=
  lie_self D

/-- **Lemma 1(1)** (`\label{lem1}`): for $D_1, D_2 \in \mathrm{Der}_K(R)$ and $f, g \in R$,
$[f D_1, g D_2] = f D_1(g) D_2 - g D_2(f) D_1 + f g [D_1, D_2]$. -/
theorem commutator_smul_smul (D₁ D₂ : Derivation K R R) (f g : R) :
    ⁅f • D₁, g • D₂⁆ =
      (f * D₁ g) • D₂ - (g * D₂ f) • D₁ + (f * g) • ⁅D₁, D₂⁆ := by
  ext a
  simp only [Derivation.commutator_apply, smul_apply, sub_apply, add_apply,
    smul_eq_mul, D₁.leibniz, D₂.leibniz]
  ring

/-- If $h \in \ker(D)$ and $T \in C_{\mathrm{Der}_K(R)}(D)$, then
$h T \in C_{\mathrm{Der}_K(R)}(D)$. -/
theorem smul_mem_centralizer {D : Derivation K R R} {h : R} (hh : h ∈ D.kerSubalgebra)
    {T : Derivation K R R} (hT : T ∈ centralizer D) : h • T ∈ centralizer D := by
  rw [mem_centralizer_iff] at hT ⊢
  have h1 : ⁅h • T, (1 : R) • D⁆ =
      (h * T 1) • D - (1 * D h) • T + (h * 1) • ⁅T, D⁆ :=
    commutator_smul_smul T D h 1
  rw [one_smul, T.map_one_eq_zero, hh, hT] at h1
  simpa using h1

/-- The centralizer $C_{\mathrm{Der}_K(R)}(D)$ is a module over the kernel subalgebra $\ker(D)$. -/
instance instModuleKerSubalgebraCentralizer (D : Derivation K R R) :
    Module D.kerSubalgebra (centralizer D) where
  smul h T := ⟨h.1 • T.1, smul_mem_centralizer h.2 T.2⟩
  one_smul T := Subtype.ext (one_smul R T.1)
  mul_smul h₁ h₂ T := Subtype.ext (mul_smul h₁.1 h₂.1 T.1)
  smul_zero h := Subtype.ext (smul_zero h.1)
  smul_add h T₁ T₂ := Subtype.ext (smul_add h.1 T₁.1 T₂.1)
  add_smul h₁ h₂ T := Subtype.ext (add_smul h₁.1 h₂.1 T.1)
  zero_smul T := Subtype.ext (zero_smul R T.1)

@[simp]
theorem coe_kerSubalgebra_smul {D : Derivation K R R} (h : D.kerSubalgebra) (T : centralizer D) :
    ((h • T : centralizer D) : Derivation K R R) = h.1 • (T : Derivation K R R) := rfl

end CentralizerDef

section CharZeroAndLemmas

/-- Chain rule $D(\theta(f)) = \theta'(f)\,D(f)$ for an arbitrary $K$-derivation $D$. -/
theorem derivation_aeval {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (f : R) (θ : K[X]) :
    D (Polynomial.aeval f θ) = Polynomial.aeval f (Polynomial.derivative θ) * D f := by
  induction θ using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp [map_add, ihP, ihQ, add_mul]
  | monomial n c =>
    cases n with
    | zero =>
      simp
    | succ n =>
      simp [Polynomial.aeval_monomial, D.leibniz_pow]
      ring

/-- In characteristic zero over a field, $D_f = 0$ if and only if $f$ is a constant polynomial. -/
theorem jacobianDeriv_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    (f : MvPolynomial (Fin 2) K) :
    jacobianDeriv f = 0 ↔ f ∈ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  constructor
  · intro h0
    have hpx : pderiv 0 f = 0 := by
      have := congrArg (fun D ↦ D (X 1)) h0
      simpa using this
    have hpy : pderiv 1 f = 0 := by
      have := congrArg (fun D ↦ D (X 0)) h0
      simpa using this
    refine ⟨f.coeff 0, ?_⟩
    ext m
    by_cases hm0 : m 0 = 0
    · by_cases hm1 : m 1 = 0
      · have hm : m = 0 := by
          ext i
          fin_cases i <;> assumption
        subst hm
        simp
      · have h1 := congrArg (fun q : MvPolynomial (Fin 2) K ↦
            q.coeff (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1 - 1))) hpy
        rw [coeff_pderiv] at h1
        have hz : (0 : MvPolynomial (Fin 2) K).coeff
            (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1 - 1)) = 0 := rfl
        rw [hz] at h1
        have hm_eq :
            Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1 - 1) + Finsupp.single 1 1 = m := by
          ext i
          fin_cases i
          · simp
          · simp; omega
        simp only [hm_eq, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
        have hcast : ((m 1 - 1 : ℕ) : K) + 1 ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero (m 1 - 1)
        have hcm : f.coeff m = 0 := (mul_eq_zero.mp h1).resolve_right hcast
        have hm_ne : (0 : Fin 2 →₀ ℕ) ≠ m := by
          intro h
          have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
          simp at this
          exact hm1 this.symm
        simp [coeff_C, hm_ne, hcm]
    · have h0' := congrArg (fun q : MvPolynomial (Fin 2) K ↦
          q.coeff (Finsupp.single 0 (m 0 - 1) + Finsupp.single 1 (m 1))) hpx
      rw [coeff_pderiv] at h0'
      have hz : (0 : MvPolynomial (Fin 2) K).coeff
          (Finsupp.single 0 (m 0 - 1) + Finsupp.single 1 (m 1)) = 0 := rfl
      rw [hz] at h0'
      have hm_eq :
          Finsupp.single 0 (m 0 - 1) + Finsupp.single 1 (m 1) + Finsupp.single 0 1 = m := by
        ext i
        fin_cases i
        · simp; omega
        · simp
      simp only [hm_eq, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0'
      have hcast : ((m 0 - 1 : ℕ) : K) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (m 0 - 1)
      have hcm : f.coeff m = 0 := (mul_eq_zero.mp h0').resolve_right hcast
      have hm_ne : (0 : Fin 2 →₀ ℕ) ≠ m := by
        intro h
        have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
        simp at this
        exact hm0 this.symm
      simp [coeff_C, hm_ne, hcm]
  · rintro ⟨c, rfl⟩
    exact jacobianDeriv_C c

private noncomputable def integrateVar {K : Type*} [Field K] (i : Fin 2) :
    MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  (Finsupp.lsum K fun m : Fin 2 →₀ ℕ ↦
    (LinearMap.id : K →ₗ[K] K).smulRight
      (C (((m i + 1 : ℕ) : K)⁻¹) * monomial (m + Finsupp.single i 1) 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

private lemma integrateVar_monomial {K : Type*} [Field K] (i : Fin 2)
    (m : Fin 2 →₀ ℕ) (c : K) :
    integrateVar i (monomial m c) =
      C (c * ((m i + 1 : ℕ) : K)⁻¹) * monomial (m + Finsupp.single i 1) 1 := by
  have hsingle : (AddMonoidAlgebra.coeffLinearEquiv K) (monomial m c) = Finsupp.single m c := rfl
  simp [integrateVar, hsingle, C_mul']

private lemma pderiv_integrateVar {K : Type*} [Field K] [CharZero K] (i : Fin 2)
    (f : MvPolynomial (Fin 2) K) :
    pderiv i (integrateVar i f) = f := by
  induction f using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | monomial m c =>
    rw [integrateVar_monomial, pderiv_C_mul, pderiv_monomial]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one,
      add_tsub_cancel_right]
    have hne : ((m i : K) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (m i)
    rw [← C_mul_monomial, ← mul_assoc, ← C_mul, C_mul_monomial, mul_one, mul_assoc,
      inv_mul_cancel₀ hne, mul_one]

private lemma finset_sum_poly_coeff {K : Type*} [Semiring K] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- **Lemma 1(3)** (`\label{lem1}`): over a field of characteristic zero, every divergence-free
derivation $T \in W_2(\mathbb{K})$ is a Jacobian derivation $T = D_g$ for some
$g \in \mathbb{K}[x, y]$. -/
theorem exists_jacobianDeriv_eq_of_divergence_eq_zero {K : Type*} [Field K] [CharZero K]
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hdiv : divergence T = 0) :
    ∃ g : MvPolynomial (Fin 2) K, jacobianDeriv g = T := by
  let P := T (X 0)
  let Q := T (X 1)
  let g₀ := integrateVar 0 Q
  have hg₀_x : pderiv 0 g₀ = Q := pderiv_integrateVar 0 Q
  have hrem_x : pderiv 0 (P + pderiv 1 g₀) = 0 := by
    rw [map_add, pderiv_comm (0 : Fin 2) 1, hg₀_x]
    exact hdiv
  obtain ⟨H, hH⟩ := PlaneAutomorphism.exists_aeval_X_one_of_pderiv_zero_eq_zero hrem_x
  change T (X 0) + pderiv 1 g₀ = Polynomial.aeval (X 1) H at hH
  let H_int : K[X] := ∑ n ∈ Finset.range (H.natDegree + 1),
    Polynomial.monomial (n + 1) (H.coeff n * ((n + 1 : ℕ) : K)⁻¹)
  have hH_deriv : Polynomial.derivative H_int = H := by
    ext n
    simp only [H_int, Polynomial.derivative_sum, Polynomial.derivative_monomial,
      Nat.add_sub_cancel]
    rw [finset_sum_poly_coeff]
    rw [Finset.sum_eq_single n]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · intro b _ hbn
      simp [Polynomial.coeff_monomial, hbn]
    · intro hn
      simp only [Finset.mem_range, not_lt] at hn
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hn)]
  refine ⟨g₀ - Polynomial.aeval (X 1) H_int, ?_⟩
  refine derivation_fin2_ext ?_ ?_
  · rw [jacobianDeriv_X_zero, map_sub, derivation_aeval (pderiv 1) (X 1) H_int]
    simp only [pderiv_X_self, mul_one, hH_deriv]
    calc -(pderiv 1 g₀ - Polynomial.aeval (X 1) H)
        = (T (X 0) + pderiv 1 g₀) - pderiv 1 g₀ := by rw [hH]; ring
      _ = T (X 0) := add_sub_cancel_right _ _
  · rw [jacobianDeriv_X_one, map_sub, derivation_aeval (pderiv 0) (X 1) H_int]
    simp only [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero, hg₀_x]
    rfl

/-- Auxiliary commutator identity: if $T(f) = h$, then $[T, D_f] = D_h - (\mathrm{div}\,T) D_f$. -/
theorem commutator_jacobianDeriv_of_apply_eq {K : Type*} [CommRing K]
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (f h : MvPolynomial (Fin 2) K) (hTf : T f = h) :
    ⁅T, jacobianDeriv f⁆ = jacobianDeriv h - divergence T • jacobianDeriv f := by
  have hcomp : T (X 0) * pderiv 0 f + T (X 1) * pderiv 1 f = h :=
    (derivation_fin2_apply T f).symm.trans hTf
  have hx := congrArg (pderiv (0 : Fin 2)) hcomp
  have hy := congrArg (pderiv (1 : Fin 2)) hcomp
  simp only [map_add, pderiv_mul] at hx hy
  have hswap : pderiv (0 : Fin 2) (pderiv 1 f) = pderiv 1 (pderiv 0 f) :=
    pderiv_comm 0 1 f
  refine derivation_fin2_ext ?_ ?_
  · simp only [Derivation.commutator_apply, jacobianDeriv_apply, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, zero_sub,
      sub_apply, smul_apply, smul_eq_mul, divergence, map_neg]
    rw [derivation_fin2_apply T (pderiv 1 f), hswap]
    linear_combination -hy
  · simp only [Derivation.commutator_apply, jacobianDeriv_apply, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero,
      sub_apply, smul_apply, smul_eq_mul, divergence]
    rw [derivation_fin2_apply T (pderiv 0 f)]
    rw [hswap] at hx
    linear_combination hx

/-- **Lemma 2** (`\label{lem2}`): if $T \in W_2(\mathbb{K})$ and $T(f) = \lambda f$, then
$[T, D_f] = D_{\lambda f} - (\mathrm{div}\,T) D_f$. -/
theorem commutator_jacobianDeriv_of_apply_eq_mul {K : Type*} [CommRing K]
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (f lam : MvPolynomial (Fin 2) K) (hTf : T f = lam * f) :
    ⁅T, jacobianDeriv f⁆ = jacobianDeriv (lam * f) - divergence T • jacobianDeriv f :=
  commutator_jacobianDeriv_of_apply_eq T f (lam * f) hTf

/-- **Remark 1** (`\label{rem1}`): expanding $D_{\lambda f} = \lambda D_f + f D_\lambda$ in
Lemma 2 yields $[T, D_f] = f D_\lambda + (\lambda - \mathrm{div}\,T) D_f$. -/
theorem commutator_jacobianDeriv_of_apply_eq_mul_expanded {K : Type*} [CommRing K]
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (f lam : MvPolynomial (Fin 2) K) (hTf : T f = lam * f) :
    ⁅T, jacobianDeriv f⁆ =
      f • jacobianDeriv lam + (lam - divergence T) • jacobianDeriv f := by
  rw [commutator_jacobianDeriv_of_apply_eq_mul T f lam hTf, jacobianDeriv_mul]
  refine derivation_fin2_ext ?_ ?_
  · simp; ring
  · simp; ring

/-- Counterexample showing the sign flip $(\mathrm{div}\,T - \lambda)$ written at the end of
Remark 1 (`main.tex:225`) differs from the true commutator $f D_\lambda + (\lambda -
\mathrm{div}\,T) D_f$: for $f = x$, $\lambda = 1$, and $T = x \partial_x + y \partial_y$ over
$\mathbb{Q}$, $T(f) = f$, $\mathrm{div}\,T = 2$, and $[T, D_x] = -D_x \ne +D_x$. -/
theorem remark1_sign_discrepancy :
    let f : MvPolynomial (Fin 2) ℚ := (X 0 : MvPolynomial (Fin 2) ℚ)
    let lam : MvPolynomial (Fin 2) ℚ := (C (1 : ℚ) : MvPolynomial (Fin 2) ℚ)
    let T : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
      (X 0 : MvPolynomial (Fin 2) ℚ) • pderiv 0 + (X 1 : MvPolynomial (Fin 2) ℚ) • pderiv 1
    T f = lam * f ∧
      ⁅T, jacobianDeriv f⁆ ≠ f • jacobianDeriv lam + (divergence T - lam) • jacobianDeriv f := by
  intro f lam T
  refine ⟨?_, fun heq ↦ ?_⟩
  · simp only [T, f, lam, C_1, add_apply, smul_apply, smul_eq_mul, pderiv_X_self, mul_one,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero, one_mul]
  · have h1 := congrArg (fun D ↦ MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℚ)) (D (X 1))) heq
    simp only [T, f, lam, Derivation.commutator_apply, add_apply, smul_apply, smul_eq_mul,
      pderiv_X_self, mul_one, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
      jacobianDeriv_X_one, divergence, map_sub, map_add, map_mul, map_one, eval_X] at h1
    norm_num at h1

end CharZeroAndLemmas

end Papers.arxiv_2311_04866
