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

public import Papers.arxiv_2311_04866.ClosedKernel

import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commutation Criterion for Centralizers of Jacobian Derivations

This module formalizes Section 2 of `arXiv:2311.04866` (*A criterion for centralizers to have
rank $2$*, `main.tex:227-399`):

- **Lemma 3** (`\label{lem3}`, `main.tex:227-230`):
  `Papers.«arxiv-2311.04866».exists_jacobianDeriv_eq_of_apply_eq_C` (if $f \notin \mathbb{K}$,
  $[T, D_f] = 0$, and $T(f) = c \in \mathbb{K}$, then $T = D_g$ for some $g \in \mathbb{K}[x, y]$),
  together with `Papers.«arxiv-2311.04866».lemma3_constant_counterexample` showing that $f \notin
  \mathbb{K}$ is required.
- **Corollary 1(1)** (`\label{cor1}`, `main.tex:255-257`):
  `Papers.«arxiv-2311.04866».exists_mul_jacobianDeriv_eq_of_apply_eq_zero` and
  `Papers.«arxiv-2311.04866».exists_rat_mem_ker_smul_eq_of_apply_eq_zero` (if $[T, D_f] = 0$ and
  $T(f) = 0$ with $f \notin \mathbb{K}$, then $T = \varphi D_f$ for some $\varphi \in \ker_R(D_f)$).
- **Corollary 1(2)** (`\label{cor1}`, `main.tex:258-261`):
  `Papers.«arxiv-2311.04866».exists_jacobianPair_of_apply_eq_C_ne_zero` (if $[T, D_f] = 0$ and
  $T(f) = c \in \mathbb{K}^\times$, then $T = D_g$ for a Jacobian pair $(f, g)$ with
  $D_g(f) = -D_f(g) = c$).
- **Theorem 1** (`\label{Th1}`, `main.tex:281-287`):
  `Papers.«arxiv-2311.04866».mem_centralizer_jacobianDeriv_iff` (for $f = \theta(p)$ with $p$
  nonconstant closed and $\deg \theta \ge 1$, $[T, D_f] = 0$ iff $T(p) = \psi(p)$ for some
  $\psi \in \mathbb{K}[t]$ satisfying
  $\theta''(p)\psi(p) = \theta'(p)(\mathrm{div}\,T - \psi'(p))$).
- **Corollary 4** (`\label{cor4}`, `main.tex:379-384`):
  `Papers.«arxiv-2311.04866».mem_centralizer_jacobianDeriv_iff_of_isClosedPolynomial` and
  `Papers.«arxiv-2311.04866».mem_centralizer_jacobianDeriv_iff_of_irreducible`.
- **Section 2 Example** (`main.tex:390-399`):
  `Papers.«arxiv-2311.04866».commutator_eigen_jacobianDeriv_eq_zero`,
  `Papers.«arxiv-2311.04866».linearIndependent_eigen_jacobianDeriv`, and the explicit polynomials
  $f(x, y) = x(x - 1)y$ and $g(x, y) = x^3(x - 1)y^2$ satisfying $D_f(g) = g$.
-/

@[expose] public section

namespace Papers.arxiv_2311_04866

open MvPolynomial
open scoped Polynomial

section Lemma3AndCorollary1

/-- **Lemma 3** (`\label{lem3}`, `main.tex:227-230`): over a field $\mathbb{K}$ of characteristic
zero, if $f \in \mathbb{K}[x, y] \setminus \mathbb{K}$, $T \in W_2(\mathbb{K})$ commutes with
$D_f$, and $T(f) = c \in \mathbb{K}$, then $T = D_g$ for some $g \in \mathbb{K}[x, y]$. -/
theorem exists_jacobianDeriv_eq_of_apply_eq_C {K : Type*} [Field K] [CharZero K]
    {f : MvPolynomial (Fin 2) K} (hf : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    {T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hcomm : T ∈ centralizer (jacobianDeriv f)) {c : K} (hTf : T f = C c) :
    ∃ g : MvPolynomial (Fin 2) K, T = jacobianDeriv g := by
  have hbr : ⁅T, jacobianDeriv f⁆ = 0 := (mem_centralizer_iff _ _).mp hcomm
  have hid := commutator_jacobianDeriv_of_apply_eq T f (C c) hTf
  rw [hbr, jacobianDeriv_C, zero_sub] at hid
  have hid' : divergence T • jacobianDeriv f = 0 := neg_eq_zero.mp hid.symm
  have hdiv : divergence T = 0 := by
    by_contra hdiv0
    apply hf
    rw [← jacobianDeriv_eq_zero_iff]
    refine derivation_fin2_ext ?_ ?_
    · have h0 := congrArg (fun D ↦ D (X 0)) hid'
      simp only [smul_apply, smul_eq_mul, zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left hdiv0
    · have h1 := congrArg (fun D ↦ D (X 1)) hid'
      simp only [smul_apply, smul_eq_mul, zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left hdiv0
  obtain ⟨g, hg⟩ := exists_jacobianDeriv_eq_of_divergence_eq_zero T hdiv
  exact ⟨g, hg.symm⟩

/-- Counterexample showing why Lemma 3 (`main.tex:227-230`) requires $f \notin \mathbb{K}$: for
$f = 0$ and $T = x \partial_x$ over $\mathbb{Q}$, $[T, D_f] = 0$ and $T(f) = 0$, yet
$\mathrm{div}\,T = 1 \ne 0$, so $T$ is not a Jacobian derivation. -/
theorem lemma3_constant_counterexample :
    let f : MvPolynomial (Fin 2) ℚ := 0
    let T : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
      (X 0 : MvPolynomial (Fin 2) ℚ) • pderiv 0
    T ∈ centralizer (jacobianDeriv f) ∧ T f = C 0 ∧
      ∀ g : MvPolynomial (Fin 2) ℚ, T ≠ jacobianDeriv g := by
  intro f T
  refine ⟨?_, ?_, fun g hg ↦ ?_⟩
  · rw [mem_centralizer_iff]
    have hDf0 : jacobianDeriv f = 0 := (jacobianDeriv_eq_zero_iff f).mpr ⟨0, map_zero C⟩
    rw [hDf0]
    ext a
    simp
  · simp [T, f]
  · have hdiv := congrArg divergence hg
    rw [divergence_jacobianDeriv] at hdiv
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℚ))) hdiv
    have hdivT : divergence T = 1 := by
      rw [divergence_def]
      simp [T]
    rw [hdivT] at h0
    simp only [map_one, map_zero] at h0
    norm_num at h0

/-- Polynomial cleared-denominator form of **Corollary 1(1)** (`\label{cor1}`, `main.tex:255-257`):
if $f \in \mathbb{K}[x, y] \setminus \mathbb{K}$, $T \in C_{W_2(\mathbb{K})}(D_f)$, and
$T(f) = 0$, then there exist $g_1, g_2 \in \mathbb{K}[x, y]$ with $g_1 \ne 0$, $g_1 T = g_2 D_f$,
and $g_1 D_f(g_2) = g_2 D_f(g_1)$ (so $g_2 / g_1 \in \ker_R(D_f)$). -/
theorem exists_mul_jacobianDeriv_eq_of_apply_eq_zero {K : Type*} [Field K] [CharZero K]
    {f : MvPolynomial (Fin 2) K} (hf : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    {T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hcomm : T ∈ centralizer (jacobianDeriv f)) (hTf : T f = 0) :
    ∃ g₁ g₂ : MvPolynomial (Fin 2) K,
      g₁ ≠ 0 ∧ g₁ • T = g₂ • jacobianDeriv f ∧
      g₁ * jacobianDeriv f g₂ = g₂ * jacobianDeriv f g₁ := by
  have hDf_ne : jacobianDeriv f ≠ 0 := fun h ↦ hf ((jacobianDeriv_eq_zero_iff f).mp h)
  have hex_h : ∃ h : MvPolynomial (Fin 2) K, jacobianDeriv f h ≠ 0 := by
    by_cases h0 : jacobianDeriv f (X 0) ≠ 0
    · exact ⟨X 0, h0⟩
    · push Not at h0
      refine ⟨X 1, fun h1 ↦ hDf_ne (derivation_fin2_ext h0 h1)⟩
  obtain ⟨h, hg₁_ne⟩ := hex_h
  let g₁ : MvPolynomial (Fin 2) K := jacobianDeriv f h
  let g₂ : MvPolynomial (Fin 2) K := T h
  let E : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    g₂ • jacobianDeriv f - g₁ • T
  have hEf : E f = 0 := by
    simp only [E, sub_apply, smul_apply, smul_eq_mul, jacobianDeriv_self, mul_zero, hTf, sub_self]
  have hEh : E h = 0 := by
    simp only [E, sub_apply, smul_apply, smul_eq_mul, g₁, g₂]
    ring
  have hE0 : E = 0 := by
    rw [derivation_fin2_apply] at hEf hEh
    have hdet : pderiv 0 f * pderiv 1 h - pderiv 1 f * pderiv 0 h = g₁ := by
      simp [g₁, jacobianDeriv_apply]
    refine derivation_fin2_ext ?_ ?_
    · have hmul0 : E (X 0) * g₁ = 0 := by
        rw [← hdet]
        calc E (X 0) * (pderiv 0 f * pderiv 1 h - pderiv 1 f * pderiv 0 h)
            = (E (X 0) * pderiv 0 f + E (X 1) * pderiv 1 f) * pderiv 1 h -
                (E (X 0) * pderiv 0 h + E (X 1) * pderiv 1 h) * pderiv 1 f := by ring
          _ = 0 := by rw [hEf, hEh]; ring
      exact (mul_eq_zero.mp hmul0).resolve_right hg₁_ne
    · have hmul1 : E (X 1) * g₁ = 0 := by
        rw [← hdet]
        calc E (X 1) * (pderiv 0 f * pderiv 1 h - pderiv 1 f * pderiv 0 h)
            = (E (X 0) * pderiv 0 h + E (X 1) * pderiv 1 h) * pderiv 0 f -
                (E (X 0) * pderiv 0 f + E (X 1) * pderiv 1 f) * pderiv 0 h := by ring
          _ = 0 := by rw [hEf, hEh]; ring
      exact (mul_eq_zero.mp hmul1).resolve_right hg₁_ne
  have hrel : g₁ • T = g₂ • jacobianDeriv f := (sub_eq_zero.mp hE0).symm
  have hbr : ⁅T, jacobianDeriv f⁆ = 0 := (mem_centralizer_iff _ _).mp hcomm
  have hcomm_h := congrArg (fun D ↦ D h) hbr
  simp only [Derivation.commutator_apply, zero_apply] at hcomm_h
  have hTg₁_eq : T g₁ = jacobianDeriv f g₂ := sub_eq_zero.mp hcomm_h
  have hmul_rel := congrArg (fun D ↦ D g₁) hrel
  simp only [smul_apply, smul_eq_mul, hTg₁_eq] at hmul_rel
  exact ⟨g₁, g₂, hg₁_ne, hrel, hmul_rel⟩

/-- **Corollary 1(1)** (`\label{cor1}`, `main.tex:255-257`): if $f \in \mathbb{K}[x, y] \setminus
\mathbb{K}$, $T \in C_{W_2(\mathbb{K})}(D_f)$, and $T(f) = 0$, then $T = \varphi D_f$ on
$R = \mathbb{K}(x, y)$ for some rational function $\varphi \in \ker_R(D_f)$. -/
theorem exists_rat_mem_ker_smul_eq_of_apply_eq_zero {K : Type*} [Field K] [CharZero K]
    {f : MvPolynomial (Fin 2) K} (hf : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    {T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hcomm : T ∈ centralizer (jacobianDeriv f)) (hTf : T f = 0) :
    ∃ φ : FractionRing (MvPolynomial (Fin 2) K),
      ratJacobianDeriv f φ = 0 ∧
      T.localization (nonZeroDivisors (MvPolynomial (Fin 2) K))
        (FractionRing (MvPolynomial (Fin 2) K)) = φ • ratJacobianDeriv f := by
  obtain ⟨g₁, g₂, hg₁0, hrel, hker_num⟩ :=
    exists_mul_jacobianDeriv_eq_of_apply_eq_zero hf hcomm hTf
  let A := MvPolynomial (Fin 2) K
  let R := FractionRing A
  let g₁R : R := algebraMap A R g₁
  let g₂R : R := algebraMap A R g₂
  have hg₁R0 : g₁R ≠ 0 :=
    fun h ↦ hg₁0 (IsFractionRing.injective A R (h.trans (map_zero _).symm))
  let φ : R := g₂R / g₁R
  refine ⟨φ, ?_, ?_⟩
  · have hleib := (ratJacobianDeriv f).leibniz φ g₁R
    have hmul1 : φ * g₁R = g₂R := div_mul_cancel₀ g₂R hg₁R0
    rw [hmul1, smul_eq_mul, smul_eq_mul] at hleib
    have hmul2 := congrArg (fun x : R ↦ g₁R * x) hleib
    rw [ratJacobianDeriv_algebraMap, ratJacobianDeriv_algebraMap] at hmul2
    have hnumR : g₁R * algebraMap A R (jacobianDeriv f g₂) =
        g₂R * algebraMap A R (jacobianDeriv f g₁) := by
      rw [← map_mul, ← map_mul, hker_num]
    have hzero : (g₁R * g₁R) * ratJacobianDeriv f φ = 0 := by
      calc (g₁R * g₁R) * ratJacobianDeriv f φ
          = g₁R * (φ * algebraMap A R (jacobianDeriv f g₁) + g₁R * ratJacobianDeriv f φ) -
              (φ * g₁R) * algebraMap A R (jacobianDeriv f g₁) := by ring
        _ = g₁R * algebraMap A R (jacobianDeriv f g₂) -
              g₂R * algebraMap A R (jacobianDeriv f g₁) := by rw [← hmul2, hmul1]
        _ = 0 := sub_eq_zero.mpr hnumR
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hg₁R0 hg₁R0)
  · apply Derivation.ext
    intro z
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) z
    have hb0 : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hbR0 : algebraMap A R (b : A) ≠ 0 :=
      fun h ↦ hb0 (IsFractionRing.injective A R (h.trans (map_zero _).symm))
    apply mul_left_cancel₀ (mul_ne_zero hg₁R0 hbR0)
    have hloc_b : ∀ D : Derivation K A A,
        (D.localization (nonZeroDivisors A) R) (IsLocalization.mk' R a b) *
          algebraMap A R (b : A) =
          algebraMap A R (D a) -
            (IsLocalization.mk' R a b) * algebraMap A R (D (b : A)) := by
      intro D
      have hleib := (D.localization (nonZeroDivisors A) R).leibniz
        (IsLocalization.mk' R a b) (algebraMap A R (b : A))
      rw [mul_comm (IsLocalization.mk' R a b) (algebraMap A R (b : A)),
        IsLocalization.mk'_spec', Derivation.localization_algebraMap,
        Derivation.localization_algebraMap, smul_eq_mul, smul_eq_mul] at hleib
      linear_combination -hleib
    have hrel_apply : ∀ x : A, g₁R * algebraMap A R (T x) =
        g₂R * algebraMap A R (jacobianDeriv f x) := by
      intro x
      have hx := congrArg (fun D ↦ algebraMap A R (D x)) hrel
      simp only [smul_apply, smul_eq_mul, map_mul] at hx
      exact hx
    simp only [smul_apply, smul_eq_mul]
    have h1 := hloc_b T
    have h2 := hloc_b (jacobianDeriv f)
    rw [← ratJacobianDeriv_def] at h2
    calc (g₁R * algebraMap A R (b : A)) *
          (T.localization (nonZeroDivisors A) R) (IsLocalization.mk' R a b)
        = g₁R * ((T.localization (nonZeroDivisors A) R) (IsLocalization.mk' R a b) *
            algebraMap A R (b : A)) := by ring
      _ = g₁R * algebraMap A R (T a) -
            (IsLocalization.mk' R a b) * (g₁R * algebraMap A R (T (b : A))) := by
          rw [h1]; ring
      _ = g₂R * algebraMap A R (jacobianDeriv f a) -
            (IsLocalization.mk' R a b) * (g₂R * algebraMap A R (jacobianDeriv f (b : A))) := by
          rw [hrel_apply a, hrel_apply (b : A)]
      _ = g₂R * (algebraMap A R (jacobianDeriv f a) -
            (IsLocalization.mk' R a b) * algebraMap A R (jacobianDeriv f (b : A))) := by ring
      _ = g₂R * (ratJacobianDeriv f (IsLocalization.mk' R a b) * algebraMap A R (b : A)) := by
          rw [h2]
      _ = (g₁R * algebraMap A R (b : A)) * (φ * ratJacobianDeriv f (IsLocalization.mk' R a b)) := by
          calc g₂R * (ratJacobianDeriv f (IsLocalization.mk' R a b) * algebraMap A R (b : A))
              = (φ * g₁R) * (ratJacobianDeriv f (IsLocalization.mk' R a b) *
                  algebraMap A R (b : A)) := by rw [div_mul_cancel₀ g₂R hg₁R0]
            _ = (g₁R * algebraMap A R (b : A)) *
                  (φ * ratJacobianDeriv f (IsLocalization.mk' R a b)) := by ring

/-- **Corollary 1(2)** (`\label{cor1}`, `main.tex:258-261`): over a field $\mathbb{K}$ of
characteristic zero, if $T \in C_{W_2(\mathbb{K})}(D_f)$ and $T(f) = c$ with $c \ne 0$, then
$T = D_g$ for some $g \in \mathbb{K}[x, y]$ such that $(f, g)$ is a Jacobian pair:
$D_g(f) = -D_f(g) = c$. -/
theorem exists_jacobianPair_of_apply_eq_C_ne_zero {K : Type*} [Field K] [CharZero K]
    {f : MvPolynomial (Fin 2) K}
    {T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hcomm : T ∈ centralizer (jacobianDeriv f)) {c : K} (hc : c ≠ 0) (hTf : T f = C c) :
    ∃ g : MvPolynomial (Fin 2) K,
      T = jacobianDeriv g ∧ jacobianDeriv g f = C c ∧ -jacobianDeriv f g = C c := by
  have hf_notC : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
    rintro ⟨a, rfl⟩
    rw [← MvPolynomial.algebraMap_eq, T.map_algebraMap] at hTf
    exact hc (C_injective (σ := Fin 2) (R := K) (by simpa using hTf)).symm
  obtain ⟨g, rfl⟩ := exists_jacobianDeriv_eq_of_apply_eq_C hf_notC hcomm hTf
  refine ⟨g, rfl, hTf, ?_⟩
  have hasym : jacobianDeriv f g = -jacobianDeriv g f := by
    simp only [jacobianDeriv_apply]
    ring
  rw [hasym, neg_neg, hTf]

end Lemma3AndCorollary1

section Theorem1AndCorollary4

/-- Unified commutator formula along a polynomial composition $f = \theta(p)$: whenever
$T(p) = \psi(p)$, we have
$[T, D_{\theta(p)}] = (\theta''(p)\psi(p) - \theta'(p)(\mathrm{div}\,T - \psi'(p))) D_p$. -/
theorem commutator_jacobianDeriv_aeval_of_apply_eq_aeval {K : Type*} [CommRing K]
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (p : MvPolynomial (Fin 2) K) (θ ψ : K[X])
    (hTp : T p = Polynomial.aeval p ψ) :
    ⁅T, jacobianDeriv (Polynomial.aeval p θ)⁆ =
      (Polynomial.aeval p (Polynomial.derivative (Polynomial.derivative θ)) *
          Polynomial.aeval p ψ -
        Polynomial.aeval p (Polynomial.derivative θ) *
          (divergence T - Polynomial.aeval p (Polynomial.derivative ψ))) •
        jacobianDeriv p := by
  rw [jacobianDeriv_aeval]
  have h1 := commutator_smul_smul T (jacobianDeriv p) (1 : MvPolynomial (Fin 2) K)
    (Polynomial.aeval p (Polynomial.derivative θ))
  rw [one_smul, Derivation.map_one_eq_zero, mul_zero, zero_smul, sub_zero, one_mul] at h1
  rw [h1, derivation_aeval T p (Polynomial.derivative θ), hTp]
  have hTp_br := commutator_jacobianDeriv_of_apply_eq T p (Polynomial.aeval p ψ) hTp
  rw [jacobianDeriv_aeval] at hTp_br
  rw [hTp_br]
  refine derivation_fin2_ext ?_ ?_
  · simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  · simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring

/-- **Theorem 1** (`\label{Th1}`, `main.tex:281-287`): over an algebraically closed field
$\mathbb{K}$ of characteristic zero, let $f = \theta(p)$ for a nonconstant closed polynomial
$p \in \mathbb{K}[x, y] \setminus \mathbb{K}$ with $\deg \theta \ge 1$. A derivation
$T \in W_2(\mathbb{K})$ commutes with $D_f$ if and only if there exists $\psi \in \mathbb{K}[t]$
such that $T(p) = \psi(p)$ and $\theta''(p)\psi(p) = \theta'(p)(\mathrm{div}\,T - \psi'(p))$. -/
theorem mem_centralizer_jacobianDeriv_iff {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {f p : MvPolynomial (Fin 2) K}
    (hp_notC : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    (hp_closed : IsClosedPolynomial p) {θ : K[X]} (hθ_deg : 1 ≤ θ.natDegree)
    (hf : f = Polynomial.aeval p θ)
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    T ∈ centralizer (jacobianDeriv f) ↔
      ∃ ψ : K[X], T p = Polynomial.aeval p ψ ∧
        Polynomial.aeval p (Polynomial.derivative (Polynomial.derivative θ)) *
            Polynomial.aeval p ψ =
          Polynomial.aeval p (Polynomial.derivative θ) *
            (divergence T - Polynomial.aeval p (Polynomial.derivative ψ)) := by
  have hDp_ne : jacobianDeriv p ≠ 0 :=
    fun h ↦ hp_notC ((jacobianDeriv_eq_zero_iff p).mp h)
  have hf_notC : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
    rintro ⟨c, hc⟩
    have hdeg_pos : 0 < (θ - Polynomial.C c).natDegree := by
      rw [Polynomial.natDegree_sub_C]
      omega
    apply transcendental_of_not_mem_range_C hp_notC
    refine ⟨θ - Polynomial.C c, Polynomial.ne_zero_of_natDegree_gt hdeg_pos, ?_⟩
    rw [map_sub, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← hf, hc, sub_self]
  have hgen : IsGenerativeClosedFor p f := ⟨hp_closed, θ, hf.symm⟩
  constructor
  · intro hcomm
    have hbr : ⁅T, jacobianDeriv f⁆ = 0 := (mem_centralizer_iff _ _).mp hcomm
    have hp_ker : p ∈ (jacobianDeriv f).kerSubalgebra := by
      rw [kerSubalgebra_jacobianDeriv_eq_adjoin hf_notC hgen]
      exact Algebra.subset_adjoin rfl
    have hTp_ker : T p ∈ (jacobianDeriv f).kerSubalgebra := by
      rw [Derivation.mem_kerSubalgebra_iff] at hp_ker ⊢
      have h1 := congrArg (fun D ↦ D p) hbr
      simp only [Derivation.commutator_apply, zero_apply, hp_ker, map_zero] at h1
      exact neg_eq_zero.mp (zero_sub ((jacobianDeriv f) (T p)) ▸ h1)
    rw [kerSubalgebra_jacobianDeriv_eq_adjoin hf_notC hgen,
      Algebra.adjoin_singleton_eq_range_aeval] at hTp_ker
    obtain ⟨ψ, hψ⟩ := hTp_ker
    have hTp : T p = Polynomial.aeval p ψ := hψ.symm
    refine ⟨ψ, hTp, ?_⟩
    have hid := commutator_jacobianDeriv_aeval_of_apply_eq_aeval T p θ ψ hTp
    rw [← hf, hbr] at hid
    have hcoeff0 : Polynomial.aeval p (Polynomial.derivative (Polynomial.derivative θ)) *
        Polynomial.aeval p ψ -
        Polynomial.aeval p (Polynomial.derivative θ) *
          (divergence T - Polynomial.aeval p (Polynomial.derivative ψ)) = 0 := by
      by_contra hne
      apply hDp_ne
      refine derivation_fin2_ext ?_ ?_
      · have h0 := congrArg (fun D ↦ D (X 0)) hid
        simp only [smul_apply, smul_eq_mul, zero_apply] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left hne
      · have h1 := congrArg (fun D ↦ D (X 1)) hid
        simp only [smul_apply, smul_eq_mul, zero_apply] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hne
    exact sub_eq_zero.mp hcoeff0
  · rintro ⟨ψ, hTp, hode⟩
    rw [mem_centralizer_iff, hf, commutator_jacobianDeriv_aeval_of_apply_eq_aeval T p θ ψ hTp,
      sub_eq_zero.mpr hode, zero_smul]

/-- **Corollary 4** (`\label{cor4}`, `main.tex:379-384`): over an algebraically closed field
$\mathbb{K}$ of characteristic zero, if $f \in \mathbb{K}[x, y] \setminus \mathbb{K}$ is a closed
polynomial, then $T \in C_{W_2(\mathbb{K})}(D_f)$ if and only if $T(f) = \psi(f)$ for some
$\psi \in \mathbb{K}[t]$ with $\mathrm{div}\,T = \psi'(f)$. -/
theorem mem_centralizer_jacobianDeriv_iff_of_isClosedPolynomial {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] {f : MvPolynomial (Fin 2) K}
    (hf_notC : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    (hf_closed : IsClosedPolynomial f)
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    T ∈ centralizer (jacobianDeriv f) ↔
      ∃ ψ : K[X], T f = Polynomial.aeval f ψ ∧
        divergence T = Polynomial.aeval f (Polynomial.derivative ψ) := by
  have hiff := mem_centralizer_jacobianDeriv_iff (f := f) (p := f) hf_notC hf_closed
    (θ := Polynomial.X) (by simp) (by simp) T
  simp only [Polynomial.derivative_X, Polynomial.derivative_one, map_zero, zero_mul, map_one,
    one_mul] at hiff
  refine hiff.trans ⟨?_, ?_⟩
  · rintro ⟨ψ, hTf, hdiv⟩; exact ⟨ψ, hTf, by linear_combination -hdiv⟩
  · rintro ⟨ψ, hTf, hdiv⟩; exact ⟨ψ, hTf, by linear_combination -hdiv⟩

/-- **Corollary 4** for irreducible polynomials (`\label{cor4}`, `main.tex:379-384`): if
$f \in \mathbb{K}[x, y]$ is irreducible over an algebraically closed field $\mathbb{K}$ of
characteristic zero, then $T \in C_{W_2(\mathbb{K})}(D_f)$ if and only if $T(f) = \psi(f)$ for
some $\psi \in \mathbb{K}[t]$ with $\mathrm{div}\,T = \psi'(f)$. -/
theorem mem_centralizer_jacobianDeriv_iff_of_irreducible {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (T : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    T ∈ centralizer (jacobianDeriv f) ↔
      ∃ ψ : K[X], T f = Polynomial.aeval f ψ ∧
        divergence T = Polynomial.aeval f (Polynomial.derivative ψ) := by
  have hf_notC : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
    rintro ⟨c, rfl⟩
    by_cases hc0 : c = 0
    · subst hc0; simp at hf
    · exact hf.not_isUnit (IsUnit.map C (Ne.isUnit hc0))
  exact mem_centralizer_jacobianDeriv_iff_of_isClosedPolynomial hf_notC
    (IsClosedPolynomial.of_irreducible hf) T

end Theorem1AndCorollary4

section Section2Example

/-- **Section 2 Example**, general commutation step (`main.tex:391-393`): if $f, g \in
\mathbb{K}[x, y]$ satisfy $D_f(g) = g$, then $f D_g - g D_f$ commutes with $D_g$. -/
theorem commutator_eigen_jacobianDeriv_eq_zero {K : Type*} [CommRing K]
    (f g : MvPolynomial (Fin 2) K) (hfg : jacobianDeriv f g = g) :
    f • jacobianDeriv g - g • jacobianDeriv f ∈ centralizer (jacobianDeriv g) := by
  rw [mem_centralizer_iff]
  have hsub : ⁅f • jacobianDeriv g - g • jacobianDeriv f, jacobianDeriv g⁆ =
      ⁅f • jacobianDeriv g, jacobianDeriv g⁆ - ⁅g • jacobianDeriv f, jacobianDeriv g⁆ := by
    ext a
    simp [Derivation.commutator_apply]
  rw [hsub]
  have h1 := commutator_smul_smul (jacobianDeriv g) (jacobianDeriv g) f
    (1 : MvPolynomial (Fin 2) K)
  rw [one_smul, Derivation.map_one_eq_zero, mul_zero, zero_smul, zero_sub,
    lie_self, smul_zero, add_zero] at h1
  have h2 := commutator_smul_smul (jacobianDeriv f) (jacobianDeriv g) g
    (1 : MvPolynomial (Fin 2) K)
  rw [one_smul, Derivation.map_one_eq_zero, mul_zero, zero_smul, zero_sub, one_mul,
    commutator_jacobianDeriv, hfg] at h2
  have hDgf : jacobianDeriv g f = -g := by
    have hasym : jacobianDeriv g f = -jacobianDeriv f g := by
      simp only [jacobianDeriv_apply]; ring
    rw [hasym, hfg]
  rw [h1, h2, one_mul, mul_one, hDgf, jacobianDeriv_self, zero_smul, neg_zero, zero_add,
    neg_smul, neg_neg, sub_self]

/-- **Section 2 Example**, linear independence (`main.tex:394`): over an integral domain
$\mathbb{K}$, if $g \ne 0$ and $D_f(g) = g$, then $D_g$ and $f D_g - g D_f$ are linearly
independent over $\mathbb{K}[x, y]$. -/
theorem linearIndependent_eigen_jacobianDeriv {K : Type*} [CommRing K] [IsDomain K]
    {f g : MvPolynomial (Fin 2) K} (hg0 : g ≠ 0) (hfg : jacobianDeriv f g = g) :
    LinearIndependent (MvPolynomial (Fin 2) K)
      ![jacobianDeriv g, f • jacobianDeriv g - g • jacobianDeriv f] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hcg := congrArg (fun D ↦ D g) hc
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, jacobianDeriv_self, mul_zero,
    zero_add, zero_sub, hfg, zero_apply] at hcg
  have hb0 : c 1 = 0 := by
    have hmul : c 1 * (g * g) = 0 := by linear_combination -hcg
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hg0 hg0)
  have ha0 : c 0 = 0 := by
    rw [hb0, zero_smul, add_zero] at hc
    have hcf := congrArg (fun D ↦ D f) hc
    have hDgf : jacobianDeriv g f = -g := by
      have hasym : jacobianDeriv g f = -jacobianDeriv f g := by
        simp only [jacobianDeriv_apply]; ring
      rw [hasym, hfg]
    simp only [smul_apply, smul_eq_mul, hDgf, zero_apply] at hcf
    exact (mul_eq_zero.mp hcf).resolve_right (neg_ne_zero.mpr hg0)
  intro i
  fin_cases i
  · exact ha0
  · exact hb0

/-- First polynomial $f(x, y) = x(x - 1)y$ in the Section 2 example (`main.tex:395`). -/
noncomputable def examplePolyF (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  X 0 * (X 0 - 1) * X 1

/-- Second polynomial $g(x, y) = x^3(x - 1)y^2$ in the Section 2 example (`main.tex:395`). -/
noncomputable def examplePolyG (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  X 0 ^ 3 * (X 0 - 1) * X 1 ^ 2

/-- Verification of $D_f(g) = g$ for $f(x, y) = x(x - 1)y$ and $g(x, y) = x^3(x - 1)y^2$
(`main.tex:396`). -/
theorem jacobianDeriv_examplePolyF_examplePolyG (K : Type*) [CommRing K] :
    jacobianDeriv (examplePolyF K) (examplePolyG K) = examplePolyG K := by
  have hp0f : pderiv 0 (examplePolyF K) = (2 * X 0 - 1) * X 1 := by
    simp only [examplePolyF, pderiv_mul, map_sub, Derivation.map_one_eq_zero, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hp1f : pderiv 1 (examplePolyF K) = X 0 * (X 0 - 1) := by
    simp only [examplePolyF, pderiv_mul, map_sub, Derivation.map_one_eq_zero, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring
  have hp0g : pderiv 0 (examplePolyG K) = (4 * X 0 ^ 3 - 3 * X 0 ^ 2) * X 1 ^ 2 := by
    simp only [examplePolyG, pderiv_mul, map_sub, Derivation.map_one_eq_zero, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hp1g : pderiv 1 (examplePolyG K) = 2 * X 0 ^ 3 * (X 0 - 1) * X 1 := by
    simp only [examplePolyG, pderiv_mul, map_sub, Derivation.map_one_eq_zero, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring
  rw [jacobianDeriv_apply, hp0f, hp1f, hp0g, hp1g]
  simp only [examplePolyG]
  ring

theorem examplePolyG_coeff_four_two (K : Type*) [CommRing K] :
    (examplePolyG K).coeff (Finsupp.single 0 4 + Finsupp.single 1 2) = 1 := by
  have hpoly : examplePolyG K = X 0 ^ 4 * X 1 ^ 2 - X 0 ^ 3 * X 1 ^ 2 := by
    simp only [examplePolyG]; ring
  rw [hpoly]
  change ((X (0 : Fin 2) ^ 4 * X 1 ^ 2 - X 0 ^ 3 * X 1 ^ 2 : AddMonoidAlgebra K (Fin 2 →₀ ℕ)).coeff
      (Finsupp.single 0 4 + Finsupp.single 1 2)) = 1
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  change (X (0 : Fin 2) ^ 4 * X 1 ^ 2 : MvPolynomial (Fin 2) K).coeff
        (Finsupp.single 0 4 + Finsupp.single 1 2) -
      (X (0 : Fin 2) ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) K).coeff
        (Finsupp.single 0 4 + Finsupp.single 1 2) = 1
  simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial, ↓reduceIte]
  have hne : Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 2 ≠
      Finsupp.single (0 : Fin 2) 4 + Finsupp.single 1 2 := by
    intro h
    have h0' := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
    simp at h0'
  simp [hne]

theorem examplePolyG_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    examplePolyG K ≠ 0 := by
  intro h0
  have hc := congrArg (fun q : MvPolynomial (Fin 2) K ↦
    q.coeff (Finsupp.single 0 4 + Finsupp.single 1 2)) h0
  rw [examplePolyG_coeff_four_two K] at hc
  simp at hc

theorem examplePolyG_not_mem_range_C (K : Type*) [CommRing K] [Nontrivial K] :
    examplePolyG K ∉ Set.range (C : K → MvPolynomial (Fin 2) K) := by
  rintro ⟨c, hc⟩
  have hc42 := congrArg (fun q : MvPolynomial (Fin 2) K ↦
    q.coeff (Finsupp.single 0 4 + Finsupp.single 1 2)) hc
  have hcoeff0 : (C c : MvPolynomial (Fin 2) K).coeff
      (Finsupp.single 0 4 + Finsupp.single 1 2) = 0 := by
    rw [coeff_C, ite_eq_right_iff]
    intro h
    have h0' := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
    simp at h0'
  rw [hcoeff0, examplePolyG_coeff_four_two K] at hc42
  exact zero_ne_one hc42

/-- Complete witness for the Section 2 example (`main.tex:390-399`): over any integral domain
$\mathbb{K}$, $C_{W_2(\mathbb{K})}(D_g)$ for $g(x, y) = x^3(x - 1)y^2$ contains the two
$\mathbb{K}[x, y]$-linearly independent commuting derivations $D_g$ and $f D_g - g D_f$. -/
theorem examplePolyG_centralizer_two_independent (K : Type*) [CommRing K] [IsDomain K] :
    jacobianDeriv (examplePolyG K) ∈ centralizer (jacobianDeriv (examplePolyG K)) ∧
      examplePolyF K • jacobianDeriv (examplePolyG K) -
        examplePolyG K • jacobianDeriv (examplePolyF K) ∈
          centralizer (jacobianDeriv (examplePolyG K)) ∧
      LinearIndependent (MvPolynomial (Fin 2) K)
        ![jacobianDeriv (examplePolyG K),
          examplePolyF K • jacobianDeriv (examplePolyG K) -
            examplePolyG K • jacobianDeriv (examplePolyF K)] :=
  ⟨self_mem_centralizer _,
    commutator_eigen_jacobianDeriv_eq_zero _ _ (jacobianDeriv_examplePolyF_examplePolyG K),
    linearIndependent_eigen_jacobianDeriv (examplePolyG_ne_zero K)
      (jacobianDeriv_examplePolyF_examplePolyG K)⟩

/-- Component formula $D_g = -2 y x^3 (x - 1)\,\partial_x + (4 x^3 - 3 x^2) y^2\,\partial_y$
for $g(x, y) = x^3(x - 1)y^2$ (`main.tex:396`). -/
theorem jacobianDeriv_examplePolyG_components (K : Type*) [CommRing K] :
    jacobianDeriv (examplePolyG K) =
      (-(2 * X 1 * (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 3 * (X 0 - 1))) • pderiv 0 +
        ((4 * (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 3 - 3 * X 0 ^ 2) * X 1 ^ 2) •
          pderiv 1 := by
  refine derivation_fin2_ext ?_ ?_
  · simp only [jacobianDeriv_X_zero, examplePolyG, add_apply, smul_apply, smul_eq_mul,
      pderiv_mul, pderiv_pow, map_sub, Derivation.map_one_eq_zero, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring
  · simp only [jacobianDeriv_X_one, examplePolyG, add_apply, smul_apply, smul_eq_mul,
      pderiv_mul, pderiv_pow, map_sub, Derivation.map_one_eq_zero, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring

end Section2Example

end Papers.arxiv_2311_04866
