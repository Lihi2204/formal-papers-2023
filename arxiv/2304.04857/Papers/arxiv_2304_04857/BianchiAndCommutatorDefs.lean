module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.Prop1AndAppendixA

import Mathlib.Tactic

/-!
# Deformed Bianchi Identity and Covariant-Derivative Commutator Definitions

This module defines the general and manifestly gauge-covariant deformed Bianchi identities
(Eq. (2.1) and Eq. (2.4)) and covariant-derivative commutator identities
(Eqs. (2.5) and (2.6)) from Section 2 of V. G. Kupriyanov, M. A. Kurkov,
and P. Vitale, *Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics*
(`arXiv:2304.04857v2`), together with their reductions via Proposition 2.1.

## Main declarations

* `Papers.«arxiv-2304.04857».generalBianchiTerm`,
  `Papers.«arxiv-2304.04857».GeneralDeformedBianchiIdentityOn`, and
  `Papers.«arxiv-2304.04857».GeneralDeformedBianchiIdentity`: The general deformed Bianchi
  identity involving $\mathcal{B}_b{}^{de}(A)$ (Eq. (2.1)).
* `Papers.«arxiv-2304.04857».covariantBianchiTerm`,
  `Papers.«arxiv-2304.04857».CovariantDeformedBianchiIdentityOn`, and
  `Papers.«arxiv-2304.04857».CovariantDeformedBianchiIdentity`: The manifestly gauge-covariant
  deformed Bianchi identity (Eq. (2.4)).
* `Papers.«arxiv-2304.04857».covariantBianchiIdentityOn_of_prop1` and
  `Papers.«arxiv-2304.04857».covariantBianchiIdentity_of_prop1`: Reduction of
  (2.1) to Eq. (2.4) using Proposition 2.1.
* `Papers.«arxiv-2304.04857».covDerivCommutator`,
  `Papers.«arxiv-2304.04857».GeneralCovDerivCommutatorIdentityOn`,
  `Papers.«arxiv-2304.04857».GeneralCovDerivCommutatorIdentity`,
  `Papers.«arxiv-2304.04857».CovDerivCommutatorIdentityOn`, and
  `Papers.«arxiv-2304.04857».CovDerivCommutatorIdentity`: The covariant-derivative commutator
  identities (Eqs. (2.5) and (2.6)).
* `Papers.«arxiv-2304.04857».covDeriv_commutatorOn_of_prop1` and
  `Papers.«arxiv-2304.04857».covDeriv_commutator_of_prop1`: Reduction of (2.5) to
  (2.6) using Proposition 2.1.

## Source correspondence

* Section 2, Eq. (2.1) (line 291): `generalBianchiTerm`,
  `GeneralDeformedBianchiIdentity`, `GeneralDeformedBianchiIdentityOn`
* Section 2, unlabelled covariant Bianchi identity Eq. (2.4) (line 318): `covariantBianchiTerm`,
  `CovariantDeformedBianchiIdentity`, `covariantBianchiIdentity_of_prop1`
* Section 2, Eqs. (2.5)–(2.6) (lines 322–328): `covDerivCommutator`,
  `GeneralCovDerivCommutatorIdentity`, `CovDerivCommutatorIdentity`,
  `covDeriv_commutator_of_prop1`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open scoped BigOperators Matrix

section DeformedBianchiAndCommutatorDefs

variable {d : ℕ}

/-- A single cyclic summand $\mathcal{D}_a \mathcal{F}_{bc} -
\mathcal{F}_{ad}\mathcal{B}_b{}^{de}(A)\mathcal{F}_{ec}$ of the general deformed Bianchi identity
(Eq. (2.1), line 291). -/
noncomputable def generalBianchiTerm (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b c : Fin d) : ℝ :=
  covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b c) x -
    ∑ d' : Fin d, ∑ e : Fin d,
      covFieldStrength sc γ ρ A x a d' *
        bianchiTensorB ρ ρInv (A x) b d' e *
        covFieldStrength sc γ ρ A x e c

lemma generalBianchiTerm_def (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b c : Fin d) :
    generalBianchiTerm sc γ ρ ρInv A x a b c =
      covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b c) x -
        ∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x a d' *
            bianchiTensorB ρ ρInv (A x) b d' e *
            covFieldStrength sc γ ρ A x e c := by
  rw [generalBianchiTerm]

/-- The general deformed Bianchi identity (Eq. (2.1), line 291) restricted to points
$x \in \Omega \subseteq \mathbb{R}^d$. -/
def GeneralDeformedBianchiIdentityOn (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ (a b c : Fin d),
    generalBianchiTerm sc γ ρ ρInv A x a b c +
      generalBianchiTerm sc γ ρ ρInv A x b c a +
      generalBianchiTerm sc γ ρ ρInv A x c a b = 0

lemma generalDeformedBianchiIdentityOn_def (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GeneralDeformedBianchiIdentityOn sc Ω γ ρ ρInv A =
      (∀ x ∈ Ω, ∀ (a b c : Fin d),
        generalBianchiTerm sc γ ρ ρInv A x a b c +
          generalBianchiTerm sc γ ρ ρInv A x b c a +
          generalBianchiTerm sc γ ρ ρInv A x c a b = 0) := by
  rw [GeneralDeformedBianchiIdentityOn]

@[simp]
lemma generalDeformedBianchiIdentityOn_iff (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GeneralDeformedBianchiIdentityOn sc Ω γ ρ ρInv A ↔
      ∀ x ∈ Ω, ∀ (a b c : Fin d),
        generalBianchiTerm sc γ ρ ρInv A x a b c +
          generalBianchiTerm sc γ ρ ρInv A x b c a +
          generalBianchiTerm sc γ ρ ρInv A x c a b = 0 := by
  rw [generalDeformedBianchiIdentityOn_def]

/-- The general deformed Bianchi identity (Eq. (2.1), line 291):
$\mathcal{D}_a \mathcal{F}_{bc} - \mathcal{F}_{ad} \mathcal{B}_b{}^{de}(A) \mathcal{F}_{ec} +
\mathrm{cycl}(abc) = 0$. -/
def GeneralDeformedBianchiIdentity (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ (x : Fin d → ℝ) (a b c : Fin d),
    generalBianchiTerm sc γ ρ ρInv A x a b c +
      generalBianchiTerm sc γ ρ ρInv A x b c a +
      generalBianchiTerm sc γ ρ ρInv A x c a b = 0

lemma generalDeformedBianchiIdentity_def (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GeneralDeformedBianchiIdentity sc γ ρ ρInv A =
      (∀ (x : Fin d → ℝ) (a b c : Fin d),
        generalBianchiTerm sc γ ρ ρInv A x a b c +
          generalBianchiTerm sc γ ρ ρInv A x b c a +
          generalBianchiTerm sc γ ρ ρInv A x c a b = 0) := by
  rw [GeneralDeformedBianchiIdentity]

@[simp]
lemma generalDeformedBianchiIdentity_iff (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GeneralDeformedBianchiIdentity sc γ ρ ρInv A ↔
      ∀ (x : Fin d → ℝ) (a b c : Fin d),
        generalBianchiTerm sc γ ρ ρInv A x a b c +
          generalBianchiTerm sc γ ρ ρInv A x b c a +
          generalBianchiTerm sc γ ρ ρInv A x c a b = 0 := by
  rw [generalDeformedBianchiIdentity_def]

lemma GeneralDeformedBianchiIdentity.on {sc : LieStructureConstants d}
    {γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {A : (Fin d → ℝ) → (Fin d → ℝ)}
    (h : GeneralDeformedBianchiIdentity sc γ ρ ρInv A) (Ω : Set (Fin d → ℝ)) :
    GeneralDeformedBianchiIdentityOn sc Ω γ ρ ρInv A := by
  rw [generalDeformedBianchiIdentityOn_iff]
  rw [generalDeformedBianchiIdentity_iff] at h
  exact fun x _ ↦ h x

lemma generalDeformedBianchiIdentityOn_univ_iff (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GeneralDeformedBianchiIdentityOn sc Set.univ γ ρ ρInv A ↔
      GeneralDeformedBianchiIdentity sc γ ρ ρInv A := by
  rw [generalDeformedBianchiIdentityOn_iff, generalDeformedBianchiIdentity_iff]
  exact ⟨fun h x ↦ h x trivial, fun h x _ ↦ h x⟩

/-- A single cyclic summand $\mathcal{D}_a \mathcal{F}_{bc} -
\mathcal{F}_{ad} f^{de}_b \mathcal{F}_{ec}$ of the manifestly gauge-covariant deformed Bianchi
identity (Eq. (2.4), line 318). -/
noncomputable def covariantBianchiTerm (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b c : Fin d) : ℝ :=
  covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b c) x -
    ∑ d' : Fin d, ∑ e : Fin d,
      covFieldStrength sc γ ρ A x a d' *
        sc.f d' e b *
        covFieldStrength sc γ ρ A x e c

lemma covariantBianchiTerm_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b c : Fin d) :
    covariantBianchiTerm sc γ ρ A x a b c =
      covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y b c) x -
        ∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x a d' *
            sc.f d' e b *
            covFieldStrength sc γ ρ A x e c := by
  rw [covariantBianchiTerm]

/-- The manifestly gauge-covariant deformed Bianchi identity (Eq. (2.4), line 318) restricted to
points $x \in \Omega \subseteq \mathbb{R}^d$. -/
def CovariantDeformedBianchiIdentityOn (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ (a b c : Fin d),
    covariantBianchiTerm sc γ ρ A x a b c +
      covariantBianchiTerm sc γ ρ A x b c a +
      covariantBianchiTerm sc γ ρ A x c a b = 0

lemma covariantDeformedBianchiIdentityOn_def (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    CovariantDeformedBianchiIdentityOn sc Ω γ ρ A =
      (∀ x ∈ Ω, ∀ (a b c : Fin d),
        covariantBianchiTerm sc γ ρ A x a b c +
          covariantBianchiTerm sc γ ρ A x b c a +
          covariantBianchiTerm sc γ ρ A x c a b = 0) := by
  rw [CovariantDeformedBianchiIdentityOn]

@[simp]
lemma covariantDeformedBianchiIdentityOn_iff (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    CovariantDeformedBianchiIdentityOn sc Ω γ ρ A ↔
      ∀ x ∈ Ω, ∀ (a b c : Fin d),
        covariantBianchiTerm sc γ ρ A x a b c +
          covariantBianchiTerm sc γ ρ A x b c a +
          covariantBianchiTerm sc γ ρ A x c a b = 0 := by
  rw [covariantDeformedBianchiIdentityOn_def]

/-- The manifestly gauge-covariant deformed Bianchi identity (Eq. (2.4), line 318):
$\mathcal{D}_a \mathcal{F}_{bc} - \mathcal{F}_{ad} f^{de}_b \mathcal{F}_{ec} +
\mathrm{cycl}(abc) = 0$. -/
def CovariantDeformedBianchiIdentity (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ (x : Fin d → ℝ) (a b c : Fin d),
    covariantBianchiTerm sc γ ρ A x a b c +
      covariantBianchiTerm sc γ ρ A x b c a +
      covariantBianchiTerm sc γ ρ A x c a b = 0

lemma covariantDeformedBianchiIdentity_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    CovariantDeformedBianchiIdentity sc γ ρ A =
      (∀ (x : Fin d → ℝ) (a b c : Fin d),
        covariantBianchiTerm sc γ ρ A x a b c +
          covariantBianchiTerm sc γ ρ A x b c a +
          covariantBianchiTerm sc γ ρ A x c a b = 0) := by
  rw [CovariantDeformedBianchiIdentity]

@[simp]
lemma covariantDeformedBianchiIdentity_iff (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    CovariantDeformedBianchiIdentity sc γ ρ A ↔
      ∀ (x : Fin d → ℝ) (a b c : Fin d),
        covariantBianchiTerm sc γ ρ A x a b c +
          covariantBianchiTerm sc γ ρ A x b c a +
          covariantBianchiTerm sc γ ρ A x c a b = 0 := by
  rw [covariantDeformedBianchiIdentity_def]

lemma CovariantDeformedBianchiIdentity.on {sc : LieStructureConstants d}
    {γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {A : (Fin d → ℝ) → (Fin d → ℝ)}
    (h : CovariantDeformedBianchiIdentity sc γ ρ A) (Ω : Set (Fin d → ℝ)) :
    CovariantDeformedBianchiIdentityOn sc Ω γ ρ A := by
  rw [covariantDeformedBianchiIdentityOn_iff]
  rw [covariantDeformedBianchiIdentity_iff] at h
  exact fun x _ ↦ h x

lemma covariantDeformedBianchiIdentityOn_univ_iff (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    CovariantDeformedBianchiIdentityOn sc Set.univ γ ρ A ↔
      CovariantDeformedBianchiIdentity sc γ ρ A := by
  rw [covariantDeformedBianchiIdentityOn_iff, covariantDeformedBianchiIdentity_iff]
  exact ⟨fun h x ↦ h x trivial, fun h x _ ↦ h x⟩

/-- Combining the deformed Bianchi identity (2.1) on $\Omega$ with Proposition 2.1
($\mathcal{B}_b{}^{de}(A(x)) = f^{de}_b$ for $x \in \Omega$) yields the manifestly
gauge-covariant deformed Bianchi identity (Eq. (2.4)) on $\Omega$. -/
theorem covariantBianchiIdentityOn_of_prop1 (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ))
    (hB : ∀ x ∈ Ω, ∀ b d' e, bianchiTensorB ρ ρInv (A x) b d' e = sc.f d' e b)
    (hBianchi : GeneralDeformedBianchiIdentityOn sc Ω γ ρ ρInv A) :
    CovariantDeformedBianchiIdentityOn sc Ω γ ρ A := by
  rw [covariantDeformedBianchiIdentityOn_iff]
  rw [generalDeformedBianchiIdentityOn_iff] at hBianchi
  intro x hx a b c
  have hterm :
      ∀ p q r : Fin d,
        covariantBianchiTerm sc γ ρ A x p q r =
          generalBianchiTerm sc γ ρ ρInv A x p q r := by
    intro p q r
    rw [covariantBianchiTerm_def, generalBianchiTerm_def]
    simp_rw [hB x hx]
  rw [hterm a b c, hterm b c a, hterm c a b]
  exact hBianchi x hx a b c

/-- Combining the deformed Bianchi identity (2.1) with Proposition 2.1
($\mathcal{B}_b{}^{de}(A) = f^{de}_b$) yields the manifestly gauge-covariant deformed Bianchi
identity (Eq. (2.4), line 318). -/
theorem covariantBianchiIdentity_of_prop1 (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ))
    (hB : ∀ A' b d' e, bianchiTensorB ρ ρInv A' b d' e = sc.f d' e b)
    (hBianchi : GeneralDeformedBianchiIdentity sc γ ρ ρInv A) :
    CovariantDeformedBianchiIdentity sc γ ρ A := by
  rw [← covariantDeformedBianchiIdentityOn_univ_iff]
  exact covariantBianchiIdentityOn_of_prop1 sc Set.univ γ ρ ρInv A
    (fun x _ b d' e ↦ hB (A x) b d' e) (hBianchi.on Set.univ)

/-- The commutator $[\mathcal{D}_a, \mathcal{D}_b]\psi(x) =
\mathcal{D}_a(\mathcal{D}_b \psi)(x) - \mathcal{D}_b(\mathcal{D}_a \psi)(x)$ of two gauge-covariant
derivatives. -/
noncomputable def covDerivCommutator (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a b : Fin d)
    (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  covDeriv sc γ ρ A a (covDeriv sc γ ρ A b ψ) x -
    covDeriv sc γ ρ A b (covDeriv sc γ ρ A a ψ) x

lemma covDerivCommutator_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (a b : Fin d)
    (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    covDerivCommutator sc γ ρ A a b ψ x =
      covDeriv sc γ ρ A a (covDeriv sc γ ρ A b ψ) x -
        covDeriv sc γ ρ A b (covDeriv sc γ ρ A a ψ) x := by
  rw [covDerivCommutator]

/-- The general commutator identity for gauge-covariant derivatives involving
$\mathcal{B}_b{}^{de}(A)$ (Eq. (2.5), lines 322–323), restricted to $x \in \Omega$. -/
def GeneralCovDerivCommutatorIdentityOn (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ (a b : Fin d),
    covDerivCommutator sc γ ρ A a b ψ x =
      liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x a d' *
            bianchiTensorB ρ ρInv (A x) b d' e *
            covDeriv sc γ ρ A e ψ x) -
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x b d' *
            bianchiTensorB ρ ρInv (A x) a d' e *
            covDeriv sc γ ρ A e ψ x)

lemma generalCovDerivCommutatorIdentityOn_def (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    GeneralCovDerivCommutatorIdentityOn sc Ω γ ρ ρInv A ψ =
      (∀ x ∈ Ω, ∀ (a b : Fin d),
        covDerivCommutator sc γ ρ A a b ψ x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' *
                bianchiTensorB ρ ρInv (A x) b d' e *
                covDeriv sc γ ρ A e ψ x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' *
                bianchiTensorB ρ ρInv (A x) a d' e *
                covDeriv sc γ ρ A e ψ x)) := by
  rw [GeneralCovDerivCommutatorIdentityOn]

@[simp]
lemma generalCovDerivCommutatorIdentityOn_iff (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    GeneralCovDerivCommutatorIdentityOn sc Ω γ ρ ρInv A ψ ↔
      ∀ x ∈ Ω, ∀ (a b : Fin d),
        covDerivCommutator sc γ ρ A a b ψ x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' *
                bianchiTensorB ρ ρInv (A x) b d' e *
                covDeriv sc γ ρ A e ψ x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' *
                bianchiTensorB ρ ρInv (A x) a d' e *
                covDeriv sc γ ρ A e ψ x) := by
  rw [generalCovDerivCommutatorIdentityOn_def]

/-- The general commutator identity for gauge-covariant derivatives involving
$\mathcal{B}_b{}^{de}(A)$ (Eq. (2.5), lines 322–323):
$[\mathcal{D}_a, \mathcal{D}_b]\psi = \{\mathcal{F}_{ab}, \psi\} +
\mathcal{F}_{ad}\mathcal{B}_b{}^{de}(A)\mathcal{D}_e \psi -
\mathcal{F}_{bd}\mathcal{B}_a{}^{de}(A)\mathcal{D}_e \psi$. -/
def GeneralCovDerivCommutatorIdentity (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (a b : Fin d),
    covDerivCommutator sc γ ρ A a b ψ x =
      liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x a d' *
            bianchiTensorB ρ ρInv (A x) b d' e *
            covDeriv sc γ ρ A e ψ x) -
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x b d' *
            bianchiTensorB ρ ρInv (A x) a d' e *
            covDeriv sc γ ρ A e ψ x)

lemma generalCovDerivCommutatorIdentity_def (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    GeneralCovDerivCommutatorIdentity sc γ ρ ρInv A ψ =
      (∀ (x : Fin d → ℝ) (a b : Fin d),
        covDerivCommutator sc γ ρ A a b ψ x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' *
                bianchiTensorB ρ ρInv (A x) b d' e *
                covDeriv sc γ ρ A e ψ x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' *
                bianchiTensorB ρ ρInv (A x) a d' e *
                covDeriv sc γ ρ A e ψ x)) := by
  rw [GeneralCovDerivCommutatorIdentity]

@[simp]
lemma generalCovDerivCommutatorIdentity_iff (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    GeneralCovDerivCommutatorIdentity sc γ ρ ρInv A ψ ↔
      ∀ (x : Fin d → ℝ) (a b : Fin d),
        covDerivCommutator sc γ ρ A a b ψ x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' *
                bianchiTensorB ρ ρInv (A x) b d' e *
                covDeriv sc γ ρ A e ψ x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' *
                bianchiTensorB ρ ρInv (A x) a d' e *
                covDeriv sc γ ρ A e ψ x) := by
  rw [generalCovDerivCommutatorIdentity_def]

lemma GeneralCovDerivCommutatorIdentity.on {sc : LieStructureConstants d}
    {γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {A : (Fin d → ℝ) → (Fin d → ℝ)} {ψ : (Fin d → ℝ) → ℝ}
    (h : GeneralCovDerivCommutatorIdentity sc γ ρ ρInv A ψ) (Ω : Set (Fin d → ℝ)) :
    GeneralCovDerivCommutatorIdentityOn sc Ω γ ρ ρInv A ψ := by
  rw [generalCovDerivCommutatorIdentityOn_iff]
  rw [generalCovDerivCommutatorIdentity_iff] at h
  exact fun x _ ↦ h x

lemma generalCovDerivCommutatorIdentityOn_univ_iff (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    GeneralCovDerivCommutatorIdentityOn sc Set.univ γ ρ ρInv A ψ ↔
      GeneralCovDerivCommutatorIdentity sc γ ρ ρInv A ψ := by
  rw [generalCovDerivCommutatorIdentityOn_iff, generalCovDerivCommutatorIdentity_iff]
  exact ⟨fun h x ↦ h x trivial, fun h x _ ↦ h x⟩

/-- The manifestly gauge-covariant commutator identity for gauge-covariant derivatives
(Eq. (2.6), lines 327–328), restricted to $x \in \Omega$. -/
def CovDerivCommutatorIdentityOn (sc : LieStructureConstants d) (Ω : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ (a b : Fin d),
    covDerivCommutator sc γ ρ A a b ψ x =
      liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x a d' *
            sc.f d' e b *
            covDeriv sc γ ρ A e ψ x) -
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x b d' *
            sc.f d' e a *
            covDeriv sc γ ρ A e ψ x)

lemma covDerivCommutatorIdentityOn_def (sc : LieStructureConstants d) (Ω : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    CovDerivCommutatorIdentityOn sc Ω γ ρ A ψ =
      (∀ x ∈ Ω, ∀ (a b : Fin d),
        covDerivCommutator sc γ ρ A a b ψ x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' *
                sc.f d' e b *
                covDeriv sc γ ρ A e ψ x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' *
                sc.f d' e a *
                covDeriv sc γ ρ A e ψ x)) := by
  rw [CovDerivCommutatorIdentityOn]

@[simp]
lemma covDerivCommutatorIdentityOn_iff (sc : LieStructureConstants d) (Ω : Set (Fin d → ℝ))
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    CovDerivCommutatorIdentityOn sc Ω γ ρ A ψ ↔
      ∀ x ∈ Ω, ∀ (a b : Fin d),
        covDerivCommutator sc γ ρ A a b ψ x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' *
                sc.f d' e b *
                covDeriv sc γ ρ A e ψ x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' *
                sc.f d' e a *
                covDeriv sc γ ρ A e ψ x) := by
  rw [covDerivCommutatorIdentityOn_def]

/-- The manifestly gauge-covariant commutator identity for gauge-covariant derivatives
(Eq. (2.6), lines 327–328):
$[\mathcal{D}_a, \mathcal{D}_b]\psi = \{\mathcal{F}_{ab}, \psi\} +
\mathcal{F}_{ad} f^{de}_b \mathcal{D}_e \psi -
\mathcal{F}_{bd} f^{de}_a \mathcal{D}_e \psi$. -/
def CovDerivCommutatorIdentity (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (a b : Fin d),
    covDerivCommutator sc γ ρ A a b ψ x =
      liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x a d' *
            sc.f d' e b *
            covDeriv sc γ ρ A e ψ x) -
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x b d' *
            sc.f d' e a *
            covDeriv sc γ ρ A e ψ x)

lemma covDerivCommutatorIdentity_def (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    CovDerivCommutatorIdentity sc γ ρ A ψ =
      (∀ (x : Fin d → ℝ) (a b : Fin d),
        covDerivCommutator sc γ ρ A a b ψ x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' *
                sc.f d' e b *
                covDeriv sc γ ρ A e ψ x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' *
                sc.f d' e a *
                covDeriv sc γ ρ A e ψ x)) := by
  rw [CovDerivCommutatorIdentity]

@[simp]
lemma covDerivCommutatorIdentity_iff (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    CovDerivCommutatorIdentity sc γ ρ A ψ ↔
      ∀ (x : Fin d → ℝ) (a b : Fin d),
        covDerivCommutator sc γ ρ A a b ψ x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' *
                sc.f d' e b *
                covDeriv sc γ ρ A e ψ x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' *
                sc.f d' e a *
                covDeriv sc γ ρ A e ψ x) := by
  rw [covDerivCommutatorIdentity_def]

lemma CovDerivCommutatorIdentity.on {sc : LieStructureConstants d}
    {γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {A : (Fin d → ℝ) → (Fin d → ℝ)} {ψ : (Fin d → ℝ) → ℝ}
    (h : CovDerivCommutatorIdentity sc γ ρ A ψ) (Ω : Set (Fin d → ℝ)) :
    CovDerivCommutatorIdentityOn sc Ω γ ρ A ψ := by
  rw [covDerivCommutatorIdentityOn_iff]
  rw [covDerivCommutatorIdentity_iff] at h
  exact fun x _ ↦ h x

lemma covDerivCommutatorIdentityOn_univ_iff (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) :
    CovDerivCommutatorIdentityOn sc Set.univ γ ρ A ψ ↔
      CovDerivCommutatorIdentity sc γ ρ A ψ := by
  rw [covDerivCommutatorIdentityOn_iff, covDerivCommutatorIdentity_iff]
  exact ⟨fun h x ↦ h x trivial, fun h x _ ↦ h x⟩

/-- Combining Eq. (2.5) on $\Omega$ with Proposition 2.1 ($\mathcal{B}_b{}^{de}(A(x)) =
f^{de}_b$ for $x \in \Omega$) yields Eq. (2.6) on $\Omega$. -/
theorem covDeriv_commutatorOn_of_prop1 (sc : LieStructureConstants d) (Ω : Set (Fin d → ℝ))
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ)
    (hB : ∀ x ∈ Ω, ∀ b d' e, bianchiTensorB ρ ρInv (A x) b d' e = sc.f d' e b)
    (hComm : GeneralCovDerivCommutatorIdentityOn sc Ω γ ρ ρInv A ψ) :
    CovDerivCommutatorIdentityOn sc Ω γ ρ A ψ := by
  rw [covDerivCommutatorIdentityOn_iff]
  rw [generalCovDerivCommutatorIdentityOn_iff] at hComm
  intro x hx a b
  rw [hComm x hx a b]
  simp_rw [hB x hx]

/-- Combining Eq. (2.5) with Proposition 2.1 ($\mathcal{B}_b{}^{de}(A) = f^{de}_b$) yields
the simplified commutator identity (2.6) (lines 320–329). -/
theorem covDeriv_commutator_of_prop1 (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ)
    (hB : ∀ A' b d' e, bianchiTensorB ρ ρInv A' b d' e = sc.f d' e b)
    (hComm : GeneralCovDerivCommutatorIdentity sc γ ρ ρInv A ψ) :
    CovDerivCommutatorIdentity sc γ ρ A ψ := by
  rw [← covDerivCommutatorIdentityOn_univ_iff]
  exact covDeriv_commutatorOn_of_prop1 sc Set.univ γ ρ ρInv A ψ
    (fun x _ b d' e ↦ hB (A x) b d' e) (hComm.on Set.univ)

end DeformedBianchiAndCommutatorDefs

end Papers.arxiv_2304_04857
