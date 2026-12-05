module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import Mathlib.Tactic

/-!
# Phase Space $P = Q \times Q^*$, Canonical Symplectic Form, and Poisson Lie Algebra $C(P)$

This module formalizes the phase-space and Poisson-algebraic foundations of Section 2 of
J. W. Burby, *Variable-moment fluid closures with Hamiltonian structure* (`arXiv:2308.02733v1`),
covering the configuration space $Q = \mathbb{R}^N$, momentum phase space $P = Q \times Q^*$,
canonical $1$-form $\vartheta = \langle p, dq \rangle$, canonical symplectic $2$-form
$\omega = -d\vartheta$ (`TauCeti.SymplecticForm`), directional derivative identity, canonical
Poisson bracket $\{f, g\}$, smooth configuration functions $C(Q)$ (`ContMDiffMap`), the Poisson
`LieAlgebra ℝ` $C(P)$ (`PhaseSpaceFunc`), and its Lie subalgebras $C_{\mathfrak{b}}(P)$ and
$C_{\mathfrak{s}}(P)$. All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».ConfigSpace`, `Papers.«arxiv-2308.02733».PhaseSpace`,
  `Papers.«arxiv-2308.02733».pairing`, `Papers.«arxiv-2308.02733».zeroSection`:
  $N$-dimensional configuration space $Q = \mathbb{R}^N$, phase space $P = Q \times Q^*$,
  duality pairing $\langle p, q \rangle$, and zero section $Z = \{p = 0\}$.
* `Papers.«arxiv-2308.02733».canonicalOneForm`,
  `Papers.«arxiv-2308.02733».canonicalSymplecticForm`,
  `Papers.«arxiv-2308.02733».canonicalTauCetiSymplecticForm`,
  `Papers.«arxiv-2308.02733».canonicalPoissonBracket`: canonical $1$-form $\vartheta$,
  symplectic $2$-form $\omega = -d\vartheta$ bundled as a `TauCeti.SymplecticForm`, and canonical
  Poisson bracket $\{f, g\}$.
* `Papers.«arxiv-2308.02733».ConfigSpaceFunc`, `Papers.«arxiv-2308.02733».PhaseSpaceFunc`,
  `Papers.«arxiv-2308.02733».fiberPhaseSubalgebra`,
  `Papers.«arxiv-2308.02733».isostaticPhaseSubalgebra`: smooth configuration functions $C(Q)$,
  the Poisson `LieAlgebra ℝ` $C(P)$, the abelian fiber-translation subalgebra
  $C_{\mathfrak{b}}(P) = \{h \mid \delta h/\delta p = 0\}$, and the isostatic subalgebra
  $C_{\mathfrak{s}}(P) = \{h \mid h(Z) = 0\}$.

## Source correspondence

* Section 2 (`\label{sec:lie}`, lines 123–131, 235–243): canonical $1$-form $\vartheta$,
  canonical symplectic $2$-form $\omega = -d\vartheta$, directional derivative formula, canonical
  Poisson bracket $\{f, g\}$, and Lie subalgebras $C_{\mathfrak{b}}(P)$ and $C_{\mathfrak{s}}(P)$.

## Formalization notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2308_02733

open Finset Function
open scoped ContDiff Manifold

/-! ### Configuration Space, Phase Space, Canonical Forms, and Partial Derivatives -/

/-- Configuration space $Q = \mathbb{R}^N$ for an $N$-degree-of-freedom Hamiltonian system. -/
abbrev ConfigSpace (N : ℕ) := Fin N → ℝ

/-- Momentum phase space $P = Q \times Q^* \cong \mathbb{R}^N \times \mathbb{R}^N$. -/
abbrev PhaseSpace (N : ℕ) := (Fin N → ℝ) × (Fin N → ℝ)

/-- Canonical duality pairing $\langle p, q \rangle = \sum_{i=1}^N p_i q_i$ on $\mathbb{R}^N$. -/
def pairing {N : ℕ} (p q : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, p i * q i

theorem pairing_comm {N : ℕ} (p q : Fin N → ℝ) : pairing p q = pairing q p := by
  simp only [pairing, mul_comm]

@[simp] theorem pairing_zero_left {N : ℕ} (q : Fin N → ℝ) : pairing 0 q = 0 := by simp [pairing]

@[simp] theorem pairing_zero_right {N : ℕ} (p : Fin N → ℝ) : pairing p 0 = 0 := by simp [pairing]

@[simp] theorem pairing_add_left {N : ℕ} (p₁ p₂ q : Fin N → ℝ) :
    pairing (p₁ + p₂) q = pairing p₁ q + pairing p₂ q := by
  simp [pairing, add_mul, sum_add_distrib]

@[simp] theorem pairing_add_right {N : ℕ} (p q₁ q₂ : Fin N → ℝ) :
    pairing p (q₁ + q₂) = pairing p q₁ + pairing p q₂ := by
  simp [pairing, mul_add, sum_add_distrib]

@[simp] theorem pairing_neg_left {N : ℕ} (p q : Fin N → ℝ) :
    pairing (-p) q = -pairing p q := by simp [pairing, sum_neg_distrib]

@[simp] theorem pairing_neg_right {N : ℕ} (p q : Fin N → ℝ) :
    pairing p (-q) = -pairing p q := by simp [pairing, sum_neg_distrib]

@[simp] theorem pairing_sub_left {N : ℕ} (p₁ p₂ q : Fin N → ℝ) :
    pairing (p₁ - p₂) q = pairing p₁ q - pairing p₂ q := by
  simp [pairing, sub_mul, sum_sub_distrib]

@[simp] theorem pairing_sub_right {N : ℕ} (p q₁ q₂ : Fin N → ℝ) :
    pairing p (q₁ - q₂) = pairing p q₁ - pairing p q₂ := by
  simp [pairing, mul_sub, sum_sub_distrib]

@[simp] theorem pairing_smul_left {N : ℕ} (c : ℝ) (p q : Fin N → ℝ) :
    pairing (c • p) q = c * pairing p q := by simp [pairing, mul_assoc, mul_sum]

@[simp] theorem pairing_smul_right {N : ℕ} (c : ℝ) (p q : Fin N → ℝ) :
    pairing p (c • q) = c * pairing p q := by simp [pairing, mul_left_comm, mul_sum]

@[simp] theorem pairing_single_left {N : ℕ} (i : Fin N) (c : ℝ) (q : Fin N → ℝ) :
    pairing (Pi.single i c) q = c * q i := by simp [pairing, Pi.single_apply]

@[simp] theorem pairing_single_right {N : ℕ} (p : Fin N → ℝ) (i : Fin N) (c : ℝ) :
    pairing p (Pi.single i c) = p i * c := by simp [pairing, Pi.single_apply]

/-- Non-degeneracy of the canonical pairing on $\mathbb{R}^N$. -/
theorem ext_of_pairing_eq {N : ℕ} {p₁ p₂ : Fin N → ℝ}
    (h : ∀ q : Fin N → ℝ, pairing p₁ q = pairing p₂ q) : p₁ = p₂ := by
  ext i
  simpa only [pairing_single_right, mul_one] using h (Pi.single i 1)

/-- The cotangent bundle projection $\pi : P \to Q$ sending $(q, p) \mapsto q$. -/
def cotangentProj {N : ℕ} (z : PhaseSpace N) : ConfigSpace N := z.1

@[simp] theorem cotangentProj_apply {N : ℕ} (z : PhaseSpace N) : cotangentProj z = z.1 := rfl

/-- The zero-section embedding $\iota_Q : Q \to P$ sending $q \mapsto (q, 0)$. -/
def zeroSectionEmbed {N : ℕ} (q : ConfigSpace N) : PhaseSpace N := (q, 0)

@[simp] theorem zeroSectionEmbed_apply {N : ℕ} (q : ConfigSpace N) :
    zeroSectionEmbed q = (q, 0) := rfl

/-- The zero section $Z = \{(q, p) \in P \mid p = 0\}$ in phase space. -/
def zeroSection (N : ℕ) : Set (PhaseSpace N) := {z | z.2 = 0}

@[simp] theorem mem_zeroSection_iff {N : ℕ} (z : PhaseSpace N) :
    z ∈ zeroSection N ↔ z.2 = 0 := Iff.rfl

/-- The canonical $1$-form $\vartheta_{(q,p)}(\delta q, \delta p) = \langle p, \delta q \rangle$
on phase space $P$. -/
def canonicalOneForm {N : ℕ} (z δz : PhaseSpace N) : ℝ :=
  pairing z.2 δz.1

@[simp] theorem canonicalOneForm_apply {N : ℕ} (z δz : PhaseSpace N) :
    canonicalOneForm z δz = pairing z.2 δz.1 := rfl

theorem canonicalOneForm_zeroSectionEmbed {N : ℕ} (q : ConfigSpace N) (δz : PhaseSpace N) :
    canonicalOneForm (zeroSectionEmbed q) δz = 0 := by
  simp [canonicalOneForm, zeroSectionEmbed]

/-- The canonical symplectic $2$-form $\omega = -d\vartheta$ on phase space $P$, given by
$\omega((\delta q_1, \delta p_1), (\delta q_2, \delta p_2)) =
\langle \delta p_2, \delta q_1 \rangle - \langle \delta p_1, \delta q_2 \rangle$. -/
def canonicalSymplecticForm {N : ℕ} (δz₁ δz₂ : PhaseSpace N) : ℝ :=
  pairing δz₂.2 δz₁.1 - pairing δz₁.2 δz₂.1

@[simp] theorem canonicalSymplecticForm_apply {N : ℕ} (δz₁ δz₂ : PhaseSpace N) :
    canonicalSymplecticForm δz₁ δz₂ = pairing δz₂.2 δz₁.1 - pairing δz₁.2 δz₂.1 := rfl

theorem canonicalSymplecticForm_skew {N : ℕ} (δz₁ δz₂ : PhaseSpace N) :
    canonicalSymplecticForm δz₁ δz₂ = -canonicalSymplecticForm δz₂ δz₁ := by
  simp [canonicalSymplecticForm]

/-- Exterior-derivative relation $\omega = -d\vartheta$ on constant tangent vectors
$\delta z_1, \delta z_2 \in P$:
$-(d(\vartheta(\delta z_2))(\delta z_1) - d(\vartheta(\delta z_1))(\delta z_2)) =
\omega(\delta z_1, \delta z_2)$. -/
theorem canonicalSymplecticForm_eq_neg_extDeriv_oneForm {N : ℕ}
    (z δz₁ δz₂ : PhaseSpace N) :
    -(fderiv ℝ (fun w ↦ canonicalOneForm w δz₂) z δz₁ -
        fderiv ℝ (fun w ↦ canonicalOneForm w δz₁) z δz₂) =
      canonicalSymplecticForm δz₁ δz₂ := by
  have hlin (δa δb : PhaseSpace N) :
      fderiv ℝ (fun w : PhaseSpace N ↦ canonicalOneForm w δa) z δb =
        pairing δb.2 δa.1 := by
    let L : PhaseSpace N →L[ℝ] ℝ :=
      ∑ i : Fin N, δa.1 i • (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (ConfigSpace N) (ConfigSpace N))
    have hfun : (fun w : PhaseSpace N ↦ canonicalOneForm w δa) = L := by
      funext w
      simp [L, canonicalOneForm, pairing, sum_apply, mul_comm]
    rw [hfun, L.fderiv]
    simp [L, pairing, sum_apply, mul_comm]
  rw [hlin δz₂ δz₁, hlin δz₁ δz₂, canonicalSymplecticForm_apply]
  ring

/-- Non-degeneracy of the phase-space pairing decomposition. -/
theorem eq_of_pairing_phase_eq {N : ℕ} {p₁ q₁ p₂ q₂ : Fin N → ℝ}
    (h : ∀ δz : PhaseSpace N,
      pairing p₁ δz.1 + pairing δz.2 q₁ = pairing p₂ δz.1 + pairing δz.2 q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  refine ⟨ext_of_pairing_eq fun δq ↦ ?_, ext_of_pairing_eq fun δp ↦ ?_⟩
  · simpa using h (δq, 0)
  · have h0 := h (0, δp)
    simpa [pairing_comm] using h0

/-- Non-degeneracy of the canonical symplectic form $\omega$ on $P$. -/
theorem eq_of_symplectic_eq {N : ℕ} {u v : PhaseSpace N}
    (h : ∀ δz : PhaseSpace N, canonicalSymplecticForm u δz = canonicalSymplecticForm v δz) :
    u = v := by
  have hpair : ∀ δz : PhaseSpace N,
      pairing (-u.2) δz.1 + pairing δz.2 u.1 = pairing (-v.2) δz.1 + pairing δz.2 v.1 := by
    intro δz
    have hδ := h δz
    simp only [canonicalSymplecticForm_apply, pairing_neg_left] at hδ ⊢
    linarith
  obtain ⟨h2, h1⟩ := eq_of_pairing_phase_eq hpair
  exact Prod.ext h1 (neg_injective h2)

/-- The canonical symplectic bilinear form on $P = Q \times Q^*$. -/
def canonicalSymplecticBilin (N : ℕ) : LinearMap.BilinForm ℝ (PhaseSpace N) :=
  LinearMap.mk₂ ℝ canonicalSymplecticForm
    (fun u₁ u₂ v ↦ by simp [canonicalSymplecticForm]; ring)
    (fun c u v ↦ by simp [canonicalSymplecticForm]; ring)
    (fun u v₁ v₂ ↦ by simp [canonicalSymplecticForm]; ring)
    (fun c u v ↦ by simp [canonicalSymplecticForm]; ring)

theorem canonicalSymplecticBilin_isAlt (N : ℕ) :
    (canonicalSymplecticBilin N).IsAlt := by
  intro u
  simp [canonicalSymplecticBilin, canonicalSymplecticForm]

/-- The canonical symplectic form on $P = Q \times Q^*$ bundled as an upstream
`TauCeti.SymplecticForm (PhaseSpace N)`. -/
def canonicalTauCetiSymplecticForm (N : ℕ) : TauCeti.SymplecticForm (PhaseSpace N) where
  toBilinForm := canonicalSymplecticBilin N
  isAlt := canonicalSymplecticBilin_isAlt N
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (B := canonicalSymplecticBilin N)
      (canonicalSymplecticBilin_isAlt N)).nondegenerate_iff_separatingLeft.mpr ?_
    intro u hu
    refine eq_of_symplectic_eq fun δz ↦ ?_
    simpa [canonicalSymplecticBilin, canonicalSymplecticForm] using hu δz

@[simp] theorem canonicalTauCetiSymplecticForm_apply {N : ℕ} (δz₁ δz₂ : PhaseSpace N) :
    canonicalTauCetiSymplecticForm N δz₁ δz₂ = canonicalSymplecticForm δz₁ δz₂ := by
  rfl

/-- Coordinate gradient $\delta\psi/\delta q$ of a configuration-space function
$\psi : Q \to \mathbb{R}$. -/
noncomputable def configGrad {N : ℕ} (ψ : ConfigSpace N → ℝ) (q : ConfigSpace N) :
    Fin N → ℝ :=
  fun i ↦ fderiv ℝ ψ q (Pi.single i 1)

/-- Configuration partial derivative $\delta h/\delta q$ of a phase-space function
$h : P \to \mathbb{R}$. -/
noncomputable def partialQ {N : ℕ} (h : PhaseSpace N → ℝ) (z : PhaseSpace N) : Fin N → ℝ :=
  fun i ↦ fderiv ℝ h z (Pi.single i 1, 0)

/-- Momentum partial derivative $\delta h/\delta p$ of a phase-space function
$h : P \to \mathbb{R}$. -/
noncomputable def partialP {N : ℕ} (h : PhaseSpace N → ℝ) (z : PhaseSpace N) : Fin N → ℝ :=
  fun i ↦ fderiv ℝ h z (0, Pi.single i 1)

private theorem vec_eq_sum_single {N : ℕ} (v : Fin N → ℝ) :
    v = ∑ i : Fin N, v i • Pi.single i (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

private theorem phase_vec_eq_sum_single {N : ℕ} (δz : PhaseSpace N) :
    δz = (∑ i : Fin N, δz.1 i • (Pi.single i (1 : ℝ), (0 : Fin N → ℝ))) +
      (∑ i : Fin N, δz.2 i • ((0 : Fin N → ℝ), Pi.single i (1 : ℝ))) := by
  ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Decomposition of the Fréchet derivative on configuration space into the canonical pairing
with `configGrad`. -/
theorem fderiv_config_eq_pairing {N : ℕ} (ψ : ConfigSpace N → ℝ) (q δq : ConfigSpace N) :
    fderiv ℝ ψ q δq = pairing (configGrad ψ q) δq := by
  conv_lhs => rw [vec_eq_sum_single δq]
  rw [map_sum]
  simp [configGrad, pairing, mul_comm]

/-- Decomposition of the Fréchet derivative on phase space into the canonical pairing with
`partialQ` and `partialP`. -/
theorem fderiv_phase_eq_pairing {N : ℕ} (h : PhaseSpace N → ℝ) (z δz : PhaseSpace N) :
    fderiv ℝ h z δz = pairing (partialQ h z) δz.1 + pairing δz.2 (partialP h z) := by
  conv_lhs => rw [phase_vec_eq_sum_single δz]
  rw [map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, partialQ, partialP, pairing]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Directional derivative formula on phase space (line 125):
$\frac{d}{d\epsilon}\big|_0 h(q + \epsilon\,\delta q, p + \epsilon\,\delta p) =
\langle \delta h/\delta q, \delta q \rangle + \langle \delta p, \delta h/\delta p \rangle$. -/
theorem directional_deriv_phase_eq_pairing {N : ℕ} (h : PhaseSpace N → ℝ) (z δz : PhaseSpace N)
    (hd : DifferentiableAt ℝ h z) :
    deriv (fun ε : ℝ ↦ h (z + ε • δz)) 0 =
      pairing (partialQ h z) δz.1 + pairing δz.2 (partialP h z) := by
  have hline : HasDerivAt (fun ε : ℝ ↦ z + ε • δz) δz 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const δz |>.const_add z
  have hcomp : HasDerivAt (fun ε : ℝ ↦ h (z + ε • δz)) (fderiv ℝ h z δz) 0 := by
    have hd' : HasFDerivAt h (fderiv ℝ h z) (z + (0 : ℝ) • δz) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt 0 hline
  rw [hcomp.deriv, fderiv_phase_eq_pairing]

/-- Canonical Poisson bracket (line 129)
$\{f, g\} = \langle \delta f/\delta q, \delta g/\delta p \rangle -
\langle \delta g/\delta q, \delta f/\delta p \rangle$ on phase-space functions. -/
noncomputable def canonicalPoissonBracket {N : ℕ} (f g : PhaseSpace N → ℝ)
    (z : PhaseSpace N) : ℝ :=
  pairing (partialQ f z) (partialP g z) - pairing (partialQ g z) (partialP f z)

@[simp] theorem canonicalPoissonBracket_apply {N : ℕ} (f g : PhaseSpace N → ℝ)
    (z : PhaseSpace N) :
    canonicalPoissonBracket f g z =
      pairing (partialQ f z) (partialP g z) - pairing (partialQ g z) (partialP f z) := rfl

theorem canonicalPoissonBracket_skew {N : ℕ} (f g : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    canonicalPoissonBracket f g z = -canonicalPoissonBracket g f z := by
  simp [canonicalPoissonBracket]

theorem canonicalPoissonBracket_self {N : ℕ} (f : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    canonicalPoissonBracket f f z = 0 := by
  simp [canonicalPoissonBracket]

/-- Compatibility with `TauCeti.SymplecticForm.hamiltonianVectorField`: the Hamiltonian vector
field of $h$ with respect to `canonicalTauCetiSymplecticForm N` is
$(\delta h/\delta p, -\delta h/\delta q)$. -/
theorem canonicalTauCetiSymplecticForm_hamiltonianVectorField {N : ℕ}
    (h : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    (canonicalTauCetiSymplecticForm N).hamiltonianVectorField h z =
      (partialP h z, -partialQ h z) := by
  symm
  rw [(canonicalTauCetiSymplecticForm N).eq_hamiltonianVectorField_iff]
  intro δz
  simp only [canonicalTauCetiSymplecticForm_apply, canonicalSymplecticForm_apply,
    fderiv_phase_eq_pairing, pairing_neg_left]
  ring

/-- Compatibility with `TauCeti.SymplecticForm.poissonBracket`: the symplectic Poisson bracket of
`canonicalTauCetiSymplecticForm N` coincides identically with `canonicalPoissonBracket`. -/
theorem canonicalTauCetiSymplecticForm_poissonBracket {N : ℕ}
    (f g : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    (canonicalTauCetiSymplecticForm N).poissonBracket f g z =
      canonicalPoissonBracket f g z := by
  rw [(canonicalTauCetiSymplecticForm N).poissonBracket_eq_fderiv,
    canonicalTauCetiSymplecticForm_hamiltonianVectorField,
    fderiv_phase_eq_pairing]
  simp only [pairing_neg_left, canonicalPoissonBracket_apply]
  ring

/-! ### Smooth Function Spaces $C(Q)$ and $C(P)$ and the Poisson Lie Algebra -/

theorem contDiff_fderiv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f) x w = _
  rw [fderiv_comp x (ContinuousLinearMap.differentiableAt _) hd,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

theorem fderiv_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v := by
  rw [fderiv_fderiv_apply hf x v w, fderiv_fderiv_apply hf x w v]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

/-- The space $C(Q)$ of $C^\infty$ smooth real-valued functions on configuration space
$Q = \mathbb{R}^N$, represented by Mathlib's canonical `ContMDiffMap`. -/
abbrev ConfigSpaceFunc (N : ℕ) := C^∞⟮𝓘(ℝ, ConfigSpace N), ConfigSpace N; 𝓘(ℝ, ℝ), ℝ⟯

/-- Construct an element of $C(Q)$ from a $C^\infty$ function on $Q = \mathbb{R}^N$. -/
def ConfigSpaceFunc.ofContDiff {N : ℕ} (f : ConfigSpace N → ℝ) (hf : ContDiff ℝ ∞ f) :
    ConfigSpaceFunc N :=
  ⟨f, contMDiff_iff_contDiff.mpr hf⟩

@[simp] theorem ConfigSpaceFunc.ofContDiff_apply {N : ℕ} (f : ConfigSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) (q : ConfigSpace N) :
    ConfigSpaceFunc.ofContDiff f hf q = f q := rfl

theorem ConfigSpaceFunc.smooth {N : ℕ} (ψ : ConfigSpaceFunc N) :
    ContDiff ℝ ∞ ψ :=
  contMDiff_iff_contDiff.mp ψ.contMDiff

theorem ConfigSpaceFunc.differentiable {N : ℕ} (ψ : ConfigSpaceFunc N) :
    Differentiable ℝ ψ :=
  ψ.smooth.differentiable (by simp)

theorem ConfigSpaceFunc.contDiff_configGrad_apply {N : ℕ} (ψ : ConfigSpaceFunc N) (i : Fin N) :
    ContDiff ℝ ∞ (fun q ↦ configGrad ψ q i) :=
  contDiff_fderiv_const ψ.smooth (Pi.single i 1)

theorem ConfigSpaceFunc.contDiff_configGrad {N : ℕ} (ψ : ConfigSpaceFunc N) :
    ContDiff ℝ ∞ (configGrad ψ) :=
  contDiff_pi.mpr ψ.contDiff_configGrad_apply

theorem configGrad_zero {N : ℕ} (q : ConfigSpace N) :
    configGrad ((0 : ConfigSpaceFunc N) : ConfigSpace N → ℝ) q = 0 := by
  ext i; simp [configGrad]

@[simp] theorem configGrad_zero_fn {N : ℕ} (q : ConfigSpace N) :
    configGrad (0 : ConfigSpace N → ℝ) q = 0 := by
  ext i; simp [configGrad]

@[simp] theorem configGrad_add {N : ℕ} (ψ₁ ψ₂ : ConfigSpaceFunc N) (q : ConfigSpace N) :
    configGrad ((ψ₁ : ConfigSpace N → ℝ) + (ψ₂ : ConfigSpace N → ℝ)) q =
      configGrad ψ₁ q + configGrad ψ₂ q := by
  ext i
  rw [configGrad, fderiv_add (ψ₁.differentiable q) (ψ₂.differentiable q)]
  rfl

@[simp] theorem configGrad_neg {N : ℕ} (ψ : ConfigSpaceFunc N) (q : ConfigSpace N) :
    configGrad (-(ψ : ConfigSpace N → ℝ)) q = -configGrad ψ q := by
  ext i
  rw [configGrad, fderiv_neg]
  rfl

@[simp] theorem configGrad_sub {N : ℕ} (ψ₁ ψ₂ : ConfigSpaceFunc N) (q : ConfigSpace N) :
    configGrad ((ψ₁ : ConfigSpace N → ℝ) - (ψ₂ : ConfigSpace N → ℝ)) q =
      configGrad ψ₁ q - configGrad ψ₂ q := by
  ext i
  rw [configGrad, fderiv_sub (ψ₁.differentiable q) (ψ₂.differentiable q)]
  rfl

@[simp] theorem configGrad_smul {N : ℕ} (c : ℝ) (ψ : ConfigSpaceFunc N) (q : ConfigSpace N) :
    configGrad (c • (ψ : ConfigSpace N → ℝ)) q = c • configGrad ψ q := by
  ext i
  rw [configGrad, fderiv_const_smul (ψ.differentiable q)]
  rfl

/-- The Poisson Lie algebra $C(P)$ of $C^\infty$ smooth real-valued functions on momentum phase
space $P = Q \times Q^*$, wrapping Mathlib's `ContMDiffMap` so `LieRing` and `LieAlgebra ℝ`
carry the canonical Poisson bracket rather than the associative ring commutator. -/
structure PhaseSpaceFunc (N : ℕ) where
  /-- The underlying smooth map in `C^∞⟮𝓘(ℝ, PhaseSpace N), PhaseSpace N; ℝ⟯`. -/
  toContMDiffMap : C^∞⟮𝓘(ℝ, PhaseSpace N), PhaseSpace N; 𝓘(ℝ, ℝ), ℝ⟯

instance {N : ℕ} : CoeFun (PhaseSpaceFunc N) (fun _ ↦ PhaseSpace N → ℝ) :=
  ⟨fun h ↦ h.toContMDiffMap⟩

@[ext] theorem PhaseSpaceFunc.ext {N : ℕ} {h₁ h₂ : PhaseSpaceFunc N}
    (h : ∀ z, h₁ z = h₂ z) : h₁ = h₂ := by
  cases h₁; cases h₂; congr 1; exact ContMDiffMap.ext h

/-- Construct a smooth phase-space function in $C(P)$ from a $C^\infty$ function
$P \to \mathbb{R}$. -/
def PhaseSpaceFunc.ofContDiff {N : ℕ} (f : PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f) :
    PhaseSpaceFunc N :=
  ⟨⟨f, contMDiff_iff_contDiff.mpr hf⟩⟩

@[simp] theorem PhaseSpaceFunc.ofContDiff_apply {N : ℕ} (f : PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) (z : PhaseSpace N) :
    PhaseSpaceFunc.ofContDiff f hf z = f z := rfl

theorem PhaseSpaceFunc.smooth {N : ℕ} (h : PhaseSpaceFunc N) :
    ContDiff ℝ ∞ h :=
  contMDiff_iff_contDiff.mp h.toContMDiffMap.contMDiff

theorem PhaseSpaceFunc.differentiable {N : ℕ} (h : PhaseSpaceFunc N) :
    Differentiable ℝ h :=
  h.smooth.differentiable (by simp)

theorem PhaseSpaceFunc.contDiff_fderiv {N : ℕ} (h : PhaseSpaceFunc N) :
    ContDiff ℝ ∞ (fun z ↦ fderiv ℝ h z) :=
  h.smooth.fderiv_right (m := ∞) (by simp)

theorem PhaseSpaceFunc.contDiff_partialQ_apply {N : ℕ} (h : PhaseSpaceFunc N) (i : Fin N) :
    ContDiff ℝ ∞ (fun z ↦ partialQ h z i) :=
  contDiff_fderiv_const h.smooth (Pi.single i 1, 0)

theorem PhaseSpaceFunc.contDiff_partialP_apply {N : ℕ} (h : PhaseSpaceFunc N) (i : Fin N) :
    ContDiff ℝ ∞ (fun z ↦ partialP h z i) :=
  contDiff_fderiv_const h.smooth (0, Pi.single i 1)

theorem PhaseSpaceFunc.contDiff_partialQ {N : ℕ} (h : PhaseSpaceFunc N) :
    ContDiff ℝ ∞ (partialQ h) :=
  contDiff_pi.mpr h.contDiff_partialQ_apply

theorem PhaseSpaceFunc.contDiff_partialP {N : ℕ} (h : PhaseSpaceFunc N) :
    ContDiff ℝ ∞ (partialP h) :=
  contDiff_pi.mpr h.contDiff_partialP_apply

noncomputable instance {N : ℕ} : Zero (PhaseSpaceFunc N) := ⟨⟨0⟩⟩
noncomputable instance {N : ℕ} : Add (PhaseSpaceFunc N) := ⟨fun h₁ h₂ ↦ ⟨h₁.1 + h₂.1⟩⟩
noncomputable instance {N : ℕ} : Neg (PhaseSpaceFunc N) := ⟨fun h ↦ ⟨-h.1⟩⟩
noncomputable instance {N : ℕ} : Sub (PhaseSpaceFunc N) := ⟨fun h₁ h₂ ↦ ⟨h₁.1 - h₂.1⟩⟩
noncomputable instance {N : ℕ} : Mul (PhaseSpaceFunc N) := ⟨fun h₁ h₂ ↦ ⟨h₁.1 * h₂.1⟩⟩
noncomputable instance {N : ℕ} : One (PhaseSpaceFunc N) := ⟨⟨1⟩⟩
noncomputable instance {N : ℕ} : SMul ℕ (PhaseSpaceFunc N) := ⟨fun n h ↦ ⟨n • h.1⟩⟩
noncomputable instance {N : ℕ} : SMul ℤ (PhaseSpaceFunc N) := ⟨fun n h ↦ ⟨n • h.1⟩⟩
noncomputable instance {N : ℕ} : SMul ℝ (PhaseSpaceFunc N) := ⟨fun c h ↦ ⟨c • h.1⟩⟩

@[simp] theorem PhaseSpaceFunc.zero_apply {N : ℕ} (z : PhaseSpace N) :
    (0 : PhaseSpaceFunc N) z = 0 := rfl
@[simp] theorem PhaseSpaceFunc.one_apply {N : ℕ} (z : PhaseSpace N) :
    (1 : PhaseSpaceFunc N) z = 1 := rfl
@[simp] theorem PhaseSpaceFunc.add_apply {N : ℕ} (h₁ h₂ : PhaseSpaceFunc N) (z : PhaseSpace N) :
    (h₁ + h₂) z = h₁ z + h₂ z := rfl
@[simp] theorem PhaseSpaceFunc.neg_apply {N : ℕ} (h : PhaseSpaceFunc N) (z : PhaseSpace N) :
    (-h) z = -h z := rfl
@[simp] theorem PhaseSpaceFunc.sub_apply {N : ℕ} (h₁ h₂ : PhaseSpaceFunc N) (z : PhaseSpace N) :
    (h₁ - h₂) z = h₁ z - h₂ z := rfl
@[simp] theorem PhaseSpaceFunc.mul_apply {N : ℕ} (h₁ h₂ : PhaseSpaceFunc N) (z : PhaseSpace N) :
    (h₁ * h₂) z = h₁ z * h₂ z := rfl
@[simp] theorem PhaseSpaceFunc.smul_apply {N : ℕ} (c : ℝ) (h : PhaseSpaceFunc N)
    (z : PhaseSpace N) : (c • h) z = c * h z := rfl
@[simp] theorem PhaseSpaceFunc.coe_zero {N : ℕ} :
    ((0 : PhaseSpaceFunc N) : PhaseSpace N → ℝ) = 0 := rfl
@[simp] theorem PhaseSpaceFunc.coe_add {N : ℕ} (h₁ h₂ : PhaseSpaceFunc N) :
    ((h₁ + h₂ : PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
      (h₁ : PhaseSpace N → ℝ) + (h₂ : PhaseSpace N → ℝ) := rfl
@[simp] theorem PhaseSpaceFunc.coe_neg {N : ℕ} (h : PhaseSpaceFunc N) :
    ((-h : PhaseSpaceFunc N) : PhaseSpace N → ℝ) = -(h : PhaseSpace N → ℝ) := rfl
@[simp] theorem PhaseSpaceFunc.coe_sub {N : ℕ} (h₁ h₂ : PhaseSpaceFunc N) :
    ((h₁ - h₂ : PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
      (h₁ : PhaseSpace N → ℝ) - (h₂ : PhaseSpace N → ℝ) := rfl
@[simp] theorem PhaseSpaceFunc.coe_smul {N : ℕ} (c : ℝ) (h : PhaseSpaceFunc N) :
    ((c • h : PhaseSpaceFunc N) : PhaseSpace N → ℝ) = c • (h : PhaseSpace N → ℝ) := rfl

noncomputable instance {N : ℕ} : AddCommGroup (PhaseSpaceFunc N) :=
  Function.Injective.addCommGroup PhaseSpaceFunc.toContMDiffMap
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg PhaseSpaceFunc.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance {N : ℕ} : Module ℝ (PhaseSpaceFunc N) :=
  Function.Injective.module ℝ
    { toFun := PhaseSpaceFunc.toContMDiffMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg PhaseSpaceFunc.mk h) (fun _ _ ↦ rfl)

/-- Canonical linear equivalence between `PhaseSpaceFunc N` and Mathlib's
`C^∞⟮𝓘(ℝ, PhaseSpace N), PhaseSpace N; ℝ⟯`. -/
noncomputable def PhaseSpaceFunc.toContMDiffMapLinearEquiv (N : ℕ) :
    PhaseSpaceFunc N ≃ₗ[ℝ] C^∞⟮𝓘(ℝ, PhaseSpace N), PhaseSpace N; 𝓘(ℝ, ℝ), ℝ⟯ where
  toFun h := h.toContMDiffMap
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem partialQ_zero {N : ℕ} (z : PhaseSpace N) :
    partialQ (0 : PhaseSpace N → ℝ) z = 0 := by ext i; simp [partialQ]

@[simp] theorem partialP_zero {N : ℕ} (z : PhaseSpace N) :
    partialP (0 : PhaseSpace N → ℝ) z = 0 := by ext i; simp [partialP]

@[simp] theorem partialQ_add {N : ℕ} (f g : PhaseSpaceFunc N) (z : PhaseSpace N) :
    partialQ ((f : PhaseSpace N → ℝ) + (g : PhaseSpace N → ℝ)) z =
      partialQ f z + partialQ g z := by
  ext i
  change fderiv ℝ ((f : PhaseSpace N → ℝ) + (g : PhaseSpace N → ℝ)) z (Pi.single i 1, 0) = _
  rw [fderiv_add (f.differentiable z) (g.differentiable z)]
  rfl

@[simp] theorem partialP_add {N : ℕ} (f g : PhaseSpaceFunc N) (z : PhaseSpace N) :
    partialP ((f : PhaseSpace N → ℝ) + (g : PhaseSpace N → ℝ)) z =
      partialP f z + partialP g z := by
  ext i
  change fderiv ℝ ((f : PhaseSpace N → ℝ) + (g : PhaseSpace N → ℝ)) z (0, Pi.single i 1) = _
  rw [fderiv_add (f.differentiable z) (g.differentiable z)]
  rfl

@[simp] theorem partialQ_neg {N : ℕ} (f : PhaseSpaceFunc N) (z : PhaseSpace N) :
    partialQ (-(f : PhaseSpace N → ℝ)) z = -partialQ f z := by
  ext i
  change fderiv ℝ (-(f : PhaseSpace N → ℝ)) z (Pi.single i 1, 0) = _
  rw [fderiv_neg]
  rfl

@[simp] theorem partialP_neg {N : ℕ} (f : PhaseSpaceFunc N) (z : PhaseSpace N) :
    partialP (-(f : PhaseSpace N → ℝ)) z = -partialP f z := by
  ext i
  change fderiv ℝ (-(f : PhaseSpace N → ℝ)) z (0, Pi.single i 1) = _
  rw [fderiv_neg]
  rfl

@[simp] theorem partialQ_sub {N : ℕ} (f g : PhaseSpaceFunc N) (z : PhaseSpace N) :
    partialQ ((f : PhaseSpace N → ℝ) - (g : PhaseSpace N → ℝ)) z =
      partialQ f z - partialQ g z := by
  ext i
  change fderiv ℝ ((f : PhaseSpace N → ℝ) - (g : PhaseSpace N → ℝ)) z (Pi.single i 1, 0) = _
  rw [fderiv_sub (f.differentiable z) (g.differentiable z)]
  rfl

@[simp] theorem partialP_sub {N : ℕ} (f g : PhaseSpaceFunc N) (z : PhaseSpace N) :
    partialP ((f : PhaseSpace N → ℝ) - (g : PhaseSpace N → ℝ)) z =
      partialP f z - partialP g z := by
  ext i
  change fderiv ℝ ((f : PhaseSpace N → ℝ) - (g : PhaseSpace N → ℝ)) z (0, Pi.single i 1) = _
  rw [fderiv_sub (f.differentiable z) (g.differentiable z)]
  rfl

@[simp] theorem partialQ_smul {N : ℕ} (c : ℝ) (f : PhaseSpaceFunc N) (z : PhaseSpace N) :
    partialQ (c • (f : PhaseSpace N → ℝ)) z = c • partialQ f z := by
  ext i
  change fderiv ℝ (c • (f : PhaseSpace N → ℝ)) z (Pi.single i 1, 0) = _
  rw [fderiv_const_smul (f.differentiable z)]
  rfl

@[simp] theorem partialP_smul {N : ℕ} (c : ℝ) (f : PhaseSpaceFunc N) (z : PhaseSpace N) :
    partialP (c • (f : PhaseSpace N → ℝ)) z = c • partialP f z := by
  ext i
  change fderiv ℝ (c • (f : PhaseSpace N → ℝ)) z (0, Pi.single i 1) = _
  rw [fderiv_const_smul (f.differentiable z)]
  rfl

theorem PhaseSpaceFunc.contDiff_canonicalPoissonBracket {N : ℕ}
    (f g : PhaseSpaceFunc N) :
    ContDiff ℝ ∞ (canonicalPoissonBracket f g) := by
  unfold canonicalPoissonBracket pairing
  refine ContDiff.sub (ContDiff.sum fun i _ ↦ ?_) (ContDiff.sum fun i _ ↦ ?_)
  · exact (f.contDiff_partialQ_apply i).mul (g.contDiff_partialP_apply i)
  · exact (g.contDiff_partialQ_apply i).mul (f.contDiff_partialP_apply i)

noncomputable instance {N : ℕ} : Bracket (PhaseSpaceFunc N) (PhaseSpaceFunc N) where
  bracket f g := PhaseSpaceFunc.ofContDiff (canonicalPoissonBracket f g)
    (f.contDiff_canonicalPoissonBracket g)

@[simp] theorem PhaseSpaceFunc.lie_apply {N : ℕ} (f g : PhaseSpaceFunc N) (z : PhaseSpace N) :
    ⁅f, g⁆ z = canonicalPoissonBracket f g z := rfl

@[simp] theorem PhaseSpaceFunc.coe_lie {N : ℕ} (f g : PhaseSpaceFunc N) :
    ((⁅f, g⁆ : PhaseSpaceFunc N) : PhaseSpace N → ℝ) = canonicalPoissonBracket f g := rfl

/-- Leibniz derivation rule $\{f, g h\} = \{f, g\} h + g \{f, h\}$ for the canonical Poisson
bracket on $C(P)$. -/
theorem PhaseSpaceFunc.lie_mul {N : ℕ} (f g h : PhaseSpaceFunc N) :
    ⁅f, g * h⁆ = ⁅f, g⁆ * h + g * ⁅f, h⁆ := by
  ext z
  have hmulQ : ∀ i, partialQ ((g * h : PhaseSpaceFunc N) : PhaseSpace N → ℝ) z i =
      partialQ g z i * h z + g z * partialQ h z i := by
    intro i
    change fderiv ℝ ((g : PhaseSpace N → ℝ) * (h : PhaseSpace N → ℝ)) z (Pi.single i 1, 0) = _
    rw [fderiv_mul (g.differentiable z) (h.differentiable z)]
    change g z * partialQ h z i + h z * partialQ g z i = _
    ring
  have hmulP : ∀ i, partialP ((g * h : PhaseSpaceFunc N) : PhaseSpace N → ℝ) z i =
      partialP g z i * h z + g z * partialP h z i := by
    intro i
    change fderiv ℝ ((g : PhaseSpace N → ℝ) * (h : PhaseSpace N → ℝ)) z (0, Pi.single i 1) = _
    rw [fderiv_mul (g.differentiable z) (h.differentiable z)]
    change g z * partialP h z i + h z * partialP g z i = _
    ring
  simp only [PhaseSpaceFunc.lie_apply, PhaseSpaceFunc.add_apply, PhaseSpaceFunc.mul_apply,
    canonicalPoissonBracket, pairing, hmulQ, hmulP]
  simp only [Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem fderiv_canonicalPoissonBracket {N : ℕ} (f g : PhaseSpaceFunc N)
    (z v : PhaseSpace N) :
    fderiv ℝ (canonicalPoissonBracket f g) z v =
      ∑ i : Fin N,
        ((fderiv ℝ (fun w ↦ partialQ f w i) z v * partialP g z i +
          partialQ f z i * fderiv ℝ (fun w ↦ partialP g w i) z v) -
         (fderiv ℝ (fun w ↦ partialQ g w i) z v * partialP f z i +
          partialQ g z i * fderiv ℝ (fun w ↦ partialP f w i) z v)) := by
  have hq (h : PhaseSpaceFunc N) (i : Fin N) :
      DifferentiableAt ℝ (fun w ↦ partialQ h w i) z :=
    (h.contDiff_partialQ_apply i).differentiable (by simp) z
  have hp (h : PhaseSpaceFunc N) (i : Fin N) :
      DifferentiableAt ℝ (fun w ↦ partialP h w i) z :=
    (h.contDiff_partialP_apply i).differentiable (by simp) z
  have h1 : DifferentiableAt ℝ (fun w ↦ ∑ i : Fin N, partialQ f w i * partialP g w i) z :=
    DifferentiableAt.fun_sum fun i _ ↦ (hq f i).fun_mul (hp g i)
  have h2 : DifferentiableAt ℝ (fun w ↦ ∑ i : Fin N, partialQ g w i * partialP f w i) z :=
    DifferentiableAt.fun_sum fun i _ ↦ (hq g i).fun_mul (hp f i)
  change fderiv ℝ (fun w ↦ (∑ i : Fin N, partialQ f w i * partialP g w i) -
    (∑ i : Fin N, partialQ g w i * partialP f w i)) z v = _
  rw [fderiv_fun_sub h1 h2, sub_apply,
    fderiv_fun_sum (fun i _ ↦ (hq f i).fun_mul (hp g i)),
    fderiv_fun_sum (fun i _ ↦ (hq g i).fun_mul (hp f i)),
    sum_apply, sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fun_mul (hq f i) (hp g i), fderiv_fun_mul (hq g i) (hp f i)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem sum_sum_symmetrize {N : ℕ} (T : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, T i j =
      ∑ i : Fin N, ∑ j : Fin N, (2⁻¹ : ℝ) * (T i j + T j i) := by
  have hcomm : ∑ i : Fin N, ∑ j : Fin N, T j i = ∑ i : Fin N, ∑ j : Fin N, T i j :=
    Finset.sum_comm
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, hcomm]
  ring

noncomputable instance {N : ℕ} : LieRing (PhaseSpaceFunc N) where
  add_lie f₁ f₂ g := by ext z; simp [canonicalPoissonBracket, sub_add_sub_comm]
  lie_add f g₁ g₂ := by ext z; simp [canonicalPoissonBracket, sub_add_sub_comm]
  lie_self f := by ext z; simp
  leibniz_lie f g h := by
    ext z
    simp only [PhaseSpaceFunc.add_apply, PhaseSpaceFunc.lie_apply, PhaseSpaceFunc.coe_lie,
      canonicalPoissonBracket, pairing, partialQ, partialP]
    simp only [fderiv_canonicalPoissonBracket, partialQ, partialP]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hqq (φ : PhaseSpaceFunc N) (i j : Fin N) :
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (Pi.single j 1, 0)) z (Pi.single i 1, 0) =
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (Pi.single i 1, 0)) z (Pi.single j 1, 0) :=
      fderiv_fderiv_comm φ.smooth z (Pi.single j 1, 0) (Pi.single i 1, 0)
    have hpp (φ : PhaseSpaceFunc N) (i j : Fin N) :
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (0, Pi.single j 1)) z (0, Pi.single i 1) =
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (0, Pi.single i 1)) z (0, Pi.single j 1) :=
      fderiv_fderiv_comm φ.smooth z (0, Pi.single j 1) (0, Pi.single i 1)
    have hqp (φ : PhaseSpaceFunc N) (i j : Fin N) :
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (Pi.single j 1, 0)) z (0, Pi.single i 1) =
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (0, Pi.single i 1)) z (Pi.single j 1, 0) :=
      fderiv_fderiv_comm φ.smooth z (Pi.single j 1, 0) (0, Pi.single i 1)
    simp_rw [hqp f, hqp g, hqp h]
    conv_lhs => rw [sum_sum_symmetrize]
    conv_rhs => rw [sum_sum_symmetrize]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hqq f j i, hqq g j i, hqq h j i, hpp f j i, hpp g j i, hpp h j i]
    ring

noncomputable instance {N : ℕ} : LieAlgebra ℝ (PhaseSpaceFunc N) where
  lie_smul c f g := by ext z; simp [canonicalPoissonBracket, mul_sub]

/-- Pullback $\pi^* \psi \in C(P)$ of a configuration-space function $\psi \in C(Q)$ along the
cotangent projection $\pi(q, p) = q$. -/
def pullbackConfig {N : ℕ} (ψ : ConfigSpaceFunc N) : PhaseSpaceFunc N :=
  PhaseSpaceFunc.ofContDiff (fun z ↦ ψ z.1) (ψ.smooth.comp contDiff_fst)

@[simp] theorem pullbackConfig_apply {N : ℕ} (ψ : ConfigSpaceFunc N) (z : PhaseSpace N) :
    pullbackConfig ψ z = ψ z.1 := rfl

theorem fderiv_pullbackConfig {N : ℕ} (ψ : ConfigSpaceFunc N) (z δz : PhaseSpace N) :
    fderiv ℝ (pullbackConfig ψ) z δz = fderiv ℝ ψ z.1 δz.1 := by
  change fderiv ℝ ((ψ : ConfigSpace N → ℝ) ∘ Prod.fst) z δz = _
  rw [fderiv_comp z (ψ.differentiable z.1) differentiableAt_fst, fderiv_fst]
  rfl

@[simp] theorem partialQ_pullbackConfig {N : ℕ} (ψ : ConfigSpaceFunc N) (z : PhaseSpace N) :
    partialQ (pullbackConfig ψ) z = configGrad ψ z.1 := by
  ext i; simp [partialQ, configGrad, fderiv_pullbackConfig]

@[simp] theorem partialP_pullbackConfig {N : ℕ} (ψ : ConfigSpaceFunc N) (z : PhaseSpace N) :
    partialP (pullbackConfig ψ) z = 0 := by
  ext i; simp [partialP, fderiv_pullbackConfig]

/-- The Lie subalgebra $C_{\mathfrak{b}}(P) = \{h \in C(P) \mid \delta h/\delta p = 0\}$ of
momentum-independent smooth phase-space functions (line 237). -/
noncomputable def fiberPhaseSubalgebra (N : ℕ) : LieSubalgebra ℝ (PhaseSpaceFunc N) where
  carrier := {h | ∀ z, partialP h z = 0}
  add_mem' {f g} hf hg z := by
    change partialP ((f : PhaseSpace N → ℝ) + (g : PhaseSpace N → ℝ)) z = 0
    rw [partialP_add, hf z, hg z, add_zero]
  zero_mem' z := partialP_zero z
  smul_mem' c {f} hf z := by
    change partialP (c • (f : PhaseSpace N → ℝ)) z = 0
    rw [partialP_smul, hf z, smul_zero]
  lie_mem' {f g} hf hg z := by
    have hfg : ⁅f, g⁆ = 0 := by
      ext w
      simp [canonicalPoissonBracket, hf w, hg w]
    rw [hfg]
    exact partialP_zero z

@[simp] theorem mem_fiberPhaseSubalgebra_iff {N : ℕ} (h : PhaseSpaceFunc N) :
    h ∈ fiberPhaseSubalgebra N ↔ ∀ z, partialP h z = 0 := Iff.rfl

/-- Every function in $C_{\mathfrak{b}}(P)$ is constant along momentum fibers:
$h(q, p) = h(q, 0)$. -/
theorem apply_eq_zero_p_of_mem_fiberPhaseSubalgebra {N : ℕ} {h : PhaseSpaceFunc N}
    (hh : h ∈ fiberPhaseSubalgebra N) (q p : ConfigSpace N) :
    h (q, p) = h (q, 0) := by
  let fp : ConfigSpace N → ℝ := fun p' ↦ h (q, p')
  have hfp_diff : Differentiable ℝ fp :=
    h.differentiable.comp ((differentiable_const q).prodMk differentiable_id)
  have hfp_deriv : ∀ p' : ConfigSpace N, fderiv ℝ fp p' = 0 := by
    intro p'
    ext δp
    have hemb : HasFDerivAt (Prod.mk q : ConfigSpace N → PhaseSpace N)
        (ContinuousLinearMap.inr ℝ (ConfigSpace N) (ConfigSpace N)) p' :=
      hasFDerivAt_prodMk_right q p'
    change fderiv ℝ ((h : PhaseSpace N → ℝ) ∘ Prod.mk q) p' δp = 0
    rw [fderiv_comp p' (h.differentiable (q, p')) hemb.differentiableAt,
      ContinuousLinearMap.comp_apply, hemb.fderiv, ContinuousLinearMap.inr_apply,
      fderiv_phase_eq_pairing, hh (q, p')]
    simp
  exact is_const_of_fderiv_eq_zero hfp_diff hfp_deriv p 0

/-- The Lie subalgebra $C_{\mathfrak{b}}(P)$ is abelian (`IsLieAbelian`). -/
noncomputable instance {N : ℕ} : IsLieAbelian (fiberPhaseSubalgebra N) :=
  ⟨fun f g ↦ Subtype.ext <| PhaseSpaceFunc.ext fun z ↦ by
    simp [LieSubalgebra.coe_bracket, canonicalPoissonBracket, f.2 z, g.2 z]⟩

/-- For any $s \in C(P)$ vanishing along the zero section $Z = \{p = 0\}$, its configuration
gradient $\delta s/\delta q$ also vanishes along $Z$ (line 395). -/
theorem partialQ_zeroSection_of_vanish {N : ℕ} {s : PhaseSpaceFunc N}
    (hs : ∀ q, s (q, 0) = 0) (q : ConfigSpace N) :
    partialQ s (q, 0) = 0 := by
  ext i
  have hemb : HasFDerivAt (zeroSectionEmbed : ConfigSpace N → PhaseSpace N)
      (ContinuousLinearMap.inl ℝ (ConfigSpace N) (ConfigSpace N)) q :=
    hasFDerivAt_prodMk_left q (0 : ConfigSpace N)
  have hcomp : ((s : PhaseSpace N → ℝ) ∘ zeroSectionEmbed) = fun _ ↦ (0 : ℝ) :=
    funext hs
  have hd : fderiv ℝ ((s : PhaseSpace N → ℝ) ∘ zeroSectionEmbed) q (Pi.single i 1) = 0 := by
    rw [hcomp]; simp
  rw [fderiv_comp q (s.differentiable (q, 0)) hemb.differentiableAt,
    ContinuousLinearMap.comp_apply, hemb.fderiv, ContinuousLinearMap.inl_apply] at hd
  exact hd

/-- The Lie subalgebra $C_{\mathfrak{s}}(P) = \{h \in C(P) \mid h(Z) = 0\}$ of smooth
phase-space functions vanishing on the zero section $Z = \{p = 0\}$ (line 242). -/
noncomputable def isostaticPhaseSubalgebra (N : ℕ) : LieSubalgebra ℝ (PhaseSpaceFunc N) where
  carrier := {s | ∀ q, s (q, 0) = 0}
  add_mem' {s₁ s₂} h₁ h₂ q := by simp [h₁ q, h₂ q]
  zero_mem' _ := rfl
  smul_mem' c {s} hs q := by simp [hs q]
  lie_mem' {s₁ s₂} h₁ h₂ q := by
    simp [canonicalPoissonBracket, partialQ_zeroSection_of_vanish h₁ q,
      partialQ_zeroSection_of_vanish h₂ q]

@[simp] theorem mem_isostaticPhaseSubalgebra_iff {N : ℕ} (s : PhaseSpaceFunc N) :
    s ∈ isostaticPhaseSubalgebra N ↔ ∀ q, s (q, 0) = 0 := Iff.rfl

end Papers.arxiv_2308_02733

end
