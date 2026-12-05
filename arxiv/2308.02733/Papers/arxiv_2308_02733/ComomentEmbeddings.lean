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

public import Papers.arxiv_2308_02733.PhaseSpacePoissonAlgebra
public import Papers.arxiv_2308_02733.MomentTensorAlgebra
public import Papers.arxiv_2308_02733.MomentClosureDynamics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Smooth Fluid Comoments, Momentum Polynomial Embeddings, and Weighted Taylor Projection

This module formalizes the analytic fluid moment/comoment spaces, Lebesgue integral duality
pairing, momentum polynomial embedding $I_{n_1}^{n_2} : \mathcal{C}_{n_1}^{n_2} \to C(P)$, and
weighted momentum Taylor coefficient projection $\Pi_{m_0} : C_{\mathfrak{s}}(P) \to
\mathcal{C}_1^{m_0}$ from Sections 4 and 5 of J. W. Burby, *Variable-moment fluid closures with
Hamiltonian structure* (`arXiv:2308.02733v1`). All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».SmoothComoment`, `Papers.«arxiv-2308.02733».SmoothComomentVec`,
  `Papers.«arxiv-2308.02733».momentComomentPairing`: smooth symmetric contravariant comoments
  $\mathcal{C}_k^k$, truncated comoment vectors $\mathcal{C}_n^{m_0}$, and their Lebesgue
  integral duality pairing with fluid moment vectors $\mathcal{M}_n^{m_0}$.
* `Papers.«arxiv-2308.02733».homogMomPoly`, `Papers.«arxiv-2308.02733».momPolyEmbed`,
  `Papers.«arxiv-2308.02733».momPolyEmbedIsostatic`: homogeneous degree-$k$ momentum polynomials and
  the momentum polynomial embeddings $I_{n_1}^{n_2}$ and $I_1^{m_0}$.
* `Papers.«arxiv-2308.02733».momIteratedPartial`, `Papers.«arxiv-2308.02733».momTaylorComoment`,
  `Papers.«arxiv-2308.02733».momTaylorExtract`,
  `Papers.«arxiv-2308.02733».momTaylorExtract_momPolyEmbed`: iterated momentum partial derivatives,
  the weighted momentum Taylor projection $\Pi_{m_0} : C_{\mathfrak{s}}(P) \to \mathcal{C}_1^{m_0}$,
  and the left-inverse identity $\Pi_{m_0} \circ I_1^{m_0} = \mathrm{id}$.

## Source correspondence

* Section 4 (`\label{sec:PB}`, lines 340–390): fluid moments and comoments, Lebesgue duality
  pairing $\langle \bm{M}, \bm{C} \rangle$, and momentum polynomial embedding $I_{n_1}^{n_2}$.
* Section 5 (lines 491–493): explicit weighted momentum Taylor formula for $\Pi_{m_0}$.
-/

public section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold

/-! ### Coordinate Derivative Helpers and Smooth Fluid Comoments -/

theorem pairing_eq_sum {N : ℕ} (p q : Fin N → ℝ) :
    pairing p q = ∑ i : Fin N, p i * q i := by rfl

theorem partialQ_eq {N : ℕ} (h : PhaseSpace N → ℝ) (z : PhaseSpace N) (i : Fin N) :
    partialQ h z i = fderiv ℝ h z (Pi.single i 1, 0) := by rfl

theorem partialP_eq {N : ℕ} (h : PhaseSpace N → ℝ) (z : PhaseSpace N) (i : Fin N) :
    partialP h z i = fderiv ℝ h z (0, Pi.single i 1) := by rfl

theorem spatialPartial_eq {N : ℕ} (i : Fin N) (f : (Fin N → ℝ) → ℝ) (q : Fin N → ℝ) :
    spatialPartial i f q = fderiv ℝ f q (Pi.single i 1) := by rfl

theorem tensorContraction_eq {N k : ℕ} (M C : TensorField N k) (q : Fin N → ℝ) :
    tensorContraction M C q = ∑ idx : Fin k → Fin N, M idx q * C idx q := by rfl

theorem momentComomentPairingIntegrand_eq {N n m₀ : ℕ}
    (M : FluidMomentVec N n m₀) (C : FluidComomentVec N n m₀) (q : Fin N → ℝ) :
    momentComomentPairingIntegrand M C q =
      ∑ k : Finset.Icc n m₀, tensorContraction (M k).val (C k).val q := by rfl

theorem phaseSpaceFunc_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → PhaseSpaceFunc N) (z : PhaseSpace N) :
    (∑ a ∈ s, f a) z = ∑ a ∈ s, f a z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- A smooth degree-$k$ fluid comoment $C^k \in \mathcal{C}_k^k$ is a symmetric contravariant
degree-$k$ tensor field on configuration space $Q = \mathbb{R}^N$ with $C^\infty$ components. -/
structure SmoothComoment (N k : ℕ) where
  /-- Underlying component tensor field $C^{i_1 \dots i_k}(q)$. -/
  val : TensorField N k
  /-- Permutation symmetry under `Equiv.Perm (Fin k)`. -/
  isSymmetric : IsSymmetricTensor val
  /-- Smoothness $C^{i_1 \dots i_k} \in C^\infty(Q)$ for every multi-index. -/
  smooth : ∀ idx : Fin k → Fin N, ContDiff ℝ ∞ (val idx)

instance {N k : ℕ} : CoeFun (SmoothComoment N k) (fun _ ↦ TensorField N k) :=
  ⟨SmoothComoment.val⟩

@[simp]
theorem SmoothComoment.mk_apply {N k : ℕ} (v : TensorField N k)
    (hs : IsSymmetricTensor v) (hsm : ∀ idx : Fin k → Fin N, ContDiff ℝ ∞ (v idx))
    (idx : Fin k → Fin N) (q : ConfigSpace N) :
    (SmoothComoment.mk v hs hsm) idx q = v idx q := by rfl

theorem SmoothComoment.symm {N k : ℕ} (C : SmoothComoment N k)
    (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin N) : C (idx ∘ σ) = C idx :=
  C.isSymmetric σ idx

theorem SmoothComoment.contDiff {N k : ℕ} (C : SmoothComoment N k) (idx : Fin k → Fin N) :
    ContDiff ℝ ∞ (C idx) := C.smooth idx

@[ext]
theorem SmoothComoment.ext {N k : ℕ} {C₁ C₂ : SmoothComoment N k}
    (h : ∀ idx q, C₁ idx q = C₂ idx q) : C₁ = C₂ := by
  cases C₁; cases C₂; congr 1; funext idx q; exact h idx q

/-- Forget smoothness to view a `SmoothComoment` as an algebraic `FluidComoment`. -/
def SmoothComoment.toFluidComoment {N k : ℕ} (C : SmoothComoment N k) : FluidComoment N k :=
  ⟨C.val, C.isSymmetric⟩

@[simp]
theorem SmoothComoment.toFluidComoment_val {N k : ℕ} (C : SmoothComoment N k) :
    C.toFluidComoment.val = C.val := by rfl

/-- Cast the degree of a `SmoothComoment` along an equality $k_1 = k_2$. -/
def SmoothComoment.castDeg {N k₁ k₂ : ℕ} (h : k₁ = k₂) (C : SmoothComoment N k₁) :
    SmoothComoment N k₂ := h ▸ C

@[simp]
theorem SmoothComoment.castDeg_rfl {N k : ℕ} (C : SmoothComoment N k) :
    C.castDeg rfl = C := by rfl

@[simp]
theorem SmoothComoment.castDeg_apply {N k₁ k₂ : ℕ} (h : k₁ = k₂) (C : SmoothComoment N k₁)
    (idx : Fin k₂ → Fin N) (q : ConfigSpace N) :
    C.castDeg h idx q = C (idx ∘ Fin.cast h) q := by subst h; rfl

instance {N k : ℕ} : Zero (SmoothComoment N k) :=
  ⟨⟨0, fun _ _ ↦ rfl, fun _ ↦ contDiff_const⟩⟩

instance {N k : ℕ} : Add (SmoothComoment N k) :=
  ⟨fun C₁ C₂ ↦ ⟨C₁.val + C₂.val, fun σ idx ↦ by
    funext q
    simp only [Pi.add_apply]
    rw [congrFun (C₁.isSymmetric σ idx) q, congrFun (C₂.isSymmetric σ idx) q],
    fun idx ↦ (C₁.smooth idx).add (C₂.smooth idx)⟩⟩

instance {N k : ℕ} : Neg (SmoothComoment N k) :=
  ⟨fun C ↦ ⟨-C.val, fun σ idx ↦ by
    funext q
    simp only [Pi.neg_apply]
    rw [congrFun (C.isSymmetric σ idx) q],
    fun idx ↦ (C.smooth idx).neg⟩⟩

instance {N k : ℕ} : Sub (SmoothComoment N k) :=
  ⟨fun C₁ C₂ ↦ ⟨C₁.val - C₂.val, fun σ idx ↦ by
    funext q
    simp only [Pi.sub_apply]
    rw [congrFun (C₁.isSymmetric σ idx) q, congrFun (C₂.isSymmetric σ idx) q],
    fun idx ↦ (C₁.smooth idx).sub (C₂.smooth idx)⟩⟩

instance {N k : ℕ} : SMul ℕ (SmoothComoment N k) :=
  ⟨fun m C ↦ ⟨m • C.val, fun σ idx ↦ by
    funext q
    simp only [Pi.smul_apply]
    rw [congrFun (C.isSymmetric σ idx) q],
    fun idx ↦ (C.smooth idx).const_smul m⟩⟩

instance {N k : ℕ} : SMul ℤ (SmoothComoment N k) :=
  ⟨fun m C ↦ ⟨m • C.val, fun σ idx ↦ by
    funext q
    simp only [Pi.smul_apply]
    rw [congrFun (C.isSymmetric σ idx) q],
    fun idx ↦ (C.smooth idx).const_smul m⟩⟩

instance {N k : ℕ} : SMul ℝ (SmoothComoment N k) :=
  ⟨fun c C ↦ ⟨c • C.val, fun σ idx ↦ by
    funext q
    simp only [Pi.smul_apply]
    rw [congrFun (C.isSymmetric σ idx) q],
    fun idx ↦ (C.smooth idx).const_smul c⟩⟩

@[simp] theorem SmoothComoment.zero_apply {N k : ℕ} (idx : Fin k → Fin N) (q : ConfigSpace N) :
    (0 : SmoothComoment N k) idx q = 0 := by rfl

@[simp] theorem SmoothComoment.add_apply {N k : ℕ} (C₁ C₂ : SmoothComoment N k)
    (idx : Fin k → Fin N) (q : ConfigSpace N) : (C₁ + C₂) idx q = C₁ idx q + C₂ idx q := by rfl

@[simp] theorem SmoothComoment.neg_apply {N k : ℕ} (C : SmoothComoment N k)
    (idx : Fin k → Fin N) (q : ConfigSpace N) : (-C) idx q = -C idx q := by rfl

@[simp] theorem SmoothComoment.sub_apply {N k : ℕ} (C₁ C₂ : SmoothComoment N k)
    (idx : Fin k → Fin N) (q : ConfigSpace N) : (C₁ - C₂) idx q = C₁ idx q - C₂ idx q := by rfl

@[simp] theorem SmoothComoment.smul_apply {N k : ℕ} (c : ℝ) (C : SmoothComoment N k)
    (idx : Fin k → Fin N) (q : ConfigSpace N) : (c • C) idx q = c * C idx q := by rfl

instance {N k : ℕ} : AddCommGroup (SmoothComoment N k) :=
  Function.Injective.addCommGroup SmoothComoment.val
    (fun _ _ h ↦ SmoothComoment.ext fun idx q ↦ congrFun (congrFun h idx) q)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {N k : ℕ} : Module ℝ (SmoothComoment N k) :=
  Function.Injective.module ℝ
    { toFun := SmoothComoment.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ SmoothComoment.ext fun idx q ↦ congrFun (congrFun h idx) q) (fun _ _ ↦ rfl)

@[simp]
theorem SmoothComoment.sum_apply {N k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SmoothComoment N k) (idx : Fin k → Fin N) (q : ConfigSpace N) :
    (∑ a ∈ s, f a) idx q = ∑ a ∈ s, f a idx q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- A smooth fluid comoment vector $\bm{C} = (C^n, \dots, C^{m_0}) \in \mathcal{C}_n^{m_0}$
assigning a smooth degree-$k$ comoment to each degree $k \in [n, m_0]$. -/
structure SmoothComomentVec (N n m₀ : ℕ) where
  /-- Degree-$k$ smooth comoment entry for $k \in [n, m_0]$. -/
  component : ∀ k : Finset.Icc n m₀, SmoothComoment N k.1

instance {N n m₀ : ℕ} :
    CoeFun (SmoothComomentVec N n m₀) (fun _ ↦ ∀ k : Finset.Icc n m₀, SmoothComoment N k.1) :=
  ⟨SmoothComomentVec.component⟩

@[simp]
theorem SmoothComomentVec.mk_apply {N n m₀ : ℕ}
    (c : ∀ k : Finset.Icc n m₀, SmoothComoment N k.1) (k : Finset.Icc n m₀) :
    (SmoothComomentVec.mk c) k = c k := by rfl

@[ext]
theorem SmoothComomentVec.ext {N n m₀ : ℕ} {C₁ C₂ : SmoothComomentVec N n m₀}
    (h : ∀ (k : Finset.Icc n m₀) (idx : Fin k.1 → Fin N) (q : ConfigSpace N),
      C₁ k idx q = C₂ k idx q) : C₁ = C₂ := by
  cases C₁; cases C₂; congr 1; funext k; exact SmoothComoment.ext (h k)

/-- View a `SmoothComomentVec` as an algebraic `FluidComomentVec`. -/
def SmoothComomentVec.toFluidComomentVec {N n m₀ : ℕ} (C : SmoothComomentVec N n m₀) :
    FluidComomentVec N n m₀ := fun k ↦ (C k).toFluidComoment

@[simp]
theorem SmoothComomentVec.toFluidComomentVec_val {N n m₀ : ℕ} (C : SmoothComomentVec N n m₀)
    (k : Finset.Icc n m₀) : (C.toFluidComomentVec k).val = (C k).val := by rfl

instance {N n m₀ : ℕ} : Zero (SmoothComomentVec N n m₀) := ⟨⟨0⟩⟩
instance {N n m₀ : ℕ} : Add (SmoothComomentVec N n m₀) := ⟨fun C₁ C₂ ↦ ⟨C₁.1 + C₂.1⟩⟩
instance {N n m₀ : ℕ} : Neg (SmoothComomentVec N n m₀) := ⟨fun C ↦ ⟨-C.1⟩⟩
instance {N n m₀ : ℕ} : Sub (SmoothComomentVec N n m₀) := ⟨fun C₁ C₂ ↦ ⟨C₁.1 - C₂.1⟩⟩
instance {N n m₀ : ℕ} : SMul ℕ (SmoothComomentVec N n m₀) := ⟨fun m C ↦ ⟨m • C.1⟩⟩
instance {N n m₀ : ℕ} : SMul ℤ (SmoothComomentVec N n m₀) := ⟨fun m C ↦ ⟨m • C.1⟩⟩
instance {N n m₀ : ℕ} : SMul ℝ (SmoothComomentVec N n m₀) := ⟨fun c C ↦ ⟨c • C.1⟩⟩

@[simp] theorem SmoothComomentVec.zero_apply {N n m₀ : ℕ} (k : Finset.Icc n m₀) :
    (0 : SmoothComomentVec N n m₀) k = 0 := by rfl
@[simp] theorem SmoothComomentVec.add_apply {N n m₀ : ℕ} (C₁ C₂ : SmoothComomentVec N n m₀)
    (k : Finset.Icc n m₀) : (C₁ + C₂) k = C₁ k + C₂ k := by rfl
@[simp] theorem SmoothComomentVec.neg_apply {N n m₀ : ℕ} (C : SmoothComomentVec N n m₀)
    (k : Finset.Icc n m₀) : (-C) k = -(C k) := by rfl
@[simp] theorem SmoothComomentVec.sub_apply {N n m₀ : ℕ} (C₁ C₂ : SmoothComomentVec N n m₀)
    (k : Finset.Icc n m₀) : (C₁ - C₂) k = C₁ k - C₂ k := by rfl
@[simp] theorem SmoothComomentVec.smul_apply {N n m₀ : ℕ} (c : ℝ) (C : SmoothComomentVec N n m₀)
    (k : Finset.Icc n m₀) : (c • C) k = c • C k := by rfl

instance {N n m₀ : ℕ} : AddCommGroup (SmoothComomentVec N n m₀) :=
  Function.Injective.addCommGroup SmoothComomentVec.component
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SmoothComomentVec.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {N n m₀ : ℕ} : Module ℝ (SmoothComomentVec N n m₀) :=
  Function.Injective.module ℝ
    { toFun := SmoothComomentVec.component, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SmoothComomentVec.mk h) (fun _ _ ↦ rfl)

@[simp]
theorem SmoothComomentVec.sum_apply {N n m₀ : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SmoothComomentVec N n m₀) (k : Finset.Icc n m₀) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- When $m_0 = 0$, $\mathcal{C}_1^0$ is the trivial zero module. -/
instance {N : ℕ} : Subsingleton (SmoothComomentVec N 1 0) :=
  ⟨fun _ _ ↦ SmoothComomentVec.ext fun k ↦ False.elim (by
    have hk := Finset.mem_Icc.mp k.2; omega)⟩

/-- Embed a single smooth comoment of degree $d$ into $\mathcal{C}_n^{m_0}$. -/
def SmoothComomentVec.single {N : ℕ} (n m₀ d : ℕ) (C : SmoothComoment N d) :
    SmoothComomentVec N n m₀ where
  component k := if h : d = k.1 then C.castDeg h else 0

@[simp]
theorem SmoothComomentVec.single_apply {N n m₀ d : ℕ} (C : SmoothComoment N d)
    (k : Finset.Icc n m₀) :
    SmoothComomentVec.single n m₀ d C k = if h : d = k.1 then C.castDeg h else 0 := by rfl

theorem SmoothComomentVec.single_apply_eq {N n m₀ : ℕ} (k : Finset.Icc n m₀)
    (C : SmoothComoment N k.1) : SmoothComomentVec.single n m₀ k.1 C k = C := by
  simp [SmoothComomentVec.single]

theorem SmoothComomentVec.single_apply_ne {N n m₀ d : ℕ} (k : Finset.Icc n m₀) (hd : d ≠ k.1)
    (C : SmoothComoment N d) : SmoothComomentVec.single n m₀ d C k = 0 := by
  simp [SmoothComomentVec.single, hd]

/-- Componentwise sum of two fluid moment vectors in $\mathcal{M}_n^{m_0}$. -/
def addFluidMomentVec {N n m₀ : ℕ} (M₁ M₂ : FluidMomentVec N n m₀) : FluidMomentVec N n m₀ :=
  fun k ↦ ⟨(M₁ k).val + (M₂ k).val, fun σ idx ↦ by
    funext q
    simp only [Pi.add_apply]
    rw [congrFun ((M₁ k).isSymmetric σ idx) q, congrFun ((M₂ k).isSymmetric σ idx) q]⟩

/-- Scalar multiplication of a fluid moment vector in $\mathcal{M}_n^{m_0}$. -/
def smulFluidMomentVec {N n m₀ : ℕ} (c : ℝ) (M : FluidMomentVec N n m₀) :
    FluidMomentVec N n m₀ :=
  fun k ↦ ⟨c • (M k).val, fun σ idx ↦ by
    funext q
    simp only [Pi.smul_apply]
    rw [congrFun ((M k).isSymmetric σ idx) q]⟩

@[simp]
theorem addFluidMomentVec_val {N n m₀ : ℕ} (M₁ M₂ : FluidMomentVec N n m₀)
    (k : Finset.Icc n m₀) (idx : Fin k.1 → Fin N) (q : ConfigSpace N) :
    (addFluidMomentVec M₁ M₂ k).val idx q = (M₁ k).val idx q + (M₂ k).val idx q := by rfl

@[simp]
theorem smulFluidMomentVec_val {N n m₀ : ℕ} (c : ℝ) (M : FluidMomentVec N n m₀)
    (k : Finset.Icc n m₀) (idx : Fin k.1 → Fin N) (q : ConfigSpace N) :
    (smulFluidMomentVec c M k).val idx q = c * (M k).val idx q := by rfl

/-- The Lebesgue integral duality pairing
$\langle \bm{M}, \bm{C} \rangle = \sum_{k=n}^{m_0} \int_Q M_{i_1 \dots i_k}(q)
C^{i_1 \dots i_k}(q)\,dq$ between $\bm{M} \in \mathcal{M}_n^{m_0}$ and
$\bm{C} \in \mathcal{C}_n^{m_0}$. -/
noncomputable def momentComomentPairing {N n m₀ : ℕ}
    (M : FluidMomentVec N n m₀) (C : SmoothComomentVec N n m₀) : ℝ :=
  ∑ k : Finset.Icc n m₀, ∫ q : ConfigSpace N, tensorContraction (M k).val (C k).val q

@[simp]
theorem momentComomentPairing_apply {N n m₀ : ℕ}
    (M : FluidMomentVec N n m₀) (C : SmoothComomentVec N n m₀) :
    momentComomentPairing M C =
      ∑ k : Finset.Icc n m₀, ∫ q : ConfigSpace N, tensorContraction (M k).val (C k).val q := by rfl

private theorem integrable_and_integral_sum_fun {N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → ConfigSpace N → ℝ} (hf : ∀ a ∈ s, Integrable (f a)) :
    Integrable (fun q : ConfigSpace N ↦ ∑ a ∈ s, f a q) ∧
      (∫ q : ConfigSpace N, ∑ a ∈ s, f a q) = ∑ a ∈ s, ∫ q : ConfigSpace N, f a q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hIntS, hEqS⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hIntA := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨hIntA.add hIntS, (integral_add hIntA hIntS).trans (by rw [hEqS])⟩

theorem momentComomentPairing_eq_integral_integrand {N n m₀ : ℕ}
    (M : FluidMomentVec N n m₀) (C : SmoothComomentVec N n m₀)
    (hInt : ∀ k : Finset.Icc n m₀, Integrable (tensorContraction (M k).val (C k).val)) :
    momentComomentPairing M C =
      ∫ q : ConfigSpace N, momentComomentPairingIntegrand M C.toFluidComomentVec q := by
  simp only [momentComomentPairing_apply, momentComomentPairingIntegrand_eq,
    SmoothComomentVec.toFluidComomentVec_val]
  exact (integrable_and_integral_sum_fun Finset.univ fun k _ ↦ hInt k).2.symm

theorem momentComomentPairing_zero_right {N n m₀ : ℕ} (M : FluidMomentVec N n m₀) :
    momentComomentPairing M 0 = 0 := by
  simp [momentComomentPairing_apply, tensorContraction_eq]

theorem momentComomentPairing_add_right {N n m₀ : ℕ} (M : FluidMomentVec N n m₀)
    (C₁ C₂ : SmoothComomentVec N n m₀)
    (h₁ : ∀ k : Finset.Icc n m₀, Integrable (tensorContraction (M k).val (C₁ k).val))
    (h₂ : ∀ k : Finset.Icc n m₀, Integrable (tensorContraction (M k).val (C₂ k).val)) :
    momentComomentPairing M (C₁ + C₂) =
      momentComomentPairing M C₁ + momentComomentPairing M C₂ := by
  simp only [momentComomentPairing_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcon : tensorContraction (M k).val ((C₁ + C₂) k).val =
      fun q ↦ tensorContraction (M k).val (C₁ k).val q +
        tensorContraction (M k).val (C₂ k).val q := by
    funext q; simp [tensorContraction_eq, mul_add, Finset.sum_add_distrib]
  rw [hcon]; exact integral_add (h₁ k) (h₂ k)

theorem momentComomentPairing_smul_right {N n m₀ : ℕ} (M : FluidMomentVec N n m₀)
    (c : ℝ) (C : SmoothComomentVec N n m₀) :
    momentComomentPairing M (c • C) = c * momentComomentPairing M C := by
  simp only [momentComomentPairing_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcon : tensorContraction (M k).val ((c • C) k).val =
      fun q ↦ c * tensorContraction (M k).val (C k).val q := by
    funext q; simp only [tensorContraction_eq, SmoothComomentVec.smul_apply,
      SmoothComoment.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcon]; exact integral_const_mul c _

theorem momentComomentPairing_add_left {N n m₀ : ℕ} (M₁ M₂ : FluidMomentVec N n m₀)
    (C : SmoothComomentVec N n m₀)
    (h₁ : ∀ k : Finset.Icc n m₀, Integrable (tensorContraction (M₁ k).val (C k).val))
    (h₂ : ∀ k : Finset.Icc n m₀, Integrable (tensorContraction (M₂ k).val (C k).val)) :
    momentComomentPairing (addFluidMomentVec M₁ M₂) C =
      momentComomentPairing M₁ C + momentComomentPairing M₂ C := by
  simp only [momentComomentPairing_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcon : tensorContraction (addFluidMomentVec M₁ M₂ k).val (C k).val =
      fun q ↦ tensorContraction (M₁ k).val (C k).val q +
        tensorContraction (M₂ k).val (C k).val q := by
    funext q; simp [tensorContraction_eq, add_mul, Finset.sum_add_distrib]
  rw [hcon]; exact integral_add (h₁ k) (h₂ k)

theorem momentComomentPairing_smul_left {N n m₀ : ℕ} (c : ℝ) (M : FluidMomentVec N n m₀)
    (C : SmoothComomentVec N n m₀) :
    momentComomentPairing (smulFluidMomentVec c M) C = c * momentComomentPairing M C := by
  simp only [momentComomentPairing_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcon : tensorContraction (smulFluidMomentVec c M k).val (C k).val =
      fun q ↦ c * tensorContraction (M k).val (C k).val q := by
    funext q; simp only [tensorContraction_eq, smulFluidMomentVec_val, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcon]; exact integral_const_mul c _

/-! ### Momentum Monomials, Polynomial Embeddings $I_{n_1}^{n_2}$, and Partial Derivatives -/

/-- Linear projection extracting momentum coordinate $p_j$ from $(q, p) \in P$. -/
def momCoordCLM {N : ℕ} (j : Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (ConfigSpace N) (ConfigSpace N))

@[simp]
theorem momCoordCLM_apply {N : ℕ} (j : Fin N) (z : PhaseSpace N) :
    momCoordCLM j z = z.2 j := by rfl

/-- Degree-$k$ momentum monomial $\prod_{a=1}^k p_{i_a}$ on phase space $P$. -/
def monomialP {N : ℕ} (k : ℕ) (idx : Fin k → Fin N) (z : PhaseSpace N) : ℝ :=
  ∏ a : Fin k, z.2 (idx a)

@[simp]
theorem monomialP_apply {N : ℕ} (k : ℕ) (idx : Fin k → Fin N) (z : PhaseSpace N) :
    monomialP k idx z = ∏ a : Fin k, z.2 (idx a) := by rfl

theorem monomialP_zero {N : ℕ} (idx : Fin 0 → Fin N) (z : PhaseSpace N) :
    monomialP 0 idx z = 1 := by
  simp [monomialP]

theorem monomialP_succ {N k : ℕ} (idx : Fin (k + 1) → Fin N) (z : PhaseSpace N) :
    monomialP (k + 1) idx z = momCoordCLM (idx 0) z * monomialP k (idx ∘ Fin.succ) z := by
  simp [monomialP, Fin.prod_univ_succ]

theorem contDiff_monomialP {N : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin N), ContDiff ℝ ∞ (monomialP k idx)
  | 0, idx => by
    have h0 : monomialP 0 idx = fun _ ↦ (1 : ℝ) := funext fun z ↦ monomialP_zero idx z
    rw [h0]
    exact contDiff_const
  | k + 1, idx => by
    have hs : monomialP (k + 1) idx =
        fun z ↦ momCoordCLM (idx 0) z * monomialP k (idx ∘ Fin.succ) z :=
      funext fun z ↦ monomialP_succ idx z
    rw [hs]
    exact (momCoordCLM (idx 0)).contDiff.mul (contDiff_monomialP k (idx ∘ Fin.succ))

theorem differentiable_monomialP {N k : ℕ} (idx : Fin k → Fin N) :
    Differentiable ℝ (monomialP k idx) :=
  (contDiff_monomialP k idx).differentiable (by simp)

theorem partialQ_monomialP {N k : ℕ} (idx : Fin k → Fin N) (z : PhaseSpace N) (I : Fin N) :
    partialQ (monomialP k idx) z I = 0 := by
  induction k with
  | zero =>
    have h0 : monomialP 0 idx = fun _ ↦ (1 : ℝ) := funext fun w ↦ monomialP_zero idx w
    rw [partialQ_eq, h0]
    simp
  | succ k ih =>
    have hfun : monomialP (k + 1) idx =
        fun w ↦ momCoordCLM (idx 0) w * monomialP k (idx ∘ Fin.succ) w :=
      funext fun w ↦ monomialP_succ idx w
    rw [partialQ_eq, hfun,
      fderiv_fun_mul (momCoordCLM (idx 0)).differentiableAt
        (differentiable_monomialP (idx ∘ Fin.succ) z)]
    simp only [add_apply, smul_apply, smul_eq_mul, (momCoordCLM (idx 0)).fderiv]
    have h0 : momCoordCLM (idx 0) (Pi.single I 1, 0) = 0 := by rfl
    have h1 : fderiv ℝ (monomialP k (idx ∘ Fin.succ)) z (Pi.single I 1, 0) = 0 :=
      ih (idx ∘ Fin.succ)
    rw [h0, h1]; ring

theorem partialP_monomialP {N : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin N) (z : PhaseSpace N) (I : Fin N),
      partialP (monomialP k idx) z I =
        match k with
        | 0 => 0
        | m + 1 =>
            ∑ r : Fin (m + 1),
              (if idx r = I then (1 : ℝ) else 0) * monomialP m (idx ∘ r.succAbove) z
  | 0, idx, z, _ => by
    have h0 : monomialP 0 idx = fun _ ↦ (1 : ℝ) := funext fun w ↦ monomialP_zero idx w
    rw [partialP_eq, h0]
    simp
  | m + 1, idx, z, I => by
    have hfun : monomialP (m + 1) idx =
        fun w ↦ momCoordCLM (idx 0) w * monomialP m (idx ∘ Fin.succ) w :=
      funext fun w ↦ monomialP_succ idx w
    rw [partialP_eq, hfun,
      fderiv_fun_mul (momCoordCLM (idx 0)).differentiableAt
        (differentiable_monomialP (idx ∘ Fin.succ) z)]
    simp only [add_apply, smul_apply, smul_eq_mul, (momCoordCLM (idx 0)).fderiv]
    have h0 : momCoordCLM (idx 0) (0, Pi.single I 1) = if idx 0 = I then 1 else 0 := by
      change (Pi.single I (1 : ℝ) : ConfigSpace N) (idx 0) = _; rw [Pi.single_apply]
    have ih := partialP_monomialP m (idx ∘ Fin.succ) z I
    rw [partialP_eq] at ih
    rw [h0, ih, Fin.sum_univ_succ, Fin.succAbove_zero]
    cases m with
    | zero => simp [momCoordCLM_apply]
    | succ m' =>
      have htail :
          z.2 (idx 0) *
              (∑ r : Fin (m' + 1),
                (if (idx ∘ Fin.succ) r = I then (1 : ℝ) else 0) *
                  monomialP m' ((idx ∘ Fin.succ) ∘ r.succAbove) z) =
            ∑ r : Fin (m' + 1),
              (if idx r.succ = I then (1 : ℝ) else 0) *
                monomialP (m' + 1) (idx ∘ r.succ.succAbove) z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr0 : r.succ.succAbove (0 : Fin (m' + 1)) = (0 : Fin (m' + 2)) :=
          Fin.succAbove_of_castSucc_lt r.succ 0 (Fin.lt_def.mpr (Nat.zero_lt_succ _))
        have hcomp : (idx ∘ r.succ.succAbove) ∘ Fin.succ = (idx ∘ Fin.succ) ∘ r.succAbove := by
          funext j
          change idx (r.succ.succAbove j.succ) = idx (r.succAbove j).succ
          rw [Fin.succ_succAbove_succ]
        have hprod : monomialP (m' + 1) (idx ∘ r.succ.succAbove) z =
            z.2 (idx 0) * monomialP m' ((idx ∘ Fin.succ) ∘ r.succAbove) z := by
          rw [monomialP_succ, momCoordCLM_apply, Function.comp_apply, hr0, hcomp]
        simp only [hprod, Function.comp_apply]
        ring
      simp only [momCoordCLM_apply] at *
      linarith

/-- Homogeneous degree-$k$ momentum polynomial
$c(q, p) = \sum_{i_1,\dots,i_k} p_{i_1}\dots p_{i_k} C^{i_1\dots i_k}(q) \in C(P)$
associated with a smooth degree-$k$ comoment $C \in \mathcal{C}_k^k$. -/
noncomputable def homogMomPoly {N k : ℕ} (C : SmoothComoment N k) : PhaseSpaceFunc N :=
  PhaseSpaceFunc.ofContDiff
    (fun z ↦ ∑ idx : Fin k → Fin N, monomialP k idx z * C idx z.1)
    (ContDiff.sum fun idx _ ↦
      (contDiff_monomialP k idx).mul ((C.contDiff idx).comp contDiff_fst))

@[simp]
theorem homogMomPoly_apply {N k : ℕ} (C : SmoothComoment N k) (z : PhaseSpace N) :
    homogMomPoly C z = ∑ idx : Fin k → Fin N, (∏ a : Fin k, z.2 (idx a)) * C idx z.1 := by
  rw [homogMomPoly, PhaseSpaceFunc.ofContDiff_apply]
  simp only [monomialP_apply]

theorem homogMomPoly_apply_monomialP {N k : ℕ} (C : SmoothComoment N k) (z : PhaseSpace N) :
    homogMomPoly C z = ∑ idx : Fin k → Fin N, monomialP k idx z * C idx z.1 :=
  homogMomPoly_apply C z

@[simp]
theorem homogMomPoly_zero {N k : ℕ} : homogMomPoly (0 : SmoothComoment N k) = 0 := by
  ext z; simp

theorem homogMomPoly_add {N k : ℕ} (C₁ C₂ : SmoothComoment N k) :
    homogMomPoly (C₁ + C₂) = homogMomPoly C₁ + homogMomPoly C₂ := by
  ext z; simp [mul_add, Finset.sum_add_distrib]

theorem homogMomPoly_smul {N k : ℕ} (c : ℝ) (C : SmoothComoment N k) :
    homogMomPoly (c • C) = c • homogMomPoly C := by
  ext z; simp only [homogMomPoly_apply, SmoothComoment.smul_apply, PhaseSpaceFunc.smul_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem homogMomPoly_zero_p_of_pos {N k : ℕ} (hk : 1 ≤ k) (C : SmoothComoment N k)
    (q : ConfigSpace N) : homogMomPoly C (q, 0) = 0 := by
  simp only [homogMomPoly_apply]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl, zero_mul]

/-- The momentum polynomial embedding $I_{n_1}^{n_2} : \mathcal{C}_{n_1}^{n_2} \toₗ[\mathbb{R}]
C(P)$ sending $\bm{C}$ to $\sum_{k=n_1}^{n_2} p_{i_1}\dots p_{i_k} C^{i_1\dots i_k}(q)$. -/
noncomputable def momPolyEmbed {N : ℕ} (n₁ n₂ : ℕ) :
    SmoothComomentVec N n₁ n₂ →ₗ[ℝ] PhaseSpaceFunc N where
  toFun C := ∑ k : Finset.Icc n₁ n₂, homogMomPoly (C k)
  map_add' C₁ C₂ := by
    simp only [SmoothComomentVec.add_apply, homogMomPoly_add, Finset.sum_add_distrib]
  map_smul' c C := by
    simp only [SmoothComomentVec.smul_apply, homogMomPoly_smul, RingHom.id_apply, Finset.smul_sum]

@[simp]
theorem momPolyEmbed_apply {N : ℕ} (n₁ n₂ : ℕ) (C : SmoothComomentVec N n₁ n₂)
    (z : PhaseSpace N) :
    momPolyEmbed n₁ n₂ C z =
      ∑ k : Finset.Icc n₁ n₂,
        ∑ idx : Fin k.1 → Fin N, (∏ a : Fin k.1, z.2 (idx a)) * C k idx z.1 := by
  change (∑ k : Finset.Icc n₁ n₂, homogMomPoly (C k)) z = _
  rw [phaseSpaceFunc_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ homogMomPoly_apply (C k) z

theorem momPolyEmbed_eq_sum {N : ℕ} (n₁ n₂ : ℕ) (C : SmoothComomentVec N n₁ n₂) :
    momPolyEmbed n₁ n₂ C = ∑ k : Finset.Icc n₁ n₂, homogMomPoly (C k) := by rfl

theorem momPolyEmbed_mem_isostatic {N n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (C : SmoothComomentVec N n₁ n₂) :
    momPolyEmbed n₁ n₂ C ∈ isostaticPhaseSubalgebra N := by
  rw [mem_isostaticPhaseSubalgebra_iff]
  intro q
  rw [momPolyEmbed_eq_sum, phaseSpaceFunc_sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦
    homogMomPoly_zero_p_of_pos (le_trans hn₁ (Finset.mem_Icc.mp k.2).1) (C k) q

/-- The momentum polynomial embedding $I_1^{m_0} : \mathcal{C}_1^{m_0} \toₗ[\mathbb{R}]
C_{\mathfrak{s}}(P)$ into the isostatic Lie subalgebra $C_{\mathfrak{s}}(P)$. -/
noncomputable def momPolyEmbedIsostatic {N : ℕ} (m₀ : ℕ) :
    SmoothComomentVec N 1 m₀ →ₗ[ℝ] isostaticPhaseSubalgebra N where
  toFun C := ⟨momPolyEmbed 1 m₀ C, momPolyEmbed_mem_isostatic le_rfl C⟩
  map_add' C₁ C₂ := Subtype.ext (map_add (momPolyEmbed 1 m₀) C₁ C₂)
  map_smul' c C := Subtype.ext (map_smul (momPolyEmbed 1 m₀) c C)

@[simp]
theorem coe_momPolyEmbedIsostatic {N : ℕ} (m₀ : ℕ) (C : SmoothComomentVec N 1 m₀) :
    (momPolyEmbedIsostatic m₀ C : PhaseSpaceFunc N) = momPolyEmbed 1 m₀ C := by rfl

/-- Contract the leading index of a degree-$(k + 1)$ smooth comoment with coordinate index $I$. -/
def contractComomentFirst {N k : ℕ} (C : SmoothComoment N (k + 1)) (I : Fin N) :
    SmoothComoment N k where
  val idx q := C (Fin.cons I idx) q
  isSymmetric σ idx := by
    funext q
    dsimp only
    let σ' : Equiv.Perm (Fin (k + 1)) := Equiv.Perm.decomposeFin.symm (0, σ)
    have hcons : Fin.cons I (idx ∘ σ) = (Fin.cons I idx) ∘ σ' := by
      funext a; exact Fin.cases (by simp [σ']) (fun b ↦ by simp [σ']) a
    rw [hcons]; exact congrFun (C.symm σ' (Fin.cons I idx)) q
  smooth idx := C.contDiff (Fin.cons I idx)

@[simp]
theorem contractComomentFirst_apply {N k : ℕ} (C : SmoothComoment N (k + 1)) (I : Fin N)
    (idx : Fin k → Fin N) (q : ConfigSpace N) :
    contractComomentFirst C I idx q = C (Fin.cons I idx) q := by rfl

theorem partialQ_homogMomPoly {N k : ℕ} (C : SmoothComoment N k) (z : PhaseSpace N) (I : Fin N) :
    partialQ (homogMomPoly C) z I =
      ∑ idx : Fin k → Fin N, monomialP k idx z * spatialPartial I (C idx) z.1 := by
  rw [partialQ_eq]
  have hc (idx : Fin k → Fin N) : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ C idx w.1) z :=
    ((C.contDiff idx).comp contDiff_fst).differentiable (by simp) z
  have hfun : (homogMomPoly C : PhaseSpace N → ℝ) =
      fun w : PhaseSpace N ↦ ∑ idx : Fin k → Fin N, monomialP k idx w * C idx w.1 :=
    funext fun w ↦ homogMomPoly_apply_monomialP C w
  rw [hfun, fderiv_fun_sum fun idx _ ↦ (differentiable_monomialP idx z).fun_mul (hc idx),
    sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [fderiv_fun_mul (differentiable_monomialP idx z) (hc idx), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hm0 : fderiv ℝ (monomialP k idx) z (Pi.single I 1, 0) = 0 := partialQ_monomialP idx z I
  have hcq : fderiv ℝ (fun w : PhaseSpace N ↦ C idx w.1) z (Pi.single I 1, 0) =
      spatialPartial I (C idx) z.1 := by
    change fderiv ℝ ((C idx) ∘ Prod.fst) z (Pi.single I 1, 0) = _
    rw [fderiv_comp z ((C.contDiff idx).differentiable (by simp) z.1) differentiableAt_fst,
      fderiv_fst]; rfl
  rw [hm0, hcq]; ring

theorem partialP_homogMomPoly_zero {N : ℕ} (C : SmoothComoment N 0) (z : PhaseSpace N)
    (I : Fin N) : partialP (homogMomPoly C) z I = 0 := by
  rw [partialP_eq]
  have hfun : (homogMomPoly C : PhaseSpace N → ℝ) = fun w ↦ C default w.1 := by
    funext w; simp [homogMomPoly_apply]
  rw [hfun]
  change fderiv ℝ ((C default) ∘ Prod.fst) z (0, Pi.single I 1) = 0
  rw [fderiv_comp z ((C.contDiff default).differentiable (by simp) z.1) differentiableAt_fst,
    fderiv_fst]; simp

theorem partialP_homogMomPoly_succ {N k : ℕ} (C : SmoothComoment N (k + 1))
    (z : PhaseSpace N) (I : Fin N) :
    partialP (homogMomPoly C) z I =
      ((k + 1 : ℕ) : ℝ) * homogMomPoly (contractComomentFirst C I) z := by
  rw [partialP_eq]
  have hc (idx : Fin (k + 1) → Fin N) :
      DifferentiableAt ℝ (fun w : PhaseSpace N ↦ C idx w.1) z :=
    ((C.contDiff idx).comp contDiff_fst).differentiable (by simp) z
  have hfun : (homogMomPoly C : PhaseSpace N → ℝ) =
      fun w : PhaseSpace N ↦ ∑ idx : Fin (k + 1) → Fin N, monomialP (k + 1) idx w * C idx w.1 :=
    funext fun w ↦ homogMomPoly_apply_monomialP C w
  rw [hfun, fderiv_fun_sum fun idx _ ↦ (differentiable_monomialP idx z).fun_mul (hc idx),
    sum_apply]
  have hterm (idx : Fin (k + 1) → Fin N) :
      fderiv ℝ (fun w : PhaseSpace N ↦ monomialP (k + 1) idx w * C idx w.1) z (0, Pi.single I 1) =
        partialP (monomialP (k + 1) idx) z I * C idx z.1 := by
    rw [fderiv_fun_mul (differentiable_monomialP idx z) (hc idx), add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul]
    have hcp : fderiv ℝ (fun w : PhaseSpace N ↦ C idx w.1) z (0, Pi.single I 1) = 0 := by
      change fderiv ℝ ((C idx) ∘ Prod.fst) z (0, Pi.single I 1) = 0
      rw [fderiv_comp z ((C.contDiff idx).differentiable (by simp) z.1) differentiableAt_fst,
        fderiv_fst]; simp
    rw [hcp, ← partialP_eq]; ring
  simp_rw [hterm, partialP_monomialP (k + 1), Finset.sum_mul]
  rw [Finset.sum_comm]
  have hr (r : Fin (k + 1)) :
      (∑ x : Fin (k + 1) → Fin N,
          (if x r = I then (1 : ℝ) else 0) * monomialP k (x ∘ r.succAbove) z * C x z.1) =
        homogMomPoly (contractComomentFirst C I) z := by
    let ePerm : (Fin (k + 1) → Fin N) ≃ (Fin (k + 1) → Fin N) :=
      Equiv.arrowCongr r.cycleRange.symm (Equiv.refl (Fin N))
    rw [← Equiv.sum_comp ePerm]
    have hsimp (x : Fin (k + 1) → Fin N) :
        (if ePerm x r = I then (1 : ℝ) else 0) *
            monomialP k (ePerm x ∘ r.succAbove) z * C (ePerm x) z.1 =
          (if x 0 = I then (1 : ℝ) else 0) * monomialP k (x ∘ Fin.succ) z * C x z.1 := by
      have h1 : ePerm x r = x 0 := congrArg x (Fin.cycleRange_self r)
      have h2 : ePerm x ∘ r.succAbove = x ∘ Fin.succ :=
        funext fun j ↦ congrArg x (Fin.cycleRange_succAbove r j)
      have h3 : C (ePerm x) z.1 = C x z.1 := congrFun (C.symm r.cycleRange x) z.1
      rw [h1, h2, h3]
    simp_rw [hsimp]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Fin N)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero]
    have hsucc (i₀ : Fin N) (idx' : Fin k → Fin N) : (Fin.cons i₀ idx') ∘ Fin.succ = idx' :=
      funext fun j ↦ by simp
    simp_rw [hsucc, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [contractComomentFirst_apply]
  simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Iterated Momentum Partial Derivatives and Weighted Taylor Projection $\Pi_{m_0}$ -/

/-- Iterated momentum partial derivative $\partial^k_{p_{i_1}\dots p_{i_k}} s(z)$ of a phase-space
function $s : P \to \mathbb{R}$ along indices `idx : Fin k → Fin N`. -/
noncomputable def momIteratedPartial {N : ℕ} :
    (k : ℕ) → (PhaseSpace N → ℝ) → (Fin k → Fin N) → PhaseSpace N → ℝ
  | 0, s, _, z => s z
  | k + 1, s, idx, z =>
      momIteratedPartial k (fun w ↦ partialP s w (idx 0)) (idx ∘ Fin.succ) z

@[simp]
theorem momIteratedPartial_zero {N : ℕ} (s : PhaseSpace N → ℝ) (idx : Fin 0 → Fin N)
    (z : PhaseSpace N) : momIteratedPartial 0 s idx z = s z := by rfl

@[simp]
theorem momIteratedPartial_succ {N k : ℕ} (s : PhaseSpace N → ℝ) (idx : Fin (k + 1) → Fin N)
    (z : PhaseSpace N) :
    momIteratedPartial (k + 1) s idx z =
      momIteratedPartial k (fun w ↦ partialP s w (idx 0)) (idx ∘ Fin.succ) z := by rfl

theorem contDiff_momIteratedPartial {N : ℕ} :
    ∀ (k : ℕ) {s : PhaseSpace N → ℝ}, ContDiff ℝ ∞ s →
      ∀ idx : Fin k → Fin N, ContDiff ℝ ∞ (momIteratedPartial k s idx)
  | 0, _, hs, _ => hs
  | k + 1, _, hs, idx =>
      contDiff_momIteratedPartial k (contDiff_fderiv_const hs (0, Pi.single (idx 0) 1))
        (idx ∘ Fin.succ)

theorem momIteratedPartial_zero_fn {N : ℕ} :
    ∀ (k : ℕ) (idx : Fin k → Fin N) (z : PhaseSpace N),
      momIteratedPartial k (0 : PhaseSpace N → ℝ) idx z = 0
  | 0, _, _ => rfl
  | k + 1, idx, z => by
      have h0 : (fun w : PhaseSpace N ↦ partialP (0 : PhaseSpace N → ℝ) w (idx 0)) = 0 := by
        funext w; simp
      rw [momIteratedPartial_succ, h0]
      exact momIteratedPartial_zero_fn k (idx ∘ Fin.succ) z

theorem momIteratedPartial_add {N : ℕ} :
    ∀ (k : ℕ) {f g : PhaseSpace N → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∀ (idx : Fin k → Fin N) (z : PhaseSpace N),
        momIteratedPartial k (fun w ↦ f w + g w) idx z =
          momIteratedPartial k f idx z + momIteratedPartial k g idx z
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, f, g, hf, hg, idx, z => by
      have hfg : (fun w ↦ partialP (fun u ↦ f u + g u) w (idx 0)) =
          fun w ↦ partialP f w (idx 0) + partialP g w (idx 0) := by
        funext w; change fderiv ℝ (f + g) w (0, Pi.single (idx 0) 1) = _
        rw [fderiv_add (hf.differentiable (by simp) w) (hg.differentiable (by simp) w)]; rfl
      rw [momIteratedPartial_succ, hfg]
      exact momIteratedPartial_add k (contDiff_fderiv_const hf (0, Pi.single (idx 0) 1))
        (contDiff_fderiv_const hg (0, Pi.single (idx 0) 1)) (idx ∘ Fin.succ) z

theorem momIteratedPartial_smul {N : ℕ} :
    ∀ (k : ℕ) (c : ℝ) {f : PhaseSpace N → ℝ}, ContDiff ℝ ∞ f →
      ∀ (idx : Fin k → Fin N) (z : PhaseSpace N),
        momIteratedPartial k (fun w ↦ c * f w) idx z = c * momIteratedPartial k f idx z
  | 0, _, _, _, _, _ => rfl
  | k + 1, c, f, hf, idx, z => by
      have hcf : (fun w ↦ partialP (fun u ↦ c * f u) w (idx 0)) =
          fun w ↦ c * partialP f w (idx 0) := by
        funext w; change fderiv ℝ (c • f) w (0, Pi.single (idx 0) 1) = _
        rw [fderiv_const_smul (hf.differentiable (by simp) w)]; rfl
      rw [momIteratedPartial_succ, hcf]
      exact momIteratedPartial_smul k c
        (contDiff_fderiv_const hf (0, Pi.single (idx 0) 1)) (idx ∘ Fin.succ) z

theorem momIteratedPartial_sub {N : ℕ} (k : ℕ) {f g : PhaseSpace N → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (idx : Fin k → Fin N) (z : PhaseSpace N) :
    momIteratedPartial k (fun w ↦ f w - g w) idx z =
      momIteratedPartial k f idx z - momIteratedPartial k g idx z := by
  have hsub : (fun w ↦ f w - g w) = fun w ↦ f w + (-1 : ℝ) * g w := funext fun _ ↦ by ring
  rw [hsub, momIteratedPartial_add k hf (contDiff_const.mul hg), momIteratedPartial_smul k (-1) hg]
  ring

theorem momIteratedPartial_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (k : ℕ)
    {f : ι → PhaseSpace N → ℝ} (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a))
    (idx : Fin k → Fin N) (z : PhaseSpace N) :
    momIteratedPartial k (fun w ↦ ∑ a ∈ s, f a w) idx z =
      ∑ a ∈ s, momIteratedPartial k (f a) idx z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change momIteratedPartial k (0 : PhaseSpace N → ℝ) idx z = 0
    rw [momIteratedPartial_zero_fn]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [momIteratedPartial_add k (hf a (Finset.mem_insert_self a s))
      (ContDiff.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

theorem momIteratedPartial_partialQ_comm {N : ℕ} :
    ∀ (k : ℕ) {s : PhaseSpace N → ℝ}, ContDiff ℝ ∞ s →
      ∀ (i : Fin N) (idx : Fin k → Fin N) (z : PhaseSpace N),
        momIteratedPartial k (fun w ↦ partialQ s w i) idx z =
          partialQ (momIteratedPartial k s idx) z i
  | 0, _, _, _, _, _ => rfl
  | k + 1, s, hs, i, idx, z => by
      have hcomm : (fun w ↦ partialP (fun u ↦ partialQ s u i) w (idx 0)) =
          fun w ↦ partialQ (fun u ↦ partialP s u (idx 0)) w i :=
        funext fun w ↦ fderiv_fderiv_comm hs w (Pi.single i 1, 0) (0, Pi.single (idx 0) 1)
      rw [momIteratedPartial_succ, hcomm]
      exact momIteratedPartial_partialQ_comm k
        (contDiff_fderiv_const hs (0, Pi.single (idx 0) 1)) i (idx ∘ Fin.succ) z

private theorem momIteratedPartial_swap01 {N k : ℕ} {s : PhaseSpace N → ℝ} (hs : ContDiff ℝ ∞ s)
    (idx : Fin (k + 2) → Fin N) (z : PhaseSpace N) :
    momIteratedPartial (k + 2) s (idx ∘ Equiv.swap 0 1) z =
      momIteratedPartial (k + 2) s idx z := by
  simp only [momIteratedPartial_succ]
  have h1 : (idx ∘ Equiv.swap 0 1) 0 = idx 1 := by simp
  have h2 : ((idx ∘ Equiv.swap 0 1) ∘ Fin.succ) 0 = idx 0 := by
    change idx (Equiv.swap 0 1 (1 : Fin (k + 2))) = idx 0; simp
  have h3 : ((idx ∘ Equiv.swap 0 1) ∘ Fin.succ) ∘ Fin.succ = (idx ∘ Fin.succ) ∘ Fin.succ := by
    funext a; change idx (Equiv.swap 0 1 a.succ.succ) = idx a.succ.succ
    exact congrArg idx (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h ↦ Fin.succ_ne_zero a (Fin.succ_injective _ h)))
  have hcomm : (fun w ↦ partialP (fun u ↦ partialP s u ((idx ∘ Equiv.swap 0 1) 0)) w
      (((idx ∘ Equiv.swap 0 1) ∘ Fin.succ) 0)) =
      fun w ↦ partialP (fun u ↦ partialP s u (idx 0)) w (idx 1) := by
    funext w; rw [h1, h2]
    exact fderiv_fderiv_comm hs w (0, Pi.single (idx 1) 1) (0, Pi.single (idx 0) 1)
  rw [hcomm, h3]
  rfl

/-- Symmetry of iterated momentum partial derivatives in the multi-index `idx : Fin k → Fin N`
for any $C^\infty$ phase-space function $s$. -/
theorem isSymmetricTensor_momIteratedPartial {N : ℕ} :
    ∀ (k : ℕ) {s : PhaseSpace N → ℝ}, ContDiff ℝ ∞ s →
      ∀ (z : PhaseSpace N),
        IsSymmetricTensor (fun idx : Fin k → Fin N ↦ momIteratedPartial k s idx z)
  | 0, _, _, _, σ, idx => by rw [Subsingleton.elim (idx ∘ σ) idx]
  | 1, _, _, _, σ, idx => by rw [Subsingleton.elim σ 1]; rfl
  | k + 2, s, hs, z, σ, idx => by
      have hfix0 : ∀ (τ : Equiv.Perm (Fin (k + 2))), τ 0 = 0 →
          ∀ (j : Fin (k + 2) → Fin N),
            momIteratedPartial (k + 2) s (j ∘ τ) z = momIteratedPartial (k + 2) s j z := by
        intro τ hτ0 j
        obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective τ
        have hp0 : p = 0 := by simpa using hτ0
        subst hp0
        simp only [momIteratedPartial_succ]
        have hz : (j ∘ Equiv.Perm.decomposeFin.symm (0, e)) 0 = j 0 := by simp
        have hs' : (j ∘ Equiv.Perm.decomposeFin.symm (0, e)) ∘ Fin.succ =
            (j ∘ Fin.succ) ∘ e := funext fun x ↦ by simp
        rw [hz, hs']
        exact isSymmetricTensor_momIteratedPartial (k + 1)
          (contDiff_fderiv_const hs (0, Pi.single (j 0) 1)) z e (j ∘ Fin.succ)
      have hswap0 : ∀ (p : Fin (k + 2)) (j : Fin (k + 2) → Fin N),
          momIteratedPartial (k + 2) s (j ∘ Equiv.swap 0 p) z =
            momIteratedPartial (k + 2) s j z := by
        intro p j
        by_cases hp0 : p = 0
        · subst hp0; simp
        · by_cases hp1 : p = 1
          · subst hp1; exact momIteratedPartial_swap01 hs j z
          · have h01 : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
            have h10 : (1 : Fin (k + 2)) ≠ 0 := h01.symm
            have hdecomp : Equiv.swap 0 p =
                Equiv.swap 1 p * Equiv.swap 0 1 * Equiv.swap 1 p := by
              ext x; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
              by_cases hx0 : x = 0
              · subst hx0; rw [Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hp0),
                  Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left]
              · by_cases hx1 : x = 1
                · subst hx1; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp0 hp1,
                    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 (Ne.symm hp1)]
                · by_cases hxp : x = p
                  · subst hxp
                    rw [Equiv.swap_apply_right 0 x, Equiv.swap_apply_right 1 x,
                      Equiv.swap_apply_right 0 1, Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hp0)]
                  · rw [Equiv.swap_apply_of_ne_of_ne hx1 hxp, Equiv.swap_apply_of_ne_of_ne hx0 hx1,
                      Equiv.swap_apply_of_ne_of_ne hx1 hxp, Equiv.swap_apply_of_ne_of_ne hx0 hxp]
            have h1p_fix : (Equiv.swap 1 p : Equiv.Perm (Fin (k + 2))) 0 = 0 :=
              Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hp0)
            rw [hdecomp]
            change momIteratedPartial (k + 2) s
              (((j ∘ Equiv.swap 1 p) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 p) z = _
            rw [hfix0 _ h1p_fix, momIteratedPartial_swap01 hs, hfix0 _ h1p_fix]
      let τ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 (σ 0) * σ
      have hσ_eq : idx ∘ σ = (idx ∘ Equiv.swap 0 (σ 0)) ∘ τ := funext fun x ↦ by simp [τ]
      dsimp only
      rw [hσ_eq, hfix0 τ (by simp [τ]), hswap0 (σ 0) idx]

theorem momIteratedPartial_homogMomPoly_zero_p {N : ℕ} :
    ∀ (d k : ℕ) (C : SmoothComoment N k) (idx : Fin d → Fin N) (q : ConfigSpace N),
      momIteratedPartial d (homogMomPoly C) idx (q, 0) =
        if h : k = d then (d.factorial : ℝ) * C.castDeg h idx q else 0
  | 0, 0, C, idx, q => by
      simp [homogMomPoly_apply, Subsingleton.elim (default : Fin 0 → Fin N) idx]
  | 0, k + 1, C, idx, q => by simp [homogMomPoly_zero_p_of_pos (Nat.succ_pos k) C q]
  | d + 1, 0, C, idx, q => by
      have h0 : (fun w ↦ partialP (homogMomPoly C) w (idx 0)) = 0 :=
        funext fun w ↦ partialP_homogMomPoly_zero C w (idx 0)
      simp [momIteratedPartial_succ, h0, momIteratedPartial_zero_fn]
  | d + 1, k + 1, C, idx, q => by
      have hp : (fun w ↦ partialP (homogMomPoly C) w (idx 0)) =
          fun w ↦ ((k + 1 : ℕ) : ℝ) * homogMomPoly (contractComomentFirst C (idx 0)) w :=
        funext fun w ↦ partialP_homogMomPoly_succ C w (idx 0)
      rw [momIteratedPartial_succ, hp,
        momIteratedPartial_smul d ((k + 1 : ℕ) : ℝ)
          (homogMomPoly (contractComomentFirst C (idx 0))).smooth,
        momIteratedPartial_homogMomPoly_zero_p d k (contractComomentFirst C (idx 0))
          (idx ∘ Fin.succ) q]
      by_cases hkd : k = d
      · subst hkd
        simp only [↓reduceDIte, Nat.factorial_succ, SmoothComoment.castDeg_rfl]
        have htail : idx ∘ Fin.succ = Fin.tail idx := rfl
        have hcons : contractComomentFirst C (idx 0) (idx ∘ Fin.succ) q = C idx q := by
          rw [contractComomentFirst_apply, htail, Fin.cons_self_tail idx]
        rw [hcons]; push_cast; ring
      · simp [hkd]

/-- Degree-$k$ Taylor comoment $\frac{1}{k!} \partial^k_{p_{i_1}\dots p_{i_k}} s(q, 0) \in
\mathcal{C}_k^k$ of a smooth phase-space function $s \in C(P)$ at $p = 0$. -/
noncomputable def momTaylorComoment {N : ℕ} (k : ℕ) (s : PhaseSpaceFunc N) :
    SmoothComoment N k where
  val idx q := (k.factorial : ℝ)⁻¹ * momIteratedPartial k s idx (q, 0)
  isSymmetric σ idx := by
    funext q
    dsimp only
    congr 1
    exact isSymmetricTensor_momIteratedPartial k s.smooth (q, 0) σ idx
  smooth idx :=
    (contDiff_const (c := (k.factorial : ℝ)⁻¹)).mul
      ((contDiff_momIteratedPartial k s.smooth idx).comp
        ((contDiff_id (E := ConfigSpace N)).prodMk (contDiff_const (c := (0 : ConfigSpace N)))))

@[simp]
theorem momTaylorComoment_apply {N : ℕ} (k : ℕ) (s : PhaseSpaceFunc N)
    (idx : Fin k → Fin N) (q : ConfigSpace N) :
    momTaylorComoment k s idx q =
      (k.factorial : ℝ)⁻¹ * momIteratedPartial k s idx (q, 0) := by rfl

/-- Weighted momentum Taylor coefficient extraction map $\Pi_{m_0} : C_{\mathfrak{s}}(P)
\toₗ[\mathbb{R}] \mathcal{C}_1^{m_0}$ assigning to $s \in C_{\mathfrak{s}}(P)$ its momentum
Taylor coefficients of degrees $1 \le k \le m_0$ at $p = 0$. -/
noncomputable def momTaylorExtract {N : ℕ} (m₀ : ℕ) :
    isostaticPhaseSubalgebra N →ₗ[ℝ] SmoothComomentVec N 1 m₀ where
  toFun s := ⟨fun k ↦ momTaylorComoment k.1 s.1⟩
  map_add' s₁ s₂ := by
    ext k idx q
    change (k.1.factorial : ℝ)⁻¹ *
        momIteratedPartial k.1 (fun w ↦ s₁.1 w + s₂.1 w) idx (q, 0) =
      (k.1.factorial : ℝ)⁻¹ * momIteratedPartial k.1 s₁.1 idx (q, 0) +
        (k.1.factorial : ℝ)⁻¹ * momIteratedPartial k.1 s₂.1 idx (q, 0)
    rw [momIteratedPartial_add k.1 s₁.1.smooth s₂.1.smooth, mul_add]
  map_smul' c s := by
    ext k idx q
    change (k.1.factorial : ℝ)⁻¹ * momIteratedPartial k.1 (fun w ↦ c * s.1 w) idx (q, 0) =
      c * ((k.1.factorial : ℝ)⁻¹ * momIteratedPartial k.1 s.1 idx (q, 0))
    rw [momIteratedPartial_smul k.1 c s.1.smooth, mul_left_comm]

@[simp]
theorem momTaylorExtract_apply {N : ℕ} (m₀ : ℕ) (s : isostaticPhaseSubalgebra N)
    (k : Finset.Icc 1 m₀) (idx : Fin k.1 → Fin N) (q : ConfigSpace N) :
    momTaylorExtract m₀ s k idx q =
      (k.1.factorial : ℝ)⁻¹ * momIteratedPartial k.1 s.1 idx (q, 0) := by rfl

theorem momTaylorComoment_homogMomPoly {N d k : ℕ} (C : SmoothComoment N k) :
    momTaylorComoment d (homogMomPoly C) = if h : k = d then C.castDeg h else 0 := by
  ext idx q
  rw [momTaylorComoment_apply, momIteratedPartial_homogMomPoly_zero_p]
  split_ifs with h
  · have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  · simp

theorem momTaylorComoment_momPolyEmbed {N n₁ n₂ : ℕ} (C : SmoothComomentVec N n₁ n₂)
    (d : Finset.Icc n₁ n₂) :
    momTaylorComoment d.1 (momPolyEmbed n₁ n₂ C) = C d := by
  ext idx q
  rw [momTaylorComoment_apply]
  have hcoe : (momPolyEmbed n₁ n₂ C : PhaseSpace N → ℝ) =
      fun w ↦ ∑ k : Finset.Icc n₁ n₂, homogMomPoly (C k) w :=
    funext fun w ↦ by rw [momPolyEmbed_eq_sum, phaseSpaceFunc_sum_apply]
  rw [hcoe, momIteratedPartial_finset_sum Finset.univ d.1
    (fun k _ ↦ (homogMomPoly (C k)).smooth) idx (q, 0), Finset.mul_sum]
  have hterm (k : Finset.Icc n₁ n₂) :
      (d.1.factorial : ℝ)⁻¹ * momIteratedPartial d.1 (homogMomPoly (C k)) idx (q, 0) =
        if k = d then C d idx q else 0 := by
    have h := congrFun (congrFun
      (congrArg SmoothComoment.val (momTaylorComoment_homogMomPoly (d := d.1) (C k))) idx) q
    rw [momTaylorComoment_apply] at h
    rw [h]
    by_cases hkd : k = d
    · subst hkd; simp
    · have hkval : k.1 ≠ d.1 := fun hv ↦ hkd (Subtype.ext hv)
      simp [hkd, hkval]
  simp_rw [hterm]; simp

/-- Fundamental left-inverse identity $\Pi_{m_0}(I_1^{m_0}(\bm{C})) = \bm{C}$. -/
@[simp]
theorem momTaylorExtract_momPolyEmbed {N : ℕ} (m₀ : ℕ) (C : SmoothComomentVec N 1 m₀) :
    momTaylorExtract m₀ (momPolyEmbedIsostatic m₀ C) = C := by
  ext d idx q
  exact congrFun (congrFun (congrArg SmoothComoment.val (momTaylorComoment_momPolyEmbed C d)) idx) q

theorem momPolyEmbedIsostatic_injective {N : ℕ} (m₀ : ℕ) :
    Function.Injective (momPolyEmbedIsostatic (N := N) m₀) :=
  Function.LeftInverse.injective (momTaylorExtract_momPolyEmbed m₀)

theorem momTaylorExtract_surjective {N : ℕ} (m₀ : ℕ) :
    Function.Surjective (momTaylorExtract (N := N) m₀) :=
  Function.RightInverse.surjective (momTaylorExtract_momPolyEmbed m₀)

theorem momPolyEmbed_injective {N : ℕ} (n₁ n₂ : ℕ) :
    Function.Injective (momPolyEmbed (N := N) n₁ n₂) := by
  intro C₁ C₂ h
  ext d idx q
  have hd := congrArg (fun s ↦ momTaylorComoment d.1 s idx q) h
  rwa [momTaylorComoment_momPolyEmbed C₁ d, momTaylorComoment_momPolyEmbed C₂ d] at hd

end Papers.arxiv_2308_02733
end
