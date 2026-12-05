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

public import Papers.arxiv_2308_02733.ContactomorphismGroup
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Tactic

/-!
# Infinitesimal Contactomorphism Lie Algebra $\mathfrak{g}$, Adjoint Action, and Subalgebras

This module formalizes the Lie-algebraic structure of infinitesimal contactomorphisms in Section 2
of J. W. Burby, *Variable-moment fluid closures with Hamiltonian structure* (`arXiv:2308.02733v1`).
It establishes the Lie algebra $\mathfrak{g} = T_e G$ of pairs $(X, \Sigma)$ satisfying
$d\Sigma + \mathcal{L}_X\vartheta = 0$, its Lie algebra isomorphism $I_{\mathfrak{g}} :
\mathfrak{g} \simeq_{\mathrm{Lie}} C(P)$, the adjoint action $\mathrm{Ad}_g$ (Eq. 211) and
equivariance Eq. (227), the abelian fiber-translation Lie subalgebra $\mathfrak{b}$, and the
isostatic Lie subalgebra $\mathfrak{s}$ (including the zero-section tangency equivalence).
Direct sums, duals, coadjoint actions, Section 3 Scovel-Weinstein maps, and Section 5
collectivisation live in `ScovelWeinsteinReduction`. All theorems are proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».PhaseVectorField`,
  `Papers.«arxiv-2308.02733».hamiltonianVectorField`: smooth phase-space vector fields $X$ and
  Hamiltonian vector fields $X_h = (\delta h/\delta p, -\delta h/\delta q)$.
* `Papers.«arxiv-2308.02733».InfinitesimalContactomorphism`,
  `Papers.«arxiv-2308.02733».infinitesimalLieEquiv`: the Lie algebra $\mathfrak{g} = T_e G$
  satisfying $d\Sigma + \mathcal{L}_X\vartheta = 0$ and its Lie isomorphism
  $I_{\mathfrak{g}} : \mathfrak{g} \simeq_{\mathrm{Lie}} C(P)$.
* `Papers.«arxiv-2308.02733».contactAdjoint`,
  `Papers.«arxiv-2308.02733».contactAdjointPhase`: adjoint actions of $G$ on $\mathfrak{g}$ and
  $C(P)$ with equivariance $I_{\mathfrak{g}}(\mathrm{Ad}_g \xi) = \Phi_*(I_{\mathfrak{g}}\xi)$.
* `Papers.«arxiv-2308.02733».fiberLieSubalgebra`,
  `Papers.«arxiv-2308.02733».isostaticLieSubalgebra`,
  `Papers.«arxiv-2308.02733».isostatic_tangency_of_sigma_zero`: the subalgebras
  $\mathfrak{b}, \mathfrak{s} \subset \mathfrak{g}$ corresponding to $C_{\mathfrak{b}}(P)$ and
  $C_{\mathfrak{s}}(P)$.

## Source correspondence

* Section 2 (`\label{sec:lie}`, lines 205–243): infinitesimal contactomorphisms $\mathfrak{g}$,
  adjoint action Eq. (211), Lie bracket Eq. (212), isomorphism $I_{\mathfrak{g}}$ (Eqs. 218–227),
  subalgebras $\mathfrak{b}, \mathfrak{s}$ (line 240 tangency equivalence) and
  $C_{\mathfrak{b}}(P), C_{\mathfrak{s}}(P)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_02733

open Finset Function
open scoped ContDiff Manifold

/-! ### Phase Vector Fields and Hamiltonian Vector Fields -/

/-- Smooth vector fields $X : P \to P$ on momentum phase space $P = Q \times Q^*$. -/
@[ext] structure PhaseVectorField (N : ℕ) where
  /-- The underlying vector field map $P \to P$. -/
  toFun : PhaseSpace N → PhaseSpace N
  /-- Smoothness of the vector field. -/
  smooth' : ContDiff ℝ ∞ toFun := by fun_prop

instance {N : ℕ} : CoeFun (PhaseVectorField N) (fun _ ↦ PhaseSpace N → PhaseSpace N) :=
  ⟨PhaseVectorField.toFun⟩

theorem PhaseVectorField.smooth {N : ℕ} (X : PhaseVectorField N) :
    ContDiff ℝ ∞ X := X.smooth'

theorem PhaseVectorField.differentiable {N : ℕ} (X : PhaseVectorField N) :
    Differentiable ℝ X := X.smooth.differentiable (by simp)

theorem PhaseVectorField.contDiff_fderiv {N : ℕ} (X : PhaseVectorField N) :
    ContDiff ℝ ∞ (fun z ↦ fderiv ℝ X z) :=
  X.smooth.fderiv_right (m := ∞) (by simp)

instance {N : ℕ} : Zero (PhaseVectorField N) :=
  ⟨{ toFun := 0, smooth' := contDiff_const }⟩
instance {N : ℕ} : Add (PhaseVectorField N) :=
  ⟨fun X Y ↦ { toFun := X + Y, smooth' := X.smooth.add Y.smooth }⟩
instance {N : ℕ} : Neg (PhaseVectorField N) :=
  ⟨fun X ↦ { toFun := -X, smooth' := X.smooth.neg }⟩
instance {N : ℕ} : Sub (PhaseVectorField N) :=
  ⟨fun X Y ↦ { toFun := X - Y, smooth' := X.smooth.sub Y.smooth }⟩
instance {N : ℕ} : SMul ℝ (PhaseVectorField N) :=
  ⟨fun c X ↦ { toFun := c • X, smooth' := contDiff_const.smul X.smooth }⟩

@[simp] theorem PhaseVectorField.toFun_zero {N : ℕ} :
    (0 : PhaseVectorField N).toFun = 0 := by rfl
@[simp] theorem PhaseVectorField.zero_apply {N : ℕ} (z : PhaseSpace N) :
    (0 : PhaseVectorField N) z = 0 := by rfl
@[simp] theorem PhaseVectorField.add_apply {N : ℕ} (X Y : PhaseVectorField N) (z : PhaseSpace N) :
    (X + Y) z = X z + Y z := by rfl
@[simp] theorem PhaseVectorField.neg_apply {N : ℕ} (X : PhaseVectorField N) (z : PhaseSpace N) :
    (-X) z = -X z := by rfl
@[simp] theorem PhaseVectorField.sub_apply {N : ℕ} (X Y : PhaseVectorField N) (z : PhaseSpace N) :
    (X - Y) z = X z - Y z := by rfl
@[simp] theorem PhaseVectorField.smul_apply {N : ℕ} (c : ℝ) (X : PhaseVectorField N)
    (z : PhaseSpace N) :
    (c • X) z = c • X z := by rfl

instance {N : ℕ} : AddCommGroup (PhaseVectorField N) where
  add_assoc a b c := by ext z <;> simp [add_assoc]
  zero_add a := by ext z <;> simp
  add_zero a := by ext z <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z <;> simp
  add_comm a b := by ext z <;> simp [add_comm]

instance {N : ℕ} : Module ℝ (PhaseVectorField N) where
  one_smul a := by ext z <;> simp
  mul_smul r s a := by ext z <;> simp [mul_smul]
  smul_zero r := by ext z <;> simp
  smul_add r a b := by ext z <;> simp [smul_add]
  add_smul r s a := by ext z <;> simp [add_smul]
  zero_smul a := by ext z <;> simp

/-- The directional/Lie derivative $\mathcal{L}_X f(z) = df(z)(X(z))$ of a scalar function
$f \in C(P)$ along a phase-space vector field $X$. -/
def lieDerivFunc {N : ℕ} (X : PhaseVectorField N) (f : PhaseSpaceFunc N) : PhaseSpaceFunc N :=
  PhaseSpaceFunc.ofContDiff (fun z ↦ fderiv ℝ f z (X z))
    (f.contDiff_fderiv.clm_apply X.smooth)

theorem lieDerivFunc_def {N : ℕ} (X : PhaseVectorField N) (f : PhaseSpaceFunc N) :
    lieDerivFunc X f = PhaseSpaceFunc.ofContDiff (fun z ↦ fderiv ℝ f z (X z))
      (f.contDiff_fderiv.clm_apply X.smooth) := by rfl

@[simp] theorem lieDerivFunc_apply {N : ℕ} (X : PhaseVectorField N) (f : PhaseSpaceFunc N)
    (z : PhaseSpace N) :
    lieDerivFunc X f z = fderiv ℝ f z (X z) := by rfl

@[simp] theorem lieDerivFunc_zero_left {N : ℕ} (f : PhaseSpaceFunc N) :
    lieDerivFunc (0 : PhaseVectorField N) f = 0 := by ext z; simp

@[simp] theorem lieDerivFunc_zero_right {N : ℕ} (X : PhaseVectorField N) :
    lieDerivFunc X (0 : PhaseSpaceFunc N) = 0 := by ext z; simp

theorem lieDerivFunc_add_left {N : ℕ} (X₁ X₂ : PhaseVectorField N) (f : PhaseSpaceFunc N) :
    lieDerivFunc (X₁ + X₂) f = lieDerivFunc X₁ f + lieDerivFunc X₂ f := by ext z; simp

theorem lieDerivFunc_add_right {N : ℕ} (X : PhaseVectorField N) (f₁ f₂ : PhaseSpaceFunc N) :
    lieDerivFunc X (f₁ + f₂) = lieDerivFunc X f₁ + lieDerivFunc X f₂ := by
  ext z
  simp only [lieDerivFunc_apply, PhaseSpaceFunc.add_apply]
  change fderiv ℝ ((f₁ : PhaseSpace N → ℝ) + (f₂ : PhaseSpace N → ℝ)) z (X z) = _
  rw [fderiv_add (f₁.differentiable z) (f₂.differentiable z), add_apply]

theorem lieDerivFunc_neg_left {N : ℕ} (X : PhaseVectorField N) (f : PhaseSpaceFunc N) :
    lieDerivFunc (-X) f = -lieDerivFunc X f := by ext z; simp

theorem lieDerivFunc_neg_right {N : ℕ} (X : PhaseVectorField N) (f : PhaseSpaceFunc N) :
    lieDerivFunc X (-f) = -lieDerivFunc X f := by
  ext z
  simp only [lieDerivFunc_apply, PhaseSpaceFunc.neg_apply]
  change fderiv ℝ (-(f : PhaseSpace N → ℝ)) z (X z) = _
  rw [fderiv_neg, neg_apply]

theorem lieDerivFunc_smul_left {N : ℕ} (c : ℝ) (X : PhaseVectorField N)
    (f : PhaseSpaceFunc N) :
    lieDerivFunc (c • X) f = c • lieDerivFunc X f := by ext z; simp [smul_eq_mul]

theorem lieDerivFunc_smul_right {N : ℕ} (c : ℝ) (X : PhaseVectorField N)
    (f : PhaseSpaceFunc N) :
    lieDerivFunc X (c • f) = c • lieDerivFunc X f := by
  ext z
  simp only [lieDerivFunc_apply, PhaseSpaceFunc.smul_apply]
  change fderiv ℝ (c • (f : PhaseSpace N → ℝ)) z (X z) = _
  rw [fderiv_const_smul (f.differentiable z), smul_apply, smul_eq_mul]

/-- The vector-field commutator $[X_1, X_2](z) = DX_2(z)(X_1(z)) - DX_1(z)(X_2(z))$
with $\mathcal{L}_{[X_1, X_2]} f =
\mathcal{L}_{X_1}\mathcal{L}_{X_2} f - \mathcal{L}_{X_2}\mathcal{L}_{X_1} f$. -/
def vecFieldBracket {N : ℕ} (X₁ X₂ : PhaseVectorField N) : PhaseVectorField N where
  toFun z := fderiv ℝ X₂ z (X₁ z) - fderiv ℝ X₁ z (X₂ z)
  smooth' := (X₂.contDiff_fderiv.clm_apply X₁.smooth).sub
    (X₁.contDiff_fderiv.clm_apply X₂.smooth)

@[simp] theorem vecFieldBracket_apply {N : ℕ} (X₁ X₂ : PhaseVectorField N) (z : PhaseSpace N) :
    vecFieldBracket X₁ X₂ z = fderiv ℝ X₂ z (X₁ z) - fderiv ℝ X₁ z (X₂ z) := by rfl

/-- Symmetry of second derivatives applied to `f : PhaseSpace N → ℝ` along two smooth
vector fields gives the commutator-of-derivations identity
$\mathcal{L}_{[X_1, X_2]} f = \mathcal{L}_{X_1}\mathcal{L}_{X_2} f -
\mathcal{L}_{X_2}\mathcal{L}_{X_1} f$. -/
theorem lieDerivFunc_vecFieldBracket {N : ℕ} (X₁ X₂ : PhaseVectorField N)
    (f : PhaseSpaceFunc N) :
    lieDerivFunc (vecFieldBracket X₁ X₂) f =
      lieDerivFunc X₁ (lieDerivFunc X₂ f) - lieDerivFunc X₂ (lieDerivFunc X₁ f) := by
  ext z
  simp only [lieDerivFunc_apply, vecFieldBracket_apply, PhaseSpaceFunc.sub_apply]
  have hfun (X : PhaseVectorField N) :
      (lieDerivFunc X f : PhaseSpace N → ℝ) = fun w ↦ fderiv ℝ f w (X w) :=
    funext fun w ↦ lieDerivFunc_apply X f w
  have hd_f2 : Differentiable ℝ (fun w ↦ fderiv ℝ f w) :=
    f.contDiff_fderiv.differentiable (by simp)
  have h12 : fderiv ℝ (fun w ↦ fderiv ℝ f w (X₂ w)) z (X₁ z) =
      fderiv ℝ (fun w ↦ fderiv ℝ f w) z (X₁ z) (X₂ z) +
        fderiv ℝ f z (fderiv ℝ X₂ z (X₁ z)) := by
    have hclm := (hd_f2 z).hasFDerivAt.clm_apply (X₂.differentiable z).hasFDerivAt
    rw [hclm.fderiv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    ring
  have h21 : fderiv ℝ (fun w ↦ fderiv ℝ f w (X₁ w)) z (X₂ z) =
      fderiv ℝ (fun w ↦ fderiv ℝ f w) z (X₂ z) (X₁ z) +
        fderiv ℝ f z (fderiv ℝ X₁ z (X₂ z)) := by
    have hclm := (hd_f2 z).hasFDerivAt.clm_apply (X₁.differentiable z).hasFDerivAt
    rw [hclm.fderiv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    ring
  have hsymm : fderiv ℝ (fun w ↦ fderiv ℝ f w) z (X₁ z) (X₂ z) =
      fderiv ℝ (fun w ↦ fderiv ℝ f w) z (X₂ z) (X₁ z) :=
    (f.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq (X₁ z) (X₂ z)
  rw [hfun X₂, hfun X₁, map_sub, h12, h21, hsymm]
  ring

/-- The Hamiltonian vector field $X_h = (\delta h/\delta p, -\delta h/\delta q)$ on phase
space $P$ associated with $h \in C(P)$, characterized by $\iota_{X_h}\omega = dh$. -/
def hamiltonianVectorField {N : ℕ} (h : PhaseSpaceFunc N) : PhaseVectorField N where
  toFun z := (partialP h z, -partialQ h z)
  smooth' := h.contDiff_partialP.prodMk h.contDiff_partialQ.neg

@[simp] theorem hamiltonianVectorField_apply {N : ℕ} (h : PhaseSpaceFunc N) (z : PhaseSpace N) :
    hamiltonianVectorField h z = (partialP h z, -partialQ h z) := by rfl

theorem lieDerivFunc_hamiltonianVectorField {N : ℕ} (h f : PhaseSpaceFunc N) :
    lieDerivFunc (hamiltonianVectorField h) f = ⁅f, h⁆ := by
  ext z
  simp only [lieDerivFunc_apply, hamiltonianVectorField_apply, fderiv_phase_eq_pairing,
    PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply]
  rw [pairing_neg_left]
  ring

theorem symplectic_hamiltonianVectorField {N : ℕ} (h : PhaseSpaceFunc N) (z δz : PhaseSpace N) :
    canonicalSymplecticForm (hamiltonianVectorField h z) δz = fderiv ℝ h z δz := by
  simp only [canonicalSymplecticForm_apply, hamiltonianVectorField_apply,
    fderiv_phase_eq_pairing, pairing_neg_left]
  ring

theorem hamiltonianVectorField_add {N : ℕ} (h₁ h₂ : PhaseSpaceFunc N) :
    hamiltonianVectorField (h₁ + h₂) =
      hamiltonianVectorField h₁ + hamiltonianVectorField h₂ := by
  ext z i
  · simp [partialP_add]
  · simp [partialQ_add, add_comm]

theorem hamiltonianVectorField_smul {N : ℕ} (c : ℝ) (h : PhaseSpaceFunc N) :
    hamiltonianVectorField (c • h) = c • hamiltonianVectorField h := by
  ext z i
  · simp [partialP_smul]
  · simp [partialQ_smul, smul_neg]

theorem hamiltonianVectorField_bracket {N : ℕ} (h₁ h₂ : PhaseSpaceFunc N) :
    hamiltonianVectorField ⁅h₁, h₂⁆ = -vecFieldBracket (hamiltonianVectorField h₁)
      (hamiltonianVectorField h₂) := by
  have hpt (z : PhaseSpace N) :
      hamiltonianVectorField ⁅h₁, h₂⁆ z =
        (-vecFieldBracket (hamiltonianVectorField h₁) (hamiltonianVectorField h₂)) z := by
    apply eq_of_symplectic_eq
    intro δz
    let L : PhaseSpace N →L[ℝ] ℝ :=
      (∑ i : Fin N,
        δz.1 i • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) -
      (∑ i : Fin N,
        δz.2 i • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
    have pairing_def' (p q : Fin N → ℝ) : pairing p q = ∑ i : Fin N, p i * q i := rfl
    have hL : ∀ w : PhaseSpace N, L w = canonicalSymplecticForm δz w := fun w ↦ by
      simp [L, canonicalSymplecticForm_apply, pairing_def', sum_apply, mul_comm]
    let f_δz : PhaseSpaceFunc N := PhaseSpaceFunc.ofContDiff L L.contDiff
    have hf_deriv (X : PhaseVectorField N) :
        lieDerivFunc X f_δz z = -canonicalSymplecticForm (X z) δz := by
      have hfn : (f_δz : PhaseSpace N → ℝ) = L := rfl
      rw [lieDerivFunc_apply, hfn, L.fderiv, hL, canonicalSymplecticForm_skew]
    have hjac :
        lieDerivFunc (hamiltonianVectorField ⁅h₁, h₂⁆) f_δz z =
          -lieDerivFunc (vecFieldBracket (hamiltonianVectorField h₁)
            (hamiltonianVectorField h₂)) f_δz z := by
      rw [lieDerivFunc_vecFieldBracket, PhaseSpaceFunc.sub_apply,
        lieDerivFunc_hamiltonianVectorField, lieDerivFunc_hamiltonianVectorField,
        lieDerivFunc_hamiltonianVectorField, lieDerivFunc_hamiltonianVectorField,
        lieDerivFunc_hamiltonianVectorField]
      have hj := congrArg (fun g : PhaseSpaceFunc N ↦ g z) (lie_jacobi f_δz h₁ h₂)
      have hsk1 : ⁅h₁, ⁅h₂, f_δz⁆⁆ = -⁅h₁, ⁅f_δz, h₂⁆⁆ := by
        rw [← lie_skew h₂ f_δz, lie_neg]
      have hsk3 : ⁅⁅f_δz, h₂⁆, h₁⁆ = -⁅h₁, ⁅f_δz, h₂⁆⁆ := (lie_skew ⁅f_δz, h₂⁆ h₁).symm
      have hsk4 : ⁅⁅f_δz, h₁⁆, h₂⁆ = -⁅h₂, ⁅f_δz, h₁⁆⁆ := (lie_skew ⁅f_δz, h₁⁆ h₂).symm
      simp only [PhaseSpaceFunc.add_apply, PhaseSpaceFunc.zero_apply] at hj
      have hj1 := congrArg (fun g : PhaseSpaceFunc N ↦ g z) hsk1
      have hj3 := congrArg (fun g : PhaseSpaceFunc N ↦ g z) hsk3
      have hj4 := congrArg (fun g : PhaseSpaceFunc N ↦ g z) hsk4
      simp only [PhaseSpaceFunc.neg_apply] at hj1 hj3 hj4
      linarith
    rw [hf_deriv, hf_deriv] at hjac
    simp only [PhaseVectorField.neg_apply, canonicalSymplecticForm_apply, Prod.fst_neg,
      Prod.snd_neg, pairing_neg_left, pairing_neg_right] at hjac ⊢
    linarith
  ext z i
  · exact congrFun (congrArg Prod.fst (hpt z)) i
  · exact congrFun (congrArg Prod.snd (hpt z)) i

/-! ### Infinitesimal Contactomorphism Lie Algebra $\mathfrak{g}$ and $I_{\mathfrak{g}}$ -/

/-- Infinitesimal canonical $1$-form Lie derivative
$(\mathcal{L}_X\vartheta)_z(\delta z) = \langle X_p(z), \delta q \rangle +
\langle z_p, DX_q(z)(\delta z) \rangle$ on phase space $P = Q \times Q^*$. -/
def lieDerivOneForm {N : ℕ} (X : PhaseVectorField N) (z δz : PhaseSpace N) : ℝ :=
  pairing (X z).2 δz.1 + pairing z.2 (fderiv ℝ X z δz).1

@[simp] theorem lieDerivOneForm_apply {N : ℕ} (X : PhaseVectorField N) (z δz : PhaseSpace N) :
    lieDerivOneForm X z δz = pairing (X z).2 δz.1 + pairing z.2 (fderiv ℝ X z δz).1 := by rfl

private theorem pairing_def' {N : ℕ} (p q : Fin N → ℝ) :
    pairing p q = ∑ i : Fin N, p i * q i := rfl

/-- Cartan's magic formula $\mathcal{L}_X\vartheta = d(\iota_X\vartheta) + \iota_X d\vartheta
= d(\vartheta(X)) - \iota_X\omega$ (since $\omega = -d\vartheta$). -/
theorem fderiv_canonicalOneForm_comp_sub_symplectic {N : ℕ} (X : PhaseVectorField N)
    (z δz : PhaseSpace N) :
    fderiv ℝ (fun w ↦ canonicalOneForm w (X w)) z δz - canonicalSymplecticForm (X z) δz =
      lieDerivOneForm X z δz := by
  have hx1 : ∀ i : Fin N, DifferentiableAt ℝ (fun w : PhaseSpace N ↦ w.2 i) z := fun i ↦
    (differentiableAt_pi.mp differentiableAt_snd i)
  have hx2 : ∀ i : Fin N, DifferentiableAt ℝ (fun w : PhaseSpace N ↦ (X w).1 i) z := fun i ↦
    ((differentiableAt_pi.mp differentiableAt_fst i).comp z (X.differentiable z))
  have hfun : (fun w : PhaseSpace N ↦ canonicalOneForm w (X w)) =
      fun w ↦ ∑ i : Fin N, w.2 i * (X w).1 i := rfl
  rw [hfun, fderiv_fun_sum (fun i _ ↦ (hx1 i).fun_mul (hx2 i)), sum_apply]
  have hterm (i : Fin N) :
      fderiv ℝ (fun w : PhaseSpace N ↦ w.2 i * (X w).1 i) z δz =
        δz.2 i * (X z).1 i + z.2 i * (fderiv ℝ X z δz).1 i := by
    rw [fderiv_fun_mul (hx1 i) (hx2 i), add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    have hdp : fderiv ℝ (fun w : PhaseSpace N ↦ w.2 i) z δz = δz.2 i := by
      let L : PhaseSpace N →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
      change fderiv ℝ L z δz = L δz
      rw [L.fderiv]
    have hdq : fderiv ℝ (fun w : PhaseSpace N ↦ (X w).1 i) z δz = (fderiv ℝ X z δz).1 i := by
      let L : PhaseSpace N →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
      change fderiv ℝ (L ∘ (X : PhaseSpace N → PhaseSpace N)) z δz = L (fderiv ℝ X z δz)
      rw [fderiv_comp z L.differentiableAt (X.differentiable z), L.fderiv,
        ContinuousLinearMap.comp_apply]
    rw [hdp, hdq]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [canonicalSymplecticForm_apply, lieDerivOneForm_apply, pairing_def']
  ring

/-- The Lie algebra $\mathfrak{g} = T_e G$ of infinitesimal contactomorphisms (line 205):
pairs $(X, \Sigma)$ of a smooth phase-space vector field $X$ and a smooth scalar function
$\Sigma \in C(P)$ satisfying $d\Sigma + \mathcal{L}_X\vartheta = 0$. -/
@[ext] structure InfinitesimalContactomorphism (N : ℕ) where
  /-- The underlying vector field $X$ on phase space $P$. -/
  X : PhaseVectorField N
  /-- The generating scalar potential $\Sigma \in C(P)$. -/
  sigma : PhaseSpaceFunc N
  /-- The infinitesimal contactomorphism equation $d\Sigma + \mathcal{L}_X\vartheta = 0$. -/
  infContact_eq' : ∀ z δz : PhaseSpace N, fderiv ℝ sigma z δz + lieDerivOneForm X z δz = 0

theorem InfinitesimalContactomorphism.infContact_eq {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) (z δz : PhaseSpace N) :
    fderiv ℝ ξ.sigma z δz + lieDerivOneForm ξ.X z δz = 0 :=
  ξ.infContact_eq' z δz

/-- Equivalently, $(X, \Sigma)$ is an infinitesimal contactomorphism if and only if
$d(\Sigma + \vartheta(X)) = \iota_X\omega$, i.e., $X = X_{\Sigma + \vartheta(X)}$. -/
theorem infContact_eq_iff_hamiltonian {N : ℕ} (X : PhaseVectorField N)
    (sigma : PhaseSpaceFunc N) :
    (∀ z δz : PhaseSpace N, fderiv ℝ sigma z δz + lieDerivOneForm X z δz = 0) ↔
      ∀ z δz : PhaseSpace N,
        fderiv ℝ (fun w ↦ sigma w + canonicalOneForm w (X w)) z δz =
          canonicalSymplecticForm (X z) δz := by
  have hd1 (z : PhaseSpace N) : DifferentiableAt ℝ (sigma : PhaseSpace N → ℝ) z :=
    sigma.differentiable z
  have hd2 (z : PhaseSpace N) :
      DifferentiableAt ℝ (fun w : PhaseSpace N ↦ canonicalOneForm w (X w)) z := by
    change DifferentiableAt ℝ (fun w : PhaseSpace N ↦ ∑ i : Fin N, w.2 i * (X w).1 i) z
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_pi.mp differentiableAt_snd i).fun_mul
        ((differentiableAt_pi.mp differentiableAt_fst i).comp z (X.differentiable z))
  constructor <;> intro h z δz
  · have hsum := h z δz
    rw [← fderiv_canonicalOneForm_comp_sub_symplectic] at hsum
    change fderiv ℝ ((sigma : PhaseSpace N → ℝ) + fun w ↦ canonicalOneForm w (X w)) z δz = _
    rw [fderiv_add (hd1 z) (hd2 z), add_apply]
    linarith
  · have hsum := h z δz
    change fderiv ℝ ((sigma : PhaseSpace N → ℝ) + fun w ↦ canonicalOneForm w (X w)) z δz = _ at hsum
    rw [fderiv_add (hd1 z) (hd2 z), add_apply] at hsum
    rw [← fderiv_canonicalOneForm_comp_sub_symplectic]
    linarith

/-- Smooth phase-space function $\vartheta(X)(z) = \langle z_p, X_q(z) \rangle \in C(P)$
obtained by pairing a vector field $X$ with the canonical $1$-form $\vartheta$. -/
def oneFormPair {N : ℕ} (X : PhaseVectorField N) : PhaseSpaceFunc N :=
  PhaseSpaceFunc.ofContDiff (fun z ↦ canonicalOneForm z (X z)) <| by
    change ContDiff ℝ ∞ (fun z : PhaseSpace N ↦ ∑ i : Fin N, z.2 i * (X z).1 i)
    exact ContDiff.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff.comp
        contDiff_snd).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff.comp
          (contDiff_fst.comp X.smooth))

@[simp] theorem oneFormPair_apply {N : ℕ} (X : PhaseVectorField N) (z : PhaseSpace N) :
    oneFormPair X z = canonicalOneForm z (X z) := by rfl

@[simp] theorem oneFormPair_zero {N : ℕ} :
    oneFormPair (0 : PhaseVectorField N) = 0 := by ext z; simp

theorem oneFormPair_add {N : ℕ} (X₁ X₂ : PhaseVectorField N) :
    oneFormPair (X₁ + X₂) = oneFormPair X₁ + oneFormPair X₂ := by ext z; simp

theorem oneFormPair_neg {N : ℕ} (X : PhaseVectorField N) :
    oneFormPair (-X) = -oneFormPair X := by ext z; simp

theorem oneFormPair_smul {N : ℕ} (c : ℝ) (X : PhaseVectorField N) :
    oneFormPair (c • X) = c • oneFormPair X := by ext z; simp

/-- Smoothness of `lieDerivOneForm` as a phase-space function for fixed direction, and
linearity in $X$. -/
theorem lieDerivOneForm_zero_left {N : ℕ} (z δz : PhaseSpace N) :
    lieDerivOneForm (0 : PhaseVectorField N) z δz = 0 := by
  simp [lieDerivOneForm_apply]

theorem lieDerivOneForm_add_left {N : ℕ} (X₁ X₂ : PhaseVectorField N) (z δz : PhaseSpace N) :
    lieDerivOneForm (X₁ + X₂) z δz =
      lieDerivOneForm X₁ z δz + lieDerivOneForm X₂ z δz := by
  simp only [lieDerivOneForm_apply, PhaseVectorField.add_apply, Prod.snd_add]
  change pairing ((X₁ z).2 + (X₂ z).2) δz.1 +
      pairing z.2 (fderiv ℝ (X₁.toFun + X₂.toFun) z δz).1 = _
  rw [fderiv_add (X₁.differentiable z) (X₂.differentiable z), add_apply, Prod.fst_add,
    pairing_add_left, pairing_add_right]
  ring

theorem lieDerivOneForm_neg_left {N : ℕ} (X : PhaseVectorField N) (z δz : PhaseSpace N) :
    lieDerivOneForm (-X) z δz = -lieDerivOneForm X z δz := by
  simp only [lieDerivOneForm_apply, PhaseVectorField.neg_apply, Prod.snd_neg]
  change pairing (-(X z).2) δz.1 + pairing z.2 (fderiv ℝ (-X.toFun) z δz).1 = _
  rw [fderiv_neg, neg_apply, Prod.fst_neg, pairing_neg_left, pairing_neg_right]
  ring

theorem lieDerivOneForm_smul_left {N : ℕ} (c : ℝ) (X : PhaseVectorField N)
    (z δz : PhaseSpace N) :
    lieDerivOneForm (c • X) z δz = c * lieDerivOneForm X z δz := by
  simp only [lieDerivOneForm_apply, PhaseVectorField.smul_apply]
  change pairing (c • (X z).2) δz.1 + pairing z.2 (fderiv ℝ (c • X.toFun) z δz).1 = _
  rw [fderiv_const_smul (X.differentiable z), smul_apply]
  simp only [Prod.smul_fst, pairing_smul_left, pairing_smul_right]
  ring

instance {N : ℕ} : Zero (InfinitesimalContactomorphism N) :=
  ⟨⟨0, 0, fun z δz ↦ by
    change fderiv ℝ (0 : PhaseSpace N → ℝ) z δz + lieDerivOneForm (0 : PhaseVectorField N) z δz = 0
    rw [fderiv_zero, lieDerivOneForm_zero_left]
    simp⟩⟩

instance {N : ℕ} : Add (InfinitesimalContactomorphism N) :=
  ⟨fun ξ₁ ξ₂ ↦
    { X := ξ₁.X + ξ₂.X
      sigma := ξ₁.sigma + ξ₂.sigma
      infContact_eq' := fun z δz ↦ by
        change fderiv ℝ ((ξ₁.sigma : PhaseSpace N → ℝ) + (ξ₂.sigma : PhaseSpace N → ℝ)) z δz +
          lieDerivOneForm (ξ₁.X + ξ₂.X) z δz = 0
        rw [fderiv_add (ξ₁.sigma.differentiable z) (ξ₂.sigma.differentiable z), add_apply,
          lieDerivOneForm_add_left]
        linarith [ξ₁.infContact_eq z δz, ξ₂.infContact_eq z δz] }⟩

instance {N : ℕ} : Neg (InfinitesimalContactomorphism N) :=
  ⟨fun ξ ↦
    { X := -ξ.X
      sigma := -ξ.sigma
      infContact_eq' := fun z δz ↦ by
        change fderiv ℝ (-(ξ.sigma : PhaseSpace N → ℝ)) z δz + lieDerivOneForm (-ξ.X) z δz = 0
        rw [fderiv_neg, neg_apply, lieDerivOneForm_neg_left]
        linarith [ξ.infContact_eq z δz] }⟩

instance {N : ℕ} : Sub (InfinitesimalContactomorphism N) :=
  ⟨fun ξ₁ ξ₂ ↦
    { X := ξ₁.X - ξ₂.X
      sigma := ξ₁.sigma - ξ₂.sigma
      infContact_eq' := fun z δz ↦ by
        change fderiv ℝ ((ξ₁.sigma : PhaseSpace N → ℝ) - (ξ₂.sigma : PhaseSpace N → ℝ)) z δz +
          lieDerivOneForm (ξ₁.X + (-ξ₂.X)) z δz = 0
        rw [fderiv_sub (ξ₁.sigma.differentiable z) (ξ₂.sigma.differentiable z), sub_apply,
          lieDerivOneForm_add_left, lieDerivOneForm_neg_left]
        linarith [ξ₁.infContact_eq z δz, ξ₂.infContact_eq z δz] }⟩

instance {N : ℕ} : SMul ℝ (InfinitesimalContactomorphism N) :=
  ⟨fun c ξ ↦
    { X := c • ξ.X
      sigma := c • ξ.sigma
      infContact_eq' := fun z δz ↦ by
        change fderiv ℝ (c • (ξ.sigma : PhaseSpace N → ℝ)) z δz +
          lieDerivOneForm (c • ξ.X) z δz = 0
        rw [fderiv_const_smul (ξ.sigma.differentiable z), smul_apply, smul_eq_mul,
          lieDerivOneForm_smul_left]
        have h := ξ.infContact_eq z δz
        calc c * fderiv ℝ ξ.sigma z δz + c * lieDerivOneForm ξ.X z δz
            = c * (fderiv ℝ ξ.sigma z δz + lieDerivOneForm ξ.X z δz) := by ring
          _ = 0 := by rw [h, mul_zero] }⟩

@[simp] theorem InfinitesimalContactomorphism.zero_X {N : ℕ} :
    (0 : InfinitesimalContactomorphism N).X = 0 := by rfl
@[simp] theorem InfinitesimalContactomorphism.zero_sigma {N : ℕ} :
    (0 : InfinitesimalContactomorphism N).sigma = 0 := by rfl
@[simp] theorem InfinitesimalContactomorphism.add_X {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) : (ξ₁ + ξ₂).X = ξ₁.X + ξ₂.X := by rfl
@[simp] theorem InfinitesimalContactomorphism.add_sigma {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) : (ξ₁ + ξ₂).sigma = ξ₁.sigma + ξ₂.sigma := by rfl
@[simp] theorem InfinitesimalContactomorphism.neg_X {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) : (-ξ).X = -ξ.X := by rfl
@[simp] theorem InfinitesimalContactomorphism.neg_sigma {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) : (-ξ).sigma = -ξ.sigma := by rfl
@[simp] theorem InfinitesimalContactomorphism.sub_X {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) : (ξ₁ - ξ₂).X = ξ₁.X - ξ₂.X := by rfl
@[simp] theorem InfinitesimalContactomorphism.sub_sigma {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) : (ξ₁ - ξ₂).sigma = ξ₁.sigma - ξ₂.sigma := by rfl
@[simp] theorem InfinitesimalContactomorphism.smul_X {N : ℕ}
    (c : ℝ) (ξ : InfinitesimalContactomorphism N) : (c • ξ).X = c • ξ.X := by rfl
@[simp] theorem InfinitesimalContactomorphism.smul_sigma {N : ℕ}
    (c : ℝ) (ξ : InfinitesimalContactomorphism N) : (c • ξ).sigma = c • ξ.sigma := by rfl

instance {N : ℕ} : AddCommGroup (InfinitesimalContactomorphism N) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]

instance {N : ℕ} : Module ℝ (InfinitesimalContactomorphism N) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

/-- Any $h \in C(P)$ generates the infinitesimal contactomorphism
$I_{\mathfrak{g}}^{-1}(h) = (X_h, h - \vartheta(X_h)) \in \mathfrak{g}$ (line 223). -/
def phaseToInfinitesimal {N : ℕ} (h : PhaseSpaceFunc N) : InfinitesimalContactomorphism N where
  X := hamiltonianVectorField h
  sigma := h - oneFormPair (hamiltonianVectorField h)
  infContact_eq' := by
    rw [infContact_eq_iff_hamiltonian]
    intro z δz
    have hfun : (fun w ↦ (h - oneFormPair (hamiltonianVectorField h)) w +
        canonicalOneForm w (hamiltonianVectorField h w)) = h := by
      funext w
      simp [oneFormPair_apply]
    rw [hfun, symplectic_hamiltonianVectorField]

@[simp] theorem phaseToInfinitesimal_X {N : ℕ} (h : PhaseSpaceFunc N) :
    (phaseToInfinitesimal h).X = hamiltonianVectorField h := by rfl

@[simp] theorem phaseToInfinitesimal_sigma {N : ℕ} (h : PhaseSpaceFunc N) :
    (phaseToInfinitesimal h).sigma = h - oneFormPair (hamiltonianVectorField h) := by rfl

/-- In any infinitesimal contactomorphism $(X, \Sigma) \in \mathfrak{g}$, the vector field $X$
is uniquely determined as $X = X_{\Sigma + \vartheta(X)}$. -/
theorem InfinitesimalContactomorphism.X_eq_hamiltonian {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    ξ.X = hamiltonianVectorField (ξ.sigma + oneFormPair ξ.X) := by
  have hham := (infContact_eq_iff_hamiltonian ξ.X ξ.sigma).mp ξ.infContact_eq
  ext z i
  · exact congrFun (congrArg Prod.fst (eq_of_symplectic_eq fun δz ↦ by
      rw [symplectic_hamiltonianVectorField, ← hham z δz]; rfl)).symm i
  · exact congrFun (congrArg Prod.snd (eq_of_symplectic_eq fun δz ↦ by
      rw [symplectic_hamiltonianVectorField, ← hham z δz]; rfl)).symm i

/-- The canonical linear map $I_{\mathfrak{g}} : \mathfrak{g} \to C(P)$,
$I_{\mathfrak{g}}(X, \Sigma) = \Sigma + \vartheta(X)$ (line 218). -/
def infinitesimalToPhase {N : ℕ} :
    InfinitesimalContactomorphism N →ₗ[ℝ] PhaseSpaceFunc N where
  toFun ξ := ξ.sigma + oneFormPair ξ.X
  map_add' ξ₁ ξ₂ := by
    ext z; simp [add_assoc, add_left_comm]
  map_smul' c ξ := by
    ext z; simp

@[simp] theorem infinitesimalToPhase_apply {N : ℕ} (ξ : InfinitesimalContactomorphism N) :
    infinitesimalToPhase ξ = ξ.sigma + oneFormPair ξ.X := by rfl

theorem InfinitesimalContactomorphism.X_eq_hamiltonian' {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    ξ.X = hamiltonianVectorField (infinitesimalToPhase ξ) :=
  ξ.X_eq_hamiltonian

/-- The linear isomorphism $I_{\mathfrak{g}} : \mathfrak{g} \simeq_{\mathbb{R}} C(P)$ (line 223). -/
def infinitesimalLinearEquiv (N : ℕ) :
    InfinitesimalContactomorphism N ≃ₗ[ℝ] PhaseSpaceFunc N where
  toLinearMap := infinitesimalToPhase
  invFun := phaseToInfinitesimal
  left_inv ξ := by
    have hX : ξ.X = hamiltonianVectorField (infinitesimalToPhase ξ) :=
      ξ.X_eq_hamiltonian'
    refine InfinitesimalContactomorphism.ext hX.symm ?_
    ext z
    change (phaseToInfinitesimal (infinitesimalToPhase ξ)).sigma z = ξ.sigma z
    rw [phaseToInfinitesimal_sigma, PhaseSpaceFunc.sub_apply, ← hX,
      infinitesimalToPhase_apply, PhaseSpaceFunc.add_apply, add_sub_cancel_right]
  right_inv h := by
    ext z
    change (phaseToInfinitesimal h).sigma z + oneFormPair (phaseToInfinitesimal h).X z = h z
    rw [phaseToInfinitesimal_sigma, phaseToInfinitesimal_X, PhaseSpaceFunc.sub_apply,
      sub_add_cancel]

theorem infinitesimalLinearEquiv_eq {N : ℕ} (ξ : InfinitesimalContactomorphism N) :
    infinitesimalLinearEquiv N ξ = infinitesimalToPhase ξ := by rfl

@[simp] theorem infinitesimalLinearEquiv_apply {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    infinitesimalLinearEquiv N ξ = ξ.sigma + oneFormPair ξ.X := by rfl

@[simp] theorem infinitesimalLinearEquiv_symm_apply {N : ℕ} (h : PhaseSpaceFunc N) :
    (infinitesimalLinearEquiv N).symm h = phaseToInfinitesimal h := by rfl

theorem infinitesimalToPhase_phaseToInfinitesimal {N : ℕ} (h : PhaseSpaceFunc N) :
    infinitesimalToPhase (phaseToInfinitesimal h) = h :=
  (infinitesimalLinearEquiv N).apply_symm_apply h

theorem phaseToInfinitesimal_infinitesimalToPhase {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    phaseToInfinitesimal (infinitesimalToPhase ξ) = ξ :=
  (infinitesimalLinearEquiv N).symm_apply_apply ξ

/-- Key Cartan identity linking the Lie bracket Eq. (212) on $\mathfrak{g}$ to the Poisson
bracket on $C(P)$ via $I_{\mathfrak{g}}$:
$I_{\mathfrak{g}}(-[X_1, X_2], -\mathcal{L}_{X_1}\Sigma_2 + \mathcal{L}_{X_2}\Sigma_1) =
\{I_{\mathfrak{g}}(X_1, \Sigma_1), I_{\mathfrak{g}}(X_2, \Sigma_2)\}$. -/
theorem infinitesimal_bracket_phase_eq {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) :
    (-lieDerivFunc ξ₁.X ξ₂.sigma + lieDerivFunc ξ₂.X ξ₁.sigma) +
        oneFormPair (-vecFieldBracket ξ₁.X ξ₂.X) =
      ⁅infinitesimalToPhase ξ₁, infinitesimalToPhase ξ₂⁆ := by
  have hX₁ : ξ₁.X = hamiltonianVectorField (infinitesimalToPhase ξ₁) := ξ₁.X_eq_hamiltonian
  have hX₂ : ξ₂.X = hamiltonianVectorField (infinitesimalToPhase ξ₂) := ξ₂.X_eq_hamiltonian
  let h₁ := infinitesimalToPhase ξ₁
  let h₂ := infinitesimalToPhase ξ₂
  ext z
  simp only [PhaseSpaceFunc.add_apply, PhaseSpaceFunc.neg_apply, oneFormPair_neg,
    oneFormPair_apply, lieDerivFunc_apply, vecFieldBracket_apply]
  have h1 : fderiv ℝ ξ₂.sigma z (ξ₁.X z) = -lieDerivOneForm ξ₂.X z (ξ₁.X z) :=
    eq_neg_of_add_eq_zero_left (ξ₂.infContact_eq z (ξ₁.X z))
  have h2 : fderiv ℝ ξ₁.sigma z (ξ₂.X z) = -lieDerivOneForm ξ₁.X z (ξ₂.X z) :=
    eq_neg_of_add_eq_zero_left (ξ₁.infContact_eq z (ξ₂.X z))
  change -(fderiv ℝ ξ₂.sigma z (ξ₁.X z)) + fderiv ℝ ξ₁.sigma z (ξ₂.X z) +
    -(canonicalOneForm z (fderiv ℝ ξ₂.X z (ξ₁.X z) - fderiv ℝ ξ₁.X z (ξ₂.X z))) = _
  rw [h1, h2]
  have hω : canonicalSymplecticForm (ξ₁.X z) (ξ₂.X z) = ⁅h₁, h₂⁆ z := by
    calc canonicalSymplecticForm (ξ₁.X z) (ξ₂.X z)
        = canonicalSymplecticForm (hamiltonianVectorField h₁ z) (ξ₂.X z) := by rw [← hX₁]
      _ = fderiv ℝ h₁ z (ξ₂.X z) := symplectic_hamiltonianVectorField h₁ z (ξ₂.X z)
      _ = lieDerivFunc (hamiltonianVectorField h₂) h₁ z := by rw [← hX₂]; rfl
      _ = ⁅h₁, h₂⁆ z := by rw [lieDerivFunc_hamiltonianVectorField]
  rw [← hω]
  simp only [lieDerivOneForm_apply, canonicalOneForm_apply, canonicalSymplecticForm_apply,
    Prod.fst_sub, pairing_sub_right]
  ring

theorem infContact_bracket_mem {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) :
    ∀ z δz : PhaseSpace N,
      fderiv ℝ (-lieDerivFunc ξ₁.X ξ₂.sigma + lieDerivFunc ξ₂.X ξ₁.sigma) z δz +
        lieDerivOneForm (-vecFieldBracket ξ₁.X ξ₂.X) z δz = 0 := by
  rw [infContact_eq_iff_hamiltonian]
  intro z δz
  have hfun : (fun w ↦ (-lieDerivFunc ξ₁.X ξ₂.sigma + lieDerivFunc ξ₂.X ξ₁.sigma) w +
      canonicalOneForm w ((-vecFieldBracket ξ₁.X ξ₂.X) w)) =
      ⁅infinitesimalToPhase ξ₁, infinitesimalToPhase ξ₂⁆ := by
    funext w
    have hpt := congrArg (fun f : PhaseSpaceFunc N ↦ f w)
      (infinitesimal_bracket_phase_eq ξ₁ ξ₂)
    simpa only [PhaseSpaceFunc.add_apply, oneFormPair_apply] using hpt
  have hvec : -vecFieldBracket ξ₁.X ξ₂.X =
      hamiltonianVectorField ⁅infinitesimalToPhase ξ₁, infinitesimalToPhase ξ₂⁆ := by
    rw [ξ₁.X_eq_hamiltonian', ξ₂.X_eq_hamiltonian', ← hamiltonianVectorField_bracket]
  rw [hfun, hvec, symplectic_hamiltonianVectorField]

/-- Lie bracket on $\mathfrak{g}$ given by Eq. (212):
$[(X_1, \Sigma_1), (X_2, \Sigma_2)] = (-[X_1, X_2], -\mathcal{L}_{X_1}\Sigma_2 +
\mathcal{L}_{X_2}\Sigma_1)$. -/
instance {N : ℕ} :
    Bracket (InfinitesimalContactomorphism N) (InfinitesimalContactomorphism N) where
  bracket ξ₁ ξ₂ :=
    { X := -vecFieldBracket ξ₁.X ξ₂.X
      sigma := -lieDerivFunc ξ₁.X ξ₂.sigma + lieDerivFunc ξ₂.X ξ₁.sigma
      infContact_eq' := infContact_bracket_mem ξ₁ ξ₂ }

@[simp] theorem InfinitesimalContactomorphism.lie_X {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) :
    ⁅ξ₁, ξ₂⁆.X = -vecFieldBracket ξ₁.X ξ₂.X := by rfl

@[simp] theorem InfinitesimalContactomorphism.lie_sigma {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) :
    ⁅ξ₁, ξ₂⁆.sigma = -lieDerivFunc ξ₁.X ξ₂.sigma + lieDerivFunc ξ₂.X ξ₁.sigma := by rfl

theorem infinitesimalToPhase_lie {N : ℕ}
    (ξ₁ ξ₂ : InfinitesimalContactomorphism N) :
    infinitesimalToPhase ⁅ξ₁, ξ₂⁆ =
      ⁅infinitesimalToPhase ξ₁, infinitesimalToPhase ξ₂⁆ :=
  infinitesimal_bracket_phase_eq ξ₁ ξ₂

instance {N : ℕ} : LieRing (InfinitesimalContactomorphism N) where
  add_lie ξ₁ ξ₂ ξ₃ := (infinitesimalLinearEquiv N).injective <| by
    simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_lie, map_add, add_lie]
  lie_add ξ₁ ξ₂ ξ₃ := (infinitesimalLinearEquiv N).injective <| by
    simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_lie, map_add, lie_add]
  lie_self ξ := (infinitesimalLinearEquiv N).injective <| by
    simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_lie, lie_self, map_zero]
  leibniz_lie ξ₁ ξ₂ ξ₃ := (infinitesimalLinearEquiv N).injective <| by
    simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_lie, map_add]
    rw [leibniz_lie]

instance {N : ℕ} : LieAlgebra ℝ (InfinitesimalContactomorphism N) where
  lie_smul c ξ₁ ξ₂ := (infinitesimalLinearEquiv N).injective <| by
    simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_lie, map_smul, lie_smul]

/-- The Lie algebra isomorphism $I_{\mathfrak{g}} : \mathfrak{g} \simeq_{\mathrm{Lie}} C(P)$
(Eqs. 218–224). -/
def infinitesimalLieEquiv (N : ℕ) :
    InfinitesimalContactomorphism N ≃ₗ⁅ℝ⁆ PhaseSpaceFunc N :=
  { infinitesimalLinearEquiv N with
    map_lie' := fun {ξ₁ ξ₂} ↦ infinitesimalToPhase_lie ξ₁ ξ₂ }

theorem infinitesimalLieEquiv_eq {N : ℕ} (ξ : InfinitesimalContactomorphism N) :
    infinitesimalLieEquiv N ξ = infinitesimalToPhase ξ := by rfl

@[simp] theorem infinitesimalLieEquiv_apply {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    infinitesimalLieEquiv N ξ = ξ.sigma + oneFormPair ξ.X := by rfl

@[simp] theorem infinitesimalLieEquiv_symm_apply {N : ℕ} (h : PhaseSpaceFunc N) :
    (infinitesimalLieEquiv N).symm h = phaseToInfinitesimal h := by rfl

/-! ### Pushforwards and Adjoint Action $\mathrm{Ad}_g$ (Eqs. 211, 227) -/

/-- Pushforward $\Phi_* f = f \circ \Phi^{-1} \in C(P)$ of a phase-space function along a
diffeomorphism $\Phi : P \simeqₘ[ℝ] P$. -/
def pushforwardPhaseFunc {N : ℕ} (Φ : PhaseDiffeo N) (h : PhaseSpaceFunc N) :
    PhaseSpaceFunc N :=
  h.compDiffeo Φ.symm

@[simp] theorem pushforwardPhaseFunc_apply {N : ℕ} (Φ : PhaseDiffeo N)
    (h : PhaseSpaceFunc N) (z : PhaseSpace N) :
    pushforwardPhaseFunc Φ h z = h (Φ.symm z) := by rfl

@[simp] theorem pushforwardPhaseFunc_refl {N : ℕ} (h : PhaseSpaceFunc N) :
    pushforwardPhaseFunc (Diffeomorph.refl 𝓘(ℝ, PhaseSpace N) (PhaseSpace N) ∞) h = h := by
  ext z; rfl

theorem pushforwardPhaseFunc_trans {N : ℕ} (Φ₁ Φ₂ : PhaseDiffeo N)
    (h : PhaseSpaceFunc N) :
    pushforwardPhaseFunc (Φ₂.trans Φ₁) h =
      pushforwardPhaseFunc Φ₁ (pushforwardPhaseFunc Φ₂ h) := by
  ext z; rfl

@[simp] theorem pushforwardPhaseFunc_add {N : ℕ} (Φ : PhaseDiffeo N)
    (h₁ h₂ : PhaseSpaceFunc N) :
    pushforwardPhaseFunc Φ (h₁ + h₂) =
      pushforwardPhaseFunc Φ h₁ + pushforwardPhaseFunc Φ h₂ := by rfl

@[simp] theorem pushforwardPhaseFunc_smul {N : ℕ} (Φ : PhaseDiffeo N)
    (c : ℝ) (h : PhaseSpaceFunc N) :
    pushforwardPhaseFunc Φ (c • h) = c • pushforwardPhaseFunc Φ h := by rfl

/-- Pushforward $(\Phi_* X)(z) = D\Phi(\Phi^{-1}(z))(X(\Phi^{-1}(z)))$ of a smooth vector
field along a diffeomorphism $\Phi : P \simeqₘ[ℝ] P$. -/
def pushforwardVecField {N : ℕ} (Φ : PhaseDiffeo N) (X : PhaseVectorField N) :
    PhaseVectorField N where
  toFun z := fderiv ℝ Φ (Φ.symm z) (X (Φ.symm z))
  smooth' :=
    (((Φ.contDiff.fderiv_right (m := ∞) (by simp)).comp Φ.symm.contDiff).clm_apply
      (X.smooth.comp Φ.symm.contDiff))

@[simp] theorem pushforwardVecField_apply {N : ℕ} (Φ : PhaseDiffeo N)
    (X : PhaseVectorField N) (z : PhaseSpace N) :
    pushforwardVecField Φ X z = fderiv ℝ Φ (Φ.symm z) (X (Φ.symm z)) := by rfl

theorem pushforwardVecField_hamiltonian {N : ℕ} (g : Contactomorphism N)
    (h : PhaseSpaceFunc N) :
    pushforwardVecField g.Φ (hamiltonianVectorField h) =
      hamiltonianVectorField (pushforwardPhaseFunc g.Φ h) := by
  have hpt (z : PhaseSpace N) :
      pushforwardVecField g.Φ (hamiltonianVectorField h) z =
        hamiltonianVectorField (pushforwardPhaseFunc g.Φ h) z := by
    apply eq_of_symplectic_eq
    intro δz
    let w := g.Φ.symm z
    let δw := fderiv ℝ g.Φ.symm z δz
    have hδz : fderiv ℝ g.Φ w δw = δz := g.Φ.fderiv_comp_symm z δz
    calc canonicalSymplecticForm (pushforwardVecField g.Φ (hamiltonianVectorField h) z) δz
        = canonicalSymplecticForm (fderiv ℝ g.Φ w (hamiltonianVectorField h w))
            (fderiv ℝ g.Φ w δw) := by rw [pushforwardVecField_apply, hδz]
      _ = canonicalSymplecticForm (hamiltonianVectorField h w) δw :=
            g.preserves_symplecticForm w _ _
      _ = fderiv ℝ h w δw := symplectic_hamiltonianVectorField h w δw
      _ = fderiv ℝ (pushforwardPhaseFunc g.Φ h) z δz :=
            (PhaseSpaceFunc.fderiv_compDiffeo h g.Φ.symm z δz).symm
      _ = canonicalSymplecticForm (hamiltonianVectorField (pushforwardPhaseFunc g.Φ h) z) δz :=
            (symplectic_hamiltonianVectorField (pushforwardPhaseFunc g.Φ h) z δz).symm
  ext z i
  · exact congrFun (congrArg Prod.fst (hpt z)) i
  · exact congrFun (congrArg Prod.snd (hpt z)) i

private theorem phaseDiffeo_symm_symm {N : ℕ} (Φ : PhaseDiffeo N) :
    Φ.symm.symm = Φ := Diffeomorph.ext fun _ ↦ rfl

theorem pushforwardPhaseFunc_lie {N : ℕ} (g : Contactomorphism N)
    (h₁ h₂ : PhaseSpaceFunc N) :
    pushforwardPhaseFunc g.Φ ⁅h₁, h₂⁆ =
      ⁅pushforwardPhaseFunc g.Φ h₁, pushforwardPhaseFunc g.Φ h₂⁆ := by
  ext z
  have hsymm_comp (w : PhaseSpace N) (v : PhaseSpace N) :
      fderiv ℝ g.Φ.symm (g.Φ w) (fderiv ℝ g.Φ w v) = v := by
    have hc := PhaseDiffeo.fderiv_comp_symm g.Φ.symm w v
    rwa [phaseDiffeo_symm_symm] at hc
  calc pushforwardPhaseFunc g.Φ ⁅h₁, h₂⁆ z
      = ⁅h₁, h₂⁆ (g.Φ.symm z) := rfl
    _ = lieDerivFunc (hamiltonianVectorField h₂) h₁ (g.Φ.symm z) := by
          rw [lieDerivFunc_hamiltonianVectorField]
    _ = fderiv ℝ h₁ (g.Φ.symm z) (hamiltonianVectorField h₂ (g.Φ.symm z)) := rfl
    _ = fderiv ℝ h₁ (g.Φ.symm z) (fderiv ℝ g.Φ.symm z
          (fderiv ℝ g.Φ (g.Φ.symm z) (hamiltonianVectorField h₂ (g.Φ.symm z)))) := by
          have h1 := hsymm_comp (g.Φ.symm z) (hamiltonianVectorField h₂ (g.Φ.symm z))
          rw [g.Φ.apply_symm_apply z] at h1
          rw [h1]
    _ = fderiv ℝ (pushforwardPhaseFunc g.Φ h₁) z
          (pushforwardVecField g.Φ (hamiltonianVectorField h₂) z) := by
          rw [show pushforwardPhaseFunc g.Φ h₁ = h₁.compDiffeo g.Φ.symm from rfl,
            PhaseSpaceFunc.fderiv_compDiffeo h₁ g.Φ.symm z]
          rfl
    _ = lieDerivFunc (hamiltonianVectorField (pushforwardPhaseFunc g.Φ h₂))
          (pushforwardPhaseFunc g.Φ h₁) z := by
          rw [pushforwardVecField_hamiltonian]; rfl
    _ = ⁅pushforwardPhaseFunc g.Φ h₁, pushforwardPhaseFunc g.Φ h₂⁆ z := by
          rw [lieDerivFunc_hamiltonianVectorField]

theorem compDiffeo_lie_of_contactomorphism {N : ℕ} (g : Contactomorphism N)
    (h₁ h₂ : PhaseSpaceFunc N) :
    ⁅h₁, h₂⁆.compDiffeo g.Φ = ⁅h₁.compDiffeo g.Φ, h₂.compDiffeo g.Φ⁆ := by
  have h := pushforwardPhaseFunc_lie g⁻¹ h₁ h₂
  change (⁅h₁, h₂⁆.compDiffeo g⁻¹.Φ.symm) =
    ⁅h₁.compDiffeo g⁻¹.Φ.symm, h₂.compDiffeo g⁻¹.Φ.symm⁆ at h
  rwa [Contactomorphism.inv_Φ, phaseDiffeo_symm_symm] at h

private theorem contactAdjoint_toPhase_eq {N : ℕ} (g : Contactomorphism N)
    (ξ : InfinitesimalContactomorphism N) :
    pushforwardPhaseFunc g.Φ (ξ.sigma + lieDerivFunc ξ.X g.φ) +
        oneFormPair (pushforwardVecField g.Φ ξ.X) =
      pushforwardPhaseFunc g.Φ (infinitesimalToPhase ξ) := by
  ext z
  simp only [PhaseSpaceFunc.add_apply, pushforwardPhaseFunc_apply, lieDerivFunc_apply,
    oneFormPair_apply, pushforwardVecField_apply, infinitesimalToPhase_apply]
  have hc := g.contact_eq (g.Φ.symm z) (ξ.X (g.Φ.symm z))
  rw [g.Φ.apply_symm_apply z] at hc
  linarith

private def contactAdjointFun {N : ℕ} (g : Contactomorphism N)
    (ξ : InfinitesimalContactomorphism N) : InfinitesimalContactomorphism N where
  X := pushforwardVecField g.Φ ξ.X
  sigma := pushforwardPhaseFunc g.Φ (ξ.sigma + lieDerivFunc ξ.X g.φ)
  infContact_eq' := by
    rw [infContact_eq_iff_hamiltonian]
    intro z δz
    have hfun :
        (fun w ↦ pushforwardPhaseFunc g.Φ (ξ.sigma + lieDerivFunc ξ.X g.φ) w +
            canonicalOneForm w (pushforwardVecField g.Φ ξ.X w)) =
          pushforwardPhaseFunc g.Φ (infinitesimalToPhase ξ) := by
      funext w
      have hpt := congrArg (fun f : PhaseSpaceFunc N ↦ f w) (contactAdjoint_toPhase_eq g ξ)
      simpa only [PhaseSpaceFunc.add_apply, oneFormPair_apply] using hpt
    have hvec : pushforwardVecField g.Φ ξ.X =
        hamiltonianVectorField (pushforwardPhaseFunc g.Φ (infinitesimalToPhase ξ)) := by
      rw [ξ.X_eq_hamiltonian', pushforwardVecField_hamiltonian]
    rw [hfun, hvec, symplectic_hamiltonianVectorField]

private theorem infinitesimalToPhase_contactAdjointFun {N : ℕ} (g : Contactomorphism N)
    (ξ : InfinitesimalContactomorphism N) :
    infinitesimalToPhase (contactAdjointFun g ξ) =
      pushforwardPhaseFunc g.Φ (infinitesimalToPhase ξ) :=
  contactAdjoint_toPhase_eq g ξ

/-- The adjoint action $\mathrm{Ad}_g(X, \Sigma) = (\Phi_* X, \Phi_*(\Sigma +
\mathcal{L}_X\varphi))$ of $g = (\Phi, \varphi) \in G$ on $\mathfrak{g}$ (Eq. 211), bundled as
a Lie algebra homomorphism. -/
def contactAdjoint {N : ℕ} (g : Contactomorphism N) :
    InfinitesimalContactomorphism N →ₗ⁅ℝ⁆ InfinitesimalContactomorphism N where
  toFun := contactAdjointFun g
  map_add' ξ₁ ξ₂ := (infinitesimalLinearEquiv N).injective <| by
    simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_contactAdjointFun, map_add,
      pushforwardPhaseFunc_add]
  map_smul' c ξ := (infinitesimalLinearEquiv N).injective <| by
    simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_contactAdjointFun, map_smul,
      pushforwardPhaseFunc_smul, RingHom.id_apply]
  map_lie' {ξ₁ ξ₂} := (infinitesimalLinearEquiv N).injective <| by
    simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_contactAdjointFun,
      infinitesimalToPhase_lie, pushforwardPhaseFunc_lie]

@[simp] theorem contactAdjoint_X {N : ℕ} (g : Contactomorphism N)
    (ξ : InfinitesimalContactomorphism N) :
    (contactAdjoint g ξ).X = pushforwardVecField g.Φ ξ.X := by rfl

@[simp] theorem contactAdjoint_sigma {N : ℕ} (g : Contactomorphism N)
    (ξ : InfinitesimalContactomorphism N) :
    (contactAdjoint g ξ).sigma =
      pushforwardPhaseFunc g.Φ (ξ.sigma + lieDerivFunc ξ.X g.φ) := by rfl

/-- Equivariance Eq. (227): $I_{\mathfrak{g}}(\mathrm{Ad}_g \xi) = \Phi_*(I_{\mathfrak{g}}\xi)$.
-/
theorem infinitesimalToPhase_contactAdjoint {N : ℕ} (g : Contactomorphism N)
    (ξ : InfinitesimalContactomorphism N) :
    infinitesimalToPhase (contactAdjoint g ξ) =
      pushforwardPhaseFunc g.Φ (infinitesimalToPhase ξ) :=
  contactAdjoint_toPhase_eq g ξ

/-- Equivalent adjoint action $\mathrm{Ad}_g h = \Phi_* h$ on $C(P)$ (Eq. 227). -/
def contactAdjointPhase {N : ℕ} (g : Contactomorphism N) :
    PhaseSpaceFunc N →ₗ⁅ℝ⁆ PhaseSpaceFunc N where
  toFun := pushforwardPhaseFunc g.Φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {h₁ h₂} := pushforwardPhaseFunc_lie g h₁ h₂

@[simp] theorem contactAdjointPhase_apply {N : ℕ} (g : Contactomorphism N)
    (h : PhaseSpaceFunc N) :
    contactAdjointPhase g h = pushforwardPhaseFunc g.Φ h := by rfl

theorem contactAdjointPhase_one {N : ℕ} (h : PhaseSpaceFunc N) :
    contactAdjointPhase (1 : Contactomorphism N) h = h := by ext z; rfl

theorem contactAdjointPhase_mul {N : ℕ} (g₁ g₂ : Contactomorphism N) (h : PhaseSpaceFunc N) :
    contactAdjointPhase (g₁ * g₂) h = contactAdjointPhase g₁ (contactAdjointPhase g₂ h) := by
  ext z; rfl

theorem contactAdjoint_one {N : ℕ} (ξ : InfinitesimalContactomorphism N) :
    contactAdjoint (1 : Contactomorphism N) ξ = ξ := by
  apply (infinitesimalLinearEquiv N).injective
  rw [infinitesimalLinearEquiv_eq, infinitesimalToPhase_contactAdjoint,
    Contactomorphism.one_Φ, pushforwardPhaseFunc_refl, infinitesimalLinearEquiv_eq]

theorem contactAdjoint_mul {N : ℕ} (g₁ g₂ : Contactomorphism N)
    (ξ : InfinitesimalContactomorphism N) :
    contactAdjoint (g₁ * g₂) ξ = contactAdjoint g₁ (contactAdjoint g₂ ξ) := by
  apply (infinitesimalLinearEquiv N).injective
  simp only [infinitesimalLinearEquiv_eq, infinitesimalToPhase_contactAdjoint,
    Contactomorphism.mul_Φ]
  exact pushforwardPhaseFunc_trans g₁.Φ g₂.Φ (infinitesimalToPhase ξ)

/-! ### Lie Subalgebras $\mathfrak{b}$ and $\mathfrak{s}$ (Lines 230–243) -/

/-- The abelian Lie subalgebra $\mathfrak{b} = T_e B \subset \mathfrak{g}$ of infinitesimal
fiber translations $(X_{\pi^*\sigma}, \pi^*\sigma)$ (line 230). -/
def fiberLieSubalgebra (N : ℕ) : LieSubalgebra ℝ (InfinitesimalContactomorphism N) where
  carrier := {ξ | ∃ σ : ConfigSpaceFunc N,
    ξ.sigma = pullbackConfig σ ∧ ξ.X = hamiltonianVectorField (pullbackConfig σ)}
  zero_mem' := ⟨0, rfl, by ext z i <;> simp [partialP_pullbackConfig, partialQ_pullbackConfig]⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨σ₁, hs₁, hx₁⟩ ⟨σ₂, hs₂, hx₂⟩
    refine ⟨σ₁ + σ₂, by ext z; simp [hs₁, hs₂], ?_⟩
    have hp : pullbackConfig (σ₁ + σ₂) = pullbackConfig σ₁ + pullbackConfig σ₂ := by ext z; rfl
    rw [InfinitesimalContactomorphism.add_X, hx₁, hx₂, hp, hamiltonianVectorField_add]
  smul_mem' := by
    rintro c ξ ⟨σ, hs, hx⟩
    refine ⟨c • σ, by ext z; simp [hs], ?_⟩
    have hp : pullbackConfig (c • σ) = c • pullbackConfig σ := by ext z; rfl
    rw [InfinitesimalContactomorphism.smul_X, hx, hp, hamiltonianVectorField_smul]
  lie_mem' := by
    rintro ξ₁ ξ₂ ⟨σ₁, hs₁, hx₁⟩ ⟨σ₂, hs₂, hx₂⟩
    have hzero : ⁅ξ₁, ξ₂⁆ = 0 := by
      apply (infinitesimalLinearEquiv N).injective
      have h1 : infinitesimalToPhase ξ₁ = pullbackConfig σ₁ := by
        ext z; simp [infinitesimalToPhase_apply, hs₁, hx₁, oneFormPair_apply]
      have h2 : infinitesimalToPhase ξ₂ = pullbackConfig σ₂ := by
        ext z; simp [infinitesimalToPhase_apply, hs₂, hx₂, oneFormPair_apply]
      rw [infinitesimalLinearEquiv_eq, infinitesimalLinearEquiv_eq, map_zero,
        infinitesimalToPhase_lie, h1, h2]
      ext z
      simp only [PhaseSpaceFunc.lie_apply, PhaseSpaceFunc.zero_apply,
        canonicalPoissonBracket_apply, partialP_pullbackConfig, pairing_zero_right, sub_self]
    rw [hzero]
    exact ⟨0, rfl, by ext z i <;> simp [partialP_pullbackConfig, partialQ_pullbackConfig]⟩

@[simp] theorem mem_fiberLieSubalgebra_iff {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    ξ ∈ fiberLieSubalgebra N ↔ ∃ σ : ConfigSpaceFunc N,
      ξ.sigma = pullbackConfig σ ∧ ξ.X = hamiltonianVectorField (pullbackConfig σ) :=
  Iff.rfl

theorem mem_fiberLieSubalgebra_iff_phase {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    ξ ∈ fiberLieSubalgebra N ↔ infinitesimalToPhase ξ ∈ fiberPhaseSubalgebra N := by
  constructor
  · rintro ⟨σ, hs, hx⟩ z
    have h1 : infinitesimalToPhase ξ = pullbackConfig σ := by
      ext w; simp [infinitesimalToPhase_apply, hs, hx, oneFormPair_apply]
    rw [h1, partialP_pullbackConfig]
  · intro hh
    let σ : ConfigSpaceFunc N :=
      ConfigSpaceFunc.ofContDiff (fun q ↦ infinitesimalToPhase ξ (q, 0))
        ((infinitesimalToPhase ξ).smooth.comp (contDiff_id.prodMk contDiff_const))
    have hp : infinitesimalToPhase ξ = pullbackConfig σ := by
      ext ⟨q, p⟩; exact apply_eq_zero_p_of_mem_fiberPhaseSubalgebra hh q p
    have hx : ξ.X = hamiltonianVectorField (pullbackConfig σ) := by
      rw [ξ.X_eq_hamiltonian', hp]
    refine ⟨σ, ?_, hx⟩
    have hs := hp
    rw [infinitesimalToPhase_apply, hx] at hs
    have hpair : oneFormPair (hamiltonianVectorField (pullbackConfig σ)) = 0 := by
      ext z; simp [oneFormPair_apply]
    rwa [hpair, add_zero] at hs

instance {N : ℕ} : IsLieAbelian (fiberLieSubalgebra N) := by
  refine ⟨fun ξ₁ ξ₂ ↦ Subtype.ext ?_⟩
  apply (infinitesimalLinearEquiv N).injective
  rw [infinitesimalLinearEquiv_eq, infinitesimalLinearEquiv_eq, ZeroMemClass.coe_zero, map_zero,
    LieSubalgebra.coe_bracket, infinitesimalToPhase_lie]
  have h1 := (mem_fiberLieSubalgebra_iff_phase ξ₁.1).mp ξ₁.2
  have h2 := (mem_fiberLieSubalgebra_iff_phase ξ₂.1).mp ξ₂.2
  ext z
  simp only [PhaseSpaceFunc.lie_apply, PhaseSpaceFunc.zero_apply,
    canonicalPoissonBracket_apply, h1 z, h2 z, pairing_zero_right, sub_self]

/-- Line 240 parenthetical: for any $(X, \Sigma) \in \mathfrak{g}$, vanishing of $\Sigma$ on the
zero section $Z = \{p = 0\}$ automatically implies that $X$ is tangent to $Z$, i.e.
$X_p(q, 0) = 0$. -/
theorem isostatic_tangency_of_sigma_zero {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) (hσ : ∀ q : ConfigSpace N, ξ.sigma (q, 0) = 0) :
    ∀ q : ConfigSpace N, (ξ.X (q, 0)).2 = 0 := by
  intro q
  have hI : ∀ q', infinitesimalToPhase ξ (q', 0) = 0 := fun q' ↦ by
    simp [infinitesimalToPhase_apply, hσ q', oneFormPair_apply]
  have hx := congrArg (fun X : PhaseVectorField N ↦ (X (q, 0)).2) ξ.X_eq_hamiltonian'
  rw [hx, hamiltonianVectorField_apply, partialQ_zeroSection_of_vanish hI q, neg_zero]

/-- The Lie subalgebra $\mathfrak{s} = T_e S \subset \mathfrak{g}$ of isostatic infinitesimal
contactomorphisms $(X, \Sigma)$ tangent to $Z$ with $\Sigma(Z) = 0$ (line 240). -/
def isostaticLieSubalgebra (N : ℕ) : LieSubalgebra ℝ (InfinitesimalContactomorphism N) where
  carrier := {ξ | (∀ q : ConfigSpace N, (ξ.X (q, 0)).2 = 0) ∧
    (∀ q : ConfigSpace N, ξ.sigma (q, 0) = 0)}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' := fun ⟨hx₁, hs₁⟩ ⟨hx₂, hs₂⟩ ↦
    ⟨fun q ↦ by simp [hx₁ q, hx₂ q], fun q ↦ by simp [hs₁ q, hs₂ q]⟩
  smul_mem' := fun c _ ⟨hx, hs⟩ ↦
    ⟨fun q ↦ by simp [hx q], fun q ↦ by simp [hs q]⟩
  lie_mem' := by
    rintro ξ₁ ξ₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩
    have hmem : ∀ q, ⁅ξ₁, ξ₂⁆.sigma (q, 0) = 0 := fun q ↦ by
      have h1 : infinitesimalToPhase ξ₁ ∈ isostaticPhaseSubalgebra N := fun q' ↦ by
        simp [infinitesimalToPhase_apply, hs₁ q', oneFormPair_apply]
      have h2 : infinitesimalToPhase ξ₂ ∈ isostaticPhaseSubalgebra N := fun q' ↦ by
        simp [infinitesimalToPhase_apply, hs₂ q', oneFormPair_apply]
      have hq := (isostaticPhaseSubalgebra N).lie_mem h1 h2 q
      rw [← infinitesimalToPhase_lie, infinitesimalToPhase_apply] at hq
      simpa [oneFormPair_apply] using hq
    exact ⟨isostatic_tangency_of_sigma_zero ⁅ξ₁, ξ₂⁆ hmem, hmem⟩

@[simp] theorem mem_isostaticLieSubalgebra_iff {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    ξ ∈ isostaticLieSubalgebra N ↔
      (∀ q : ConfigSpace N, (ξ.X (q, 0)).2 = 0) ∧
      (∀ q : ConfigSpace N, ξ.sigma (q, 0) = 0) := Iff.rfl

theorem mem_isostaticLieSubalgebra_iff_sigma_vanish {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    ξ ∈ isostaticLieSubalgebra N ↔ ∀ q : ConfigSpace N, ξ.sigma (q, 0) = 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨isostatic_tangency_of_sigma_zero ξ h, h⟩⟩

theorem mem_isostaticLieSubalgebra_iff_phase {N : ℕ}
    (ξ : InfinitesimalContactomorphism N) :
    ξ ∈ isostaticLieSubalgebra N ↔ infinitesimalToPhase ξ ∈ isostaticPhaseSubalgebra N := by
  rw [mem_isostaticLieSubalgebra_iff_sigma_vanish, mem_isostaticPhaseSubalgebra_iff]
  simp [infinitesimalToPhase_apply, oneFormPair_apply]

end Papers.arxiv_2308_02733

end
