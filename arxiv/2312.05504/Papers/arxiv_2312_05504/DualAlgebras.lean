module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Krylov, Askar Tuganbaev, "Incidence
   Coalgebras: Automorphisms and Derivations", arXiv:2312.05504,
   https://arxiv.org/abs/2312.05504v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Combinatorics.Enumerative.IncidenceCoalgebra
public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.Automorphism
public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.Derivation
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

/-!
# Chapter I (§§2–4): Coalgebras, Dual Algebras, and `Aut(I(X, F))`

This module formalizes Chapter I (Sections 2–4) of Krylov and Tuganbaev, *Incidence Coalgebras:
Automorphisms and Derivations* (`arXiv:2312.05504v1`):

1. **Section 2 — Coalgebras and Dual Algebras**:
   - **Lemma 2.1** (`convMul_apply_of_repr`): for any coalgebra $C$ over a field $F$,
     $\chi, \xi \in C^*$, and Sweedler decomposition $\Delta(c) = \sum_i a_i \otimes b_i$,
     $(\chi \cdot \xi)(c) = \sum_i \chi(a_i) \xi(b_i)$.
   - **Lemma 2.2** (`gammaEndAntiHom`, `gammaEndAntiHom_injective`, `gammaLinearAutAntiHom`,
     `gammaLinearAutAntiHom_injective`): the transpose mapping $\Gamma(\varphi) = \varphi^*$ is
     an injective $F$-algebra anti-homomorphism to $\mathrm{End}_F(C^*)^{\mathrm{op}}$ and an
     injective group anti-homomorphism $\mathrm{Aut}_F(C) \to \mathrm{Aut}_F(C^*)^{\mathrm{op}}$.
2. **Section 3 — Dual Algebra of $\mathrm{Co}(X, F)$ and Incidence Algebra $I(X, F)$**:
   - Mutually inverse $F$-algebra isomorphisms $\Phi : \mathrm{Co}(X, F)^* \simeq_F I(X, F)$
     (`phiAlgEquiv`) and $\Psi = \Phi^{-1}$ (`psiAlgEquiv`), induced endomorphism algebra
     isomorphisms $\Phi^*$ (`phiStarEndEquiv`) and $\Psi^*$ (`psiStarEndEquiv`), and the composite
     injective $F$-algebra anti-homomorphism $\Theta = \Phi^* \circ \Gamma : \mathrm{End}_F(C) \to
     \mathrm{End}_F(A)^{\mathrm{op}}$ (`thetaEndAntiHom`, `thetaEndAntiHom_injective`).
   - **Proposition 3.1** (`thetaEnd_apply_apply`, `psiAlgEquiv_apply_interval`,
     `thetaEnd_apply_of_sum_intervals`, `psiAlgEquiv_mul_apply_interval`): pointwise evaluation
     $((\Theta(\varphi))(f))(x, y) = \Psi(f)(\varphi([x, y]))$, expansion on linear combinations of
     intervals, and Dirichlet convolution consistency.
3. **Section 4 — On the Group $\mathrm{Aut}(I(X, F))$**:
   - **Proposition 4.1** (`diagSubalgebraEquivPiBlockAlg`, `strictNonUnitalEquivOffDiagProduct`,
     `strictLeftLinearEquivOffDiagProduct`, `strictRightLinearEquivOffDiagProduct`): canonical
     $F$-algebra isomorphism $L_1 \simeq_F \prod_{x \in X} R_x$ (where $R_x = e_x A e_x$ has unit
     $e_x$), canonical non-unital $F$-algebra isomorphism $M_1 \simeq_F \prod_{x \ne y} M_{x, y}$,
     and canonical $L_1$–$L_1$-bimodule isomorphism $M_1 \simeq \prod_{x \ne y} M_{x, y}$.
   - Inner automorphisms $\mathrm{In}(\mathrm{Aut}\, A) = \mathrm{In}_1(\mathrm{Aut}\, A) \rtimes
     \mathrm{In}_0(\mathrm{Aut}\, A)$ (`isComplement'_innerOne_innerZero_autA`).
   - **Definition 4.2 & Proposition 4.3** (`MultiplicativeSystem`, `multSystemEquivMultAutA`):
     multiplicative systems $\{c_{xy} \in F^\times \mid x < y\}$ and their group isomorphism with
     $\mathrm{Mult}\, A$.
   - **Theorem 4.4** (`autIncidenceAlgebra_isComplement'`, `innerOne_mult_autA_isComplement'`,
     `autIncidenceAlgebraSemidirectEquiv`, `innerOneMultAutASemidirectEquiv`):
     $\mathrm{Aut}\, A = (\mathrm{In}(\mathrm{Aut}\, A) \cdot \mathrm{Mult}\, A) \rtimes
     \mathrm{Aut}_A X = (\mathrm{In}_1(\mathrm{Aut}\, A) \rtimes \mathrm{Mult}\, A) \rtimes
     \mathrm{Aut}_A X$.

## Source correspondence

- `main.tex` (`arXiv:2312.05504v1`, lines 56–271):
  Lemma 2.1, Lemma 2.2, Proposition 3.1, Proposition 4.1, Definition 4.2, Proposition 4.3,
  Theorem 4.4.

## Formalization Notes

None in Chapter I (in Section 3 line 138, the prose writes $\Psi^*\Gamma$ once before expanding
$(\Theta(\varphi))(f) = ((\Phi^*\Gamma)(\varphi))(f) = \Phi(\Psi(f)\varphi)$ on lines 140–145; we
formalize $\Theta = \Phi^* \circ \Gamma$ matching lines 140–189 and Proposition 3.1).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2312_05504

open Finset MulOpposite WithConv IncidenceCoalgebra IncidenceAlgebra

/-! ### Section 2: Coalgebras and Dual Algebras (Lemmas 2.1 and 2.2) -/

section Section2

variable {F C : Type*} [Field F] [AddCommGroup C] [Module F C]

/-- **Lemma 2.1**: Let $\chi, \xi \in C^*$ and let $c \in C$ have Sweedler representation
$\Delta(c) = \sum_{i \in I} a_i \otimes b_i$. Then in the dual convolution algebra $C^*$,
$(\chi * \xi)(c) = \sum_{i \in I} \chi(a_i)\, \xi(b_i)$. -/
theorem convMul_apply_of_repr [Coalgebra F C]
    (χ ξ : TauCeti.ConvolutionDual F C) (c : C) {ι : Type*} (R : Coalgebra.Repr F c ι) :
    (χ * ξ).ofConv c = ∑ i ∈ R.index, χ.ofConv (R.left i) * ξ.ofConv (R.right i) :=
  R.convMul_apply χ ξ

variable (F C) in
/-- The transpose map $\Gamma : \mathrm{End}_F(C) \to \mathrm{End}_F(C^*)^{\mathrm{op}}$ sending a
linear operator $\varphi$ to $\varphi^*(\chi) = \chi \circ \varphi$. -/
def gammaEndAntiHom :
    Module.End F C →ₐ[F] (Module.End F (TauCeti.ConvolutionDual F C))ᵐᵒᵖ :=
  Coalgebra.dualEndAlgHom F C

@[simp]
theorem gammaEndAntiHom_apply_apply (φ : Module.End F C)
    (χ : TauCeti.ConvolutionDual F C) (c : C) :
    ((gammaEndAntiHom F C φ).unop χ).ofConv c = χ.ofConv (φ c) := rfl

/-- **Lemma 2.2 (Algebra part)**: The mapping $\Gamma : \mathrm{End}_F(C) \to
\mathrm{End}_F(C^*)^{\mathrm{op}}$ is an injective $F$-algebra anti-homomorphism. -/
theorem gammaEndAntiHom_injective : Function.Injective (gammaEndAntiHom F C) :=
  Coalgebra.dualEndAlgHom_injective_of_free

variable (F C) in
/-- The transpose map $\Gamma : \mathrm{Aut}_F(C) \to \mathrm{Aut}_F(C^*)^{\mathrm{op}}$ on linear
automorphisms `C ≃ₗ[F] C`. -/
def gammaLinearAutAntiHom :
    (C ≃ₗ[F] C) →* (TauCeti.ConvolutionDual F C ≃ₗ[F] TauCeti.ConvolutionDual F C)ᵐᵒᵖ where
  toFun φ := op
    { __ := Coalgebra.dualConvMap φ.toLinearMap
      invFun := Coalgebra.dualConvMap φ.symm.toLinearMap
      left_inv := fun χ ↦ by apply WithConv.ofConv_injective; ext c; simp
      right_inv := fun χ ↦ by apply WithConv.ofConv_injective; ext c; simp }
  map_one' := by
    apply unop_injective
    ext χ c
    rfl
  map_mul' φ ψ := by
    apply unop_injective
    ext χ c
    rfl

@[simp]
theorem gammaLinearAutAntiHom_apply_apply (φ : C ≃ₗ[F] C)
    (χ : TauCeti.ConvolutionDual F C) (c : C) :
    ((gammaLinearAutAntiHom F C φ).unop χ).ofConv c = χ.ofConv (φ c) := rfl

/-- **Lemma 2.2 (Group part)**: The mapping $\Gamma : \mathrm{Aut}_F(C) \to
\mathrm{Aut}_F(C^*)^{\mathrm{op}}$ on $F$-linear automorphisms is an injective group
anti-homomorphism. -/
theorem gammaLinearAutAntiHom_injective :
    Function.Injective (gammaLinearAutAntiHom F C) := by
  intro φ ψ h
  ext c
  have hinj : Coalgebra.dualConvMap φ.toLinearMap = Coalgebra.dualConvMap ψ.toLinearMap := by
    ext χ x
    exact congrArg (fun e ↦ (e.unop χ).ofConv x) h
  exact LinearMap.congr_fun (Coalgebra.dualConvMap_injective_of_free hinj) c

end Section2

/-! ### Section 3: Dual Algebra of `Co(X, F)` and Incidence Algebra `I(X, F)` (Proposition 3.1) -/

section Section3

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Canonical $F$-algebra isomorphism $\Phi : \mathrm{Co}(X, F)^* \simeq_F I(X, F)$. -/
noncomputable abbrev phiAlgEquiv :
    TauCeti.ConvolutionDual F (IncidenceCoalgebra F X) ≃ₐ[F] IncidenceAlgebra F X :=
  IncidenceCoalgebra.convDualAlgEquiv

/-- Canonical inverse $F$-algebra isomorphism $\Psi : I(X, F) \simeq_F \mathrm{Co}(X, F)^*$. -/
noncomputable abbrev psiAlgEquiv :
    IncidenceAlgebra F X ≃ₐ[F] TauCeti.ConvolutionDual F (IncidenceCoalgebra F X) :=
  IncidenceCoalgebra.convDualAlgEquiv.symm

/-- Induced $F$-algebra isomorphism
$\Phi^* : \mathrm{End}_F(\mathrm{Co}(X, F)^*) \simeq_F \mathrm{End}_F(I(X, F))$ given by
$\Phi^*(\eta) = \Phi \circ \eta \circ \Psi$. -/
noncomputable def phiStarEndEquiv :
    Module.End F (TauCeti.ConvolutionDual F (IncidenceCoalgebra F X)) ≃ₐ[F]
      Module.End F (IncidenceAlgebra F X) where
  toFun η := (phiAlgEquiv F X).toLinearMap.comp (η.comp (psiAlgEquiv F X).toLinearMap)
  invFun ξ := (psiAlgEquiv F X).toLinearMap.comp (ξ.comp (phiAlgEquiv F X).toLinearMap)
  left_inv η := by
    ext χ p
    change (psiAlgEquiv F X (phiAlgEquiv F X (η (psiAlgEquiv F X (phiAlgEquiv F X χ))))).ofConv
      (interval F p.le) = (η χ).ofConv (interval F p.le)
    simp
  right_inv ξ := by
    ext f a b _
    change phiAlgEquiv F X (psiAlgEquiv F X (ξ (phiAlgEquiv F X (psiAlgEquiv F X f)))) a b =
      ξ f a b
    simp
  map_mul' η₁ η₂ := by
    ext f a b _
    change phiAlgEquiv F X (η₁ (η₂ (psiAlgEquiv F X f))) a b =
      phiAlgEquiv F X (η₁ (psiAlgEquiv F X (phiAlgEquiv F X (η₂ (psiAlgEquiv F X f))))) a b
    simp
  map_add' η₁ η₂ := by
    ext f a b _
    change phiAlgEquiv F X ((η₁ + η₂) (psiAlgEquiv F X f)) a b =
      phiAlgEquiv F X (η₁ (psiAlgEquiv F X f)) a b +
        phiAlgEquiv F X (η₂ (psiAlgEquiv F X f)) a b
    rw [LinearMap.add_apply, map_add, IncidenceAlgebra.add_apply]
  commutes' r := by
    ext f a b _
    change phiAlgEquiv F X (r • psiAlgEquiv F X f) a b = r • f a b
    simp

/-- Inverse $F$-algebra isomorphism
$\Psi^* : \mathrm{End}_F(I(X, F)) \simeq_F \mathrm{End}_F(\mathrm{Co}(X, F)^*)$ given by
$\Psi^*(\xi) = \Psi \circ \xi \circ \Phi$. -/
noncomputable def psiStarEndEquiv :
    Module.End F (IncidenceAlgebra F X) ≃ₐ[F]
      Module.End F (TauCeti.ConvolutionDual F (IncidenceCoalgebra F X)) :=
  (phiStarEndEquiv F X).symm

@[simp]
theorem phiStarEndEquiv_apply (η : Module.End F
    (TauCeti.ConvolutionDual F (IncidenceCoalgebra F X))) (f : IncidenceAlgebra F X) :
    phiStarEndEquiv F X η f = phiAlgEquiv F X (η (psiAlgEquiv F X f)) := rfl

@[simp]
theorem psiStarEndEquiv_apply (ξ : Module.End F (IncidenceAlgebra F X))
    (χ : TauCeti.ConvolutionDual F (IncidenceCoalgebra F X)) :
    psiStarEndEquiv F X ξ χ = psiAlgEquiv F X (ξ (phiAlgEquiv F X χ)) := rfl

/-- The injective $F$-algebra anti-homomorphism
$\Theta = \Phi^* \circ \Gamma : \mathrm{End}_F(\mathrm{Co}(X, F)) \to
\mathrm{End}_F(I(X, F))^{\mathrm{op}}$ sending $\varphi$ to $f \mapsto \Phi(\Psi(f) \circ \varphi)$.
-/
noncomputable def thetaEndAntiHom :
    Module.End F (IncidenceCoalgebra F X) →ₐ[F]
      (Module.End F (IncidenceAlgebra F X))ᵐᵒᵖ where
  toFun φ := op (phiStarEndEquiv F X (gammaEndAntiHom F (IncidenceCoalgebra F X) φ).unop)
  map_one' := by
    apply unop_injective
    ext f a b _
    change phiAlgEquiv F X (psiAlgEquiv F X f) a b = f a b
    simp
  map_mul' φ₁ φ₂ := by
    apply unop_injective
    have hmul : (gammaEndAntiHom F (IncidenceCoalgebra F X) (φ₁ * φ₂)).unop =
        (gammaEndAntiHom F (IncidenceCoalgebra F X) φ₂).unop *
          (gammaEndAntiHom F (IncidenceCoalgebra F X) φ₁).unop :=
      congrArg unop (map_mul (gammaEndAntiHom F (IncidenceCoalgebra F X)) φ₁ φ₂)
    rw [hmul, map_mul]
    rfl
  map_zero' := by
    apply unop_injective
    ext f a b _
    change phiAlgEquiv F X 0 a b = 0
    simp
  map_add' φ₁ φ₂ := by
    apply unop_injective
    have hadd : (gammaEndAntiHom F (IncidenceCoalgebra F X) (φ₁ + φ₂)).unop =
        (gammaEndAntiHom F (IncidenceCoalgebra F X) φ₁).unop +
          (gammaEndAntiHom F (IncidenceCoalgebra F X) φ₂).unop :=
      congrArg unop (map_add (gammaEndAntiHom F (IncidenceCoalgebra F X)) φ₁ φ₂)
    rw [hadd, map_add]
    rfl
  commutes' r := by
    apply unop_injective
    have hc : (gammaEndAntiHom F (IncidenceCoalgebra F X)
        (algebraMap F (Module.End F (IncidenceCoalgebra F X)) r)).unop =
        algebraMap F (Module.End F (TauCeti.ConvolutionDual F (IncidenceCoalgebra F X))) r :=
      congrArg unop ((gammaEndAntiHom F (IncidenceCoalgebra F X)).commutes r)
    rw [unop_op, hc, (phiStarEndEquiv F X).commutes]
    rfl

variable {F X} in
/-- $\Theta$ is an injective $F$-algebra anti-homomorphism (`antimonomorphism`). -/
theorem thetaEndAntiHom_injective :
    Function.Injective (thetaEndAntiHom F X) := by
  intro φ₁ φ₂ h
  have h1 := (phiStarEndEquiv F X).injective (congrArg unop h)
  exact gammaEndAntiHom_injective (unop_injective h1)

variable {F X} in
/-- **Proposition 3.1(1)**: For $\varphi \in \mathrm{End}_F(\mathrm{Co}(X, F))$,
$f \in I(X, F)$, and $x \le y$ in $X$,
$((\Theta(\varphi))(f))(x, y) = \Psi(f)(\varphi([x, y]))$. -/
theorem thetaEnd_apply_apply (φ : Module.End F (IncidenceCoalgebra F X))
    (f : IncidenceAlgebra F X) {x y : X} (hxy : x ≤ y) :
    ((thetaEndAntiHom F X φ).unop f) x y =
      (psiAlgEquiv F X f).ofConv (φ (interval F hxy)) := by
  change phiAlgEquiv F X
    ((gammaEndAntiHom F (IncidenceCoalgebra F X) φ).unop (psiAlgEquiv F X f)) x y = _
  rw [convDualAlgEquiv_apply _ hxy]
  rfl

variable {F X} in
/-- **Proposition 3.1(1), special case $\varphi = 1$**: $\Psi(f)([x, y]) = f(x, y)$ for all
$x \le y$. -/
theorem psiAlgEquiv_apply_interval (f : IncidenceAlgebra F X) {x y : X} (hxy : x ≤ y) :
    (psiAlgEquiv F X f).ofConv (interval F hxy) = f x y :=
  convDualAlgEquiv_symm_apply_interval f hxy

variable {F X} in
/-- **Proposition 3.1(2)**: If $\varphi([x, y]) = \sum_{i \in s} \alpha_i [x_i, y_i]$ for intervals
$p_i = [x_i, y_i]$, then
$((\Theta(\varphi))(f))(x, y) = \sum_{i \in s} \alpha_i f(x_i, y_i)$. -/
theorem thetaEnd_apply_of_sum_intervals (φ : Module.End F (IncidenceCoalgebra F X))
    (f : IncidenceAlgebra F X) {x y : X} (hxy : x ≤ y)
    {ι : Type*} (s : Finset ι) (α : ι → F) (p : ι → IncidenceInterval X)
    (hφ : φ (interval F hxy) = ∑ i ∈ s, α i • interval F (p i).le) :
    ((thetaEndAntiHom F X φ).unop f) x y = ∑ i ∈ s, α i * f (p i).fst (p i).snd := by
  rw [thetaEnd_apply_apply φ f hxy, hφ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, psiAlgEquiv_apply_interval f (p i).le]

variable {F X} in
/-- Convolution consistency in Section 3 (line 193):
$(\Psi(f) * \Psi(g))([x, y]) = \Psi(f g)([x, y]) = \sum_{x \le z \le y} f(x, z) g(z, y)$. -/
theorem psiAlgEquiv_mul_apply_interval (f g : IncidenceAlgebra F X) {x y : X} (hxy : x ≤ y) :
    (psiAlgEquiv F X f * psiAlgEquiv F X g).ofConv (interval F hxy) =
      ∑ z ∈ Icc x y, f x z * g z y := by
  rw [← map_mul (psiAlgEquiv F X) f g, psiAlgEquiv_apply_interval _ hxy,
    IncidenceAlgebra.mul_apply]

end Section3

/-! ### Section 4: On the Group `Aut(I(X, F))` (Prop 4.1, Def 4.2, Prop 4.3, Thm 4.4) -/

section Section4

/-- The off-diagonal product $\prod_{x \ne y} M_{x, y}$ from Section 4 (lines 221–228), equipped
with the convolution multiplication $d_{x, y} = \sum_{x \le z \le y} g_{x, z} h_{z, y}$ and
$L_1$–$L_1$-bimodule structure. (Note that $M_{x, y} = 0$ unless $x < y$.) -/
structure OffDiagProduct (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] :
    Type _ where
  /-- Coordinate in $M_{x, y}$ for each pair $x \ne y$. -/
  entry : ∀ p : {p : X × X // p.1 ≠ p.2}, offDiagSubmodule F X p.1.1 p.1.2

section OffDiagProductBasic

variable {F X : Type*} [Field F] [PartialOrder X] [LocallyFiniteOrder X]

@[ext]
theorem OffDiagProduct.ext {g h : OffDiagProduct F X}
    (H : ∀ p, g.entry p = h.entry p) : g = h := by
  cases g
  cases h
  congr
  exact funext H

instance instZeroOffDiagProduct : Zero (OffDiagProduct F X) where
  zero := ⟨fun _ ↦ 0⟩

instance instAddOffDiagProduct : Add (OffDiagProduct F X) where
  add g h := ⟨fun p ↦ g.entry p + h.entry p⟩

instance instNegOffDiagProduct : Neg (OffDiagProduct F X) where
  neg g := ⟨fun p ↦ -g.entry p⟩

instance instSubOffDiagProduct : Sub (OffDiagProduct F X) where
  sub g h := ⟨fun p ↦ g.entry p - h.entry p⟩

instance instSMulNatOffDiagProduct : SMul ℕ (OffDiagProduct F X) where
  smul n g := ⟨fun p ↦ n • g.entry p⟩

instance instSMulIntOffDiagProduct : SMul ℤ (OffDiagProduct F X) where
  smul z g := ⟨fun p ↦ z • g.entry p⟩

@[simp]
theorem OffDiagProduct.zero_entry (p : {p : X × X // p.1 ≠ p.2}) :
    (0 : OffDiagProduct F X).entry p = 0 := rfl

@[simp]
theorem OffDiagProduct.add_entry (g h : OffDiagProduct F X) (p : {p : X × X // p.1 ≠ p.2}) :
    (g + h).entry p = g.entry p + h.entry p := rfl

instance instAddCommGroupOffDiagProduct : AddCommGroup (OffDiagProduct F X) where
  add_assoc _ _ _ := OffDiagProduct.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := OffDiagProduct.ext fun _ ↦ zero_add _
  add_zero _ := OffDiagProduct.ext fun _ ↦ add_zero _
  nsmul n g := n • g
  nsmul_zero _ := OffDiagProduct.ext fun _ ↦ zero_smul _ _
  nsmul_succ _ _ := OffDiagProduct.ext fun _ ↦ succ_nsmul _ _
  sub_eq_add_neg _ _ := OffDiagProduct.ext fun _ ↦ sub_eq_add_neg _ _
  zsmul z g := z • g
  zsmul_zero' _ := OffDiagProduct.ext fun _ ↦ zero_smul _ _
  zsmul_succ' n a := OffDiagProduct.ext fun p ↦ SubNegMonoid.zsmul_succ' n (a.entry p)
  zsmul_neg' n a := OffDiagProduct.ext fun p ↦ SubNegMonoid.zsmul_neg' n (a.entry p)
  neg_add_cancel _ := OffDiagProduct.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := OffDiagProduct.ext fun _ ↦ add_comm _ _

instance instSMulOffDiagProduct : SMul F (OffDiagProduct F X) where
  smul r g := ⟨fun p ↦ r • g.entry p⟩

@[simp]
theorem OffDiagProduct.smul_entry (r : F) (g : OffDiagProduct F X) (p : {p : X × X // p.1 ≠ p.2}) :
    (r • g).entry p = r • g.entry p := rfl

instance instModuleOffDiagProduct : Module F (OffDiagProduct F X) where
  one_smul g := OffDiagProduct.ext fun p ↦ one_smul F (g.entry p)
  mul_smul r s g := OffDiagProduct.ext fun p ↦ mul_smul r s (g.entry p)
  smul_zero r := OffDiagProduct.ext fun _ ↦ smul_zero r
  smul_add r g h := OffDiagProduct.ext fun p ↦ smul_add r (g.entry p) (h.entry p)
  add_smul r s g := OffDiagProduct.ext fun p ↦ add_smul r s (g.entry p)
  zero_smul g := OffDiagProduct.ext fun p ↦ zero_smul F (g.entry p)

end OffDiagProductBasic

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The diagonal block $R_x = e_x A e_x$ (`diagBlock F X x`) equipped with its unital commutative
$F$-algebra structure with identity element $e_x$ (`diagUnit F x`), matching Section 4 line 212. -/
abbrev DiagBlockAlg (x : X) : Type _ := diagBlock F X x

instance instOneDiagBlockAlg (x : X) : One (DiagBlockAlg F X x) where
  one := ⟨diagUnit F x, fun z y hne ↦ by
    rw [diagUnit_apply]
    split_ifs with h
    · exact (hne (Prod.ext h.1 h.2)).elim
    · rfl⟩

@[simp]
theorem coe_one_diagBlockAlg (x : X) :
    ((1 : DiagBlockAlg F X x) : IncidenceAlgebra F X) = diagUnit F x := rfl

instance instCommRingDiagBlockAlg (x : X) : CommRing (DiagBlockAlg F X x) where
  __ := (diagBlock F X x).toNonUnitalRing
  __ := instOneDiagBlockAlg F X x
  one_mul f := by
    apply Subtype.ext
    ext a b _
    change (diagUnit F x * f.1) a b = f.1 a b
    rw [diagUnit_mul_apply]
    by_cases hax : a = x
    · subst hax; simp
    · simp only [hax, ↓reduceIte]
      exact (f.2 a b fun h ↦ hax (congrArg Prod.fst h)).symm
  mul_one f := by
    apply Subtype.ext
    ext a b _
    change (f.1 * diagUnit F x) a b = f.1 a b
    rw [mul_diagUnit_apply]
    by_cases hbx : b = x
    · subst hbx; simp
    · simp only [hbx, ↓reduceIte]
      exact (f.2 a b fun h ↦ hbx (congrArg Prod.snd h)).symm
  mul_comm f g := by
    apply Subtype.ext
    ext a b _
    change (f.1 * g.1) a b = (g.1 * f.1) a b
    by_cases h : (a, b) = (x, x)
    · have ha : a = x := congrArg Prod.fst h
      have hb : b = x := congrArg Prod.snd h
      subst ha hb
      simp [IncidenceAlgebra.mul_apply, mul_comm]
    · have h1 := (diagBlock F X x).mul_mem f.2 g.2 a b h
      have h2 := (diagBlock F X x).mul_mem g.2 f.2 a b h
      exact h1.trans h2.symm
  natCast n := ⟨(n : F) • diagUnit F x, fun z y hne ↦ by
    rw [constSMul_apply, diagUnit_apply]
    split_ifs with h
    · exact (hne (Prod.ext h.1 h.2)).elim
    · simp⟩
  natCast_zero := by apply Subtype.ext; ext a b _; simp
  natCast_succ n := by
    apply Subtype.ext; ext a b _
    change ((n + 1 : ℕ) : F) • diagUnit F x a b =
      (n : F) • diagUnit F x a b + diagUnit F x a b
    push_cast
    rw [add_smul, one_smul]
  intCast z := ⟨(z : F) • diagUnit F x, fun s t hne ↦ by
    rw [constSMul_apply, diagUnit_apply]
    split_ifs with h
    · exact (hne (Prod.ext h.1 h.2)).elim
    · simp⟩
  intCast_ofNat n := by
    apply Subtype.ext; ext a b _
    change ((n : ℤ) : F) • diagUnit F x a b = (n : F) • diagUnit F x a b
    simp
  intCast_negSucc n := by
    apply Subtype.ext; ext a b _
    change (Int.negSucc n : F) • diagUnit F x a b = -(((n + 1 : ℕ) : F) • diagUnit F x a b)
    push_cast
    rw [neg_smul]

instance instAlgebraDiagBlockAlg (x : X) : Algebra F (DiagBlockAlg F X x) :=
  Algebra.ofModule
    (fun r f g ↦ Subtype.ext (smul_mul_assoc r f.1 g.1))
    (fun r f g ↦ Subtype.ext (mul_smul_comm r f.1 g.1))

/-- **Proposition 4.1 (Diagonal algebra isomorphism)**: Canonical unital $F$-algebra isomorphism
$L_1 \simeq_F \prod_{x \in X} R_x$. -/
def diagSubalgebraEquivPiBlockAlg :
    diagSubalgebra F X ≃ₐ[F] (∀ x : X, DiagBlockAlg F X x) where
  __ := diagSubalgebraEquivPiBlock F X
  map_mul' f g := by
    funext x
    apply Subtype.ext
    exact diagSubalgebraEquivPiBlock_mul F X f g x
  commutes' r := by
    funext x
    apply Subtype.ext
    ext a b _
    change (diagUnit F x * (algebraMap F (diagSubalgebra F X) r).1 * diagUnit F x) a b =
      (r • diagUnit F x) a b
    rw [diagUnit_mul_apply_mul_diagUnit, Subalgebra.coe_algebraMap,
      Algebra.algebraMap_eq_smul_one, constSMul_apply, constSMul_apply, diagUnit_apply,
      IncidenceAlgebra.one_apply]
    by_cases hax : a = x ∧ b = x
    · obtain ⟨ha, hb⟩ := hax
      subst ha hb
      simp
    · simp [hax]

/-- Off-diagonal projection + assembly linear equivalence $M_1 \simeq_F \prod_{x \ne y} M_{x, y}$.
For $x \not\le y$ with $x \ne y$, $M_{x, y} = 0$, matching `strictSubmoduleEquivPi`. -/
def strictLinearEquivOffDiagProduct :
    (strictNonUnitalSubalgebra F X).toSubmodule ≃ₗ[F] OffDiagProduct F X where
  toFun g := ⟨fun p ↦
    ⟨diagUnit F p.1.1 * g.1 * diagUnit F p.1.2, fun s t hne ↦ by
      rw [diagUnit_mul_apply_mul_diagUnit]
      simp [show ¬(s = p.1.1 ∧ t = p.1.2) from fun h ↦ hne (Prod.ext h.1 h.2)]⟩⟩
  invFun h :=
    ⟨⟨fun a b ↦ if hab : a = b then 0 else (h.entry ⟨(a, b), hab⟩).1 a b, fun a b hab ↦ by
        by_cases heq : a = b
        · simp [heq]
        · rw [dite_eq_right_of_eq_false (eq_false heq)]
          exact apply_eq_zero_of_not_le hab (h.entry ⟨(a, b), heq⟩).1⟩,
      fun x ↦ by simp⟩
  left_inv g := by
    apply Subtype.ext
    ext a b _
    change (if hab : a = b then 0 else (diagUnit F a * g.1 * diagUnit F b) a b) = g.1 a b
    by_cases hab : a = b
    · subst hab
      simp [g.2 a]
    · rw [dite_eq_right_of_eq_false (eq_false hab), diagUnit_mul_apply_mul_diagUnit]
      simp
  right_inv h := by
    apply OffDiagProduct.ext
    intro p
    apply Subtype.ext
    ext a b _
    change (diagUnit F p.1.1 *
      ⟨fun u v ↦ if huv : u = v then 0 else (h.entry ⟨(u, v), huv⟩).1 u v, _⟩ *
        diagUnit F p.1.2) a b = (h.entry p).1 a b
    rw [diagUnit_mul_apply_mul_diagUnit]
    by_cases hp : a = p.1.1 ∧ b = p.1.2
    · obtain ⟨ha, hb⟩ := hp
      subst ha hb
      simp [p.2]
    · have hne : (a, b) ≠ (p.1.1, p.1.2) :=
        fun heq ↦ hp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      simp [hp, (h.entry p).2 a b hne]
  map_add' g₁ g₂ := by
    apply OffDiagProduct.ext
    intro p
    apply Subtype.ext
    ext a b _
    change (diagUnit F p.1.1 * (g₁.1 + g₂.1) * diagUnit F p.1.2) a b =
      (diagUnit F p.1.1 * g₁.1 * diagUnit F p.1.2) a b +
        (diagUnit F p.1.1 * g₂.1 * diagUnit F p.1.2) a b
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit,
      diagUnit_mul_apply_mul_diagUnit]
    split_ifs <;> simp
  map_smul' r g := by
    apply OffDiagProduct.ext
    intro p
    apply Subtype.ext
    ext a b _
    change (diagUnit F p.1.1 * (r • g.1) * diagUnit F p.1.2) a b =
      r • (diagUnit F p.1.1 * g.1 * diagUnit F p.1.2) a b
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
    split_ifs <;> simp

/-- Explicit convolution multiplication on `OffDiagProduct F X` (`main.tex` lines 223–226):
$(g \cdot h)_{x, y} = e_x \cdot \bigl(\sum_{x \le z \le y} g_{x, z} h_{z, y}\bigr) \cdot e_y$
(where the boundary terms $z = x$ and $z = y$ are $0$). -/
instance instMulOffDiagProduct : Mul (OffDiagProduct F X) where
  mul g h := ⟨fun p ↦
    ⟨diagUnit F p.1.1 *
      (∑ z ∈ (Icc p.1.1 p.1.2).erase p.1.1 |>.erase p.1.2,
        if hxz : p.1.1 = z then 0 else if hzy : z = p.1.2 then 0 else
          (g.entry ⟨(p.1.1, z), hxz⟩).1 * (h.entry ⟨(z, p.1.2), hzy⟩).1) * diagUnit F p.1.2,
      fun s t hne ↦ by
        rw [diagUnit_mul_apply_mul_diagUnit]
        simp [show ¬(s = p.1.1 ∧ t = p.1.2) from fun hh ↦ hne (Prod.ext hh.1 hh.2)]⟩⟩

theorem strictLinearEquivOffDiagProduct_map_mul
    (g h : strictNonUnitalSubalgebra F X) :
    strictLinearEquivOffDiagProduct F X (g * h) =
      strictLinearEquivOffDiagProduct F X g * strictLinearEquivOffDiagProduct F X h := by
  have hsum_apply (s : Finset X) (φ : X → IncidenceAlgebra F X) (u v : X) :
      (∑ z ∈ s, φ z) u v = ∑ z ∈ s, φ z u v := by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons z s _ ih => rw [sum_cons, sum_cons, IncidenceAlgebra.add_apply, ih]
  apply OffDiagProduct.ext
  intro p
  apply Subtype.ext
  ext a b _
  change (diagUnit F p.1.1 * (g.1 * h.1) * diagUnit F p.1.2) a b =
    (diagUnit F p.1.1 *
      (∑ z ∈ (Icc p.1.1 p.1.2).erase p.1.1 |>.erase p.1.2,
        if hxz : p.1.1 = z then 0 else if hzy : z = p.1.2 then 0 else
          (diagUnit F p.1.1 * g.1 * diagUnit F z) *
            (diagUnit F z * h.1 * diagUnit F p.1.2)) * diagUnit F p.1.2) a b
  rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
  split_ifs with hp
  · rw [IncidenceAlgebra.mul_apply, hsum_apply]
    have hsub : ((Icc p.1.1 p.1.2).erase p.1.1).erase p.1.2 ⊆ Icc p.1.1 p.1.2 :=
      (erase_subset _ _).trans (erase_subset _ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzb : z ≠ p.1.2 := (mem_erase.mp hz).1
      have hza : z ≠ p.1.1 := (mem_erase.mp (mem_erase.mp hz).2).1
      have haz : p.1.1 ≠ z := hza.symm
      obtain ⟨hpz, hzp⟩ := mem_Icc.mp (hsub hz)
      rw [dite_eq_right_of_eq_false (eq_false haz), dite_eq_right_of_eq_false (eq_false hzb),
        IncidenceAlgebra.mul_apply, Finset.sum_eq_single z]
      · rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
        simp
      · intro w _ hwz
        rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
        simp [hwz]
      · intro hnot
        exact (hnot (mem_Icc.mpr ⟨hpz, hzp⟩)).elim
    · intro z hz hnot
      by_cases hza : z = p.1.1
      · rw [hza]; simp [g.2 p.1.1]
      · by_cases hzb : z = p.1.2
        · rw [hzb]; simp [h.2 p.1.2]
        · exfalso
          exact hnot (mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, hz⟩⟩)
  · rfl

instance instNonUnitalRingOffDiagProduct : NonUnitalRing (OffDiagProduct F X) where
  __ := instAddCommGroupOffDiagProduct
  __ := instMulOffDiagProduct F X
  left_distrib a b c := by
    obtain ⟨ga, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective a
    obtain ⟨gb, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective b
    obtain ⟨gc, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective c
    rw [← map_add, ← strictLinearEquivOffDiagProduct_map_mul, mul_add, map_add,
      strictLinearEquivOffDiagProduct_map_mul, strictLinearEquivOffDiagProduct_map_mul]
  right_distrib a b c := by
    obtain ⟨ga, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective a
    obtain ⟨gb, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective b
    obtain ⟨gc, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective c
    rw [← map_add, ← strictLinearEquivOffDiagProduct_map_mul, add_mul, map_add,
      strictLinearEquivOffDiagProduct_map_mul, strictLinearEquivOffDiagProduct_map_mul]
  zero_mul a := by
    obtain ⟨ga, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective a
    rw [← (strictLinearEquivOffDiagProduct F X).map_zero,
      ← strictLinearEquivOffDiagProduct_map_mul, zero_mul,
      (strictLinearEquivOffDiagProduct F X).map_zero]
  mul_zero a := by
    obtain ⟨ga, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective a
    rw [← (strictLinearEquivOffDiagProduct F X).map_zero,
      ← strictLinearEquivOffDiagProduct_map_mul, mul_zero,
      (strictLinearEquivOffDiagProduct F X).map_zero]
  mul_assoc a b c := by
    obtain ⟨ga, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective a
    obtain ⟨gb, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective b
    obtain ⟨gc, rfl⟩ := (strictLinearEquivOffDiagProduct F X).surjective c
    rw [← strictLinearEquivOffDiagProduct_map_mul, ← strictLinearEquivOffDiagProduct_map_mul,
      mul_assoc, strictLinearEquivOffDiagProduct_map_mul,
      strictLinearEquivOffDiagProduct_map_mul]

instance instSMulLeftDiagOffDiagProduct :
    SMul (diagSubalgebra F X) (OffDiagProduct F X) where
  smul l h := ⟨fun p ↦ l.1 p.1.1 p.1.1 • h.entry p⟩

@[simp]
theorem OffDiagProduct.left_smul_entry (l : diagSubalgebra F X) (h : OffDiagProduct F X)
    (p : {p : X × X // p.1 ≠ p.2}) :
    (l • h).entry p = l.1 p.1.1 p.1.1 • h.entry p := rfl

/-- Left $L_1$-module action on $\prod_{x \ne y} M_{x, y}$: $(l \cdot h)_{x, y} = l(x, x) h_{x, y}$.
-/
instance instLeftModuleOffDiagProduct :
    Module (diagSubalgebra F X) (OffDiagProduct F X) where
  one_smul h := OffDiagProduct.ext fun p ↦ by simp
  mul_smul l₁ l₂ h := OffDiagProduct.ext fun p ↦ by
    simp only [OffDiagProduct.left_smul_entry, Subalgebra.coe_mul, IncidenceAlgebra.mul_apply,
      Icc_self, sum_singleton, mul_smul]
  smul_zero l := OffDiagProduct.ext fun p ↦ smul_zero (l.1 p.1.1 p.1.1)
  smul_add l h₁ h₂ := OffDiagProduct.ext fun p ↦
    smul_add (l.1 p.1.1 p.1.1) (h₁.entry p) (h₂.entry p)
  add_smul l₁ l₂ h := OffDiagProduct.ext fun p ↦
    add_smul (l₁.1 p.1.1 p.1.1) (l₂.1 p.1.1 p.1.1) (h.entry p)
  zero_smul h := OffDiagProduct.ext fun p ↦ zero_smul F (h.entry p)

instance instSMulRightDiagOffDiagProduct :
    SMul (diagSubalgebra F X)ᵐᵒᵖ (OffDiagProduct F X) where
  smul l h := ⟨fun p ↦ (unop l).1 p.1.2 p.1.2 • h.entry p⟩

@[simp]
theorem OffDiagProduct.right_smul_entry (l : (diagSubalgebra F X)ᵐᵒᵖ) (h : OffDiagProduct F X)
    (p : {p : X × X // p.1 ≠ p.2}) :
    (l • h).entry p = (unop l).1 p.1.2 p.1.2 • h.entry p := rfl

/-- Right $L_1$-module action on $\prod_{x \ne y} M_{x, y}$:
$(h \cdot l)_{x, y} = l(y, y) h_{x, y}$. -/
instance instRightModuleOffDiagProduct :
    Module (diagSubalgebra F X)ᵐᵒᵖ (OffDiagProduct F X) where
  one_smul h := OffDiagProduct.ext fun p ↦ by simp
  mul_smul l₁ l₂ h := OffDiagProduct.ext fun p ↦ by
    simp only [OffDiagProduct.right_smul_entry, unop_mul, Subalgebra.coe_mul,
      IncidenceAlgebra.mul_apply, Icc_self, sum_singleton, mul_comm, mul_smul]
  smul_zero l := OffDiagProduct.ext fun p ↦ smul_zero ((unop l).1 p.1.2 p.1.2)
  smul_add l h₁ h₂ := OffDiagProduct.ext fun p ↦
    smul_add ((unop l).1 p.1.2 p.1.2) (h₁.entry p) (h₂.entry p)
  add_smul l₁ l₂ h := OffDiagProduct.ext fun p ↦
    add_smul ((unop l₁).1 p.1.2 p.1.2) ((unop l₂).1 p.1.2 p.1.2) (h.entry p)
  zero_smul h := OffDiagProduct.ext fun p ↦ zero_smul F (h.entry p)

/-- **Proposition 4.1 (Strict non-unital algebra isomorphism)**: Canonical non-unital $F$-algebra
isomorphism $M_1 \simeq_F \prod_{x \ne y} M_{x, y}$. -/
def strictNonUnitalEquivOffDiagProduct :
    strictNonUnitalSubalgebra F X ≃ₙₐ[F] OffDiagProduct F X where
  __ := (strictLinearEquivOffDiagProduct F X).toAddEquiv
  map_mul' := strictLinearEquivOffDiagProduct_map_mul F X
  map_smul' := (strictLinearEquivOffDiagProduct F X).map_smul'

/-- **Proposition 4.1 (Left $L_1$-module isomorphism)**: `strictLinearEquivOffDiagProduct` is a
canonical left $L_1$-linear isomorphism $M_1 \simeq_{L_1} \prod_{x \ne y} M_{x, y}$. -/
def strictLeftLinearEquivOffDiagProduct :
    strictNonUnitalSubalgebra F X ≃ₗ[diagSubalgebra F X] OffDiagProduct F X where
  __ := (strictLinearEquivOffDiagProduct F X).toAddEquiv
  map_smul' l g := by
    apply OffDiagProduct.ext
    intro p
    apply Subtype.ext
    ext a b _
    change (diagUnit F p.1.1 * (l.1 * g.1) * diagUnit F p.1.2) a b =
      l.1 p.1.1 p.1.1 * (diagUnit F p.1.1 * g.1 * diagUnit F p.1.2) a b
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
    split_ifs with hp
    · obtain ⟨ha, hb⟩ := hp
      subst ha hb
      by_cases hle : p.1.1 ≤ p.1.2
      · rw [IncidenceAlgebra.mul_apply, Finset.sum_eq_single p.1.1]
        · intro z _ hza
          rw [l.2 p.1.1 z hza.symm, zero_mul]
        · intro hnot
          exact (hnot (mem_Icc.mpr ⟨le_rfl, hle⟩)).elim
      · rw [apply_eq_zero_of_not_le hle, apply_eq_zero_of_not_le hle, mul_zero]
    · simp

/-- **Proposition 4.1 (Right $L_1$-module isomorphism)**: `strictLinearEquivOffDiagProduct` is a
canonical right $L_1$-linear isomorphism $M_1 \simeq_{L_1^{\mathrm{op}}} \prod_{x \ne y} M_{x, y}$,
completing the $L_1$–$L_1$-bimodule isomorphism. -/
def strictRightLinearEquivOffDiagProduct :
    strictNonUnitalSubalgebra F X ≃ₗ[(diagSubalgebra F X)ᵐᵒᵖ] OffDiagProduct F X where
  __ := (strictLinearEquivOffDiagProduct F X).toAddEquiv
  map_smul' l g := by
    apply OffDiagProduct.ext
    intro p
    apply Subtype.ext
    ext a b _
    change (diagUnit F p.1.1 * (g.1 * (unop l).1) * diagUnit F p.1.2) a b =
      (unop l).1 p.1.2 p.1.2 * (diagUnit F p.1.1 * g.1 * diagUnit F p.1.2) a b
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
    split_ifs with hp
    · obtain ⟨ha, hb⟩ := hp
      subst ha hb
      by_cases hle : p.1.1 ≤ p.1.2
      · rw [IncidenceAlgebra.mul_apply, Finset.sum_eq_single p.1.2, mul_comm]
        · intro z _ hzb
          rw [(unop l).2 z p.1.2 hzb, mul_zero]
        · intro hnot
          exact (hnot (mem_Icc.mpr ⟨hle, le_rfl⟩)).elim
      · rw [apply_eq_zero_of_not_le hle, apply_eq_zero_of_not_le hle, mul_zero]
    · simp

/-- Semidirect decomposition of inner automorphisms from Section 4 (line 235):
$\mathrm{In}(\mathrm{Aut}\, A) = \mathrm{In}_1(\mathrm{Aut}\, A) \rtimes
\mathrm{In}_0(\mathrm{Aut}\, A)$. -/
theorem isComplement'_innerOne_innerZero_autA :
    (innerOneAutSubgroup F X |>.subgroupOf (innerAutSubgroup F X)).IsComplement'
      (innerZeroAutSubgroup F X |>.subgroupOf (innerAutSubgroup F X)) :=
  isComplement'_innerOne_innerZero_in_inner F X

omit [LocallyFiniteOrder X] [DecidableEq X] in
/-- **Definition 4.2**: A multiplicative system $\{c_{xy} \in F^\times \mid x < y\}$ satisfying
$c_{xz} c_{zy} = c_{xy}$ for $x < z < y$. -/
abbrev MultiplicativeSystem := IncidenceAlgebra.MultiplicativeCocycle Fˣ X

/-- **Proposition 4.3**: Group isomorphism (in particular one-to-one correspondence) between
multiplicative systems $\{c_{xy} \in F^\times \mid x < y\}$ and multiplicative automorphisms
$\mathrm{Mult}\, A$ of $I(X, F)$. -/
noncomputable def multSystemEquivMultAutA :
    MultiplicativeSystem F X ≃* multAutSubgroup F X :=
  MultiplicativeCocycle.toMultAutEquiv F X

/-- **Theorem 4.4 (First decomposition)**: In $\mathrm{Aut}(I(X, F))$, the normal subgroup
$\mathrm{In}(\mathrm{Aut}\, A) \cdot \mathrm{Mult}\, A$ and the subgroup $\mathrm{Aut}_A X$ are
complementary:
$\mathrm{Aut}\, A = (\mathrm{In}(\mathrm{Aut}\, A) \cdot \mathrm{Mult}\, A) \rtimes
\mathrm{Aut}_A X$. -/
theorem autIncidenceAlgebra_isComplement' :
    (innerAutSubgroup F X ⊔ multAutSubgroup F X).IsComplement' (orderAutSubgroup F X) :=
  isComplement'_innerMult_order F X

/-- **Theorem 4.4 (Inner-multiplicative factor)**: Inside
$\mathrm{In}(\mathrm{Aut}\, A) \cdot \mathrm{Mult}\, A$, the normal subgroup
$\mathrm{In}_1(\mathrm{Aut}\, A)$ and $\mathrm{Mult}\, A$ are complementary:
$\mathrm{In}(\mathrm{Aut}\, A) \cdot \mathrm{Mult}\, A =
\mathrm{In}_1(\mathrm{Aut}\, A) \rtimes \mathrm{Mult}\, A$. -/
theorem innerOne_mult_autA_isComplement' :
    (innerOneAutSubgroup F X |>.subgroupOf
      (innerAutSubgroup F X ⊔ multAutSubgroup F X)).IsComplement'
    (multAutSubgroup F X |>.subgroupOf
      (innerAutSubgroup F X ⊔ multAutSubgroup F X)) :=
  isComplement'_innerOne_mult F X

/-- **Theorem 4.4 (Explicit outer semidirect isomorphism)**:
$(\mathrm{In}(\mathrm{Aut}\, A) \cdot \mathrm{Mult}\, A) \rtimes \mathrm{Aut}_A X \simeq^*
\mathrm{Aut}(I(X, F))$. -/
noncomputable def autIncidenceAlgebraSemidirectEquiv :
    let N := innerAutSubgroup F X ⊔ multAutSubgroup F X
    let K := orderAutSubgroup F X
    N ⋊[(N.normalizerMonoidHom).comp (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))] K ≃*
      (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) :=
  semidirectAutEquiv F X

/-- **Theorem 4.4 (Explicit inner-multiplicative semidirect isomorphism)**:
$\mathrm{In}_1(\mathrm{Aut}\, A) \rtimes \mathrm{Mult}\, A \simeq^*
(\mathrm{In}(\mathrm{Aut}\, A) \cdot \mathrm{Mult}\, A)$. -/
noncomputable def innerOneMultAutASemidirectEquiv :
    let G₀ := innerAutSubgroup F X ⊔ multAutSubgroup F X
    let H := (innerOneAutSubgroup F X).subgroupOf G₀
    let K := (multAutSubgroup F X).subgroupOf G₀
    have : H.Normal := Subgroup.normal_subgroupOf
    H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))] K ≃*
      G₀ :=
  semidirectInnerOneMultEquiv F X

end Section4

end Papers.arxiv_2312_05504
