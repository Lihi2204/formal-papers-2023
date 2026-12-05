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

public import Papers.arxiv_2312_05504.DualAlgebras

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chapter II (§§5–8): Automorphism Group of Incidence Coalgebras

This module formalizes Chapter II (Sections 5–8) of Krylov and Tuganbaev, *Incidence Coalgebras:
Automorphisms and Derivations* (`arXiv:2312.05504v1`), together with the proof-step counterexample
for Lemma 7.2(1) and a concrete joint non-vacuity witness on `Finset (Fin 2)` over `ℚ`:

1. **Section 5 — Group `Aut C`**:
   - **Lemma 5.1** (`dualAlgEquiv_coalgAut`, `gammaCoalgAutAntiHom`,
     `gammaCoalgAutAntiHom_injective`): if $\varphi \in \mathrm{Aut}\, C$, then
     $\varphi^* \in \mathrm{Aut}\, C^*$, giving an injective group anti-homomorphism
     $\Gamma : \mathrm{Aut}\, C \to (\mathrm{Aut}\, C^*)^{\mathrm{op}}$.
2. **Section 6 — Two Subgroups in `Aut C`**:
   - Group anti-monomorphism $\Theta : \mathrm{Aut}\, C \to (\mathrm{Aut}\, A)^{\mathrm{op}}$
     (`thetaAutAntiHom`, `thetaAutAntiHom_injective`).
   - Multiplicative coalgebra automorphisms $\mathrm{Mult}\, C$ (`multCoalgAut`,
     `multCoalgAutSubgroup`) and **Proposition 6.1** (`theta_multCoalgAut`,
     `multCoalgEquivMultAlg`): $\Theta$ restricts to a group isomorphism
     $\mathrm{Mult}\, C \simeq^* \mathrm{Mult}\, A$.
   - Order coalgebra automorphisms $q : \mathrm{Aut}\, X \to \mathrm{Aut}\, C$ (`coalgOrderAutHom`,
     `coalgOrderAutSubgroup`) and **Proposition 6.2** (`theta_comp_coalgOrderAutHom`,
     `coalgOrderAutEquivAlgOrderAut`, `gamma_comp_coalgOrderAutHom`): $\Theta \circ q = p$ and
     $\Theta$ restricts to a group anti-isomorphism $\mathrm{Aut}_C X \simeq^*
     (\mathrm{Aut}_A X)^{\mathrm{op}}$.
3. **Section 7 — Inner Automorphisms of `Co(X, F)`**:
   - **Definition 7.1** (`IsInnerCoalgAut`, `innerCoalgAutSubgroup`, `innerCoalgAut_normal`):
     an automorphism $\nu$ of an arbitrary coalgebra $C$ is inner iff $\nu^*$ is an inner
     automorphism of $C^*$.
   - Coefficients $\alpha_{x, y}(s, t) = h^{-1}(x, s) h(t, y)$ (`innerCoalgCoeff`) and
     **Lemma 7.2(1, 2, 3)** (`innerCoalgCoeff_mul`, `sum_innerCoalgCoeff_eq_zero_of_lt`,
     `innerCoalgCoeff_self`, `sum_innerCoalgCoeff_diag_eq_zero_of_lt`), plus the proof-step
     counterexample `exists_unit_diag_ne_one_counterexample` showing that $h(r, r) = 1$ fails for
     general units $h \in I(\mathrm{Fin}\, 2, \mathbb{Q})^\times$ even though Lemma 7.2(1) holds
     unconditionally via $h(r, r) h^{-1}(r, r) = 1$.
   - Explicit inner coalgebra automorphism $\nu_h$ (`unitToInnerCoalgAut`) and
     **Proposition 7.3** (`theta_unitToInnerCoalgAut`, `unitToInnerCoalgAut_mem_innerCoalgAut`).
   - **Corollaries 7.4 & 7.5** (`innerCoalgAutAntiEquiv`, `innerZeroCoalgAutSubgroup`,
     `innerOneCoalgAutSubgroup`, `isComplement'_innerOne_innerZero_coalgAut`,
     `semidirectInnerCoalgAutEquiv`): $\Theta$ restricts to a group anti-isomorphism
     $\mathrm{In}(\mathrm{Aut}\, C) \simeq^* (\mathrm{In}(\mathrm{Aut}\, A))^{\mathrm{op}}$, and
     $\mathrm{In}(\mathrm{Aut}\, C) = \mathrm{In}_1(\mathrm{Aut}\, C) \rtimes
     \mathrm{In}_0(\mathrm{Aut}\, C)$.
4. **Section 8 — Structure of Group `Aut C`**:
   - **Theorem 8.1(1) & (2)** (`thetaAutAntiEquiv`, `isComplement'_innerMult_order_coalgAut`,
     `isComplement'_innerOne_mult_coalgAut`, `semidirectCoalgAutEquiv`,
     `semidirectInnerOneMultCoalgAutEquiv`):
     $\mathrm{Aut}\, C = (\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C) \rtimes
     \mathrm{Aut}_C X = (\mathrm{In}_1(\mathrm{Aut}\, C) \rtimes \mathrm{Mult}\, C) \rtimes
     \mathrm{Aut}_C X$, and $\Theta : \mathrm{Aut}\, C \simeq^* (\mathrm{Aut}\, A)^{\mathrm{op}}$
     is a group anti-isomorphism.

## Source correspondence

- `main.tex` (`arXiv:2312.05504v1`, lines 272–526):
  Lemma 5.1, Proposition 6.1, Proposition 6.2, Definition 7.1, Lemma 7.2, Proposition 7.3,
  Corollary 7.4, Corollary 7.5, Theorem 8.1.

## Formalization Notes

- In the proof of Lemma 7.2(1) (`main.tex` line 397), for an arbitrary unit $h \in I(X, F)^\times$,
  the proof writes *"It remains to remark that $h(r, r) = 1 = h^{-1}(r, r)$, see [KryT23,
  Theorem 4.3]"*. For general units $h \in I(X, F)^\times$ over a field with $|F| > 2$, $h(r, r)$
  need only lie in $F^\times$ (`exists_unit_diag_ne_one_counterexample` exhibits $h = 2 \cdot 1$ on
  `Fin 2` over `ℚ` with $h(0, 0) = 2 \ne 1$). Lemma 7.2(1) itself remains unconditionally true as
  stated because $h(r, r) h^{-1}(r, r) = (h h^{-1})(r, r) = 1_A(r, r) = 1$ (`innerCoalgCoeff_mul`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_05504

open scoped TensorProduct CoalgAut
open Finset MulOpposite WithConv IncidenceCoalgebra IncidenceAlgebra

/-! ### Section 5: Group `Aut C` (Lemma 5.1) -/

section Section5

variable {F C : Type*} [Field F] [AddCommGroup C] [Module F C] [Coalgebra F C]

/-- **Lemma 5.1**: Every coalgebra automorphism $\varphi \in \mathrm{Aut}\, C$ induces an
$F$-algebra automorphism $\varphi^* \in \mathrm{Aut}\, C^*$ of the dual convolution algebra. -/
def dualAlgEquiv_coalgAut (φ : C ≃ₗc[F] C) :
    TauCeti.ConvolutionDual F C ≃ₐ[F] TauCeti.ConvolutionDual F C :=
  Coalgebra.dualAlgEquiv φ

variable (F C) in
/-- Group anti-homomorphism $\Gamma : \mathrm{Aut}\, C \to (\mathrm{Aut}\, C^*)^{\mathrm{op}}$
sending $\varphi$ to $\varphi^*$. -/
def gammaCoalgAutAntiHom :
    (C ≃ₗc[F] C) →* (TauCeti.ConvolutionDual F C ≃ₐ[F] TauCeti.ConvolutionDual F C)ᵐᵒᵖ :=
  Coalgebra.dualAutAntiHom F C

/-- **Lemma 5.1 (Injectivity)**: Over a field $F$, $\Gamma : \mathrm{Aut}\, C \to
(\mathrm{Aut}\, C^*)^{\mathrm{op}}$ is an injective group anti-homomorphism. -/
theorem gammaCoalgAutAntiHom_injective :
    Function.Injective (gammaCoalgAutAntiHom F C) :=
  Coalgebra.dualAutAntiHom_injective_of_free

end Section5

/-! ### Section 6: Two Subgroups in `Aut C` (`Mult C` and `Aut_C X`; Props 6.1 and 6.2) -/

section Section6

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- $F$-algebra automorphism group isomorphism $(\mathrm{Aut}\, C^*) \simeq^* (\mathrm{Aut}\, A)$
induced by $\Phi : C^* \simeq_F A$ via conjugation $\eta \mapsto \Phi \circ \eta \circ \Psi$. -/
noncomputable def phiStarAutEquiv :
    (TauCeti.ConvolutionDual F (IncidenceCoalgebra F X) ≃ₐ[F]
      TauCeti.ConvolutionDual F (IncidenceCoalgebra F X)) ≃*
    (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) where
  toFun η := (psiAlgEquiv F X).trans (η.trans (phiAlgEquiv F X))
  invFun ξ := (phiAlgEquiv F X).trans (ξ.trans (psiAlgEquiv F X))
  left_inv η := by
    apply AlgEquiv.ext
    intro χ
    change psiAlgEquiv F X (phiAlgEquiv F X (η (psiAlgEquiv F X (phiAlgEquiv F X χ)))) = η χ
    simp
  right_inv ξ := by
    apply AlgEquiv.ext
    intro f
    change phiAlgEquiv F X (psiAlgEquiv F X (ξ (phiAlgEquiv F X (psiAlgEquiv F X f)))) = ξ f
    simp
  map_mul' η₁ η₂ := by
    apply AlgEquiv.ext
    intro f
    change phiAlgEquiv F X (η₁ (η₂ (psiAlgEquiv F X f))) =
      phiAlgEquiv F X (η₁ (psiAlgEquiv F X (phiAlgEquiv F X (η₂ (psiAlgEquiv F X f)))))
    simp

/-- The group anti-monomorphism $\Theta : \mathrm{Aut}\, C \to (\mathrm{Aut}\, A)^{\mathrm{op}}$
induced by $\Gamma$ and $\Phi^*$. -/
noncomputable def thetaAutAntiHom :
    (IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) →*
      (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X)ᵐᵒᵖ where
  toFun φ := op (phiStarAutEquiv F X
    (gammaCoalgAutAntiHom F (IncidenceCoalgebra F X) φ).unop)
  map_one' := by
    apply unop_injective
    apply AlgEquiv.ext
    intro f
    change phiAlgEquiv F X (psiAlgEquiv F X f) = f
    simp
  map_mul' φ₁ φ₂ := by
    apply unop_injective
    have hmul : (gammaCoalgAutAntiHom F (IncidenceCoalgebra F X) (φ₁ * φ₂)).unop =
        (gammaCoalgAutAntiHom F (IncidenceCoalgebra F X) φ₂).unop *
          (gammaCoalgAutAntiHom F (IncidenceCoalgebra F X) φ₁).unop :=
      congrArg unop
        (map_mul (gammaCoalgAutAntiHom F (IncidenceCoalgebra F X)) φ₁ φ₂)
    rw [hmul, map_mul]
    rfl

/-- Compatibility of `thetaAutAntiHom` with `thetaEndAntiHom` on underlying $F$-linear maps. -/
theorem thetaAutAntiHom_toLinearMap (φ : IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) :
    (thetaAutAntiHom F X φ).unop.toLinearMap =
      (thetaEndAntiHom F X φ.toLinearMap).unop := by
  ext f a b _
  rfl

/-- Pointwise action of $\Theta(\varphi)$ on $f \in I(X, F)$ and $x \le y$. -/
theorem thetaAutAntiHom_apply_apply (φ : IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X)
    (f : IncidenceAlgebra F X) {x y : X} (hxy : x ≤ y) :
    ((thetaAutAntiHom F X φ).unop f) x y =
      (psiAlgEquiv F X f).ofConv (φ (interval F hxy)) :=
  thetaEnd_apply_apply φ.toLinearMap f hxy

/-- Injectivity of $\Theta : \mathrm{Aut}\, C \to (\mathrm{Aut}\, A)^{\mathrm{op}}$. -/
theorem thetaAutAntiHom_injective :
    Function.Injective (thetaAutAntiHom F X) := by
  intro φ₁ φ₂ h
  have h1 := (phiStarAutEquiv F X).injective (congrArg unop h)
  exact gammaCoalgAutAntiHom_injective (unop_injective h1)

/-- Matrix unit property from Section 6 (line 300): for $x < z < y$, $e_{xz} e_{zy} = e_{xy}$. -/
theorem matrixUnit_mul_of_lt [DecidableLE X] {x z y : X} (hxz : x < z) (hzy : z < y) :
    matrixUnit F x z * matrixUnit F z y = matrixUnit F x y :=
  matrixUnit_mul_matrixUnit_of_le hxz.le hzy.le

variable {F X} in
/-- Coalgebra endomorphism $\lambda_d([x, y]) = d_{xy} [x, y]$ ($d_{xx} = 1$) attached to a
multiplicative system $d$. -/
noncomputable def multCoalgHom (d : MultiplicativeSystem F X) :
    IncidenceCoalgebra F X →ₗc[F] IncidenceCoalgebra F X where
  toLinearMap := lift fun p ↦ d.evalLE p.le • interval F p.le
  counit_comp := by
    refine lhom_ext fun p ↦ ?_
    rw [LinearMap.comp_apply, lift_apply_interval, map_smul, counit_interval]
    by_cases h : p.fst = p.snd
    · have hp : p = ⟨p.fst, p.fst, le_rfl⟩ := IncidenceInterval.ext rfl h.symm
      rw [hp]
      simp
    · simp [h]
  map_comp_comul := by
    refine lhom_ext fun p ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lift_apply_interval, map_smul, comul_interval,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hz := mem_Icc.mp z.2
    change lift (fun q ↦ d.evalLE q.le • interval F q.le) (interval F hz.1) ⊗ₜ[F]
        lift (fun q ↦ d.evalLE q.le • interval F q.le) (interval F hz.2) =
      d.evalLE p.le • (interval F hz.1 ⊗ₜ[F] interval F hz.2)
    rw [lift_apply_interval (p := ⟨p.fst, z.1, hz.1⟩),
      lift_apply_interval (p := ⟨z.1, p.snd, hz.2⟩),
      TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul, d.evalLE_mul hz.1 hz.2]

/-- The multiplicative coalgebra automorphism $\lambda_d \in \mathrm{Aut}(\mathrm{Co}(X, F))$
corresponding to a multiplicative system $d = \{d_{xy} \in F^\times \mid x < y\}$. -/
noncomputable def multCoalgAut (d : MultiplicativeSystem F X) :
    IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X :=
  CoalgEquiv.ofCoalgHom (multCoalgHom d) (multCoalgHom d⁻¹)
    (by
      apply CoalgHom.linearMapOfClass_injective
      refine lhom_ext fun p ↦ ?_
      change multCoalgHom d (multCoalgHom d⁻¹ (interval F p.le)) = interval F p.le
      change (lift fun q ↦ d.evalLE q.le • interval F q.le)
        ((lift fun q ↦ d⁻¹.evalLE q.le • interval F q.le) (interval F p.le)) = interval F p.le
      rw [lift_apply_interval, map_smul, lift_apply_interval, smul_smul, d.evalLE_inv_mul p.le,
        one_smul])
    (by
      apply CoalgHom.linearMapOfClass_injective
      refine lhom_ext fun p ↦ ?_
      change multCoalgHom d⁻¹ (multCoalgHom d (interval F p.le)) = interval F p.le
      change (lift fun q ↦ d⁻¹.evalLE q.le • interval F q.le)
        ((lift fun q ↦ d.evalLE q.le • interval F q.le) (interval F p.le)) = interval F p.le
      rw [lift_apply_interval, map_smul, lift_apply_interval, smul_smul, d.evalLE_mul_inv p.le,
        one_smul])

@[simp]
theorem multCoalgAut_apply_interval (d : MultiplicativeSystem F X) {x y : X} (hxy : x ≤ y) :
    multCoalgAut F X d (interval F hxy) = d.evalLE hxy • interval F hxy :=
  lift_apply_interval (fun q ↦ d.evalLE q.le • interval F q.le) ⟨x, y, hxy⟩

theorem multCoalgAut_one :
    multCoalgAut F X (1 : MultiplicativeSystem F X) = 1 := by
  apply CoalgEquiv.ext
  refine fun c ↦ LinearMap.congr_fun (lhom_ext fun p ↦ ?_) c
  change multCoalgAut F X 1 (interval F p.le) = interval F p.le
  simp

theorem multCoalgAut_mul (c d : MultiplicativeSystem F X) :
    multCoalgAut F X (c * d) = multCoalgAut F X c * multCoalgAut F X d := by
  apply CoalgEquiv.ext
  refine fun u ↦ LinearMap.congr_fun (lhom_ext fun p ↦ ?_) u
  change multCoalgAut F X (c * d) (interval F p.le) =
    multCoalgAut F X c (multCoalgAut F X d (interval F p.le))
  rw [multCoalgAut_apply_interval, multCoalgAut_apply_interval, map_smul,
    multCoalgAut_apply_interval, smul_smul, MultiplicativeCocycle.evalLE_mul_system, mul_comm]

/-- Subgroup $\mathrm{Mult}\, C \le \mathrm{Aut}(\mathrm{Co}(X, F))$ of multiplicative coalgebra
automorphisms. -/
noncomputable def multCoalgAutSubgroup :
    Subgroup (IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) where
  carrier := {m | ∃ d : MultiplicativeSystem F X, multCoalgAut F X d = m}
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c * d, multCoalgAut_mul F X c d⟩
  one_mem' := ⟨1, multCoalgAut_one F X⟩
  inv_mem' := by
    rintro _ ⟨d, rfl⟩
    refine ⟨d⁻¹, ?_⟩
    apply CoalgEquiv.ext
    intro c
    rfl

@[simp]
theorem mem_multCoalgAutSubgroup
    {φ : IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X} :
    φ ∈ multCoalgAutSubgroup F X ↔
      ∃ d : MultiplicativeSystem F X, multCoalgAut F X d = φ := Iff.rfl

/-- Key identity in Proposition 6.1: $\Theta(\lambda_d)$ is the multiplicative algebra automorphism
corresponding to the same multiplicative system $d$. -/
theorem theta_multCoalgAut (d : MultiplicativeSystem F X) :
    (thetaAutAntiHom F X (multCoalgAut F X d)).unop = d.toAlgEquiv := by
  ext f a b hab
  rw [thetaAutAntiHom_apply_apply F X _ f hab, multCoalgAut_apply_interval, map_smul,
    psiAlgEquiv_apply_interval f hab, smul_eq_mul, d.toAlgEquiv_apply f hab]

/-- **Proposition 6.1**: The groups $\mathrm{Mult}\, C$ and $\mathrm{Mult}\, A$ are isomorphic via
the action of $\Theta$ ($\lambda \mapsto (\Theta(\lambda)).\mathrm{unop}$; note both groups are
abelian, so group anti-isomorphism and group isomorphism coincide). -/
noncomputable def multCoalgEquivMultAlg :
    multCoalgAutSubgroup F X ≃* multAutSubgroup F X where
  toFun m :=
    ⟨(thetaAutAntiHom F X m.1).unop, by
      obtain ⟨d, hd⟩ := m.2
      rw [← hd, theta_multCoalgAut]
      exact d.toAlgEquiv_mem_multAutSubgroup F X⟩
  invFun ψ :=
    ⟨multCoalgAut F X ((multSystemEquivMultAutA F X).symm ψ),
      (mem_multCoalgAutSubgroup F X).mpr ⟨(multSystemEquivMultAutA F X).symm ψ, rfl⟩⟩
  left_inv m := by
    apply Subtype.ext
    apply thetaAutAntiHom_injective F X
    apply unop_injective
    dsimp only
    rw [theta_multCoalgAut]
    have hmem : (thetaAutAntiHom F X m.1).unop ∈ multAutSubgroup F X := by
      obtain ⟨d, hd⟩ := m.2
      rw [← hd, theta_multCoalgAut]
      exact d.toAlgEquiv_mem_multAutSubgroup F X
    exact congrArg Subtype.val
      ((multSystemEquivMultAutA F X).apply_symm_apply ⟨_, hmem⟩)
  right_inv ψ := by
    apply Subtype.ext
    dsimp only
    rw [theta_multCoalgAut]
    exact congrArg Subtype.val ((multSystemEquivMultAutA F X).apply_symm_apply ψ)
  map_mul' m₁ m₂ := by
    obtain ⟨c, hc⟩ := m₁.2
    obtain ⟨d, hd⟩ := m₂.2
    apply Subtype.ext
    change (thetaAutAntiHom F X (m₁.1 * m₂.1)).unop =
      (thetaAutAntiHom F X m₁.1).unop * (thetaAutAntiHom F X m₂.1).unop
    rw [← hc, ← hd, ← multCoalgAut_mul F X c d, mul_comm c d, multCoalgAut_mul F X d c]
    exact congrArg unop
      (map_mul (thetaAutAntiHom F X) (multCoalgAut F X d) (multCoalgAut F X c))

variable {F X} in
/-- Coalgebra homomorphism induced on $\mathrm{Co}(X, F)$ by an order automorphism $\tau \in
\mathrm{Aut}\, X$. -/
noncomputable def orderCoalgHom (τ : X ≃o X) :
    IncidenceCoalgebra F X →ₗc[F] IncidenceCoalgebra F X where
  toLinearMap := lift fun p ↦ interval F (τ.map_rel_iff.mpr p.le)
  counit_comp := by
    refine lhom_ext fun p ↦ ?_
    rw [LinearMap.comp_apply, lift_apply_interval, counit_interval, counit_interval]
    simp [τ.injective.eq_iff]
  map_comp_comul := by
    refine lhom_ext fun p ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lift_apply_interval, comul_interval,
      comul_interval, map_sum]
    have h_lhs :
        (∑ z ∈ (Icc p.fst p.snd).attach,
          (TensorProduct.map (lift fun q : IncidenceInterval X ↦
              interval F (τ.map_rel_iff.mpr q.le))
            (lift fun q : IncidenceInterval X ↦ interval F (τ.map_rel_iff.mpr q.le)))
            (interval F (mem_Icc.mp z.2).1 ⊗ₜ[F] interval F (mem_Icc.mp z.2).2)) =
        ∑ z ∈ (Icc p.fst p.snd).attach,
          (@dite _ (τ p.fst ≤ τ z.1) (Classical.decRel (· ≤ ·) _ _)
            (fun h1 ↦ @dite _ (τ z.1 ≤ τ p.snd) (Classical.decRel (· ≤ ·) _ _)
              (fun h2 ↦ interval F h1 ⊗ₜ[F] interval F h2) fun _ ↦ 0) fun _ ↦ 0) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz := mem_Icc.mp z.2
      have h1 : τ p.fst ≤ τ z.1 := τ.map_rel_iff.mpr hz.1
      have h2 : τ z.1 ≤ τ p.snd := τ.map_rel_iff.mpr hz.2
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      change lift (fun q : IncidenceInterval X ↦ interval F (τ.map_rel_iff.mpr q.le))
          (interval F hz.1) ⊗ₜ[F]
        lift (fun q : IncidenceInterval X ↦ interval F (τ.map_rel_iff.mpr q.le))
          (interval F hz.2) = _
      rw [lift_apply_interval (p := ⟨p.fst, z.1, hz.1⟩),
        lift_apply_interval (p := ⟨z.1, p.snd, hz.2⟩)]
    have h_rhs :
        (∑ w ∈ (Icc (τ p.fst) (τ p.snd)).attach,
          interval F (mem_Icc.mp w.2).1 ⊗ₜ[F] interval F (mem_Icc.mp w.2).2) =
        ∑ w ∈ (Icc (τ p.fst) (τ p.snd)).attach,
          (@dite _ (τ p.fst ≤ w.1) (Classical.decRel (· ≤ ·) _ _)
            (fun h1 ↦ @dite _ (w.1 ≤ τ p.snd) (Classical.decRel (· ≤ ·) _ _)
              (fun h2 ↦ interval F h1 ⊗ₜ[F] interval F h2) fun _ ↦ 0) fun _ ↦ 0) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hw := mem_Icc.mp w.2
      rw [dite_eq_left_of_eq_true (eq_true hw.1), dite_eq_left_of_eq_true (eq_true hw.2)]
    rw [h_lhs, h_rhs,
      Finset.sum_attach (Icc p.fst p.snd) (fun z ↦
        @dite _ (τ p.fst ≤ τ z) (Classical.decRel (· ≤ ·) _ _)
          (fun h1 ↦ @dite _ (τ z ≤ τ p.snd) (Classical.decRel (· ≤ ·) _ _)
            (fun h2 ↦ interval F h1 ⊗ₜ[F] interval F h2) fun _ ↦ 0) fun _ ↦ 0),
      Finset.sum_attach (Icc (τ p.fst) (τ p.snd)) (fun w ↦
        @dite _ (τ p.fst ≤ w) (Classical.decRel (· ≤ ·) _ _)
          (fun h1 ↦ @dite _ (w ≤ τ p.snd) (Classical.decRel (· ≤ ·) _ _)
            (fun h2 ↦ interval F h1 ⊗ₜ[F] interval F h2) fun _ ↦ 0) fun _ ↦ 0)]
    refine Finset.sum_equiv τ.toEquiv (fun z ↦ ?_) (fun z _ ↦ rfl)
    simp only [mem_Icc, OrderIso.coe_toEquiv, τ.map_rel_iff]

/-- Group monomorphism $q : \mathrm{Aut}\, X \to \mathrm{Aut}(\mathrm{Co}(X, F))$ sending an order
automorphism $\tau$ to $[x, y] \mapsto [\tau(x), \tau(y)]$. -/
noncomputable def coalgOrderAutHom :
    (X ≃o X) →* (IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) where
  toFun τ := CoalgEquiv.ofCoalgHom (orderCoalgHom τ) (orderCoalgHom τ.symm)
    (by
      apply CoalgHom.linearMapOfClass_injective
      refine lhom_ext fun p ↦ ?_
      change orderCoalgHom τ (orderCoalgHom τ.symm (interval F p.le)) = interval F p.le
      change (lift fun q : IncidenceInterval X ↦ interval F (τ.map_rel_iff.mpr q.le))
        ((lift fun q : IncidenceInterval X ↦ interval F (τ.symm.map_rel_iff.mpr q.le))
          (interval F p.le)) = interval F p.le
      rw [lift_apply_interval,
        lift_apply_interval (p := ⟨τ.symm p.fst, τ.symm p.snd, τ.symm.map_rel_iff.mpr p.le⟩)]
      simp)
    (by
      apply CoalgHom.linearMapOfClass_injective
      refine lhom_ext fun p ↦ ?_
      change orderCoalgHom τ.symm (orderCoalgHom τ (interval F p.le)) = interval F p.le
      change (lift fun q : IncidenceInterval X ↦ interval F (τ.symm.map_rel_iff.mpr q.le))
        ((lift fun q : IncidenceInterval X ↦ interval F (τ.map_rel_iff.mpr q.le))
          (interval F p.le)) = interval F p.le
      rw [lift_apply_interval,
        lift_apply_interval (p := ⟨τ p.fst, τ p.snd, τ.map_rel_iff.mpr p.le⟩)]
      simp)
  map_one' := by
    apply CoalgEquiv.ext
    refine fun c ↦ LinearMap.congr_fun (lhom_ext fun p ↦ ?_) c
    change lift (fun q : IncidenceInterval X ↦ interval F q.le) (interval F p.le) =
      interval F p.le
    exact lift_apply_interval _ p
  map_mul' τ₁ τ₂ := by
    apply CoalgEquiv.ext
    refine fun c ↦ LinearMap.congr_fun (lhom_ext fun p ↦ ?_) c
    change lift (fun q : IncidenceInterval X ↦ interval F ((τ₁ * τ₂).map_rel_iff.mpr q.le))
        (interval F p.le) =
      lift (fun q : IncidenceInterval X ↦ interval F (τ₁.map_rel_iff.mpr q.le))
        (lift (fun q : IncidenceInterval X ↦ interval F (τ₂.map_rel_iff.mpr q.le))
          (interval F p.le))
    rw [lift_apply_interval, lift_apply_interval,
      lift_apply_interval (p := ⟨τ₂ p.fst, τ₂ p.snd, τ₂.map_rel_iff.mpr p.le⟩)]
    rfl

@[simp]
theorem coalgOrderAutHom_apply_interval (τ : X ≃o X) {x y : X} (hxy : x ≤ y) :
    coalgOrderAutHom F X τ (interval F hxy) = interval F (τ.map_rel_iff.mpr hxy) :=
  lift_apply_interval (fun q : IncidenceInterval X ↦ interval F (τ.map_rel_iff.mpr q.le))
    ⟨x, y, hxy⟩

/-- Subgroup $\mathrm{Aut}_C X = q(\mathrm{Aut}\, X) \le \mathrm{Aut}(\mathrm{Co}(X, F))$ of order
automorphisms of the incidence coalgebra. -/
noncomputable def coalgOrderAutSubgroup :
    Subgroup (IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) :=
  (coalgOrderAutHom F X).range

/-- **Proposition 6.2(1)**: $\Theta \circ q = p$ as group homomorphisms
$\mathrm{Aut}\, X \to (\mathrm{Aut}\, A)^{\mathrm{op}}$. -/
theorem theta_comp_coalgOrderAutHom :
    (thetaAutAntiHom F X).comp (coalgOrderAutHom F X) = orderAutAntiHom F X := by
  ext τ
  apply unop_injective
  ext f a b hab
  change ((thetaAutAntiHom F X (coalgOrderAutHom F X τ)).unop f) a b =
    orderAutEquiv F X τ f a b
  rw [thetaAutAntiHom_apply_apply F X _ f hab, coalgOrderAutHom_apply_interval,
    psiAlgEquiv_apply_interval f (τ.map_rel_iff.mpr hab), orderAutEquiv_apply]

/-- Injectivity of $q : \mathrm{Aut}\, X \to \mathrm{Aut}(\mathrm{Co}(X, F))$. -/
theorem coalgOrderAutHom_injective :
    Function.Injective (coalgOrderAutHom F X) := by
  intro τ₁ τ₂ h
  have hcomp : ((thetaAutAntiHom F X).comp (coalgOrderAutHom F X)) τ₁ =
      ((thetaAutAntiHom F X).comp (coalgOrderAutHom F X)) τ₂ := by
    simp [h]
  rw [theta_comp_coalgOrderAutHom] at hcomp
  exact orderAutAntiHom_injective F X hcomp

/-- **Proposition 6.2(2)**: $\Theta$ restricts to a group anti-isomorphism
$\mathrm{Aut}_C X \simeq^* (\mathrm{Aut}_A X)^{\mathrm{op}}$. -/
noncomputable def coalgOrderAutEquivAlgOrderAut :
    coalgOrderAutSubgroup F X ≃* (orderAutSubgroup F X)ᵐᵒᵖ :=
  MulEquiv.ofBijective
    ({ toFun := fun σ ↦ op
         ⟨(thetaAutAntiHom F X σ.1).unop, by
           obtain ⟨τ, hτ⟩ := σ.2
           refine ⟨τ, ?_⟩
           have h := congrArg (fun m : (X ≃o X) →* _ ↦ (m τ).unop)
             (theta_comp_coalgOrderAutHom F X)
           rw [← hτ]
           exact h.symm⟩
       map_one' := by
         apply unop_injective
         apply Subtype.ext
         exact congrArg unop (map_one (thetaAutAntiHom F X))
       map_mul' := fun σ₁ σ₂ ↦ by
         apply unop_injective
         apply Subtype.ext
         exact congrArg unop (map_mul (thetaAutAntiHom F X) σ₁.1 σ₂.1) } :
      coalgOrderAutSubgroup F X →* (orderAutSubgroup F X)ᵐᵒᵖ)
    ⟨fun _ _ h ↦ Subtype.ext <| thetaAutAntiHom_injective F X <|
        unop_injective <| Subtype.ext_iff.mp (op_injective h),
      fun ρ ↦ by
        obtain ⟨τ, hτ⟩ := ρ.unop.2
        refine ⟨⟨coalgOrderAutHom F X τ, ⟨τ, rfl⟩⟩, ?_⟩
        apply unop_injective
        apply Subtype.ext
        have h := congrArg (fun m : (X ≃o X) →* _ ↦ (m τ).unop)
          (theta_comp_coalgOrderAutHom F X)
        exact h.trans hτ⟩

/-- Relation after Proposition 6.2 (`main.tex` line 351): $\Gamma \circ q = \Psi^* \circ p$. -/
theorem gamma_comp_coalgOrderAutHom (τ : X ≃o X) :
    (gammaCoalgAutAntiHom F (IncidenceCoalgebra F X) (coalgOrderAutHom F X τ)).unop =
      (phiStarAutEquiv F X).symm (orderAutEquiv F X τ) := by
  apply (phiStarAutEquiv F X).injective
  rw [(phiStarAutEquiv F X).apply_symm_apply]
  exact congrArg (fun m : (X ≃o X) →* _ ↦ (m τ).unop) (theta_comp_coalgOrderAutHom F X)

end Section6

/-! ### Section 7: Inner Automorphisms of `Co(X, F)` (Def 7.1, Lem 7.2, Prop 7.3, Cors 7.4–7.5) -/

section Section7General

variable (F C : Type*) [Field F] [AddCommGroup C] [Module F C] [Coalgebra F C]

/-- Inner automorphism $\mu_v(\chi) = v^{-1} \chi v$ of an arbitrary $F$-algebra $B$. -/
def algInnerAut {B : Type*} [Ring B] [Algebra F B] (v : Bˣ) : B ≃ₐ[F] B where
  toFun b := (v⁻¹ : Bˣ) * b * v
  invFun b := v * b * (v⁻¹ : Bˣ)
  left_inv b := by simp [mul_assoc]
  right_inv b := by simp [mul_assoc]
  map_mul' b₁ b₂ := by simp [mul_assoc]
  map_add' b₁ b₂ := by simp [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul]

/-- **Definition 7.1**: An automorphism $\nu$ of an arbitrary coalgebra $C$ over $F$ is *inner*
if $\nu^*$ is an inner automorphism of the dual convolution algebra $C^*$. -/
def IsInnerCoalgAut (ν : C ≃ₗc[F] C) : Prop :=
  ∃ u : (TauCeti.ConvolutionDual F C)ˣ, Coalgebra.dualAlgEquiv ν = algInnerAut F u

/-- Subgroup $\mathrm{In}(\mathrm{Aut}\, C) \le \mathrm{Aut}\, C$ of inner coalgebra automorphisms
for an arbitrary coalgebra $C$. -/
def innerCoalgAutSubgroup : Subgroup (C ≃ₗc[F] C) where
  carrier := {ν | IsInnerCoalgAut F C ν}
  mul_mem' := by
    rintro ν₁ ν₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    refine ⟨u₁ * u₂, ?_⟩
    have hmul := congrArg unop (map_mul (gammaCoalgAutAntiHom F C) ν₁ ν₂)
    change Coalgebra.dualAlgEquiv (ν₁ * ν₂) =
      Coalgebra.dualAlgEquiv ν₂ * Coalgebra.dualAlgEquiv ν₁ at hmul
    rw [hmul, hu₁, hu₂]
    apply AlgEquiv.ext
    intro χ
    change (u₂⁻¹ : (TauCeti.ConvolutionDual F C)ˣ) *
      ((u₁⁻¹ : (TauCeti.ConvolutionDual F C)ˣ) * χ * u₁) * u₂ =
      ((u₁ * u₂)⁻¹ : (TauCeti.ConvolutionDual F C)ˣ) * χ * (u₁ * u₂)
    simp [mul_assoc]
  one_mem' := ⟨1, by
    apply AlgEquiv.ext
    intro χ
    change χ = (1⁻¹ : (TauCeti.ConvolutionDual F C)ˣ) * χ * 1
    simp⟩
  inv_mem' := by
    rintro ν ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    have hinv := congrArg unop (map_inv (gammaCoalgAutAntiHom F C) ν)
    change Coalgebra.dualAlgEquiv ν⁻¹ = (Coalgebra.dualAlgEquiv ν)⁻¹ at hinv
    rw [hinv, hu]
    apply AlgEquiv.ext
    intro χ
    rfl

/-- Normality of $\mathrm{In}(\mathrm{Aut}\, C)$ in $\mathrm{Aut}\, C$ (Section 7, line 361). -/
instance innerCoalgAut_normal : (innerCoalgAutSubgroup F C).Normal where
  conj_mem ν hν σ := by
    obtain ⟨u, hu⟩ := hν
    let φ : TauCeti.ConvolutionDual F C ≃ₐ[F] TauCeti.ConvolutionDual F C :=
      Coalgebra.dualAlgEquiv σ⁻¹
    refine ⟨Units.map φ.toAlgHom.toMonoidHom u, ?_⟩
    have hmul1 := congrArg unop (map_mul (gammaCoalgAutAntiHom F C) (σ * ν) σ⁻¹)
    have hmul2 := congrArg unop (map_mul (gammaCoalgAutAntiHom F C) σ ν)
    have hinv := congrArg unop (map_inv (gammaCoalgAutAntiHom F C) σ)
    change Coalgebra.dualAlgEquiv (σ * ν * σ⁻¹) =
      Coalgebra.dualAlgEquiv σ⁻¹ * Coalgebra.dualAlgEquiv (σ * ν) at hmul1
    change Coalgebra.dualAlgEquiv (σ * ν) =
      Coalgebra.dualAlgEquiv ν * Coalgebra.dualAlgEquiv σ at hmul2
    change Coalgebra.dualAlgEquiv σ⁻¹ = (Coalgebra.dualAlgEquiv σ)⁻¹ at hinv
    rw [hmul1, hmul2, hu]
    apply AlgEquiv.ext
    intro χ
    change φ ((u⁻¹ : (TauCeti.ConvolutionDual F C)ˣ) * (Coalgebra.dualAlgEquiv σ χ) * u) =
      ((Units.map φ.toAlgHom.toMonoidHom u)⁻¹ : (TauCeti.ConvolutionDual F C)ˣ) * χ *
        Units.map φ.toAlgHom.toMonoidHom u
    have hcancel : φ (Coalgebra.dualAlgEquiv σ χ) = χ := by
      change Coalgebra.dualAlgEquiv σ⁻¹ (Coalgebra.dualAlgEquiv σ χ) = χ
      rw [hinv]
      exact (Coalgebra.dualAlgEquiv σ).symm_apply_apply χ
    rw [map_mul, map_mul, hcancel]
    rfl

end Section7General

section Section7Incidence

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Equivalence between inner coalgebra automorphisms of $\mathrm{Co}(X, F)$ (Definition 7.1) and
$\Theta(\nu) \in \mathrm{In}(\mathrm{Aut}\, A)$ (`main.tex` lines 365–369). -/
theorem mem_innerCoalgAutSubgroup_iff_theta
    (ν : IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) :
    ν ∈ innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ↔
      (thetaAutAntiHom F X ν).unop ∈ innerAutSubgroup F X := by
  constructor
  · rintro ⟨u, hu⟩
    let v : (IncidenceAlgebra F X)ˣ := Units.map (phiAlgEquiv F X).toAlgHom.toMonoidHom u
    refine ⟨v, ?_⟩
    apply AlgEquiv.ext
    intro f
    change (v⁻¹ : (IncidenceAlgebra F X)ˣ) * f * v =
      phiAlgEquiv F X (Coalgebra.dualAlgEquiv ν (psiAlgEquiv F X f))
    rw [hu]
    change (v⁻¹ : (IncidenceAlgebra F X)ˣ) * f * v =
      phiAlgEquiv F X ((u⁻¹ : _) * psiAlgEquiv F X f * u)
    rw [map_mul, map_mul]
    simp [v]
  · rintro ⟨v, hv⟩
    let u : (TauCeti.ConvolutionDual F (IncidenceCoalgebra F X))ˣ :=
      Units.map (psiAlgEquiv F X).toAlgHom.toMonoidHom v
    refine ⟨u, ?_⟩
    apply (phiStarAutEquiv F X).injective
    rw [show phiStarAutEquiv F X (Coalgebra.dualAlgEquiv ν) =
        (thetaAutAntiHom F X ν).unop from rfl, ← hv]
    apply AlgEquiv.ext
    intro f
    change (v⁻¹ : (IncidenceAlgebra F X)ˣ) * f * v =
      phiAlgEquiv F X ((u⁻¹ : _) * psiAlgEquiv F X f * u)
    rw [map_mul, map_mul]
    simp [u]

variable {F X} in
/-- Section 7, equation (1): for a unit $h \in I(X, F)^\times$ and elements $x \le s \le t \le y$,
$\alpha_{x, y}(s, t) = h^{-1}(x, s) \cdot h(t, y)$. -/
def innerCoalgCoeff (h : (IncidenceAlgebra F X)ˣ) {x y s t : X}
    (_ : x ≤ s) (_ : s ≤ t) (_ : t ≤ y) : F :=
  ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x s * (h : IncidenceAlgebra F X) t y

variable {F X} in
/-- **Lemma 7.2(1)**: For $x \le s \le r \le t \le y$,
$\alpha_{x, y}(s, t) = \alpha_{x, r}(s, r) \cdot \alpha_{r, y}(r, t)$. -/
theorem innerCoalgCoeff_mul (h : (IncidenceAlgebra F X)ˣ) {x s r t y : X}
    (hxs : x ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (hty : t ≤ y) :
    innerCoalgCoeff h hxs (hsr.trans hrt) hty =
      innerCoalgCoeff h hxs hsr le_rfl * innerCoalgCoeff h le_rfl hrt hty := by
  have hdiag : (h : IncidenceAlgebra F X) r r *
      ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) r r = 1 := by
    have hmul := congrArg (fun u : IncidenceAlgebra F X ↦ u r r) h.val_inv
    rw [IncidenceAlgebra.mul_apply, Icc_self, sum_singleton, IncidenceAlgebra.one_apply] at hmul
    simp
  unfold innerCoalgCoeff
  calc
    ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x s *
        (h : IncidenceAlgebra F X) t y
        = ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x s *
            ((h : IncidenceAlgebra F X) r r *
              ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) r r) *
            (h : IncidenceAlgebra F X) t y := by rw [hdiag, mul_one]
    _ = (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x s *
          (h : IncidenceAlgebra F X) r r) *
        (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) r r *
          (h : IncidenceAlgebra F X) t y) := by ring

/-- Counterexample to the intermediate proof remark in Lemma 7.2(1) (`main.tex` line 397): on
the locally finite poset `Fin 2` over `ℚ`, the invertible element $h = 2 \cdot 1 \in
I(\mathrm{Fin}\, 2, \mathbb{Q})^\times$ satisfies every standing assumption of Section 7, yet
$h(0, 0) = 2 \ne 1$ and $h^{-1}(0, 0) = 1/2 \ne 1$. -/
theorem exists_unit_diag_ne_one_counterexample :
    ∃ h : (IncidenceAlgebra ℚ (Fin 2))ˣ,
      (h : IncidenceAlgebra ℚ (Fin 2)) 0 0 ≠ 1 ∧
      ((h⁻¹ : (IncidenceAlgebra ℚ (Fin 2))ˣ) : IncidenceAlgebra ℚ (Fin 2)) 0 0 ≠ 1 := by
  let h : (IncidenceAlgebra ℚ (Fin 2))ˣ :=
    { val := (2 : ℚ) • (1 : IncidenceAlgebra ℚ (Fin 2))
      inv := (2⁻¹ : ℚ) • (1 : IncidenceAlgebra ℚ (Fin 2))
      val_inv := by ext a b _; simp [smul_smul]
      inv_val := by ext a b _; simp [smul_smul] }
  refine ⟨h, ?_, ?_⟩ <;> simp [h]

variable {F X} in
/-- **Lemma 7.2(2)**: For $x \le p \le q < u \le v \le y$,
$\sum_{z \in [q, u]} \alpha_{x, z}(p, q) \cdot \alpha_{z, y}(u, v) = 0$. -/
theorem sum_innerCoalgCoeff_eq_zero_of_lt (h : (IncidenceAlgebra F X)ˣ) {x p q u v y : X}
    (hxp : x ≤ p) (hpq : p ≤ q) (hqu : q < u) (huv : u ≤ v) (hvy : v ≤ y) :
    ∑ z ∈ (Icc q u).attach,
      innerCoalgCoeff h hxp hpq (mem_Icc.mp z.2).1 *
        innerCoalgCoeff h (mem_Icc.mp z.2).2 huv hvy = 0 := by
  have hprod : ∑ z ∈ Icc q u,
      (h : IncidenceAlgebra F X) q z *
        ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) z u = 0 := by
    have hmul := congrArg (fun g : IncidenceAlgebra F X ↦ g q u) h.val_inv
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at hmul
    simpa [hqu.ne] using hmul
  calc
    ∑ z ∈ (Icc q u).attach,
        innerCoalgCoeff h hxp hpq (mem_Icc.mp z.2).1 *
          innerCoalgCoeff h (mem_Icc.mp z.2).2 huv hvy
        = ∑ z ∈ Icc q u,
            (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x p *
              (h : IncidenceAlgebra F X) v y) *
            ((h : IncidenceAlgebra F X) q z *
              ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) z u) := by
          rw [← Finset.sum_attach (Icc q u) fun z ↦
            (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x p *
              (h : IncidenceAlgebra F X) v y) *
            ((h : IncidenceAlgebra F X) q z *
              ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) z u)]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          unfold innerCoalgCoeff
          ring
    _ = (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x p *
          (h : IncidenceAlgebra F X) v y) *
        ∑ z ∈ Icc q u, (h : IncidenceAlgebra F X) q z *
          ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) z u := by
          rw [← Finset.mul_sum]
    _ = 0 := by rw [hprod, mul_zero]

variable {F X} in
/-- **Lemma 7.2(3), first relation**: $\alpha_{x, x}(x, x) = 1$ for all $x \in X$. -/
theorem innerCoalgCoeff_self (h : (IncidenceAlgebra F X)ˣ) (x : X) :
    innerCoalgCoeff h (le_rfl : x ≤ x) le_rfl le_rfl = 1 := by
  have hmul := congrArg (fun g : IncidenceAlgebra F X ↦ g x x) h.inv_val
  rw [IncidenceAlgebra.mul_apply, Icc_self, sum_singleton, IncidenceAlgebra.one_apply] at hmul
  simp [innerCoalgCoeff]

variable {F X} in
/-- **Lemma 7.2(3), second relation**: For $x < y$,
$\sum_{s \in [x, y]} \alpha_{x, y}(s, s) = 0$. -/
theorem sum_innerCoalgCoeff_diag_eq_zero_of_lt (h : (IncidenceAlgebra F X)ˣ) {x y : X}
    (hxy : x < y) :
    ∑ s ∈ (Icc x y).attach,
      innerCoalgCoeff h (mem_Icc.mp s.2).1 le_rfl (mem_Icc.mp s.2).2 = 0 := by
  have hmul := congrArg (fun g : IncidenceAlgebra F X ↦ g x y) h.inv_val
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at hmul
  rw [show (∑ s ∈ (Icc x y).attach,
      innerCoalgCoeff h (mem_Icc.mp s.2).1 le_rfl (mem_Icc.mp s.2).2) =
    ∑ s ∈ Icc x y,
      ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x s *
        (h : IncidenceAlgebra F X) s y from
    Finset.sum_attach (Icc x y) fun s ↦
      ((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x s *
        (h : IncidenceAlgebra F X) s y]
  simpa [hxy.ne] using hmul

variable {X} in
/-- Finite index set of pairs $(s, t)$ satisfying $x \le s \le t \le y$, realized inside
`Icc x y ×ˢ Icc x y` without requiring `[DecidableLE X]` as a typeclass argument. -/
noncomputable def subintervalFinset (x y : X) : Finset (X × X) :=
  @Finset.filter (X × X) (fun st ↦ st.1 ≤ st.2) (fun st ↦ Classical.decRel (· ≤ ·) st.1 st.2)
    (Icc x y ×ˢ Icc x y)

omit [DecidableEq X] in
variable {X} in
theorem mem_subintervalFinset {x y : X} {st : X × X} :
    st ∈ subintervalFinset x y ↔ x ≤ st.1 ∧ st.1 ≤ st.2 ∧ st.2 ≤ y := by
  let : DecidablePred (fun ab : X × X ↦ ab.1 ≤ ab.2) :=
    fun ab ↦ Classical.decRel (· ≤ ·) ab.1 ab.2
  change st ∈ (Icc x y ×ˢ Icc x y).filter (fun ab ↦ ab.1 ≤ ab.2) ↔ _
  rw [Finset.mem_filter, mem_product, mem_Icc, mem_Icc]
  exact ⟨fun ⟨⟨⟨h1, _⟩, ⟨_, h3⟩⟩, h2⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩, h2⟩⟩

/-- Section 7, equation (2): the $F$-linear operator $\nu_h : \mathrm{Co}(X, F) \to
\mathrm{Co}(X, F)$ sending $[x, y]$ to
$\sum_{x \le s \le t \le y} h^{-1}(x, s) h(t, y) [s, t]$. -/
noncomputable def innerCoalgLinearMap (h : (IncidenceAlgebra F X)ˣ) :
    IncidenceCoalgebra F X →ₗ[F] IncidenceCoalgebra F X :=
  lift fun p ↦
    ∑ st ∈ (subintervalFinset p.fst p.snd).attach,
      innerCoalgCoeff h (mem_subintervalFinset.mp st.2).1
          (mem_subintervalFinset.mp st.2).2.1 (mem_subintervalFinset.mp st.2).2.2 •
        interval F (mem_subintervalFinset.mp st.2).2.1

/-- Action of $\Theta$ on `innerCoalgLinearMap h` equals `innerAut h` (`main.tex` lines 450–464).
-/
theorem thetaEnd_innerCoalgLinearMap (h : (IncidenceAlgebra F X)ˣ) :
    (thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop = (innerAut h).toLinearMap := by
  ext f x y hxy
  rw [thetaEnd_apply_apply _ f hxy]
  unfold innerCoalgLinearMap
  rw [lift_apply_interval (p := ⟨x, y, hxy⟩)]
  change (psiAlgEquiv F X f).ofConv
      (∑ st ∈ (subintervalFinset x y).attach,
        innerCoalgCoeff h (mem_subintervalFinset.mp st.2).1
            (mem_subintervalFinset.mp st.2).2.1 (mem_subintervalFinset.mp st.2).2.2 •
          interval F (mem_subintervalFinset.mp st.2).2.1) =
    (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) * f *
      (h : IncidenceAlgebra F X)) x y
  rw [map_sum]
  have hlhs :
      (∑ st ∈ (subintervalFinset x y).attach,
        (psiAlgEquiv F X f).ofConv
          (innerCoalgCoeff h (mem_subintervalFinset.mp st.2).1
              (mem_subintervalFinset.mp st.2).2.1 (mem_subintervalFinset.mp st.2).2.2 •
            interval F (mem_subintervalFinset.mp st.2).2.1)) =
      ∑ st ∈ subintervalFinset x y,
        (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x st.1 *
          (h : IncidenceAlgebra F X) st.2 y) * f st.1 st.2 := by
    rw [← Finset.sum_attach (subintervalFinset x y) fun st ↦
      (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x st.1 *
        (h : IncidenceAlgebra F X) st.2 y) * f st.1 st.2]
    refine Finset.sum_congr rfl fun st _ ↦ ?_
    rw [map_smul, psiAlgEquiv_apply_interval f (mem_subintervalFinset.mp st.2).2.1, smul_eq_mul]
    rfl
  rw [hlhs]
  let : DecidableLE X := Classical.decRel (· ≤ ·)
  rw [IncidenceAlgebra.mul_apply]
  have hrhs :
      ∑ t ∈ Icc x y, (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) * f) x t *
          (h : IncidenceAlgebra F X) t y =
      ∑ t ∈ Icc x y, ∑ s ∈ Icc x t,
        (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x s *
          (h : IncidenceAlgebra F X) t y) * f s t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [IncidenceAlgebra.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hrhs, ← Finset.sum_sigma (Icc x y) (fun t ↦ Icc x t) (fun ts ↦
    (((h⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x ts.2 *
      (h : IncidenceAlgebra F X) ts.1 y) * f ts.2 ts.1)]
  refine Finset.sum_bij (fun st _ ↦ ⟨st.2, st.1⟩) (fun st hst ↦ ?_) (fun st₁ _ st₂ _ heq ↦ ?_)
    (fun ts hts ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨h1, h2, h3⟩ := mem_subintervalFinset.mp hst
    exact Finset.mem_sigma.mpr ⟨mem_Icc.mpr ⟨h1.trans h2, h3⟩, mem_Icc.mpr ⟨h1, h2⟩⟩
  · cases st₁
    cases st₂
    cases heq
    rfl
  · obtain ⟨ht, hs⟩ := Finset.mem_sigma.mp hts
    obtain ⟨_, hty⟩ := mem_Icc.mp ht
    obtain ⟨hxs, hst⟩ := mem_Icc.mp hs
    exact ⟨(ts.2, ts.1), mem_subintervalFinset.mpr ⟨hxs, hst, hty⟩, rfl⟩

omit [LocallyFiniteOrder X] [DecidableEq X] in
/-- Coordinate representation of `IncidenceCoalgebra.basis` agrees with `coeff`. -/
@[simp]
theorem basis_repr_apply (c : IncidenceCoalgebra F X) (q : IncidenceInterval X) :
    (basis F (X := X)).repr c q = coeff q c := by
  have hlin : (basis F (X := X)).repr.toLinearMap = (equivFinsupp F X).toLinearMap := by
    refine (basis F (X := X)).ext fun p ↦ ?_
    change (basis F (X := X)).repr (basis F p) = equivFinsupp F X (basis F p)
    rw [Module.Basis.repr_self, IncidenceCoalgebra.basis_apply, equivFinsupp_interval]
  have h1 : (basis F (X := X)).repr c = equivFinsupp F X c :=
    DFunLike.congr_fun hlin c
  rw [h1, equivFinsupp_apply, coeff_apply]

/-- Pointwise evaluation of a finite sum in `Finsupp`. -/
theorem finsupp_finset_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (φ : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, φ i) a = ∑ i ∈ s, φ i a := by
  refine Finset.cons_induction (by simp) (fun i t hit ih ↦ ?_) s
  rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

/-- `innerCoalgLinearMap F X h` is a coalgebra homomorphism (`main.tex` lines 425–447). -/
noncomputable def innerCoalgHom (h : (IncidenceAlgebra F X)ˣ) :
    IncidenceCoalgebra F X →ₗc[F] IncidenceCoalgebra F X where
  toLinearMap := innerCoalgLinearMap F X h
  counit_comp := by
    refine lhom_ext fun p ↦ ?_
    have h1 : ((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop 1) p.fst p.snd =
        (1 : IncidenceAlgebra F X) p.fst p.snd := by
      rw [thetaEnd_innerCoalgLinearMap]
      change (innerAut h 1) p.fst p.snd = (1 : IncidenceAlgebra F X) p.fst p.snd
      rw [map_one]
    rw [thetaEnd_apply_apply _ 1 p.le] at h1
    have hpsi1 : (psiAlgEquiv F X 1).ofConv = CoalgebraStruct.counit (R := F) := by
      refine lhom_ext fun q ↦ ?_
      rw [psiAlgEquiv_apply_interval 1 q.le, IncidenceAlgebra.one_apply, counit_interval]
    rw [LinearMap.comp_apply, ← hpsi1, h1, ← psiAlgEquiv_apply_interval (F := F) 1 p.le, hpsi1]
  map_comp_comul := by
    refine lhom_ext fun p ↦ ?_
    apply ((basis F (X := X)).tensorProduct (basis F (X := X))).repr.injective
    ext ⟨q₁, q₂⟩
    let f₁ : IncidenceAlgebra F X := phiAlgEquiv F X (toConv (coeff q₁))
    let f₂ : IncidenceAlgebra F X := phiAlgEquiv F X (toConv (coeff q₂))
    have hpsi₁ : (psiAlgEquiv F X f₁).ofConv = coeff q₁ := by simp [f₁]
    have hpsi₂ : (psiAlgEquiv F X f₂).ofConv = coeff q₂ := by simp [f₂]
    have hmult : ((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop (f₁ * f₂)) p.fst p.snd =
        (((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop f₁) *
          ((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop f₂)) p.fst p.snd := by
      rw [thetaEnd_innerCoalgLinearMap]
      change innerAut h (f₁ * f₂) p.fst p.snd = (innerAut h f₁ * innerAut h f₂) p.fst p.snd
      rw [map_mul]
    have hlhs : ((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop (f₁ * f₂)) p.fst p.snd =
        ((basis F (X := X)).tensorProduct (basis F (X := X))).repr
          (CoalgebraStruct.comul (R := F) (innerCoalgLinearMap F X h (interval F p.le)))
          (q₁, q₂) := by
      rw [thetaEnd_apply_apply _ (f₁ * f₂) p.le, map_mul]
      change (psiAlgEquiv F X f₁ * psiAlgEquiv F X f₂).ofConv
          (innerCoalgLinearMap F X h (interval F p.le)) = _
      rw [LinearMap.convMul_apply]
      change LinearMap.mul' F F (TensorProduct.map (psiAlgEquiv F X f₁).ofConv
          (psiAlgEquiv F X f₂).ofConv
          (CoalgebraStruct.comul (R := F) (innerCoalgLinearMap F X h (interval F p.le)))) = _
      rw [hpsi₁, hpsi₂]
      generalize CoalgebraStruct.comul (R := F) (innerCoalgLinearMap F X h (interval F p.le)) = t
      refine TensorProduct.inductionOn t (fun u v ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
      · simp only [TensorProduct.map_tmul, LinearMap.mul'_apply,
          Module.Basis.tensorProduct_repr_tmul_apply, basis_repr_apply, smul_eq_mul, mul_comm]
      · simp only [map_add, Finsupp.add_apply, ih₁, ih₂]
    have hrhs :
        (((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop f₁) *
          ((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop f₂)) p.fst p.snd =
        ((basis F (X := X)).tensorProduct (basis F (X := X))).repr
          (TensorProduct.map (innerCoalgLinearMap F X h) (innerCoalgLinearMap F X h)
            (CoalgebraStruct.comul (R := F) (interval F p.le)))
          (q₁, q₂) := by
      rw [IncidenceAlgebra.mul_apply, comul_interval, map_sum, map_sum, finsupp_finset_sum_apply]
      rw [← Finset.sum_attach (Icc p.fst p.snd) fun z ↦
        ((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop f₁) p.fst z *
          ((thetaEndAntiHom F X (innerCoalgLinearMap F X h)).unop f₂) z p.snd]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz := mem_Icc.mp z.2
      rw [thetaEnd_apply_apply _ f₁ hz.1, thetaEnd_apply_apply _ f₂ hz.2, hpsi₁, hpsi₂]
      simp only [TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
        basis_repr_apply, smul_eq_mul, mul_comm]
    exact (hrhs.symm.trans hmult.symm).trans hlhs

/-- Explicit inner coalgebra automorphism $\nu_h \in \mathrm{Aut}(\mathrm{Co}(X, F))$ determined
by an invertible element $h \in I(X, F)^\times$ via Section 7, equation (2)
($\nu_h([x, y]) = \sum_{x \le s \le t \le y} h^{-1}(x, s) h(t, y) [s, t]$). -/
noncomputable def unitToInnerCoalgAut (h : (IncidenceAlgebra F X)ˣ) :
    IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X :=
  CoalgEquiv.ofCoalgHom (innerCoalgHom F X h) (innerCoalgHom F X h⁻¹)
    (by
      apply CoalgHom.linearMapOfClass_injective
      apply thetaEndAntiHom_injective (F := F) (X := X)
      change thetaEndAntiHom F X (innerCoalgLinearMap F X h * innerCoalgLinearMap F X h⁻¹) =
        thetaEndAntiHom F X 1
      apply unop_injective
      rw [map_mul, unop_mul, thetaEnd_innerCoalgLinearMap, thetaEnd_innerCoalgLinearMap,
        map_one, unop_one]
      ext f a b _
      change innerAut h⁻¹ (innerAut h f) a b = f a b
      simp [mul_assoc])
    (by
      apply CoalgHom.linearMapOfClass_injective
      apply thetaEndAntiHom_injective (F := F) (X := X)
      change thetaEndAntiHom F X (innerCoalgLinearMap F X h⁻¹ * innerCoalgLinearMap F X h) =
        thetaEndAntiHom F X 1
      apply unop_injective
      rw [map_mul, unop_mul, thetaEnd_innerCoalgLinearMap, thetaEnd_innerCoalgLinearMap,
        map_one, unop_one]
      ext f a b _
      change innerAut h (innerAut h⁻¹ f) a b = f a b
      simp [mul_assoc])

/-- **Proposition 7.3 (Dual relation)**: $\Theta(\nu_h) = \mu_h$ (`innerAut h`). -/
theorem theta_unitToInnerCoalgAut (h : (IncidenceAlgebra F X)ˣ) :
    (thetaAutAntiHom F X (unitToInnerCoalgAut F X h)).unop = innerAut h := by
  ext f a b hab
  rw [thetaAutAntiHom_apply_apply F X _ f hab]
  have happ : unitToInnerCoalgAut F X h (interval F hab) =
      innerCoalgLinearMap F X h (interval F hab) := rfl
  rw [happ, ← thetaEnd_apply_apply (innerCoalgLinearMap F X h) f hab,
    thetaEnd_innerCoalgLinearMap]
  rfl

/-- **Proposition 7.3 (Innerness)**: $\nu_h$ is an inner automorphism of the coalgebra
$\mathrm{Co}(X, F)$. -/
theorem unitToInnerCoalgAut_mem_innerCoalgAut (h : (IncidenceAlgebra F X)ˣ) :
    unitToInnerCoalgAut F X h ∈ innerCoalgAutSubgroup F (IncidenceCoalgebra F X) := by
  rw [mem_innerCoalgAutSubgroup_iff_theta, theta_unitToInnerCoalgAut]
  exact ⟨h, rfl⟩

/-- **Corollary 7.4**: The restriction of $\Theta$ to $\mathrm{In}(\mathrm{Aut}\, C)$ is a group
anti-isomorphism $\mathrm{In}(\mathrm{Aut}\, C) \simeq^*
(\mathrm{In}(\mathrm{Aut}\, A))^{\mathrm{op}}$. -/
noncomputable def innerCoalgAutAntiEquiv :
    innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ≃* (innerAutSubgroup F X)ᵐᵒᵖ :=
  MulEquiv.ofBijective
    ({ toFun := fun ν ↦ op
         ⟨(thetaAutAntiHom F X ν.1).unop, (mem_innerCoalgAutSubgroup_iff_theta F X ν.1).mp ν.2⟩
       map_one' := by
         apply unop_injective
         apply Subtype.ext
         exact congrArg unop (map_one (thetaAutAntiHom F X))
       map_mul' := fun ν₁ ν₂ ↦ by
         apply unop_injective
         apply Subtype.ext
         exact congrArg unop (map_mul (thetaAutAntiHom F X) ν₁.1 ν₂.1) } :
      innerCoalgAutSubgroup F (IncidenceCoalgebra F X) →* (innerAutSubgroup F X)ᵐᵒᵖ)
    ⟨fun _ _ h ↦ Subtype.ext <| thetaAutAntiHom_injective F X <|
        unop_injective <| Subtype.ext_iff.mp (op_injective h),
      fun μ ↦ by
        obtain ⟨h, hh⟩ := μ.unop.2
        refine ⟨⟨unitToInnerCoalgAut F X h, unitToInnerCoalgAut_mem_innerCoalgAut F X h⟩, ?_⟩
        apply unop_injective
        apply Subtype.ext
        exact (theta_unitToInnerCoalgAut F X h).trans hh⟩

/-- Subgroup $\mathrm{In}_0(\mathrm{Aut}\, C) = \Theta^{-1}(\mathrm{In}_0(\mathrm{Aut}\, A))$ of
diagonal inner coalgebra automorphisms (`main.tex` line 484). -/
noncomputable def innerZeroCoalgAutSubgroup :
    Subgroup (IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) :=
  (innerZeroAutSubgroup F X).op.comap (thetaAutAntiHom F X)

/-- Subgroup $\mathrm{In}_1(\mathrm{Aut}\, C) = \Theta^{-1}(\mathrm{In}_1(\mathrm{Aut}\, A))$ of
unitriangular inner coalgebra automorphisms (`main.tex` line 484). -/
noncomputable def innerOneCoalgAutSubgroup :
    Subgroup (IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) :=
  (innerOneAutSubgroup F X).op.comap (thetaAutAntiHom F X)

instance innerOneCoalgAutSubgroup_normal :
    (innerOneCoalgAutSubgroup F X).Normal := by
  unfold innerOneCoalgAutSubgroup
  infer_instance

theorem innerZeroCoalgAutSubgroup_le_inner :
    innerZeroCoalgAutSubgroup F X ≤ innerCoalgAutSubgroup F (IncidenceCoalgebra F X) := by
  intro ν hν
  rw [mem_innerCoalgAutSubgroup_iff_theta]
  exact innerZeroAutSubgroup_le_innerAutSubgroup F X hν

theorem innerOneCoalgAutSubgroup_le_inner :
    innerOneCoalgAutSubgroup F X ≤ innerCoalgAutSubgroup F (IncidenceCoalgebra F X) := by
  intro ν hν
  rw [mem_innerCoalgAutSubgroup_iff_theta]
  exact innerOneAutSubgroup_le_innerAutSubgroup F X hν

/-- **Corollary 7.5**: Semidirect decomposition
$\mathrm{In}(\mathrm{Aut}\, C) = \mathrm{In}_1(\mathrm{Aut}\, C) \rtimes
\mathrm{In}_0(\mathrm{Aut}\, C)$. -/
theorem isComplement'_innerOne_innerZero_coalgAut :
    (innerOneCoalgAutSubgroup F X |>.subgroupOf
      (innerCoalgAutSubgroup F (IncidenceCoalgebra F X))).IsComplement'
    (innerZeroCoalgAutSubgroup F X |>.subgroupOf
      (innerCoalgAutSubgroup F (IncidenceCoalgebra F X))) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨ν, hν⟩ ⟨h1, h0⟩
    apply Subtype.ext
    apply thetaAutAntiHom_injective F X
    rw [Subgroup.coe_one, map_one]
    apply unop_injective
    have hcomp := (isComplement'_innerOne_innerZero_in_inner F X).disjoint
    rw [disjoint_iff, Subgroup.eq_bot_iff_forall] at hcomp
    have hmemA : (thetaAutAntiHom F X ν).unop ∈ innerAutSubgroup F X :=
      (mem_innerCoalgAutSubgroup_iff_theta F X ν).mp hν
    exact congrArg Subtype.val (hcomp ⟨(thetaAutAntiHom F X ν).unop, hmemA⟩ ⟨h1, h0⟩)
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨ν, hν⟩
    have hmemA : (thetaAutAntiHom F X ν).unop ∈ innerAutSubgroup F X :=
      (mem_innerCoalgAutSubgroup_iff_theta F X ν).mp hν
    have hinvA : ((thetaAutAntiHom F X ν).unop)⁻¹ ∈ innerAutSubgroup F X :=
      (innerAutSubgroup F X).inv_mem hmemA
    obtain ⟨⟨μ₁, μ₀⟩, hprod⟩ := (isComplement'_innerOne_innerZero_in_inner F X).2
      ⟨((thetaAutAntiHom F X ν).unop)⁻¹, hinvA⟩
    let ν₁ := (innerCoalgAutAntiEquiv F X).symm (op μ₁.1⁻¹)
    let ν₀ := (innerCoalgAutAntiEquiv F X).symm (op μ₀.1⁻¹)
    have hθ₁ : (thetaAutAntiHom F X ν₁.1).unop = μ₁.1.1⁻¹ :=
      congrArg (fun x : (innerAutSubgroup F X)ᵐᵒᵖ ↦ x.unop.1)
        ((innerCoalgAutAntiEquiv F X).apply_symm_apply (op μ₁.1⁻¹))
    have hθ₀ : (thetaAutAntiHom F X ν₀.1).unop = μ₀.1.1⁻¹ :=
      congrArg (fun x : (innerAutSubgroup F X)ᵐᵒᵖ ↦ x.unop.1)
        ((innerCoalgAutAntiEquiv F X).apply_symm_apply (op μ₀.1⁻¹))
    have hν₁_mem : ν₁.1 ∈ innerOneCoalgAutSubgroup F X := by
      change (thetaAutAntiHom F X ν₁.1).unop ∈ innerOneAutSubgroup F X
      rw [hθ₁]
      exact (innerOneAutSubgroup F X).inv_mem μ₁.2
    have hν₀_mem : ν₀.1 ∈ innerZeroCoalgAutSubgroup F X := by
      change (thetaAutAntiHom F X ν₀.1).unop ∈ innerZeroAutSubgroup F X
      rw [hθ₀]
      exact (innerZeroAutSubgroup F X).inv_mem μ₀.2
    rw [Set.mem_mul]
    refine ⟨ν₁, hν₁_mem, ν₀, hν₀_mem, ?_⟩
    apply Subtype.ext
    apply thetaAutAntiHom_injective F X
    apply unop_injective
    rw [Subgroup.coe_mul, map_mul, unop_mul, hθ₀, hθ₁]
    have hprod_val : μ₁.1.1 * μ₀.1.1 = ((thetaAutAntiHom F X ν).unop)⁻¹ :=
      congrArg Subtype.val hprod
    simpa [mul_inv_rev] using congrArg Inv.inv hprod_val

/-- Explicit semidirect product isomorphism for Corollary 7.5:
$\mathrm{In}_1(\mathrm{Aut}\, C) \rtimes \mathrm{In}_0(\mathrm{Aut}\, C) \simeq^*
\mathrm{In}(\mathrm{Aut}\, C)$. -/
noncomputable def semidirectInnerCoalgAutEquiv :
    let G₀ := innerCoalgAutSubgroup F (IncidenceCoalgebra F X)
    let H := (innerOneCoalgAutSubgroup F X).subgroupOf G₀
    let K := (innerZeroCoalgAutSubgroup F X).subgroupOf G₀
    have : H.Normal := Subgroup.normal_subgroupOf
    H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))] K ≃*
      G₀ :=
  have : ((innerOneCoalgAutSubgroup F X).subgroupOf
    (innerCoalgAutSubgroup F (IncidenceCoalgebra F X))).Normal := Subgroup.normal_subgroupOf
  SemidirectProduct.mulEquivSubgroup (isComplement'_innerOne_innerZero_coalgAut F X)

end Section7Incidence

/-! ### Section 8: Structure of Group `Aut C` (Theorem 8.1) -/

section Section8

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Surjectivity of $\Theta : \mathrm{Aut}(\mathrm{Co}(X, F)) \to
(\mathrm{Aut}(I(X, F)))^{\mathrm{op}}$ (`main.tex` lines 520–525). -/
theorem thetaAutAntiHom_surjective :
    Function.Surjective (thetaAutAntiHom F X) := by
  intro ρ
  obtain ⟨μ, hμ, ψ, hψ, σ, ⟨τ, rfl⟩, hdecomp⟩ := exists_decomp_of_algEquiv F X ρ.unop
  obtain ⟨h, hh⟩ := innerOneAutSubgroup_le_innerAutSubgroup F X hμ
  let ν : IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X := unitToInnerCoalgAut F X h
  let d : MultiplicativeSystem F X := (multSystemEquivMultAutA F X).symm ⟨ψ, hψ⟩
  let m_aut : IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X := multCoalgAut F X d
  let σ_c : IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X := coalgOrderAutHom F X τ
  refine ⟨σ_c * m_aut * ν, ?_⟩
  apply unop_injective
  rw [map_mul, map_mul, unop_mul, unop_mul]
  have hθν : (thetaAutAntiHom F X ν).unop = μ := (theta_unitToInnerCoalgAut F X h).trans hh
  have hθm : (thetaAutAntiHom F X m_aut).unop = ψ := by
    rw [theta_multCoalgAut]
    exact congrArg Subtype.val ((multSystemEquivMultAutA F X).apply_symm_apply ⟨ψ, hψ⟩)
  have hθσ : (thetaAutAntiHom F X σ_c).unop = orderAutEquiv F X τ :=
    congrArg (fun m : (X ≃o X) →* _ ↦ (m τ).unop) (theta_comp_coalgOrderAutHom F X)
  rw [hθν, hθm, hθσ, ← mul_assoc, ← hdecomp]

/-- **Theorem 8.1(2)**: The automorphism groups $\mathrm{Aut}(\mathrm{Co}(X, F))$ and
$\mathrm{Aut}(I(X, F))$ are anti-isomorphic via $\Theta$:
$\mathrm{Aut}(\mathrm{Co}(X, F)) \simeq^* (\mathrm{Aut}(I(X, F)))^{\mathrm{op}}$. -/
noncomputable def thetaAutAntiEquiv :
    (IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) ≃*
      (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X)ᵐᵒᵖ :=
  MulEquiv.ofBijective (thetaAutAntiHom F X)
    ⟨thetaAutAntiHom_injective F X, thetaAutAntiHom_surjective F X⟩

private lemma theta_comap_multAutSubgroup :
    (multAutSubgroup F X).op.comap (thetaAutAntiHom F X) = multCoalgAutSubgroup F X := by
  ext φ
  rw [Subgroup.mem_comap, mem_multCoalgAutSubgroup]
  constructor
  · intro hφ
    let d := (multSystemEquivMultAutA F X).symm ⟨(thetaAutAntiHom F X φ).unop, hφ⟩
    refine ⟨d, ?_⟩
    apply thetaAutAntiHom_injective F X
    apply unop_injective
    rw [theta_multCoalgAut]
    exact congrArg Subtype.val ((multSystemEquivMultAutA F X).apply_symm_apply ⟨_, hφ⟩)
  · rintro ⟨d, rfl⟩
    change (thetaAutAntiHom F X (multCoalgAut F X d)).unop ∈ multAutSubgroup F X
    rw [theta_multCoalgAut]
    exact d.toAlgEquiv_mem_multAutSubgroup F X

/-- Equality $\mathrm{In}_1(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C =
\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C$. -/
theorem innerOne_sup_mult_coalgAut_eq :
    innerOneCoalgAutSubgroup F X ⊔ multCoalgAutSubgroup F X =
      innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X := by
  apply le_antisymm
  · exact sup_le_sup_right (innerOneCoalgAutSubgroup_le_inner F X) _
  · refine sup_le ?_ le_sup_right
    intro ν hν
    have hmemA : (thetaAutAntiHom F X ν).unop ∈
        innerAutSubgroup F X ⊔ multAutSubgroup F X :=
      Subgroup.mem_sup_left ((mem_innerCoalgAutSubgroup_iff_theta F X ν).mp hν)
    have hinvA := (innerAutSubgroup F X ⊔ multAutSubgroup F X).inv_mem hmemA
    obtain ⟨⟨μ₁, ψ⟩, hprod⟩ := (isComplement'_innerOne_mult F X).2
      ⟨((thetaAutAntiHom F X ν).unop)⁻¹, hinvA⟩
    let ν₁ := (thetaAutAntiEquiv F X).symm (op μ₁.1.1⁻¹)
    let m_aut := (thetaAutAntiEquiv F X).symm (op ψ.1.1⁻¹)
    have hν₁ : ν₁ ∈ innerOneCoalgAutSubgroup F X := by
      change (thetaAutAntiEquiv F X ν₁).unop ∈ innerOneAutSubgroup F X
      rw [(thetaAutAntiEquiv F X).apply_symm_apply]
      exact (innerOneAutSubgroup F X).inv_mem μ₁.2
    have hm : m_aut ∈ multCoalgAutSubgroup F X := by
      rw [← theta_comap_multAutSubgroup]
      change (thetaAutAntiEquiv F X m_aut).unop ∈ multAutSubgroup F X
      rw [(thetaAutAntiEquiv F X).apply_symm_apply]
      exact (multAutSubgroup F X).inv_mem ψ.2
    have heq : ν₁ * m_aut = ν := by
      apply (thetaAutAntiEquiv F X).injective
      apply unop_injective
      rw [map_mul, unop_mul, (thetaAutAntiEquiv F X).apply_symm_apply,
        (thetaAutAntiEquiv F X).apply_symm_apply]
      have hprod_val : μ₁.1.1 * ψ.1.1 = ((thetaAutAntiHom F X ν).unop)⁻¹ :=
        congrArg Subtype.val hprod
      change ψ.1.1⁻¹ * μ₁.1.1⁻¹ = (thetaAutAntiHom F X ν).unop
      simpa [mul_inv_rev] using congrArg Inv.inv hprod_val
    rw [← heq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hν₁) (Subgroup.mem_sup_right hm)

/-- Normality of $\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C$ in $\mathrm{Aut}\, C$. -/
instance innerCoalgAut_sup_multCoalgAut_normal :
    (innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X).Normal := by
  have heq : innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X =
      (innerAutSubgroup F X ⊔ multAutSubgroup F X).op.comap (thetaAutAntiHom F X) := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro ν hν
        exact Subgroup.mem_sup_left ((mem_innerCoalgAutSubgroup_iff_theta F X ν).mp hν)
      · intro m hm
        obtain ⟨d, rfl⟩ := mem_multCoalgAutSubgroup F X |>.mp hm
        change (thetaAutAntiHom F X (multCoalgAut F X d)).unop ∈
          innerAutSubgroup F X ⊔ multAutSubgroup F X
        rw [theta_multCoalgAut]
        exact Subgroup.mem_sup_right (d.toAlgEquiv_mem_multAutSubgroup F X)
    · intro φ hφ
      have hinvA : ((thetaAutAntiHom F X φ).unop)⁻¹ ∈
          innerAutSubgroup F X ⊔ multAutSubgroup F X :=
        (innerAutSubgroup F X ⊔ multAutSubgroup F X).inv_mem hφ
      obtain ⟨⟨μ₁, ψ⟩, hprod⟩ := (isComplement'_innerOne_mult F X).2
        ⟨((thetaAutAntiHom F X φ).unop)⁻¹, hinvA⟩
      let ν₁ := (thetaAutAntiEquiv F X).symm (op μ₁.1.1⁻¹)
      let m_aut := (thetaAutAntiEquiv F X).symm (op ψ.1.1⁻¹)
      have hν₁ : ν₁ ∈ innerCoalgAutSubgroup F (IncidenceCoalgebra F X) := by
        rw [mem_innerCoalgAutSubgroup_iff_theta]
        change (thetaAutAntiEquiv F X ν₁).unop ∈ innerAutSubgroup F X
        rw [(thetaAutAntiEquiv F X).apply_symm_apply]
        exact innerOneAutSubgroup_le_innerAutSubgroup F X
          ((innerOneAutSubgroup F X).inv_mem μ₁.2)
      have hm : m_aut ∈ multCoalgAutSubgroup F X := by
        rw [← theta_comap_multAutSubgroup]
        change (thetaAutAntiEquiv F X m_aut).unop ∈ multAutSubgroup F X
        rw [(thetaAutAntiEquiv F X).apply_symm_apply]
        exact (multAutSubgroup F X).inv_mem ψ.2
      have hφeq : ν₁ * m_aut = φ := by
        apply (thetaAutAntiEquiv F X).injective
        apply unop_injective
        rw [map_mul, unop_mul, (thetaAutAntiEquiv F X).apply_symm_apply,
          (thetaAutAntiEquiv F X).apply_symm_apply]
        have hprod_val : μ₁.1.1 * ψ.1.1 = ((thetaAutAntiHom F X φ).unop)⁻¹ :=
          congrArg Subtype.val hprod
        change ψ.1.1⁻¹ * μ₁.1.1⁻¹ = (thetaAutAntiHom F X φ).unop
        simpa [mul_inv_rev] using congrArg Inv.inv hprod_val
      rw [← hφeq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hν₁) (Subgroup.mem_sup_right hm)
  rw [heq]
  infer_instance

/-- **Theorem 8.1(1), inner-multiplicative factor**: Inside
$\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C$, the normal subgroup
$\mathrm{In}_1(\mathrm{Aut}\, C)$ and the subgroup $\mathrm{Mult}\, C$ are complementary:
$\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C =
\mathrm{In}_1(\mathrm{Aut}\, C) \rtimes \mathrm{Mult}\, C$. -/
theorem isComplement'_innerOne_mult_coalgAut :
    (innerOneCoalgAutSubgroup F X |>.subgroupOf
      (innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X)).IsComplement'
    (multCoalgAutSubgroup F X |>.subgroupOf
      (innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X)) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨φ, _⟩ ⟨h1, hm⟩
    apply Subtype.ext
    apply thetaAutAntiHom_injective F X
    rw [Subgroup.coe_one, map_one]
    apply unop_injective
    have hmA : (thetaAutAntiHom F X φ).unop ∈ multAutSubgroup F X := by
      have hm' : φ ∈ multCoalgAutSubgroup F X := hm
      rw [← theta_comap_multAutSubgroup] at hm'
      exact hm'
    have hdisj := (isComplement'_innerOne_mult F X).disjoint
    rw [disjoint_iff, Subgroup.eq_bot_iff_forall] at hdisj
    have hsupA : (thetaAutAntiHom F X φ).unop ∈ innerAutSubgroup F X ⊔ multAutSubgroup F X :=
      Subgroup.mem_sup_right hmA
    exact congrArg Subtype.val (hdisj ⟨(thetaAutAntiHom F X φ).unop, hsupA⟩ ⟨h1, hmA⟩)
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨φ, hφ⟩
    have hφA : (thetaAutAntiHom F X φ).unop ∈ innerAutSubgroup F X ⊔ multAutSubgroup F X := by
      have hle : innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X ≤
          (innerAutSubgroup F X ⊔ multAutSubgroup F X).op.comap (thetaAutAntiHom F X) := by
        refine sup_le ?_ ?_
        · intro ν hν
          exact Subgroup.mem_sup_left ((mem_innerCoalgAutSubgroup_iff_theta F X ν).mp hν)
        · intro m hm
          obtain ⟨d, rfl⟩ := (mem_multCoalgAutSubgroup F X).mp hm
          change (thetaAutAntiHom F X (multCoalgAut F X d)).unop ∈
            innerAutSubgroup F X ⊔ multAutSubgroup F X
          rw [theta_multCoalgAut]
          exact Subgroup.mem_sup_right (d.toAlgEquiv_mem_multAutSubgroup F X)
      exact hle hφ
    have hinvA := (innerAutSubgroup F X ⊔ multAutSubgroup F X).inv_mem hφA
    obtain ⟨⟨μ₁, ψ⟩, hprod⟩ := (isComplement'_innerOne_mult F X).2
      ⟨((thetaAutAntiHom F X φ).unop)⁻¹, hinvA⟩
    let ν₁ := (thetaAutAntiEquiv F X).symm (op μ₁.1.1⁻¹)
    let m_aut := (thetaAutAntiEquiv F X).symm (op ψ.1.1⁻¹)
    have hν₁ : ν₁ ∈ innerOneCoalgAutSubgroup F X := by
      change (thetaAutAntiEquiv F X ν₁).unop ∈ innerOneAutSubgroup F X
      rw [(thetaAutAntiEquiv F X).apply_symm_apply]
      exact (innerOneAutSubgroup F X).inv_mem μ₁.2
    have hm : m_aut ∈ multCoalgAutSubgroup F X := by
      rw [← theta_comap_multAutSubgroup]
      change (thetaAutAntiEquiv F X m_aut).unop ∈ multAutSubgroup F X
      rw [(thetaAutAntiEquiv F X).apply_symm_apply]
      exact (multAutSubgroup F X).inv_mem ψ.2
    have hν₁sup : ν₁ ∈ innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔
        multCoalgAutSubgroup F X :=
      Subgroup.mem_sup_left (innerOneCoalgAutSubgroup_le_inner F X hν₁)
    have hmsup : m_aut ∈ innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔
        multCoalgAutSubgroup F X :=
      Subgroup.mem_sup_right hm
    rw [Set.mem_mul]
    refine ⟨⟨ν₁, hν₁sup⟩, hν₁, ⟨m_aut, hmsup⟩, hm, ?_⟩
    apply Subtype.ext
    apply (thetaAutAntiEquiv F X).injective
    apply unop_injective
    rw [Subgroup.coe_mul, map_mul, unop_mul, (thetaAutAntiEquiv F X).apply_symm_apply,
      (thetaAutAntiEquiv F X).apply_symm_apply]
    have hprod_val : μ₁.1.1 * ψ.1.1 = ((thetaAutAntiHom F X φ).unop)⁻¹ :=
      congrArg Subtype.val hprod
    change ψ.1.1⁻¹ * μ₁.1.1⁻¹ = (thetaAutAntiHom F X φ).unop
    simpa [mul_inv_rev] using congrArg Inv.inv hprod_val

/-- **Theorem 8.1(1), outer semidirect decomposition**: In $\mathrm{Aut}(\mathrm{Co}(X, F))$,
the normal subgroup $\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C$ and the subgroup
$\mathrm{Aut}_C X$ are complementary:
$\mathrm{Aut}\, C = (\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C) \rtimes
\mathrm{Aut}_C X$. -/
theorem isComplement'_innerMult_order_coalgAut :
    (innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X).IsComplement'
      (coalgOrderAutSubgroup F X) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    rintro φ ⟨hsup, ⟨τ, rfl⟩⟩
    have hle : innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X ≤
        (innerAutSubgroup F X ⊔ multAutSubgroup F X).op.comap (thetaAutAntiHom F X) := by
      refine sup_le ?_ ?_
      · intro ν hν
        exact Subgroup.mem_sup_left ((mem_innerCoalgAutSubgroup_iff_theta F X ν).mp hν)
      · intro m hm
        obtain ⟨d, rfl⟩ := (mem_multCoalgAutSubgroup F X).mp hm
        change (thetaAutAntiHom F X (multCoalgAut F X d)).unop ∈
          innerAutSubgroup F X ⊔ multAutSubgroup F X
        rw [theta_multCoalgAut]
        exact Subgroup.mem_sup_right (d.toAlgEquiv_mem_multAutSubgroup F X)
    have hsupA : (thetaAutAntiHom F X (coalgOrderAutHom F X τ)).unop ∈
        innerAutSubgroup F X ⊔ multAutSubgroup F X := hle hsup
    have hθτ : (thetaAutAntiHom F X (coalgOrderAutHom F X τ)).unop = orderAutEquiv F X τ :=
      congrArg (fun m : (X ≃o X) →* _ ↦ (m τ).unop) (theta_comp_coalgOrderAutHom F X)
    rw [hθτ] at hsupA
    have hdisj := (isComplement'_innerMult_order F X).disjoint
    rw [disjoint_iff, Subgroup.eq_bot_iff_forall] at hdisj
    have h1 : orderAutEquiv F X τ = 1 := hdisj (orderAutEquiv F X τ) ⟨hsupA, ⟨τ, rfl⟩⟩
    have hτ1 : τ = 1 := orderAutAntiHom_injective F X (op_injective.eq_iff.mpr h1)
    rw [hτ1, map_one]
  · rw [Set.eq_univ_iff_forall]
    intro φ
    obtain ⟨μ, hμ, ψ, hψ, σ, ⟨τ, rfl⟩, hdecomp⟩ :=
      exists_decomp_of_algEquiv F X ((thetaAutAntiHom F X φ).unop)⁻¹
    let g_A : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X := (μ * ψ)⁻¹
    let g_c := (thetaAutAntiEquiv F X).symm (op g_A)
    have hg_c : g_c ∈
        innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X := by
      let ν₁ := (thetaAutAntiEquiv F X).symm (op μ⁻¹)
      let m_aut := (thetaAutAntiEquiv F X).symm (op ψ⁻¹)
      have hν₁ : ν₁ ∈ innerCoalgAutSubgroup F (IncidenceCoalgebra F X) := by
        rw [mem_innerCoalgAutSubgroup_iff_theta]
        change (thetaAutAntiEquiv F X ν₁).unop ∈ innerAutSubgroup F X
        rw [(thetaAutAntiEquiv F X).apply_symm_apply]
        exact innerOneAutSubgroup_le_innerAutSubgroup F X ((innerOneAutSubgroup F X).inv_mem hμ)
      have hm : m_aut ∈ multCoalgAutSubgroup F X := by
        rw [← theta_comap_multAutSubgroup]
        change (thetaAutAntiEquiv F X m_aut).unop ∈ multAutSubgroup F X
        rw [(thetaAutAntiEquiv F X).apply_symm_apply]
        exact (multAutSubgroup F X).inv_mem hψ
      have heq_gc : ν₁ * m_aut = g_c := by
        apply (thetaAutAntiEquiv F X).injective
        apply unop_injective
        rw [map_mul, unop_mul, (thetaAutAntiEquiv F X).apply_symm_apply,
          (thetaAutAntiEquiv F X).apply_symm_apply,
          (thetaAutAntiEquiv F X).apply_symm_apply]
        simp [g_A, mul_inv_rev]
      rw [← heq_gc]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hν₁) (Subgroup.mem_sup_right hm)
    let σ_c := coalgOrderAutHom F X τ⁻¹
    rw [Set.mem_mul]
    refine ⟨g_c, hg_c, σ_c, ⟨τ⁻¹, rfl⟩, ?_⟩
    apply (thetaAutAntiEquiv F X).injective
    apply unop_injective
    rw [map_mul, unop_mul, (thetaAutAntiEquiv F X).apply_symm_apply]
    have hθσ : (thetaAutAntiEquiv F X σ_c).unop = (orderAutEquiv F X τ)⁻¹ := by
      change (thetaAutAntiHom F X σ_c).unop = (orderAutEquiv F X τ)⁻¹
      have h1 := congrArg (fun m : (X ≃o X) →* _ ↦ (m τ⁻¹).unop) (theta_comp_coalgOrderAutHom F X)
      exact h1.trans (by ext f a b _; rfl)
    rw [hθσ]
    change (orderAutEquiv F X τ)⁻¹ * g_A = (thetaAutAntiHom F X φ).unop
    have hinv_decomp := congrArg Inv.inv hdecomp
    simpa [g_A, mul_inv_rev, mul_assoc] using hinv_decomp.symm

/-- **Theorem 8.1(1), explicit semidirect isomorphism**:
$(\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C) \rtimes \mathrm{Aut}_C X \simeq^*
\mathrm{Aut}(\mathrm{Co}(X, F))$. -/
noncomputable def semidirectCoalgAutEquiv :
    let N := innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X
    let K := coalgOrderAutSubgroup F X
    N ⋊[(N.normalizerMonoidHom).comp (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))] K ≃*
      (IncidenceCoalgebra F X ≃ₗc[F] IncidenceCoalgebra F X) :=
  SemidirectProduct.mulEquivSubgroup (isComplement'_innerMult_order_coalgAut F X)

/-- **Theorem 8.1(1), explicit inner-multiplicative semidirect isomorphism**:
$\mathrm{In}_1(\mathrm{Aut}\, C) \rtimes \mathrm{Mult}\, C \simeq^*
(\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C)$. -/
noncomputable def semidirectInnerOneMultCoalgAutEquiv :
    let G₀ := innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X
    let H := (innerOneCoalgAutSubgroup F X).subgroupOf G₀
    let K := (multCoalgAutSubgroup F X).subgroupOf G₀
    have : H.Normal := Subgroup.normal_subgroupOf
    H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))] K ≃*
      G₀ :=
  have : ((innerOneCoalgAutSubgroup F X).subgroupOf
    (innerCoalgAutSubgroup F (IncidenceCoalgebra F X) ⊔ multCoalgAutSubgroup F X)).Normal :=
    Subgroup.normal_subgroupOf
  SemidirectProduct.mulEquivSubgroup (isComplement'_innerOne_mult_coalgAut F X)

end Section8

/-! ### Joint Intended-Domain Non-Vacuity Witness for Chapter II (`Finset (Fin 2)` over `ℚ`) -/

section ChapterIIWitness

/-- Concrete non-vacuity witness on the 4-element Boolean diamond poset `Finset (Fin 2)` over `ℚ`:
all three semidirect factors `innerOneCoalgAutSubgroup`, `multCoalgAutSubgroup`, and
`coalgOrderAutSubgroup` of `Aut(Co(Finset (Fin 2), ℚ))` in Theorem 8.1(1) are simultaneously
nontrivial, and `Aut(Co(Finset (Fin 2), ℚ))` is non-abelian. -/
theorem chapterII_nonvacuity_witness :
    Nontrivial (innerOneCoalgAutSubgroup ℚ (Finset (Fin 2))) ∧
    Nontrivial (multCoalgAutSubgroup ℚ (Finset (Fin 2))) ∧
    Nontrivial (coalgOrderAutSubgroup ℚ (Finset (Fin 2))) := by
  obtain ⟨hIn1, hMult, hOrd⟩ := fin2_automorphism_witness
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩, hne⟩ := hIn1
    let ν₁ := (thetaAutAntiEquiv ℚ (Finset (Fin 2))).symm (op μ₁)
    let ν₂ := (thetaAutAntiEquiv ℚ (Finset (Fin 2))).symm (op μ₂)
    have hν₁ : ν₁ ∈ innerOneCoalgAutSubgroup ℚ (Finset (Fin 2)) := by
      change (thetaAutAntiEquiv ℚ (Finset (Fin 2)) ν₁).unop ∈
        innerOneAutSubgroup ℚ (Finset (Fin 2))
      rwa [(thetaAutAntiEquiv ℚ (Finset (Fin 2))).apply_symm_apply]
    have hν₂ : ν₂ ∈ innerOneCoalgAutSubgroup ℚ (Finset (Fin 2)) := by
      change (thetaAutAntiEquiv ℚ (Finset (Fin 2)) ν₂).unop ∈
        innerOneAutSubgroup ℚ (Finset (Fin 2))
      rwa [(thetaAutAntiEquiv ℚ (Finset (Fin 2))).apply_symm_apply]
    refine ⟨⟨ν₁, hν₁⟩, ⟨ν₂, hν₂⟩, ?_⟩
    intro heq
    apply hne
    apply Subtype.ext
    have h1 := congrArg (fun x ↦ (thetaAutAntiEquiv ℚ (Finset (Fin 2)) x.1).unop) heq
    simpa [ν₁, ν₂] using h1
  · exact (multCoalgEquivMultAlg ℚ (Finset (Fin 2))).toEquiv.nontrivial
  · obtain ⟨σ₁, σ₂, hne⟩ := hOrd
    have : Nontrivial (orderAutSubgroup ℚ (Finset (Fin 2)))ᵐᵒᵖ :=
      ⟨op σ₁, op σ₂, fun h ↦ hne (op_injective h)⟩
    exact (coalgOrderAutEquivAlgOrderAut ℚ (Finset (Fin 2))).toEquiv.nontrivial

end ChapterIIWitness

end Papers.arxiv_2312_05504
