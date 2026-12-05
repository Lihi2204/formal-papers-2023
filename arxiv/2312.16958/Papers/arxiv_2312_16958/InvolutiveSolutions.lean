module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta,
   "Set-theoretical solutions to the pentagon equation: a survey",
   arXiv:2312.16958 (cimart_16958.tex), https://arxiv.org/abs/2312.16958
   (Communications in Mathematics 33(3), 2025, DOI: https://doi.org/10.46298/cm.12763).
   Original paper copyright (c) 2023-2025 Marzia Mazzotta, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_16958.Defs
public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Classification and Enumeration of Involutive Pentagon Solutions

This module formalizes the classification and enumeration of involutive set-theoretical solutions
to the pentagon equation from Section 3 and Section 5 of Marzia Mazzotta,
*Set-theoretical solutions to the pentagon equation: a survey* (`arXiv:2312.16958`,
`cimart_16958.tex`), following Colazzo, Jespers, and Kubat (2020).

## Main declarations

- `PESolution.IsInvolutive.isCommutative`, `PESolution.IsInvolutive.isCocommutative`: every
  involutive PE solution is both commutative and cocommutative, together with the core algebraic
  identities (`mul_right_comm`, `mul_theta_eq_mul`, `mul_mul_self_cancel`, `theta_mul_left`,
  `theta_mul_right`, `theta_involutive`, `theta_comp_eq_theta_theta`, `theta_comm`).
- `IsAddElementaryAbelianTwoGroup`, `isInvolutive_kacTakesakiSol_iff`,
  `PESolution.IsInvolutive.isomorphic_prod_kacTakesakiSol`: group and left-group decomposition of
  involutive PE solutions.
- `PESolution.IsInvolutive.retractCon`, `PESolution.IsInvolutive.retractSol`,
  `PESolution.IsIrretractable`,
  `PESolution.IsInvolutive.isIrretractable_iff_isomorphic_retractSol`,
  `PESolution.IsInvolutive.isIrretractable_retractSol`: retract congruence, retract
  $\mathrm{Ret}(s)$, and irretractable involutive PE solutions.
- `elemAbTwoSol`, `isInvolutive_elemAbTwoSol`, `isIrretractable_elemAbTwoSol`,
  `PESolution.IsIrretractable.exists_addCommGroup`: classification of irretractable involutive PE
  solutions via elementary abelian $2$-groups $t_A(x, y) = (x, x + y)$.
- `extSol`, `isInvolutive_extSol`, `extSol_isomorphic_trivial`,
  `PESolution.IsInvolutive.exists_isomorphic_extSol`: extensions $\mathrm{Ext}^\sigma_X(t_A)$
  classifying all involutive PE solutions on left-zero semigroups.
- `PESolution.IsInvolutive.exists_isomorphic_extSol_prod`,
  `extSol_prod_kacTakesakiSol_isomorphic_iff`, `InvolutivePEStructure`, `involutivePESetoid`,
  `InvolutiveDecomposition`, `involutivePESetoid_equiv_decomposition`,
  `involutivePESetoid_equiv_natPairs`, `nat_card_involutivePE_eq_choose`: complete structure
  theorem, isomorphism classification, decomposition bijection, and finite enumeration
  $\binom{n + 2}{2}$ for $|S| = 2^n(2m + 1)$.

## Source correspondence

References in `cimart_16958.tex`:
- Section 3 (lines 402--406) and Section 5 (line 584):
  `PESolution.IsInvolutive.theta_comp_eq_theta_theta`, `PESolution.IsInvolutive.mul_right_comm`,
  `PESolution.IsInvolutive.mul_theta_eq_mul`, `PESolution.IsInvolutive.mul_mul_self_cancel`,
  `PESolution.IsInvolutive.theta_mul_right`, `PESolution.IsInvolutive.theta_mul_left`,
  `PESolution.IsInvolutive.theta_involutive`, `PESolution.IsInvolutive.theta_comm`,
  `PESolution.IsInvolutive.isCommutative`, `PESolution.IsInvolutive.isCocommutative`.
- Section 3, Remark 3.1 (lines 409--414):
  `IsAddElementaryAbelianTwoGroup`, `isInvolutive_kacTakesakiSol_iff`,
  `isInvolutive_kacTakesakiSol_comm`, `isInvolutive_prod_kacTakesakiSol`,
  `PESolution.IsInvolutive.isomorphic_prod_kacTakesakiSol`.
- Section 3, retract and irretractability (lines 418--423):
  `PESolution.IsInvolutive.retractCon`, `PESolution.IsInvolutive.isLeftZeroSemigroup_retractCon`,
  `PESolution.IsInvolutive.retractSol`, `PESolution.IsInvolutive.isInvolutive_retractSol`,
  `PESolution.IsIrretractable`, `PESolution.IsInvolutive.isIrretractable_iff_retractCon_eq_bot`,
  `PESolution.IsInvolutive.isIrretractable_iff_isomorphic_retractSol`,
  `PESolution.IsInvolutive.isIrretractable_retractSol`.
- Section 3, Proposition 3.2 (lines 428--434):
  `elemAbTwoSol`, `isInvolutive_elemAbTwoSol`, `isIrretractable_elemAbTwoSol`,
  `PESolution.IsIrretractable.exists_addCommGroup`,
  `PESolution.IsIrretractable.exists_isomorphic_elemAbTwoSol`.
- Section 3, Lemma 3.3 (lines 441--446):
  `extSol`, `isInvolutive_extSol`, `extSol_isomorphic_trivial`,
  `PESolution.IsInvolutive.exists_isomorphic_extSol`.
- Section 3, Theorem 3.4 (lines 451--459) and Corollary 5.7 (lines 461--462):
  `PESolution.IsInvolutive.exists_isomorphic_extSol_prod`,
  `extSol_prod_kacTakesakiSol_isomorphic_iff`, `InvolutivePEStructure`, `involutivePESetoid`,
  `InvolutiveDecomposition`, `involutivePESetoid_equiv_decomposition`,
  `involutivePESetoid_equiv_natPairs`, `nat_card_involutivePE_eq_choose`.

## Formalization Notes

- Section 3, Theorem 3.4 (line 456): the source writes $\sigma : G \to \mathrm{Sym}(X)$ in
  $s = \mathrm{Ext}^\sigma_X(t_A) \times s_G$. By Lemma 3.3 (lines 442--445), the extension
  $\mathrm{Ext}^\sigma_X(t_A)$ requires a map $\sigma : A \to \mathrm{Sym}(X)$ (not
  $G \to \mathrm{Sym}(X)$). In fact, choosing $A = \mathbb{Z}/2\mathbbZ$, $G = \{1\}$, and a
  set $X$ with $|X| \ge 2$ gives a genuine involutive PE solution on $X \times A \times G$ for
  which no nontrivial $\sigma : G \to \mathrm{Sym}(X)$ even exists
  (`extSol_prod_sigma_domain_note`), and $\mathrm{Ext}^\sigma_X(t_A)$ is always isomorphic to the
  untwisted extension $\mathrm{Ext}^1_X(t_A)$ (`extSol_isomorphic_trivial`).
-/

@[expose] public section

namespace Papers.arxiv_2312_16958

/-! ### 1. Core Identities, Commutativity, and Cocommutativity of Involutive PE Solutions -/

section CoreIdentities
variable {X : Type*} [Semigroup X]

namespace PESolution.IsInvolutive

private def toMapEquiv {S : PESolution X} (hS : S.IsInvolutive) : (X × X) ≃ (X × X) :=
  ⟨S.toMap, S.toMap, hS, hS⟩

private lemma opposite_eqns {S : PESolution X} (hS : S.IsInvolutive) (x y z : X) :
    S.theta z (S.theta y x) = S.theta (S.theta z y) x ∧
      S.theta (z * S.theta y x) (y * x) = S.theta z y * x ∧
      (z * S.theta y x) * (y * x) = z * y := by
  have hopp : IsPESolution (oppositeEquiv (toMapEquiv hS)) :=
    (isPESolution_oppositeEquiv_iff (toMapEquiv hS)).mp S.isPESolution
  have hopp_fun : (oppositeEquiv (toMapEquiv hS) : X × X → X × X) =
      fun p : X × X ↦ (S.theta p.2 p.1, p.2 * p.1) := funext fun ⟨_, _⟩ ↦ rfl
  rw [hopp_fun] at hopp
  have hopp' := (isPESolution_prodMk_iff (fun a b ↦ S.theta b a) (fun a b ↦ b * a)).mp hopp
  exact ⟨hopp'.1 x y z, hopp'.2.1 x y z, hopp'.2.2 x y z⟩

/-- Composition identity $\theta_z(\theta_y(x)) = \theta_{\theta_z(y)}(x)$ for an involutive PE
solution. -/
theorem theta_theta_eq {S : PESolution X} (hS : S.IsInvolutive) (z y x : X) :
    S.theta z (S.theta y x) = S.theta (S.theta z y) x := (opposite_eqns hS x y z).1

/-- Functional composition form $\theta_z \circ \theta_y = \theta_{\theta_z(y)}$ for an involutive
PE solution. -/
theorem theta_comp_eq_theta_theta {S : PESolution X} (hS : S.IsInvolutive) (z y : X) :
    S.theta z ∘ S.theta y = S.theta (S.theta z y) := funext (hS.theta_theta_eq z y)

/-- Right-commutativity $x y z = x z y$ in the underlying semigroup of an involutive PE solution. -/
theorem mul_right_comm {S : PESolution X} (hS : S.IsInvolutive) (x y z : X) :
    x * y * z = x * z * y := by
  have hopp := (opposite_eqns hS (S.theta y z) (y * z) x).2.2
  rw [hS.theta_mul_theta y z, hS.mul_theta_eq y z, ← mul_assoc] at hopp; exact hopp.symm

/-- Cocommutative product identity $x \theta_y(z) = x z$ for an involutive PE solution. -/
theorem mul_theta_eq_mul {S : PESolution X} (hS : S.IsInvolutive) (x y z : X) :
    x * S.theta y z = x * z := by
  have heq : S.theta (x * z) y = S.theta x (y * z) * S.theta y z := by
    have h := (opposite_eqns hS (S.theta y z) (y * z) x).2.1
    rwa [hS.theta_mul_theta y z, hS.mul_theta_eq y z] at h
  calc
    x * S.theta y z = (x * (y * z) * S.theta x (y * z)) * S.theta y z := by
        rw [hS.mul_theta_eq x (y * z)]
    _ = (x * z * y) * (S.theta x (y * z) * S.theta y z) := by
        rw [← mul_assoc, hS.mul_right_comm x y z, mul_assoc]
    _ = (x * z * y) * S.theta (x * z) y := by rw [← heq]
    _ = x * z := hS.mul_theta_eq (x * z) y

/-- Square-right-cancellation $x y y = x$ in the underlying semigroup of an involutive PE
solution. -/
theorem mul_mul_self_cancel {S : PESolution X} (hS : S.IsInvolutive) (x y : X) : x * y * y = x :=
  (hS.mul_theta_eq_mul (x * y) x y).symm.trans (hS.mul_theta_eq x y)

/-- Right multiplication law $\theta_x(y z) = \theta_x(y) z$ for an involutive PE solution. -/
theorem theta_mul_right {S : PESolution X} (hS : S.IsInvolutive) (x y z : X) :
    S.theta x (y * z) = S.theta x y * z :=
  (S.mul_theta x y z).symm.trans (hS.mul_theta_eq_mul (S.theta x y) (x * y) z)

/-- Left multiplication invariance $\theta_{x y}(z) = \theta_x(z)$ for an involutive PE
solution. -/
theorem theta_mul_left {S : PESolution X} (hS : S.IsInvolutive) (x y z : X) :
    S.theta (x * y) z = S.theta x z := by
  have h := (opposite_eqns hS (S.theta z y) (z * y) x).2.1
  rw [hS.theta_mul_theta z y, hS.mul_theta_eq z y] at h
  calc S.theta (x * y) z = S.theta x (z * y) * S.theta z y := h
    _ = (S.theta x z * y) * S.theta z y := by rw [hS.theta_mul_right x z y]
    _ = (S.theta x z * y) * y := hS.mul_theta_eq_mul (S.theta x z * y) z y
    _ = S.theta x z := hS.mul_mul_self_cancel (S.theta x z) y

/-- Each map $\theta_x : X \to X$ of an involutive PE solution is an involution:
$\theta_x(\theta_x(y)) = y$. -/
theorem theta_involutive {S : PESolution X} (hS : S.IsInvolutive) (x : X) :
    Function.Involutive (S.theta x) := fun y ↦ by
  rw [← hS.theta_mul_left x y (S.theta x y), hS.theta_mul_theta x y]

/-- Commutation of the family $\{\theta_x\}_{x \in X}$:
$\theta_x \circ \theta_y = \theta_y \circ \theta_x$. -/
theorem theta_comm {S : PESolution X} (hS : S.IsInvolutive) (x y : X) :
    S.theta x ∘ S.theta y = S.theta y ∘ S.theta x := funext fun z ↦ by
  calc S.theta x (S.theta y z)
      = S.theta y (S.theta y (S.theta x (S.theta y z))) := (hS.theta_involutive y _).symm
    _ = S.theta y (S.theta y (S.theta x (S.theta y (S.theta x (S.theta x z))))) := by
        rw [hS.theta_involutive x z]
    _ = S.theta y (S.theta (S.theta y x) (S.theta (S.theta y x) (S.theta x z))) := by
        rw [hS.theta_theta_eq y x, hS.theta_theta_eq y x]
    _ = S.theta y (S.theta x z) := by rw [hS.theta_involutive (S.theta y x)]

/-- Every involutive PE solution is commutative. -/
theorem isCommutative {S : PESolution X} (hS : S.IsInvolutive) : S.IsCommutative :=
  (PESolution.isCommutative_iff_eqns S).mpr
    ⟨fun x y z ↦ hS.mul_right_comm x z y, fun x y ↦ funext fun z ↦ (hS.theta_mul_left x y z).symm⟩

/-- Every involutive PE solution is cocommutative. -/
theorem isCocommutative {S : PESolution X} (hS : S.IsInvolutive) : S.IsCocommutative :=
  (PESolution.isCocommutative_iff_eqns S).mpr ⟨hS.mul_theta_eq_mul, hS.theta_comm⟩

end PESolution.IsInvolutive
end CoreIdentities

/-! ### 2. Groups, Elementary Abelian 2-Groups, and Left-Group Decomposition -/

section Remark31

/-- An additive commutative group $A$ is an additive elementary abelian $2$-group if every
element has order dividing $2$, i.e., $a + a = 0$ for all $a \in A$. -/
def IsAddElementaryAbelianTwoGroup (A : Type*) [AddCommGroup A] : Prop := ∀ a : A, a + a = 0
lemma isAddElementaryAbelianTwoGroup_def (A : Type*) [AddCommGroup A] :
    IsAddElementaryAbelianTwoGroup A = ∀ a : A, a + a = 0 := rfl
@[simp, grind =] lemma isAddElementaryAbelianTwoGroup_iff (A : Type*) [AddCommGroup A] :
    IsAddElementaryAbelianTwoGroup A ↔ ∀ a : A, a + a = 0 := Iff.rfl

/-- Negation is the identity in an additive elementary abelian $2$-group. -/
theorem IsAddElementaryAbelianTwoGroup.neg_eq {A : Type*} [AddCommGroup A]
    (hA : IsAddElementaryAbelianTwoGroup A) (a : A) : -a = a :=
  neg_eq_of_add_eq_zero_left (hA a)

/-- Subtraction coincides with addition in an additive elementary abelian $2$-group. -/
theorem IsAddElementaryAbelianTwoGroup.sub_eq_add {A : Type*} [AddCommGroup A]
    (hA : IsAddElementaryAbelianTwoGroup A) (a b : A) : a - b = a + b := by
  rw [sub_eq_add_neg, hA.neg_eq b]

/-- Equivalence between `IsAddElementaryAbelianTwoGroup A` and
`Group.IsElementaryAbelianPGroup 2 (Multiplicative A)`. -/
theorem isAddElementaryAbelianTwoGroup_iff_multiplicative (A : Type*) [AddCommGroup A] :
    IsAddElementaryAbelianTwoGroup A ↔ Group.IsElementaryAbelianPGroup 2 (Multiplicative A) := by
  rw [isAddElementaryAbelianTwoGroup_iff, Group.isElementaryAbelianPGroup_iff]
  refine ⟨fun h ↦ ⟨⟨⟨fun x y ↦ mul_comm x y⟩⟩, fun g ↦ Multiplicative.toAdd.injective ?_⟩,
    fun ⟨_, hp⟩ a ↦ ?_⟩
  · simpa [two_nsmul] using h g.toAdd
  · simpa [two_nsmul] using congr_arg Multiplicative.toAdd (hp (Multiplicative.ofAdd a))

/-- Equivalence between `Group.IsElementaryAbelianPGroup 2 G` and
`IsAddElementaryAbelianTwoGroup (Additive G)` for a commutative group $G$. -/
theorem isElementaryAbelianTwo_iff_additive (G : Type*) [CommGroup G] :
    Group.IsElementaryAbelianPGroup 2 G ↔ IsAddElementaryAbelianTwoGroup (Additive G) := by
  rw [Group.isElementaryAbelianPGroup_iff, isAddElementaryAbelianTwoGroup_iff]
  refine ⟨fun ⟨_, hp⟩ a ↦ Additive.toMul.injective ?_, fun h ↦ ⟨⟨⟨mul_comm⟩⟩, fun g ↦ ?_⟩⟩
  · simpa [sq] using hp a.toMul
  · simpa [sq] using congr_arg Additive.toMul (h (Additive.ofMul g))

/-- Any group $G$ satisfying $g^2 = 1$ for all $g \in G$ is commutative. -/
theorem comm_of_forall_sq_eq_one {G : Type*} [Group G] (h : ∀ g : G, g ^ 2 = 1) (x y : G) :
    x * y = y * x := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_left (by simpa [sq] using h g)
  calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv y, hinv x]

/-- Characterization of `Group.IsElementaryAbelianPGroup 2 G` purely by $g^2 = 1$. -/
theorem isElementaryAbelianTwo_iff_forall_sq_eq_one (G : Type*) [Group G] :
    Group.IsElementaryAbelianPGroup 2 G ↔ ∀ g : G, g ^ 2 = 1 := by
  rw [Group.isElementaryAbelianPGroup_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨comm_of_forall_sq_eq_one h⟩⟩, h⟩⟩

/-- Every group $G$ whose Kac--Takesaki PE solution is involutive is commutative. -/
theorem isInvolutive_kacTakesakiSol_comm {G : Type*} [Group G]
    (hG : (kacTakesakiSol G).IsInvolutive) (x y : G) : x * y = y * x :=
  comm_of_forall_sq_eq_one (fun g ↦ by
    simpa [kacTakesakiSol_theta, one_mul, sq] using hG.mul_theta_eq 1 g) x y

/-- Remark 3.1(1): For any group $G$, the Kac--Takesaki PE solution `kacTakesakiSol G` is
involutive if and only if $G$ is an elementary abelian $2$-group. -/
theorem isInvolutive_kacTakesakiSol_iff (G : Type*) [Group G] :
    (kacTakesakiSol G).IsInvolutive ↔ Group.IsElementaryAbelianPGroup 2 G := by
  rw [PESolution.isInvolutive_iff_eqns, isElementaryAbelianTwo_iff_forall_sq_eq_one]
  refine ⟨fun h g ↦ by simpa [kacTakesakiSol_theta, one_mul, sq] using (h 1 g).1,
    fun h x y ↦ ?_⟩
  simp only [kacTakesakiSol_theta, and_true]; rw [mul_assoc, ← sq, h y, mul_one]

/-- If $s_L$ is an involutive PE solution on a semigroup $L$ (in particular, a left-zero semigroup)
and $G$ is an elementary abelian $2$-group, then $s_L \times s_G$ is an involutive PE solution on
$L \times G$. -/
theorem isInvolutive_prod_kacTakesakiSol {L G : Type*} [Semigroup L]
    {sL : PESolution L} (hsL : sL.IsInvolutive)
    [Group G] (hG : Group.IsElementaryAbelianPGroup 2 G) :
    (sL.prod (kacTakesakiSol G)).IsInvolutive :=
  hsL.prod ((isInvolutive_kacTakesakiSol_iff G).mpr hG)

namespace PESolution.IsInvolutive
section LeftGroupDecomposition
universe u
variable {X : Type u} [Semigroup X]

private lemma isIdempotentElem_mul_self {S : PESolution X} (hS : S.IsInvolutive) (x : X) :
    IsIdempotentElem (x * x) := by rw [IsIdempotentElem, ← mul_assoc, hS.mul_mul_self_cancel x x]

private lemma mul_idem_eq_self {S : PESolution X} (hS : S.IsInvolutive) {f : X}
    (hf : IsIdempotentElem f) (e : X) : e * f = e := by
  calc e * f = e * (f * f) := by rw [hf.eq]
    _ = (e * f) * f := (mul_assoc e f f).symm
    _ = e := hS.mul_mul_self_cancel e f

lemma theta_idem_isIdempotentElem {S : PESolution X} (hS : S.IsInvolutive) {e f : X}
    (hf : IsIdempotentElem f) : IsIdempotentElem (S.theta e f) := by
  rw [IsIdempotentElem]
  calc S.theta e f * S.theta e f = S.theta e f * f := hS.mul_theta_eq_mul (S.theta e f) e f
    _ = S.theta e (f * f) := (hS.theta_mul_right e f f).symm
    _ = S.theta e f := by rw [hf.eq]

/-- Left-zero semigroup component of the left-group decomposition of an involutive PE solution `S`
on `X`: its carrier is `Semigroup.LeftZeroSemigroup {e : X // IsIdempotentElem e}` and its `theta`
is induced by `S.theta`. -/
def leftZeroDecompSol {S : PESolution X} (hS : S.IsInvolutive) :
    PESolution (Semigroup.LeftZeroSemigroup {e : X // IsIdempotentElem e}) where
  theta e₁ e₂ := ⟨⟨S.theta e₁.val.1 e₂.val.1, theta_idem_isIdempotentElem hS e₂.val.2⟩⟩
  mul_theta _ _ _ := rfl
  theta_theta e₁ e₂ e₃ := Semigroup.LeftZeroSemigroup.ext <| Subtype.ext <| by
    simpa [Semigroup.LeftZeroSemigroup.mul_eq, mul_idem_eq_self hS e₂.val.2 e₁.val.1] using
      S.theta_theta e₁.val.1 e₂.val.1 e₃.val.1

/-- The left-zero semigroup component `leftZeroDecompSol hS` is an involutive PE solution. -/
theorem isInvolutive_leftZeroDecompSol {S : PESolution X} (hS : S.IsInvolutive) :
    (leftZeroDecompSol hS).IsInvolutive :=
  (PESolution.isInvolutive_iff_eqns _).mpr fun e₁ e₂ ↦ ⟨rfl, Semigroup.LeftZeroSemigroup.ext <|
    Subtype.ext <| by
      simpa [leftZeroDecompSol, Semigroup.LeftZeroSemigroup.mul_eq,
        mul_idem_eq_self hS e₂.val.2 e₁.val.1] using hS.theta_mul_theta e₁.val.1 e₂.val.1⟩

private lemma groupSlice_mul_mem {e₀ g₁ g₂ : X}
    (hg₁ : e₀ * g₁ = g₁) : e₀ * (g₁ * g₂) = g₁ * g₂ := by rw [← mul_assoc, hg₁]

@[instance_reducible]
private def groupSliceGroup {S : PESolution X} (hS : S.IsInvolutive) (x₀ : X) :
    Group {g : X // (x₀ * x₀) * g = g} where
  mul a b := ⟨a.1 * b.1, groupSlice_mul_mem a.2⟩
  one := ⟨x₀ * x₀, (isIdempotentElem_mul_self hS x₀).eq⟩
  inv a := a
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext a.2
  mul_one a := Subtype.ext (mul_idem_eq_self hS (isIdempotentElem_mul_self hS x₀) a.1)
  inv_mul_cancel a := Subtype.ext <| by
    have ha := hS.mul_mul_self_cancel (x₀ * x₀) a.1; rwa [a.2] at ha

private lemma groupSlice_isElemAbTwo {S : PESolution X} (hS : S.IsInvolutive) (x₀ : X) :
    @Group.IsElementaryAbelianPGroup 2 {g : X // (x₀ * x₀) * g = g} (groupSliceGroup hS x₀) := by
  let _ : Group {g : X // (x₀ * x₀) * g = g} := groupSliceGroup hS x₀
  refine (isElementaryAbelianTwo_iff_forall_sq_eq_one _).mpr fun a ↦ Subtype.ext ?_
  calc (a ^ 2).1 = a.1 * a.1 := by rw [sq]; rfl
    _ = ((x₀ * x₀) * a.1) * a.1 := by rw [a.2]
    _ = x₀ * x₀ := hS.mul_mul_self_cancel (x₀ * x₀) a.1

/-- Remark 3.1(2), converse (Clifford--Preston / Colazzo--Jespers--Kubat left-group
decomposition): every involutive PE solution on a nonempty semigroup $X$ is isomorphic to
$s_L \times s_G$ for an involutive PE solution $s_L$ on a nonempty left-zero semigroup $L$ and an
elementary abelian $2$-group $G$. -/
theorem isomorphic_prod_kacTakesakiSol [Nonempty X] {S : PESolution X}
    (hS : S.IsInvolutive) :
    ∃ (L : Type u) (_ : Nonempty L) (sL : PESolution (Semigroup.LeftZeroSemigroup L))
      (G : Type u) (_ : Group G),
      sL.IsInvolutive ∧ Group.IsElementaryAbelianPGroup 2 G ∧
        S.Isomorphic (sL.prod (kacTakesakiSol G)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let e₀ : X := x₀ * x₀
  have he₀ : IsIdempotentElem e₀ := isIdempotentElem_mul_self hS x₀
  let L : Type u := {e : X // IsIdempotentElem e}; let G : Type u := {g : X // e₀ * g = g}
  let instG : Group G := groupSliceGroup hS x₀
  let sL : PESolution (Semigroup.LeftZeroSemigroup L) := leftZeroDecompSol hS
  let φ : X → Semigroup.LeftZeroSemigroup L × G := fun x ↦
    (⟨⟨x * x, isIdempotentElem_mul_self hS x⟩⟩, ⟨e₀ * x, by rw [← mul_assoc, he₀.eq]⟩)
  let ψ : Semigroup.LeftZeroSemigroup L × G → X := fun ⟨e, g⟩ ↦ e.val.1 * g.1
  have hleft : Function.LeftInverse ψ φ := fun x ↦ by
    change (x * x) * (e₀ * x) = x
    rw [← mul_assoc, mul_idem_eq_self hS he₀ (x * x), hS.mul_mul_self_cancel x x]
  have hright : Function.RightInverse ψ φ := by
    rintro ⟨⟨⟨e, he⟩⟩, ⟨g, hg⟩⟩
    refine Prod.ext (Semigroup.LeftZeroSemigroup.ext (Subtype.ext ?_)) (Subtype.ext ?_)
    · change (e * g) * (e * g) = e
      calc (e * g) * (e * g) = ((e * g) * e) * g := (mul_assoc (e * g) e g).symm
        _ = (e * e * g) * g := by rw [hS.mul_right_comm e g e]
        _ = (e * g) * g := by rw [he.eq]
        _ = e := hS.mul_mul_self_cancel e g
    · change e₀ * (e * g) = g; rw [← mul_assoc, mul_idem_eq_self hS he e₀, hg]
  have hmul : ∀ x y : X, φ (x * y) = φ x * φ y := fun x y ↦ by
    refine Prod.ext (Semigroup.LeftZeroSemigroup.ext (Subtype.ext ?_)) (Subtype.ext ?_)
    · change (x * y) * (x * y) = x * x
      calc (x * y) * (x * y) = ((x * y) * x) * y := (mul_assoc (x * y) x y).symm
        _ = (x * x * y) * y := by rw [hS.mul_right_comm x y x]
        _ = x * x := hS.mul_mul_self_cancel (x * x) y
    · change e₀ * (x * y) = (e₀ * x) * (e₀ * y)
      calc e₀ * (x * y) = (e₀ * x) * y := (mul_assoc e₀ x y).symm
        _ = ((e₀ * x) * e₀) * y := by rw [mul_idem_eq_self hS he₀ (e₀ * x)]
        _ = (e₀ * x) * (e₀ * y) := mul_assoc (e₀ * x) e₀ y
  have hθ : ∀ x y : X, φ (S.theta x y) = (sL.prod (kacTakesakiSol G)).theta (φ x) (φ y) :=
    fun x y ↦ by
      refine Prod.ext (Semigroup.LeftZeroSemigroup.ext (Subtype.ext ?_)) (Subtype.ext ?_)
      · change S.theta x y * S.theta x y = S.theta (x * x) (y * y)
        calc S.theta x y * S.theta x y = S.theta x y * y := hS.mul_theta_eq_mul (S.theta x y) x y
          _ = S.theta x (y * y) := (hS.theta_mul_right x y y).symm
          _ = S.theta (x * x) (y * y) := (hS.theta_mul_left x x (y * y)).symm
      · change e₀ * S.theta x y = e₀ * y; exact hS.mul_theta_eq_mul e₀ x y
  exact ⟨L, ⟨⟨e₀, he₀⟩⟩, sL, G, instG, isInvolutive_leftZeroDecompSol hS,
    groupSlice_isElemAbTwo hS x₀,
    ⟨{ toMulEquiv := ⟨⟨φ, ψ, hleft, hright⟩, hmul⟩, map_theta := hθ }⟩⟩

end LeftGroupDecomposition
end PESolution.IsInvolutive
end Remark31

/-! ### 3. The Retract Congruence, $\mathrm{Ret}(s)$, and Irretractable Solutions -/

section RetractTheory
variable {X : Type*} [Semigroup X]

/-- A PE solution $S$ on $X$ is irretractable if the assignment $x \mapsto \theta_x$ is injective
(so that $s = \mathrm{Ret}(s)$ up to canonical identification). -/
def PESolution.IsIrretractable (S : PESolution X) : Prop := Function.Injective S.theta
lemma PESolution.isIrretractable_def (S : PESolution X) :
    S.IsIrretractable = Function.Injective S.theta := rfl
@[simp, grind =] lemma PESolution.isIrretractable_iff (S : PESolution X) :
    S.IsIrretractable ↔ Function.Injective S.theta := Iff.rfl

private lemma isIrretractable_mp {A B : Type*} [Semigroup A] [Semigroup B]
    {SA : PESolution A} {SB : PESolution B} (f : SA.Equiv SB) (hA : SA.IsIrretractable) :
    SB.IsIrretractable := fun u₁ u₂ hu ↦ f.toMulEquiv.symm.injective <| hA <| funext fun a ↦ by
  apply f.toMulEquiv.injective; have h := congr_fun hu (f a)
  rwa [← f.apply_symm_apply u₁, ← f.apply_symm_apply u₂,
    ← f.apply_theta (f.symm u₁) a, ← f.apply_theta (f.symm u₂) a] at h

/-- Isomorphic PE solutions preserve `PESolution.IsIrretractable`. -/
theorem PESolution.Equiv.isIrretractable_iff {Y : Type*} [Semigroup Y]
    {S : PESolution X} {T : PESolution Y} (e : S.Equiv T) :
    S.IsIrretractable ↔ T.IsIrretractable :=
  ⟨isIrretractable_mp e, isIrretractable_mp e.symm⟩

/-- Invariance of `PESolution.IsIrretractable` across `PESolution.Isomorphic`. -/
theorem PESolution.Isomorphic.isIrretractable_iff {Y : Type*} [Semigroup Y]
    {S : PESolution X} {T : PESolution Y} (h : S.Isomorphic T) :
    S.IsIrretractable ↔ T.IsIrretractable := let ⟨e⟩ := h; e.isIrretractable_iff

namespace PESolution.IsInvolutive

/-- The retract congruence $x \sim y \iff \theta_x = \theta_y$ on the semigroup $X$ for an
involutive PE solution $S$. -/
def retractCon {S : PESolution X} (hS : S.IsInvolutive) : Con X where
  r x y := S.theta x = S.theta y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' {w x y z} h₁ _ := funext fun t ↦ by rw [hS.theta_mul_left w y t, hS.theta_mul_left x z t, h₁]

lemma retractCon_def {S : PESolution X} (hS : S.IsInvolutive) (x y : X) :
    retractCon hS x y = (S.theta x = S.theta y) := rfl

@[simp, grind =] lemma retractCon_iff {S : PESolution X} (hS : S.IsInvolutive) (x y : X) :
    retractCon hS x y ↔ S.theta x = S.theta y := Iff.rfl

@[grind =] lemma retractCon_coe_eq_iff {S : PESolution X} (hS : S.IsInvolutive) (x y : X) :
    (x : (retractCon hS).Quotient) = (y : (retractCon hS).Quotient) ↔ S.theta x = S.theta y :=
  (retractCon hS).eq

/-- The retract quotient $X / {\sim}$ is a left-zero semigroup. -/
theorem isLeftZeroSemigroup_retractCon {S : PESolution X} (hS : S.IsInvolutive) :
    Semigroup.IsLeftZeroSemigroup (retractCon hS).Quotient := fun q₁ q₂ ↦
  Quotient.inductionOn₂' q₁ q₂ fun x y ↦ by
    change ((x * y : X) : (retractCon hS).Quotient) = (x : (retractCon hS).Quotient)
    rw [retractCon_coe_eq_iff]; exact funext (hS.theta_mul_left x y)

lemma retract_theta_wellDefined {S : PESolution X} (hS : S.IsInvolutive)
    {x₁ x₂ y₁ y₂ : X} (hx : retractCon hS x₁ x₂) (hy : retractCon hS y₁ y₂) :
    (S.theta x₁ y₁ : (retractCon hS).Quotient) = (S.theta x₂ y₂ : (retractCon hS).Quotient) := by
  rw [retractCon_coe_eq_iff]
  calc
    S.theta (S.theta x₁ y₁) = S.theta x₁ ∘ S.theta y₁ := (hS.theta_comp_eq_theta_theta x₁ y₁).symm
    _ = S.theta x₂ ∘ S.theta y₂ := by rw [hx, hy]
    _ = S.theta (S.theta x₂ y₂) := hS.theta_comp_eq_theta_theta x₂ y₂

/-- The retract $\mathrm{Ret}(s)$ on the quotient semigroup $\overline{X} = X / {\sim}$, defined
by $\overline{\theta}_{\overline{x}}(\overline{y}) = \overline{\theta_x(y)}$. -/
def retractSol {S : PESolution X} (hS : S.IsInvolutive) :
    PESolution (retractCon hS).Quotient where
  theta q₁ q₂ := Con.liftOn₂ q₁ q₂ (fun x y ↦ (S.theta x y : (retractCon hS).Quotient))
    fun _ _ _ _ hx hy ↦ retract_theta_wellDefined hS hx hy
  mul_theta q₁ q₂ q₃ := Quotient.inductionOn₃' q₁ q₂ q₃ fun x y z ↦ by
    change ((S.theta x y * S.theta (x * y) z : X) : (retractCon hS).Quotient) =
      (S.theta x (y * z) : (retractCon hS).Quotient)
    rw [S.mul_theta]
  theta_theta q₁ q₂ q₃ := Quotient.inductionOn₃' q₁ q₂ q₃ fun x y z ↦ by
    change (S.theta (S.theta x y) (S.theta (x * y) z) : (retractCon hS).Quotient) =
      (S.theta y z : (retractCon hS).Quotient)
    rw [S.theta_theta]

@[simp, grind =] lemma retractSol_theta_coe {S : PESolution X} (hS : S.IsInvolutive) (x y : X) :
    (retractSol hS).theta (x : (retractCon hS).Quotient) (y : (retractCon hS).Quotient) =
      (S.theta x y : (retractCon hS).Quotient) := rfl

/-- The retract $\mathrm{Ret}(s)$ of an involutive PE solution is involutive. -/
theorem isInvolutive_retractSol {S : PESolution X} (hS : S.IsInvolutive) :
    (retractSol hS).IsInvolutive :=
  (PESolution.isInvolutive_iff_eqns _).mpr fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun x y ↦
    ⟨by change ((x * y * S.theta x y : X) : (retractCon hS).Quotient) =
          (x : (retractCon hS).Quotient); rw [hS.mul_theta_eq x y],
     by change (S.theta (x * y) (S.theta x y) : (retractCon hS).Quotient) =
          (y : (retractCon hS).Quotient); rw [hS.theta_mul_theta x y]⟩

/-- `S` is irretractable if and only if its retract congruence `retractCon hS` is equality (`⊥`). -/
theorem isIrretractable_iff_retractCon_eq_bot {S : PESolution X} (hS : S.IsInvolutive) :
    S.IsIrretractable ↔ retractCon hS = ⊥ := by
  rw [PESolution.isIrretractable_iff, Con.ext_iff]
  exact ⟨fun h x y ↦ ⟨fun hxy ↦ h hxy, fun hxy ↦ hxy ▸ rfl⟩, fun h x y hxy ↦ (h x y).mp hxy⟩

/-- For an involutive PE solution `S`, `S` is irretractable if and only if the quotient projection
`X → (retractCon hS).Quotient` induces an isomorphism `S.Equiv (retractSol hS)`. -/
theorem isIrretractable_iff_isomorphic_retractSol {S : PESolution X} (hS : S.IsInvolutive) :
    S.IsIrretractable ↔
      ∃ e : S.Equiv (retractSol hS), ∀ x : X, e x = (x : (retractCon hS).Quotient) := by
  constructor
  · intro hirr
    refine ⟨{ toMulEquiv :=
                { toFun := fun x ↦ (x : (retractCon hS).Quotient)
                  invFun := fun q ↦ Con.liftOn q id fun x y hxy ↦ hirr hxy
                  left_inv := fun _ ↦ rfl
                  right_inv := fun q ↦ q.inductionOn fun _ ↦ rfl
                  map_mul' := fun _ _ ↦ rfl }
              map_theta := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩
  · rintro ⟨e, he⟩ x y hxy
    apply e.toMulEquiv.injective
    rw [e.coe_toMulEquiv, e.coe_toMulEquiv, he x, he y, retractCon_coe_eq_iff]; exact hxy

/-- The retract $\mathrm{Ret}(s)$ of any involutive PE solution is always irretractable. -/
theorem isIrretractable_retractSol {S : PESolution X} (hS : S.IsInvolutive) :
    (retractSol hS).IsIrretractable := by
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy ↦ ?_) hq
  change (x : (retractCon hS).Quotient) = (y : (retractCon hS).Quotient)
  rw [retractCon_coe_eq_iff]; funext z
  have hx := congr_fun hxy (x : (retractCon hS).Quotient)
  change (S.theta x x : (retractCon hS).Quotient) = (S.theta y x : (retractCon hS).Quotient) at hx
  rw [retractCon_coe_eq_iff] at hx
  calc S.theta x z = S.theta x (S.theta x (S.theta x z)) := (hS.theta_involutive x _).symm
    _ = S.theta (S.theta x x) (S.theta x z) := hS.theta_theta_eq x x (S.theta x z)
    _ = S.theta (S.theta y x) (S.theta x z) := by rw [hx]
    _ = S.theta y (S.theta x (S.theta x z)) := (hS.theta_theta_eq y x (S.theta x z)).symm
    _ = S.theta y z := by rw [hS.theta_involutive x z]

end PESolution.IsInvolutive
end RetractTheory

/-! ### 4. Classification of Irretractable Involutive PE Solutions (Proposition 3.2) -/

section IrretractableClassification
universe u

/-- The canonical irretractable involutive PE solution $t_A(x, y) = (x, x + y)$ on the left-zero
semigroup associated with an additive elementary abelian $2$-group $A$. -/
def elemAbTwoSol (A : Type*) [AddCommGroup A] (hA : IsAddElementaryAbelianTwoGroup A) :
    PESolution (Semigroup.LeftZeroSemigroup A) where
  theta x y := ⟨x.val + y.val⟩
  mul_theta _ _ _ := rfl
  theta_theta x y z := Semigroup.LeftZeroSemigroup.ext <| by
    change (x.val + y.val) + (x.val + z.val) = y.val + z.val
    rw [add_assoc, add_left_comm y.val x.val z.val, ← add_assoc x.val x.val, hA x.val, zero_add]

lemma elemAbTwoSol_def (A : Type*) [AddCommGroup A] (hA : IsAddElementaryAbelianTwoGroup A) :
    elemAbTwoSol A hA =
      { theta := fun x y ↦ ⟨x.val + y.val⟩, mul_theta := fun _ _ _ ↦ rfl
        theta_theta := (elemAbTwoSol A hA).theta_theta } := rfl

@[simp, grind =] lemma elemAbTwoSol_theta (A : Type*) [AddCommGroup A]
    (hA : IsAddElementaryAbelianTwoGroup A) (x y : Semigroup.LeftZeroSemigroup A) :
    (elemAbTwoSol A hA).theta x y = ⟨x.val + y.val⟩ := rfl

/-- For every additive elementary abelian $2$-group $A$, `elemAbTwoSol A hA` is involutive. -/
theorem isInvolutive_elemAbTwoSol (A : Type*) [AddCommGroup A]
    (hA : IsAddElementaryAbelianTwoGroup A) : (elemAbTwoSol A hA).IsInvolutive :=
  (PESolution.isInvolutive_iff_eqns _).mpr fun x y ↦ ⟨rfl, Semigroup.LeftZeroSemigroup.ext <| by
    change x.val + (x.val + y.val) = y.val; rw [← add_assoc, hA x.val, zero_add]⟩

/-- For every additive elementary abelian $2$-group $A$, `elemAbTwoSol A hA` is irretractable. -/
theorem isIrretractable_elemAbTwoSol (A : Type*) [AddCommGroup A]
    (hA : IsAddElementaryAbelianTwoGroup A) : (elemAbTwoSol A hA).IsIrretractable := fun x y hxy ↦
  Semigroup.LeftZeroSemigroup.ext <| by
    have h0 := congr_arg (fun p : Semigroup.LeftZeroSemigroup A ↦ p.val) (congr_fun hxy ⟨0⟩)
    change x.val + 0 = y.val + 0 at h0; simpa using h0

/-- Proposition 3.2 (converse): if $S$ is an irretractable involutive PE solution on a nonempty
semigroup $X$, then $X$ admits an additive elementary abelian $2$-group structure $(X, +)$ such
that $xy = x$ and $\theta_x(y) = x + y$ for all $x, y \in X$. -/
theorem PESolution.IsIrretractable.exists_addCommGroup {X : Type*} [Semigroup X] [Nonempty X]
    {S : PESolution X} (hinv : S.IsInvolutive) (hirr : S.IsIrretractable) :
    ∃ (inst : AddCommGroup X), @IsAddElementaryAbelianTwoGroup X inst ∧
      (∀ x y : X, x * y = x) ∧ ∀ x y : X, S.theta x y = @HAdd.hAdd X X X instHAdd x y := by
  have hmul : ∀ x y : X, x * y = x := fun x y ↦ hirr <| funext (hinv.theta_mul_left x y)
  obtain ⟨x₀⟩ := ‹Nonempty X›; let z₀ : X := S.theta x₀ x₀
  have hzero_theta : ∀ y : X, S.theta z₀ y = y := fun y ↦ by
    dsimp [z₀]; rw [← hinv.theta_theta_eq x₀ x₀ y, hinv.theta_involutive x₀ y]
  have hadd_self : ∀ x : X, S.theta x x = z₀ := fun x ↦ hirr <| funext fun y ↦ by
    rw [← hinv.theta_theta_eq x x y, hinv.theta_involutive x y, hzero_theta y]
  have hadd_comm : ∀ x y : X, S.theta x y = S.theta y x := fun x y ↦ hirr <| by
    rw [← hinv.theta_comp_eq_theta_theta x y, ← hinv.theta_comp_eq_theta_theta y x,
      hinv.theta_comm x y]
  let instAddMonoid : AddCommMonoid X :=
    { add := S.theta, zero := z₀, add_assoc := fun x y z ↦ (hinv.theta_theta_eq x y z).symm,
      zero_add := hzero_theta, add_zero := fun x ↦ (hadd_comm x z₀).trans (hzero_theta x),
      add_comm := hadd_comm, nsmul := @nsmulRec X ⟨z₀⟩ ⟨S.theta⟩, nsmul_zero := fun _ ↦ rfl,
      nsmul_succ := fun _ _ ↦ rfl }
  let instSubNeg : SubNegMonoid X :=
    { toAddMonoid := instAddMonoid.toAddMonoid, neg := id,
      zsmul := @zsmulRec X ⟨z₀⟩ ⟨S.theta⟩ ⟨id⟩ (@nsmulRec X ⟨z₀⟩ ⟨S.theta⟩),
      zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl, zsmul_neg' := fun _ _ ↦ rfl }
  exact ⟨{ toSubNegMonoid := instSubNeg, neg_add_cancel := hadd_self, add_comm := hadd_comm },
    hadd_self, hmul, fun _ _ ↦ rfl⟩

/-- Isomorphism formulation of Proposition 3.2 (converse): every irretractable involutive PE
solution on a nonempty semigroup $X$ is isomorphic to `elemAbTwoSol A hA` for an additive
elementary abelian $2$-group $A$. -/
theorem PESolution.IsIrretractable.exists_isomorphic_elemAbTwoSol {X : Type u} [Semigroup X]
    [Nonempty X] {S : PESolution X} (hinv : S.IsInvolutive) (hirr : S.IsIrretractable) :
    ∃ (A : Type u) (_ : AddCommGroup A) (hA : IsAddElementaryAbelianTwoGroup A),
      S.Isomorphic (elemAbTwoSol A hA) := by
  obtain ⟨inst, hA, hmul, hθ⟩ := hirr.exists_addCommGroup hinv; let _ : AddCommGroup X := inst
  exact ⟨X, inst, hA, ⟨{
    toMulEquiv := ⟨⟨fun x ↦ ⟨x⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun x y ↦ Semigroup.LeftZeroSemigroup.ext (hmul x y)⟩
    map_theta := fun x y ↦ Semigroup.LeftZeroSemigroup.ext (hθ x y) }⟩⟩

end IrretractableClassification

/-! ### 5. Extensions $\mathrm{Ext}^\sigma_X(t_A)$ and Involutive Left-Zero Solutions -/

section ExtensionsLemma33
universe u

/-- The extension $\mathrm{Ext}^\sigma_X(t_A)$ of `elemAbTwoSol A hA` by a set $X$ and a map
$\sigma : A \to \mathrm{Sym}(X)$, defined on `Semigroup.LeftZeroSemigroup (X × A)` by
$\theta_{(x, a)}(y, b) = (\sigma_{a + b}(\sigma_b^{-1}(y)), a + b)$. -/
def extSol (A : Type*) [AddCommGroup A] (hA : IsAddElementaryAbelianTwoGroup A)
    (X : Type*) (σ : A → Equiv.Perm X) :
    PESolution (Semigroup.LeftZeroSemigroup (X × A)) where
  theta p q := ⟨((σ (p.val.2 + q.val.2)) ((σ q.val.2).symm q.val.1), p.val.2 + q.val.2)⟩
  mul_theta _ _ _ := rfl
  theta_theta := fun ⟨⟨x, a⟩⟩ ⟨⟨y, b⟩⟩ ⟨⟨z, c⟩⟩ ↦ Semigroup.LeftZeroSemigroup.ext <| by
    have hsum : a + b + (a + c) = b + c := by
      rw [add_assoc, add_left_comm b a c, ← add_assoc a a (b + c), hA a, zero_add]
    exact Prod.ext (by simp [Semigroup.LeftZeroSemigroup.mul_eq, hsum]) hsum

@[simp, grind =] lemma extSol_theta (A : Type*) [AddCommGroup A]
    (hA : IsAddElementaryAbelianTwoGroup A) (X : Type*) (σ : A → Equiv.Perm X)
    (p q : Semigroup.LeftZeroSemigroup (X × A)) :
    (extSol A hA X σ).theta p q =
      ⟨((σ (p.val.2 + q.val.2)) ((σ q.val.2).symm q.val.1), p.val.2 + q.val.2)⟩ := rfl

/-- Every extension `extSol A hA X σ` is an involutive PE solution. -/
theorem isInvolutive_extSol (A : Type*) [AddCommGroup A] (hA : IsAddElementaryAbelianTwoGroup A)
    (X : Type*) (σ : A → Equiv.Perm X) : (extSol A hA X σ).IsInvolutive :=
  (PESolution.isInvolutive_iff_eqns _).mpr fun ⟨⟨x, a⟩⟩ ⟨⟨y, b⟩⟩ ↦ ⟨rfl,
    Semigroup.LeftZeroSemigroup.ext <| by
      have haab : a + (a + b) = b := by rw [← add_assoc, hA a, zero_add]
      exact Prod.ext (by simp only [Semigroup.LeftZeroSemigroup.mul_eq, extSol_theta,
        Equiv.symm_apply_apply]; rw [haab, Equiv.apply_symm_apply]) haab⟩

/-- Every extension `extSol A hA X σ` is isomorphic to the untwisted extension
`extSol A hA X (fun _ ↦ 1)` via $(x, a) \mapsto (\sigma_a^{-1}(x), a)$. -/
def extSolEquivTrivial (A : Type*) [AddCommGroup A] (hA : IsAddElementaryAbelianTwoGroup A)
    (X : Type*) (σ : A → Equiv.Perm X) :
    (extSol A hA X σ).Equiv (extSol A hA X (fun _ ↦ 1)) where
  toMulEquiv :=
    { toFun := fun p ↦ ⟨((σ p.val.2).symm p.val.1, p.val.2)⟩
      invFun := fun p ↦ ⟨((σ p.val.2) p.val.1, p.val.2)⟩
      left_inv := fun ⟨⟨_, _⟩⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩⟩ ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_theta := fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ ↦
    Semigroup.LeftZeroSemigroup.ext <| Prod.ext (by simp) (by simp)

/-- Isomorphism invariance `extSol A hA X σ ≃ extSol A hA X (fun _ ↦ 1)`. -/
theorem extSol_isomorphic_trivial (A : Type*) [AddCommGroup A]
    (hA : IsAddElementaryAbelianTwoGroup A) (X : Type*) (σ : A → Equiv.Perm X) :
    (extSol A hA X σ).Isomorphic (extSol A hA X (fun _ ↦ 1)) := ⟨extSolEquivTrivial A hA X σ⟩

/-- Every extension `extSol A hA X σ` has retract isomorphic to `elemAbTwoSol A hA` when `X` is
nonempty. -/
theorem retractSol_extSol_isomorphic (A : Type*) [AddCommGroup A]
    (hA : IsAddElementaryAbelianTwoGroup A) (X : Type*) [Nonempty X] (σ : A → Equiv.Perm X) :
    (PESolution.IsInvolutive.retractSol (isInvolutive_extSol A hA X σ)).Isomorphic
      (elemAbTwoSol A hA) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hrel : ∀ p q : Semigroup.LeftZeroSemigroup (X × A),
      (extSol A hA X σ).theta p = (extSol A hA X σ).theta q ↔ p.val.2 = q.val.2 := by
    intro ⟨⟨x, a⟩⟩ ⟨⟨y, b⟩⟩
    refine ⟨fun h ↦ ?_, fun hab ↦ funext fun ⟨⟨z, c⟩⟩ ↦ ?_⟩
    · simpa [extSol_theta] using congr_arg (fun z : Semigroup.LeftZeroSemigroup (X × A) ↦ z.val.2)
        (congr_fun h ⟨(x₀, 0)⟩)
    · dsimp only [extSol_theta] at hab ⊢; rw [hab]
  refine ⟨{ toMulEquiv :=
              { toFun := fun q ↦ Con.liftOn q (fun p ↦ ⟨p.val.2⟩) fun p₁ p₂ hp ↦
                  Semigroup.LeftZeroSemigroup.ext ((hrel p₁ p₂).mp hp)
                invFun := fun a ↦ ((⟨(x₀, a.val)⟩ : Semigroup.LeftZeroSemigroup (X × A)) : _)
                left_inv := fun q ↦ q.inductionOn fun p ↦ by
                  change (((⟨(x₀, p.val.2)⟩ : Semigroup.LeftZeroSemigroup (X × A)) :
                    (PESolution.IsInvolutive.retractCon (isInvolutive_extSol A hA X σ)).Quotient))
                    = (p : _)
                  rw [PESolution.IsInvolutive.retractCon_coe_eq_iff, hrel]
                right_inv := fun _ ↦ rfl
                map_mul' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl }
            map_theta := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl }⟩

/-- Lemma 3.3 (converse): every involutive PE solution on a nonempty left-zero semigroup $L$ is
isomorphic to `extSol A hA X σ` for some additive elementary abelian $2$-group $A$, nonempty set
$X$, and map $\sigma : A \to \mathrm{Sym}(X)$ (in fact with $\sigma(a) = 1$). -/
theorem PESolution.IsInvolutive.exists_isomorphic_extSol {L : Type u} [Semigroup L] [Nonempty L]
    (hLZ : Semigroup.IsLeftZeroSemigroup L) {S : PESolution L} (hS : S.IsInvolutive) :
    ∃ (A : Type u) (_ : AddCommGroup A) (hA : IsAddElementaryAbelianTwoGroup A)
      (X : Type u) (_ : Nonempty X) (σ : A → Equiv.Perm X),
      S.Isomorphic (extSol A hA X σ) := by
  let _ : Nonempty (hS.retractCon).Quotient := ⟨((‹Nonempty L›.some : L) : _)⟩
  let hex := hS.isIrretractable_retractSol.exists_addCommGroup hS.isInvolutive_retractSol
  let instA := hex.choose; have hspec := hex.choose_spec
  let hA := hspec.1; let hθA := hspec.2.2
  let A : Type u := (hS.retractCon).Quotient; let _ : AddCommGroup A := instA
  let mk : L → A := fun l ↦ (l : A); let r : A → L := Quotient.out
  have hmk_r : ∀ a : A, mk (r a) = a := Quotient.out_eq
  let l₀ : L := r 0; let X : Type u := {x : L // S.theta x = S.theta l₀}
  let w : A → L := fun a ↦ S.theta l₀ (r a)
  have hS_theta_w : ∀ a : A, S.theta (w a) = S.theta l₀ ∘ S.theta (r a) :=
    fun a ↦ (hS.theta_comp_eq_theta_theta l₀ (r a)).symm
  have hΦ_fiber : ∀ (x : X) (a : A), S.theta (S.theta (w a) x.1) = S.theta (r a) := by
    intro ⟨x, hx⟩ a
    rw [← hS.theta_comp_eq_theta_theta (w a) x, hS_theta_w a, hx, Function.comp_assoc,
      hS.theta_comm (r a) l₀, ← Function.comp_assoc,
      show S.theta l₀ ∘ S.theta l₀ = id from funext (hS.theta_involutive l₀), Function.id_comp]
  have hmk_Φ : ∀ (x : X) (a : A), mk (S.theta (w a) x.1) = a := fun x a ↦
    ((hS.retractCon_coe_eq_iff _ _).mpr (hΦ_fiber x a)).trans (hmk_r a)
  have hΨ_mem : ∀ z : L, S.theta (S.theta (w (mk z)) z) = S.theta l₀ := fun z ↦ by
    have hzr : S.theta z = S.theta (r (mk z)) :=
      (hS.retractCon_coe_eq_iff z (r (mk z))).mp (hmk_r (mk z)).symm
    rw [← hS.theta_comp_eq_theta_theta (w (mk z)) z, hS_theta_w (mk z), hzr, Function.comp_assoc,
      show S.theta (r (mk z)) ∘ S.theta (r (mk z)) = id from funext (hS.theta_involutive _),
      Function.comp_id]
  let φ : L → Semigroup.LeftZeroSemigroup (X × A) :=
    fun z ↦ ⟨(⟨S.theta (w (mk z)) z, hΨ_mem z⟩, mk z)⟩
  let ψ : Semigroup.LeftZeroSemigroup (X × A) → L := fun p ↦ S.theta (w p.val.2) p.val.1.1
  have hleft : Function.LeftInverse ψ φ := fun z ↦ hS.theta_involutive (w (mk z)) z
  have hright : Function.RightInverse ψ φ := fun ⟨⟨x, a⟩⟩ ↦ Semigroup.LeftZeroSemigroup.ext <| by
    have hmk : mk (S.theta (w a) x.1) = a := hmk_Φ x a
    refine Prod.ext (Subtype.ext ?_) hmk
    change S.theta (w (mk (S.theta (w a) x.1))) (S.theta (w a) x.1) = x.1
    rw [hmk, hS.theta_involutive (w a) x.1]
  have hmk_theta : ∀ u v : L, mk (S.theta u v) = mk u + mk v := fun u v ↦ hθA (mk u) (mk v)
  have hθ_map : ∀ u v : L, φ (S.theta u v) = (extSol A hA X (fun _ ↦ 1)).theta (φ u) (φ v) :=
    fun u v ↦ Semigroup.LeftZeroSemigroup.ext <| Prod.ext (Subtype.ext <| by
      change S.theta (w (mk (S.theta u v))) (S.theta u v) = S.theta (w (mk v)) v
      have h₁ : S.theta u = S.theta (r (mk u)) :=
        (hS.retractCon_coe_eq_iff u (r (mk u))).mp (hmk_r (mk u)).symm
      have h₂ : S.theta (r (mk u + mk v)) = S.theta (r (mk u)) ∘ S.theta (r (mk v)) := by
        rw [← hmk_theta u v]
        calc S.theta (r (mk (S.theta u v))) = S.theta (S.theta u v) :=
              (hS.retractCon_coe_eq_iff (r (mk (S.theta u v))) (S.theta u v)).mp (hmk_r _)
          _ = S.theta u ∘ S.theta v := (hS.theta_comp_eq_theta_theta u v).symm
          _ = S.theta (r (mk u)) ∘ S.theta (r (mk v)) := by
              rw [h₁, (hS.retractCon_coe_eq_iff v (r (mk v))).mp (hmk_r (mk v)).symm]
      rw [hmk_theta u v]
      calc S.theta (w (mk u + mk v)) (S.theta u v)
          = S.theta l₀ (S.theta (r (mk u + mk v)) (S.theta u v)) :=
              (hS.theta_theta_eq l₀ (r (mk u + mk v)) (S.theta u v)).symm
        _ = S.theta l₀ (S.theta (r (mk u)) (S.theta (r (mk v)) (S.theta (r (mk u)) v))) := by
              rw [h₂, Function.comp_apply, h₁]
        _ = S.theta l₀ (S.theta (r (mk u)) (S.theta (r (mk u)) (S.theta (r (mk v)) v))) := by
              rw [← Function.comp_apply (f := S.theta (r (mk v))) (g := S.theta (r (mk u))),
                hS.theta_comm (r (mk v)) (r (mk u)), Function.comp_apply]
        _ = S.theta l₀ (S.theta (r (mk v)) v) := by
              rw [hS.theta_involutive (r (mk u)) (S.theta (r (mk v)) v)]
        _ = S.theta (w (mk v)) v := hS.theta_theta_eq l₀ (r (mk v)) v) (hmk_theta u v)
  exact ⟨A, instA, hA, X, ⟨⟨l₀, rfl⟩⟩, fun _ ↦ 1,
    ⟨{ toMulEquiv := ⟨⟨φ, ψ, hleft, hright⟩, fun u v ↦ by rw [hLZ u v]; rfl⟩,
       map_theta := hθ_map }⟩⟩

end ExtensionsLemma33

/-! ### 6. Structure Theorem, Isomorphism Classification, and Enumeration (Thm 3.4, Cor 5.7) -/

section Theorem34AndEnumeration
universe u

private def prodCongrEquiv {X₁ X₂ Y₁ Y₂ : Type*} [Semigroup X₁] [Semigroup X₂]
    [Semigroup Y₁] [Semigroup Y₂] {S₁ : PESolution X₁} {S₂ : PESolution X₂}
    {T₁ : PESolution Y₁} {T₂ : PESolution Y₂} (e₁ : S₁.Equiv S₂) (e₂ : T₁.Equiv T₂) :
    (S₁.prod T₁).Equiv (S₂.prod T₂) where
  toMulEquiv :=
    { toEquiv := e₁.toMulEquiv.toEquiv.prodCongr e₂.toMulEquiv.toEquiv
      map_mul' := fun p q ↦ Prod.ext (e₁.apply_mul p.1 q.1) (e₂.apply_mul p.2 q.2) }
  map_theta p q := Prod.ext (e₁.apply_theta p.1 q.1) (e₂.apply_theta p.2 q.2)

private lemma retractSol_prod_kac_iso_left {L G : Type*} [Semigroup L]
    {sL : PESolution L} (hsL : sL.IsInvolutive)
    [Group G] (hG : Group.IsElementaryAbelianPGroup 2 G) :
    (PESolution.IsInvolutive.retractSol
        (hsL.prod ((isInvolutive_kacTakesakiSol_iff G).mpr hG))).Isomorphic
      (PESolution.IsInvolutive.retractSol hsL) := by
  let hprod := hsL.prod ((isInvolutive_kacTakesakiSol_iff G).mpr hG)
  have hrel : ∀ p q : L × G,
      (sL.prod (kacTakesakiSol G)).theta p = (sL.prod (kacTakesakiSol G)).theta q ↔
        sL.theta p.1 = sL.theta q.1 := fun ⟨_, _⟩ ⟨_, _⟩ ↦
    ⟨fun h ↦ funext fun l ↦ congr_arg Prod.fst (congr_fun h (l, 1)),
     fun h ↦ funext fun ⟨l, _⟩ ↦ Prod.ext (congr_fun h l) rfl⟩
  refine ⟨{ toMulEquiv :=
              { toFun := fun q ↦ Con.liftOn q (fun p ↦ (p.1 : (hsL.retractCon).Quotient))
                  fun _ _ hp ↦ (hsL.retractCon_coe_eq_iff _ _).mpr ((hrel _ _).mp hp)
                invFun := fun q ↦
                  Con.liftOn q (fun l ↦ ((l, (1 : G)) : (hprod.retractCon).Quotient))
                    fun _ _ hl ↦ (hprod.retractCon_coe_eq_iff _ _).mpr ((hrel _ _).mpr hl)
                left_inv := fun q ↦ q.inductionOn fun p ↦ by
                  change ((p.1, (1 : G)) : (hprod.retractCon).Quotient) = (p : _)
                  rw [hprod.retractCon_coe_eq_iff, hrel]
                right_inv := fun q ↦ q.inductionOn fun _ ↦ rfl
                map_mul' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl }
            map_theta := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl }⟩

private lemma retractSol_iso_of_iso {X Y : Type*} [Semigroup X] [Semigroup Y]
    {S : PESolution X} {T : PESolution Y} (hS : S.IsInvolutive) (hT : T.IsInvolutive)
    (e : S.Equiv T) : (hS.retractSol).Isomorphic (hT.retractSol) := by
  have hrel : ∀ x₁ x₂ : X, S.theta x₁ = S.theta x₂ ↔ T.theta (e x₁) = T.theta (e x₂) :=
    fun x₁ x₂ ↦ ⟨fun h ↦ funext fun y ↦ by
      have h' := congr_arg e (congr_fun h (e.symm y))
      simpa [e.apply_theta, e.apply_symm_apply] using h',
    fun h ↦ funext fun x ↦ e.toMulEquiv.injective <| by
      simpa [e.apply_theta] using congr_fun h (e x)⟩
  refine ⟨{ toMulEquiv :=
              { toFun := fun q ↦ Con.liftOn q (fun x ↦ (e x : (hT.retractCon).Quotient))
                  fun _ _ hx ↦ (hT.retractCon_coe_eq_iff _ _).mpr ((hrel _ _).mp hx)
                invFun := fun q ↦ Con.liftOn q (fun y ↦ (e.symm y : (hS.retractCon).Quotient))
                  fun _ _ hy ↦ (hS.retractCon_coe_eq_iff _ _).mpr <| by
                    rw [hrel, e.apply_symm_apply, e.apply_symm_apply]; exact hy
                left_inv := fun q ↦ q.inductionOn fun x ↦ by
                  change (e.symm (e x) : (hS.retractCon).Quotient) = (x : _)
                  rw [e.symm_apply_apply]
                right_inv := fun q ↦ q.inductionOn fun y ↦ by
                  change (e (e.symm y) : (hT.retractCon).Quotient) = (y : _)
                  rw [e.apply_symm_apply]
                map_mul' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun x₁ x₂ ↦ by
                  change ((e (x₁ * x₂) : Y) : (hT.retractCon).Quotient) = ((e x₁ * e x₂ : Y) : _)
                  rw [e.apply_mul] }
            map_theta := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun x₁ x₂ ↦ by
              change ((e (S.theta x₁ x₂) : Y) : (hT.retractCon).Quotient) =
                ((T.theta (e x₁) (e x₂) : Y) : _)
              rw [e.apply_theta] }⟩

/-- Structure theorem: every involutive PE solution $S$ on a nonempty semigroup $M$ is isomorphic
to $\mathrm{Ext}^\sigma_X(t_A) \times s_G$ for two elementary abelian $2$-groups $A$ (additive) and
$G$ (multiplicative), a nonempty set $X$, and $\sigma : A \to \mathrm{Sym}(X)$, and its retract
$\mathrm{Ret}(S)$ is isomorphic to $t_A$. -/
theorem PESolution.IsInvolutive.exists_isomorphic_extSol_prod {M : Type u} [Semigroup M]
    [Nonempty M] {S : PESolution M} (hS : S.IsInvolutive) :
    ∃ (A : Type u) (_ : AddCommGroup A) (hA : IsAddElementaryAbelianTwoGroup A)
      (G : Type u) (_ : Group G) (_ : Group.IsElementaryAbelianPGroup 2 G)
      (X : Type u) (_ : Nonempty X) (σ : A → Equiv.Perm X),
      S.Isomorphic ((extSol A hA X σ).prod (kacTakesakiSol G)) ∧
        hS.retractSol.Isomorphic (elemAbTwoSol A hA) := by
  obtain ⟨L, hLne, sL, G, instG, hsL, hG, ⟨eLG⟩⟩ := hS.isomorphic_prod_kacTakesakiSol
  let _ : Nonempty L := hLne; let _ : Group G := instG
  obtain ⟨A, instA, hA, X, hX, σ, ⟨eXA⟩⟩ := hsL.exists_isomorphic_extSol (fun _ _ ↦ rfl)
  let _ : AddCommGroup A := instA; let _ : Nonempty X := hX
  let eProd : S.Equiv ((extSol A hA X σ).prod (kacTakesakiSol G)) :=
    eLG.trans (prodCongrEquiv eXA (PESolution.Equiv.refl (kacTakesakiSol G)))
  have hret₁ := retractSol_iso_of_iso hS
    ((isInvolutive_extSol A hA X σ).prod ((isInvolutive_kacTakesakiSol_iff G).mpr hG)) eProd
  have hret₂ := retractSol_prod_kac_iso_left (isInvolutive_extSol A hA X σ) hG
  exact ⟨A, instA, hA, G, instG, hG, X, hX, σ, ⟨eProd⟩,
    (hret₁.trans hret₂).trans (retractSol_extSol_isomorphic A hA X σ)⟩

private lemma extSol_prod_kacTakesakiSol_isomorphic_mp
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {hA₁ : IsAddElementaryAbelianTwoGroup A₁} {hA₂ : IsAddElementaryAbelianTwoGroup A₂}
    {X₁ X₂ : Type*} [Nonempty X₁] [Nonempty X₂]
    {σ₁ : A₁ → Equiv.Perm X₁} {σ₂ : A₂ → Equiv.Perm X₂}
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : ((extSol A₁ hA₁ X₁ σ₁).prod (kacTakesakiSol G₁)).Equiv
      ((extSol A₂ hA₂ X₂ σ₂).prod (kacTakesakiSol G₂))) :
    Nonempty (X₁ ≃ X₂) ∧ Nonempty (A₁ ≃+ A₂) ∧ Nonempty (G₁ ≃* G₂) := by
  let f : ((extSol A₁ hA₁ X₁ (fun _ ↦ 1)).prod (kacTakesakiSol G₁)).Equiv
      ((extSol A₂ hA₂ X₂ (fun _ ↦ 1)).prod (kacTakesakiSol G₂)) :=
    (prodCongrEquiv (extSolEquivTrivial A₁ hA₁ X₁ σ₁).symm (PESolution.Equiv.refl _)).trans
      (e.trans (prodCongrEquiv (extSolEquivTrivial A₂ hA₂ X₂ σ₂) (PESolution.Equiv.refl _)))
  obtain ⟨x₁₀⟩ := ‹Nonempty X₁›; obtain ⟨x₂₀⟩ := ‹Nonempty X₂›
  have hfst_eq : ∀ (l : Semigroup.LeftZeroSemigroup (X₁ × A₁)) (g : G₁),
      (f (l, g)).1 = (f (l, (1 : G₁))).1 := fun l g ↦ by
    have hmul := f.apply_mul (l, (1 : G₁)) (l, g)
    have hl : (l, (1 : G₁)) * (l, g) = (l, g) := Prod.ext rfl (one_mul g)
    rw [hl] at hmul; exact (congr_arg Prod.fst hmul).trans rfl
  have hf_fst_mul : ∀ (l : Semigroup.LeftZeroSemigroup (X₁ × A₁)) (g : G₁),
      (f (l, g)).1.val.1 = (f (l, (1 : G₁))).1.val.1 ∧
      (f (l, g)).1.val.2 = (f (l, (1 : G₁))).1.val.2 := fun l g ↦
    ⟨congr_arg (fun z ↦ z.val.1) (hfst_eq l g), congr_arg (fun z ↦ z.val.2) (hfst_eq l g)⟩
  have hG_iso : Nonempty (G₁ ≃* G₂) := by
    let p₀ : Semigroup.LeftZeroSemigroup (X₁ × A₁) := ⟨(x₁₀, 0)⟩
    let q₀ := (f (p₀, (1 : G₁))).1
    have hf_symm_fst_eq : ∀ g₂ : G₂, (f.symm (q₀, g₂)).1 = p₀ := fun g₂ ↦ by
      have hmul := f.symm.apply_mul (f (p₀, (1 : G₁))) (q₀, g₂)
      have hprod : f (p₀, (1 : G₁)) * (q₀, g₂) = (q₀, (f (p₀, (1 : G₁))).2 * g₂) := rfl
      have hmul1 : (f.symm (f (p₀, (1 : G₁)) * (q₀, g₂))).1 = p₀ := by
        rw [hmul, Prod.fst_mul, f.symm_apply_apply]; rfl
      have hinv1 : (f (p₀, (1 : G₁))).2 = 1 := by
        have hid := f.apply_mul (p₀, (1 : G₁)) (p₀, (1 : G₁))
        have hid' : (p₀, (1 : G₁)) * (p₀, (1 : G₁)) = (p₀, (1 : G₁)) := Prod.ext rfl (one_mul 1)
        rw [hid'] at hid
        exact mul_left_cancel ((mul_one _).trans (congr_arg Prod.snd hid)).symm
      rwa [hprod, hinv1, one_mul] at hmul1
    have hmul_g : ∀ g g' : G₁, (f (p₀, g * g')).2 = (f (p₀, g)).2 * (f (p₀, g')).2 := fun g g' ↦ by
      have h := f.apply_mul (p₀, g) (p₀, g'); have h' : (p₀, g) * (p₀, g') = (p₀, g * g') := rfl
      rw [h'] at h; exact congr_arg Prod.snd h
    exact ⟨{ toFun := fun g ↦ (f (p₀, g)).2, invFun := fun g₂ ↦ (f.symm (q₀, g₂)).2
             left_inv := fun g ↦ by
               have h := congr_arg Prod.snd (f.symm_apply_apply (p₀, g))
               have heq : f (p₀, g) = (q₀, (f (p₀, g)).2) := Prod.ext (hfst_eq p₀ g) rfl
               change (f.symm (q₀, (f (p₀, g)).2)).2 = g; rw [← heq]; exact h
             right_inv := fun g₂ ↦ by
               have h := congr_arg Prod.snd (f.apply_symm_apply (q₀, g₂))
               have heq : f.symm (q₀, g₂) = (p₀, (f.symm (q₀, g₂)).2) :=
                 Prod.ext (hf_symm_fst_eq g₂) rfl
               change (f (p₀, (f.symm (q₀, g₂)).2)).2 = g₂; rw [← heq]; exact h
             map_mul' := hmul_g }⟩
  have hθ_rel₁ : ∀ u v : Semigroup.LeftZeroSemigroup (X₁ × A₁) × G₁, u.1.val.2 = v.1.val.2 ↔
      ∀ w, ((extSol A₁ hA₁ X₁ (fun _ ↦ 1)).prod (kacTakesakiSol G₁)).theta u w =
        ((extSol A₁ hA₁ X₁ (fun _ ↦ 1)).prod (kacTakesakiSol G₁)).theta v w :=
    fun ⟨⟨⟨_, _⟩⟩, _⟩ ⟨⟨⟨_, _⟩⟩, _⟩ ↦
      ⟨fun hab ⟨⟨⟨_, _⟩⟩, _⟩ ↦ by dsimp only at hab; simp [extSol_theta, hab],
       fun h ↦ by simpa [extSol_theta] using congr_arg (fun t ↦ t.1.val.2) (h (⟨(x₁₀, 0)⟩, 1))⟩
  have hθ_rel₂ : ∀ u v : Semigroup.LeftZeroSemigroup (X₂ × A₂) × G₂, u.1.val.2 = v.1.val.2 ↔
      ∀ w, ((extSol A₂ hA₂ X₂ (fun _ ↦ 1)).prod (kacTakesakiSol G₂)).theta u w =
        ((extSol A₂ hA₂ X₂ (fun _ ↦ 1)).prod (kacTakesakiSol G₂)).theta v w :=
    fun ⟨⟨⟨_, _⟩⟩, _⟩ ⟨⟨⟨_, _⟩⟩, _⟩ ↦
      ⟨fun hab ⟨⟨⟨_, _⟩⟩, _⟩ ↦ by dsimp only at hab; simp [extSol_theta, hab],
       fun h ↦ by simpa [extSol_theta] using congr_arg (fun t ↦ t.1.val.2) (h (⟨(x₂₀, 0)⟩, 1))⟩
  have hf_A_pres : ∀ u v : Semigroup.LeftZeroSemigroup (X₁ × A₁) × G₁,
      u.1.val.2 = v.1.val.2 ↔ (f u).1.val.2 = (f v).1.val.2 := fun u v ↦ by
    rw [hθ_rel₁, hθ_rel₂]
    refine ⟨fun h w ↦ ?_, fun h w ↦ f.toMulEquiv.injective ?_⟩
    · have hw := congr_arg f (h (f.symm w))
      rw [f.apply_theta, f.apply_theta, f.apply_symm_apply] at hw; exact hw
    · have hw := h (f w); rw [← f.apply_theta, ← f.apply_theta] at hw; exact hw
  let aMap : A₁ → A₂ := fun a ↦ (f (⟨(x₁₀, a)⟩, (1 : G₁))).1.val.2
  let aInv : A₂ → A₁ := fun b ↦ (f.symm (⟨(x₂₀, b)⟩, (1 : G₂))).1.val.2
  have ha_left : Function.LeftInverse aInv aMap := fun a ↦
    (hf_A_pres (f.symm (⟨(x₂₀, aMap a)⟩, (1 : G₂))) (⟨(x₁₀, a)⟩, (1 : G₁))).mpr <| by
      change (f (f.symm (⟨(x₂₀, aMap a)⟩, (1 : G₂)))).1.val.2 = aMap a; rw [f.apply_symm_apply]
  have ha_right : Function.RightInverse aInv aMap := fun b ↦ by
    have hs := (hf_A_pres (f.symm (⟨(x₂₀, b)⟩, (1 : G₂))) (⟨(x₁₀, aInv b)⟩, (1 : G₁))).mp rfl
    change (f (f.symm (⟨(x₂₀, b)⟩, (1 : G₂)))).1.val.2 = aMap (aInv b) at hs
    rw [f.apply_symm_apply] at hs; exact hs.symm
  have ha_add : ∀ a₁ a₂ : A₁, aMap (a₁ + a₂) = aMap a₁ + aMap a₂ := fun a₁ a₂ ↦ by
    simpa [aMap, extSol_theta] using congr_arg (fun z ↦ z.1.val.2)
      (f.apply_theta (⟨(x₁₀, a₁)⟩, (1 : G₁)) (⟨(x₁₀, a₂)⟩, (1 : G₁)))
  have ha0 : aMap 0 = 0 := by
    have h0 := ha_add 0 0; rw [zero_add] at h0; exact add_eq_left.mp h0.symm
  have hX_fiber : ∀ x : X₁, ∀ g : G₁, (f (⟨(x, 0)⟩, g)).1.val.2 = 0 := fun x g ↦ by
    rw [(hf_fst_mul ⟨(x, 0)⟩ g).2,
      (hf_A_pres (⟨(x, 0)⟩, (1 : G₁)) (⟨(x₁₀, 0)⟩, (1 : G₁))).mp rfl]; exact ha0
  have hX_fiber_symm : ∀ y : X₂, ∀ g₂ : G₂, (f.symm (⟨(y, 0)⟩, g₂)).1.val.2 = 0 := fun y g₂ ↦
    (hf_A_pres (f.symm (⟨(y, 0)⟩, g₂)) (⟨(x₁₀, 0)⟩, (1 : G₁))).mpr
      (by rw [f.apply_symm_apply]; exact ha0.symm)
  have hX_iso : Nonempty (X₁ ≃ X₂) := by
    let mapX : X₁ → X₂ := fun x ↦ (f (⟨(x, 0)⟩, (1 : G₁))).1.val.1
    let invX : X₂ → X₁ := fun y ↦ (f.symm (⟨(y, 0)⟩, (1 : G₂))).1.val.1
    refine ⟨{ toFun := mapX, invFun := invX
              left_inv := fun x ↦ by
                let z := f (⟨(x, 0)⟩, (1 : G₁))
                have hz : z = (⟨(mapX x, 0)⟩, z.2) :=
                  Prod.ext (Semigroup.LeftZeroSemigroup.ext (Prod.ext rfl (hX_fiber x 1))) rfl
                have hfx : (f.symm (⟨(mapX x, 0)⟩, z.2)).1.val.1 = x := by
                  have h := congr_arg (fun w ↦ w.1.val.1) (f.symm_apply_apply (⟨(x, 0)⟩, (1 : G₁)))
                  change (f.symm z).1.val.1 = x at h; rw [hz] at h; exact h
                have hmul := f.symm.apply_mul (⟨(mapX x, 0)⟩, (1 : G₂)) (⟨(mapX x, 0)⟩, z.2)
                have hl : ((⟨(mapX x, 0)⟩ : Semigroup.LeftZeroSemigroup (X₂ × A₂)), (1 : G₂)) *
                    (⟨(mapX x, 0)⟩, z.2) = (⟨(mapX x, 0)⟩, z.2) := Prod.ext rfl (one_mul z.2)
                rw [hl] at hmul
                exact (congr_arg (fun w ↦ w.val.1) (congr_arg Prod.fst hmul)).symm.trans hfx
              right_inv := fun y ↦ by
                let z := f.symm (⟨(y, 0)⟩, (1 : G₂))
                have hz : z = (⟨(invX y, 0)⟩, z.2) :=
                  Prod.ext (Semigroup.LeftZeroSemigroup.ext (Prod.ext rfl (hX_fiber_symm y 1))) rfl
                have hfy : (f (⟨(invX y, 0)⟩, z.2)).1.val.1 = y := by
                  have h := congr_arg (fun w ↦ w.1.val.1) (f.apply_symm_apply (⟨(y, 0)⟩, (1 : G₂)))
                  change (f z).1.val.1 = y at h; rw [hz] at h; exact h
                exact (hf_fst_mul ⟨(invX y, 0)⟩ z.2).1.symm.trans hfy }⟩
  exact ⟨hX_iso, ⟨⟨⟨aMap, aInv, ha_left, ha_right⟩, ha_add⟩⟩, hG_iso⟩

private def extSol_prod_kacTakesakiSol_equiv_of_data
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {hA₁ : IsAddElementaryAbelianTwoGroup A₁} {hA₂ : IsAddElementaryAbelianTwoGroup A₂}
    {X₁ X₂ : Type*} {σ₁ : A₁ → Equiv.Perm X₁} {σ₂ : A₂ → Equiv.Perm X₂}
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (eX : X₁ ≃ X₂) (eA : A₁ ≃+ A₂) (eG : G₁ ≃* G₂) :
    ((extSol A₁ hA₁ X₁ σ₁).prod (kacTakesakiSol G₁)).Equiv
      ((extSol A₂ hA₂ X₂ σ₂).prod (kacTakesakiSol G₂)) :=
  let e0 : ((extSol A₁ hA₁ X₁ (fun _ ↦ 1)).prod (kacTakesakiSol G₁)).Equiv
      ((extSol A₂ hA₂ X₂ (fun _ ↦ 1)).prod (kacTakesakiSol G₂)) :=
    { toMulEquiv :=
        { toFun := fun ⟨p, g⟩ ↦ (⟨(eX p.val.1, eA p.val.2)⟩, eG g)
          invFun := fun ⟨q, h⟩ ↦ (⟨(eX.symm q.val.1, eA.symm q.val.2)⟩, eG.symm h)
          left_inv := fun ⟨⟨⟨_, _⟩⟩, _⟩ ↦ by simp
          right_inv := fun ⟨⟨⟨_, _⟩⟩, _⟩ ↦ by simp
          map_mul' := fun ⟨_, g₁⟩ ⟨_, g₂⟩ ↦ Prod.ext rfl (map_mul eG g₁ g₂) }
      map_theta := fun ⟨⟨⟨_, _⟩⟩, _⟩ ⟨⟨⟨_, _⟩⟩, _⟩ ↦ by simp [extSol_theta, map_add] }
  (prodCongrEquiv (extSolEquivTrivial A₁ hA₁ X₁ σ₁) (PESolution.Equiv.refl _)).trans
    (e0.trans (prodCongrEquiv (extSolEquivTrivial A₂ hA₂ X₂ σ₂).symm (PESolution.Equiv.refl _)))

/-- Isomorphism classification for the normal forms of Theorem 3.4: for nonempty $X_1, X_2$,
$\mathrm{Ext}^{\sigma_1}_{X_1}(t_{A_1}) \times s_{G_1}$ is isomorphic to
$\mathrm{Ext}^{\sigma_2}_{X_2}(t_{A_2}) \times s_{G_2}$ if and only if $X_1 \simeq X_2$,
$A_1 \simeq_+ A_2$, and $G_1 \simeq_* G_2$. -/
theorem extSol_prod_kacTakesakiSol_isomorphic_iff
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (hA₁ : IsAddElementaryAbelianTwoGroup A₁) (hA₂ : IsAddElementaryAbelianTwoGroup A₂)
    {X₁ X₂ : Type*} [Nonempty X₁] [Nonempty X₂]
    (σ₁ : A₁ → Equiv.Perm X₁) (σ₂ : A₂ → Equiv.Perm X₂)
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] :
    ((extSol A₁ hA₁ X₁ σ₁).prod (kacTakesakiSol G₁)).Isomorphic
      ((extSol A₂ hA₂ X₂ σ₂).prod (kacTakesakiSol G₂)) ↔
      Nonempty (X₁ ≃ X₂) ∧ Nonempty (A₁ ≃+ A₂) ∧ Nonempty (G₁ ≃* G₂) :=
  ⟨fun ⟨e⟩ ↦ extSol_prod_kacTakesakiSol_isomorphic_mp e,
    fun ⟨⟨eX⟩, ⟨eA⟩, ⟨eG⟩⟩ ↦ ⟨extSol_prod_kacTakesakiSol_equiv_of_data eX eA eG⟩⟩

/-- An involutive PE solution structure on a fixed carrier set `S`, bundling a semigroup structure
on `S`, a PE solution on it, and a proof of involutivity. -/
@[ext]
structure InvolutivePEStructure (S : Type u) where
  /-- The semigroup structure on `S`. -/
  semigroup : Semigroup S
  /-- The pentagon solution on `(S, semigroup)`. -/
  sol : @PESolution S semigroup
  /-- Proof that `sol` is involutive. -/
  isInvolutive : @PESolution.IsInvolutive S semigroup sol

/-- The setoid on `InvolutivePEStructure S` via PE solution isomorphism `PESolution.Isomorphic`. -/
def involutivePESetoid (S : Type u) : Setoid (InvolutivePEStructure S) where
  r a b := @PESolution.Isomorphic S S a.semigroup b.semigroup a.sol b.sol
  iseqv :=
    { refl := fun a ↦ @PESolution.Isomorphic.refl S a.semigroup a.sol
      symm := fun {a b} h ↦ @PESolution.Isomorphic.symm S S a.semigroup b.semigroup a.sol b.sol h
      trans := fun {a b c} h₁ h₂ ↦
        @PESolution.Isomorphic.trans S S S a.semigroup b.semigroup c.semigroup
          a.sol b.sol c.sol h₁ h₂ }

@[simp, grind =] lemma involutivePESetoid_r {S : Type u} (a b : InvolutivePEStructure S) :
    (involutivePESetoid S).r a b ↔
      @PESolution.Isomorphic S S a.semigroup b.semigroup a.sol b.sol := Iff.rfl

/-- A product decomposition of a set `S` as `X × A × G` where `X` is nonempty, `A` is an additive
elementary abelian $2$-group, and `G` is a multiplicative elementary abelian $2$-group. -/
@[ext]
structure InvolutiveDecomposition (S : Type u) where
  /-- The nonempty extension fiber set `X`. -/
  X : Type u
  /-- Proof that `X` is nonempty. -/
  nonemptyX : Nonempty X
  /-- The additive elementary abelian $2$-group `A`. -/
  A : Type u
  /-- Additive commutative group instance on `A`. -/
  addCommGroupA : AddCommGroup A
  /-- Proof that `a + a = 0` for all `a ∈ A`. -/
  isElemAbA : @IsAddElementaryAbelianTwoGroup A addCommGroupA
  /-- The multiplicative elementary abelian $2$-group `G`. -/
  G : Type u
  /-- Group instance on `G`. -/
  groupG : Group G
  /-- Proof that `G` is an elementary abelian $2$-group. -/
  isElemAbG : @Group.IsElementaryAbelianPGroup 2 G groupG
  /-- Bijection identifying `S` with `X × A × G`. -/
  equiv : S ≃ (X × A) × G

/-- Equivalence of product decompositions `InvolutiveDecomposition S`: two decompositions are
equivalent iff their components satisfy `X₁ ≃ X₂`, `A₁ ≃+ A₂`, and `G₁ ≃* G₂`. -/
def involutiveDecompositionSetoid (S : Type u) : Setoid (InvolutiveDecomposition S) where
  r d₁ d₂ := Nonempty (d₁.X ≃ d₂.X) ∧
    Nonempty (@AddEquiv d₁.A d₂.A d₁.addCommGroupA.toAdd d₂.addCommGroupA.toAdd) ∧
    Nonempty (@MulEquiv d₁.G d₂.G d₁.groupG.toMul d₂.groupG.toMul)
  iseqv :=
    { refl := fun d ↦
        ⟨⟨Equiv.refl _⟩, ⟨@AddEquiv.refl d.A d.addCommGroupA.toAdd⟩,
          ⟨@MulEquiv.refl d.G d.groupG.toMul⟩⟩
      symm := fun {d₁ d₂} ⟨⟨eX⟩, ⟨eA⟩, ⟨eG⟩⟩ ↦
        let _ : Add d₁.A := d₁.addCommGroupA.toAdd; let _ : Add d₂.A := d₂.addCommGroupA.toAdd
        let _ : Mul d₁.G := d₁.groupG.toMul; let _ : Mul d₂.G := d₂.groupG.toMul
        ⟨⟨eX.symm⟩, ⟨eA.symm⟩, ⟨eG.symm⟩⟩
      trans := fun {d₁ d₂ d₃} ⟨⟨eX₁⟩, ⟨eA₁⟩, ⟨eG₁⟩⟩ ⟨⟨eX₂⟩, ⟨eA₂⟩, ⟨eG₂⟩⟩ ↦
        let _ : Add d₁.A := d₁.addCommGroupA.toAdd; let _ : Add d₂.A := d₂.addCommGroupA.toAdd
        let _ : Add d₃.A := d₃.addCommGroupA.toAdd; let _ : Mul d₁.G := d₁.groupG.toMul
        let _ : Mul d₂.G := d₂.groupG.toMul; let _ : Mul d₃.G := d₃.groupG.toMul
        ⟨⟨eX₁.trans eX₂⟩, ⟨eA₁.trans eA₂⟩, ⟨eG₁.trans eG₂⟩⟩ }

end Theorem34AndEnumeration
end Papers.arxiv_2312_16958
end

public section
namespace Papers.arxiv_2312_16958
section DecompositionBijection
universe u

private noncomputable def decompModel {S : Type u} (d : InvolutiveDecomposition S) :
    @PESolution (Semigroup.LeftZeroSemigroup (d.X × d.A) × d.G)
      (@Prod.instSemigroup _ _ (Semigroup.LeftZeroSemigroup.instSemigroup _)
        d.groupG.toSemigroup) :=
  let _ : AddCommGroup d.A := d.addCommGroupA; let _ : Group d.G := d.groupG
  (extSol d.A d.isElemAbA d.X (fun _ ↦ 1)).prod (kacTakesakiSol d.G)

private noncomputable def decompToPEStructure {S : Type u} (d : InvolutiveDecomposition S) :
    InvolutivePEStructure S :=
  let _ : AddCommGroup d.A := d.addCommGroupA; let _ : Group d.G := d.groupG
  let eqCar : S ≃ Semigroup.LeftZeroSemigroup (d.X × d.A) × d.G :=
    d.equiv.trans ((Semigroup.LeftZeroSemigroup.equiv (d.X × d.A)).symm.prodCongr (Equiv.refl d.G))
  let instS : Semigroup S := eqCar.semigroup
  let eMul : @MulEquiv S _ instS.toMul _ := eqCar.mulEquiv
  let model := decompModel d
  let solS : @PESolution S instS :=
    { theta := fun x y ↦ eMul.symm (model.theta (eMul x) (eMul y))
      mul_theta := fun x y z ↦ eMul.injective <| by
        simpa [map_mul, eMul.apply_symm_apply] using model.mul_theta (eMul x) (eMul y) (eMul z)
      theta_theta := fun x y z ↦ eMul.injective <| by
        simpa [map_mul, eMul.apply_symm_apply] using model.theta_theta (eMul x) (eMul y) (eMul z) }
  let eSol : @PESolution.Equiv S _ instS _ solS model :=
    { toMulEquiv := eMul, map_theta := fun x y ↦ eMul.apply_symm_apply _ }
  ⟨instS, solS, eSol.isInvolutive_iff.mpr <|
    (isInvolutive_extSol d.A d.isElemAbA d.X (fun _ ↦ 1)).prod
      ((isInvolutive_kacTakesakiSol_iff d.G).mpr d.isElemAbG)⟩

private lemma decompToPEStructure_iso_model {S : Type u} (d : InvolutiveDecomposition S) :
    @PESolution.Isomorphic S _ (decompToPEStructure d).semigroup
      (@Prod.instSemigroup _ _ (Semigroup.LeftZeroSemigroup.instSemigroup _) d.groupG.toSemigroup)
      (decompToPEStructure d).sol (decompModel d) :=
  let _ : AddCommGroup d.A := d.addCommGroupA; let _ : Group d.G := d.groupG
  let eqCar := d.equiv.trans
    ((Semigroup.LeftZeroSemigroup.equiv (d.X × d.A)).symm.prodCongr (Equiv.refl d.G))
  let _ : Semigroup S := eqCar.semigroup
  let eMul : @MulEquiv S _ (eqCar.semigroup).toMul _ := eqCar.mulEquiv
  ⟨{ toMulEquiv := eMul, map_theta := fun _ _ ↦ eMul.apply_symm_apply _ }⟩

private noncomputable def peStructureDecompWitness {S : Type u} [Nonempty S]
    (p : InvolutivePEStructure S) :
    Σ' d : InvolutiveDecomposition S,
      @PESolution.Isomorphic S _ p.semigroup
        (@Prod.instSemigroup _ _ (Semigroup.LeftZeroSemigroup.instSemigroup _) d.groupG.toSemigroup)
        p.sol (decompModel d) :=
  let _ : Semigroup S := p.semigroup
  let hex := p.isInvolutive.exists_isomorphic_extSol_prod
  let A := hex.choose; let instA := hex.choose_spec.choose
  let hA := hex.choose_spec.choose_spec.choose
  let G := hex.choose_spec.choose_spec.choose_spec.choose
  let instG := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hG := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let X := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hX := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let σ := hX.choose_spec.choose; let hspec := hX.choose_spec.choose_spec
  let _ : AddCommGroup A := instA; let _ : Group G := instG
  let e := hspec.1.some.trans
    (prodCongrEquiv (extSolEquivTrivial A hA X σ) (PESolution.Equiv.refl (kacTakesakiSol G)))
  ⟨⟨X, hX.choose, A, instA, hA, G, instG, hG,
      e.toMulEquiv.toEquiv.trans ((Semigroup.LeftZeroSemigroup.equiv (X × A)).prodCongr
        (Equiv.refl G))⟩, ⟨e⟩⟩

private noncomputable def peStructureToDecomp {S : Type u} [Nonempty S]
    (p : InvolutivePEStructure S) : InvolutiveDecomposition S := (peStructureDecompWitness p).1

private lemma peStructureToDecomp_iso_model {S : Type u} [Nonempty S]
    (p : InvolutivePEStructure S) :
    @PESolution.Isomorphic S _ p.semigroup
      (@Prod.instSemigroup _ _ (Semigroup.LeftZeroSemigroup.instSemigroup _)
        (peStructureToDecomp p).groupG.toSemigroup)
      p.sol (decompModel (peStructureToDecomp p)) := (peStructureDecompWitness p).2

private lemma involutivePESetoid_toFun_wd {S : Type u} [Nonempty S]
    {p₁ p₂ : InvolutivePEStructure S} (hp : (involutivePESetoid S).r p₁ p₂) :
    (involutiveDecompositionSetoid S).r (peStructureToDecomp p₁) (peStructureToDecomp p₂) := by
  let d₁ := peStructureToDecomp p₁; let d₂ := peStructureToDecomp p₂
  let _ : AddCommGroup d₁.A := d₁.addCommGroupA; let _ : AddCommGroup d₂.A := d₂.addCommGroupA
  let _ : Group d₁.G := d₁.groupG; let _ : Group d₂.G := d₂.groupG
  let _ : Nonempty d₁.X := d₁.nonemptyX; let _ : Nonempty d₂.X := d₂.nonemptyX
  have h₁ : @PESolution.Isomorphic _ S _ p₂.semigroup (decompModel d₁) p₂.sol :=
    @PESolution.Isomorphic.trans _ S S _ p₁.semigroup p₂.semigroup
      (decompModel d₁) p₁.sol p₂.sol
      (@PESolution.Isomorphic.symm S _ p₁.semigroup _ p₁.sol (decompModel d₁)
        (peStructureToDecomp_iso_model p₁)) hp
  have hiso : @PESolution.Isomorphic _ _
      (@Prod.instSemigroup _ _ (Semigroup.LeftZeroSemigroup.instSemigroup _) d₁.groupG.toSemigroup)
      (@Prod.instSemigroup _ _ (Semigroup.LeftZeroSemigroup.instSemigroup _) d₂.groupG.toSemigroup)
      (decompModel d₁) (decompModel d₂) :=
    @PESolution.Isomorphic.trans _ S _ _ p₂.semigroup _ (decompModel d₁) p₂.sol (decompModel d₂)
      h₁ (peStructureToDecomp_iso_model p₂)
  exact (extSol_prod_kacTakesakiSol_isomorphic_iff d₁.isElemAbA d₂.isElemAbA
    (fun _ ↦ 1) (fun _ ↦ 1)).mp hiso

/-- Theorem 3.4 (bijective correspondence with decompositions): for any nonempty set $S$,
isomorphism classes of involutive PE solutions on $S$ are in canonical bijection with equivalence
classes of product decompositions $S \simeq (X \times A) \times G$ where $X$ is nonempty and
$A, G$ are elementary abelian $2$-groups. -/
noncomputable def involutivePESetoid_equiv_decomposition (S : Type u) [Nonempty S] :
    Quotient (involutivePESetoid S) ≃ Quotient (involutiveDecompositionSetoid S) where
  toFun := Quotient.lift (fun p ↦ ⟦peStructureToDecomp p⟧) fun _ _ hp ↦
    Quotient.sound (involutivePESetoid_toFun_wd hp)
  invFun := Quotient.lift (fun d ↦ ⟦decompToPEStructure d⟧) fun d₁ d₂ hd ↦ Quotient.sound <| by
    let _ : AddCommGroup d₁.A := d₁.addCommGroupA; let _ : AddCommGroup d₂.A := d₂.addCommGroupA
    let _ : Group d₁.G := d₁.groupG; let _ : Group d₂.G := d₂.groupG
    let _ : Nonempty d₁.X := d₁.nonemptyX; let _ : Nonempty d₂.X := d₂.nonemptyX
    have hiso := (extSol_prod_kacTakesakiSol_isomorphic_iff d₁.isElemAbA d₂.isElemAbA
      (fun _ ↦ 1) (fun _ ↦ 1)).mpr hd
    exact @PESolution.Isomorphic.trans S _ S (decompToPEStructure d₁).semigroup _
      (decompToPEStructure d₂).semigroup (decompToPEStructure d₁).sol (decompModel d₁)
      (decompToPEStructure d₂).sol (decompToPEStructure_iso_model d₁)
      (@PESolution.Isomorphic.trans _ _ S _ _ (decompToPEStructure d₂).semigroup
        (decompModel d₁) (decompModel d₂) (decompToPEStructure d₂).sol hiso
        (@PESolution.Isomorphic.symm S _ (decompToPEStructure d₂).semigroup _
          (decompToPEStructure d₂).sol (decompModel d₂) (decompToPEStructure_iso_model d₂)))
  left_inv q := q.inductionOn fun p ↦ Quotient.sound <|
    let d := peStructureToDecomp p; let _ : Group d.G := d.groupG
    @PESolution.Isomorphic.trans S _ S (decompToPEStructure d).semigroup _ p.semigroup
      (decompToPEStructure d).sol (decompModel d) p.sol (decompToPEStructure_iso_model d)
      (@PESolution.Isomorphic.symm S _ p.semigroup _ p.sol (decompModel d)
        (peStructureToDecomp_iso_model p))
  right_inv q := q.inductionOn fun d ↦ Quotient.sound <| by
    let d' := peStructureToDecomp (decompToPEStructure d)
    let _ : AddCommGroup d'.A := d'.addCommGroupA; let _ : AddCommGroup d.A := d.addCommGroupA
    let _ : Group d'.G := d'.groupG; let _ : Group d.G := d.groupG
    let _ : Nonempty d'.X := d'.nonemptyX; let _ : Nonempty d.X := d.nonemptyX
    have hiso : @PESolution.Isomorphic _ _
        (@Prod.instSemigroup _ _
          (Semigroup.LeftZeroSemigroup.instSemigroup _) d'.groupG.toSemigroup)
        (@Prod.instSemigroup _ _
          (Semigroup.LeftZeroSemigroup.instSemigroup _) d.groupG.toSemigroup)
        (decompModel d') (decompModel d) :=
      @PESolution.Isomorphic.trans _ S _ _ (decompToPEStructure d).semigroup _
        (decompModel d') (decompToPEStructure d).sol (decompModel d)
        (@PESolution.Isomorphic.symm S _ (decompToPEStructure d).semigroup _
          (decompToPEStructure d).sol (decompModel d')
          (peStructureToDecomp_iso_model (decompToPEStructure d)))
        (decompToPEStructure_iso_model d)
    exact (extSol_prod_kacTakesakiSol_isomorphic_iff d'.isElemAbA d.isElemAbA
      (fun _ ↦ 1) (fun _ ↦ 1)).mp hiso

section FiniteEnumeration
open scoped BigOperators

private lemma elemAbTwoAdd_exists_addEquiv_fin {A : Type u} [AddCommGroup A] [Finite A]
    (hA : IsAddElementaryAbelianTwoGroup A) :
    ∃ k : ℕ, Nat.card A = 2 ^ k ∧ Nonempty (A ≃+ (Fin k → ZMod 2)) := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  have hM : Group.IsElementaryAbelianPGroup 2 (Multiplicative A) :=
    (isAddElementaryAbelianTwoGroup_iff_multiplicative A).mp hA
  have hcard : Nat.card A = 2 ^ Group.rank (Multiplicative A) := by
    have hr := hM.card_eq_pow_rank
    rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ← Nat.card_eq_fintype_card] at hr
  obtain ⟨eM⟩ := hM.nonempty_mulEquiv_pi_zmod
  exact ⟨Group.rank (Multiplicative A), hcard,
    ⟨{ toFun := fun a i ↦ Multiplicative.toAdd (eM (Multiplicative.ofAdd a) i)
       invFun := fun f ↦ Multiplicative.toAdd (eM.symm (fun i ↦ Multiplicative.ofAdd (f i)))
       left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by ext i; simp
       map_add' := fun _ _ ↦ by ext i; simp }⟩⟩

private lemma eq_of_two_pow_mul_odd_eq {n₁ n₂ m₁ m₂ : ℕ} (h₁ : Odd m₁) (h₂ : Odd m₂)
    (heq : 2 ^ n₁ * m₁ = 2 ^ n₂ * m₂) : n₁ = n₂ ∧ m₁ = m₂ := by
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero => simpa using heq
    | succ k₂ =>
      have hodd : Odd (2 ^ 0 * m₁) := by simpa using h₁
      have heven : Even (2 ^ (k₂ + 1) * m₂) := by rw [pow_succ', mul_assoc]; exact even_two_mul _
      rw [heq] at hodd; exact absurd hodd (Nat.not_odd_iff_even.mpr heven)
  | succ k₁ ih =>
    cases n₂ with
    | zero =>
      have hodd : Odd (2 ^ 0 * m₂) := by simpa using h₂
      have heven : Even (2 ^ (k₁ + 1) * m₁) := by rw [pow_succ', mul_assoc]; exact even_two_mul _
      rw [← heq] at hodd; exact absurd hodd (Nat.not_odd_iff_even.mpr heven)
    | succ k₂ =>
      have hdiv : 2 ^ k₁ * m₁ = 2 ^ k₂ * m₂ := Nat.mul_left_cancel (by decide : 0 < 2) <| by
        calc 2 * (2 ^ k₁ * m₁) = 2 ^ (k₁ + 1) * m₁ := by rw [pow_succ']; ring
          _ = 2 ^ (k₂ + 1) * m₂ := heq
          _ = 2 * (2 ^ k₂ * m₂) := by rw [pow_succ']; ring
      obtain ⟨rfl, rfl⟩ := ih hdiv; exact ⟨rfl, rfl⟩

private lemma two_pow_mul_odd_cancel {n m a b c : ℕ} (hc : 0 < c)
    (heq : 2 ^ n * (2 * m + 1) = c * 2 ^ a * 2 ^ b) :
    a + b ≤ n ∧ c = 2 ^ (n - (a + b)) * (2 * m + 1) := by
  have hprod : 2 ^ n * (2 * m + 1) = c * 2 ^ (a + b) := by rw [heq, mul_assoc, ← pow_add]
  obtain ⟨r, k, hk_odd, hc_eq⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  have h1 : 2 ^ n * (2 * m + 1) = 2 ^ (r + (a + b)) * k := by
    rw [hc_eq] at hprod; rw [hprod, pow_add]; ring
  obtain ⟨hn, hk⟩ := eq_of_two_pow_mul_odd_eq ⟨m, by ring⟩ hk_odd h1
  exact ⟨by omega, by rw [hc_eq, show r = n - (a + b) by omega, hk]⟩

private lemma card_natPairs_le (n : ℕ) :
    Nat.card {p : ℕ × ℕ // p.1 + p.2 ≤ n} = Nat.choose (n + 2) 2 := by
  classical
  let s : Finset (ℕ × ℕ) := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun p ↦ p.1 + p.2 ≤ n
  let e : {p : ℕ × ℕ // p.1 + p.2 ≤ n} ≃ s :=
    ⟨fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hab⟩⟩,
     fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have hs : s = (Finset.range (n + 1)).biUnion fun a ↦
      (Finset.range (n + 1 - a)).map ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨a, b⟩
    simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_map]
    refine ⟨fun ⟨⟨ha, _⟩, hab⟩ ↦ ⟨a, ha, b, by omega, rfl⟩, ?_⟩
    rintro ⟨a', ha', b', _, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨⟨ha', by omega⟩, by omega⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hs, Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_range]
    have hsum : (∑ a ∈ Finset.range (n + 1), (n + 1 - a)) =
        ∑ j ∈ Finset.range (n + 1), (j + 1) := by
      rw [← Finset.sum_range_reflect (fun j ↦ j + 1) (n + 1)]
      exact Finset.sum_congr rfl fun i hi ↦ by have := Finset.mem_range.mp hi; omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, Nat.choose_two_right]
    have h2 : 2 * ((n + 1) * n / 2 + (n + 1)) = 2 * ((n + 2) * (n + 1) / 2) := by
      have hd₁ : 2 ∣ (n + 1) * n := (Nat.even_mul_pred_self (n + 1)).two_dvd
      have hd₂ : 2 ∣ (n + 2) * (n + 1) := (Nat.even_mul_pred_self (n + 2)).two_dvd
      rw [Nat.mul_add, Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]; ring
    simpa [Nat.add_sub_cancel] using Nat.mul_left_cancel (by decide : 0 < 2) h2
  · intro x _ y _ hxy
    simp only [Finset.disjoint_left, Finset.mem_map, not_exists, not_and]
    rintro ⟨a, b⟩ ⟨_, _, h₁⟩ _ _ h₂
    exact hxy ((congr_arg Prod.fst h₁).trans (congr_arg Prod.fst h₂).symm)

private noncomputable def finPairsToDecomp {S : Type u} [Fintype S] {n m : ℕ}
    (hcard : Fintype.card S = 2 ^ n * (2 * m + 1)) (p : {p : ℕ × ℕ // p.1 + p.2 ≤ n}) :
    InvolutiveDecomposition S := by
  classical
  let a := p.1.1; let b := p.1.2; let hab : a + b ≤ n := p.2
  let X0 := ULift.{u} (Fin (2 ^ (n - (a + b)) * (2 * m + 1)))
  have hXpos : 0 < 2 ^ (n - (a + b)) * (2 * m + 1) := by positivity
  let A0 := ULift.{u} (Fin a → ZMod 2)
  have hA0 : IsAddElementaryAbelianTwoGroup A0 := fun x ↦ ULift.ext <| funext fun i ↦ by
    rw [ULift.add_down, Pi.add_apply, ULift.zero_down, Pi.zero_apply]
    exact (by decide : ∀ v : ZMod 2, v + v = 0) (x.down i)
  let G0 := ULift.{u} (Fin b → Multiplicative (ZMod 2))
  have hG0 : Group.IsElementaryAbelianPGroup 2 G0 :=
    (isElementaryAbelianTwo_iff_forall_sq_eq_one G0).mpr fun x ↦ ULift.ext <| funext fun i ↦ by
      change Multiplicative.toAdd ((x ^ 2).down i) = Multiplicative.toAdd 1
      rw [sq, ULift.mul_down, Pi.mul_apply]
      obtain ⟨v, hv⟩ := Multiplicative.ofAdd.surjective (x.down i); rw [← hv]; fin_cases v <;> rfl
  have hcardProd : Fintype.card S = Fintype.card ((X0 × A0) × G0) := by
    rw [hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_ulift, Fintype.card_ulift,
      Fintype.card_ulift, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_multiplicative, ZMod.card]
    calc 2 ^ n * (2 * m + 1) = 2 ^ ((n - (a + b)) + (a + b)) * (2 * m + 1) := by
          rw [Nat.sub_add_cancel hab]
      _ = (2 ^ (n - (a + b)) * (2 * m + 1)) * 2 ^ a * 2 ^ b := by rw [pow_add, pow_add]; ring
  exact ⟨X0, ⟨ULift.up ⟨0, hXpos⟩⟩, A0, inferInstance, hA0, G0, inferInstance, hG0,
    Fintype.equivOfCardEq hcardProd⟩

private lemma decomp_finite_components {S : Type u} [Finite S] (d : InvolutiveDecomposition S) :
    Finite d.X ∧ Finite d.A ∧ Finite d.G := by
  let _ : AddCommGroup d.A := d.addCommGroupA; let _ : Group d.G := d.groupG
  let _ : Nonempty d.X := d.nonemptyX
  refine ⟨Finite.of_injective (fun x ↦ d.equiv.symm ((x, 0), 1)) fun _ _ h ↦ ?_,
    Finite.of_injective (fun a ↦ d.equiv.symm ((d.nonemptyX.some, a), 1)) fun _ _ h ↦ ?_,
    Finite.of_injective (fun g ↦ d.equiv.symm ((d.nonemptyX.some, 0), g)) fun _ _ h ↦ ?_⟩
  · simpa using congr_arg (fun s ↦ (d.equiv s).1.1) h
  · simpa using congr_arg (fun s ↦ (d.equiv s).1.2) h
  · simpa using congr_arg (fun s ↦ (d.equiv s).2) h

/-- Corollary 5.7 (bijection with exponent pairs): if $S$ is a finite nonempty set of cardinality
$2^n (2m + 1)$ with $n, m \ge 0$, then isomorphism classes of involutive PE solutions on $S$ are in
bijection with `{p : ℕ × ℕ // p.1 + p.2 ≤ n}` (corresponding to $\mathrm{rank}(A)$ and
$\mathrm{rank}(G)$). -/
theorem involutivePESetoid_equiv_natPairs {S : Type u} [Fintype S] {n m : ℕ}
    (hcard : Fintype.card S = 2 ^ n * (2 * m + 1)) :
    Nonempty (Quotient (involutivePESetoid S) ≃ {p : ℕ × ℕ // p.1 + p.2 ≤ n}) := by
  classical
  have _ : Nonempty S := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  let decompRankA : InvolutiveDecomposition S → ℕ := fun d ↦ by
    let _ := d.addCommGroupA; let _ : Finite d.A := (decomp_finite_components d).2.1
    exact (elemAbTwoAdd_exists_addEquiv_fin d.isElemAbA).choose
  let decompRankG : InvolutiveDecomposition S → ℕ := fun d ↦ by
    let _ := d.groupG; let _ : Finite d.G := (decomp_finite_components d).2.2
    exact Group.rank d.G
  have hcard_A : ∀ d : InvolutiveDecomposition S, Nat.card d.A = 2 ^ decompRankA d := fun d ↦ by
    let _ := d.addCommGroupA; let _ : Finite d.A := (decomp_finite_components d).2.1
    exact (elemAbTwoAdd_exists_addEquiv_fin d.isElemAbA).choose_spec.1
  have hcard_G : ∀ d : InvolutiveDecomposition S, Nat.card d.G = 2 ^ decompRankG d := fun d ↦ by
    let _ := d.groupG; let _ : Finite d.G := (decomp_finite_components d).2.2
    exact d.isElemAbG.card_eq_pow_rank
  have hsum_and_X : ∀ d : InvolutiveDecomposition S,
      decompRankA d + decompRankG d ≤ n ∧
        Nat.card d.X = 2 ^ (n - (decompRankA d + decompRankG d)) * (2 * m + 1) := fun d ↦ by
    let _ : Finite d.X := (decomp_finite_components d).1; let _ := d.nonemptyX
    have hcard_eq : 2 ^ n * (2 * m + 1) = Nat.card d.X * 2 ^ decompRankA d * 2 ^ decompRankG d :=
      calc 2 ^ n * (2 * m + 1) = Nat.card S := by rw [Nat.card_eq_fintype_card, hcard]
        _ = Nat.card ((d.X × d.A) × d.G) := Nat.card_congr d.equiv
        _ = Nat.card d.X * Nat.card d.A * Nat.card d.G := by simp [Nat.card_prod]
        _ = Nat.card d.X * 2 ^ decompRankA d * 2 ^ decompRankG d := by rw [hcard_A d, hcard_G d]
    exact two_pow_mul_odd_cancel Nat.card_pos hcard_eq
  let toPair : InvolutiveDecomposition S → {p : ℕ × ℕ // p.1 + p.2 ≤ n} :=
    fun d ↦ ⟨(decompRankA d, decompRankG d), (hsum_and_X d).1⟩
  have hwd : ∀ d₁ d₂ : InvolutiveDecomposition S,
      (involutiveDecompositionSetoid S).r d₁ d₂ → toPair d₁ = toPair d₂ := by
    intro d₁ d₂ ⟨_, ⟨eA⟩, ⟨eG⟩⟩
    let _ := d₁.addCommGroupA; let _ := d₂.addCommGroupA; let _ := d₁.groupG; let _ := d₂.groupG
    have hA : decompRankA d₁ = decompRankA d₂ := Nat.pow_right_injective (by decide : 2 ≤ 2) <| by
      change 2 ^ decompRankA d₁ = 2 ^ decompRankA d₂
      rw [← hcard_A d₁, ← hcard_A d₂]; exact Nat.card_congr eA.toEquiv
    have hG : decompRankG d₁ = decompRankG d₂ := Nat.pow_right_injective (by decide : 2 ≤ 2) <| by
      change 2 ^ decompRankG d₁ = 2 ^ decompRankG d₂
      rw [← hcard_G d₁, ← hcard_G d₂]; exact Nat.card_congr eG.toEquiv
    exact Subtype.ext (Prod.ext hA hG)
  have hinv_wd : ∀ p : {p : ℕ × ℕ // p.1 + p.2 ≤ n}, toPair (finPairsToDecomp hcard p) = p :=
    fun ⟨⟨a, b⟩, hab⟩ ↦ by
      let d := finPairsToDecomp hcard ⟨(a, b), hab⟩
      have hA : decompRankA d = a := Nat.pow_right_injective (by decide : 2 ≤ 2) <| by
        change 2 ^ decompRankA d = 2 ^ a; rw [← hcard_A d]
        exact show Nat.card (ULift.{u} (Fin a → ZMod 2)) = 2 ^ a by
          simp [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin, ZMod.card]
      have hG : decompRankG d = b := Nat.pow_right_injective (by decide : 2 ≤ 2) <| by
        change 2 ^ decompRankG d = 2 ^ b; rw [← hcard_G d]
        exact show Nat.card (ULift.{u} (Fin b → Multiplicative (ZMod 2))) = 2 ^ b by
          simp [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin,
            Fintype.card_multiplicative, ZMod.card]
      exact Subtype.ext (Prod.ext hA hG)
  have hsurj_wd : ∀ d : InvolutiveDecomposition S,
      (involutiveDecompositionSetoid S).r (finPairsToDecomp hcard (toPair d)) d := fun d ↦ by
    let _ := d.addCommGroupA; let _ := d.groupG
    let _ : Finite d.X := (decomp_finite_components d).1
    let _ : Finite d.A := (decomp_finite_components d).2.1
    let _ : Finite d.G := (decomp_finite_components d).2.2
    let _ : Fintype d.X := Fintype.ofFinite d.X
    let d' := finPairsToDecomp hcard (toPair d)
    let instFX' : Fintype d'.X := (inferInstance : Fintype (ULift.{u}
      (Fin (2 ^ (n - (decompRankA d + decompRankG d)) * (2 * m + 1)))))
    let _ := d'.addCommGroupA; let _ := d'.groupG
    have hX_card : @Fintype.card d'.X instFX' = Fintype.card d.X := by
      change Fintype.card (ULift.{u} (Fin (2 ^ (n - (decompRankA d + decompRankG d)) *
        (2 * m + 1)))) = Fintype.card d.X
      rw [Fintype.card_ulift, Fintype.card_fin, ← Nat.card_eq_fintype_card, (hsum_and_X d).2]
    obtain ⟨eA⟩ := (elemAbTwoAdd_exists_addEquiv_fin d.isElemAbA).choose_spec.2
    obtain ⟨eG⟩ := d.isElemAbG.nonempty_mulEquiv_pi_zmod
    let eA' : @AddEquiv d'.A d.A d'.addCommGroupA.toAdd d.addCommGroupA.toAdd :=
      ⟨⟨fun x ↦ eA.symm x.down, fun y ↦ ULift.up (eA y),
        fun ⟨x⟩ ↦ congrArg ULift.up (eA.apply_symm_apply x), fun y ↦ eA.symm_apply_apply y⟩,
       fun x y ↦ map_add eA.symm x.down y.down⟩
    let eG' : @MulEquiv d'.G d.G d'.groupG.toMul d.groupG.toMul :=
      ⟨⟨fun x ↦ eG.symm x.down, fun y ↦ ULift.up (eG y),
        fun ⟨x⟩ ↦ congrArg ULift.up (eG.apply_symm_apply x), fun y ↦ eG.symm_apply_apply y⟩,
       fun x y ↦ map_mul eG.symm x.down y.down⟩
    exact ⟨⟨@Fintype.equivOfCardEq d'.X d.X instFX' _ hX_card⟩, ⟨eA'⟩, ⟨eG'⟩⟩
  exact ⟨(involutivePESetoid_equiv_decomposition S).trans
    { toFun := Quotient.lift toPair hwd, invFun := fun p ↦ ⟦finPairsToDecomp hcard p⟧,
      left_inv := fun q ↦ q.inductionOn fun d ↦ Quotient.sound (hsurj_wd d),
      right_inv := hinv_wd }⟩

/-- Corollary 5.7 (exact count): on a finite nonempty set $S$ of cardinality $2^n (2m + 1)$ with
$n, m \ge 0$, there are exactly $\binom{n + 2}{2}$ involutive PE solutions on $S$ up to
isomorphism. -/
theorem nat_card_involutivePE_eq_choose {S : Type u} [Fintype S] {n m : ℕ}
    (hcard : Fintype.card S = 2 ^ n * (2 * m + 1)) :
    Nat.card (Quotient (involutivePESetoid S)) = Nat.choose (n + 2) 2 := by
  obtain ⟨e⟩ := involutivePESetoid_equiv_natPairs hcard; rw [Nat.card_congr e, card_natPairs_le]

end FiniteEnumeration

/-- Witness for the domain discrepancy on $\sigma$ in $\mathrm{Ext}^\sigma_X(t_A) \times s_G$:
taking $A = \mathbb{Z}/2\mathbb{Z}$, $G = \mathrm{Multiplicative}(\mathbb{Z}/1\mathbb{Z}) \cong
\{1\}$, and $X = \mathrm{Bool}$, $G$ is an elementary abelian $2$-group and the extension product
$\mathrm{Ext}^\sigma_X(t_A) \times s_G$ (with nontrivial $\sigma : A \to \mathrm{Sym}(X)$) is an
involutive PE solution while every map $G \to \mathrm{Sym}(X)$ is constant. -/
theorem extSol_prod_sigma_domain_note :
    let A := ZMod 2
    let hA : IsAddElementaryAbelianTwoGroup A := fun a ↦ by fin_cases a <;> rfl
    let G := Multiplicative (ZMod 1)
    let σ : A → Equiv.Perm Bool := fun a ↦ if a = 0 then 1 else Equiv.swap false true
    Group.IsElementaryAbelianPGroup 2 G ∧
      ((extSol A hA Bool σ).prod (kacTakesakiSol G)).IsInvolutive ∧
      σ 0 ≠ σ 1 ∧ ∀ τ : G → Equiv.Perm Bool, ∀ g₁ g₂ : G, τ g₁ = τ g₂ := by
  have hG : Group.IsElementaryAbelianPGroup 2 (Multiplicative (ZMod 1)) :=
    (isElementaryAbelianTwo_iff_forall_sq_eq_one _).mpr fun g ↦ by
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g; fin_cases x; rfl
  refine ⟨hG, (isInvolutive_extSol _ _ _ _).prod ((isInvolutive_kacTakesakiSol_iff _).mpr hG),
    ?_, fun τ g₁ g₂ ↦ by rw [Subsingleton.elim g₁ g₂]⟩
  intro h
  have h0 : (if (0 : ZMod 2) = 0 then (1 : Equiv.Perm Bool) else Equiv.swap false true) false =
      (if (1 : ZMod 2) = 0 then (1 : Equiv.Perm Bool) else Equiv.swap false true) false :=
    congr_fun (congr_arg (fun e : Equiv.Perm Bool ↦ (e : Bool → Bool)) h) false
  revert h0; decide

end DecompositionBijection
end Papers.arxiv_2312_16958
end
