module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Kanrar, Wolfgang Rump, "Involutive
   Yang-Baxter groups never act as Frobenius groups", arXiv:2312.06691,
   https://arxiv.org/abs/2312.06691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import PaperLib.Algebra.SkewBrace.Subbrace
public import Mathlib.RingTheory.Jacobson.Radical
public import Papers.arxiv_2312_06691.CycleSetYBE

import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.Abel

/-!
# Right-Convention Bridge on Canonical Left Braces

This module bridges Kanrar and Rump's right-convention brace formalism (Section 2 of
`arXiv:2312.06691v1`) onto the canonical upstream `LeftBrace` and `SkewLeftBrace` carriers from
`PaperLib`. For any `[LeftBrace A]`, we show that Rump's circle operation $a \circ b = a^b + b$
coincides with $b \cdot a$ (so the right-convention adjoint group $A^\circ$ is canonically
`MulOpposite A`), Rump's juxtaposition $a b = a^b - a$ agrees with `SkewLeftBrace.star b a`, and
right ideals / two-sided ideals correspond identically to `LeftBrace.IsLeftIdeal` /
`LeftBrace.IsIdeal` and `SkewLeftBrace.Subbrace` / `SkewLeftBrace.Ideal`.

## Main declarations

- `Papers.«arxiv-2312.06691».circ`, `Papers.«arxiv-2312.06691».adjInv`,
  `Papers.«arxiv-2312.06691».circ_eq_mul_swap`, `Papers.«arxiv-2312.06691».adjInv_eq_inv`,
  `Papers.«arxiv-2312.06691».sigma_circ`, `Papers.«arxiv-2312.06691».add_circ`: right-convention
  circle multiplication, adjoint inversion, Eq. (8), and Guarnieri--Vendramin distributivity on
  any `LeftBrace A`.
- `Papers.«arxiv-2312.06691».leftBraceOfCircleGroup`,
  `Papers.«arxiv-2312.06691».leftBraceOfLinearCycleSet`: constructors of canonical `LeftBrace A`
  instances from Guarnieri--Vendramin circle groups and from linear cycle sets (Eqs. 5--6).
- `Papers.«arxiv-2312.06691».juxt`, `Papers.«arxiv-2312.06691».juxt_eq_star`,
  `Papers.«arxiv-2312.06691».circ_eq_juxt_add`,
  `Papers.«arxiv-2312.06691».leftBraceOfRadicalRing`,
  `Papers.«arxiv-2312.06691».JacobsonRadicalBrace`: Jacobson juxtaposition Eq. (9) and the brace
  carried by the Jacobson radical of any unital ring.
- `Papers.«arxiv-2312.06691».IsRightIdealAddSubgroup`,
  `Papers.«arxiv-2312.06691».IsTwoSidedIdealAddSubgroup`,
  `Papers.«arxiv-2312.06691».isTwoSidedIdealAddSubgroup_iff_normal`,
  `Papers.«arxiv-2312.06691».mem_socle_iff_forall_sigma`: bridges connecting additive right and
  two-sided ideals, `LeftBrace.IsLeftIdeal`, `LeftBrace.IsIdeal`, `SkewLeftBrace.Subbrace`,
  `SkewLeftBrace.Ideal`, quotient lift `LeftBraceHom`, and Eq. (10) (`LeftBrace.socle`).

## Source correspondence

- Section 2 (`main.tex` lines 250–309), Eqs. (5)–(10): `circ`, `adjInv`, `circ_eq_mul_swap`,
  `adjInv_eq_inv`, `sigma_circ`, `add_circ`, `leftBraceOfCircleGroup`, `leftBraceOfLinearCycleSet`,
  `adjointLeftHom`, `expRight_add`, `expRight_circ`, `juxt`, `juxt_eq_star`, `circ_eq_juxt_add`,
  `leftBraceOfRadicalRing`, `JacobsonRadicalBrace`, `IsRightIdealAddSubgroup`,
  `IsTwoSidedIdealAddSubgroup`, `isTwoSidedIdealAddSubgroup_iff_normal`,
  `circ_adjInv_mem_iff_sub_mem`, `adjInv_circ_mem_iff_sub_mem`, `quotientLift`,
  `mem_socle_iff_forall_sigma`, `sigma_symm_eq_self_of_mem_socle`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06691

open PaperLib

/-! ### 1. Right-Convention Circle Operation, Adjoint Inverse, and Eq. (8) -/

section CircleOperation

variable {A : Type*} [LeftBrace A]

/-- In a left brace $A$, $\sigma_a$ bundled as an additive automorphism $A \simeq_+ A$. -/
def sigmaAddEquiv (a : A) : A ≃+ A := (LeftBrace.lambdaAddEquiv a).symm

/-- Evaluation of `sigmaAddEquiv`. -/
@[simp, grind =] lemma sigmaAddEquiv_apply (a b : A) :
    sigmaAddEquiv a b = YangBaxter.CycleSet.sigma a b := by
  rw [sigmaAddEquiv, LeftBrace.lambdaAddEquiv_symm_apply, LeftBrace.sigma_apply]
  rfl

/-- Definitional equality for `sigmaAddEquiv`. -/
lemma sigmaAddEquiv_def (a : A) :
    (sigmaAddEquiv a : A → A) = YangBaxter.CycleSet.sigma a :=
  funext (sigmaAddEquiv_apply a)

/-- Evaluation of the inverse of `sigmaAddEquiv`. -/
@[simp, grind =] lemma sigmaAddEquiv_symm_apply (a b : A) :
    (sigmaAddEquiv a).symm b = (YangBaxter.CycleSet.sigma a).symm b := by
  rw [sigmaAddEquiv, AddEquiv.symm_symm, LeftBrace.lambdaAddEquiv_apply, LeftBrace.sigma_symm_apply]
  rfl

/-- Right additivity: $\sigma_a(b + c) = \sigma_a(b) + \sigma_a(c)$. -/
theorem sigma_add (a b c : A) :
    YangBaxter.CycleSet.sigma a (b + c) =
      YangBaxter.CycleSet.sigma a b + YangBaxter.CycleSet.sigma a c := by
  simpa only [sigmaAddEquiv_apply] using (sigmaAddEquiv a).map_add b c

/-- Left distributivity: $(a + b) \cdot c = (a \cdot b) \cdot (a \cdot c)$. -/
theorem add_sigma (a b c : A) :
    YangBaxter.CycleSet.sigma (a + b) c =
      YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma a b)
        (YangBaxter.CycleSet.sigma a c) := by
  have heq : (a + b)⁻¹ =
      (YangBaxter.CycleSet.sigma a b)⁻¹ * a⁻¹ := by
    rw [← mul_inv_rev, LeftBrace.sigma_apply, ← LeftBrace.add_eq_mul_lambda_inv]
  rw [LeftBrace.sigma_apply, heq, LeftBrace.lambda_mul_apply]
  rfl

/-- In any brace $A$, $\sigma_a(0) = 0$. -/
@[grind =] theorem sigma_zero_right (a : A) :
    YangBaxter.CycleSet.sigma a (0 : A) = 0 := by
  simpa only [sigmaAddEquiv_apply] using (sigmaAddEquiv a).map_zero

/-- In any brace $A$, $\sigma_a(-b) = -\sigma_a(b)$. -/
@[grind =] theorem sigma_neg (a b : A) :
    YangBaxter.CycleSet.sigma a (-b) = -YangBaxter.CycleSet.sigma a b := by
  simpa only [sigmaAddEquiv_apply] using (sigmaAddEquiv a).map_neg b

/-- In any brace $A$, $\sigma_a(b - c) = \sigma_a(b) - \sigma_a(c)$. -/
@[grind =] theorem sigma_sub (a b c : A) :
    YangBaxter.CycleSet.sigma a (b - c) =
      YangBaxter.CycleSet.sigma a b - YangBaxter.CycleSet.sigma a c := by
  simpa only [sigmaAddEquiv_apply] using (sigmaAddEquiv a).map_sub b c

/-- In any brace $A$, $\sigma_a(n \cdot b) = n \cdot \sigma_a(b)$ for $n \in \mathbb{Z}$. -/
@[grind =] theorem sigma_zsmul (a : A) (n : ℤ) (b : A) :
    YangBaxter.CycleSet.sigma a (n • b) = n • YangBaxter.CycleSet.sigma a b := by
  simpa only [AddEquiv.coe_toAddMonoidHom, sigmaAddEquiv_apply] using
    (sigmaAddEquiv a).toAddMonoidHom.map_zsmul n b

/-- In any brace $A$, $\sigma_a^{-1}(0) = 0$. -/
@[grind =] theorem sigma_symm_zero (a : A) :
    (YangBaxter.CycleSet.sigma a).symm (0 : A) = 0 := by
  simpa only [sigmaAddEquiv_symm_apply] using (sigmaAddEquiv a).symm.map_zero

/-- In any brace $A$, $\sigma_a^{-1}(b + c) = \sigma_a^{-1}(b) + \sigma_a^{-1}(c)$. -/
theorem sigma_symm_add (a b c : A) :
    (YangBaxter.CycleSet.sigma a).symm (b + c) =
      (YangBaxter.CycleSet.sigma a).symm b + (YangBaxter.CycleSet.sigma a).symm c := by
  simpa only [sigmaAddEquiv_symm_apply] using (sigmaAddEquiv a).symm.map_add b c

/-- In any brace $A$, $\sigma_a^{-1}(-b) = -\sigma_a^{-1}(b)$. -/
@[grind =] theorem sigma_symm_neg (a b : A) :
    (YangBaxter.CycleSet.sigma a).symm (-b) = -(YangBaxter.CycleSet.sigma a).symm b := by
  simpa only [sigmaAddEquiv_symm_apply] using (sigmaAddEquiv a).symm.map_neg b

/-- In any brace $A$, $\sigma_a^{-1}(b - c) = \sigma_a^{-1}(b) - \sigma_a^{-1}(c)$. -/
theorem sigma_symm_sub (a b c : A) :
    (YangBaxter.CycleSet.sigma a).symm (b - c) =
      (YangBaxter.CycleSet.sigma a).symm b - (YangBaxter.CycleSet.sigma a).symm c := by
  simpa only [sigmaAddEquiv_symm_apply] using (sigmaAddEquiv a).symm.map_sub b c

/-- In any brace $A$, $\sigma_0(a) = a$. -/
@[grind =] theorem sigma_zero_left (a : A) :
    YangBaxter.CycleSet.sigma (0 : A) a = a := by
  rw [LeftBrace.sigma_apply, ← LeftBrace.one_eq_zero, inv_one, LeftBrace.lambda_one_apply]

/-- In any brace $A$, $\sigma_0 = 1$ in $\mathrm{Sym}(A)$. -/
@[grind =] theorem sigma_zero_eq_one : YangBaxter.CycleSet.sigma (0 : A) = 1 :=
  Equiv.ext sigma_zero_left

/-- The right-convention circle operation $a \circ b := a^b + b = \sigma_b^{-1}(a) + b$ on a
`LeftBrace` $A$. It coincides with $b \cdot a$ in `LeftBrace A`. -/
def circ (a b : A) : A := (YangBaxter.CycleSet.sigma b).symm a + b

/-- Definitional equality for `circ`. -/
lemma circ_def (a b : A) : circ a b = (YangBaxter.CycleSet.sigma b).symm a + b := rfl

/-- Identification of Kanrar--Rump's circle operation with reversed `LeftBrace` multiplication:
$a \circ b = b \cdot a$. -/
@[grind =] theorem circ_eq_mul_swap (a b : A) : circ a b = b * a := by
  rw [circ_def, LeftBrace.sigma_symm_apply, add_comm, ← LeftBrace.mul_eq_add_lambda]

/-- Right identity law $a \circ 0 = a$. -/
@[simp, grind =] theorem circ_zero_right (a : A) : circ a 0 = a := by
  rw [circ_eq_mul_swap, LeftBrace.zero_mul]

/-- Left identity law $0 \circ b = b$. -/
@[simp, grind =] theorem circ_zero_left (b : A) : circ 0 b = b := by
  rw [circ_eq_mul_swap, LeftBrace.mul_zero]

/-- Associativity $(a \circ b) \circ c = a \circ (b \circ c)$. -/
theorem circ_assoc (a b c : A) : circ (circ a b) c = circ a (circ b c) := by
  simp only [circ_eq_mul_swap, mul_assoc]

/-- The adjoint group inverse $a' := -\sigma_a(a)$ of an element $a \in A$, coinciding with
the multiplicative inverse $a^{-1}$ in `LeftBrace A`. -/
def adjInv (a : A) : A := -YangBaxter.CycleSet.sigma a a

/-- Definitional equality for `adjInv`. -/
lemma adjInv_def (a : A) : adjInv a = -YangBaxter.CycleSet.sigma a a := rfl

/-- Identification of `adjInv` with `Inv.inv` in `LeftBrace A`: $a' = a^{-1}$. -/
@[grind =] theorem adjInv_eq_inv (a : A) : adjInv a = a⁻¹ := by
  rw [adjInv_def, LeftBrace.sigma_apply, ← LeftBrace.inv_eq_neg_lambda_inv]

/-- Adjoint inverse of $0$: $0' = 0$. -/
@[simp, grind =] theorem adjInv_zero : adjInv (0 : A) = 0 := by
  rw [adjInv_def, sigma_zero_left, neg_zero]

/-- Left inverse cancellation $a' \circ a = 0$. -/
@[simp, grind =] theorem adjInv_circ_cancel (a : A) : circ (adjInv a) a = 0 := by
  rw [circ_eq_mul_swap, adjInv_eq_inv, mul_inv_cancel, LeftBrace.one_eq_zero]

/-- Right inverse cancellation $a \circ a' = 0$. -/
@[simp, grind =] theorem circ_adjInv_cancel (a : A) : circ a (adjInv a) = 0 := by
  rw [circ_eq_mul_swap, adjInv_eq_inv, inv_mul_cancel, LeftBrace.one_eq_zero]

/-- Involution property $(a')' = a$. -/
@[simp, grind =] theorem adjInv_adjInv (a : A) : adjInv (adjInv a) = a := by
  rw [adjInv_eq_inv, adjInv_eq_inv, inv_inv]

/-- Eq. (8): $\sigma_{a \circ b}(c) = \sigma_a(\sigma_b(c))$ in any brace $A$. -/
theorem sigma_circ (a b c : A) :
    YangBaxter.CycleSet.sigma (circ a b) c =
      YangBaxter.CycleSet.sigma a (YangBaxter.CycleSet.sigma b c) := by
  rw [circ_eq_mul_swap, LeftBrace.sigma_apply, mul_inv_rev, LeftBrace.lambda_mul_apply]
  rfl

/-- Permutation group identity $\sigma_{a \circ b} = \sigma_a \sigma_b$ in $\mathrm{Sym}(A)$. -/
theorem sigma_circ_eq_mul (a b : A) :
    YangBaxter.CycleSet.sigma (circ a b) =
      YangBaxter.CycleSet.sigma a * YangBaxter.CycleSet.sigma b :=
  Equiv.ext (sigma_circ a b)

/-- Inverse permutation $\sigma_{a \circ b}^{-1}(c) = \sigma_b^{-1}(\sigma_a^{-1}(c))$. -/
theorem sigma_symm_circ (a b c : A) :
    (YangBaxter.CycleSet.sigma (circ a b)).symm c =
      (YangBaxter.CycleSet.sigma b).symm ((YangBaxter.CycleSet.sigma a).symm c) := by
  rw [LeftBrace.sigma_symm_apply, circ_eq_mul_swap, LeftBrace.lambda_mul_apply]
  rfl

/-- Inverse-to-forward relation $\sigma_a^{-1}(b) = \sigma_{a'}(b)$. -/
theorem sigma_adjInv_apply (a b : A) :
    (YangBaxter.CycleSet.sigma a).symm b = YangBaxter.CycleSet.sigma (adjInv a) b := by
  rw [LeftBrace.sigma_symm_apply, adjInv_eq_inv, LeftBrace.sigma_apply, inv_inv]

/-- Permutation inverse identity $\sigma_{a'} = \sigma_a^{-1}$ in $\mathrm{Sym}(A)$. -/
theorem sigma_adjInv_eq_symm (a : A) :
    YangBaxter.CycleSet.sigma (adjInv a) = (YangBaxter.CycleSet.sigma a)⁻¹ :=
  Equiv.ext fun b ↦ (sigma_adjInv_apply a b).symm

/-- Left action homomorphism $A^\circ \to^* \mathrm{Sym}(A)$ from the opposite multiplicative
group `MulOpposite A` via $\sigma$. -/
def adjointLeftHom : MulOpposite A →* Equiv.Perm A where
  toFun x := YangBaxter.CycleSet.sigma x.unop
  map_one' := by
    change YangBaxter.CycleSet.sigma (1 : A) = 1
    rw [LeftBrace.one_eq_zero, sigma_zero_eq_one]
  map_mul' x y := by
    change YangBaxter.CycleSet.sigma (y.unop * x.unop) = _
    rw [← circ_eq_mul_swap x.unop y.unop, sigma_circ_eq_mul]

/-- Evaluation of `adjointLeftHom`. -/
@[simp, grind =] lemma adjointLeftHom_apply (x : MulOpposite A) (b : A) :
    adjointLeftHom x b = YangBaxter.CycleSet.sigma x.unop b := rfl

end CircleOperation

/-! ### 2. Guarnieri--Vendramin, Linear Cycle Set Constructors, and Right Action -/

section BraceConstructors

/-- Guarnieri--Vendramin circle distributivity $(a + b) \circ c = a \circ c - c + b \circ c$
in any `LeftBrace` $A$. -/
theorem add_circ {A : Type*} [LeftBrace A] (a b c : A) :
    circ (a + b) c = circ a c - c + circ b c := by
  simp only [circ_eq_mul_swap, LeftBrace.mul_add]
  abel

/-- Construct a `LeftBrace A` from an additive commutative group $(A, +)$ and a right-convention
circle group operation `cOp` with identity $0$, inverse `cInv`, and Guarnieri--Vendramin
identity $(a + b) \circ c = a \circ c - c + b \circ c$. Multiplication is $a \cdot b = b \circ a$.
-/
@[instance_reducible]
def leftBraceOfCircleGroup {A : Type*} [AddCommGroup A] (cOp : A → A → A) (cInv : A → A)
    (hassoc : ∀ a b c : A, cOp (cOp a b) c = cOp a (cOp b c))
    (hzero_l : ∀ a : A, cOp 0 a = a) (hzero_r : ∀ a : A, cOp a 0 = a)
    (_hinv_l : ∀ a : A, cOp (cInv a) a = 0) (hinv_r : ∀ a : A, cOp a (cInv a) = 0)
    (hgv : ∀ a b c : A, cOp (a + b) c = cOp a c - c + cOp b c) : LeftBrace A where
  one := 0
  mul a b := cOp b a
  inv := cInv
  mul_assoc a b c := (hassoc c b a).symm
  one_mul a := hzero_r a
  mul_one a := hzero_l a
  inv_mul_cancel a := hinv_r a
  mul_add_add_self a b c := by
    change cOp (b + c) a + a = cOp b a + cOp c a
    rw [hgv b c a]
    abel

/-- Recovering `circ` from `leftBraceOfCircleGroup` returns `cOp`. -/
theorem circ_leftBraceOfCircleGroup {A : Type*} [AddCommGroup A] (cOp : A → A → A)
    (cInv : A → A) (hassoc : ∀ a b c : A, cOp (cOp a b) c = cOp a (cOp b c))
    (hzero_l : ∀ a : A, cOp 0 a = a) (hzero_r : ∀ a : A, cOp a 0 = a)
    (hinv_l : ∀ a : A, cOp (cInv a) a = 0) (hinv_r : ∀ a : A, cOp a (cInv a) = 0)
    (hgv : ∀ a b c : A, cOp (a + b) c = cOp a c - c + cOp b c) (a b : A) :
    @circ A (leftBraceOfCircleGroup cOp cInv hassoc hzero_l hzero_r hinv_l hinv_r hgv) a b =
      cOp a b := by
  let _ : LeftBrace A := leftBraceOfCircleGroup cOp cInv hassoc hzero_l hzero_r hinv_l hinv_r hgv
  exact circ_eq_mul_swap a b

/-- Recovering `adjInv` from `leftBraceOfCircleGroup` returns `cInv`. -/
theorem adjInv_leftBraceOfCircleGroup {A : Type*} [AddCommGroup A] (cOp : A → A → A)
    (cInv : A → A) (hassoc : ∀ a b c : A, cOp (cOp a b) c = cOp a (cOp b c))
    (hzero_l : ∀ a : A, cOp 0 a = a) (hzero_r : ∀ a : A, cOp a 0 = a)
    (hinv_l : ∀ a : A, cOp (cInv a) a = 0) (hinv_r : ∀ a : A, cOp a (cInv a) = 0)
    (hgv : ∀ a b c : A, cOp (a + b) c = cOp a c - c + cOp b c) (a : A) :
    @adjInv A (leftBraceOfCircleGroup cOp cInv hassoc hzero_l hzero_r hinv_l hinv_r hgv) a =
      cInv a := by
  let _ : LeftBrace A := leftBraceOfCircleGroup cOp cInv hassoc hzero_l hzero_r hinv_l hinv_r hgv
  exact adjInv_eq_inv a

/-- Construct a `LeftBrace A` from an additive commutative group $(A, +)$ and a linear cycle set
map $\sigma : A \to \mathrm{Sym}(A)$ satisfying Eqs. (5) and (6). -/
@[instance_reducible]
def leftBraceOfLinearCycleSet {A : Type*} [AddCommGroup A] (σ : A → Equiv.Perm A)
    (h_sigma_add : ∀ a b c : A, σ a (b + c) = σ a b + σ a c)
    (h_add_sigma : ∀ a b c : A, σ (a + b) c = σ (σ a b) (σ a c)) : LeftBrace A :=
  have hσ0_right : ∀ a : A, σ a 0 = 0 := fun a ↦ by
    have h := h_sigma_add a 0 0
    rw [add_zero] at h
    exact (add_right_cancel (b := σ a 0) (by simpa only [zero_add] using h)).symm
  have hσ0_left : ∀ c : A, σ 0 c = c := fun c ↦ by
    have h := h_add_sigma 0 0 c
    rw [zero_add, hσ0_right 0] at h
    exact ((σ 0).injective h).symm
  have hsymm_add : ∀ a b c : A, (σ a).symm (b + c) = (σ a).symm b + (σ a).symm c :=
    fun a b c ↦ (σ a).injective (by
      rw [Equiv.apply_symm_apply, h_sigma_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hsymm_zero : ∀ a : A, (σ a).symm 0 = 0 := fun a ↦
    (σ a).injective (by rw [Equiv.apply_symm_apply, hσ0_right])
  have hsymm_neg : ∀ a b : A, (σ a).symm (-b) = -(σ a).symm b := fun a b ↦
    (σ a).injective (by
      have h1 : σ a ((σ a).symm (-b)) + σ a ((σ a).symm b) = 0 := by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, neg_add_cancel]
      have h2 : σ a (-(σ a).symm b) + σ a ((σ a).symm b) = 0 := by
        rw [← h_sigma_add, neg_add_cancel, hσ0_right]
      exact (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm)
  let cOp : A → A → A := fun a b ↦ (σ b).symm a + b
  have hσ_cOp : ∀ a b c : A, σ (cOp a b) c = σ a (σ b c) := fun a b c ↦ by
    dsimp only [cOp]
    rw [add_comm ((σ b).symm a) b, h_add_sigma, Equiv.apply_symm_apply]
  have hsymm_cOp : ∀ a b c : A, (σ (cOp a b)).symm c = (σ b).symm ((σ a).symm c) :=
    fun a b c ↦ (σ (cOp a b)).injective (by
      rw [Equiv.apply_symm_apply, hσ_cOp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hassoc : ∀ a b c : A, cOp (cOp a b) c = cOp a (cOp b c) := fun a b c ↦ by
    dsimp only [cOp]
    rw [hsymm_add, hsymm_cOp, add_assoc]
  have hzero_l : ∀ a : A, cOp 0 a = a := fun a ↦ by
    dsimp only [cOp]; rw [hsymm_zero, zero_add]
  have hzero_r : ∀ a : A, cOp a 0 = a := fun a ↦ by
    dsimp only [cOp]
    have hs : (σ 0).symm a = a := (σ 0).injective (by rw [Equiv.apply_symm_apply, hσ0_left])
    rw [hs, add_zero]
  let cInv : A → A := fun a ↦ -σ a a
  have hinv_l : ∀ a : A, cOp (cInv a) a = 0 := fun a ↦ by
    dsimp only [cOp, cInv]
    rw [hsymm_neg, Equiv.symm_apply_apply, neg_add_cancel]
  have hinv_r : ∀ a : A, cOp a (cInv a) = 0 := fun a ↦ by
    let b := cInv a
    let c := cInv b
    calc
      cOp a b = cOp (cOp 0 a) b := by rw [hzero_l]
      _ = cOp (cOp (cOp c b) a) b := by rw [hinv_l b]
      _ = cOp c (cOp (cOp b a) b) := by rw [hassoc, hassoc, hassoc]
      _ = cOp c (cOp 0 b) := by rw [hinv_l a]
      _ = cOp c b := by rw [hzero_l]
      _ = 0 := hinv_l b
  leftBraceOfCircleGroup cOp cInv hassoc hzero_l hzero_r hinv_l hinv_r fun a b c ↦ by
    dsimp only [cOp]
    rw [hsymm_add]
    abel

/-- The cycle set permutation of `leftBraceOfLinearCycleSet` coincides with the given $\sigma$. -/
theorem sigma_leftBraceOfLinearCycleSet {A : Type*} [AddCommGroup A] (σ : A → Equiv.Perm A)
    (h_sigma_add : ∀ a b c : A, σ a (b + c) = σ a b + σ a c)
    (h_add_sigma : ∀ a b c : A, σ (a + b) c = σ (σ a b) (σ a c)) (a b : A) :
    @YangBaxter.CycleSet.sigma A
      (@LeftBrace.instCycleSet A (leftBraceOfLinearCycleSet σ h_sigma_add h_add_sigma)) a b =
      σ a b := by
  let _ : LeftBrace A := leftBraceOfLinearCycleSet σ h_sigma_add h_add_sigma
  have h0 : ∀ c : A, σ 0 c = c := fun c ↦ by
    have h00 : σ 0 0 = 0 := by
      have h := h_sigma_add 0 0 0
      rw [add_zero] at h
      exact (add_right_cancel (b := σ 0 0) (by simpa only [zero_add] using h)).symm
    have h := h_add_sigma 0 0 c
    rw [zero_add, h00] at h
    exact ((σ 0).injective h).symm
  have hsig : YangBaxter.CycleSet.sigma a b = (σ (-σ a a)).symm b := by
    rw [LeftBrace.sigma_apply, LeftBrace.lambda_apply]
    change -(-σ a a) + ((σ (-σ a a)).symm b + (-σ a a)) = (σ (-σ a a)).symm b
    exact neg_add_cancel_comm_assoc (-σ a a) ((σ (-σ a a)).symm b)
  rw [hsig]
  apply (σ (-σ a a)).injective
  rw [Equiv.apply_symm_apply]
  have hsymm_neg : (σ a).symm (-σ a a) = -a :=
    (σ a).injective (by
      have h00 : σ a 0 = 0 := by
        have h := h_sigma_add a 0 0
        rw [add_zero] at h
        exact (add_right_cancel (b := σ a 0) (by simpa only [zero_add] using h)).symm
      have h1 : σ a ((σ a).symm (-σ a a)) + σ a a = 0 := by
        rw [Equiv.apply_symm_apply, neg_add_cancel]
      have h2 : σ a (-a) + σ a a = 0 := by
        rw [← h_sigma_add, neg_add_cancel, h00]
      exact (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm)
  have hsum := h_add_sigma a ((σ a).symm (-σ a a)) b
  rw [Equiv.apply_symm_apply, hsymm_neg, add_neg_cancel, h0] at hsum
  exact hsum

section RightExpAction

variable {A : Type*} [LeftBrace A]

/-- Additivity of the right exponential action: $(a + b)^c = a^c + b^c$. -/
theorem expRight_add (a b c : A) : expRight A (a + b) c = expRight A a c + expRight A b c :=
  sigma_symm_add c a b

/-- Zero law for the right exponential action: $0^c = 0$. -/
@[grind =] theorem expRight_zero_left (c : A) : expRight A 0 c = 0 := sigma_symm_zero c

/-- Negation law for the right exponential action: $(-a)^c = -(a^c)$. -/
@[grind =] theorem expRight_neg (a c : A) : expRight A (-a) c = -expRight A a c :=
  sigma_symm_neg c a

/-- Subtraction law for the right exponential action: $(a - b)^c = a^c - b^c$. -/
theorem expRight_sub (a b c : A) : expRight A (a - b) c = expRight A a c - expRight A b c :=
  sigma_symm_sub c a b

/-- Right-identity law for the right exponential action: $a^0 = a$. -/
@[grind =] theorem expRight_zero_right (a : A) : expRight A a 0 = a := by
  rw [expRight_apply, sigma_zero_eq_one]
  rfl

/-- Right $A^\circ$-action compatibility: $a^{b \circ c} = (a^b)^c$. -/
theorem expRight_circ (a b c : A) :
    expRight A a (circ b c) = expRight A (expRight A a b) c := by
  rw [expRight_apply, expRight_apply, expRight_apply, sigma_symm_circ]

end RightExpAction

end BraceConstructors

/-! ### 3. Jacobson Juxtaposition, Eq. (9), and Radical Rings -/

section JuxtapositionAndRadicalRings

section Juxt

variable {A : Type*} [LeftBrace A]

/-- Jacobson radical-ring juxtaposition product $a b := a^b - a = \sigma_b^{-1}(a) - a$ in a
left brace $A$. It agrees with `SkewLeftBrace.star b a`. -/
def juxt (a b : A) : A := (YangBaxter.CycleSet.sigma b).symm a - a

/-- Definitional equality for `juxt`. -/
lemma juxt_def (a b : A) : juxt a b = (YangBaxter.CycleSet.sigma b).symm a - a := rfl

/-- Identification of Kanrar--Rump juxtaposition with `SkewLeftBrace.star`:
`juxt a b = SkewLeftBrace.star b a`. -/
@[grind =] theorem juxt_eq_star (a b : A) : juxt a b = SkewLeftBrace.star b a := by
  rw [juxt_def, LeftBrace.sigma_symm_apply]
  rfl

/-- Relation $a \circ b = a b + a + b$ (Eq. 9) between circle multiplication and juxtaposition. -/
theorem circ_eq_juxt_add (a b : A) : circ a b = juxt a b + a + b := by
  rw [circ_def, juxt_def, sub_add_cancel]

/-- Express juxtaposition via the circle operation: $a b = a \circ b - a - b$. -/
theorem juxt_eq_circ_sub (a b : A) : juxt a b = circ a b - a - b := by
  rw [circ_eq_juxt_add]; abel

/-- Left zero law $0 \cdot b = 0$. -/
@[simp, grind =] theorem juxt_zero_left (b : A) : juxt 0 b = 0 := by
  rw [juxt_def, sigma_symm_zero, sub_zero]

/-- Right zero law $a \cdot 0 = 0$. -/
@[simp, grind =] theorem juxt_zero_right (a : A) : juxt a 0 = 0 := by
  rw [juxt_def, sigma_zero_eq_one]
  exact sub_self a

/-- Left additivity $(a + b) c = a c + b c$. -/
theorem add_juxt (a b c : A) : juxt (a + b) c = juxt a c + juxt b c := by
  rw [juxt_def, sigma_symm_add, juxt_def, juxt_def]; abel

/-- Left negation $(-a) b = -(a b)$. -/
@[simp, grind =] theorem neg_juxt (a b : A) : juxt (-a) b = -juxt a b := by
  rw [juxt_def, sigma_symm_neg, juxt_def]; abel

/-- Left subtraction $(a - b) c = a c - b c$. -/
theorem sub_juxt (a b c : A) : juxt (a - b) c = juxt a c - juxt b c := by
  rw [juxt_def, sigma_symm_sub, juxt_def, juxt_def]; abel

end Juxt

/-- Construct a `LeftBrace` from a non-unital ring $R$ in which every element has a left
quasi-inverse $b a + b + a = 0$ under Jacobson's circle operation $a \circ b = a b + a + b$. -/
@[instance_reducible]
noncomputable def leftBraceOfRadicalRing (R : Type*) [NonUnitalRing R]
    (hqr : ∀ a : R, ∃ b : R, b * a + b + a = 0) : LeftBrace R :=
  let cOp : R → R → R := fun a b ↦ a * b + a + b
  let cInv : R → R := fun a ↦ Classical.choose (hqr a)
  have hinv_l : ∀ a : R, cOp (cInv a) a = 0 := fun a ↦ Classical.choose_spec (hqr a)
  have hassoc : ∀ a b c : R, cOp (cOp a b) c = cOp a (cOp b c) := fun a b c ↦ by
    dsimp only [cOp]; simp only [mul_add, add_mul, mul_assoc]; abel
  have hzero_l : ∀ a : R, cOp 0 a = a := fun a ↦ by
    dsimp only [cOp]; rw [zero_mul, zero_add, zero_add]
  have hzero_r : ∀ a : R, cOp a 0 = a := fun a ↦ by
    dsimp only [cOp]; rw [mul_zero, zero_add, add_zero]
  have hinv_r : ∀ a : R, cOp a (cInv a) = 0 := fun a ↦ by
    let b := cInv a
    let c := cInv b
    calc
      cOp a b = cOp (cOp 0 a) b := by rw [hzero_l]
      _ = cOp (cOp (cOp c b) a) b := by rw [hinv_l b]
      _ = cOp c (cOp (cOp b a) b) := by rw [hassoc, hassoc, hassoc]
      _ = cOp c (cOp 0 b) := by rw [hinv_l a]
      _ = cOp c b := by rw [hzero_l]
      _ = 0 := hinv_l b
  leftBraceOfCircleGroup cOp cInv hassoc hzero_l hzero_r hinv_l hinv_r fun a b c ↦ by
    dsimp only [cOp]; rw [add_mul]; abel

/-- Circle operation in `leftBraceOfRadicalRing` recovers Jacobson's circle operation
$a \circ b = a b + a + b$. -/
theorem circ_leftBraceOfRadicalRing {R : Type*} [NonUnitalRing R]
    (hqr : ∀ a : R, ∃ b : R, b * a + b + a = 0) (a b : R) :
    @circ R (leftBraceOfRadicalRing R hqr) a b = a * b + a + b := by
  let _ : LeftBrace R := leftBraceOfRadicalRing R hqr
  exact circ_eq_mul_swap a b

/-- Juxtaposition in `leftBraceOfRadicalRing` recovers the ring product $a \cdot b$. -/
theorem juxt_leftBraceOfRadicalRing {R : Type*} [NonUnitalRing R]
    (hqr : ∀ a : R, ∃ b : R, b * a + b + a = 0) (a b : R) :
    @juxt R (leftBraceOfRadicalRing R hqr) a b = a * b := by
  let _ : LeftBrace R := leftBraceOfRadicalRing R hqr
  rw [juxt_eq_circ_sub, circ_leftBraceOfRadicalRing]
  abel

/-- Wrapper carrier equipping the Jacobson radical `Ring.jacobson R` of any unital ring $R$ with
its canonical `LeftBrace` structure under Jacobson's circle operation $a \circ b = a b + a + b$,
avoiding orphan global instances on `Ring.jacobson R`. -/
@[ext] structure JacobsonRadicalBrace (R : Type*) [Ring R] where
  /-- Coerce an element of `Ring.jacobson R` to `JacobsonRadicalBrace R`. -/
  ofJacobson ::
  /-- Underlying element of `Ring.jacobson R`. -/
  toJacobson : Ring.jacobson R

namespace JacobsonRadicalBrace

variable {R : Type*} [Ring R]

/-- Canonical equivalence `JacobsonRadicalBrace R ≃ Ring.jacobson R`. -/
def equiv : JacobsonRadicalBrace R ≃ Ring.jacobson R :=
  ⟨toJacobson, ofJacobson, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instDecidableEq [DecidableEq (Ring.jacobson R)] :
    DecidableEq (JacobsonRadicalBrace R) := equiv.decidableEq

instance instAddCommGroup : AddCommGroup (JacobsonRadicalBrace R) :=
  equiv.addCommGroup

instance instNonUnitalRing : NonUnitalRing (JacobsonRadicalBrace R) where
  mul x y := ofJacobson ⟨x.toJacobson.1 * y.toJacobson.1,
    (Ring.jacobson R).mul_mem_left x.toJacobson.1 y.toJacobson.2⟩
  mul_assoc _ _ _ := JacobsonRadicalBrace.ext (Subtype.ext (mul_assoc _ _ _))
  zero_mul _ := JacobsonRadicalBrace.ext (Subtype.ext (zero_mul _))
  mul_zero _ := JacobsonRadicalBrace.ext (Subtype.ext (mul_zero _))
  left_distrib _ _ _ := JacobsonRadicalBrace.ext (Subtype.ext (mul_add _ _ _))
  right_distrib _ _ _ := JacobsonRadicalBrace.ext (Subtype.ext (add_mul _ _ _))

/-- Existence of left quasi-inverses in `JacobsonRadicalBrace R`. -/
theorem exists_qinv (a : JacobsonRadicalBrace R) :
    ∃ b : JacobsonRadicalBrace R, b * a + b + a = 0 := by
  have ha_bot : a.toJacobson.1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rw [Ideal.jacobson_bot]; exact a.toJacobson.2
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp ha_bot 1
  rw [Ideal.mem_bot, mul_one] at hz
  have hmem : z - 1 ∈ Ring.jacobson R := by
    have heq : z - 1 = -(z * a.toJacobson.1) := eq_neg_of_add_eq_zero_left (by
      calc z - 1 + z * a.toJacobson.1 = z * a.toJacobson.1 + z - 1 := by abel
        _ = 0 := hz)
    rw [heq]
    exact (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left z a.toJacobson.2)
  refine ⟨ofJacobson ⟨z - 1, hmem⟩, ?_⟩
  apply JacobsonRadicalBrace.ext
  apply Subtype.ext
  change (z - 1) * a.toJacobson.1 + (z - 1) + a.toJacobson.1 = 0
  calc (z - 1) * a.toJacobson.1 + (z - 1) + a.toJacobson.1
      = z * a.toJacobson.1 - a.toJacobson.1 + (z - 1) + a.toJacobson.1 := by rw [sub_mul, one_mul]
    _ = z * a.toJacobson.1 + z - 1 := by abel
    _ = 0 := hz

/-- Canonical `LeftBrace` structure on `JacobsonRadicalBrace R`. -/
noncomputable instance instLeftBrace : LeftBrace (JacobsonRadicalBrace R) :=
  leftBraceOfRadicalRing (JacobsonRadicalBrace R) exists_qinv

/-- Underlying ring value of `circ a b` in `JacobsonRadicalBrace R`. -/
@[simp, grind =] theorem val_circ (a b : JacobsonRadicalBrace R) :
    (circ a b).toJacobson.1 =
      a.toJacobson.1 * b.toJacobson.1 + a.toJacobson.1 + b.toJacobson.1 :=
  congrArg (fun x : JacobsonRadicalBrace R ↦ x.toJacobson.1)
    (circ_leftBraceOfRadicalRing exists_qinv a b)

/-- Underlying ring value of `juxt a b` in `JacobsonRadicalBrace R`. -/
@[simp, grind =] theorem val_juxt (a b : JacobsonRadicalBrace R) :
    (juxt a b).toJacobson.1 = a.toJacobson.1 * b.toJacobson.1 :=
  congrArg (fun x : JacobsonRadicalBrace R ↦ x.toJacobson.1)
    (juxt_leftBraceOfRadicalRing exists_qinv a b)

end JacobsonRadicalBrace

end JuxtapositionAndRadicalRings

/-! ### 4. Morphisms, Right Ideals, Two-Sided Ideals, Quotients, and Socle -/

section MorphismsAndIdeals

section MorphismBridges

variable {A B : Type*} [LeftBrace A] [LeftBrace B]

/-- Every `LeftBraceHom` preserves `circ`. -/
@[simp, grind =] theorem LeftBraceHom.map_circ (f : LeftBraceHom A B) (a b : A) :
    f (circ a b) = circ (f a) (f b) := by
  rw [circ_eq_mul_swap, map_mul, circ_eq_mul_swap]

/-- Every `LeftBraceHom` preserves `adjInv`. -/
@[simp, grind =] theorem LeftBraceHom.map_adjInv (f : LeftBraceHom A B) (a : A) :
    f (adjInv a) = adjInv (f a) := by
  rw [adjInv_eq_inv, map_inv, adjInv_eq_inv]

/-- Every `LeftBraceHom` preserves `juxt`. -/
@[simp, grind =] theorem LeftBraceHom.map_juxt (f : LeftBraceHom A B) (a b : A) :
    f (juxt a b) = juxt (f a) (f b) := by
  have h : f ((YangBaxter.CycleSet.sigma b).symm a) =
      (YangBaxter.CycleSet.sigma (f b)).symm (f a) :=
    f.toCycleSetHom.map_sigma_symm b a
  rw [juxt_def, map_sub, h, juxt_def]

/-- Induced group homomorphism `MulOpposite A →* MulOpposite B` on opposite adjoint groups. -/
def LeftBraceHom.toMulOppositeMonoidHom (f : LeftBraceHom A B) :
    MulOpposite A →* MulOpposite B where
  toFun x := MulOpposite.op (f x.unop)
  map_one' := by simp only [MulOpposite.unop_one, map_one, MulOpposite.op_one]
  map_mul' _ _ := by simp only [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]

/-- Every `LeftBraceEquiv` preserves `circ`. -/
@[simp, grind =] theorem LeftBraceEquiv.map_circ (e : LeftBraceEquiv A B) (a b : A) :
    e (circ a b) = circ (e a) (e b) :=
  LeftBraceHom.map_circ e.toLeftBraceHom a b

/-- Every `LeftBraceEquiv` preserves `adjInv`. -/
@[simp, grind =] theorem LeftBraceEquiv.map_adjInv (e : LeftBraceEquiv A B) (a : A) :
    e (adjInv a) = adjInv (e a) :=
  LeftBraceHom.map_adjInv e.toLeftBraceHom a

/-- Every `LeftBraceEquiv` preserves `juxt`. -/
@[simp, grind =] theorem LeftBraceEquiv.map_juxt (e : LeftBraceEquiv A B) (a b : A) :
    e (juxt a b) = juxt (e a) (e b) :=
  LeftBraceHom.map_juxt e.toLeftBraceHom a b

/-- Induced group isomorphism `MulOpposite A ≃* MulOpposite B` on opposite adjoint groups. -/
def LeftBraceEquiv.toMulOppositeMulEquiv (e : LeftBraceEquiv A B) :
    MulOpposite A ≃* MulOpposite B where
  toEquiv := MulOpposite.opEquiv.symm.trans (e.toEquiv.trans MulOpposite.opEquiv)
  map_mul' _ _ := by
    change MulOpposite.op (e (_ * _)) = _
    rw [map_mul]
    rfl

end MorphismBridges

section RightIdeals

variable {A : Type*} [LeftBrace A]

/-- An additive subgroup $I$ of a left brace $A$ is a Kanrar--Rump **right ideal** if $a \in I$ and
$b \in A$ imply `juxt a b ∈ I`. -/
def IsRightIdealAddSubgroup (I : AddSubgroup A) : Prop :=
  ∀ {a : A}, a ∈ I → ∀ b : A, juxt a b ∈ I

/-- Definitional equality for `IsRightIdealAddSubgroup`. -/
lemma isRightIdealAddSubgroup_def (I : AddSubgroup A) :
    IsRightIdealAddSubgroup I = (∀ {a : A}, a ∈ I → ∀ b : A, juxt a b ∈ I) := rfl

/-- Characterization of `IsRightIdealAddSubgroup` via $A^\circ$-invariance ($\sigma_b(a) \in I$). -/
theorem isRightIdealAddSubgroup_iff_sigma_mem {I : AddSubgroup A} :
    IsRightIdealAddSubgroup I ↔ ∀ b : A, ∀ a ∈ I, YangBaxter.CycleSet.sigma b a ∈ I := by
  constructor
  · intro hI b a ha
    rw [← adjInv_adjInv b, ← sigma_adjInv_apply]
    have hj : juxt a (adjInv b) ∈ I := hI ha (adjInv b)
    rw [juxt_def] at hj
    simpa only [sub_add_cancel] using I.add_mem hj ha
  · intro hsig a ha b
    rw [juxt_def, sigma_adjInv_apply]
    exact I.sub_mem (hsig (adjInv b) a ha) ha

/-- Characterization of `IsRightIdealAddSubgroup` via $\lambda$-invariance of $I$. -/
theorem isRightIdealAddSubgroup_iff_lambda_mem {I : AddSubgroup A} :
    IsRightIdealAddSubgroup I ↔ ∀ b : A, ∀ a ∈ I, LeftBrace.lambda b a ∈ I := by
  rw [isRightIdealAddSubgroup_iff_sigma_mem]
  exact ⟨fun h b a ha ↦ by simpa only [LeftBrace.sigma_apply, inv_inv] using h b⁻¹ a ha,
    fun h b a ha ↦ h b⁻¹ a ha⟩

/-- A Kanrar--Rump right ideal is closed under `sigma b`. -/
theorem IsRightIdealAddSubgroup.sigma_mem {I : AddSubgroup A} (hI : IsRightIdealAddSubgroup I)
    (b : A) {a : A} (ha : a ∈ I) : YangBaxter.CycleSet.sigma b a ∈ I :=
  isRightIdealAddSubgroup_iff_sigma_mem.mp hI b a ha

/-- A Kanrar--Rump right ideal is closed under `(sigma b).symm`. -/
theorem IsRightIdealAddSubgroup.sigma_symm_mem {I : AddSubgroup A} (hI : IsRightIdealAddSubgroup I)
    (b : A) {a : A} (ha : a ∈ I) : (YangBaxter.CycleSet.sigma b).symm a ∈ I := by
  rw [sigma_adjInv_apply]; exact hI.sigma_mem (adjInv b) ha

/-- A Kanrar--Rump right ideal is closed under `circ`. -/
theorem IsRightIdealAddSubgroup.circ_mem {I : AddSubgroup A} (hI : IsRightIdealAddSubgroup I)
    {a b : A} (ha : a ∈ I) (hb : b ∈ I) : circ a b ∈ I := by
  rw [circ_def]; exact I.add_mem (hI.sigma_symm_mem b ha) hb

/-- A Kanrar--Rump right ideal is closed under `adjInv`. -/
theorem IsRightIdealAddSubgroup.adjInv_mem {I : AddSubgroup A} (hI : IsRightIdealAddSubgroup I)
    {a : A} (ha : a ∈ I) : adjInv a ∈ I := by
  rw [adjInv_def]; exact I.neg_mem (hI.sigma_mem a ha)

/-- Convert a Kanrar--Rump right ideal `I : AddSubgroup A` into a multiplicative `Subgroup A`
satisfying `LeftBrace.IsLeftIdeal`. -/
def IsRightIdealAddSubgroup.toLeftIdealSubgroup (I : AddSubgroup A)
    (hI : IsRightIdealAddSubgroup I) : Subgroup A :=
  LeftBrace.toSubgroupOfLambdaInvariant I (isRightIdealAddSubgroup_iff_lambda_mem.mp hI)

/-- `IsRightIdealAddSubgroup.toLeftIdealSubgroup` satisfies `LeftBrace.IsLeftIdeal`. -/
lemma IsRightIdealAddSubgroup.isLeftIdeal_toLeftIdealSubgroup (I : AddSubgroup A)
    (hI : IsRightIdealAddSubgroup I) :
    LeftBrace.IsLeftIdeal (hI.toLeftIdealSubgroup I) where
  lambda_mem a {x} hx := isRightIdealAddSubgroup_iff_lambda_mem.mp hI a x hx

/-- Any `LeftBrace.IsLeftIdeal` induces a Kanrar--Rump right ideal on its additive subgroup. -/
theorem isRightIdealAddSubgroup_of_isLeftIdeal (I : Subgroup A) [LeftBrace.IsLeftIdeal I] :
    IsRightIdealAddSubgroup (LeftBrace.IsLeftIdeal.toAddSubgroup I) :=
  isRightIdealAddSubgroup_iff_lambda_mem.mpr fun b _ hx ↦ LeftBrace.IsLeftIdeal.lambda_mem b hx

/-- Convert a Kanrar--Rump right ideal `I : AddSubgroup A` into a `SkewLeftBrace.Subbrace A`. -/
def IsRightIdealAddSubgroup.toSubbrace (I : AddSubgroup A) (hI : IsRightIdealAddSubgroup I) :
    SkewLeftBrace.Subbrace A :=
  SkewLeftBrace.Subbrace.ofLambdaInvariant I (fun a _ hx ↦
    isRightIdealAddSubgroup_iff_lambda_mem.mp hI a _ hx)

/-- `IsRightIdealAddSubgroup.toSubbrace` is a strong left ideal of the skew left brace $A$. -/
theorem IsRightIdealAddSubgroup.isStrongLeftIdeal_toSubbrace (I : AddSubgroup A)
    (hI : IsRightIdealAddSubgroup I) : (hI.toSubbrace I).IsStrongLeftIdeal :=
  ⟨SkewLeftBrace.Subbrace.isLeftIdeal_ofLambdaInvariant I _,
    ⟨fun {x} hx g ↦ by simpa only [add_neg_cancel_comm] using hx⟩⟩

/-- For any right ideal $I$, $a \circ b' = \sigma_b(a - b)$. -/
theorem circ_adjInv_eq_sigma_sub (a b : A) :
    circ a (adjInv b) = YangBaxter.CycleSet.sigma b (a - b) := by
  rw [circ_def, sigma_adjInv_apply, adjInv_adjInv, adjInv_def, sigma_sub, sub_eq_add_neg]

/-- Coincidence of additive cosets and right-multiplicative cosets for any right ideal $I$:
$a \circ b' \in I \iff a - b \in I$. -/
theorem circ_adjInv_mem_iff_sub_mem {I : AddSubgroup A} (hI : IsRightIdealAddSubgroup I)
    (a b : A) : circ a (adjInv b) ∈ I ↔ a - b ∈ I := by
  rw [circ_adjInv_eq_sigma_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ hI.sigma_mem b h⟩
  simpa only [Equiv.symm_apply_apply] using hI.sigma_symm_mem b h

end RightIdeals

section TwoSidedIdeals

variable {A : Type*} [LeftBrace A]

/-- An additive subgroup $I$ of a left brace $A$ is a Kanrar--Rump **two-sided ideal** if it is a
right ideal closed under left juxtaposition:
$a \in A, b \in I \implies \mathrm{juxt}\, a\, b \in I$. -/
def IsTwoSidedIdealAddSubgroup (I : AddSubgroup A) : Prop :=
  IsRightIdealAddSubgroup I ∧ ∀ a : A, ∀ {b : A}, b ∈ I → juxt a b ∈ I

/-- Characterization of `IsTwoSidedIdealAddSubgroup` as a right ideal whose underlying subgroup is
normal in $(A, \cdot)$ (i.e., normal in $A^\circ$). -/
theorem isTwoSidedIdealAddSubgroup_iff_normal {I : AddSubgroup A} :
    IsTwoSidedIdealAddSubgroup I ↔
      ∃ h : IsRightIdealAddSubgroup I, (h.toLeftIdealSubgroup I).Normal := by
  constructor
  · rintro ⟨hR, hL⟩
    refine ⟨hR, ?_⟩
    have : LeftBrace.IsLeftIdeal (hR.toLeftIdealSubgroup I) :=
      hR.isLeftIdeal_toLeftIdealSubgroup I
    rw [LeftBrace.IsLeftIdeal.normal_iff_lambda_sub_mem]
    intro u hu a
    have hmem : juxt a u ∈ I := hL a hu
    rw [juxt_eq_star] at hmem
    exact hmem
  · rintro ⟨hR, hN⟩
    have : LeftBrace.IsLeftIdeal (hR.toLeftIdealSubgroup I) :=
      hR.isLeftIdeal_toLeftIdealSubgroup I
    refine ⟨hR, fun a {b} hb ↦ ?_⟩
    have hstar := (LeftBrace.IsLeftIdeal.normal_iff_lambda_sub_mem
      (hR.toLeftIdealSubgroup I)).mp hN b hb a
    rw [juxt_eq_star]
    exact hstar

/-- Every `LeftBrace.IsIdeal` induces a Kanrar--Rump two-sided ideal on its additive subgroup. -/
theorem isTwoSidedIdealAddSubgroup_of_isIdeal (I : Subgroup A) [hI : LeftBrace.IsIdeal I] :
    IsTwoSidedIdealAddSubgroup (LeftBrace.IsLeftIdeal.toAddSubgroup I) :=
  isTwoSidedIdealAddSubgroup_iff_normal.mpr ⟨isRightIdealAddSubgroup_of_isLeftIdeal I,
    by
      have heq : IsRightIdealAddSubgroup.toLeftIdealSubgroup
          (LeftBrace.IsLeftIdeal.toAddSubgroup I) (isRightIdealAddSubgroup_of_isLeftIdeal I) =
          I := by
        ext x; rfl
      rw [heq]; exact hI.toNormal⟩

/-- For any `LeftBrace.IsIdeal I`, $a' \circ b \in I \iff a - b \in I$. -/
theorem adjInv_circ_mem_iff_sub_mem (I : Subgroup A) [LeftBrace.IsIdeal I] (a b : A) :
    circ (adjInv a) b ∈ I ↔ a - b ∈ I := by
  rw [circ_eq_mul_swap, adjInv_eq_inv]
  have h1 : b * a⁻¹ ∈ I ↔ b⁻¹ * a ∈ I := by
    rw [← I.inv_mem_iff, mul_inv_rev, inv_inv]
    exact (inferInstance : I.Normal).mem_comm_iff
  rw [h1]
  have ha_sub : b⁻¹ * a ∈ I ↔ circ a (adjInv b) ∈ I := by rw [circ_eq_mul_swap, adjInv_eq_inv]
  rw [ha_sub]
  exact circ_adjInv_mem_iff_sub_mem (isRightIdealAddSubgroup_of_isLeftIdeal I) a b

/-- Convert a `LeftBraceHom` vanishing on `I` into a `LeftBraceHom` out of the quotient brace
`A ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I`. -/
def quotientLift {B : Type*} [LeftBrace B] (I : Subgroup A) [LeftBrace.IsLeftIdeal I] [I.Normal]
    (f : LeftBraceHom A B) (hf : ∀ a ∈ I, f a = 0) :
    LeftBraceHom (A ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) B where
  toFun := QuotientAddGroup.lift (LeftBrace.IsLeftIdeal.toAddSubgroup I) f.toAddMonoidHom hf
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _
  map_one' := f.map_one
  map_mul' x y := Quotient.inductionOn₂' x y fun a b ↦ f.map_mul a b

/-- Evaluation of `quotientLift` on `LeftBrace.Quotient.mk`. -/
@[simp, grind =] theorem quotientLift_mk {B : Type*} [LeftBrace B] (I : Subgroup A)
    [LeftBrace.IsLeftIdeal I] [I.Normal] (f : LeftBraceHom A B) (hf : ∀ a ∈ I, f a = 0)
    (a : A) : quotientLift I f hf (LeftBrace.Quotient.mk I a) = f a := rfl

/-- Uniqueness of `quotientLift`. -/
theorem quotientLift_unique {B : Type*} [LeftBrace B] (I : Subgroup A) [LeftBrace.IsLeftIdeal I]
    [I.Normal] (f : LeftBraceHom A B) (hf : ∀ a ∈ I, f a = 0)
    (g : LeftBraceHom (A ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) B)
    (hg : ∀ a : A, g (LeftBrace.Quotient.mk I a) = f a) : g = quotientLift I f hf :=
  DFunLike.ext g (quotientLift I f hf) fun x ↦ Quotient.inductionOn' x hg

end TwoSidedIdeals

section SocleBridge

variable {A : Type*} [LeftBrace A]

/-- Eq. (10): $a \in \mathrm{Soc}(A) \iff \forall b \in A,\, a \cdot b = b$ in the right-convention
cycle set of a left brace $A$. -/
theorem mem_socle_iff_forall_sigma {a : A} :
    a ∈ LeftBrace.socle A ↔ ∀ b : A, YangBaxter.CycleSet.sigma a b = b := by
  rw [← (LeftBrace.socle A).inv_mem_iff, LeftBrace.mem_socle_iff_lambda_apply]
  exact ⟨fun h b ↦ h b, fun h b ↦ h b⟩

/-- If $a \in \mathrm{Soc}(A)$, then $\sigma_a(b) = b$ for all $b \in A$. -/
theorem sigma_eq_self_of_mem_socle {a : A} (ha : a ∈ LeftBrace.socle A) (b : A) :
    YangBaxter.CycleSet.sigma a b = b :=
  mem_socle_iff_forall_sigma.mp ha b

/-- If $a \in \mathrm{Soc}(A)$, then $\sigma_a^{-1}(b) = b$ for all $b \in A$. -/
theorem sigma_symm_eq_self_of_mem_socle {a : A} (ha : a ∈ LeftBrace.socle A) (b : A) :
    (YangBaxter.CycleSet.sigma a).symm b = b :=
  LeftBrace.mem_socle_iff_lambda_apply.mp ha b

/-- If $a \in \mathrm{Soc}(A)$, then $a' = -a$. -/
theorem adjInv_eq_neg_of_mem_socle {a : A} (ha : a ∈ LeftBrace.socle A) : adjInv a = -a := by
  rw [adjInv_def, sigma_eq_self_of_mem_socle ha a]

/-- If $b \in \mathrm{Soc}(A)$, then $a b = 0$ for all $a \in A$. -/
theorem juxt_eq_zero_of_mem_socle (a : A) {b : A} (hb : b ∈ LeftBrace.socle A) :
    juxt a b = 0 := by
  rw [juxt_def, sigma_symm_eq_self_of_mem_socle hb a, sub_self]

/-- If $b \in \mathrm{Soc}(A)$, then $a \circ b = a + b$ for all $a \in A$. -/
theorem circ_eq_add_of_mem_socle (a : A) {b : A} (hb : b ∈ LeftBrace.socle A) :
    circ a b = a + b := by
  rw [circ_def, sigma_symm_eq_self_of_mem_socle hb a]

end SocleBridge

end MorphismsAndIdeals

end Papers.arxiv_2312_06691
