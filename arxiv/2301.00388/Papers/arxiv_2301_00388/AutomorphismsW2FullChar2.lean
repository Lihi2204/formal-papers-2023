module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2301_00388.AutomorphismsW2Full
public import Papers.arxiv_2301_00388.MultiplicationW2FullChar2

import all Papers.arxiv_2301_00388.AutomorphismsW2Full
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_00388.MultiplicationW2Full
import TauCeti.FieldTheory.Finite.Four

/-!
# Section 2.3 (Automorphisms of $W(2)$, Part 3): Characteristic $2$ Case ($2R = 0$)

Formalization of `main.tex` lines 1861–1955 (`\subsubsection{The
case $2R=0$.}`), proved under standard Lean axioms.

## Main declarations

- `w2FullChar2NlBasis`, `w2Full_char2_ideal_le_of_leftAnn`, `w2Full_char2_aut_map_ideal_eq_self`,
  `w2FullChar2AutToW2`: adapted basis, Lemma `\label{invIuno}`, invariance of $I$, quotient map.
- `w2FullChar2AutMat`, `w2FullChar2Aut`, `w2Full_char2_aut_rowMat_eq`, `w2Full_char2_aut_eq`:
  matrices $\Omega_{t,x,v,u}$ (`\eqref{nlhba}`) and automorphism classification when $2R = 0$.
- `w2FullChar2G1`, `w2FullChar2G2`, `w2FullChar2ConjRho`, `w2FullChar2Gamma1`,
  `w2FullChar2Gamma2`, `w2FullChar2Action`, `w2FullChar2ConjRho_comm_square`,
  `w2FullChar2AutEquivSemidirectProd`: $\mathrm{Aut}_R(W(2)_R) \simeq \mathrm{Aff}_2(R)
  \rtimes \mathrm{Aff}_2(R)$.
- `aff2SemidirectFunctor`, `autFunctorW2FullIsoChar2`: group scheme isomorphism over char $2$.
-/

public section

namespace Papers.arxiv_2301_00388

open Matrix NonAssocAlgebra

private lemma fin8_cases (k : Fin 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  fin_cases k <;> simp [Fin.ext_iff]
private lemma fin6_cases (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp [Fin.ext_iff]
private lemma fin8_cases_6 (k : Fin 8) : (∃ i : Fin 6, Fin.castAdd 2 i = k) ∨ k = 6 ∨ k = 7 :=
  if hk : k.1 < 6 then Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩ else Or.inr (by omega)
private lemma castAdd_ne_six (i : Fin 6) : Fin.castAdd 2 i ≠ 6 :=
  Fin.ext_iff.not.mpr (by simp; omega)
private lemma castAdd_ne_seven (i : Fin 6) : Fin.castAdd 2 i ≠ 7 :=
  Fin.ext_iff.not.mpr (by simp; omega)
private lemma w2Full_aut_map_add {A : Type*} [CommRing A] (φ : NonUnitalAlgAut A (W2Full A))
    (a b : W2Full A) : φ (a + b) = φ a + φ b := by rw [← NonUnitalAlgAut.coe_toEquiv φ, map_add]

/-! ### 1. Adapted basis, Lemma `\label{invIuno}`, and quotient reduction -/

section BasisAndQuotient

variable (R : Type*) [CommRing R]

/-- Adapted basis `(e₀, e₁, e₂, e₃, e₄, e₅, e₅+e₆, e₄+e₇)` (1-based
`{e₁..e₆, e₆+e₇, e₅+e₈}`, matching `main.tex:1864`) of `W2Full R`. -/
noncomputable def w2FullChar2NlBasis : Module.Basis (Fin 8) R (W2Full R) :=
  (w2FullBasis R).map
    { toFun := fun a ↦ ⟨fun i ↦ if i = 4 then a.toFun 4 + a.toFun 7
        else if i = 5 then a.toFun 5 + a.toFun 6 else a.toFun i⟩
      invFun := fun b ↦ ⟨fun i ↦ if i = 4 then b.toFun 4 - b.toFun 7
        else if i = 5 then b.toFun 5 - b.toFun 6 else b.toFun i⟩
      left_inv := fun _ ↦ by ext k; fin_cases k <;> simp
      right_inv := fun _ ↦ by ext k; fin_cases k <;> simp
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring }

variable {R}

theorem w2FullChar2NlBasis_apply (i : Fin 8) :
    w2FullChar2NlBasis R i = if i = 6 then w2FullBasis R 5 + w2FullBasis R 6
      else if i = 7 then w2FullBasis R 4 + w2FullBasis R 7 else w2FullBasis R i := by
  rcases fin8_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply w2Full_ext8 <;> simp [w2FullChar2NlBasis]

@[simp] theorem w2FullChar2NlBasis_repr (x : W2Full R) (i : Fin 8) :
    (w2FullChar2NlBasis R).repr x i = if i = 4 then x.toFun 4 - x.toFun 7
      else if i = 5 then x.toFun 5 - x.toFun 6 else x.toFun i := by
  rcases fin8_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [w2FullChar2NlBasis]

theorem w2FullChar2Ideal_eq_span_nl67 :
    w2FullChar2Ideal R = Submodule.span R {w2FullChar2NlBasis R 6, w2FullChar2NlBasis R 7} := by
  rw [w2FullChar2Ideal_def, w2FullChar2NlBasis_apply 6, w2FullChar2NlBasis_apply 7]
  simp [Set.pair_comm]

theorem w2FullChar2Nl_rowMat_coord (θ : NonUnitalAlgAut R (W2Full R)) (i j : Fin 8) :
    (θ (w2FullChar2NlBasis R i)).toFun j =
      if j = 4 then θ.rowMat (w2FullChar2NlBasis R) i 4 + θ.rowMat (w2FullChar2NlBasis R) i 7
      else if j = 5 then θ.rowMat (w2FullChar2NlBasis R) i 5 + θ.rowMat (w2FullChar2NlBasis R) i 6
      else θ.rowMat (w2FullChar2NlBasis R) i j := by
  rcases fin8_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [NonUnitalAlgAut.rowMat_apply]

private lemma mem_w2FullChar2Ideal_iff_nlRepr (x : W2Full R) :
    x ∈ w2FullChar2Ideal R ↔
      ∀ i : Fin 6, (w2FullChar2NlBasis R).repr x (Fin.castAdd 2 i) = 0 := by
  rw [mem_w2FullChar2Ideal_iff]; constructor
  · rintro ⟨h0, h1, h2c, h3, h47, h56⟩ i; fin_cases i <;> simp [h0, h1, h2c, h3, h47, h56]
  · intro h; have h4 := h 4; have h5 := h 5
    simp only [Fin.reduceCastAdd, w2FullChar2NlBasis_repr, Fin.reduceEq, ↓reduceIte] at h4 h5
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2, by simpa using h 3,
      sub_eq_zero.mp h4, sub_eq_zero.mp h5⟩

/-- Generalized Lemma `\label{invIuno}` (`main.tex:1866–1881`): over any commutative ring `R`
with `(2 : R) = 0`, every left ideal `J` satisfying `J * W(2)_R = 0` is contained in
`w2FullChar2Ideal R`. -/
theorem w2Full_char2_ideal_le_of_leftAnn (h2 : (2 : R) = 0) {J : Submodule R (W2Full R)}
    (hJ : IsLeftIdealSubmodule R J) (hann : ∀ x ∈ J, ∀ y : W2Full R, x * y = 0) :
    J ≤ w2FullChar2Ideal R := by
  intro x hx
  have hneg : ∀ a : R, -a = a := fun a ↦ by linear_combination -a * h2
  have h3 : (3 : R) = 1 := by linear_combination h2
  obtain ⟨hx1, hx0', hx2, hx7'⟩ :=
    (mem_w2FullLeftAnnihilator_iff_coords x).mp (mem_w2FullLeftAnnihilator_iff.mpr (hann x hx))
  let y := w2FullBasis R 1 * x
  obtain ⟨_, _, hy2, hy7⟩ := (mem_w2FullLeftAnnihilator_iff_coords y).mp
    (mem_w2FullLeftAnnihilator_iff.mpr (hann y (hJ (w2FullBasis R 1) x hx)))
  have hx56 : x.toFun 5 = x.toFun 6 := by
    rw [show y.toFun 7 = x.toFun 6 by simp [y],
      show y.toFun 4 = x.toFun 5 by simp [y, hneg], h3, one_mul, hneg] at hy7; exact hy7.symm
  exact (mem_w2FullChar2Ideal_iff x).mpr
    ⟨by rw [hx0', h2, zero_mul, neg_zero], hx1,
     by rw [hx2, hx56]; linear_combination x.toFun 6 * h2,
     by simpa [y] using hy2, Eq.symm (by rw [hx7', h3, one_mul, hneg]), hx56⟩

/-- When `(2 : R) = 0`, every automorphism of `W2Full R` maps `w2FullChar2Ideal R` onto itself. -/
theorem w2Full_char2_aut_map_ideal_eq_self (h2 : (2 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap
      (w2FullChar2Ideal R) = w2FullChar2Ideal R := by
  have hle : ∀ ψ : NonUnitalAlgAut R (W2Full R), Submodule.map
      (NonAssocAlgebra.toLinearEquiv ψ.toEquiv).toLinearMap (w2FullChar2Ideal R) ≤
      w2FullChar2Ideal R := fun ψ ↦
    w2Full_char2_ideal_le_of_leftAnn h2
      (fun a _ hz ↦ by rcases Submodule.mem_map.mp hz with ⟨x, hx, rfl⟩
                       exact Submodule.mem_map.mpr ⟨ψ⁻¹ a * x,
                         (w2FullChar2Ideal_isTwoSidedIdeal h2).1 (ψ⁻¹ a) x hx,
                         by simp [aut_map_mul]⟩)
      (fun _ hz y ↦ by rcases Submodule.mem_map.mp hz with ⟨x, hx, rfl⟩; change ψ x * y = 0
                       rw [← ψ.apply_inv_apply y, ← aut_map_mul,
                         w2FullChar2Ideal_subset_leftAnn h2 hx, aut_map_zero])
  exact le_antisymm (hle θ) fun x hx ↦ Submodule.mem_map.mpr
    ⟨θ⁻¹ x, hle θ⁻¹ (Submodule.mem_map.mpr ⟨x, hx, rfl⟩), θ.apply_inv_apply x⟩

@[simp] theorem w2Full_char2_aut_mem_ideal_iff (h2 : (2 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) {x : W2Full R} :
    θ x ∈ w2FullChar2Ideal R ↔ x ∈ w2FullChar2Ideal R :=
  ⟨fun hx ↦ by simpa using
      (w2Full_char2_aut_map_ideal_eq_self h2 θ⁻¹).le (Submodule.mem_map.mpr ⟨θ x, hx, rfl⟩),
   fun hx ↦ (w2Full_char2_aut_map_ideal_eq_self h2 θ).le (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)⟩

private lemma w2FullChar2QuotHom_comp_aut_section (h2 : (2 : R) = 0)
    (ψ : NonUnitalAlgAut R (W2Full R)) (x : W2Full R) :
    w2FullChar2QuotHom h2 (ψ (w2ToW2Full R (w2FullChar2QuotHom h2 x))) =
      w2FullChar2QuotHom h2 (ψ x) := by
  have hψ := (w2Full_char2_aut_mem_ideal_iff h2 ψ).mpr
    (show w2ToW2Full R (w2FullChar2QuotHom h2 x) - x ∈ w2FullChar2Ideal R by
      rw [← w2FullChar2QuotHom_eq_zero_iff h2, map_sub, w2FullChar2QuotHom_w2ToW2Full, sub_self])
  rwa [← w2FullChar2QuotHom_eq_zero_iff h2, ← NonUnitalAlgAut.coe_toEquiv ψ, map_sub,
    NonUnitalAlgAut.coe_toEquiv, map_sub, sub_eq_zero] at hψ

/-- When `(2 : R) = 0`, quotienting modulo `w2FullChar2Ideal R` induces a group homomorphism
`NonUnitalAlgAut R (W2Full R) →* NonUnitalAlgAut R (W2 R)`. -/
noncomputable def w2FullChar2AutToW2 (h2 : (2 : R) = 0) :
    NonUnitalAlgAut R (W2Full R) →* NonUnitalAlgAut R (W2 R) where
  toFun θ :=
    ⟨{ toFun := fun y ↦ w2FullChar2QuotHom h2 (θ (w2ToW2Full R y))
       invFun := fun y ↦ w2FullChar2QuotHom h2 (θ⁻¹ (w2ToW2Full R y))
       left_inv := fun _ ↦ by dsimp only; rw [w2FullChar2QuotHom_comp_aut_section h2 θ⁻¹,
         θ.inv_apply_apply, w2FullChar2QuotHom_w2ToW2Full]
       right_inv := fun _ ↦ by dsimp only; rw [w2FullChar2QuotHom_comp_aut_section h2 θ,
         θ.apply_inv_apply, w2FullChar2QuotHom_w2ToW2Full]
       map_mul' := fun _ _ ↦ by rw [map_mul, aut_map_mul, map_mul]
       map_add' := fun _ _ ↦ by rw [map_add (w2ToW2Full R), ← NonUnitalAlgAut.coe_toEquiv θ,
         map_add θ.toEquiv, NonUnitalAlgAut.coe_toEquiv, map_add (w2FullChar2QuotHom h2)]
       map_smul' := fun _ _ ↦ by rw [map_smul, aut_map_smul, map_smul] }⟩
  map_one' := NonUnitalAlgAut.ext (NonUnitalAlgEquiv.ext fun y ↦ by
    change w2FullChar2QuotHom h2 ((1 : NonUnitalAlgAut R (W2Full R)) (w2ToW2Full R y)) = y; simp)
  map_mul' θ₁ θ₂ := NonUnitalAlgAut.ext (NonUnitalAlgEquiv.ext fun y ↦ by
    change w2FullChar2QuotHom h2 ((θ₁ * θ₂) (w2ToW2Full R y)) =
      w2FullChar2QuotHom h2 (θ₁ (w2ToW2Full R (w2FullChar2QuotHom h2 (θ₂ (w2ToW2Full R y)))))
    rw [NonUnitalAlgAut.mul_apply, w2FullChar2QuotHom_comp_aut_section h2 θ₁])

@[simp] theorem w2FullChar2AutToW2_quot (h2 : (2 : R) = 0) (θ : NonUnitalAlgAut R (W2Full R))
    (x : W2Full R) :
    w2FullChar2AutToW2 h2 θ (w2FullChar2QuotHom h2 x) = w2FullChar2QuotHom h2 (θ x) :=
  w2FullChar2QuotHom_comp_aut_section h2 θ x

theorem w2FullChar2AutToW2_rowMat (h2 : (2 : R) = 0) (θ : NonUnitalAlgAut R (W2Full R))
    (i j : Fin 6) : (w2FullChar2AutToW2 h2 θ).rowMat (w2Basis R) i j =
      θ.rowMat (w2FullChar2NlBasis R) (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  rw [NonUnitalAlgAut.rowMat_apply, w2Basis_repr]
  change (w2FullChar2QuotHom h2 (θ (w2ToW2Full R (w2Basis R i)))).toFun j = _
  rw [show w2ToW2Full R (w2Basis R i) = w2FullChar2NlBasis R (Fin.castAdd 2 i) by
    rw [w2ToW2Full_basis]
    rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [w2FullChar2NlBasis_apply]]
  have hc := w2FullChar2Nl_rowMat_coord θ (Fin.castAdd 2 i)
  rcases fin6_cases j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Fin.reduceCastAdd, w2FullChar2QuotHom_apply, Fin.reduceEq, ↓reduceIte, hc]
  · linear_combination θ.rowMat (w2FullChar2NlBasis R) (Fin.castAdd 2 i) 7 * h2
  · linear_combination θ.rowMat (w2FullChar2NlBasis R) (Fin.castAdd 2 i) 6 * h2

theorem w2FullChar2AutToW2_rowMat_eq (h2 : (2 : R) = 0) (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃! p : R × Rˣ, (w2FullChar2AutToW2 h2 θ).rowMat (w2Basis R) = w2AutMat R p.1 p.2 :=
  w2Aut_rowMat_eq_w2AutMat
    (fun r hr ↦ by linear_combination hr - r * h2) (w2FullChar2AutToW2 h2 θ)

end BasisAndQuotient

/-! ### 2. Explicit $8 \times 8$ matrices `\eqref{nlhba}` and classification when $2R = 0$ -/

section AutMatricesChar2

/-- The $8 \times 8$ row-convention automorphism matrix $\Omega_{t,x,v,u}$ of `\eqref{nlhba}`
relative to `w2FullChar2NlBasis R`. -/
def w2FullChar2AutMat (R : Type*) [CommRing R] (t : Rˣ) (x : R) (v : Rˣ) (u : R) :
    Matrix (Fin 8) (Fin 8) R := Matrix.of fun i j ↦
  if i = 0 then if j = 0 then 1 else if j = 3 then (t : R) ^ 2 * x ^ 2 else 0
  else if i = 1 then if j = 0 then x else if j = 1 then ((t⁻¹ : Rˣ) : R)
    else if j = 2 then (t : R) * x ^ 2 else if j = 3 then (t : R) ^ 2 * x ^ 3 else 0
  else if i = 2 then if j = 2 then (t : R) else if j = 3 then (t : R) ^ 2 * x else 0
  else if i = 3 then if j = 3 then (t : R) ^ 2 else 0
  else if i = 4 then if j = 4 then 1 else if j = 5 then (t : R) * x
    else if j = 6 then u * (t : R) * x else if j = 7 then u else 0
  else if i = 5 then if j = 5 then (t : R) else if j = 6 then u * (t : R) else 0
  else if i = 6 then if j = 6 then (v : R) else 0
  else if j = 6 then (v : R) * x else if j = 7 then (v : R) * ((t⁻¹ : Rˣ) : R) else 0

theorem w2FullChar2AutMat_def (R : Type*) [CommRing R] (t : Rˣ) (x : R) (v : Rˣ) (u : R) :
    w2FullChar2AutMat R t x v u = Matrix.of (fun i j ↦ w2FullChar2AutMat R t x v u i j) := (rfl)

@[simp] theorem w2FullChar2AutMat_apply {R : Type*} [CommRing R] (t : Rˣ) (x : R) (v : Rˣ)
    (u : R) (i j : Fin 8) : w2FullChar2AutMat R t x v u i j =
      if i = 0 then if j = 0 then 1 else if j = 3 then (t : R) ^ 2 * x ^ 2 else 0
      else if i = 1 then if j = 0 then x else if j = 1 then ((t⁻¹ : Rˣ) : R)
        else if j = 2 then (t : R) * x ^ 2 else if j = 3 then (t : R) ^ 2 * x ^ 3 else 0
      else if i = 2 then if j = 2 then (t : R) else if j = 3 then (t : R) ^ 2 * x else 0
      else if i = 3 then if j = 3 then (t : R) ^ 2 else 0
      else if i = 4 then if j = 4 then 1 else if j = 5 then (t : R) * x
        else if j = 6 then u * (t : R) * x else if j = 7 then u else 0
      else if i = 5 then if j = 5 then (t : R) else if j = 6 then u * (t : R) else 0
      else if i = 6 then if j = 6 then (v : R) else 0
      else if j = 6 then (v : R) * x else if j = 7 then (v : R) * ((t⁻¹ : Rˣ) : R) else 0 := (rfl)

@[simp] theorem w2FullChar2AutMat_one (R : Type*) [CommRing R] :
    w2FullChar2AutMat R 1 0 1 0 = 1 := by
  ext i j; rcases fin8_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases fin8_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private lemma w2FullChar2AutMat_castAdd {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t : Rˣ) (x : R) (v : Rˣ) (u : R) (i j : Fin 6) :
    w2FullChar2AutMat R t x v u (Fin.castAdd 2 i) (Fin.castAdd 2 j) = w2AutMat R x t i j := by
  have h3 : (3 : R) = 1 := by linear_combination h2
  have hneg : ∀ a : R, -a = a := fun a ↦ by linear_combination -a * h2
  rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases fin6_cases j with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [w2AutMat_apply, h2, h3, hneg]

theorem w2FullChar2AutMat_mul {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t t' : Rˣ) (x x' : R) (v v' : Rˣ) (u u' : R) :
    w2FullChar2AutMat R t x v u * w2FullChar2AutMat R t' x' v' u' =
      w2FullChar2AutMat R (t * t') (x + x' * ((t⁻¹ : Rˣ) : R)) (v * v')
        (u' + u * (v' : R) * ((t'⁻¹ : Rˣ) : R)) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add (a := 6) (b := 2), Fin.sum_univ_two]
  change (∑ k : Fin 6, _ + (_ * w2FullChar2AutMat R t' x' v' u' 6 j +
    _ * w2FullChar2AutMat R t' x' v' u' 7 j)) = _
  rcases fin8_cases_6 i with ⟨i₀, rfl⟩ | rfl | rfl <;>
    rcases fin8_cases_6 j with ⟨j₀, rfl⟩ | rfl | rfl
  · have h6' : ∀ a : Fin 6, w2FullChar2AutMat R t' x' v' u' 6 (Fin.castAdd 2 a) = 0 :=
      fun a ↦ by fin_cases a <;> simp
    have h7' : ∀ a : Fin 6, w2FullChar2AutMat R t' x' v' u' 7 (Fin.castAdd 2 a) = 0 :=
      fun a ↦ by fin_cases a <;> simp
    simp only [h6', h7', mul_zero, add_zero, w2FullChar2AutMat_castAdd h2]
    rw [← Matrix.mul_apply, w2AutMat_mul]
  · rcases fin6_cases i₀ with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Fin.sum_univ_six, Units.val_mul]
    · linear_combination -(u' * (t' : R) * x' + u * (v' : R) * x') * Units.mul_inv t -
        (u * (v' : R) * (t : R) * x +
          u * (v' : R) * x' * (t : R) * ((t⁻¹ : Rˣ) : R)) * Units.mul_inv t'
    · linear_combination -(u * (t : R) * (v' : R)) * Units.mul_inv t'
  · rcases fin6_cases i₀ with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Fin.sum_univ_six]; ring
  · simp [castAdd_ne_six]
  · simp [Fin.sum_univ_six, Units.val_mul]
  · simp [Fin.sum_univ_six]
  · simp [castAdd_ne_six, castAdd_ne_seven]
  · simp [Fin.sum_univ_six, Units.val_mul]; ring
  · simp [Fin.sum_univ_six, Units.val_mul, _root_.mul_inv_rev]; ring

theorem w2FullChar2AutMat_mul_inv {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t : Rˣ) (x : R) (v : Rˣ) (u : R) : w2FullChar2AutMat R t x v u *
      w2FullChar2AutMat R t⁻¹ ((t : R) * x) v⁻¹ ((t : R) * u * ((v⁻¹ : Rˣ) : R)) = 1 := by
  rw [w2FullChar2AutMat_mul h2, mul_inv_cancel, mul_inv_cancel]; simp only [inv_inv]
  rw [show x + (t : R) * x * ((t⁻¹ : Rˣ) : R) = 0 by
      linear_combination x * h2 + x * Units.mul_inv t,
    show (t : R) * u * ((v⁻¹ : Rˣ) : R) + u * ((v⁻¹ : Rˣ) : R) * (t : R) = 0 by
      linear_combination (t : R) * u * ((v⁻¹ : Rˣ) : R) * h2, w2FullChar2AutMat_one]

theorem w2FullChar2AutMat_inv_mul {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t : Rˣ) (x : R) (v : Rˣ) (u : R) :
    w2FullChar2AutMat R t⁻¹ ((t : R) * x) v⁻¹ ((t : R) * u * ((v⁻¹ : Rˣ) : R)) *
        w2FullChar2AutMat R t x v u = 1 := by
  rw [w2FullChar2AutMat_mul h2, inv_mul_cancel, inv_mul_cancel]; simp only [inv_inv]
  rw [show (t : R) * x + x * (t : R) = 0 by linear_combination (t : R) * x * h2,
    show u + (t : R) * u * ((v⁻¹ : Rˣ) : R) * (v : R) * ((t⁻¹ : Rˣ) : R) = 0 by
      linear_combination
        u * h2 + u * Units.mul_inv v + u * ((v⁻¹ : Rˣ) : R) * (v : R) * Units.mul_inv t,
    w2FullChar2AutMat_one]

private noncomputable def w2FullChar2NlRowLin {R : Type*} [CommRing R]
    (M : Matrix (Fin 8) (Fin 8) R) : W2Full R →ₗ[R] W2Full R :=
  (w2FullChar2NlBasis R).constr R fun i ↦ ∑ j : Fin 8, M i j • w2FullChar2NlBasis R j
private lemma w2FullChar2NlRowLin_repr {R : Type*} [CommRing R]
    (M : Matrix (Fin 8) (Fin 8) R) (z : W2Full R) (k : Fin 8) :
    (w2FullChar2NlBasis R).repr (w2FullChar2NlRowLin M z) k =
      ∑ i : Fin 8, (w2FullChar2NlBasis R).repr z i * M i k := by
  conv_lhs => rw [← (w2FullChar2NlBasis R).sum_repr z]
  simp only [map_sum, map_smul, w2FullChar2NlRowLin, Module.Basis.constr_basis,
    Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma w2FullChar2NlRowLin_one {R : Type*} [CommRing R] (z : W2Full R) :
    w2FullChar2NlRowLin (1 : Matrix (Fin 8) (Fin 8) R) z = z := by
  apply (w2FullChar2NlBasis R).repr.injective; ext k
  rw [w2FullChar2NlRowLin_repr]; simp [Matrix.one_apply]
private lemma w2FullChar2NlRowLin_comp {R : Type*} [CommRing R]
    (M N : Matrix (Fin 8) (Fin 8) R) (z : W2Full R) :
    w2FullChar2NlRowLin M (w2FullChar2NlRowLin N z) = w2FullChar2NlRowLin (N * M) z := by
  apply (w2FullChar2NlBasis R).repr.injective; ext k
  simp only [w2FullChar2NlRowLin_repr, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma w2Full_char2_mul_nlRepr {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (a b : W2Full R) (k : Fin 8) :
    (w2FullChar2NlBasis R).repr (a * b) k =
      let ra := (w2FullChar2NlBasis R).repr a; let rb := (w2FullChar2NlBasis R).repr b
      if k = 0 then ra 0 * rb 0 + (ra 2 + ra 5) * rb 1
      else if k = 1 then (ra 0 + ra 4) * rb 1 + ra 1 * rb 0
      else if k = 2 then (ra 0 + ra 4) * rb 2 + ra 1 * rb 3
      else if k = 3 then ra 0 * rb 3 + (ra 2 + ra 5) * rb 2
      else if k = 4 then ra 0 * rb 4 + ra 1 * rb 5
      else if k = 5 then (ra 0 + ra 4) * rb 5 + (ra 2 + ra 5) * rb 4
      else if k = 6 then (ra 0 + ra 4) * rb 6 + (ra 2 + ra 5) * rb 7
      else ra 0 * rb 7 + ra 1 * rb 6 := by
  have hneg : ∀ r : R, -r = r := fun r ↦ by linear_combination -r * h2
  have h3 : (3 : R) = 1 := by linear_combination h2
  rcases fin8_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [w2FullChar2NlBasis_repr, Fin.reduceEq, ↓reduceIte, W2Full.mul_toFun_zero,
      W2Full.mul_toFun_one, W2Full.mul_toFun_two, W2Full.mul_toFun_three, W2Full.mul_toFun_four,
      W2Full.mul_toFun_five, W2Full.mul_toFun_six, W2Full.mul_toFun_seven, h2, h3, hneg,
      sub_eq_add_neg, zero_mul, one_mul] <;> ring

private noncomputable def w2FullChar2Factor2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (v : Rˣ) (u : R) : NonUnitalAlgAut R (W2Full R) :=
  ⟨{ toFun := w2FullChar2NlRowLin (w2FullChar2AutMat R 1 0 v u)
     invFun := w2FullChar2NlRowLin (w2FullChar2AutMat R 1 0 v⁻¹ (u * ((v⁻¹ : Rˣ) : R)))
     left_inv := fun _ ↦ by
       rw [w2FullChar2NlRowLin_comp, show w2FullChar2AutMat R 1 0 v u * w2FullChar2AutMat R 1 0
         v⁻¹ (u * ((v⁻¹ : Rˣ) : R)) = 1 by simpa using w2FullChar2AutMat_mul_inv h2 1 0 v u,
         w2FullChar2NlRowLin_one]
     right_inv := fun _ ↦ by
       rw [w2FullChar2NlRowLin_comp, show w2FullChar2AutMat R 1 0 v⁻¹ (u * ((v⁻¹ : Rˣ) : R)) *
         w2FullChar2AutMat R 1 0 v u = 1 by simpa using w2FullChar2AutMat_inv_mul h2 1 0 v u,
         w2FullChar2NlRowLin_one]
     map_add' := (w2FullChar2NlRowLin _).map_add, map_smul' := (w2FullChar2NlRowLin _).map_smul
     map_mul' := fun a b ↦ by
       apply (w2FullChar2NlBasis R).repr.injective; ext k
       simp only [w2FullChar2NlRowLin_repr, w2Full_char2_mul_nlRepr h2, Fin.sum_univ_eight]
       rcases fin8_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
         simp only [w2FullChar2AutMat_apply, Fin.reduceEq, ↓reduceIte, Units.val_one, inv_one,
           mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
           add_zero, zero_add, mul_one, one_pow] <;> ring_nf }⟩
private lemma w2FullChar2Factor2_rowMat {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (v : Rˣ) (u : R) :
    (w2FullChar2Factor2 h2 v u).rowMat (w2FullChar2NlBasis R) = w2FullChar2AutMat R 1 0 v u := by
  ext i j; rw [NonUnitalAlgAut.rowMat_apply]
  change (w2FullChar2NlBasis R).repr (w2FullChar2NlRowLin _ (w2FullChar2NlBasis R i)) j = _
  rw [w2FullChar2NlRowLin_repr, Module.Basis.repr_self]
  simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
private lemma w2FullAut_nlRowMat {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x : R) (t : Rˣ) :
    (w2FullAut R x t).rowMat (w2FullChar2NlBasis R) = w2FullChar2AutMat R t x t 0 := by
  have hneg : ∀ r : R, -r = r := fun r ↦ by linear_combination -r * h2
  have h3 : (3 : R) = 1 := by linear_combination h2
  ext i j; rw [NonUnitalAlgAut.rowMat_apply, w2FullChar2NlBasis_repr]
  rcases fin8_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases fin8_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [w2FullChar2NlBasis_apply, w2Full_aut_map_add, w2FullAut_toFun, Fin.sum_univ_eight,
      w2AutMat_apply, h2, h3, hneg, sub_eq_add_neg]

/-- The automorphism `w2FullChar2Aut R h2 t x v u : NonUnitalAlgAut R (W2Full R)` whose row
matrix relative to `w2FullChar2NlBasis R` is `w2FullChar2AutMat R t x v u`. -/
noncomputable def w2FullChar2Aut (R : Type*) [CommRing R] (h2 : (2 : R) = 0)
    (t : Rˣ) (x : R) (v : Rˣ) (u : R) : NonUnitalAlgAut R (W2Full R) :=
  w2FullChar2Factor2 h2 (v * t⁻¹) u * w2FullAut R x t

@[simp] theorem w2FullChar2Aut_rowMat {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t : Rˣ) (x : R) (v : Rˣ) (u : R) :
    (w2FullChar2Aut R h2 t x v u).rowMat (w2FullChar2NlBasis R) =
      w2FullChar2AutMat R t x v u := by
  rw [w2FullChar2Aut, NonUnitalAlgAut.rowMat_mul, w2FullAut_nlRowMat h2,
    w2FullChar2Factor2_rowMat, w2FullChar2AutMat_mul h2]
  simp only [mul_one, zero_mul, add_zero, inv_one, Units.val_one]; congr 1; simp
theorem w2FullChar2Aut_one (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    w2FullChar2Aut R h2 1 0 1 0 = 1 :=
  NonUnitalAlgAut.rowMat_inj (w2FullChar2NlBasis R)
    (by rw [w2FullChar2Aut_rowMat, w2FullChar2AutMat_one, NonUnitalAlgAut.rowMat_one])
theorem w2FullChar2Aut_mul {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t t' : Rˣ) (x x' : R) (v v' : Rˣ) (u u' : R) :
    w2FullChar2Aut R h2 t x v u * w2FullChar2Aut R h2 t' x' v' u' =
      w2FullChar2Aut R h2 (t * t') (x' + x * ((t'⁻¹ : Rˣ) : R)) (v * v')
        (u + u' * (v : R) * ((t⁻¹ : Rˣ) : R)) :=
  NonUnitalAlgAut.rowMat_inj (w2FullChar2NlBasis R) (by
    rw [NonUnitalAlgAut.rowMat_mul, w2FullChar2Aut_rowMat, w2FullChar2Aut_rowMat,
      w2FullChar2Aut_rowMat, w2FullChar2AutMat_mul h2, mul_comm t' t, mul_comm v' v])
theorem w2FullChar2Aut_inv {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t : Rˣ) (x : R) (v : Rˣ) (u : R) :
    (w2FullChar2Aut R h2 t x v u)⁻¹ =
      w2FullChar2Aut R h2 t⁻¹ ((t : R) * x) v⁻¹ ((t : R) * u * ((v⁻¹ : Rˣ) : R)) :=
  inv_eq_of_mul_eq_one_left (NonUnitalAlgAut.rowMat_inj (w2FullChar2NlBasis R) (by
    rw [NonUnitalAlgAut.rowMat_mul, w2FullChar2Aut_rowMat, w2FullChar2Aut_rowMat,
      NonUnitalAlgAut.rowMat_one, w2FullChar2AutMat_mul_inv h2]))

private lemma w2FullChar2NlBasis_mul_eq {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    let b := w2FullChar2NlBasis R
    (b 4 * b 1 = b 1) ∧ (b 2 * b 1 = b 0) ∧ (b 1 * b 0 = b 1) ∧ (b 4 * b 2 = b 2) ∧
    (b 2 * b 2 = b 3) ∧ (b 1 * b 3 = b 2) ∧ (b 4 * b 4 = 0) ∧ (b 2 * b 4 = b 5) ∧
    (b 2 * b 6 = 0) ∧ (b 2 * b 7 = b 6) ∧ (b 4 * b 7 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply (w2FullChar2NlBasis R).repr.injective <;> ext k <;>
    rcases fin8_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [w2Full_char2_mul_nlRepr h2]

/-- Lemma `\label{nlhba}` (`main.tex:1889–1927`): when `(2 : R) = 0`, every automorphism
`θ : NonUnitalAlgAut R (W2Full R)` has row matrix `w2FullChar2AutMat R t x v u` relative to
`w2FullChar2NlBasis R` for a unique `((t, x), (v, u)) : (Rˣ × R) × (Rˣ × R)`. -/
theorem w2Full_char2_aut_rowMat_eq {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃! p : (Rˣ × R) × (Rˣ × R),
      θ.rowMat (w2FullChar2NlBasis R) = w2FullChar2AutMat R p.1.1 p.1.2 p.2.1 p.2.2 := by
  set M := θ.rowMat (w2FullChar2NlBasis R)
  obtain ⟨⟨x, t⟩, hsub, _⟩ := w2FullChar2AutToW2_rowMat_eq h2 θ
  have hu : ∀ i j : Fin 6, M (Fin.castAdd 2 i) (Fin.castAdd 2 j) = w2AutMat R x t i j :=
    fun i j ↦ by dsimp [M]; rw [← w2FullChar2AutToW2_rowMat h2 θ i j, hsub]
  have hlower : ∀ (i : Fin 2) (j : Fin 6), M (Fin.natAdd 6 i) (Fin.castAdd 2 j) = 0 := by
    intro i j; dsimp only [M]; rw [NonUnitalAlgAut.rowMat_apply]
    exact (mem_w2FullChar2Ideal_iff_nlRepr _).mp ((w2Full_char2_aut_mem_ideal_iff h2 θ).mpr <| by
      rw [w2FullChar2Ideal_eq_span_nl67]; fin_cases i <;> exact Submodule.subset_span (by simp)) j
  have hrepr (i j : Fin 8) : (w2FullChar2NlBasis R).repr (θ (w2FullChar2NlBasis R i)) j = M i j :=
    (NonUnitalAlgAut.rowMat_apply (w2FullChar2NlBasis R) θ i j).symm
  have hb6 : ∀ (i j : Fin 8) (z : W2Full R), w2FullChar2NlBasis R i * w2FullChar2NlBasis R j = z →
      (M i 0 + M i 4) * M j 6 + (M i 2 + M i 5) * M j 7 =
        (w2FullChar2NlBasis R).repr (θ z) 6 := fun i j z hz ↦ by
    have h := congrArg (fun w : W2Full R ↦ (w2FullChar2NlBasis R).repr w 6)
      (aut_map_mul θ (w2FullChar2NlBasis R i) (w2FullChar2NlBasis R j))
    rw [hz, w2Full_char2_mul_nlRepr h2] at h; simpa [hrepr] using h.symm
  have hb6' : ∀ {i j r : Fin 8},
      w2FullChar2NlBasis R i * w2FullChar2NlBasis R j = w2FullChar2NlBasis R r →
      (M i 0 + M i 4) * M j 6 + (M i 2 + M i 5) * M j 7 = M r 6 :=
    fun hz ↦ by simpa [hrepr] using hb6 _ _ _ hz
  have hb6z : ∀ {i j : Fin 8}, w2FullChar2NlBasis R i * w2FullChar2NlBasis R j = 0 →
      (M i 0 + M i 4) * M j 6 + (M i 2 + M i 5) * M j 7 = 0 :=
    fun hz ↦ by simpa [aut_map_zero] using hb6 _ _ _ hz
  have hb7' : ∀ {i j r : Fin 8},
      w2FullChar2NlBasis R i * w2FullChar2NlBasis R j = w2FullChar2NlBasis R r →
      M i 0 * M j 7 + M i 1 * M j 6 = M r 7 := fun {i j r} hz ↦ by
    have h := congrArg (fun w : W2Full R ↦ (w2FullChar2NlBasis R).repr w 7)
      (aut_map_mul θ (w2FullChar2NlBasis R i) (w2FullChar2NlBasis R j))
    rw [hz, w2Full_char2_mul_nlRepr h2] at h; simpa [hrepr] using h.symm
  have hneg : ∀ r : R, -r = r := fun r ↦ by linear_combination -r * h2
  obtain ⟨h14, h15, h20, h21, h24, h25, h40, h41, h42⟩ :
      M 1 4 = 0 ∧ M 1 5 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 4 = 0 ∧ M 2 5 = 0 ∧
        M 4 0 = 0 ∧ M 4 1 = 0 ∧ M 4 2 = 0 :=
    ⟨by simpa [w2AutMat_apply] using hu 1 4, by simpa [w2AutMat_apply] using hu 1 5,
     by simpa [w2AutMat_apply] using hu 2 0, by simpa [w2AutMat_apply] using hu 2 1,
     by simpa [w2AutMat_apply] using hu 2 4, by simpa [w2AutMat_apply] using hu 2 5,
     by simpa [w2AutMat_apply] using hu 4 0, by simpa [w2AutMat_apply] using hu 4 1,
     by simpa [w2AutMat_apply] using hu 4 2⟩
  have h10 : M 1 0 = x := by simpa [w2AutMat_apply] using hu 1 0
  have h12 : M 1 2 = (t : R) * x ^ 2 := by simpa [w2AutMat_apply, hneg] using hu 1 2
  have h22 : M 2 2 = (t : R) := by simpa [w2AutMat_apply] using hu 2 2
  have h44 : M 4 4 = 1 := by simpa [w2AutMat_apply] using hu 4 4
  have h45 : M 4 5 = (t : R) * x := by simpa [w2AutMat_apply, hneg] using hu 4 5
  have h55 : M 5 5 = (t : R) := by simpa [w2AutMat_apply] using hu 5 5
  obtain ⟨hm41, hm21, hm10, hm42, hm22, hm13, hm44, hm24, hm26, hm27, hm47⟩ :=
    w2FullChar2NlBasis_mul_eq (R := R) h2
  have ha4 : M 1 7 = 0 := by simpa [h40, h41] using (hb7' hm41).symm
  have ha1 : M 0 6 = 0 := by simpa [h20, h24, h22, h25, ha4] using (hb6' hm21).symm
  have ha2 : M 0 7 = 0 := by simpa [h20, h21] using (hb7' hm21).symm
  have ha3 : M 1 6 = 0 := by simpa [h10, h14, h12, h15, ha1, ha2] using (hb6' hm10).symm
  have ha6 : M 2 7 = 0 := by simpa [h40, h41] using (hb7' hm42).symm
  have ha7 : M 3 6 = 0 := by simpa [h20, h24, h22, h25, ha6] using (hb6' hm22).symm
  have ha8 : M 3 7 = 0 := by simpa [h20, h21] using (hb7' hm22).symm
  have ha5 : M 2 6 = 0 := by simpa [h10, h14, h12, h15, ha7, ha8] using (hb6' hm13).symm
  have ha9 : M 4 6 = M 4 7 * (t : R) * x := by
    have h := hb6z hm44; simp only [h40, h44, h42, h45, zero_add] at h
    linear_combination h - M 4 7 * (t : R) * x * h2
  have ha11 : M 5 6 = M 4 7 * (t : R) := by
    have h := hb6' hm24; simp only [h20, h24, h22, h25, add_zero, zero_mul] at h
    linear_combination -h
  have ha12 : M 5 7 = 0 := by simpa [h20, h21] using (hb7' hm24).symm
  have ha14 : M 6 7 = 0 := by
    have h := hb6z hm26; simp only [h20, h24, h22, h25, add_zero, zero_mul, zero_add] at h
    exact t.isUnit.mul_right_eq_zero.mp h
  have ha16' : (t : R) * M 7 7 = M 6 6 := by simpa [h20, h24, h22, h25] using hb6' hm27
  have ha16 : M 7 7 = M 6 6 * ((t⁻¹ : Rˣ) : R) := by
    linear_combination -M 7 7 * Units.inv_mul t + ((t⁻¹ : Rˣ) : R) * ha16'
  have ha15 : M 7 6 = M 6 6 * x := by
    have h := hb6z hm47; simp only [h40, h44, h42, h45, zero_add, one_mul] at h
    linear_combination h - x * ha16' - x * M 6 6 * h2
  have hv_mul : M 6 6 * θ⁻¹.rowMat (w2FullChar2NlBasis R) 6 6 = 1 := by
    have h := congrFun (congrFun (θ.rowMat_mul_inv (w2FullChar2NlBasis R)) 6) 6
    rw [Matrix.mul_apply, Fin.sum_univ_add (a := 6) (b := 2), Fin.sum_univ_two,
      Matrix.one_apply_eq] at h
    have hsum : (∑ k : Fin 6, M 6 (Fin.castAdd 2 k) *
        θ⁻¹.rowMat (w2FullChar2NlBasis R) (Fin.castAdd 2 k) 6) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have h6 : M 6 (Fin.castAdd 2 k) = 0 := hlower 0 k; rw [h6, zero_mul]
    change _ + (M 6 6 * _ + M 6 7 * _) = 1 at h
    rwa [hsum, ha14, zero_mul, zero_add, add_zero] at h
  let v : Rˣ :=
    ⟨M 6 6, θ⁻¹.rowMat (w2FullChar2NlBasis R) 6 6, hv_mul, mul_comm (M 6 6) _ ▸ hv_mul⟩
  refine ⟨((t, x), (v, M 4 7)), ?_, fun ⟨⟨t', x'⟩, ⟨v', u'⟩⟩ hmat ↦ ?_⟩
  · ext i j
    rcases fin8_cases_6 i with ⟨i₀, rfl⟩ | rfl | rfl <;>
      rcases fin8_cases_6 j with ⟨j₀, rfl⟩ | rfl | rfl
    · rw [hu i₀ j₀, ← w2FullChar2AutMat_castAdd h2]
    · rcases fin6_cases i₀ with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ha1, ha3, ha5, ha7, ha9, ha11]
    · rcases fin6_cases i₀ with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ha2, ha4, ha6, ha8, ha12]
    · rw [show M 6 (Fin.castAdd 2 j₀) = 0 from hlower 0 j₀]; simp [castAdd_ne_six j₀]
    · simp [v]
    · simp [ha14]
    · rw [show M 7 (Fin.castAdd 2 j₀) = 0 from hlower 1 j₀]
      simp [castAdd_ne_six j₀, castAdd_ne_seven j₀]
    · simp [ha15, v]
    · simp [ha16, v]
  · refine Prod.ext (Prod.ext (Units.ext ?_) ?_) (Prod.ext (Units.ext ?_) ?_) <;>
      [have h := congrFun (congrFun hmat 5) 5; have h := congrFun (congrFun hmat 1) 0;
       have h := congrFun (congrFun hmat 6) 6; have h := congrFun (congrFun hmat 4) 7] <;>
      simpa [-NonUnitalAlgAut.rowMat_apply, h55, h10, M, v] using h.symm

theorem w2Full_char2_aut_eq {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃ t : Rˣ, ∃ x : R, ∃ v : Rˣ, ∃ u : R, θ = w2FullChar2Aut R h2 t x v u :=
  let ⟨⟨⟨t, x⟩, ⟨v, u⟩⟩, hmat, _⟩ := w2Full_char2_aut_rowMat_eq h2 θ
  ⟨t, x, v, u, NonUnitalAlgAut.rowMat_inj (w2FullChar2NlBasis R)
    (by rw [w2FullChar2Aut_rowMat, hmat])⟩

end AutMatricesChar2

/-! ### 3. Subgroups $G_1, G_2$, semidirect product, group scheme, and non-vacuity -/

section SemidirectAndScheme

private noncomputable def w2FullChar2Params {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) := (w2Full_char2_aut_rowMat_eq h2 θ).choose
private lemma w2FullChar2Params_of_eq {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    {θ : NonUnitalAlgAut R (W2Full R)} {t : Rˣ} {x : R} {v : Rˣ} {u : R}
    (hmat : θ.rowMat (w2FullChar2NlBasis R) = w2FullChar2AutMat R t x v u) :
    w2FullChar2Params h2 θ = ((t, x), (v, u)) :=
  ((w2Full_char2_aut_rowMat_eq h2 θ).choose_spec.2 ((t, x), (v, u)) hmat).symm

/-- The subgroup $G_1 = \{\Omega_{t,x,1,0}\} \le \mathrm{Aut}_R(W(2)_R)$ in characteristic $2$. -/
noncomputable def w2FullChar2G1 (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    Subgroup (NonUnitalAlgAut R (W2Full R)) where
  carrier := {θ | ∃ (t : Rˣ) (x : R), θ = w2FullChar2Aut R h2 t x 1 0}
  one_mem' := ⟨1, 0, (w2FullChar2Aut_one R h2).symm⟩
  mul_mem' := by rintro _ _ ⟨t₁, x₁, rfl⟩ ⟨t₂, x₂, rfl⟩
                 exact ⟨t₁ * t₂, x₂ + x₁ * ((t₂⁻¹ : Rˣ) : R), by rw [w2FullChar2Aut_mul]; simp⟩
  inv_mem' := by rintro _ ⟨t, x, rfl⟩; exact ⟨t⁻¹, (t : R) * x, by rw [w2FullChar2Aut_inv]; simp⟩
theorem w2FullChar2G1_def (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    (w2FullChar2G1 R h2 : Set (NonUnitalAlgAut R (W2Full R))) =
      {θ | ∃ (t : Rˣ) (x : R), θ = w2FullChar2Aut R h2 t x 1 0} := (rfl)
@[simp] theorem mem_w2FullChar2G1_iff {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    θ ∈ w2FullChar2G1 R h2 ↔ ∃ (t : Rˣ) (x : R), θ = w2FullChar2Aut R h2 t x 1 0 := Iff.rfl

/-- The normal subgroup $G_2 = \{\Omega_{1,0,v,u}\} \trianglelefteq \mathrm{Aut}_R(W(2)_R)$ in
characteristic $2$. -/
noncomputable def w2FullChar2G2 (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    Subgroup (NonUnitalAlgAut R (W2Full R)) where
  carrier := {θ | ∃ (v : Rˣ) (u : R), θ = w2FullChar2Aut R h2 1 0 v u}
  one_mem' := ⟨1, 0, (w2FullChar2Aut_one R h2).symm⟩
  mul_mem' := by rintro _ _ ⟨v₁, u₁, rfl⟩ ⟨v₂, u₂, rfl⟩
                 exact ⟨v₁ * v₂, u₁ + u₂ * (v₁ : R), by rw [w2FullChar2Aut_mul]; simp⟩
  inv_mem' := by rintro _ ⟨v, u, rfl⟩
                 exact ⟨v⁻¹, u * ((v⁻¹ : Rˣ) : R), by rw [w2FullChar2Aut_inv]; simp⟩
theorem w2FullChar2G2_def (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    (w2FullChar2G2 R h2 : Set (NonUnitalAlgAut R (W2Full R))) =
      {θ | ∃ (v : Rˣ) (u : R), θ = w2FullChar2Aut R h2 1 0 v u} := (rfl)
@[simp] theorem mem_w2FullChar2G2_iff {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    θ ∈ w2FullChar2G2 R h2 ↔ ∃ (v : Rˣ) (u : R), θ = w2FullChar2Aut R h2 1 0 v u := Iff.rfl

instance instNormalW2FullChar2G2 (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    (w2FullChar2G2 R h2).Normal where
  conj_mem n hn g := by
    rcases hn with ⟨v, u, rfl⟩; rcases w2Full_char2_aut_eq h2 g with ⟨t, x, w, z, rfl⟩
    rw [w2FullChar2Aut_inv, w2FullChar2Aut_mul, w2FullChar2Aut_mul]
    simp only [mul_one, mul_inv_cancel, inv_one, Units.val_one, zero_add, inv_inv]
    refine ⟨w * v * w⁻¹, z + u * (w : R) * ((t⁻¹ : Rˣ) : R) +
      (t : R) * z * ((w⁻¹ : Rˣ) : R) * ((w * v : Rˣ) : R) * ((t⁻¹ : Rˣ) : R), ?_⟩
    congr 1; linear_combination (t : R) * x * h2

/-- Conjugation action $\rho : G_1 \to \mathrm{Aut}(G_2)$ via `MulAut.conjNormal`. -/
noncomputable def w2FullChar2ConjRho (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    w2FullChar2G1 R h2 →* MulAut (w2FullChar2G2 R h2) :=
  (MulAut.conjNormal).comp (w2FullChar2G1 R h2).subtype

@[simp] theorem w2FullChar2ConjRho_apply {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (g₁ : w2FullChar2G1 R h2) (g₂ : w2FullChar2G2 R h2) :
    ((w2FullChar2ConjRho R h2 g₁ g₂ : w2FullChar2G2 R h2) : NonUnitalAlgAut R (W2Full R)) =
      (g₁ : NonUnitalAlgAut R (W2Full R)) * (g₂ : NonUnitalAlgAut R (W2Full R)) *
        (g₁ : NonUnitalAlgAut R (W2Full R))⁻¹ :=
  MulAut.conjNormal_apply (g₁ : NonUnitalAlgAut R (W2Full R)) g₂

/-- Group isomorphism $\gamma_1 : \mathrm{Aff}_2(R) \simeq^* G_1$ sending
$\tau_{x,t} \mapsto \Omega_{t^{-1},x,1,0}$ (matching composition order). -/
noncomputable def w2FullChar2Gamma1 (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    aff2Subgroup R ≃* w2FullChar2G1 R h2 where
  toFun g := ⟨w2FullChar2Aut R h2 (aff2DiagUnit g)⁻¹
    ((g.1 : Matrix (Fin 2) (Fin 2) R) 0 1) 1 0, ⟨_, _, rfl⟩⟩
  invFun θ := let p := w2FullChar2Params h2 θ.1; aff2Mk p.1.2 p.1.1⁻¹
  left_inv g := by
    rcases eq_aff2Mk g with ⟨x, t, rfl⟩; simp only [aff2DiagUnit_aff2Mk, aff2Mk_coe_01]
    rw [w2FullChar2Params_of_eq h2 (w2FullChar2Aut_rowMat h2 t⁻¹ x 1 0)]; simp
  right_inv θ := by
    rcases θ.2 with ⟨t, x, hθ⟩; apply Subtype.ext; dsimp only
    rw [hθ, w2FullChar2Params_of_eq h2 (w2FullChar2Aut_rowMat h2 t x 1 0)]; simp
  map_mul' g₁ g₂ := by
    rcases eq_aff2Mk g₁ with ⟨x₁, t₁, rfl⟩; rcases eq_aff2Mk g₂ with ⟨x₂, t₂, rfl⟩
    apply Subtype.ext; dsimp only [Subgroup.coe_mul]; rw [← Subgroup.coe_mul, aff2Mk_mul]
    simp only [aff2DiagUnit_aff2Mk, aff2Mk_coe_01, w2FullChar2Aut_mul, _root_.mul_inv_rev,
      inv_inv, mul_one, zero_mul, add_zero, Units.val_one]
    rw [mul_comm t₂⁻¹ t₁⁻¹]

@[simp] theorem w2FullChar2Gamma1_aff2Mk {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x : R) (t : Rˣ) : ((w2FullChar2Gamma1 R h2 (aff2Mk x t) : w2FullChar2G1 R h2) :
      NonUnitalAlgAut R (W2Full R)) = w2FullChar2Aut R h2 t⁻¹ x 1 0 := by simp [w2FullChar2Gamma1]
@[simp] theorem w2FullChar2Gamma1_symm_w2FullChar2Aut {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t : Rˣ) (x : R) : (w2FullChar2Gamma1 R h2).symm
      ⟨w2FullChar2Aut R h2 t x 1 0, (mem_w2FullChar2G1_iff _ _).mpr ⟨t, x, rfl⟩⟩ =
      aff2Mk x t⁻¹ := by
  apply (w2FullChar2Gamma1 R h2).injective; apply Subtype.ext; simp

/-- Group isomorphism $\gamma_2 : \mathrm{Aff}_2(R) \simeq^* G_2$ sending
$\tau_{u,v} \mapsto \Omega_{1,0,v^{-1},u v^{-1}}$. -/
noncomputable def w2FullChar2Gamma2 (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    aff2Subgroup R ≃* w2FullChar2G2 R h2 where
  toFun g := ⟨w2FullChar2Aut R h2 1 0 (aff2DiagUnit g)⁻¹
    ((g.1 : Matrix (Fin 2) (Fin 2) R) 0 1 * (((aff2DiagUnit g)⁻¹ : Rˣ) : R)), ⟨_, _, rfl⟩⟩
  invFun θ := let p := w2FullChar2Params h2 θ.1; aff2Mk (p.2.2 * ((p.2.1⁻¹ : Rˣ) : R)) p.2.1⁻¹
  left_inv g := by
    rcases eq_aff2Mk g with ⟨u, v, rfl⟩; simp only [aff2DiagUnit_aff2Mk, aff2Mk_coe_01]
    rw [w2FullChar2Params_of_eq h2 (w2FullChar2Aut_rowMat h2 1 0 v⁻¹ _)]
    simp [mul_assoc, Units.inv_mul]
  right_inv θ := by
    rcases θ.2 with ⟨v, u, hθ⟩; apply Subtype.ext; dsimp only
    rw [hθ, w2FullChar2Params_of_eq h2 (w2FullChar2Aut_rowMat h2 1 0 v u)]
    simp [mul_assoc, Units.inv_mul]
  map_mul' g₁ g₂ := by
    rcases eq_aff2Mk g₁ with ⟨u₁, v₁, rfl⟩; rcases eq_aff2Mk g₂ with ⟨u₂, v₂, rfl⟩
    apply Subtype.ext; dsimp only [Subgroup.coe_mul]; rw [← Subgroup.coe_mul, aff2Mk_mul]
    simp only [aff2DiagUnit_aff2Mk, aff2Mk_coe_01, w2FullChar2Aut_mul, inv_one, Units.val_one,
      mul_one, add_zero, _root_.mul_inv_rev, Units.val_mul]
    rw [mul_comm v₂⁻¹ v₁⁻¹]; congr 1
    linear_combination u₁ * ((v₁⁻¹ : Rˣ) : R) * Units.mul_inv v₂

@[simp] theorem w2FullChar2Gamma2_aff2Mk {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (u : R) (v : Rˣ) : ((w2FullChar2Gamma2 R h2 (aff2Mk u v) : w2FullChar2G2 R h2) :
      NonUnitalAlgAut R (W2Full R)) = w2FullChar2Aut R h2 1 0 v⁻¹ (u * ((v⁻¹ : Rˣ) : R)) := by
  simp [w2FullChar2Gamma2]
@[simp] theorem w2FullChar2Gamma2_symm_w2FullChar2Aut {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (v : Rˣ) (u : R) : (w2FullChar2Gamma2 R h2).symm
      ⟨w2FullChar2Aut R h2 1 0 v u, (mem_w2FullChar2G2_iff _ _).mpr ⟨v, u, rfl⟩⟩ =
      aff2Mk (u * ((v⁻¹ : Rˣ) : R)) v⁻¹ := by
  apply (w2FullChar2Gamma2 R h2).injective; apply Subtype.ext; simp [mul_assoc, Units.inv_mul]

/-- The semidirect-product action $\rho' : \mathrm{Aff}_2(R) \to \mathrm{Aut}(\mathrm{Aff}_2(R))$
given by $\rho'(\tau_{x,t})(\tau_{u,v}) = \tau_{tu,v}$ (`main.tex:1944`). -/
def w2FullChar2Action (R : Type*) [CommRing R] :
    aff2Subgroup R →* MulAut (aff2Subgroup R) where
  toFun g₁ :=
    { toFun := fun g₂ ↦
        aff2Mk ((aff2DiagUnit g₁ : R) * (g₂.1 : Matrix (Fin 2) (Fin 2) R) 0 1) (aff2DiagUnit g₂)
      invFun := fun g₂ ↦ aff2Mk (((aff2DiagUnit g₁)⁻¹ : Rˣ) *
        (g₂.1 : Matrix (Fin 2) (Fin 2) R) 0 1) (aff2DiagUnit g₂)
      left_inv := fun g₂ ↦ by rcases eq_aff2Mk g₂ with ⟨u, v, rfl⟩; simp [← mul_assoc]
      right_inv := fun g₂ ↦ by rcases eq_aff2Mk g₂ with ⟨u, v, rfl⟩; simp [← mul_assoc]
      map_mul' := fun g₂ g₂' ↦ by
        rcases eq_aff2Mk g₂ with ⟨u, v, rfl⟩; rcases eq_aff2Mk g₂' with ⟨u', v', rfl⟩
        simp only [aff2Mk_mul, aff2DiagUnit_aff2Mk, aff2Mk_coe_01]; congr 1; ring }
  map_one' := MulEquiv.ext fun g₂ ↦ by
    rcases eq_aff2Mk g₂ with ⟨u, v, rfl⟩
    simp [show (1 : aff2Subgroup R) = aff2Mk 0 1 from
      Subtype.ext (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp))]
  map_mul' g₁ g₁' := MulEquiv.ext fun g₂ ↦ by
    rcases eq_aff2Mk g₁ with ⟨x, t, rfl⟩; rcases eq_aff2Mk g₁' with ⟨x', t', rfl⟩
    rcases eq_aff2Mk g₂ with ⟨u, v, rfl⟩; simp [aff2Mk_mul, mul_assoc]

@[simp] theorem w2FullChar2Action_aff2Mk {R : Type*} [CommRing R] (x : R) (t : Rˣ) (u : R)
    (v : Rˣ) : w2FullChar2Action R (aff2Mk x t) (aff2Mk u v) = aff2Mk ((t : R) * u) v := by
  simp [w2FullChar2Action]

/-- Commutative square (`main.tex:1945–1953`) intertwining $\rho$ on $G_1, G_2$ with $\rho'$
on $\mathrm{Aff}_2(R)$. -/
theorem w2FullChar2ConjRho_comm_square {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (g₁ g₂ : aff2Subgroup R) :
    (w2FullChar2Gamma2 R h2).symm
      (w2FullChar2ConjRho R h2 (w2FullChar2Gamma1 R h2 g₁) (w2FullChar2Gamma2 R h2 g₂)) =
      w2FullChar2Action R g₁ g₂ := by
  rcases eq_aff2Mk g₁ with ⟨x, t, rfl⟩; rcases eq_aff2Mk g₂ with ⟨u, v, rfl⟩
  apply (w2FullChar2Gamma2 R h2).injective; apply Subtype.ext
  rw [MulEquiv.apply_symm_apply, w2FullChar2ConjRho_apply, w2FullChar2Gamma1_aff2Mk,
    w2FullChar2Gamma2_aff2Mk, w2FullChar2Action_aff2Mk, w2FullChar2Gamma2_aff2Mk,
    w2FullChar2Aut_inv, w2FullChar2Aut_mul, w2FullChar2Aut_mul]
  have hx : ((t⁻¹ : Rˣ) : R) * x + x * ((t⁻¹ : Rˣ) : R) = 0 := by
    linear_combination ((t⁻¹ : Rˣ) : R) * x * h2
  simp only [inv_inv, inv_mul_cancel, mul_one, one_mul, inv_one, Units.val_one, zero_add, hx]
  congr 1; ring

private noncomputable def toSemidirect {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (θ : NonUnitalAlgAut R (W2Full R)) : aff2Subgroup R ⋊[w2FullChar2Action R] aff2Subgroup R :=
  let p := w2FullChar2Params h2 θ
  ⟨aff2Mk (p.2.2 * ((p.2.1⁻¹ : Rˣ) : R)) p.2.1⁻¹, aff2Mk p.1.2 p.1.1⁻¹⟩
private lemma toSemidirect_aut {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (t : Rˣ) (x : R) (v : Rˣ) (u : R) : toSemidirect h2 (w2FullChar2Aut R h2 t x v u) =
      ⟨aff2Mk (u * ((v⁻¹ : Rˣ) : R)) v⁻¹, aff2Mk x t⁻¹⟩ := by
  dsimp [toSemidirect]; rw [w2FullChar2Params_of_eq h2 (w2FullChar2Aut_rowMat h2 t x v u)]

/-- Group isomorphism `NonUnitalAlgAut R (W2Full R) ≃* aff2Subgroup R ⋊[w2FullChar2Action R]
aff2Subgroup R` when `(2 : R) = 0` (`main.tex:1954`). -/
noncomputable def w2FullChar2AutEquivSemidirectProd (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    NonUnitalAlgAut R (W2Full R) ≃*
      aff2Subgroup R ⋊[w2FullChar2Action R] aff2Subgroup R where
  toFun := toSemidirect h2
  invFun p := w2FullChar2Aut R h2 (aff2DiagUnit p.right)⁻¹
    ((p.right.1 : Matrix (Fin 2) (Fin 2) R) 0 1) (aff2DiagUnit p.left)⁻¹
    ((p.left.1 : Matrix (Fin 2) (Fin 2) R) 0 1 * (((aff2DiagUnit p.left)⁻¹ : Rˣ) : R))
  left_inv θ := by rcases w2Full_char2_aut_eq h2 θ with ⟨t, x, v, u, rfl⟩
                   rw [toSemidirect_aut]; simp [mul_assoc, Units.inv_mul]
  right_inv p := by
    rcases p with ⟨l, r⟩; rcases eq_aff2Mk l with ⟨u, v, rfl⟩; rcases eq_aff2Mk r with ⟨x, t, rfl⟩
    simp only [aff2DiagUnit_aff2Mk, aff2Mk_coe_01, toSemidirect_aut]
    apply SemidirectProduct.ext <;> simp [mul_assoc, Units.inv_mul]
  map_mul' θ₁ θ₂ := by
    rcases w2Full_char2_aut_eq h2 θ₁ with ⟨t₁, x₁, v₁, u₁, rfl⟩
    rcases w2Full_char2_aut_eq h2 θ₂ with ⟨t₂, x₂, v₂, u₂, rfl⟩
    rw [w2FullChar2Aut_mul, toSemidirect_aut, toSemidirect_aut, toSemidirect_aut]
    apply SemidirectProduct.ext <;>
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        w2FullChar2Action_aff2Mk, aff2Mk_mul, _root_.mul_inv_rev, Units.val_mul]
    · rw [mul_comm v₂⁻¹ v₁⁻¹]; congr 1
      linear_combination (u₂ * ((v₂⁻¹ : Rˣ) : R) * ((t₁⁻¹ : Rˣ) : R)) * Units.mul_inv v₁
    · rw [mul_comm t₂⁻¹ t₁⁻¹]

@[simp] theorem w2FullChar2AutEquivSemidirectProd_w2FullChar2Aut {R : Type*} [CommRing R]
    (h2 : (2 : R) = 0) (t : Rˣ) (x : R) (v : Rˣ) (u : R) :
    w2FullChar2AutEquivSemidirectProd R h2 (w2FullChar2Aut R h2 t x v u) =
      ⟨aff2Mk (u * ((v⁻¹ : Rˣ) : R)) v⁻¹, aff2Mk x t⁻¹⟩ := toSemidirect_aut h2 t x v u
theorem w2FullChar2AutEquivSemidirectProd_symm_apply {R : Type*} [CommRing R]
    (h2 : (2 : R) = 0) (u : R) (v : Rˣ) (x : R) (t : Rˣ) :
    (w2FullChar2AutEquivSemidirectProd R h2).symm ⟨aff2Mk u v, aff2Mk x t⟩ =
      w2FullChar2Aut R h2 t⁻¹ x v⁻¹ (u * ((v⁻¹ : Rˣ) : R)) := by
  rw [MulEquiv.symm_apply_eq]; simp [mul_assoc, Units.inv_mul]

private def aff2SubgroupMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) :
    aff2Subgroup R →* aff2Subgroup S where
  toFun g := ⟨Matrix.GeneralLinearGroup.map α g.1, (mem_aff2Subgroup_iff _).mpr
    ⟨by simp [(mem_aff2Subgroup_iff _).mp g.2], by simp [(mem_aff2Subgroup_iff _).mp g.2]⟩⟩
  map_one' := by ext i j; simp
  map_mul' _ _ := by ext i j; simp
private lemma aff2SubgroupMap_aff2Mk {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (x : R) (t : Rˣ) :
    aff2SubgroupMap α (aff2Mk x t) = aff2Mk (α x) (Units.map α.toMonoidHom t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aff2SubgroupMap]
private def aff2SemidirectMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) :
    aff2Subgroup R ⋊[w2FullChar2Action R] aff2Subgroup R →*
      aff2Subgroup S ⋊[w2FullChar2Action S] aff2Subgroup S :=
  SemidirectProduct.map (aff2SubgroupMap α) (aff2SubgroupMap α) fun g₁ ↦ by
    rcases eq_aff2Mk g₁ with ⟨x, t, rfl⟩
    ext g₂; rcases eq_aff2Mk g₂ with ⟨u, v, rfl⟩; simp [aff2SubgroupMap_aff2Mk, map_mul]

open CategoryTheory in
/-- The group functor
$\mathbf{Aff}_2 \rtimes \mathbf{Aff}_2 : \mathbf{Alg}_F \to \mathbf{Grp}$ sending an
`F`-algebra `R` to `aff2Subgroup R ⋊[w2FullChar2Action R] aff2Subgroup R`. -/
def aff2SemidirectFunctor.{v, u} (F : Type u) [Field F] : CommAlgCat.{v} F ⥤ GrpCat.{v} where
  obj R := GrpCat.of (aff2Subgroup R ⋊[w2FullChar2Action R] aff2Subgroup R)
  map α := GrpCat.ofHom (aff2SemidirectMap α.hom.toRingHom)
  map_id R := by apply GrpCat.ext; intro _; apply SemidirectProduct.ext <;>
                   ext i j <;> simp [aff2SemidirectMap, aff2SubgroupMap]
  map_comp α β := by apply GrpCat.ext; intro _; apply SemidirectProduct.ext <;>
                       ext i j <;> simp [aff2SemidirectMap, aff2SubgroupMap]

private lemma w2FullAutMap_nlRowMat {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    (w2FullAutMap α θ).rowMat (w2FullChar2NlBasis S) =
      (θ.rowMat (w2FullChar2NlBasis R)).map α := by
  have hrow : ∀ k j : Fin 8, ((w2FullAutMap α θ) (w2FullBasis S k)).toFun j =
      α ((θ (w2FullBasis R k)).toFun j) := fun k j ↦ by
    rw [w2FullRowMat_coord, w2FullAutMap_rowMat, Matrix.map_apply, w2FullRowMat_coord]
  have hcol : ∀ i j : Fin 8, ((w2FullAutMap α θ) (w2FullChar2NlBasis S i)).toFun j =
      α ((θ (w2FullChar2NlBasis R i)).toFun j) := fun i j ↦ by
    rcases fin8_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [w2FullChar2NlBasis_apply, Fin.reduceEq, ↓reduceIte, w2Full_aut_map_add,
        W2Full.add_toFun, map_add, hrow]
  ext i j; rw [NonUnitalAlgAut.rowMat_apply, Matrix.map_apply, NonUnitalAlgAut.rowMat_apply,
    w2FullChar2NlBasis_repr, w2FullChar2NlBasis_repr]
  rcases fin8_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hcol i, map_sub]

open CategoryTheory in
/-- For a field `F` with `(2 : F) = 0`, there is an isomorphism of group schemes
$\mathbf{aut}(W(2)) \cong \mathbf{Aff}_2 \rtimes \mathbf{Aff}_2$ (`main.tex:1954`). -/
noncomputable def autFunctorW2FullIsoChar2.{v, u} (F : Type u) [Field F] (h2 : (2 : F) = 0) :
    autFunctorW2Full.{v, u} F ≅ aff2SemidirectFunctor.{v, u} F :=
  have h2Alg : ∀ (T : CommAlgCat.{v} F), (2 : T) = 0 := fun T ↦ by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F T) h2
  NatIso.ofComponents (fun R ↦ (w2FullChar2AutEquivSemidirectProd R (h2Alg R)).toGrpIso)
    (fun {R S} α ↦ by
      apply GrpCat.ext; intro (θ : NonUnitalAlgAut R (W2Full R))
      rcases w2Full_char2_aut_eq (h2Alg R) θ with ⟨t, x, v, u, rfl⟩
      have hαθ : w2FullAutMap α.hom.toRingHom (w2FullChar2Aut R (h2Alg R) t x v u) =
          w2FullChar2Aut S (h2Alg S) (Units.map α.hom.toRingHom.toMonoidHom t)
            (α.hom x) (Units.map α.hom.toRingHom.toMonoidHom v) (α.hom u) := by
        apply NonUnitalAlgAut.rowMat_inj (w2FullChar2NlBasis S)
        rw [w2FullAutMap_nlRowMat, w2FullChar2Aut_rowMat, w2FullChar2Aut_rowMat]
        ext i j; fin_cases i <;> fin_cases j <;> simp [map_pow, map_mul, Units.coe_map_inv]
      change w2FullChar2AutEquivSemidirectProd S (h2Alg S) (w2FullAutMap α.hom.toRingHom _) =
        aff2SemidirectMap α.hom.toRingHom (w2FullChar2AutEquivSemidirectProd R (h2Alg R) _)
      rw [hαθ]; apply SemidirectProduct.ext <;>
        simp [aff2SemidirectMap, aff2SubgroupMap_aff2Mk, map_mul, Units.coe_map_inv])

section NonVacuity

/-- Non-vacuity check over `ZMod 2`: `w2FullChar2Aut (ZMod 2) rfl 1 1 1 1` is a nontrivial
involution. -/
theorem w2Full_char2_involution_zmod2 :
    ∃ φ : NonUnitalAlgAut (ZMod 2) (W2Full (ZMod 2)), φ ≠ 1 ∧ φ * φ = 1 := by
  refine ⟨w2FullChar2Aut (ZMod 2) rfl 1 1 1 1, fun h ↦ ?_,
    by rw [w2FullChar2Aut_mul]; convert w2FullChar2Aut_one (ZMod 2) rfl using 2 <;> decide⟩
  have h10 := congrFun (congrFun (congrArg (fun ξ : NonUnitalAlgAut (ZMod 2) (W2Full (ZMod 2)) ↦
    ξ.rowMat (w2FullChar2NlBasis (ZMod 2))) h) 1) 0
  rw [w2FullChar2Aut_rowMat, NonUnitalAlgAut.rowMat_one] at h10; revert h10; decide

/-- General non-commutativity criterion for `w2FullChar2G1 R h2` and `w2FullChar2G2 R h2`:
whenever `Rˣ` has a non-identity element `t`, `G₁` and `G₂` do not commute. -/
theorem w2Full_char2_G1_G2_noncomm {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (ht : ∃ t : Rˣ, (t : R) ≠ 1) :
    ∃ g₁ ∈ w2FullChar2G1 R h2, ∃ g₂ ∈ w2FullChar2G2 R h2, g₁ * g₂ ≠ g₂ * g₁ := by
  rcases ht with ⟨t, ht1⟩
  refine ⟨w2FullChar2Aut R h2 t 0 1 0, ⟨t, 0, rfl⟩, w2FullChar2Aut R h2 1 0 1 1, ⟨1, 1, rfl⟩,
    fun h ↦ ?_⟩
  have h47 := congrFun (congrFun (congrArg (fun ξ : NonUnitalAlgAut R (W2Full R) ↦
    ξ.rowMat (w2FullChar2NlBasis R)) h) 4) 7
  rw [w2FullChar2Aut_mul, w2FullChar2Aut_mul, w2FullChar2Aut_rowMat,
    w2FullChar2Aut_rowMat] at h47
  simp only [w2FullChar2AutMat_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Units.val_one, mul_one, zero_mul, add_zero, zero_add, one_mul, inv_one] at h47
  exact ht1 (congrArg Units.val (inv_eq_one.mp (Units.ext (by simpa using h47))))

/-- Non-vacuity check over `GaloisField 2 2` ($\mathbb{F}_4$): `w2FullChar2G1` and
`w2FullChar2G2` do not commute. -/
theorem w2Full_char2_G1_G2_noncomm_f4 :
    ∃ (F : Type) (_ : Field F) (h2 : (2 : F) = 0), Nat.card F = 4 ∧
      ∃ g₁ ∈ w2FullChar2G1 F h2, ∃ g₂ ∈ w2FullChar2G2 F h2, g₁ * g₂ ≠ g₂ * g₁ := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  obtain ⟨hω0, hω1⟩ := (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hcard).mp hω
  exact ⟨GaloisField 2 2, inferInstance, h2, hcard,
    w2Full_char2_G1_G2_noncomm h2 ⟨Units.mk0 ω hω0, hω1⟩⟩

end NonVacuity

end SemidirectAndScheme

end Papers.arxiv_2301_00388
