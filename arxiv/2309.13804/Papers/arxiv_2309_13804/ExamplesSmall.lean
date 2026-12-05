module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "Symmetric Functions over
   Finite Fields", arXiv:2309.13804 (v1), https://arxiv.org/abs/2309.13804, DOI:
   https://doi.org/10.4204/EPTCS.389.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2309_13804.PrimeFieldBasis

/-!
# Concrete Examples and Algebraic Independence (Sections 1, 4, and 6.1)

This module formalizes:

- **Section 1 (line 114)**: Algebraic independence of $e_1, \dots, e_n$ over any commutative ring
  and as polynomial functions over $\mathbb{C}$, contrasting with $e_1 e_2 = 0$ over $\mathbb{F}_2$.
- **Section 1 & Section 4, Example 1 ($\mathbb{F}_2[X_1, X_2]$, lines 112–115 & 385–408)**:
  $M(2, 2)$, $R_{2,2} = E_1 E_2$, $\dim_{\mathbb{F}_2} \mathcal{I}(2, 2) = 1$, and
  $\mathcal{I}(2, 2) = \{0, E_1 E_2\}$.
- **Section 4, Example 2 ($\mathbb{F}_2[X_1, X_2, X_3]$, lines 411–443)**:
  $M(2, 3)$, direct execution of the deterministic Gauss Algorithm `gaussRunSteps` and
  `gaussBackSubSolution` reproducing the triangular matrix and parametric solution of lines
  422–435, and full $\mathbb{F}_2$-basis verification of `basisF2_3`.
- **Section 6, Example 1 ($\mathbb{F}_3[x_1, x_2]$, lines 556–562)**:
  $\dim_{\mathbb{F}_3} \mathcal{I}(3, 2) = 3$ and full $\mathbb{F}_3$-basis verification of
  `basisF3_2`.
-/

namespace Papers.arxiv_2309_13804

open Finset MvPolynomial

variable {Fq : Type*} {n : ℕ}

/-- Decidable equality on functions $\mathrm{Fin}\, m \to \mathbb{N}$. -/
local instance instDecidableEqFinNat (m : ℕ) : DecidableEq (Fin m → ℕ) :=
  Fintype.decidablePiFintype

@[expose] public section

open scoped Papers.arxiv_2309_13804

/-! ### Helper constructors, instances, and computable tables -/

/-- The standard linear order $0 < 1 < \dots < q - 1$ on `ZMod q` induced by `ZMod.val`
(Section 2, line 126; Section 4, lines 387–420). -/
scoped instance instLinearOrderZMod (q : ℕ) [NeZero q] : LinearOrder (ZMod q) :=
  { PartialOrder.lift ZMod.val (ZMod.val_injective q) with
    le_total := fun x y ↦ le_total x.val y.val
    toDecidableLE := fun x y ↦ Nat.decLe x.val y.val
    toDecidableEq := inferInstance
    toDecidableLT := fun x y ↦ Nat.decLt x.val y.val }

/-- Constructor for an exponent tuple $m \in \mathrm{Mon}(q, n)$ from a function
$\alpha : \mathrm{Fin}\, n \to \mathbb{N}$ bounded by $\#\mathbb{F}_q$. -/
noncomputable def mkMon (Fq : Type*) [Fintype Fq] (α : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < Fintype.card Fq := by decide) : Mon Fq n :=
  (monEquivFun Fq n).symm fun i ↦ ⟨α i, hα i⟩

/-- The monic monomial $E_1^{\alpha_1} \dots E_n^{\alpha_n}$ in `RestrictedMvPolynomial Fq n`
specified by its exponent tuple $\alpha : \mathrm{Fin}\, n \to \mathbb{N}$. -/
noncomputable def monTerm (Fq : Type*) [CommRing Fq] [Fintype Fq] (α : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < Fintype.card Fq := by decide) : RestrictedMvPolynomial Fq n :=
  monRestricted (mkMon Fq α hα)

/-- Variant of `monTerm` parameterized by an explicit cardinality `hcard : Fintype.card Fq = q`. -/
noncomputable def monTermCard [CommRing Fq] [Fintype Fq] {q : ℕ}
    (hcard : Fintype.card Fq = q) (α : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < q := by decide) : RestrictedMvPolynomial Fq n :=
  monTerm Fq α (fun i ↦ hcard ▸ hα i)

/-- The $3$ weakly monotone tuples `00`, `01`, `11` in $\mathbb{F}_2^2$
(Section 4, lines 390–392). -/
def wmExp22 : Fin 3 → Fin 2 → ZMod 2 := ![![0, 0], ![0, 1], ![1, 1]]

/-- The $3$ elements of $\mathrm{WM}(2, 2)$ (Section 4, lines 390–392). -/
def wm22 (r : Fin 3) : WM (ZMod 2) 2 := ⟨wmExp22 r, by revert r; decide⟩

/-- The $4$ exponent tuples of $1, E_1, E_2, E_1 E_2$ in $\mathrm{Mon}(2, 2)$
(Section 4, lines 385–388). -/
def monExp22 : Fin 4 → Fin 2 → ℕ := ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]

/-- The $4$ monomials $1, E_1, E_2, E_1 E_2$ in $\mathrm{Mon}(2, 2)$ (Section 4, lines 385–388). -/
noncomputable def mon22 (c : Fin 4) : Mon (ZMod 2) 2 :=
  mkMon (ZMod 2) (monExp22 c) (by revert c; decide)

/-- The $3 \times 4$ matrix $M(2, 2)$ displayed on lines 387–393 of Section 4. -/
def matrixTable22 : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0]

/-- The generator $R_{2,2} = E_1 E_2$ of $\mathcal{I}(2, 2)$ (Section 1, line 113;
Section 4, lines 402–406). -/
noncomputable def relF2_2 : RestrictedMvPolynomial (ZMod 2) 2 :=
  monTerm (ZMod 2) ![1, 1]

/-- The $4$ weakly monotone tuples `000`, `001`, `011`, `111` in $\mathbb{F}_2^3$
(Section 4, lines 416–419). -/
def wmExp23 : Fin 4 → Fin 3 → ZMod 2 :=
  ![![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- The $4$ elements of $\mathrm{WM}(2, 3)$ (Section 4, lines 416–419). -/
def wm23 (r : Fin 4) : WM (ZMod 2) 3 := ⟨wmExp23 r, by revert r; decide⟩

/-- The $8$ exponent tuples in $\mathrm{Mon}(2, 3)$ (Section 4, lines 411–414). -/
def monExp23 : Fin 8 → Fin 3 → ℕ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- The $8$ monomials $1, E_1, E_2, E_3, E_1 E_2, E_1 E_3, E_2 E_3, E_1 E_2 E_3$ in
$\mathrm{Mon}(2, 3)$ (Section 4, lines 411–414). -/
noncomputable def mon23 (c : Fin 8) : Mon (ZMod 2) 3 :=
  mkMon (ZMod 2) (monExp23 c) (by revert c; decide)

/-- The $4 \times 8$ matrix $M(2, 3)$ displayed on lines 413–420 of Section 4. -/
def matrixTable23 : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 1, 1]

/-- The upper-triangular matrix produced by Gauss' Algorithm on $M(2, 3)$
(Section 4, lines 422–430). -/
def reducedTable23 : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 1, 1, 1, 1]

/-- The $4$ basis relations of $\mathcal{I}(2, 3)$ (Section 4, lines 439–442):
$E_3 + E_2 E_3$, $E_3 + E_1 E_3$, $E_3 + E_1 E_2$, $E_3 + E_1 E_2 E_3$. -/
noncomputable def basisF2_3 : Fin 4 → RestrictedMvPolynomial (ZMod 2) 3
  | ⟨0, _⟩ => monTerm (ZMod 2) ![0, 0, 1] + monTerm (ZMod 2) ![0, 1, 1]
  | ⟨1, _⟩ => monTerm (ZMod 2) ![0, 0, 1] + monTerm (ZMod 2) ![1, 0, 1]
  | ⟨2, _⟩ => monTerm (ZMod 2) ![0, 0, 1] + monTerm (ZMod 2) ![1, 1, 0]
  | ⟨3, _⟩ => monTerm (ZMod 2) ![0, 0, 1] + monTerm (ZMod 2) ![1, 1, 1]

/-- Pivot exponent tuples for the $4$ basis relations of $\mathcal{I}(2, 3)$. -/
def pivotExpF2_3 : Fin 4 → Fin 3 → ℕ
  | ⟨0, _⟩ => ![0, 1, 1]
  | ⟨1, _⟩ => ![1, 0, 1]
  | ⟨2, _⟩ => ![1, 1, 0]
  | ⟨3, _⟩ => ![1, 1, 1]

/-- Pivot monomials for the $4$ basis relations of $\mathcal{I}(2, 3)$. -/
noncomputable def pivotMonF2_3 (i : Fin 4) : Mon (ZMod 2) 3 :=
  mkMon (ZMod 2) (pivotExpF2_3 i) (by revert i; decide)

/-- The $3$ basis relations of $\mathcal{I}(3, 2)$ (Section 6, lines 559–561):
$2 E_1 E_2 + E_1 E_2^2$, $E_2 + E_2^2 + E_1^2 E_2$, $E_2 + E_2^2 + E_1^2 E_2^2$. -/
noncomputable def basisF3_2 : Fin 3 → RestrictedMvPolynomial (ZMod 3) 2
  | ⟨0, _⟩ => (2 : ZMod 3) • monTerm (ZMod 3) ![1, 1] + monTerm (ZMod 3) ![1, 2]
  | ⟨1, _⟩ => monTerm (ZMod 3) ![0, 1] + monTerm (ZMod 3) ![0, 2] + monTerm (ZMod 3) ![2, 1]
  | ⟨2, _⟩ => monTerm (ZMod 3) ![0, 1] + monTerm (ZMod 3) ![0, 2] + monTerm (ZMod 3) ![2, 2]

/-- Pivot exponent tuples for the $3$ basis relations of $\mathcal{I}(3, 2)$. -/
def pivotExpF3_2 : Fin 3 → Fin 2 → ℕ
  | ⟨0, _⟩ => ![1, 2]
  | ⟨1, _⟩ => ![2, 1]
  | ⟨2, _⟩ => ![2, 2]

/-- Pivot monomials for the $3$ basis relations of $\mathcal{I}(3, 2)$. -/
noncomputable def pivotMonF3_2 (i : Fin 3) : Mon (ZMod 3) 2 :=
  mkMon (ZMod 3) (pivotExpF3_2 i) (by revert i; decide)

end

public section

open scoped Papers.arxiv_2309_13804

/-! ### Shared evaluation, coefficient, and basis helper lemmas -/

@[simp]
theorem mkMon_apply [Fintype Fq] (α : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < Fintype.card Fq) (i : Fin n) :
    (mkMon Fq α hα).1 i = α i :=
  monEquivFun_symm_apply (fun j ↦ ⟨α j, hα j⟩) i

@[simp]
theorem mkMon_inj [Fintype Fq] (α β : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < Fintype.card Fq) (hβ : ∀ i : Fin n, β i < Fintype.card Fq) :
    mkMon Fq α hα = mkMon Fq β hβ ↔ α = β := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; rfl⟩
  simpa using congr_arg (fun m : Mon Fq n ↦ m.1 i) h

@[simp]
theorem eval_monTerm [CommRing Fq] [Fintype Fq] (α : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < Fintype.card Fq) (x : Fin n → Fq) :
    eval x (monTerm Fq α hα).1 = ∏ i : Fin n, x i ^ α i := by simp [monTerm]

theorem eval_monTerm_two [CommRing Fq] [Fintype Fq] (α₀ α₁ : ℕ)
    (hα : ∀ i : Fin 2, (![α₀, α₁] : Fin 2 → ℕ) i < Fintype.card Fq) (x : Fin 2 → Fq) :
    eval x (monTerm Fq ![α₀, α₁] hα).1 = x 0 ^ α₀ * x 1 ^ α₁ := by
  rw [eval_monTerm, Fin.prod_univ_two]; rfl

@[simp]
theorem eval_monTermCard_two [CommRing Fq] [Fintype Fq] {q : ℕ}
    (hcard : Fintype.card Fq = q) (α₀ α₁ : ℕ)
    (hα : ∀ i : Fin 2, (![α₀, α₁] : Fin 2 → ℕ) i < q) (x : Fin 2 → Fq) :
    eval x (monTermCard hcard ![α₀, α₁] hα).1 = x 0 ^ α₀ * x 1 ^ α₁ :=
  eval_monTerm_two α₀ α₁ (fun i ↦ hcard ▸ hα i) x

theorem eval_monTerm_three [CommRing Fq] [Fintype Fq] (α₀ α₁ α₂ : ℕ)
    (hα : ∀ i : Fin 3, (![α₀, α₁, α₂] : Fin 3 → ℕ) i < Fintype.card Fq) (x : Fin 3 → Fq) :
    eval x (monTerm Fq ![α₀, α₁, α₂] hα).1 = x 0 ^ α₀ * x 1 ^ α₁ * x 2 ^ α₂ := by
  rw [eval_monTerm, Fin.prod_univ_three]; rfl

theorem eval_monTerm_four [CommRing Fq] [Fintype Fq] (α₀ α₁ α₂ α₃ : ℕ)
    (hα : ∀ i : Fin 4, (![α₀, α₁, α₂, α₃] : Fin 4 → ℕ) i < Fintype.card Fq) (x : Fin 4 → Fq) :
    eval x (monTerm Fq ![α₀, α₁, α₂, α₃] hα).1 =
      x 0 ^ α₀ * x 1 ^ α₁ * x 2 ^ α₂ * x 3 ^ α₃ := by
  rw [eval_monTerm, Fin.prod_univ_four]; rfl

theorem eval_monTerm_five [CommRing Fq] [Fintype Fq] (α₀ α₁ α₂ α₃ α₄ : ℕ)
    (hα : ∀ i : Fin 5, (![α₀, α₁, α₂, α₃, α₄] : Fin 5 → ℕ) i < Fintype.card Fq)
    (x : Fin 5 → Fq) :
    eval x (monTerm Fq ![α₀, α₁, α₂, α₃, α₄] hα).1 =
      x 0 ^ α₀ * x 1 ^ α₁ * x 2 ^ α₂ * x 3 ^ α₃ * x 4 ^ α₄ := by
  rw [eval_monTerm, Fin.prod_univ_five]; rfl

theorem eval_coe_add [CommRing Fq] [Fintype Fq]
    (p q : RestrictedMvPolynomial Fq n) (x : Fin n → Fq) :
    eval x (p + q).1 = eval x p.1 + eval x q.1 :=
  map_add (eval x) p.1 q.1

theorem eval_coe_smul [CommRing Fq] [Fintype Fq]
    (c : Fq) (p : RestrictedMvPolynomial Fq n) (x : Fin n → Fq) :
    eval x (c • p).1 = c * eval x p.1 := by
  change eval x (c • p.1) = c * eval x p.1
  rw [Algebra.smul_def, map_mul, ← C_eq_algebraMap, eval_C]

theorem monBasis_repr_add [CommRing Fq] [Fintype Fq]
    (p q : RestrictedMvPolynomial Fq n) (m : Mon Fq n) :
    (monBasis Fq n).repr (p + q) m =
      (monBasis Fq n).repr p m + (monBasis Fq n).repr q m := by
  simp

theorem monBasis_repr_smul [CommRing Fq] [Fintype Fq]
    (c : Fq) (p : RestrictedMvPolynomial Fq n) (m : Mon Fq n) :
    (monBasis Fq n).repr (c • p) m = c * (monBasis Fq n).repr p m := by
  simp

theorem monBasis_repr_monTerm [CommRing Fq] [Fintype Fq] (α β : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < Fintype.card Fq) (hβ : ∀ i : Fin n, β i < Fintype.card Fq) :
    (monBasis Fq n).repr (monTerm Fq α hα) (mkMon Fq β hβ) = if α = β then 1 else 0 := by
  rw [monTerm, ← monBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr (mkMon_inj α β hα hβ) rfl rfl

@[simp]
theorem coeff_monTerm [CommRing Fq] [Fintype Fq] (α β : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < Fintype.card Fq) (hβ : ∀ i : Fin n, β i < Fintype.card Fq) :
    (monTerm Fq α hα).1.coeff (mkMon Fq β hβ).1 = if α = β then 1 else 0 :=
  monBasis_repr_monTerm α β hα hβ

theorem monBasis_repr_monTermCard [CommRing Fq] [Fintype Fq] {q : ℕ}
    (hcard : Fintype.card Fq = q) (α β : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < q) (hβ : ∀ i : Fin n, β i < Fintype.card Fq) :
    (monBasis Fq n).repr (monTermCard hcard α hα) (mkMon Fq β hβ) =
      if α = β then 1 else 0 :=
  monBasis_repr_monTerm α β (fun i ↦ hcard ▸ hα i) hβ

@[simp]
theorem coeff_monTermCard [CommRing Fq] [Fintype Fq] {q : ℕ}
    (hcard : Fintype.card Fq = q) (α β : Fin n → ℕ)
    (hα : ∀ i : Fin n, α i < q) (hβ : ∀ i : Fin n, β i < Fintype.card Fq) :
    (monTermCard hcard α hα).1.coeff (mkMon Fq β hβ).1 =
      if α = β then 1 else 0 :=
  monBasis_repr_monTermCard hcard α β hα hβ

/-- General linear independence criterion in `RestrictedMvPolynomial Fq n` from unit pivot
monomials in $\mathrm{Mon}(q, n)$ (Section 4, item 4). -/
theorem linearIndependent_of_monBasis_repr [CommRing Fq] [Fintype Fq] {k : ℕ}
    (B : Fin k → RestrictedMvPolynomial Fq n) (w : Fin k → Mon Fq n)
    (hw : ∀ i j : Fin k, (monBasis Fq n).repr (B j) (w i) = if i = j then 1 else 0) :
    LinearIndependent Fq B := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : ((monBasis Fq n).coord (w i)) (∑ j : Fin k, g j • B j) = 0 := by rw [hg, map_zero]
  rw [map_sum] at h0
  simp only [map_smul, Module.Basis.coord_apply, smul_eq_mul, hw i, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
  exact h0

/-- Promote a linearly independent family of size `finrank` inside
`algebraicRelationSubmodule Fq n` to a `Module.Basis`. -/
noncomputable def basisOfLinearIndependentAlgebraicRelationSubmodule
    [Field Fq] [Fintype Fq] {k : ℕ} [NeZero k]
    (B : Fin k → RestrictedMvPolynomial Fq n)
    (hmem : ∀ i : Fin k, B i ∈ algebraicRelationSubmodule Fq n)
    (hli : LinearIndependent Fq B)
    (hfin : Module.finrank Fq (algebraicRelationSubmodule Fq n) = k) :
    Module.Basis (Fin k) Fq (algebraicRelationSubmodule Fq n) :=
  let b : Fin k → algebraicRelationSubmodule Fq n := fun i ↦ ⟨B i, hmem i⟩
  have hli' : LinearIndependent Fq b := by
    change LinearIndependent Fq ((algebraicRelationSubmodule Fq n).subtype ∘ b) at hli
    exact hli.of_comp (algebraicRelationSubmodule Fq n).subtype
  basisOfLinearIndependentOfCardEqFinrank hli' (by rw [Fintype.card_fin, hfin])

theorem span_eq_algebraicRelationSubmodule_of_linearIndependent
    [Field Fq] [Fintype Fq] {k : ℕ} [NeZero k]
    (B : Fin k → RestrictedMvPolynomial Fq n)
    (hmem : ∀ i : Fin k, B i ∈ algebraicRelationSubmodule Fq n)
    (hli : LinearIndependent Fq B)
    (hfin : Module.finrank Fq (algebraicRelationSubmodule Fq n) = k) :
    Submodule.span Fq (Set.range B) = algebraicRelationSubmodule Fq n := by
  let b : Fin k → algebraicRelationSubmodule Fq n := fun i ↦ ⟨B i, hmem i⟩
  have hspan :
      Submodule.span Fq
          (Set.range (basisOfLinearIndependentAlgebraicRelationSubmodule B hmem hli hfin)) =
        ⊤ :=
    (basisOfLinearIndependentAlgebraicRelationSubmodule B hmem hli hfin).span_eq
  have hcoe :
      ⇑(basisOfLinearIndependentAlgebraicRelationSubmodule B hmem hli hfin) = b := by
    simp only [basisOfLinearIndependentAlgebraicRelationSubmodule,
      coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  rw [hcoe] at hspan
  rw [← Submodule.map_subtype_top (algebraicRelationSubmodule Fq n), ← hspan, Submodule.map_span]
  change Submodule.span Fq (Set.range B) =
    Submodule.span Fq ((algebraicRelationSubmodule Fq n).subtype '' Set.range b)
  rw [← Set.range_comp]
  rfl

/-! ### Explicit formulas for elementary symmetric tuples in $n = 2, 3, 4, 5$ variables -/

private theorem esymmTuple_eq_sum [CommSemiring Fq] (a : Fin n → Fq) (i : Fin n) (k : ℕ)
    (S : Finset (Finset (Fin n))) (hk : i.1 + 1 = k := by rfl)
    (hS : powersetCard k (univ : Finset (Fin n)) = S := by decide) :
    esymmTuple a i = ∑ x ∈ S, ∏ j ∈ x, a j := by
  rw [esymmTuple_apply, hk, esymmPoly_eq_sum_powersetCard, map_sum, hS]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ eval_X j

private theorem sum_insert_of_decide {α β : Type*} [AddCommMonoid β] [DecidableEq α]
    {s : α} {T : Finset α} {f : α → β} (h : s ∉ T := by decide) :
    ∑ x ∈ insert s T, f x = f s + ∑ x ∈ T, f x :=
  Finset.sum_insert h

theorem esymmTuple_two_0 [CommSemiring Fq] (a : Fin 2 → Fq) : esymmTuple a 0 = a 0 + a 1 := by
  rw [esymmTuple_eq_sum a 0 1 {{0}, {1}}]; simp

theorem esymmTuple_two_1 [CommSemiring Fq] (a : Fin 2 → Fq) : esymmTuple a 1 = a 0 * a 1 := by
  rw [esymmTuple_eq_sum a 1 2 {{0, 1}}]; simp

theorem esymmTuple_three_0 [CommSemiring Fq] (a : Fin 3 → Fq) :
    esymmTuple a 0 = a 0 + a 1 + a 2 := by
  rw [esymmTuple_eq_sum a 0 1 {{0}, {1}, {2}}]; simp; ring

theorem esymmTuple_three_1 [CommSemiring Fq] (a : Fin 3 → Fq) :
    esymmTuple a 1 = a 0 * a 1 + a 0 * a 2 + a 1 * a 2 := by
  rw [esymmTuple_eq_sum a 1 2 {{0, 1}, {0, 2}, {1, 2}}]
  repeat rw [sum_insert_of_decide]
  simp; ring

theorem esymmTuple_three_2 [CommSemiring Fq] (a : Fin 3 → Fq) :
    esymmTuple a 2 = a 0 * a 1 * a 2 := by
  rw [esymmTuple_eq_sum a 2 3 {{0, 1, 2}}]; simp; ring

theorem esymmTuple_four_1 [CommSemiring Fq] (a : Fin 4 → Fq) :
    esymmTuple a 1 =
      a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3 := by
  rw [esymmTuple_eq_sum a 1 2 {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}]
  repeat rw [sum_insert_of_decide]
  simp; ring

theorem esymmTuple_four_2 [CommSemiring Fq] (a : Fin 4 → Fq) :
    esymmTuple a 2 =
      a 0 * a 1 * a 2 + a 0 * a 1 * a 3 + a 0 * a 2 * a 3 + a 1 * a 2 * a 3 := by
  rw [esymmTuple_eq_sum a 2 3 {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}]
  repeat rw [sum_insert_of_decide]
  simp; ring

theorem esymmTuple_four_3 [CommSemiring Fq] (a : Fin 4 → Fq) :
    esymmTuple a 3 = a 0 * a 1 * a 2 * a 3 := by
  rw [esymmTuple_eq_sum a 3 4 {{0, 1, 2, 3}}]; simp; ring

theorem esymmTuple_five_2 [CommSemiring Fq] (a : Fin 5 → Fq) :
    esymmTuple a 2 =
      a 0 * a 1 * a 2 + a 0 * a 1 * a 3 + a 0 * a 1 * a 4 + a 0 * a 2 * a 3 +
      a 0 * a 2 * a 4 + a 0 * a 3 * a 4 + a 1 * a 2 * a 3 + a 1 * a 2 * a 4 +
      a 1 * a 3 * a 4 + a 2 * a 3 * a 4 := by
  rw [esymmTuple_eq_sum a 2 3
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
     {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}}]
  repeat rw [sum_insert_of_decide]
  simp; ring

theorem esymmTuple_five_3 [CommSemiring Fq] (a : Fin 5 → Fq) :
    esymmTuple a 3 =
      a 0 * a 1 * a 2 * a 3 + a 0 * a 1 * a 2 * a 4 + a 0 * a 1 * a 3 * a 4 +
      a 0 * a 2 * a 3 * a 4 + a 1 * a 2 * a 3 * a 4 := by
  rw [esymmTuple_eq_sum a 3 4
    {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}}]
  repeat rw [sum_insert_of_decide]
  simp; ring

theorem esymmTuple_five_4 [CommSemiring Fq] (a : Fin 5 → Fq) :
    esymmTuple a 4 = a 0 * a 1 * a 2 * a 3 * a 4 := by
  rw [esymmTuple_eq_sum a 4 5 {{0, 1, 2, 3, 4}}]; simp; ring

/-! ### Section 1 (line 114): Algebraic independence of $e_1, \dots, e_n$ over $\mathbb{C}$ -/

/-- The substitution homomorphism $E_k \mapsto e_k(X_1, \dots, X_n)$ is injective over any
commutative ring (Section 1, lines 91–92 & 106). -/
theorem esymmSubstAlgHom_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (esymmSubstAlgHom R n) := by
  intro p q hpq
  apply (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).injective
  ext1
  rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgEquiv_apply,
    ← esymmSubstAlgHom_eq_esymmAlgHom, ← esymmSubstAlgHom_eq_esymmAlgHom, hpq]

/-- Over any infinite integral domain $R$ (in particular $R = \mathbb{C}$), the polynomial
functions $(e_1, \dots, e_n) : R^n \to R^n$ satisfy no nontrivial algebraic relation
(Section 1, line 114). -/
theorem eq_zero_of_forall_eval_esymmTuple (R : Type*) [CommRing R] [IsDomain R] [Infinite R]
    (n : ℕ) (P : MvPolynomial (Fin n) R) (hP : ∀ a : Fin n → R, eval (esymmTuple a) P = 0) :
    P = 0 := by
  apply esymmSubstAlgHom_injective R n
  rw [map_zero]
  apply MvPolynomial.funext
  intro a
  rw [eval_esymmSubstAlgHom, map_zero, hP a]

/-- Over $\mathbb{C}$, the elementary symmetric polynomial functions $e_1, \dots, e_n$ are
algebraically independent (Section 1, line 114). -/
theorem esymm_algIndep_complex (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (hP : ∀ a : Fin n → ℂ, eval (esymmTuple a) P = 0) : P = 0 := by
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  exact eq_zero_of_forall_eval_esymmTuple ℂ n P hP

/-- In contrast with `esymm_mul_eval_zmod2_2` over $\mathbb{F}_2$, the identity $e_1 e_2 = 0$ does
not hold as a polynomial function $\mathbb{C}^2 \to \mathbb{C}$ (Section 1, line 114). -/
theorem esymm_mul_not_vanish_complex :
    ¬ (∀ a : Fin 2 → ℂ, eval a (esymmPoly ℂ 2 1 * esymmPoly ℂ 2 2) = 0) := by
  intro h
  have hzero := esymm_algIndep_complex 2 (X 0 * X 1) fun a ↦ by
    simpa [esymmTuple_apply] using h a
  have h1 := congr_arg (eval (1 : Fin 2 → ℂ)) hzero
  simp at h1

/-! ### Section 1 & Section 4, Example 1: $\mathbb{F}_2[X_1, X_2]$ ($q = 2, n = 2$) -/

theorem wm_zmod2_2 : wm (ZMod 2) 2 = 3 := by decide
theorem card_mon_zmod2_2 : Fintype.card (Mon (ZMod 2) 2) = 4 := by decide

theorem finrank_algebraicRelationSubmodule_zmod2_2 :
    Module.finrank (ZMod 2) (algebraicRelationSubmodule (ZMod 2) 2) = 1 := by
  rw [finrank_algebraicRelationSubmodule_eq_sub_wm, wm_zmod2_2, ZMod.card]
  decide

/-- Verification of all $3 \times 4$ entries of `evaluationMatrix (ZMod 2) 2`
(Section 4, lines 387–393). -/
theorem evaluationMatrix_zmod2_2_table (r : Fin 3) (c : Fin 4) :
    evaluationMatrix (ZMod 2) 2 (wm22 r) (mon22 c) = matrixTable22 r c := by
  rw [evaluationMatrix_apply, Fin.prod_univ_two, esymmTuple_two_0, esymmTuple_two_1]
  dsimp [wm22, mon22]
  rw [mkMon_apply, mkMon_apply]
  fin_cases r <;> revert c <;> decide

theorem relF2_2_coe : (relF2_2 : MvPolynomial (Fin 2) (ZMod 2)) = X 0 * X 1 := by
  change monPoly (mkMon (ZMod 2) ![1, 1]) = X 0 * X 1
  rw [monPoly_eq_prod_X_pow, Fin.prod_univ_two]; simp

theorem relF2_2_eval_esymmTuple (a : Fin 2 → ZMod 2) :
    eval (esymmTuple a) relF2_2.1 = 0 := by
  simp only [relF2_2, eval_monTerm_two, pow_one, esymmTuple_two_0, esymmTuple_two_1]
  generalize a 0 = a₀, a 1 = a₁; revert a₀ a₁; decide

/-- The introductory identity $e_1(X_1, X_2) e_2(X_1, X_2) = 0$ as a polynomial function
$\mathbb{F}_2^2 \to \mathbb{F}_2$ (Section 1, lines 112–114). -/
theorem esymm_mul_eval_zmod2_2 (a : Fin 2 → ZMod 2) :
    eval a (esymmPoly (ZMod 2) 2 1 * esymmPoly (ZMod 2) 2 2) = 0 := by
  have h := relF2_2_eval_esymmTuple a
  simp only [relF2_2, eval_monTerm_two, pow_one] at h
  rw [map_mul]
  exact h

theorem relF2_2_mem : relF2_2 ∈ algebraicRelationSubmodule (ZMod 2) 2 := by
  rw [mem_algebraicRelationSubmodule_iff_forall_eval]; exact relF2_2_eval_esymmTuple

theorem relF2_2_ne_zero : relF2_2 ≠ 0 := by
  intro h
  have h1 : (monBasis (ZMod 2) 2).repr relF2_2 (mkMon (ZMod 2) ![1, 1]) = 1 := by simp [relF2_2]
  rw [h, map_zero, Finsupp.zero_apply] at h1; exact one_ne_zero h1.symm

theorem mon_zmod2_2_cases (m : Mon (ZMod 2) 2) :
    m = mon22 0 ∨ m = mon22 1 ∨ m = mon22 2 ∨ m = mon22 3 := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have h0 : m.1 0 = 0 ∨ m.1 0 = 1 := by have := m.2 0; omega
  have h1 : m.1 1 = 0 ∨ m.1 1 = 1 := by have := m.2 1; omega
  have hm : m = mkMon (ZMod 2) ![m.1 0, m.1 1] (fun i ↦ by fin_cases i <;> exact m.2 _) := by
    apply Subtype.ext; ext i; fin_cases i <;> simp
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; rw [hm]; simp [mon22, monExp22, h0, h1]
  · right; right; left; rw [hm]; simp [mon22, monExp22, h0, h1]
  · right; left; rw [hm]; simp [mon22, monExp22, h0, h1]
  · right; right; right; rw [hm]; simp [mon22, monExp22, h0, h1]

/-- Every relation $P \in \mathcal{I}(2, 2)$ has the parametric form $P = t E_1 E_2$ for a
scalar $t \in \mathbb{F}_2$ (Section 4, lines 396–402). -/
theorem mem_algebraicRelationSubmodule_zmod2_2_iff
    (P : RestrictedMvPolynomial (ZMod 2) 2) :
    P ∈ algebraicRelationSubmodule (ZMod 2) 2 ↔ ∃ t : ZMod 2, P = t • relF2_2 := by
  constructor
  · intro hP
    rw [mem_algebraicRelationSubmodule_iff_forall_eval] at hP
    let b := monBasis (ZMod 2) 2
    refine ⟨b.repr P (mon22 3), ?_⟩
    have hP_exp : P =
        b.repr P (mon22 0) • monTerm (ZMod 2) ![0, 0] +
        b.repr P (mon22 1) • monTerm (ZMod 2) ![1, 0] +
        b.repr P (mon22 2) • monTerm (ZMod 2) ![0, 1] +
        b.repr P (mon22 3) • relF2_2 := by
      apply b.repr.injective; ext m
      rcases mon_zmod2_2_cases m with rfl | rfl | rfl | rfl <;>
        simp [b, mon22, monExp22, relF2_2]
    have h00 : eval (esymmTuple (wm22 0).1) P.1 = 0 := hP (wm22 0).1
    have h01 : eval (esymmTuple (wm22 1).1) P.1 = 0 := hP (wm22 1).1
    have h11 : eval (esymmTuple (wm22 2).1) P.1 = 0 := hP (wm22 2).1
    rw [hP_exp] at h00 h01 h11
    simp only [eval_coe_add, eval_coe_smul, relF2_2, eval_monTerm_two, esymmTuple_two_0,
      esymmTuple_two_1, wm22, wmExp22] at h00 h01 h11
    have htwo : (1 + 1 : ZMod 2) = 0 := rfl
    have hy0 : b.repr P (mon22 0) = 0 := by simpa [htwo] using h00
    have hy1 : b.repr P (mon22 1) = 0 := by simpa [htwo, hy0] using h01
    have hy2 : b.repr P (mon22 2) = 0 := by simpa [htwo, hy0] using h11
    conv_lhs => rw [hP_exp]
    rw [hy0, hy1, hy2]
    simp only [zero_smul, zero_add]
  · rintro ⟨t, rfl⟩; exact Submodule.smul_mem _ t relF2_2_mem

/-- $\mathcal{I}(2, 2) = \{0, E_1 E_2\}$ (Section 4, line 402). -/
theorem mem_algebraicRelationSubmodule_zmod2_2_iff_eq
    (P : RestrictedMvPolynomial (ZMod 2) 2) :
    P ∈ algebraicRelationSubmodule (ZMod 2) 2 ↔ P = 0 ∨ P = relF2_2 := by
  rw [mem_algebraicRelationSubmodule_zmod2_2_iff]
  constructor
  · rintro ⟨t, rfl⟩
    fin_cases t
    · left; exact zero_smul (ZMod 2) relF2_2
    · right; exact one_smul (ZMod 2) relF2_2
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-! ### Section 4, Example 2: $\mathbb{F}_2[X_1, X_2, X_3]$ ($q = 2, n = 3$, lines 411–443) -/

theorem wm_zmod2_3 : wm (ZMod 2) 3 = 4 := by decide
theorem card_mon_zmod2_3 : Fintype.card (Mon (ZMod 2) 3) = 8 := by decide

theorem finrank_algebraicRelationSubmodule_zmod2_3 :
    Module.finrank (ZMod 2) (algebraicRelationSubmodule (ZMod 2) 3) = 4 := by
  rw [finrank_algebraicRelationSubmodule_eq_sub_wm, wm_zmod2_3, ZMod.card]
  decide

/-- Verification of all $4 \times 8$ entries of `evaluationMatrix (ZMod 2) 3`
(Section 4, lines 413–420). -/
theorem evaluationMatrix_zmod2_3_table (r : Fin 4) (c : Fin 8) :
    evaluationMatrix (ZMod 2) 3 (wm23 r) (mon23 c) = matrixTable23 r c := by
  rw [evaluationMatrix_apply, Fin.prod_univ_three, esymmTuple_three_0, esymmTuple_three_1,
    esymmTuple_three_2]
  dsimp [wm23, mon23]
  rw [mkMon_apply, mkMon_apply, mkMon_apply]
  fin_cases r <;> revert c <;> decide

theorem basisF2_3_eval_esymmTuple (i : Fin 4) (a : Fin 3 → ZMod 2) :
    eval (esymmTuple a) (basisF2_3 i).1 = 0 := by
  fin_cases i <;>
    (simp only [basisF2_3, eval_coe_add, eval_monTerm_three,
      esymmTuple_three_0, esymmTuple_three_1, esymmTuple_three_2]
     generalize a 0 = a₀, a 1 = a₁, a 2 = a₂; revert a₀ a₁ a₂; decide)

theorem basisF2_3_mem (i : Fin 4) : basisF2_3 i ∈ algebraicRelationSubmodule (ZMod 2) 3 := by
  rw [mem_algebraicRelationSubmodule_iff_forall_eval]; exact basisF2_3_eval_esymmTuple i

theorem linearIndependent_basisF2_3 : LinearIndependent (ZMod 2) basisF2_3 := by
  refine linearIndependent_of_monBasis_repr basisF2_3 pivotMonF2_3 ?_
  intro i j
  fin_cases j <;>
    (simp only [basisF2_3, pivotMonF2_3, monBasis_repr_add, monBasis_repr_monTerm]
     revert i; decide)

/-- The $4$ relations `basisF2_3` form an $\mathbb{F}_2$-basis of $\mathcal{I}(2, 3)$
(Section 4, lines 436–443). -/
noncomputable def basis_F2_3 :
    Module.Basis (Fin 4) (ZMod 2) (algebraicRelationSubmodule (ZMod 2) 3) :=
  basisOfLinearIndependentAlgebraicRelationSubmodule basisF2_3 basisF2_3_mem
    linearIndependent_basisF2_3 finrank_algebraicRelationSubmodule_zmod2_3

theorem span_basisF2_3_eq_top :
    Submodule.span (ZMod 2) (Set.range basisF2_3) = algebraicRelationSubmodule (ZMod 2) 3 :=
  span_eq_algebraicRelationSubmodule_of_linearIndependent basisF2_3 basisF2_3_mem
    linearIndependent_basisF2_3 finrank_algebraicRelationSubmodule_zmod2_3

/-- Enumeration `Fin 4 ≃ WM (ZMod 2) 3` matching the row order of `matrixTable23`. -/
noncomputable def wm23Equiv : Fin 4 ≃ WM (ZMod 2) 3 :=
  Equiv.ofBijective wm23 ((Fintype.bijective_iff_injective_and_card wm23).mpr
    ⟨fun a b hab ↦ by
      have hv : ∀ i : Fin 3, (wm23 a).1 i = (wm23 b).1 i := fun i ↦
        congr_fun (congr_arg Subtype.val hab) i
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hv; decide),
     by rw [Fintype.card_fin, ← wm_def, wm_zmod2_3]⟩)

/-- Enumeration `Fin 8 ≃ Mon (ZMod 2) 3` matching the column order of `matrixTable23`. -/
noncomputable def mon23Equiv : Fin 8 ≃ Mon (ZMod 2) 3 :=
  Equiv.ofBijective mon23 ((Fintype.bijective_iff_injective_and_card mon23).mpr
    ⟨fun a b hab ↦ by
      have hv : ∀ i : Fin 3, (mon23 a).1 i = (mon23 b).1 i := fun i ↦ by
        simpa [mon23] using congr_fun (congr_arg DFunLike.coe (congr_arg Subtype.val hab)) i
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hv; decide),
     by rw [Fintype.card_fin, card_mon_zmod2_3]⟩)

theorem indexedEvaluationMatrix_zmod2_3_eq :
    indexedEvaluationMatrix wm23Equiv mon23Equiv = matrixTable23 := by
  ext r c
  rw [indexedEvaluationMatrix_apply]
  exact evaluationMatrix_zmod2_3_table r c

theorem rank_matrixTable23 : matrixTable23.rank = 4 := by
  rw [← indexedEvaluationMatrix_zmod2_3_eq]
  exact rank_indexedEvaluationMatrix_eq wm23Equiv mon23Equiv

private def step0aTable23 : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 1, 1]

private def step0bTable23 : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 1, 1]

private def step1Table23 : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0; 0, 1, 1, 1, 1, 1, 1, 1]

private def step2Table23 : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 1, 1, 1, 1, 1]

private lemma finRange_four_eq : List.finRange 4 = [0, 1, 2, 3] := by decide

private lemma apply_addRow_one (M M' : Matrix (Fin 4) (Fin 8) (ZMod 2)) (i j : Fin 4)
    (hdiv : M i ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ = 1 := by decide)
    (hM : ∀ (r : Fin 4) (c : Fin 8),
      (if r = j then M j c - M j ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ * M i c else M r c) =
        M' r c := by intro r c; fin_cases r <;> revert c <;> decide) :
    (GaussOp.addRow i j).apply (M, (1 : Equiv.Perm (Fin 8))) = (M', 1) := by
  rw [GaussOp.apply_addRow i j (Nat.lt_trans i.2 (by decide : 4 < 8)) M 1]
  refine Prod.ext (Matrix.ext fun r c ↦ ?_) rfl
  simp only [Matrix.of_apply, hdiv, div_one]
  exact hM r c

private lemma gaussRunSteps_matrixTable23_state :
    (gaussRunSteps (List.finRange 4) (matrixTable23, Equiv.refl (Fin 8))).2 =
      (reducedTable23, (1 : Equiv.Perm (Fin 8))) := by
  have hadd01 := apply_addRow_one matrixTable23 step0aTable23 0 1
  have hadd02 := apply_addRow_one step0aTable23 step0bTable23 0 2
  have hadd03 := apply_addRow_one step0bTable23 step1Table23 0 3
  have hstep0 : (gaussStep (matrixTable23, (1 : Equiv.Perm (Fin 8))) 0).2 = (step1Table23, 1) := by
    rw [gaussStep_of_lt _ 0 (by decide)]
    dsimp only
    rw [gaussRowSwapOps_of_ne_zero _ (by decide), applyGaussOps_nil,
      gaussColSwapOps_of_ne_zero _ (by decide), applyGaussOps_nil]
    have he0 : gaussElimOps matrixTable23 0 0 =
        [GaussOp.addRow 0 1, GaussOp.addRow 0 2, GaussOp.addRow 0 3] := by
      rw [gaussElimOps_def, finRange_four_eq]; decide
    change applyGaussOps (gaussElimOps matrixTable23 0 0) (matrixTable23, 1) = _
    rw [he0, applyGaussOps_cons, hadd01, applyGaussOps_cons, hadd02, applyGaussOps_cons, hadd03,
      applyGaussOps_nil]
  have hadd13 := apply_addRow_one step1Table23 step2Table23 1 3
  have hstep1 : (gaussStep (step1Table23, (1 : Equiv.Perm (Fin 8))) 1).2 = (step2Table23, 1) := by
    rw [gaussStep_of_lt _ 1 (by decide)]
    dsimp only
    rw [gaussRowSwapOps_of_ne_zero _ (by decide), applyGaussOps_nil,
      gaussColSwapOps_of_ne_zero _ (by decide), applyGaussOps_nil]
    have he1 : gaussElimOps step1Table23 1 1 = [GaussOp.addRow 1 3] := by
      rw [gaussElimOps_def, finRange_four_eq]; decide
    change applyGaussOps (gaussElimOps step1Table23 1 1) (step1Table23, 1) = _
    rw [he1, applyGaussOps_cons, hadd13, applyGaussOps_nil]
  have hadd23 := apply_addRow_one step2Table23 reducedTable23 2 3
  have hstep2 : (gaussStep (step2Table23, (1 : Equiv.Perm (Fin 8))) 2).2 = (reducedTable23, 1) := by
    rw [gaussStep_of_lt _ 2 (by decide)]
    dsimp only
    rw [gaussRowSwapOps_of_ne_zero _ (by decide), applyGaussOps_nil,
      gaussColSwapOps_of_ne_zero _ (by decide), applyGaussOps_nil]
    have he2 : gaussElimOps step2Table23 2 2 = [GaussOp.addRow 2 3] := by
      rw [gaussElimOps_def, finRange_four_eq]; decide
    change applyGaussOps (gaussElimOps step2Table23 2 2) (step2Table23, 1) = _
    rw [he2, applyGaussOps_cons, hadd23, applyGaussOps_nil]
  have hstep3 : (gaussStep (reducedTable23, (1 : Equiv.Perm (Fin 8))) 3).2 =
      (reducedTable23, 1) := by
    rw [gaussStep_of_lt _ 3 (by decide)]
    dsimp only
    rw [gaussRowSwapOps_of_ne_zero _ (by decide), applyGaussOps_nil,
      gaussColSwapOps_of_ne_zero _ (by decide), applyGaussOps_nil]
    have he3 : gaussElimOps reducedTable23 3 3 = [] := by
      rw [gaussElimOps_def, finRange_four_eq]; decide
    change applyGaussOps (gaussElimOps reducedTable23 3 3) (reducedTable23, 1) = _
    rw [he3, applyGaussOps_nil]
  rw [gaussRunSteps_eq_foldl, finRange_four_eq]
  change (List.foldl (fun acc i ↦ (acc.1 ++ (gaussStep acc.2 i).1, (gaussStep acc.2 i).2))
      ([], (matrixTable23, 1)) [0, 1, 2, 3]).2 = _
  simp only [List.foldl_cons, List.foldl_nil, hstep0, hstep1, hstep2, hstep3]

/-- Executing the deterministic Gauss Algorithm on $M(2, 3)$ reproduces the exact upper-triangular
matrix displayed in Section 4 (lines 422–430). -/
theorem gaussRunSteps_matrixTable23_matrix :
    (gaussRunSteps (List.finRange 4) (matrixTable23, Equiv.refl (Fin 8))).2.1 = reducedTable23 :=
  congr_arg Prod.fst gaussRunSteps_matrixTable23_state

/-- No column swaps occur when running Gauss' Algorithm on $M(2, 3)$. -/
theorem gaussColPerm_matrixTable23 : gaussColPerm matrixTable23 = 1 :=
  congr_arg Prod.snd gaussRunSteps_matrixTable23_state

private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := by
  rw [← neg_one_mul, show (-1 : ZMod 2) = 1 from rfl, one_mul]

private lemma gaussBackSubAux_succ {K : Type*} [Field K] {e u k : ℕ}
    (U : Matrix (Fin e) (Fin u) K) (hu : e + k = u) (t : Fin k → K)
    (rem : ℕ) (hi : e - (rem + 1) < e) :
    gaussBackSubAux U hu t (rem + 1) =
      Function.update (gaussBackSubAux U hu t rem) ⟨e - (rem + 1), hi⟩
        ((-(∑ s : Fin k, U ⟨e - (rem + 1), hi⟩ ⟨e + s.1, by omega⟩ * t s +
            ∑ j : Fin e, if e - (rem + 1) < j.1 then
              U ⟨e - (rem + 1), hi⟩ ⟨j.1, by omega⟩ * gaussBackSubAux U hu t rem j else 0)) /
          U ⟨e - (rem + 1), hi⟩ ⟨e - (rem + 1), by omega⟩) := by
  change (if h : _ then _ else _) = _
  rw [dite_eq_left hi]

/-- Parametric solution of $M(2, 3)$ computed by `gaussBackSubSolution`
(Section 4, line 433). -/
theorem gaussBackSubSolution_matrixTable23 (t : Fin 4 → ZMod 2) :
    gaussBackSubSolution reducedTable23 (show 4 + 4 = 8 from rfl) 1 t =
      ![0, 0, 0, t 0 + t 1 + t 2 + t 3, t 0, t 1, t 2, t 3] := by
  let hu : 4 + 4 = 8 := rfl
  let y := gaussBackSubAux reducedTable23 hu t
  have hstep1 : y 1 = Function.update (y 0) 3 (t 0 + t 1 + t 2 + t 3) := by
    dsimp [y]
    rw [gaussBackSubAux_succ reducedTable23 hu t 0 (by decide)]
    have hy0 : ∀ j : Fin 4, gaussBackSubAux reducedTable23 hu t 0 j = 0 := fun _ ↦ rfl
    have h34 : ∀ s : Fin 4,
        reducedTable23 ⟨4 - (0 + 1), by decide⟩ ⟨4 + s.1, by omega⟩ = 1 :=
      fun s ↦ by fin_cases s <;> decide
    have hd3 : reducedTable23 ⟨4 - (0 + 1), by decide⟩ ⟨4 - (0 + 1), by omega⟩ = 1 := by decide
    simp_rw [hy0, mul_zero, ite_self, Finset.sum_const_zero, add_zero, h34, one_mul]
    rw [Fin.sum_univ_four, hd3, div_one, zmod2_neg_eq_self]
    simp only [add_assoc]
    rfl
  have hy1 : ∀ r : Fin 4, y 1 r = if r = 3 then t 0 + t 1 + t 2 + t 3 else 0 := by
    intro r
    rw [hstep1, Function.update_apply]
    by_cases hr : r = 3
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; rfl
  have hstep2 : y 2 = Function.update (y 1) 2 0 := by
    dsimp [y]
    rw [gaussBackSubAux_succ reducedTable23 hu t 1 (by decide)]
    have h24 : ∀ s : Fin 4,
        reducedTable23 ⟨4 - (1 + 1), by decide⟩ ⟨4 + s.1, by omega⟩ = 0 :=
      fun s ↦ by fin_cases s <;> decide
    have h2j : ∀ j : Fin 4, 4 - (1 + 1) < j.1 →
        reducedTable23 ⟨4 - (1 + 1), by decide⟩ ⟨j.1, by omega⟩ = 0 := by
      intro j hj; revert hj; fin_cases j <;> decide
    have hd2 : reducedTable23 ⟨4 - (1 + 1), by decide⟩ ⟨4 - (1 + 1), by omega⟩ = 1 := by decide
    have hus : (∑ j : Fin 4, if 4 - (1 + 1) < j.1 then
        reducedTable23 ⟨4 - (1 + 1), by decide⟩ ⟨j.1, by omega⟩ *
          gaussBackSubAux reducedTable23 hu t 1 j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hj
        · rw [h2j j hj, zero_mul]
        · rfl
    simp_rw [h24, zero_mul, Finset.sum_const_zero, hus, add_zero, neg_zero, hd2, div_one]
    rfl
  have hy2 : ∀ r : Fin 4, y 2 r = if r = 3 then t 0 + t 1 + t 2 + t 3 else 0 := by
    intro r
    rw [hstep2, Function.update_apply]
    by_cases h2 : r = 2
    · rw [ite_eq_left h2, ite_eq_right (by subst h2; decide)]
    · rw [ite_eq_right h2]; exact hy1 r
  have hstep3 : y 3 = Function.update (y 2) 1 0 := by
    dsimp [y]
    rw [gaussBackSubAux_succ reducedTable23 hu t 2 (by decide)]
    have h14 : ∀ s : Fin 4,
        reducedTable23 ⟨4 - (2 + 1), by decide⟩ ⟨4 + s.1, by omega⟩ = 0 :=
      fun s ↦ by fin_cases s <;> decide
    have h1j : ∀ j : Fin 4, 4 - (2 + 1) < j.1 →
        reducedTable23 ⟨4 - (2 + 1), by decide⟩ ⟨j.1, by omega⟩ = 0 := by
      intro j hj; revert hj; fin_cases j <;> decide
    have hd1 : reducedTable23 ⟨4 - (2 + 1), by decide⟩ ⟨4 - (2 + 1), by omega⟩ = 1 := by decide
    have hus : (∑ j : Fin 4, if 4 - (2 + 1) < j.1 then
        reducedTable23 ⟨4 - (2 + 1), by decide⟩ ⟨j.1, by omega⟩ *
          gaussBackSubAux reducedTable23 hu t 2 j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hj
        · rw [h1j j hj, zero_mul]
        · rfl
    simp_rw [h14, zero_mul, Finset.sum_const_zero, hus, add_zero, neg_zero, hd1, div_one]
    rfl
  have hy3 : ∀ r : Fin 4, y 3 r = if r = 3 then t 0 + t 1 + t 2 + t 3 else 0 := by
    intro r
    rw [hstep3, Function.update_apply]
    by_cases h1 : r = 1
    · rw [ite_eq_left h1, ite_eq_right (by subst h1; decide)]
    · rw [ite_eq_right h1]; exact hy2 r
  have hstep4 : y 4 = Function.update (y 3) 0 0 := by
    dsimp [y]
    rw [gaussBackSubAux_succ reducedTable23 hu t 3 (by decide)]
    have h04 : ∀ s : Fin 4,
        reducedTable23 ⟨4 - (3 + 1), by decide⟩ ⟨4 + s.1, by omega⟩ = 0 :=
      fun s ↦ by fin_cases s <;> decide
    have h0j : ∀ j : Fin 4, 4 - (3 + 1) < j.1 →
        reducedTable23 ⟨4 - (3 + 1), by decide⟩ ⟨j.1, by omega⟩ = 0 := by
      intro j hj; revert hj; fin_cases j <;> decide
    have hd0 : reducedTable23 ⟨4 - (3 + 1), by decide⟩ ⟨4 - (3 + 1), by omega⟩ = 1 := by decide
    have hus : (∑ j : Fin 4, if 4 - (3 + 1) < j.1 then
        reducedTable23 ⟨4 - (3 + 1), by decide⟩ ⟨j.1, by omega⟩ *
          gaussBackSubAux reducedTable23 hu t 3 j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hj
        · rw [h0j j hj, zero_mul]
        · rfl
    simp_rw [h04, zero_mul, Finset.sum_const_zero, hus, add_zero, neg_zero, hd0, div_one]
    rfl
  have hy4 : ∀ r : Fin 4, y 4 r = if r = 3 then t 0 + t 1 + t 2 + t 3 else 0 := by
    intro r
    rw [hstep4, Function.update_apply]
    by_cases h0 : r = 0
    · rw [ite_eq_left h0, ite_eq_right (by subst h0; decide)]
    · rw [ite_eq_right h0]; exact hy3 r
  ext c
  change (let c₀ := (finCongr hu).symm c
    if hc : c₀.1 < 4 then y 4 ⟨c₀.1, hc⟩ else t ⟨c₀.1 - 4, by omega⟩) = _
  fin_cases c <;> simp [hy4, add_assoc]

/-- Minor-based parametric solution `gaussParamSolution` on $M(2, 3)$ matches the paper's explicit
formula `(0, 0, 0, t_0 + t_1 + t_2 + t_3, t_0, t_1, t_2, t_3)` (Section 4, line 433). -/
theorem gaussParamSolution_matrixTable23 (t : Fin 4 → ZMod 2) :
    gaussParamSolution matrixTable23 (gaussColSplit matrixTable23 (show 4 + 4 = 8 from rfl)) t =
      ![0, 0, 0, t 0 + t 1 + t 2 + t 3, t 0, t 1, t 2, t 3] := by
  have h := gaussBackSubSolution_eq_gaussParamSolution matrixTable23
    (show 4 + 4 = 8 from rfl) rank_matrixTable23 t
  rw [← h, gaussRunSteps_matrixTable23_matrix,
    show (gaussRunSteps (List.finRange 4) (matrixTable23, Equiv.refl (Fin 8))).2.2 = 1 from
      gaussColPerm_matrixTable23]
  exact gaussBackSubSolution_matrixTable23 t

/-- The basis `gaussAlgebraicRelationBasis` produced by
`theorem_5_1_gauss_basis_coeffs_mem_primeField` on $M(2, 3)$ coincides with the paper's listed
basis `basisF2_3` up to the free-column order (Section 4, lines 436–443). -/
theorem gaussAlgebraicRelationBasis_zmod2_3_eq (s : Fin 4) :
    (gaussAlgebraicRelationBasis wm23Equiv mon23Equiv (show 4 + 4 = 8 from rfl) s).1 =
      basisF2_3 (![2, 1, 0, 3] s) := by
  apply (monBasis (ZMod 2) 3).repr.injective
  ext m
  obtain ⟨c, rfl⟩ := mon23Equiv.surjective m
  rw [gaussAlgebraicRelationBasis_coe_apply, monBasis_repr_polyFromCoeffs, Function.comp_apply,
    mon23Equiv.symm_apply_apply, indexedEvaluationMatrix_zmod2_3_eq,
    gaussParamSolution_matrixTable23 (Pi.single s 1)]
  fin_cases s <;>
    (simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
     fin_cases c <;>
       simp only [basisF2_3, mon23Equiv, Equiv.coe_ofBijective, mon23, monExp23,
         monBasis_repr_add, monBasis_repr_monTerm, Pi.single_apply,
         Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
         Matrix.tail_cons, Matrix.head_cons, add_zero, zero_add] <;>
       decide)

/-! ### Section 6, Example 1: $\mathbb{F}_3[x_1, x_2]$ ($q = 3, n = 2$, lines 556–562) -/

theorem wm_zmod3_2 : wm (ZMod 3) 2 = 6 := by decide
theorem card_mon_zmod3_2 : Fintype.card (Mon (ZMod 3) 2) = 9 := by decide

theorem finrank_algebraicRelationSubmodule_zmod3_2 :
    Module.finrank (ZMod 3) (algebraicRelationSubmodule (ZMod 3) 2) = 3 := by
  rw [finrank_algebraicRelationSubmodule_eq_sub_wm, wm_zmod3_2, ZMod.card]
  decide

theorem basisF3_2_eval_esymmTuple (i : Fin 3) (a : Fin 2 → ZMod 3) :
    eval (esymmTuple a) (basisF3_2 i).1 = 0 := by
  fin_cases i <;>
    (simp only [basisF3_2, eval_coe_add, eval_coe_smul, eval_monTerm_two,
      esymmTuple_two_0, esymmTuple_two_1]
     generalize a 0 = a₀, a 1 = a₁; revert a₀ a₁; decide)

theorem basisF3_2_mem (i : Fin 3) : basisF3_2 i ∈ algebraicRelationSubmodule (ZMod 3) 2 := by
  rw [mem_algebraicRelationSubmodule_iff_forall_eval]; exact basisF3_2_eval_esymmTuple i

theorem linearIndependent_basisF3_2 : LinearIndependent (ZMod 3) basisF3_2 := by
  refine linearIndependent_of_monBasis_repr basisF3_2 pivotMonF3_2 ?_
  intro i j
  fin_cases j <;>
    (simp only [basisF3_2, pivotMonF3_2,
      monBasis_repr_add, monBasis_repr_smul, monBasis_repr_monTerm]
     revert i; decide)

/-- The $3$ relations `basisF3_2` form an $\mathbb{F}_3$-basis of $\mathcal{I}(3, 2)$
(Section 6, lines 556–562). -/
noncomputable def basis_F3_2 :
    Module.Basis (Fin 3) (ZMod 3) (algebraicRelationSubmodule (ZMod 3) 2) :=
  basisOfLinearIndependentAlgebraicRelationSubmodule basisF3_2 basisF3_2_mem
    linearIndependent_basisF3_2 finrank_algebraicRelationSubmodule_zmod3_2

theorem span_basisF3_2_eq_top :
    Submodule.span (ZMod 3) (Set.range basisF3_2) = algebraicRelationSubmodule (ZMod 3) 2 :=
  span_eq_algebraicRelationSubmodule_of_linearIndependent basisF3_2 basisF3_2_mem
    linearIndependent_basisF3_2 finrank_algebraicRelationSubmodule_zmod3_2

end

end Papers.arxiv_2309_13804
