module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.Defs
public import PaperLib.Algebra.SkewBrace.Cocycle
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Example `\ref{ExampleBonatto}` (`SmallBrace(16, 73)`): Counterexample to Problem 3.4(2)

Formalization of Example `\ref{ExampleBonatto}` and Table `\ref{tab-ex_commut-noestrella}`
(`main.tex`, lines 339–372), constructing the left brace
`SmallBrace(16, 73)` of order $16$ via a trifactorized semidirect product
`BijectiveCocycle.ofTrifactorizationCard` and exhibiting an ideal $I = \langle 2x, y \rangle_+$ of
order $8$ whose star-commutator left ideal $I \ast I + [I, I]_+ = \{0, 2x\}$ has order $2$ and is
not an ideal, answering Problem `\ref{quest:commutadors}` (2) negatively.

## Main declarations

- `Papers.arxiv_2310_07474.BonattoC`, `bonattoA`, `bonattoB`, `bonattoC`, `bonattoC_relations`,
  `bonattoAction`, `bonattoAction_gens`, `bonattoD`, `mem_bonattoD_iff`, `bonattoCocycle`,
  `BonattoBrace`, `bonattoCocycle_table`, `card_bonattoBrace`.
- `Papers.arxiv_2310_07474.bonattoI`, `bonattoTwoB`, `bonattoCommSubbrace`,
  `not_normal_abcInv_subgroup`, `not_isIdeal_bonattoCommSubbrace`,
  `idealCommutator_bonattoI_eq_bonattoTwoB`, `bonattoCommSubbrace_lt_idealCommutator`,
  `idealCommutator_bonattoI_lt_bonattoI`, `exists_leftBrace_star_sup_addComm_lt_idealCommutator`.

## Source correspondence

- `main.tex` (arXiv:2310.07474, `\label{ExampleBonatto}` and Table
  `\ref{tab-ex_commut-noestrella}`, L339–372): `BonattoC`, `bonattoCocycle`, `BonattoBrace`,
  `bonattoCocycle_table`, `bonattoI`, `bonattoTwoB`, `not_normal_abcInv_subgroup`,
  `not_isIdeal_bonattoCommSubbrace`, `idealCommutator_bonattoI_eq_bonattoTwoB`,
  `bonattoCommSubbrace_lt_idealCommutator`.

## Formalization Notes

- `main.tex` (Example `\ref{ExampleBonatto}`, L343): writes
  $a^{-1} c a = c$ (making $C$ abelian and $|D| = 32$ with $D \cap B \neq 1$); the intended
  relation for `SmallGroup(16, 13)` / `SmallBrace(16, 73)` is $a^{-1} c a = c^{-1}$, under which
  $|D| = 16$ and all $16$ entries of Table `\ref{tab-ex_commut-noestrella}` hold verbatim.
- `main.tex` (Example `\ref{ExampleBonatto}`, L371): writes
  $I \ast I \subsetneq [I, I]^B = I$, whereas $|I| = 8$ and $[I, I]^B = \langle 2x, 2y \rangle_+ =
  2B$ has order $4$ (`idealCommutator_bonattoI_eq_bonattoTwoB`,
  `idealCommutator_bonattoI_lt_bonattoI`); Problem `\ref{quest:commutadors}` (2) is still answered
  negatively since $|I \ast I| = 2 < 4 = |[I, I]^B|$.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

section ExampleBonatto

/-- Multiplicative group $C$ of order $16$ in Example `\ref{ExampleBonatto}` (`SmallGroup(16, 13)`,
with corrected relation $a^{-1} c a = c^{-1}$), in normal forms $a^i b^j c^k$. -/
@[ext]
structure BonattoC where
  /-- Exponent of $a$ in $\{0, 1\}$. -/
  aExp : Bool
  /-- Exponent of $b$ in $\{0, 1\}$. -/
  bExp : Bool
  /-- Exponent of $c$ in $\mathbb{Z}/4\mathbb{Z}$. -/
  cExp : ZMod 4
  deriving DecidableEq

/-- Equivalence `BonattoC ≃ Bool × Bool × ZMod 4`. -/
@[expose] def bonattoCEquiv : BonattoC ≃ Bool × Bool × ZMod 4 :=
  ⟨fun g ↦ (g.aExp, g.bExp, g.cExp), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite instance on `BonattoC`. -/
instance instFintypeBonattoC : Fintype BonattoC :=
  Fintype.ofEquiv (Bool × Bool × ZMod 4) bonattoCEquiv.symm

private lemma zmod4_mul_four (x : ZMod 4) : x * 4 = 0 := by
  change x * 0 = 0; exact MulZeroClass.mul_zero x
private lemma zmod4_two_mul_eq_zero {u : ZMod 4} (h : 2 * u = 0) : u = 0 ∨ u = 2 := by
  revert u h; decide

/-- Multiplication on `BonattoC` in normal form $a^i b^j c^k$. -/
@[expose] def bonattoCMul (g h : BonattoC) : BonattoC :=
  ⟨g.aExp != h.aExp, g.bExp != h.bExp, cond h.aExp (-g.cExp) g.cExp + h.cExp +
    cond (g.aExp && h.aExp) 2 0 + cond (g.bExp && h.bExp) 2 0⟩

/-- Inversion on `BonattoC` in normal form $a^i b^j c^k$. -/
@[expose] def bonattoCInv (g : BonattoC) : BonattoC :=
  ⟨g.aExp, g.bExp, -(cond g.aExp (-g.cExp) g.cExp) + cond g.aExp 2 0 + cond g.bExp 2 0⟩

/-- Group structure on `BonattoC` ($|C| = 16$). -/
instance instGroupBonattoC : Group BonattoC where
  one := ⟨false, false, 0⟩
  mul := bonattoCMul
  inv := bonattoCInv
  mul_assoc := fun ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ ⟨i₃, j₃, k₃⟩ ↦ by
    ext
    · cases i₁ <;> cases i₂ <;> cases i₃ <;> rfl
    · cases j₁ <;> cases j₂ <;> cases j₃ <;> rfl
    · change (bonattoCMul (bonattoCMul ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩) ⟨i₃, j₃, k₃⟩).cExp =
        (bonattoCMul ⟨i₁, j₁, k₁⟩ (bonattoCMul ⟨i₂, j₂, k₂⟩ ⟨i₃, j₃, k₃⟩)).cExp
      have hmod : ∀ x y : ZMod 4, x = y ↔ x - y = 0 := fun _ _ ↦ sub_eq_zero.symm
      dsimp only [bonattoCMul]
      cases i₁ <;> cases i₂ <;> cases i₃ <;> cases j₁ <;> cases j₂ <;> cases j₃ <;>
        (simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
          Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false]
         rw [hmod]; ring_nf; first | done | rfl)
  one_mul := fun ⟨i, j, k⟩ ↦ by
    change bonattoCMul ⟨false, false, 0⟩ ⟨i, j, k⟩ = ⟨i, j, k⟩
    ext <;> dsimp only [bonattoCMul] <;> cases i <;> cases j <;> simp
  mul_one := fun ⟨i, j, k⟩ ↦ by
    change bonattoCMul ⟨i, j, k⟩ ⟨false, false, 0⟩ = ⟨i, j, k⟩
    ext <;> dsimp only [bonattoCMul] <;> cases i <;> cases j <;> simp
  inv_mul_cancel := fun ⟨i, j, k⟩ ↦ by
    change bonattoCMul (bonattoCInv ⟨i, j, k⟩) ⟨i, j, k⟩ = ⟨false, false, 0⟩
    ext
    · cases i <;> rfl
    · cases j <;> rfl
    · dsimp only [bonattoCMul, bonattoCInv]
      cases i <;> cases j <;>
        (simp only [Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false]
         ring_nf; first | done | rfl)

/-- Generator $a \in C$. -/
@[expose] def bonattoA : BonattoC := ⟨true, false, 0⟩
/-- Generator $b \in C$. -/
@[expose] def bonattoB : BonattoC := ⟨false, true, 0⟩
/-- Generator $c \in C$. -/
@[expose] def bonattoC : BonattoC := ⟨false, false, 1⟩

/-- Cardinality $|C| = 16$. -/
theorem card_bonattoC : Nat.card BonattoC = 16 := by rw [Nat.card_eq_fintype_card]; decide

/-- Defining presentation relations of $C$ (with the corrected relation $a^{-1} c a = c^{-1}$). -/
theorem bonattoC_relations :
    bonattoC ^ 4 = 1 ∧ bonattoA ^ 2 = bonattoC ^ 2 ∧ bonattoB ^ 2 = bonattoC ^ 2 ∧
      (bonattoA * bonattoB⁻¹) ^ 2 = 1 ∧ bonattoB⁻¹ * bonattoC * bonattoB = bonattoC ∧
      bonattoA⁻¹ * bonattoC * bonattoA = bonattoC⁻¹ := by decide

/-- Parity predicate on $\mathbb{Z}/4\mathbb{Z}$. -/
@[expose] def bonattoOdd (k : ZMod 4) : Bool := k == 1 || k == 3

/-- Linear action $\lambda_g : (\mathbb{Z}/4\mathbb{Z})^2 \to (\mathbb{Z}/4\mathbb{Z})^2$. -/
@[expose] def bonattoAct (g : BonattoC) (p : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  let c := bonattoOdd g.cExp
  (cond c (-p.1) p.1 + cond (g.bExp != c) (2 * p.2) 0,
   cond ((g.aExp != g.bExp) != c) (2 * p.1) 0 + cond (g.aExp != c) (-p.2) p.2)

private lemma bonattoAct_add : ∀ (g : BonattoC) (p q : ZMod 4 × ZMod 4),
    bonattoAct g (p + q) = bonattoAct g p + bonattoAct g q := fun ⟨i, j, k⟩ ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ by
  ext <;> dsimp only [bonattoAct, Prod.fst_add, Prod.snd_add] <;>
    cases i <;> cases j <;> cases bonattoOdd k <;>
    (simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
      Bool.cond_true, Bool.cond_false]; ring)

private lemma bonattoAct_one : ∀ p : ZMod 4 × ZMod 4, bonattoAct 1 p = p :=
  fun ⟨u, v⟩ ↦ by
    change bonattoAct ⟨false, false, 0⟩ (u, v) = (u, v)
    have h0 : bonattoOdd 0 = false := rfl
    ext <;> dsimp only [bonattoAct] <;> rw [h0] <;>
      (simp only [bne_self_eq_false, Bool.cond_false]; ring)

private lemma bonattoAct_mul : ∀ (g h : BonattoC) (p : ZMod 4 × ZMod 4),
    bonattoAct (g * h) p = bonattoAct g (bonattoAct h p) :=
  fun ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ ⟨u, v⟩ ↦ by
    have hodd : bonattoOdd (bonattoCMul ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩).cExp =
        (bonattoOdd k₁ != bonattoOdd k₂) := by
      cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> rfl
    have hmod : ∀ x y : ZMod 4, x = y ↔ x - y = 0 := fun _ _ ↦ sub_eq_zero.symm
    change bonattoAct (bonattoCMul ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩) (u, v) = _
    ext <;> dsimp only [bonattoAct] <;> rw [hodd] <;> dsimp only [bonattoCMul] <;>
      cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
      cases bonattoOdd k₁ <;> cases bonattoOdd k₂ <;>
      (simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
        Bool.cond_true, Bool.cond_false]
       rw [hmod]; ring_nf; first | done | simp [zmod4_mul_four])

/-- Action homomorphism $\varphi : C \to \mathrm{Aut}(\mathrm{Multiplicative}(
\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}))$. -/
def bonattoAction : BonattoC →* MulAut (Multiplicative (ZMod 4 × ZMod 4)) where
  toFun g :=
    { toFun := fun m ↦ Multiplicative.ofAdd (bonattoAct g m.toAdd)
      invFun := fun m ↦ Multiplicative.ofAdd (bonattoAct g⁻¹ m.toAdd)
      left_inv := fun m ↦ by
        change Multiplicative.ofAdd (bonattoAct g⁻¹ (bonattoAct g m.toAdd)) = m
        rw [← bonattoAct_mul, inv_mul_cancel, bonattoAct_one]; rfl
      right_inv := fun m ↦ by
        change Multiplicative.ofAdd (bonattoAct g (bonattoAct g⁻¹ m.toAdd)) = m
        rw [← bonattoAct_mul, mul_inv_cancel, bonattoAct_one]; rfl
      map_mul' := fun m n ↦ congrArg Multiplicative.ofAdd (bonattoAct_add g m.toAdd n.toAdd) }
  map_one' := MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (bonattoAct_one m.toAdd)
  map_mul' g h := MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (bonattoAct_mul g h m.toAdd)

/-- Verification of the six generator action formulas in Example `\ref{ExampleBonatto}`. -/
theorem bonattoAction_gens :
    bonattoAct bonattoA (1, 0) = (1, 2) ∧ bonattoAct bonattoA (0, 1) = (0, -1) ∧
      bonattoAct bonattoB (1, 0) = (1, 2) ∧ bonattoAct bonattoB (0, 1) = (2, 1) ∧
      bonattoAct bonattoC (1, 0) = (3, 2) ∧ bonattoAct bonattoC (0, 1) = (2, 3) := by decide

/-- Explicit formula for the bijective $1$-cocycle $\delta$ of Table
`\ref{tab-ex_commut-noestrella}`. -/
@[expose] def bonattoDelta (g : BonattoC) : ZMod 4 × ZMod 4 :=
  match g.aExp, g.bExp with
  | false, false => (g.cExp, g.cExp) | true, false => (1 + g.cExp, g.cExp)
  | false, true => (-g.cExp, 1 - g.cExp) | true, true => (1 - g.cExp, 3 - g.cExp)

/-- Explicit inverse of `bonattoDelta`. -/
@[expose] def bonattoDeltaInv (p : ZMod 4 × ZMod 4) : BonattoC :=
  let d := p.1 - p.2
  if d == 0 then ⟨false, false, p.2⟩ else if d == 1 then ⟨true, false, p.2⟩
  else if d == 3 then ⟨false, true, -p.1⟩ else ⟨true, true, 1 - p.1⟩

private lemma bonattoDelta_left_inv : ∀ g : BonattoC, bonattoDeltaInv (bonattoDelta g) = g :=
  fun ⟨i, j, k⟩ ↦ by cases i <;> cases j <;> fin_cases k <;> rfl

private lemma bonattoDelta_right_inv :
    ∀ p : ZMod 4 × ZMod 4, bonattoDelta (bonattoDeltaInv p) = p :=
  fun ⟨u, v⟩ ↦ by fin_cases u <;> fin_cases v <;> rfl

private lemma bonattoDelta_cocycle : ∀ g h : BonattoC,
    bonattoDelta (g * h) = bonattoDelta g + bonattoAct g (bonattoDelta h) :=
  fun ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ ↦ by
    cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> rfl

/-- The subgroup $D = \langle xa, yb, xyc \rangle \le (B, +) \rtimes_\varphi C$ of Example
`\ref{ExampleBonatto}` (L350). -/
noncomputable def bonattoD : Subgroup (SemidirectProduct (Multiplicative (ZMod 4 × ZMod 4))
    BonattoC bonattoAction) :=
  Subgroup.closure
    {⟨Multiplicative.ofAdd (1, 0), bonattoA⟩,
     ⟨Multiplicative.ofAdd (0, 1), bonattoB⟩,
     ⟨Multiplicative.ofAdd (1, 1), bonattoC⟩}

/-- Exact membership characterization of $D$: $(b, g) \in D \iff b = \delta(g)$. -/
theorem mem_bonattoD_iff
    {x : SemidirectProduct (Multiplicative (ZMod 4 × ZMod 4)) BonattoC bonattoAction} :
    x ∈ bonattoD ↔ x.left = Multiplicative.ofAdd (bonattoDelta x.right) := by
  let S : Subgroup (SemidirectProduct (Multiplicative (ZMod 4 × ZMod 4))
      BonattoC bonattoAction) :=
    { carrier := {y | y.left = Multiplicative.ofAdd (bonattoDelta y.right)}
      one_mem' := rfl
      mul_mem' := fun {y z} hy hz ↦ by
        change y.left * bonattoAction y.right z.left =
          Multiplicative.ofAdd (bonattoDelta (y.right * z.right))
        rw [hy, hz, bonattoDelta_cocycle]; rfl
      inv_mem' := fun {y} hy ↦ by
        change bonattoAction y.right⁻¹ y.left⁻¹ =
          Multiplicative.ofAdd (bonattoDelta y.right⁻¹)
        rw [hy]
        have hinv : bonattoAct y.right⁻¹ (-(bonattoDelta y.right)) = bonattoDelta y.right⁻¹ := by
          generalize y.right = g; rcases g with ⟨i, j, k⟩
          cases i <;> cases j <;> fin_cases k <;> rfl
        exact congrArg Multiplicative.ofAdd hinv }
  refine ⟨fun hx ↦ (Subgroup.closure_le (K := S).mpr ?_) hx, fun hx ↦ ?_⟩
  · rintro y (rfl | rfl | rfl) <;> rfl
  · let G := SemidirectProduct (Multiplicative (ZMod 4 × ZMod 4)) BonattoC bonattoAction
    let mkG (p : ZMod 4 × ZMod 4) (g : BonattoC) : G := ⟨Multiplicative.ofAdd p, g⟩
    have hdA : mkG (1, 0) bonattoA ∈ bonattoD :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hdB : mkG (0, 1) bonattoB ∈ bonattoD :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hdC : mkG (1, 1) bonattoC ∈ bonattoD :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _)))
    have hmul : ∀ {p₁ p₂ : ZMod 4 × ZMod 4} {g₁ g₂ : BonattoC},
        mkG p₁ g₁ ∈ bonattoD → mkG p₂ g₂ ∈ bonattoD →
        mkG (p₁ + bonattoAct g₁ p₂) (g₁ * g₂) ∈ bonattoD := fun {p₁ p₂ g₁ g₂} h₁ h₂ ↦ by
      have hm := bonattoD.mul_mem h₁ h₂
      have heq : mkG p₁ g₁ * mkG p₂ g₂ = mkG (p₁ + bonattoAct g₁ p₂) (g₁ * g₂) := by
        apply SemidirectProduct.ext <;> rfl
      exact heq ▸ hm
    have hdC2 : mkG (2, 2) ⟨false, false, 2⟩ ∈ bonattoD := by
      have heq : mkG ((1, 1) + bonattoAct bonattoC (1, 1)) (bonattoC * bonattoC) =
          mkG (2, 2) ⟨false, false, 2⟩ := rfl
      exact heq ▸ hmul hdC hdC
    have hdC3 : mkG (3, 3) ⟨false, false, 3⟩ ∈ bonattoD := by
      have heq : mkG ((2, 2) + bonattoAct ⟨false, false, 2⟩ (1, 1))
          ((⟨false, false, 2⟩ : BonattoC) * bonattoC) = mkG (3, 3) ⟨false, false, 3⟩ := rfl
      exact heq ▸ hmul hdC2 hdC
    have hdAB : mkG (1, 3) ⟨true, true, 0⟩ ∈ bonattoD := by
      have heq : mkG ((1, 0) + bonattoAct bonattoA (0, 1)) (bonattoA * bonattoB) =
          mkG (1, 3) ⟨true, true, 0⟩ := rfl
      exact heq ▸ hmul hdA hdB
    have hpowC : ∀ k : ZMod 4, mkG (bonattoDelta ⟨false, false, k⟩) ⟨false, false, k⟩ ∈ bonattoD :=
      fun k ↦ by fin_cases k; (· exact bonattoD.one_mem); (· exact hdC); (· exact hdC2); exact hdC3
    have hword : ∀ g : BonattoC, mkG (bonattoDelta g) g ∈ bonattoD := by
      rintro ⟨i, j, k⟩
      cases i <;> cases j
      · exact hpowC k
      · have heq : mkG ((0, 1) + bonattoAct bonattoB (bonattoDelta ⟨false, false, k⟩))
            (bonattoB * ⟨false, false, k⟩) = mkG (bonattoDelta ⟨false, true, k⟩) ⟨false, true, k⟩ :=
          by fin_cases k <;> rfl
        exact heq ▸ hmul hdB (hpowC k)
      · have heq : mkG ((1, 0) + bonattoAct bonattoA (bonattoDelta ⟨false, false, k⟩))
            (bonattoA * ⟨false, false, k⟩) = mkG (bonattoDelta ⟨true, false, k⟩) ⟨true, false, k⟩ :=
          by fin_cases k <;> rfl
        exact heq ▸ hmul hdA (hpowC k)
      · have heq : mkG ((1, 3) + bonattoAct ⟨true, true, 0⟩ (bonattoDelta ⟨false, false, k⟩))
            ((⟨true, true, 0⟩ : BonattoC) * ⟨false, false, k⟩) =
            mkG (bonattoDelta ⟨true, true, k⟩) ⟨true, true, k⟩ :=
          by fin_cases k <;> rfl
        exact heq ▸ hmul hdAB (hpowC k)
    exact (SemidirectProduct.ext hx rfl : x = mkG (bonattoDelta x.right) x.right) ▸ hword x.right

private lemma card_zmod4_prod_eq_bonattoC : Nat.card (ZMod 4 × ZMod 4) = Nat.card BonattoC := by
  rw [Nat.card_eq_fintype_card, card_bonattoC]; decide

private lemma card_bonattoD_eq_bonattoC : Nat.card bonattoD = Nat.card BonattoC :=
  Nat.card_congr
    { toFun := fun d ↦ d.1.right
      invFun := fun g ↦ ⟨⟨Multiplicative.ofAdd (bonattoDelta g), g⟩, mem_bonattoD_iff.mpr rfl⟩
      left_inv := fun ⟨_, hd⟩ ↦
        Subtype.ext (SemidirectProduct.ext (mem_bonattoD_iff.mp hd).symm rfl)
      right_inv := fun _ ↦ rfl }

private lemma disjoint_inl_bonattoD : Disjoint SemidirectProduct.inl.range bonattoD := by
  rw [Subgroup.disjoint_def]
  intro x hxK hxD
  have hr : x.right = 1 := by obtain ⟨_, rfl⟩ := hxK; rfl
  have hl : x.left = 1 := by rw [mem_bonattoD_iff.mp hxD, hr]; rfl
  exact SemidirectProduct.ext hl hr

private lemma disjoint_bonattoD_inr : Disjoint bonattoD SemidirectProduct.inr.range := by
  rw [Subgroup.disjoint_def]
  intro x hxD hxR
  have hl : x.left = 1 := by obtain ⟨_, rfl⟩ := hxR; rfl
  have hdel : bonattoDelta x.right = (0, 0) :=
    Multiplicative.ofAdd.injective (hl ▸ mem_bonattoD_iff.mp hxD).symm
  have hr : x.right = 1 := by
    have h := congrArg bonattoDeltaInv hdel
    rw [bonattoDelta_left_inv] at h
    exact h
  exact SemidirectProduct.ext hl hr

/-- The bijective $1$-cocycle of Example `\ref{ExampleBonatto}` (`SmallBrace(16, 73)`),
constructed from the trifactorized semidirect product via `BijectiveCocycle.ofTrifactorizationCard`.
-/
noncomputable def bonattoCocycle : BijectiveCocycle (ZMod 4 × ZMod 4) BonattoC :=
  BijectiveCocycle.ofTrifactorizationCard bonattoAction bonattoD
    card_zmod4_prod_eq_bonattoC card_bonattoD_eq_bonattoC
    disjoint_inl_bonattoD disjoint_bonattoD_inr

/-- The classical left brace `SmallBrace(16, 73)` of order $16$ from Example
`\ref{ExampleBonatto}`. -/
abbrev BonattoBrace : Type := CocycleBrace bonattoCocycle

/-- Evaluation formula for `bonattoCocycle.toEquiv`. -/
@[simp, grind =] theorem bonattoCocycle_apply (g : BonattoC) :
    bonattoCocycle.toEquiv g = bonattoDelta g :=
  (BijectiveCocycle.ofTrifactorizationCard_mem_D_iff _ _ _ _ _ _ _ _).mp
    (mem_bonattoD_iff.mpr rfl)

/-- Inverse evaluation formula for `bonattoCocycle.toEquiv.symm`. -/
@[simp, grind =] theorem bonattoCocycle_symm_apply (p : ZMod 4 × ZMod 4) :
    bonattoCocycle.toEquiv.symm p = bonattoDeltaInv p :=
  bonattoCocycle.toEquiv.injective (by
    rw [Equiv.apply_symm_apply, bonattoCocycle_apply, bonattoDelta_right_inv])

/-- Verification of all $16$ entries of Table `\ref{tab-ex_commut-noestrella}` (L355–361). -/
theorem bonattoCocycle_table :
    bonattoCocycle.toEquiv 1 = (0, 0) ∧ bonattoCocycle.toEquiv bonattoA = (1, 0) ∧
    bonattoCocycle.toEquiv (bonattoA ^ 2) = (2, 2) ∧
    bonattoCocycle.toEquiv (bonattoA ^ 3) = (3, 2) ∧ bonattoCocycle.toEquiv bonattoB = (0, 1) ∧
    bonattoCocycle.toEquiv (bonattoB ^ 3) = (2, 3) ∧
    bonattoCocycle.toEquiv (bonattoA * bonattoB) = (1, 3) ∧
    bonattoCocycle.toEquiv (bonattoA * bonattoB⁻¹) = (3, 1) ∧
    bonattoCocycle.toEquiv bonattoC = (1, 1) ∧ bonattoCocycle.toEquiv (bonattoC ^ 3) = (3, 3) ∧
    bonattoCocycle.toEquiv (bonattoA * bonattoC) = (2, 1) ∧
    bonattoCocycle.toEquiv (bonattoA * bonattoC⁻¹) = (0, 3) ∧
    bonattoCocycle.toEquiv (bonattoB * bonattoC) = (3, 0) ∧
    bonattoCocycle.toEquiv (bonattoB * bonattoC⁻¹) = (1, 2) ∧
    bonattoCocycle.toEquiv (bonattoA * bonattoB * bonattoC) = (0, 2) ∧
    bonattoCocycle.toEquiv (bonattoA * bonattoB * bonattoC⁻¹) = (2, 0) := by
  simp only [bonattoCocycle_apply]; decide

/-- In `BonattoC`, $a^{-1} c a \neq c$ (witnessing the L343 typographical slip). -/
theorem bonattoA_inv_mul_c_mul_a_ne_c :
    bonattoA⁻¹ * bonattoC * bonattoA ≠ bonattoC := by decide

/-- **Erratum 1 disproof (`main.tex`, L343)**: in any bijective $1$-cocycle $\delta : C \to
(\mathbb{Z}/4\mathbb{Z})^2$ whose action on $a, c \in C$ matches L347–348 and satisfies
$\delta(a) = (1, 0)$, $\delta(c) = (1, 1)$ (from $D = \langle xa, yb, xyc \rangle$), one has
$\delta(ac) = (2, 1) \neq (0, 3) = \delta(ca)$, and hence $a^{-1} c a \neq c$. -/
theorem bonatto_conj_c_ne_self_of_cocycle {C : Type*} [Group C]
    (δ : BijectiveCocycle (ZMod 4 × ZMod 4) C) (a c : C)
    (ha_x : (δ.action a).toAdd (1, 0) = (1, 2))
    (ha_y : (δ.action a).toAdd (0, 1) = (0, -1))
    (hc_x : (δ.action c).toAdd (1, 0) = (3, 2))
    (hδa : δ.toEquiv a = (1, 0)) (hδc : δ.toEquiv c = (1, 1)) :
    a⁻¹ * c * a ≠ c := by
  intro h
  have hcomm : a * c = c * a := by
    calc a * c = a * (a⁻¹ * c * a) := by rw [h]
      _ = c * a := by group
  have h1 : δ.toEquiv (a * c) = (2, 1) := by
    rw [δ.map_mul, hδa, hδc]
    have hxy : ((1, 1) : ZMod 4 × ZMod 4) = (1, 0) + (0, 1) := by decide
    rw [hxy, map_add, ha_x, ha_y]; decide
  have h2 : δ.toEquiv (c * a) = (0, 3) := by
    rw [δ.map_mul, hδc, hδa, hc_x]; decide
  have hEq : ((2, 1) : ZMod 4 × ZMod 4) = (0, 3) := by rw [← h1, hcomm, h2]
  exact (by decide : ((2, 1) : ZMod 4 × ZMod 4) ≠ (0, 3)) hEq

/-- `BonattoBrace` has order $16$. -/
theorem card_bonattoBrace : Nat.card BonattoBrace = 16 := by
  rw [Nat.card_congr (CocycleBrace.equiv bonattoCocycle), Nat.card_eq_fintype_card]; decide

private lemma bonattoBrace_lambda_toAdd (a b : BonattoBrace) :
    (lambdaFun a b).toAdd = bonattoAct (bonattoDeltaInv a.toAdd) b.toAdd := by
  rw [CocycleBrace.lambdaFun_toAdd, bonattoCocycle_symm_apply]; rfl

private lemma bonattoBrace_star_toAdd (a b : BonattoBrace) :
    (star a b).toAdd = bonattoAct (bonattoDeltaInv a.toAdd) b.toAdd - b.toAdd := by
  rw [CocycleBrace.star_toAdd, bonattoCocycle_symm_apply]; rfl

private lemma bonattoAct_fst_two_mul : ∀ (g : BonattoC) (p : ZMod 4 × ZMod 4),
    2 * (bonattoAct g p).1 = 2 * p.1 := fun ⟨i, j, k⟩ ⟨u, v⟩ ↦ by
  cases i <;> cases j <;> fin_cases k <;> fin_cases u <;> fin_cases v <;> decide

private lemma bonattoAct_sub_fst_two_mul : ∀ (g : BonattoC) (p : ZMod 4 × ZMod 4),
    2 * (bonattoAct g p - p).1 = 0 := fun ⟨i, j, k⟩ ⟨u, v⟩ ↦ by
  cases i <;> cases j <;> fin_cases k <;> fin_cases u <;> fin_cases v <;> decide

/-- The ideal $I = \langle 2x, y \rangle_+ = \{(u, v) \mid 2u = 0\}$ of order $8$ in
`BonattoBrace`. -/
noncomputable def bonattoI : Ideal BonattoBrace where
  carrier := {a : BonattoBrace | 2 * a.toAdd.1 = 0}
  zero_mem' := by decide
  add_mem' {a b} ha hb := by
    change 2 * (a.toAdd.1 + b.toAdd.1) = 0; rw [_root_.mul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by change 2 * (-a.toAdd.1) = 0; rw [_root_.mul_neg, ha, neg_zero]
  mul_mem' {a b} ha hb := by
    change 2 * (a * b).toAdd.1 = 0
    rw [mul_eq_add_lambdaFun, CocycleBrace.toAdd_add, Prod.fst_add, _root_.mul_add, ha, zero_add,
      bonattoBrace_lambda_toAdd, bonattoAct_fst_two_mul, hb]
  inv_mem' {a} ha := by
    change 2 * a⁻¹.toAdd.1 = 0
    rw [inv_eq_lambdaFun_inv_neg, bonattoBrace_lambda_toAdd, bonattoAct_fst_two_mul,
      CocycleBrace.toAdd_neg, Prod.fst_neg, _root_.mul_neg, ha, neg_zero]
  add_normal' n hn g := by
    change 2 * (g.toAdd.1 + n.toAdd.1 + -g.toAdd.1) = 0
    rw [add_comm g.toAdd.1 n.toAdd.1, add_assoc, add_neg_cancel, add_zero]; exact hn
  lambda_mem' a x hx := by
    change 2 * (lambdaFun a x).toAdd.1 = 0
    rw [bonattoBrace_lambda_toAdd, bonattoAct_fst_two_mul]; exact hx
  star_right_mem' u _ a := by
    change 2 * (star u a).toAdd.1 = 0
    rw [bonattoBrace_star_toAdd]; exact bonattoAct_sub_fst_two_mul _ _

@[simp, grind =] theorem mem_bonattoI_iff {a : BonattoBrace} :
    a ∈ bonattoI ↔ 2 * a.toAdd.1 = 0 := Iff.rfl

/-- `bonattoI` is additively generated by $2x$ and $y$. -/
theorem bonattoI_toAddSubgroup_eq_closure :
    bonattoI.toAddSubgroup = AddSubgroup.closure
      ({CocycleBrace.ofAdd (2, 0), CocycleBrace.ofAdd (0, 1)} : Set BonattoBrace) := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).mpr ?_)
  · rintro ⟨⟨u, v⟩⟩ ha
    have hu : u = 0 ∨ u = 2 := zmod4_two_mul_eq_zero ha
    have hv : CocycleBrace.ofAdd (0, v) ∈ AddSubgroup.closure
        ({CocycleBrace.ofAdd (2, 0), CocycleBrace.ofAdd (0, 1)} : Set BonattoBrace) := by
      have h1 : (CocycleBrace.ofAdd (0, 1) : BonattoBrace) ∈ AddSubgroup.closure
          ({CocycleBrace.ofAdd (2, 0), CocycleBrace.ofAdd (0, 1)} : Set BonattoBrace) :=
        AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hns := AddSubgroup.nsmul_mem _ h1 v.val
      have heq : v.val • (CocycleBrace.ofAdd (0, 1) : BonattoBrace) =
          CocycleBrace.ofAdd (0, v) := by
        apply CocycleBrace.ext; fin_cases v <;> decide
      exact heq ▸ hns
    rcases hu with rfl | rfl
    · exact hv
    · have heq : (CocycleBrace.ofAdd (2, 0) : BonattoBrace) + CocycleBrace.ofAdd (0, v) =
          CocycleBrace.ofAdd (2, v) := CocycleBrace.ext (by ext <;> simp)
      exact heq ▸ add_mem (AddSubgroup.subset_closure (Set.mem_insert _ _)) hv
  · rintro a (rfl | rfl) <;> change 2 * _ = 0 <;> decide

/-- `bonattoI` has order $8$. -/
theorem card_bonattoI : Nat.card bonattoI = 8 := by
  have e : bonattoI ≃ {p : ZMod 4 × ZMod 4 // 2 * p.1 = 0} :=
    ⟨fun a ↦ ⟨a.1.toAdd, a.2⟩, fun p ↦ ⟨CocycleBrace.ofAdd p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma bonatto_star_bonattoI : ∀ p q : ZMod 4 × ZMod 4, 2 * p.1 = 0 → 2 * q.1 = 0 →
    bonattoAct (bonattoDeltaInv p) q - q = (0, 0) ∨
      bonattoAct (bonattoDeltaInv p) q - q = (2, 0) := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hp hq ↦ by
  rcases zmod4_two_mul_eq_zero hp with rfl | rfl <;>
    rcases zmod4_two_mul_eq_zero hq with rfl | rfl <;>
    fin_cases v₁ <;> fin_cases v₂ <;> decide

private lemma bonatto_lambda_twoX : ∀ g : BonattoC, bonattoAct g (2, 0) = (2, 0) :=
  fun ⟨i, j, k⟩ ↦ by cases i <;> cases j <;> fin_cases k <;> decide

private lemma bonattoCommAddSubgroup_eq_pair :
    ((starSubgroup (bonattoI : Set BonattoBrace) bonattoI ⊔
      starSubgroup (bonattoI : Set BonattoBrace) bonattoI ⊔
      addCommSubgroup (bonattoI : Set BonattoBrace) bonattoI : AddSubgroup BonattoBrace) :
      Set BonattoBrace) = {0, CocycleBrace.ofAdd (2, 0)} := by
  let H : AddSubgroup BonattoBrace :=
    { carrier := {0, CocycleBrace.ofAdd (2, 0)}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (add_zero 0)
        · exact Or.inr (zero_add _)
        · exact Or.inr (add_zero _)
        · exact Or.inl (CocycleBrace.ext (by decide))
      neg_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl neg_zero
        · exact Or.inr (CocycleBrace.ext (by decide)) }
  have hstar_le : starSubgroup (bonattoI : Set BonattoBrace) bonattoI ≤ H :=
    starSubgroup_le_iff.mpr fun u hu v hv ↦ by
      rcases bonatto_star_bonattoI u.toAdd v.toAdd hu hv with h0 | h2
      · exact Or.inl (CocycleBrace.ext (by rw [bonattoBrace_star_toAdd, h0]; rfl))
      · exact Or.inr (CocycleBrace.ext (by rw [bonattoBrace_star_toAdd, h2]))
  have hle : starSubgroup (bonattoI : Set BonattoBrace) bonattoI ⊔
      starSubgroup (bonattoI : Set BonattoBrace) bonattoI ⊔
      addCommSubgroup (bonattoI : Set BonattoBrace) bonattoI ≤ H :=
    sup_le (sup_le hstar_le hstar_le)
      ((addCommSubgroup_coe_le_iff bonattoI.toAddSubgroup bonattoI.toAddSubgroup H).mpr
        fun u _ v _ ↦ (by rw [add_comm u v, add_sub_cancel_right, sub_self] :
          u + v - u - v = 0) ▸ H.zero_mem)
  ext a; refine ⟨fun ha ↦ hle ha, ?_⟩
  rintro (rfl | rfl)
  · exact zero_mem _
  · have hy : (CocycleBrace.ofAdd (0, 1) : BonattoBrace) ∈ bonattoI := by
      rw [mem_bonattoI_iff]; decide
    have hstar : star (CocycleBrace.ofAdd (0, 1) : BonattoBrace) (CocycleBrace.ofAdd (0, 1)) =
        CocycleBrace.ofAdd (2, 0) := CocycleBrace.ext (by rw [bonattoBrace_star_toAdd]; decide)
    exact hstar ▸ AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (star_mem_starSubgroup hy hy))

/-- The left ideal $I \ast I + [I, I]_+ = \{0, 2x\}$ of order $2$ in `BonattoBrace`. -/
noncomputable def bonattoCommSubbrace : Subbrace BonattoBrace :=
  Subbrace.ofLambdaInvariant
    (starSubgroup (bonattoI : Set BonattoBrace) bonattoI ⊔
      starSubgroup (bonattoI : Set BonattoBrace) bonattoI ⊔
      addCommSubgroup (bonattoI : Set BonattoBrace) bonattoI)
    fun a x hx ↦ by
      rw [← SetLike.mem_coe, bonattoCommAddSubgroup_eq_pair] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (lambdaFun_zero_right a)
      · exact Or.inr (CocycleBrace.ext (by rw [bonattoBrace_lambda_toAdd, bonatto_lambda_twoX]))

/-- `bonattoCommSubbrace` has underlying set $\{0, 2x\}$. -/
theorem coe_bonattoCommSubbrace :
    (bonattoCommSubbrace : Set BonattoBrace) = {0, CocycleBrace.ofAdd (2, 0)} :=
  bonattoCommAddSubgroup_eq_pair

/-- `bonattoCommSubbrace` is a left ideal of `BonattoBrace`. -/
theorem isLeftIdeal_bonattoCommSubbrace : bonattoCommSubbrace.IsLeftIdeal :=
  Subbrace.isLeftIdeal_ofLambdaInvariant _ _

/-- `bonattoCommSubbrace` has order $2$. -/
theorem card_bonattoCommSubbrace : Nat.card bonattoCommSubbrace = 2 := by
  have hne : (0 : BonattoBrace) ≠ CocycleBrace.ofAdd (2, 0) := fun h ↦ by
    have h1 := congrArg CocycleBrace.toAdd h; revert h1; decide
  have hmem0 : (0 : BonattoBrace) ∈ bonattoCommSubbrace := by
    rw [← SetLike.mem_coe, coe_bonattoCommSubbrace]; exact Or.inl rfl
  have hmem2 : (CocycleBrace.ofAdd (2, 0) : BonattoBrace) ∈ bonattoCommSubbrace := by
    rw [← SetLike.mem_coe, coe_bonattoCommSubbrace]; exact Or.inr rfl
  have e : bonattoCommSubbrace ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = 0)
      invFun := fun b ↦ if b then ⟨0, hmem0⟩ else ⟨CocycleBrace.ofAdd (2, 0), hmem2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [← SetLike.mem_coe, coe_bonattoCommSubbrace] at hx
        rcases hx with rfl | rfl <;> simp [hne.symm]
      right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- The subgroup $\{1, a b c^{-1}\}$ of `BonattoC` is not normal in `BonattoC` (L371). -/
theorem not_normal_abcInv_subgroup :
    ¬ (Subgroup.closure ({bonattoA * bonattoB * bonattoC⁻¹} : Set BonattoC)).Normal := by
  intro hN
  have hmem : bonattoA * bonattoB * bonattoC ∈
      Subgroup.closure ({bonattoA * bonattoB * bonattoC⁻¹} : Set BonattoC) :=
    (rfl : bonattoA * (bonattoA * bonattoB * bonattoC⁻¹) * bonattoA⁻¹ =
      bonattoA * bonattoB * bonattoC) ▸
      hN.conj_mem _ (Subgroup.subset_closure rfl) bonattoA
  let K : Subgroup BonattoC :=
    { carrier := {1, bonattoA * bonattoB * bonattoC⁻¹}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> decide
      inv_mem' := by rintro x (rfl | rfl) <;> decide }
  have habs : bonattoA * bonattoB * bonattoC ∈ K :=
    ((Subgroup.closure_le K).mpr (by rintro _ rfl; exact Or.inr rfl)) hmem
  rcases habs with h1 | h1 <;> revert h1 <;> decide

private lemma conj_twoX_by_x :
    (CocycleBrace.ofAdd (1, 0) : BonattoBrace) * CocycleBrace.ofAdd (2, 0) *
      (CocycleBrace.ofAdd (1, 0) : BonattoBrace)⁻¹ = CocycleBrace.ofAdd (0, 2) := by
  apply CocycleBrace.ext
  simp only [CocycleBrace.toAdd_mul, CocycleBrace.toAdd_inv, bonattoCocycle_apply,
    bonattoCocycle_symm_apply]
  rfl

/-- `bonattoCommSubbrace` ($I \ast I + [I, I]_+$) is NOT an ideal of `BonattoBrace`. -/
theorem not_isIdeal_bonattoCommSubbrace : ¬ bonattoCommSubbrace.IsIdeal := by
  intro hId
  have h2x : (CocycleBrace.ofAdd (2, 0) : BonattoBrace) ∈ bonattoCommSubbrace := by
    rw [← SetLike.mem_coe, coe_bonattoCommSubbrace]; exact Or.inr rfl
  have hconj : (CocycleBrace.ofAdd (0, 2) : BonattoBrace) ∈ bonattoCommSubbrace :=
    conj_twoX_by_x ▸ hId.2.conj_mem _ h2x (CocycleBrace.ofAdd (1, 0))
  rw [← SetLike.mem_coe, coe_bonattoCommSubbrace] at hconj
  rcases hconj with h0 | h2 <;> (have h := congrArg CocycleBrace.toAdd ‹_›; revert h; decide)

private lemma bonattoAct_fix_twoB : ∀ (g : BonattoC) (p : ZMod 4 × ZMod 4),
    2 * p.1 = 0 ∧ 2 * p.2 = 0 → bonattoAct g p = p := fun ⟨i, j, k⟩ ⟨u, v⟩ hp ↦ by
  rcases zmod4_two_mul_eq_zero hp.1 with rfl | rfl <;>
    rcases zmod4_two_mul_eq_zero hp.2 with rfl | rfl <;>
    cases i <;> cases j <;> fin_cases k <;> decide

private lemma bonattoStar_twoB_mem : ∀ p q : ZMod 4 × ZMod 4, 2 * p.1 = 0 ∧ 2 * p.2 = 0 →
    2 * (bonattoAct (bonattoDeltaInv p) q - q).1 = 0 ∧
      2 * (bonattoAct (bonattoDeltaInv p) q - q).2 = 0 := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hp ↦ by
  rcases zmod4_two_mul_eq_zero hp.1 with rfl | rfl <;>
    rcases zmod4_two_mul_eq_zero hp.2 with rfl | rfl <;>
    fin_cases u₂ <;> fin_cases v₂ <;> decide

/-- The ideal $2B = \langle 2x, 2y \rangle_+ = \{0, 2x, 2y, 2x + 2y\}$ of order $4$ in
`BonattoBrace`. -/
noncomputable def bonattoTwoB : Ideal BonattoBrace where
  carrier := {a : BonattoBrace | 2 * a.toAdd.1 = 0 ∧ 2 * a.toAdd.2 = 0}
  zero_mem' := by decide
  add_mem' {a b} ha hb :=
    ⟨by change 2 * (a.toAdd.1 + b.toAdd.1) = 0; rw [_root_.mul_add, ha.1, hb.1, add_zero],
     by change 2 * (a.toAdd.2 + b.toAdd.2) = 0; rw [_root_.mul_add, ha.2, hb.2, add_zero]⟩
  neg_mem' {a} ha :=
    ⟨by change 2 * (-a.toAdd.1) = 0; rw [_root_.mul_neg, ha.1, neg_zero],
     by change 2 * (-a.toAdd.2) = 0; rw [_root_.mul_neg, ha.2, neg_zero]⟩
  mul_mem' {a b} ha hb := by
    have hlam : lambdaFun a b = b :=
      CocycleBrace.ext (by rw [bonattoBrace_lambda_toAdd]; exact bonattoAct_fix_twoB _ _ hb)
    rw [mul_eq_add_lambdaFun, hlam]
    exact ⟨by change 2 * (a.toAdd.1 + b.toAdd.1) = 0; rw [_root_.mul_add, ha.1, hb.1, add_zero],
      by change 2 * (a.toAdd.2 + b.toAdd.2) = 0; rw [_root_.mul_add, ha.2, hb.2, add_zero]⟩
  inv_mem' {a} ha := by
    have hneg : 2 * (-a).toAdd.1 = 0 ∧ 2 * (-a).toAdd.2 = 0 :=
      ⟨by change 2 * (-a.toAdd.1) = 0; rw [_root_.mul_neg, ha.1, neg_zero],
       by change 2 * (-a.toAdd.2) = 0; rw [_root_.mul_neg, ha.2, neg_zero]⟩
    have hinv : a⁻¹ = -a := by
      rw [inv_eq_lambdaFun_inv_neg]
      exact CocycleBrace.ext (by rw [bonattoBrace_lambda_toAdd]; exact bonattoAct_fix_twoB _ _ hneg)
    exact hinv ▸ hneg
  add_normal' n hn g := by
    have heq : g + n + -g = n := by rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]
    rw [heq]; exact hn
  lambda_mem' a x hx := by
    have heq : lambdaFun a x = x :=
      CocycleBrace.ext (by rw [bonattoBrace_lambda_toAdd]; exact bonattoAct_fix_twoB _ _ hx)
    rw [heq]; exact hx
  star_right_mem' u hu a := by
    change 2 * (star u a).toAdd.1 = 0 ∧ 2 * (star u a).toAdd.2 = 0
    rw [bonattoBrace_star_toAdd]; exact bonattoStar_twoB_mem u.toAdd a.toAdd hu

@[simp, grind =] theorem mem_bonattoTwoB_iff {a : BonattoBrace} :
    a ∈ bonattoTwoB ↔ 2 * a.toAdd.1 = 0 ∧ 2 * a.toAdd.2 = 0 := Iff.rfl

/-- `bonattoTwoB` has order $4$. -/
theorem card_bonattoTwoB : Nat.card bonattoTwoB = 4 := by
  have e : bonattoTwoB ≃ {p : ZMod 4 × ZMod 4 // 2 * p.1 = 0 ∧ 2 * p.2 = 0} :=
    ⟨fun a ↦ ⟨a.1.toAdd, a.2⟩, fun p ↦ ⟨CocycleBrace.ofAdd p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- Exact value of the ideal commutator in Example `\ref{ExampleBonatto}`:
$[I, I]^B = \langle 2x, 2y \rangle_+ = 2B$ (of order $4$, not $I$ of order $8$). -/
theorem idealCommutator_bonattoI_eq_bonattoTwoB :
    idealCommutator bonattoI bonattoI = bonattoTwoB := by
  refine le_antisymm ?_ ?_
  · rw [idealCommutator_def, Ideal.closure_le]
    intro a ha
    rw [bonattoCommAddSubgroup_eq_pair] at ha
    rcases ha with rfl | rfl <;> (rw [SetLike.mem_coe, mem_bonattoTwoB_iff]; decide)
  · have h2x : (CocycleBrace.ofAdd (2, 0) : BonattoBrace) ∈ idealCommutator bonattoI bonattoI := by
      rw [idealCommutator_def]
      exact Ideal.subset_closure (by rw [bonattoCommAddSubgroup_eq_pair]; exact Or.inr rfl)
    have h2y : (CocycleBrace.ofAdd (0, 2) : BonattoBrace) ∈ idealCommutator bonattoI bonattoI :=
      conj_twoX_by_x ▸ (idealCommutator bonattoI bonattoI).mul_conj_mem h2x
        (CocycleBrace.ofAdd (1, 0))
    rintro ⟨⟨u, v⟩⟩ ha
    rcases zmod4_two_mul_eq_zero ha.1 with rfl | rfl <;>
      rcases zmod4_two_mul_eq_zero ha.2 with rfl | rfl
    · exact (idealCommutator bonattoI bonattoI).zero_mem'
    · exact h2y
    · exact h2x
    · exact (CocycleBrace.ext (by decide) :
        (CocycleBrace.ofAdd (2, 0) : BonattoBrace) + CocycleBrace.ofAdd (0, 2) =
          CocycleBrace.ofAdd (2, 2)) ▸ (idealCommutator bonattoI bonattoI).add_mem' h2x h2y

/-- Strict inclusion $I \ast I + [I, I]_+ \subsetneq [I, I]^B$ (order $2 < 4$), answering Problem
`\ref{quest:commutadors}` (2) negatively. -/
theorem bonattoCommSubbrace_lt_idealCommutator :
    bonattoCommSubbrace < (idealCommutator bonattoI bonattoI).toSubbrace :=
  lt_of_le_of_ne (fun _ ha ↦ by rw [idealCommutator_def]; exact Ideal.subset_closure ha)
    fun h ↦ not_isIdeal_bonattoCommSubbrace
      (h.symm ▸ (idealCommutator bonattoI bonattoI).isIdeal_toSubbrace)

/-- Strict inclusion $[I, I]^B \subsetneq I$ (order $4 < 8$), witnessing the sharp correction to
L371 of `main.tex` (which claims $[I, I]^B = I$). -/
theorem idealCommutator_bonattoI_lt_bonattoI :
    idealCommutator bonattoI bonattoI < bonattoI := by
  refine lt_of_le_of_ne (idealCommutator_le_left bonattoI bonattoI) fun h ↦ ?_
  have hy : (CocycleBrace.ofAdd (0, 1) : BonattoBrace) ∈ bonattoTwoB := by
    rw [← idealCommutator_bonattoI_eq_bonattoTwoB, h, mem_bonattoI_iff]; decide
  rw [mem_bonattoTwoB_iff] at hy; revert hy; decide

/-- **Negative answer to Problem `\ref{quest:commutadors}` (2)**: there exists a finite classical
left brace $A$ of order $16$ and an ideal $I \trianglelefteq A$ such that the left ideal
$L = I \ast I + [I, I]_+$ is not an ideal and $L \subsetneq [I, I]^A$. -/
theorem exists_leftBrace_star_sup_addComm_lt_idealCommutator :
    ∃ (A : Type) (_ : LeftBrace A) (I : Ideal A) (L : Subbrace A),
      Nat.card A = 16 ∧ L.toAddSubgroup =
        starSubgroup (I : Set A) I ⊔ starSubgroup (I : Set A) I ⊔ addCommSubgroup (I : Set A) I ∧
      L.IsLeftIdeal ∧ ¬ L.IsIdeal ∧ L < (idealCommutator I I).toSubbrace :=
  ⟨BonattoBrace, inferInstance, bonattoI, bonattoCommSubbrace, card_bonattoBrace, rfl,
    isLeftIdeal_bonattoCommSubbrace, not_isIdeal_bonattoCommSubbrace,
    bonattoCommSubbrace_lt_idealCommutator⟩

end ExampleBonatto

end Papers.arxiv_2310_07474
