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

public import PaperLib.Algebra.SkewBrace.Cocycle
public import Papers.arxiv_2310_07474.Fitting
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Section 6 Example A (`SmallBrace(32, 14649)`): No Idealiser and Erratum 2 Disproof

Formalization of Example `\ref{ex:noidealiser}` and Table `\ref{tb:noidealiser}`
(`main.tex`, L1185–1246), constructing `SmallBrace(32, 14649)` via
`BijectiveCocycle.ofTrifactorizationCard`, verifying all $32$ cocycle entries, showing $S =
\langle 2a_1 + 2a_2 \rangle_+$ has no idealiser, and proving Erratum 2 (Theorem
`\ref{prop:Fiting_autocent_soluble}`, L948): `ExABrace` is solvable with $|\mathrm{Fit}(B)| = 16$,
$|\mathrm{C}_B(\mathrm{Fit}(B))| = 2$, and $|\zeta(\mathrm{Fit}(B))| = 4$.

## Main declarations

- Construction: `ExAB`, `ExAC`, `exAM1`–`exAM5`, `exAC_relations`, `exAAction`, `exAAction_gens`,
  `exAD`, `mem_exAD_iff`, `exACocycle`, `ExABrace`, `exACocycle_table`, `card_exABrace`.
- No idealiser: `exAS`, `exAT`, `exAU`, `card_exAS`, `card_exAT`, `card_exAU`,
  `not_isLeftIdeal_exAS`, `not_isIdeal_exAS`, `isIdeal_exAS_comap_exAT`, `isIdeal_exAS_comap_exAU`,
  `subbrace_closure_exAT_union_exAU`, `no_idealiser_exAS`, `exists_leftBrace_no_idealiser`.
- Erratum 2: `exAI₂`, `exAI₈`, `exAFit`, `isSolvable_exABrace`, `fittingIdeal_exABrace`,
  `card_fittingIdeal_exABrace`, `mem_center_exAFit_iff`, `centralizer_fittingIdeal_exABrace`,
  `card_centralizer_fittingIdeal_exABrace`, `card_center_fittingIdeal_exABrace`,
  `centralizer_fittingIdeal_ne_center_exABrace`, `not_isIdeal_center_fittingIdeal_exABrace`,
  `exists_solvable_leftBrace_centralizer_fittingIdeal_ne_center`.

## Source correspondence & errata

- `main.tex` (arXiv:2310.07474): Example `\label{ex:noidealiser}`,
  Table `\label{tb:noidealiser}` (L1185–1246); Theorem `\label{prop:Fiting_autocent_soluble}`
  (L948).
- L1200 prints $\lambda_{m_1}(a_2) = \lambda_{m_2}(a_2) = a_1 + a_2 + a_3$, whereas Table
  `\ref{tb:noidealiser}` and $C$ uniquely force $\lambda_{m_1}(a_2) = a_1 + a_2$ and
  $\lambda_{m_2}(a_2) = 3a_1 + a_2 + a_3$ (under literal L1200, $\delta(m_4) = 3a_1 + 2a_2$ and
  $S, T$ fail to be subbraces; under the table-compatible action, all $32$ entries and L1205–1245
  hold verbatim).
- **Erratum 2** (L948, L953): `ExABrace` is finite solvable with $|\mathrm{C}_B(\mathrm{Fit}(B))|
  = 2 \neq 4 = |\zeta(\mathrm{Fit}(B))|$ (sharp repair: $\mathrm{C}_B(F) = \zeta(F)_B$).
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

section ExampleA

/-- Additive carrier $B = C_4 \times C_4 \times C_2$ of Example `\ref{ex:noidealiser}`. -/
abbrev ExAB : Type := ZMod 4 × ZMod 4 × ZMod 2

/-- Multiplicative group $C$ of order $32$ in Example `\ref{ex:noidealiser}`, in normal form
$m_1^{e_1} m_2^{e_2} m_3^{e_3} m_4^{e_4} m_5^{e_5}$. -/
@[ext]
structure ExAC where
  /-- Exponent of $m_1$. -/ e₁ : Bool
  /-- Exponent of $m_2$. -/ e₂ : Bool
  /-- Exponent of $m_3$. -/ e₃ : Bool
  /-- Exponent of $m_4$. -/ e₄ : Bool
  /-- Exponent of $m_5$. -/ e₅ : Bool
  deriving DecidableEq

/-- Equivalence `ExAC ≃ Bool × Bool × Bool × Bool × Bool`. -/
@[expose] def exACEquiv : ExAC ≃ Bool × Bool × Bool × Bool × Bool :=
  ⟨fun g ↦ (g.e₁, g.e₂, g.e₃, g.e₄, g.e₅),
   fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite instance on `ExAC`. -/
instance instFintypeExAC : Fintype ExAC :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool) exACEquiv.symm

/-- Carry bit from $m_4^2 = m_5$ during normal-form multiplication on `ExAC`. -/
@[expose] def exACCarry4 (x₁ y₁ x₄ y₄ : Bool) : Bool :=
  (x₄ && y₄) != ((x₄ != y₄) && (x₁ && y₁))

/-- Commutator contribution to $m_5$ from reordering $(m_1, m_2, m_3)$ on `ExAC`. -/
@[expose] def exACComm5 (x₂ x₃ y₁ y₂ y₃ : Bool) : Bool :=
  let z₃ := x₃ != (x₂ && y₁)
  (((((x₃ && y₁) != (x₂ && y₁)) != (x₂ && y₁ && x₃)) != (z₃ && y₂)) != (z₃ && y₃))

/-- Multiplication on `ExAC` in normal form $m_1^{e_1} m_2^{e_2} m_3^{e_3} m_4^{e_4} m_5^{e_5}$. -/
@[expose] def exACMul (x y : ExAC) : ExAC :=
  ⟨x.e₁ != y.e₁, x.e₂ != y.e₂, (x.e₃ != (x.e₂ && y.e₁)) != y.e₃,
   (x.e₄ != y.e₄) != (x.e₁ && y.e₁),
   ((x.e₅ != y.e₅) != exACComm5 x.e₂ x.e₃ y.e₁ y.e₂ y.e₃) != exACCarry4 x.e₁ y.e₁ x.e₄ y.e₄⟩

/-- Inversion on `ExAC` in normal form $m_1^{e_1} m_2^{e_2} m_3^{e_3} m_4^{e_4} m_5^{e_5}$. -/
@[expose] def exACInv (x : ExAC) : ExAC :=
  ⟨x.e₁, x.e₂, x.e₃ != (x.e₁ && x.e₂), x.e₄ != x.e₁,
   ((((((((x.e₅ != x.e₄) != x.e₃) != (x.e₂ && x.e₃)) != x.e₁) !=
     (x.e₁ && x.e₄)) != (x.e₁ && x.e₃)) != (x.e₁ && x.e₂)) != (x.e₁ && x.e₂ && x.e₃))⟩

private lemma exACCarry4_assoc : ∀ x₁ y₁ z₁ x₄ y₄ z₄ : Bool,
    (exACCarry4 x₁ y₁ x₄ y₄ != exACCarry4 (x₁ != y₁) z₁ ((x₄ != y₄) != (x₁ && y₁)) z₄) =
    (exACCarry4 y₁ z₁ y₄ z₄ != exACCarry4 x₁ (y₁ != z₁) x₄ ((y₄ != z₄) != (y₁ && z₁))) := by decide

private lemma exACComm5_assoc : ∀ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : Bool,
    (exACComm5 x₂ x₃ y₁ y₂ y₃ != exACComm5 (x₂ != y₂) ((x₃ != (x₂ && y₁)) != y₃) z₁ z₂ z₃) =
    (exACComm5 y₂ y₃ z₁ z₂ z₃ !=
      exACComm5 x₂ x₃ (y₁ != z₁) (y₂ != z₂) ((y₃ != (y₂ && z₁)) != z₃)) := by decide

private lemma bne_combine5 (x y z a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Bool)
    (h1 : (a₁ != a₂) = (b₁ != b₂)) (h2 : (c₁ != c₂) = (d₁ != d₂)) :
    ((((((x != y) != a₁) != c₁) != z) != a₂) != c₂) =
      (((x != (((y != z) != b₁) != d₁)) != b₂) != d₂) := by
  cases x <;> cases y <;> cases z <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- Group structure on `ExAC` ($|C| = 32$). -/
instance instGroupExAC : Group ExAC where
  one := ⟨false, false, false, false, false⟩
  mul := exACMul
  inv := exACInv
  mul_assoc := fun ⟨x₁, x₂, x₃, x₄, x₅⟩ ⟨y₁, y₂, y₃, y₄, y₅⟩ ⟨z₁, z₂, z₃, z₄, z₅⟩ ↦ by
    change exACMul (exACMul ⟨x₁, x₂, x₃, x₄, x₅⟩ ⟨y₁, y₂, y₃, y₄, y₅⟩) ⟨z₁, z₂, z₃, z₄, z₅⟩ =
      exACMul ⟨x₁, x₂, x₃, x₄, x₅⟩ (exACMul ⟨y₁, y₂, y₃, y₄, y₅⟩ ⟨z₁, z₂, z₃, z₄, z₅⟩)
    ext <;> dsimp only [exACMul]
    · cases x₁ <;> cases y₁ <;> cases z₁ <;> rfl
    · cases x₂ <;> cases y₂ <;> cases z₂ <;> rfl
    · revert x₂ x₃ y₁ y₂ y₃ z₁ z₃; decide
    · revert x₁ x₄ y₁ y₄ z₁ z₄; decide
    · exact bne_combine5 x₅ y₅ z₅ _ _ _ _ _ _ _ _
        (exACComm5_assoc x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃) (exACCarry4_assoc x₁ y₁ z₁ x₄ y₄ z₄)
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- Generator $m_1 \in C$. -/ @[expose] def exAM1 : ExAC := ⟨true, false, false, false, false⟩
/-- Generator $m_2 \in C$. -/ @[expose] def exAM2 : ExAC := ⟨false, true, false, false, false⟩
/-- Generator $m_3 \in C$. -/ @[expose] def exAM3 : ExAC := ⟨false, false, true, false, false⟩
/-- Generator $m_4 \in C$. -/ @[expose] def exAM4 : ExAC := ⟨false, false, false, true, false⟩
/-- Generator $m_5 \in C$. -/ @[expose] def exAM5 : ExAC := ⟨false, false, false, false, true⟩

/-- Cardinality $|C| = 32$. -/
theorem card_exAC : Nat.card ExAC = 32 := by rw [Nat.card_eq_fintype_card]; decide

/-- Defining presentation relations of $C$ (L1191–1197). -/
theorem exAC_relations :
    exAM1 ^ 2 = exAM4 ∧ exAM2 ^ 2 = 1 ∧ exAM3 ^ 2 = exAM5 ∧ exAM4 ^ 2 = exAM5 ∧ exAM5 ^ 2 = 1 ∧
      exAM1 * exAM2 * exAM1⁻¹ = exAM3 * exAM2 ∧ exAM1 * exAM3 * exAM1⁻¹ = exAM5 * exAM3 ∧
      exAM2 * exAM3 * exAM2⁻¹ = exAM5 * exAM3 ∧ exAM1 * exAM4 * exAM1⁻¹ = exAM4 ∧
      exAM2 * exAM4 * exAM2⁻¹ = exAM4 ∧ exAM3 * exAM4 * exAM3⁻¹ = exAM4 ∧
      exAM1 * exAM5 * exAM1⁻¹ = exAM5 ∧ exAM2 * exAM5 * exAM2⁻¹ = exAM5 ∧
      exAM3 * exAM5 * exAM3⁻¹ = exAM5 ∧ exAM4 * exAM5 * exAM4⁻¹ = exAM5 ∧
      exAM1 * exAM2 * exAM1⁻¹ * exAM2⁻¹ = exAM3 ∧
      exAM1 * exAM3 * exAM1⁻¹ * exAM3⁻¹ = exAM5 := by
  repeat (apply And.intro; decide)
  decide

/-- Helper projecting a `ZMod 4` element modulo $2$ to `ZMod 2`. -/
@[expose] def zmod4To2 (x : ZMod 4) : ZMod 2 := if x == 1 || x == 3 then 1 else 0

private lemma zmod4To2_add (x y : ZMod 4) : zmod4To2 (x + y) = zmod4To2 x + zmod4To2 y := by
  revert x y; decide

/-- Linear action $\lambda_g : C_4 \times C_4 \times C_2 \to C_4 \times C_4 \times C_2$ uniquely
determined by $C$ and Table `\ref{tb:noidealiser}`. -/
@[expose] def exAAct (g : ExAC) (v : ExAB) : ExAB :=
  let (u₁, u₂, u₃) := v
  let r₁ := match g.e₁, g.e₂ with
    | false, false => u₁ | false, true => 3 * u₁ + 3 * u₂
    | true, false => 3 * u₁ + u₂ | true, true => u₁ + 2 * u₂
  let c₂ := ((g.e₂ != g.e₃) != g.e₄) != (g.e₁ && g.e₂)
  (r₁, u₂, u₃ + (if g.e₁ then zmod4To2 u₁ else 0) + (if c₂ then zmod4To2 u₂ else 0))

private lemma exAAct_add (g : ExAC) (v w : ExAB) :
    exAAct g (v + w) = exAAct g v + exAAct g w := by
  rcases g with ⟨e₁, e₂, e₃, e₄, e₅⟩; rcases v with ⟨u₁, u₂, u₃⟩; rcases w with ⟨v₁, v₂, v₃⟩
  ext <;> dsimp only [exAAct, Prod.fst_add, Prod.snd_add]
  · cases e₁ <;> cases e₂ <;> ring
  · rw [zmod4To2_add, zmod4To2_add]
    cases e₁ <;> cases e₂ <;> cases e₃ <;> cases e₄ <;>
      simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
        Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true] <;> ring

private lemma exAAct_one : ∀ v : ExAB, exAAct 1 v = v := by decide

private lemma exAAct_mul (g h : ExAC) (v : ExAB) :
    exAAct (g * h) v = exAAct g (exAAct h v) := by
  have hcore : ∀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : Bool,
      let a : ExAC := ⟨x₁, x₂, x₃, x₄, false⟩; let b : ExAC := ⟨y₁, y₂, y₃, y₄, false⟩
      exAAct (a * b) (1, 0, 0) = exAAct a (exAAct b (1, 0, 0)) ∧
      exAAct (a * b) (0, 1, 0) = exAAct a (exAAct b (0, 1, 0)) ∧
      exAAct (a * b) (0, 0, 1) = exAAct a (exAAct b (0, 0, 1)) := by decide
  have hb := hcore g.e₁ g.e₂ g.e₃ g.e₄ h.e₁ h.e₂ h.e₃ h.e₄
  have hns : ∀ (k : ExAC) (n : ℕ) (u : ExAB), exAAct k (n • u) = n • exAAct k u := fun k n u ↦ by
    induction n with
    | zero => simp only [zero_smul]; revert k; decide
    | succ n ih => rw [succ_nsmul, exAAct_add, ih, succ_nsmul]
  rcases v with ⟨u₁, u₂, u₃⟩
  have hdec : (u₁, u₂, u₃) = u₁.val • (1, 0, 0) + u₂.val • (0, 1, 0) + u₃.val • (0, 0, 1) := by
    revert u₁ u₂ u₃; decide
  rw [hdec]; simp only [exAAct_add, hns]
  rcases g with ⟨_, _, _, _, _⟩; rcases h with ⟨_, _, _, _, _⟩
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ hb.1) (congrArg _ hb.2.1))
    (congrArg _ hb.2.2)

/-- Action homomorphism $\lambda : C \to \mathrm{Aut}(\mathrm{Multiplicative}(B))$. -/
def exAAction : ExAC →* MulAut (Multiplicative ExAB) where
  toFun g :=
    { toFun := fun m ↦ Multiplicative.ofAdd (exAAct g m.toAdd)
      invFun := fun m ↦ Multiplicative.ofAdd (exAAct g⁻¹ m.toAdd)
      left_inv := fun m ↦ by
        change Multiplicative.ofAdd (exAAct g⁻¹ (exAAct g m.toAdd)) = m
        rw [← exAAct_mul, inv_mul_cancel, exAAct_one]; rfl
      right_inv := fun m ↦ by
        change Multiplicative.ofAdd (exAAct g (exAAct g⁻¹ m.toAdd)) = m
        rw [← exAAct_mul, mul_inv_cancel, exAAct_one]; rfl
      map_mul' := fun m n ↦ congrArg Multiplicative.ofAdd (exAAct_add g m.toAdd n.toAdd) }
  map_one' := MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (exAAct_one m.toAdd)
  map_mul' g h := MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (exAAct_mul g h m.toAdd)

/-- Verification of generator action formulas for $m_1, \dots, m_5$ (table-compatible action). -/
theorem exAAction_gens :
    exAAct exAM1 (1, 0, 0) = (3, 0, 1) ∧ exAAct exAM1 (0, 1, 0) = (1, 1, 0) ∧
      exAAct exAM1 (0, 0, 1) = (0, 0, 1) ∧ exAAct exAM2 (1, 0, 0) = (3, 0, 0) ∧
      exAAct exAM2 (0, 1, 0) = (3, 1, 1) ∧ exAAct exAM2 (0, 0, 1) = (0, 0, 1) ∧
      exAAct exAM3 (1, 0, 0) = (1, 0, 0) ∧ exAAct exAM3 (0, 1, 0) = (0, 1, 1) ∧
      exAAct exAM3 (0, 0, 1) = (0, 0, 1) ∧ exAAct exAM4 (1, 0, 0) = (1, 0, 0) ∧
      exAAct exAM4 (0, 1, 0) = (0, 1, 1) ∧ exAAct exAM4 (0, 0, 1) = (0, 0, 1) ∧
      ∀ v : ExAB, exAAct exAM5 v = v := by
  repeat (apply And.intro; decide)
  decide

/-- Explicit closed-form formula for the bijective $1$-cocycle $\delta$ of Table
`\ref{tb:noidealiser}`. -/
@[expose] def exADelta (g : ExAC) : ExAB :=
  let p := g.e₁ != g.e₂
  ((if p then 1 else 0) + (if g.e₃ then (if p then 1 else 3) else 0) +
    (if g.e₄ then 3 else 0) + (if g.e₅ then 2 else 0),
   (if g.e₁ then 3 else 0) + (if g.e₄ then 2 else 0),
   if (if g.e₁ then g.e₂ else (g.e₃ != g.e₄)) then 1 else 0)

/-- Explicit inverse of `exADelta`. -/
@[expose] def exADeltaInv (v : ExAB) : ExAC :=
  let (u₁, u₂, u₃) := v
  let e₁ : Bool := u₂ == 1 || u₂ == 3; let e₄ : Bool := u₂ == 1 || u₂ == 2
  let u₁Odd : Bool := u₁ == 1 || u₁ == 3; let u₃Bit : Bool := u₃ == 1
  let e₂ : Bool := if e₁ then u₃Bit else (u₁Odd != u₃Bit)
  let p : Bool := e₁ != e₂
  let e₃ : Bool := if e₁ then ((u₁Odd != p) != e₄) else (u₃Bit != e₄)
  let rem : ZMod 4 := u₁ - (if p then 1 else 0) - (if e₃ then (if p then 1 else 3) else 0) -
    (if e₄ then 3 else 0)
  ⟨e₁, e₂, e₃, e₄, rem == 2⟩

private lemma exADelta_left_inv : ∀ g : ExAC, exADeltaInv (exADelta g) = g := by decide
private lemma exADelta_right_inv : ∀ v : ExAB, exADelta (exADeltaInv v) = v := by decide
private lemma exADelta_cocycle : ∀ g h : ExAC,
    exADelta (g * h) = exADelta g + exAAct g (exADelta h) := by decide
private lemma exADelta_inv_eq : ∀ g : ExAC, exAAct g⁻¹ (-exADelta g) = exADelta g⁻¹ := by decide

/-- The subgroup $D = \langle a_1 a_2^3 m_1, a_1 m_2 \rangle \le (B, +) \rtimes_\lambda C$
(L1211). -/
noncomputable def exAD : Subgroup (SemidirectProduct (Multiplicative ExAB) ExAC exAAction) :=
  Subgroup.closure
    {⟨Multiplicative.ofAdd (1, 3, 0), exAM1⟩, ⟨Multiplicative.ofAdd (1, 0, 0), exAM2⟩}

/-- Exact membership characterization of $D$: $(b, g) \in D \iff b = \delta(g)$. -/
theorem mem_exAD_iff {x : SemidirectProduct (Multiplicative ExAB) ExAC exAAction} :
    x ∈ exAD ↔ x.left = Multiplicative.ofAdd (exADelta x.right) := by
  let S : Subgroup (SemidirectProduct (Multiplicative ExAB) ExAC exAAction) :=
    { carrier := {y | y.left = Multiplicative.ofAdd (exADelta y.right)}
      one_mem' := rfl
      mul_mem' := fun {y z} hy hz ↦ by
        change y.left * exAAction y.right z.left =
          Multiplicative.ofAdd (exADelta (y.right * z.right))
        rw [hy, hz, exADelta_cocycle]; rfl
      inv_mem' := fun {y} hy ↦ by
        change exAAction y.right⁻¹ y.left⁻¹ = Multiplicative.ofAdd (exADelta y.right⁻¹)
        rw [hy]; exact congrArg Multiplicative.ofAdd (exADelta_inv_eq y.right) }
  have hle : exAD ≤ S := (Subgroup.closure_le (K := S)).mpr (by rintro y (rfl | rfl) <;> rfl)
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  let d₁ : SemidirectProduct (Multiplicative ExAB) ExAC exAAction :=
    ⟨Multiplicative.ofAdd (1, 3, 0), exAM1⟩
  let d₂ : SemidirectProduct (Multiplicative ExAB) ExAC exAAction :=
    ⟨Multiplicative.ofAdd (1, 0, 0), exAM2⟩
  have hd₁ : d₁ ∈ exAD := Subgroup.subset_closure (Set.mem_insert _ _)
  have hd₂ : d₂ ∈ exAD := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let d₃ := d₁ * d₂ * d₁⁻¹ * d₂⁻¹; let d₄ := d₁ * d₁; let d₅ := d₄ * d₄
  have hd₃ := exAD.mul_mem (exAD.mul_mem (exAD.mul_mem hd₁ hd₂) (exAD.inv_mem hd₁))
    (exAD.inv_mem hd₂)
  have hd₄ := exAD.mul_mem hd₁ hd₁; have hd₅ := exAD.mul_mem hd₄ hd₄
  have hite : ∀ {b : Bool} {y}, y ∈ exAD → (if b then y else 1) ∈ exAD := fun hy ↦ by
    split_ifs; exacts [hy, exAD.one_mem]
  let p := (if x.right.e₁ then d₁ else 1) * (if x.right.e₂ then d₂ else 1) *
    (if x.right.e₃ then d₃ else 1) * (if x.right.e₄ then d₄ else 1) * (if x.right.e₅ then d₅ else 1)
  have hpD : p ∈ exAD := exAD.mul_mem (exAD.mul_mem (exAD.mul_mem
    (exAD.mul_mem (hite hd₁) (hite hd₂)) (hite hd₃)) (hite hd₄)) (hite hd₅)
  have hpR : p.right = x.right := by
    have h : ∀ g : ExAC,
        (if g.e₁ then exAM1 else 1) * (if g.e₂ then exAM2 else 1) *
          (if g.e₃ then exAM1 * exAM2 * exAM1⁻¹ * exAM2⁻¹ else 1) *
          (if g.e₄ then exAM1 * exAM1 else 1) *
          (if g.e₅ then (exAM1 * exAM1) * (exAM1 * exAM1) else 1) = g := by decide
    simpa only [p, d₁, d₂, d₃, d₄, d₅, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      apply_ite SemidirectProduct.right, SemidirectProduct.one_right] using h x.right
  exact (SemidirectProduct.ext (hx.trans (by rw [← hpR, ← hle hpD])) hpR.symm : x = p) ▸ hpD

/-- The bijective $1$-cocycle of Example `\ref{ex:noidealiser}` (`SmallBrace(32, 14649)`). -/
noncomputable def exACocycle : BijectiveCocycle ExAB ExAC :=
  BijectiveCocycle.ofTrifactorizationCard exAAction exAD
    (by rw [Nat.card_eq_fintype_card, card_exAC]; decide)
    (Nat.card_congr
      ⟨fun d ↦ d.1.right, fun g ↦ ⟨⟨Multiplicative.ofAdd (exADelta g), g⟩, mem_exAD_iff.mpr rfl⟩,
       fun ⟨_, hd⟩ ↦ Subtype.ext (SemidirectProduct.ext (mem_exAD_iff.mp hd).symm rfl),
       fun _ ↦ rfl⟩)
    (Subgroup.disjoint_def.mpr fun {x} hxK hxD ↦ by
      have hr : x.right = 1 := by obtain ⟨_, rfl⟩ := hxK; rfl
      exact SemidirectProduct.ext (by rw [mem_exAD_iff.mp hxD, hr]; rfl) hr)
    (Subgroup.disjoint_def.mpr fun {x} hxD hxR ↦ by
      have hl : x.left = 1 := by obtain ⟨_, rfl⟩ := hxR; rfl
      have hdel : exADelta x.right = (0, 0, 0) :=
        Multiplicative.ofAdd.injective (hl ▸ mem_exAD_iff.mp hxD).symm
      exact SemidirectProduct.ext hl (by
        have h := congrArg exADeltaInv hdel; rwa [exADelta_left_inv] at h))

/-- The classical left brace `SmallBrace(32, 14649)` of order $32$. -/
abbrev ExABrace : Type := CocycleBrace exACocycle

/-- Evaluation formula for `exACocycle.toEquiv`. -/
@[simp, grind =] theorem exACocycle_apply (g : ExAC) : exACocycle.toEquiv g = exADelta g :=
  (BijectiveCocycle.ofTrifactorizationCard_mem_D_iff _ _ _ _ _ _ _ _).mp (mem_exAD_iff.mpr rfl)

/-- Inverse evaluation formula for `exACocycle.toEquiv.symm`. -/
@[simp, grind =] theorem exACocycle_symm_apply (v : ExAB) :
    exACocycle.toEquiv.symm v = exADeltaInv v :=
  exACocycle.toEquiv.injective (by
    rw [Equiv.apply_symm_apply, exACocycle_apply, exADelta_right_inv])

/-- Verification of all $32$ entries of Table `\ref{tb:noidealiser}` (L1216–1231). -/
theorem exACocycle_table :
    exACocycle.toEquiv 1 = (0, 0, 0) ∧ exACocycle.toEquiv exAM5 = (2, 0, 0) ∧
    exACocycle.toEquiv exAM4 = (3, 2, 1) ∧ exACocycle.toEquiv (exAM4 * exAM5) = (1, 2, 1) ∧
    exACocycle.toEquiv exAM3 = (3, 0, 1) ∧ exACocycle.toEquiv (exAM3 * exAM5) = (1, 0, 1) ∧
    exACocycle.toEquiv (exAM3 * exAM4) = (2, 2, 0) ∧
    exACocycle.toEquiv (exAM3 * exAM4 * exAM5) = (0, 2, 0) ∧
    exACocycle.toEquiv exAM2 = (1, 0, 0) ∧ exACocycle.toEquiv (exAM2 * exAM5) = (3, 0, 0) ∧
    exACocycle.toEquiv (exAM2 * exAM4) = (0, 2, 1) ∧
    exACocycle.toEquiv (exAM2 * exAM4 * exAM5) = (2, 2, 1) ∧
    exACocycle.toEquiv (exAM2 * exAM3) = (2, 0, 1) ∧
    exACocycle.toEquiv (exAM2 * exAM3 * exAM5) = (0, 0, 1) ∧
    exACocycle.toEquiv (exAM2 * exAM3 * exAM4) = (1, 2, 0) ∧
    exACocycle.toEquiv (exAM2 * exAM3 * exAM4 * exAM5) = (3, 2, 0) ∧
    exACocycle.toEquiv exAM1 = (1, 3, 0) ∧ exACocycle.toEquiv (exAM1 * exAM5) = (3, 3, 0) ∧
    exACocycle.toEquiv (exAM1 * exAM4) = (0, 1, 0) ∧
    exACocycle.toEquiv (exAM1 * exAM4 * exAM5) = (2, 1, 0) ∧
    exACocycle.toEquiv (exAM1 * exAM3) = (2, 3, 0) ∧
    exACocycle.toEquiv (exAM1 * exAM3 * exAM5) = (0, 3, 0) ∧
    exACocycle.toEquiv (exAM1 * exAM3 * exAM4) = (1, 1, 0) ∧
    exACocycle.toEquiv (exAM1 * exAM3 * exAM4 * exAM5) = (3, 1, 0) ∧
    exACocycle.toEquiv (exAM1 * exAM2) = (0, 3, 1) ∧
    exACocycle.toEquiv (exAM1 * exAM2 * exAM5) = (2, 3, 1) ∧
    exACocycle.toEquiv (exAM1 * exAM2 * exAM4) = (3, 1, 1) ∧
    exACocycle.toEquiv (exAM1 * exAM2 * exAM4 * exAM5) = (1, 1, 1) ∧
    exACocycle.toEquiv (exAM1 * exAM2 * exAM3) = (3, 3, 1) ∧
    exACocycle.toEquiv (exAM1 * exAM2 * exAM3 * exAM5) = (1, 3, 1) ∧
    exACocycle.toEquiv (exAM1 * exAM2 * exAM3 * exAM4) = (2, 1, 1) ∧
    exACocycle.toEquiv (exAM1 * exAM2 * exAM3 * exAM4 * exAM5) = (0, 1, 1) := by
  simp only [exACocycle_apply]; repeat (apply And.intro; decide)
  decide

/-- `ExABrace` has order $32$. -/
theorem card_exABrace : Nat.card ExABrace = 32 := by
  rw [Nat.card_congr (CocycleBrace.equiv exACocycle), Nat.card_eq_fintype_card]; decide

private lemma exABrace_lambda_toAdd (a b : ExABrace) :
    (lambdaFun a b).toAdd = exAAct (exADeltaInv a.toAdd) b.toAdd := by
  rw [CocycleBrace.lambdaFun_toAdd, exACocycle_symm_apply]; rfl
private lemma exABrace_star_toAdd (a b : ExABrace) :
    (star a b).toAdd = exAAct (exADeltaInv a.toAdd) b.toAdd - b.toAdd := by
  rw [CocycleBrace.star_toAdd, exACocycle_symm_apply]; rfl
private lemma exABrace_mul_toAdd (a b : ExABrace) :
    (a * b).toAdd = exADelta (exADeltaInv a.toAdd * exADeltaInv b.toAdd) := by
  rw [CocycleBrace.toAdd_mul, exACocycle_apply, exACocycle_symm_apply, exACocycle_symm_apply]
private lemma exABrace_inv_toAdd (a : ExABrace) :
    a⁻¹.toAdd = exADelta (exADeltaInv a.toAdd)⁻¹ := by
  rw [CocycleBrace.toAdd_inv, exACocycle_apply, exACocycle_symm_apply]

/-! ### 1. Subbraces $S, T, U$ and Non-Existence of Idealiser (L1238–1245) -/

/-- Decidable carrier predicate for $S = \langle 2a_1 + 2a_2 \rangle_+$. -/
@[expose] def exASPred (v : ExAB) : Bool := v == (0, 0, 0) || v == (2, 2, 0)

/-- Decidable carrier predicate for $T = \langle 2a_1, 2a_2, a_1 + a_2 + a_3 \rangle_+$. -/
@[expose] def exATPred (v : ExAB) : Bool :=
  let b := v.2.2 == 1
  (v.1 == (if b then 1 else 0) || v.1 == (if b then 3 else 2)) &&
    (v.2.1 == (if b then 1 else 0) || v.2.1 == (if b then 3 else 2))

/-- Decidable carrier predicate for $U = \langle 2a_1, 2a_2, a_1 + a_3 \rangle_+$. -/
@[expose] def exAUPred (v : ExAB) : Bool :=
  let b := v.2.2 == 1
  (v.1 == (if b then 1 else 0) || v.1 == (if b then 3 else 2)) && (v.2.1 == 0 || v.2.1 == 2)

private noncomputable def exA_subbrace_closed (P : ExAB → Bool) (h0 : P (0, 0, 0) = true)
    (hadd : ∀ v w, P v = true → P w = true → P (v + w) = true)
    (hneg : ∀ v, P v = true → P (-v) = true)
    (hmul : ∀ v w, P v = true → P w = true → P (exADelta (exADeltaInv v * exADeltaInv w)) = true)
    (hinv : ∀ v, P v = true → P (exADelta (exADeltaInv v)⁻¹) = true) : Subbrace ExABrace where
  carrier := {a : ExABrace | P a.toAdd = true}
  zero_mem' := h0
  add_mem' ha hb := hadd _ _ ha hb
  neg_mem' ha := hneg _ ha
  mul_mem' {a b} ha hb := by
    change P (a * b).toAdd = true; rw [exABrace_mul_toAdd]; exact hmul _ _ ha hb
  inv_mem' {a} ha := by
    change P a⁻¹.toAdd = true; rw [exABrace_inv_toAdd]; exact hinv _ ha

/-- The subbrace $S = \langle 2a_1 + 2a_2 \rangle_+$ of order $2$ (L1238). -/
noncomputable def exAS : Subbrace ExABrace :=
  exA_subbrace_closed exASPred rfl (by decide) (by decide) (by decide) (by decide)
/-- The subbrace $T = \langle 2a_1, 2a_2, a_1 + a_2 + a_3 \rangle_+$ of order $8$ (L1238). -/
noncomputable def exAT : Subbrace ExABrace :=
  exA_subbrace_closed exATPred rfl (by decide) (by decide) (by decide) (by decide)
/-- The subbrace $U = \langle 2a_1, 2a_2, a_1 + a_3 \rangle_+$ of order $8$ (L1238). -/
noncomputable def exAU : Subbrace ExABrace :=
  exA_subbrace_closed exAUPred rfl (by decide) (by decide) (by decide) (by decide)

@[simp, grind =] theorem mem_exAS_iff {a : ExABrace} : a ∈ exAS ↔ exASPred a.toAdd = true := Iff.rfl
@[simp, grind =] theorem mem_exAT_iff {a : ExABrace} : a ∈ exAT ↔ exATPred a.toAdd = true := Iff.rfl
@[simp, grind =] theorem mem_exAU_iff {a : ExABrace} : a ∈ exAU ↔ exAUPred a.toAdd = true := Iff.rfl

private lemma card_exA_pred {α : Type*} [SetLike α ExABrace] {S : α} (P : ExAB → Bool)
    (hS : ∀ a : ExABrace, a ∈ S ↔ P a.toAdd = true) :
    Nat.card S = Fintype.card {v : ExAB // P v = true} := by
  have e : S ≃ {v : ExAB // P v = true} :=
    ⟨fun x ↦ ⟨x.1.toAdd, (hS x.1).mp x.2⟩, fun v ↦ ⟨CocycleBrace.ofAdd v.1, (hS _).mpr v.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

/-- Cardinality $|S| = 2$. -/
theorem card_exAS : Nat.card exAS = 2 := by rw [card_exA_pred exASPred fun _ ↦ .rfl]; decide
/-- Cardinality $|T| = 8$. -/
theorem card_exAT : Nat.card exAT = 8 := by rw [card_exA_pred exATPred fun _ ↦ .rfl]; decide
/-- Cardinality $|U| = 8$. -/
theorem card_exAU : Nat.card exAU = 8 := by rw [card_exA_pred exAUPred fun _ ↦ .rfl]; decide

/-- $S$ is not a left ideal of `ExABrace`: $\lambda_{m_1}(2a_1 + 2a_2) = 2a_2 \notin S$ (L1240). -/
theorem not_isLeftIdeal_exAS : ¬ exAS.IsLeftIdeal := by
  intro hL
  have hmem : lambdaFun (CocycleBrace.ofAdd (1, 3, 0) : ExABrace)
      (CocycleBrace.ofAdd (2, 2, 0)) ∈ exAS :=
    hL (CocycleBrace.ofAdd (1, 3, 0)) (CocycleBrace.ofAdd (2, 2, 0)) (by rw [mem_exAS_iff]; decide)
  rw [mem_exAS_iff, exABrace_lambda_toAdd] at hmem; revert hmem; decide

/-- $S$ is not an ideal of `ExABrace`. -/
theorem not_isIdeal_exAS : ¬ exAS.IsIdeal := fun hI ↦ not_isLeftIdeal_exAS hI.1.isLeftIdeal

/-- Inclusion $S \le T$. -/
theorem exAS_le_exAT : exAS ≤ exAT := fun a ha ↦
  (by decide : ∀ v : ExAB, exASPred v = true → exATPred v = true) a.toAdd ha
/-- Inclusion $S \le U$. -/
theorem exAS_le_exAU : exAS ≤ exAU := fun a ha ↦
  (by decide : ∀ v : ExAB, exASPred v = true → exAUPred v = true) a.toAdd ha

private lemma isIdeal_exAS_comap_of_pred {M : Subbrace ExABrace} (P : ExAB → Bool)
    (hM : ∀ a : ExABrace, a ∈ M ↔ P a.toAdd = true)
    (hlam : ∀ v w, P v = true → exASPred w = true → exASPred (exAAct (exADeltaInv v) w) = true)
    (hstar : ∀ v w, exASPred v = true → P w = true →
      exASPred (exAAct (exADeltaInv v) w - w) = true) : (exAS.comap M.subtype).IsIdeal := by
  rw [Subbrace.isIdeal_iff_star_mem]
  refine ⟨⟨fun a x hx ↦ ?_, ⟨fun n hn g ↦ ?_⟩⟩, fun u hu a ↦ ?_⟩
  · change exASPred (lambdaFun a.1 x.1).toAdd = true
    rw [exABrace_lambda_toAdd]; exact hlam a.1.toAdd x.1.toAdd ((hM a.1).mp a.2) hx
  · change exASPred (g.1 + n.1 + -g.1).toAdd = true
    rw [add_comm g.1 n.1, add_assoc, add_neg_cancel, add_zero]; exact hn
  · change exASPred (star u.1 a.1).toAdd = true
    rw [exABrace_star_toAdd]; exact hstar u.1.toAdd a.1.toAdd hu ((hM a.1).mp a.2)

/-- $S$ is an ideal of $T$ (L1240). -/
theorem isIdeal_exAS_comap_exAT : (exAS.comap exAT.subtype).IsIdeal :=
  isIdeal_exAS_comap_of_pred exATPred (fun _ ↦ Iff.rfl) (by decide) (by decide)
/-- $S$ is an ideal of $U$ (L1240). -/
theorem isIdeal_exAS_comap_exAU : (exAS.comap exAU.subtype).IsIdeal :=
  isIdeal_exAS_comap_of_pred exAUPred (fun _ ↦ Iff.rfl) (by decide) (by decide)

/-- The subbrace generated by $T$ and $U$ is all of `ExABrace` (L1242). -/
theorem subbrace_closure_exAT_union_exAU :
    Subbrace.closure ((exAT : Set ExABrace) ∪ (exAU : Set ExABrace)) = ⊤ := by
  set D := Subbrace.closure ((exAT : Set ExABrace) ∪ (exAU : Set ExABrace))
  have h111 : (CocycleBrace.ofAdd (1, 1, 1) : ExABrace) ∈ D :=
    Subbrace.subset_closure (Or.inl (show exATPred (1, 1, 1) = true by decide))
  have h101 : (CocycleBrace.ofAdd (1, 0, 1) : ExABrace) ∈ D :=
    Subbrace.subset_closure (Or.inr (show exAUPred (1, 0, 1) = true by decide))
  have ha₂ : (CocycleBrace.ofAdd (0, 1, 0) : ExABrace) ∈ D :=
    (CocycleBrace.ext (by decide) : (CocycleBrace.ofAdd (1, 1, 1) : ExABrace) +
      -CocycleBrace.ofAdd (1, 0, 1) = CocycleBrace.ofAdd (0, 1, 0)) ▸
      D.add_mem' h111 (D.neg_mem' h101)
  have ha₃ : (CocycleBrace.ofAdd (0, 0, 1) : ExABrace) ∈ D :=
    (CocycleBrace.ext (by rw [exABrace_star_toAdd]; decide) :
      star (CocycleBrace.ofAdd (1, 0, 1) : ExABrace) (CocycleBrace.ofAdd (0, 1, 0)) =
        CocycleBrace.ofAdd (0, 0, 1)) ▸ D.star_mem h101 ha₂
  have ha₁ : (CocycleBrace.ofAdd (1, 0, 0) : ExABrace) ∈ D :=
    (CocycleBrace.ext (by decide) : (CocycleBrace.ofAdd (1, 0, 1) : ExABrace) +
      -CocycleBrace.ofAdd (0, 0, 1) = CocycleBrace.ofAdd (1, 0, 0)) ▸
      D.add_mem' h101 (D.neg_mem' ha₃)
  refine eq_top_iff.mpr fun ⟨⟨u₁, u₂, u₃⟩⟩ _ ↦ ?_
  have heq : u₁.val • (CocycleBrace.ofAdd (1, 0, 0) : ExABrace) +
      u₂.val • (CocycleBrace.ofAdd (0, 1, 0) : ExABrace) +
      u₃.val • (CocycleBrace.ofAdd (0, 0, 1) : ExABrace) = CocycleBrace.ofAdd (u₁, u₂, u₃) := by
    apply CocycleBrace.ext; fin_cases u₁ <;> fin_cases u₂ <;> fin_cases u₃ <;> decide
  exact heq ▸ D.add_mem' (D.add_mem' (AddSubgroup.nsmul_mem D.toAddSubgroup ha₁ u₁.val)
    (AddSubgroup.nsmul_mem D.toAddSubgroup ha₂ u₂.val))
    (AddSubgroup.nsmul_mem D.toAddSubgroup ha₃ u₃.val)

/-- **Example `\ref{ex:noidealiser}`**: $S$ possesses no idealiser in `ExABrace` (L1245). -/
theorem no_idealiser_exAS :
    ¬ ∃ N : Subbrace ExABrace, exAS ≤ N ∧ (exAS.comap N.subtype).IsIdeal ∧
      ∀ M : Subbrace ExABrace, exAS ≤ M → (exAS.comap M.subtype).IsIdeal → M ≤ N := by
  rintro ⟨N, _, hSN, hmax⟩
  have hNtop : N = ⊤ := eq_top_iff.mpr (by
    rw [← subbrace_closure_exAT_union_exAU, Subbrace.closure_le]
    exact Set.union_subset (hmax exAT exAS_le_exAT isIdeal_exAS_comap_exAT)
      (hmax exAU exAS_le_exAU isIdeal_exAS_comap_exAU))
  exact not_isLeftIdeal_exAS fun a x hx ↦
    hSN.1.isLeftIdeal ⟨a, hNtop ▸ Subbrace.mem_top a⟩ ⟨x, hNtop ▸ Subbrace.mem_top x⟩ hx

/-- **Headline theorem (Section 6, Example `\ref{ex:noidealiser}`)**: there exists a classical
left brace of order $32$ containing a subbrace that possesses no idealiser. -/
theorem exists_leftBrace_no_idealiser :
    ∃ (A : Type) (_ : LeftBrace A) (S : Subbrace A), Nat.card A = 32 ∧
      ¬ ∃ N : Subbrace A, S ≤ N ∧ (S.comap N.subtype).IsIdeal ∧
        ∀ M : Subbrace A, S ≤ M → (S.comap M.subtype).IsIdeal → M ≤ N :=
  ⟨ExABrace, inferInstance, exAS, card_exABrace, no_idealiser_exAS⟩

/-! ### 2. Erratum 2 Counterexample (Theorem `\ref{prop:Fiting_autocent_soluble}`, L948) -/

private abbrev exAI₂P (v : ExAB) : Bool := v == (0, 0, 0) || v == (2, 0, 0)
private abbrev exAI₈P (v : ExAB) : Bool := v.2.1 == 0
private abbrev exAFitP (v : ExAB) : Bool := v.2.1 == 0 || v.2.1 == 2
private abbrev exACentP (v : ExAB) : Bool :=
  v == (0, 0, 0) || v == (2, 0, 0) || v == (1, 2, 1) || v == (3, 2, 1)

private noncomputable def exA_ideal_of_pred (P : ExAB → Bool) (h0 : P (0, 0, 0) = true)
    (hadd : ∀ v w, P v = true → P w = true → P (v + w) = true)
    (hneg : ∀ v, P v = true → P (-v) = true)
    (hlam : ∀ g : ExAC, ∀ v : ExAB, P v = true → P (exAAct g v) = true)
    (hstar : ∀ v w : ExAB, P v = true → P (exAAct (exADeltaInv v) w - w) = true) :
    Ideal ExABrace where
  carrier := {a : ExABrace | P a.toAdd = true}
  zero_mem' := h0
  add_mem' ha hb := hadd _ _ ha hb
  neg_mem' ha := hneg _ ha
  mul_mem' {a b} ha hb := by
    change P (a * b).toAdd = true; rw [mul_eq_add_lambdaFun, CocycleBrace.toAdd_add,
      exABrace_lambda_toAdd]; exact hadd _ _ ha (hlam _ _ hb)
  inv_mem' {a} ha := by
    change P a⁻¹.toAdd = true; rw [inv_eq_lambdaFun_inv_neg, exABrace_lambda_toAdd,
      CocycleBrace.toAdd_neg]; exact hlam _ _ (hneg _ ha)
  add_normal' n hn g := by
    change P (g + n + -g).toAdd = true; rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]
    exact hn
  lambda_mem' a x hx := by
    change P (lambdaFun a x).toAdd = true; rw [exABrace_lambda_toAdd]; exact hlam _ _ hx
  star_right_mem' u hu a := by
    change P (star u a).toAdd = true; rw [exABrace_star_toAdd]; exact hstar _ _ hu

/-- The order-$2$ ideal $\{0, 2a_1\}$ of `ExABrace` (equal to $\mathrm{C}_B(\mathrm{Fit}(B))$). -/
noncomputable def exAI₂ : Ideal ExABrace :=
  exA_ideal_of_pred exAI₂P rfl (by decide) (by decide) (by decide) (by decide)
/-- The order-$8$ ideal $\langle a_1, a_3 \rangle_+ = \{x \mid x_2 = 0\}$ of `ExABrace`. -/
noncomputable def exAI₈ : Ideal ExABrace :=
  exA_ideal_of_pred exAI₈P rfl (by decide) (by decide) (by decide) (by decide)
/-- The order-$16$ ideal $\langle a_1, 2a_2, a_3 \rangle_+ = \{x \mid 2 x_2 = 0\}$ of `ExABrace`
(equal to $\mathrm{Fit}(B)$). -/
noncomputable def exAFit : Ideal ExABrace :=
  exA_ideal_of_pred exAFitP rfl (by decide) (by decide) (by decide) (by decide)

@[simp, grind =] theorem mem_exAI₂_iff {a : ExABrace} :
    a ∈ exAI₂ ↔ (a.toAdd == (0, 0, 0) || a.toAdd == (2, 0, 0)) = true := Iff.rfl
@[simp, grind =] theorem mem_exAI₈_iff {a : ExABrace} :
    a ∈ exAI₈ ↔ (a.toAdd.2.1 == 0) = true := Iff.rfl
@[simp, grind =] theorem mem_exAFit_iff {a : ExABrace} :
    a ∈ exAFit ↔ (a.toAdd.2.1 == 0 || a.toAdd.2.1 == 2) = true := Iff.rfl

private lemma idealCommutator_le_of_pred {I J K : Ideal ExABrace} (PI PJ PK : ExAB → Bool)
    (hI : ∀ x : ExABrace, x ∈ I ↔ PI x.toAdd = true)
    (hJ : ∀ x : ExABrace, x ∈ J ↔ PJ x.toAdd = true)
    (hK : ∀ x : ExABrace, x ∈ K ↔ PK x.toAdd = true)
    (h1 : ∀ v w, PI v = true → PJ w = true → PK (exAAct (exADeltaInv v) w - w) = true)
    (h2 : ∀ v w, PJ v = true → PI w = true → PK (exAAct (exADeltaInv v) w - w) = true) :
    idealCommutator I J ≤ K := by
  rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
  refine ⟨fun x hx y hy ↦ (hK _).mpr ?_, fun y hy x hx ↦ (hK _).mpr ?_, fun x _ y _ ↦
    (by rw [add_comm x y, add_sub_cancel_right, sub_self] : x + y - x - y = 0) ▸ K.zero_mem'⟩
  · rw [exABrace_star_toAdd]; exact h1 _ _ ((hI _).mp hx) ((hJ _).mp hy)
  · rw [exABrace_star_toAdd]; exact h2 _ _ ((hJ _).mp hy) ((hI _).mp hx)

private lemma mem_bot_exA_iff (a : ExABrace) :
    a ∈ (⊥ : Ideal ExABrace) ↔ (a.toAdd == (0, 0, 0)) = true :=
  ⟨fun ha ↦ by rw [Ideal.mem_bot.mp ha]; rfl,
   fun ha ↦ Ideal.mem_bot.mpr (CocycleBrace.ext (beq_iff_eq.mp ha))⟩

/-- `ExABrace` is solvable ($\partial_3(\top) = \bot$). -/
theorem isSolvable_exABrace : IsSolvable ExABrace := by
  have hd1 : derivedSeries (⊤ : Ideal ExABrace) 1 ≤ exAI₈ := by
    rw [derivedSeries_succ, derivedSeries_zero]
    exact idealCommutator_le_of_pred (fun _ ↦ true) (fun _ ↦ true) exAI₈P
      (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Ideal.mem_top _⟩)
      (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Ideal.mem_top _⟩) (fun _ ↦ Iff.rfl) (by decide) (by decide)
  have hd2 : derivedSeries (⊤ : Ideal ExABrace) 2 ≤ exAI₂ := by
    rw [derivedSeries_succ]
    exact (idealCommutator_mono hd1 hd1).trans
      (idealCommutator_le_of_pred exAI₈P exAI₈P exAI₂P
        (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide) (by decide))
  refine (isSolvable_iff ExABrace).mpr ⟨3, le_bot_iff.mp ?_⟩
  rw [derivedSeries_succ]
  exact (idealCommutator_mono hd2 hd2).trans
    (idealCommutator_le_of_pred exAI₂P exAI₂P (fun v ↦ v == (0, 0, 0))
      (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) mem_bot_exA_iff (by decide) (by decide))

private lemma idealCommutator_exAI₂_exAFit : idealCommutator exAI₂ exAFit = ⊥ :=
  le_bot_iff.mp (idealCommutator_le_of_pred exAI₂P exAFitP (fun v ↦ v == (0, 0, 0))
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) mem_bot_exA_iff (by decide) (by decide))

private lemma exAI₈_le_idealCommutator_exAI₈_top : exAI₈ ≤ idealCommutator exAI₈ ⊤ := by
  have ha₁ : (CocycleBrace.ofAdd (1, 0, 0) : ExABrace) ∈ idealCommutator exAI₈ ⊤ :=
    (CocycleBrace.ext (by rw [exABrace_star_toAdd]; decide) :
      star (CocycleBrace.ofAdd (0, 0, 1) : ExABrace) (CocycleBrace.ofAdd (0, 3, 0)) =
        CocycleBrace.ofAdd (1, 0, 0)) ▸
      star_mem_idealCommutator_left (by rw [mem_exAI₈_iff]; decide) (Ideal.mem_top _)
  have ha₃ : (CocycleBrace.ofAdd (0, 0, 1) : ExABrace) ∈ idealCommutator exAI₈ ⊤ :=
    (CocycleBrace.ext (by rw [exABrace_star_toAdd]; decide) :
      star (CocycleBrace.ofAdd (1, 0, 1) : ExABrace) (CocycleBrace.ofAdd (0, 1, 0)) =
        CocycleBrace.ofAdd (0, 0, 1)) ▸
      star_mem_idealCommutator_left (by rw [mem_exAI₈_iff]; decide) (Ideal.mem_top _)
  rintro ⟨⟨u₁, u₂, u₃⟩⟩ hu
  obtain rfl : u₂ = 0 := beq_iff_eq.mp hu
  have heq : u₁.val • (CocycleBrace.ofAdd (1, 0, 0) : ExABrace) +
      u₃.val • (CocycleBrace.ofAdd (0, 0, 1) : ExABrace) = CocycleBrace.ofAdd (u₁, 0, u₃) := by
    apply CocycleBrace.ext; fin_cases u₁ <;> fin_cases u₃ <;> decide
  exact heq ▸ (idealCommutator exAI₈ ⊤).add_mem'
    (AddSubgroup.nsmul_mem (idealCommutator exAI₈ ⊤).toAddSubgroup ha₁ u₁.val)
    (AddSubgroup.nsmul_mem (idealCommutator exAI₈ ⊤).toAddSubgroup ha₃ u₃.val)

/-- The Fitting ideal of `ExABrace` equals `exAFit` ($\langle a_1, 2a_2, a_3 \rangle_+$). -/
theorem fittingIdeal_exABrace : fittingIdeal ExABrace = exAFit := by
  have hF_bnilp : IsBCentrallyNilpotent exAFit := by
    have h1 : lowerBCentralSeries exAFit 1 ≤ exAI₂ := by
      rw [lowerBCentralSeries_succ, lowerBCentralSeries_zero]
      exact idealCommutator_le_of_pred exAFitP exAFitP exAI₂P
        (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide) (by decide)
    refine isBCentrallyNilpotent_iff.mpr ⟨2, le_bot_iff.mp ?_⟩
    rw [lowerBCentralSeries_succ]
    exact (idealCommutator_mono h1 le_rfl).trans idealCommutator_exAI₂_exAFit.le
  have hle : exAFit ≤ fittingIdeal ExABrace := le_fittingIdeal hF_bnilp
  refine le_antisymm ?_ hle
  by_contra hnot
  obtain ⟨x, hxF, hxNot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have htop : fittingIdeal ExABrace = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    by_cases hy : y ∈ exAFit
    · exact hle hy
    · have hsub : y + -x ∈ exAFit := by
        rw [mem_exAFit_iff, CocycleBrace.toAdd_add, CocycleBrace.toAdd_neg]
        exact (by decide : ∀ a b : ZMod 4, (a == 0 || a == 2) ≠ true → (b == 0 || b == 2) ≠ true →
          ((a + -b) == 0 || (a + -b) == 2) = true) y.toAdd.2.1 x.toAdd.2.1 hy hxNot
      exact (by simp only [add_assoc, neg_add_cancel, add_zero] : (y + -x) + x = y) ▸
        (fittingIdeal ExABrace).add_mem' (hle hsub) hxF
  have _ : Finite ExABrace := Finite.of_equiv ExAB (CocycleBrace.equiv exACocycle).symm
  have hiter : ∀ n : ℕ, exAI₈ ≤ lowerBCentralSeries (⊤ : Ideal ExABrace) n := fun n ↦ by
    induction n with
    | zero => rw [lowerBCentralSeries_zero]; exact le_top
    | succ n ih =>
      rw [lowerBCentralSeries_succ]
      exact exAI₈_le_idealCommutator_exAI₈_top.trans (idealCommutator_mono ih le_rfl)
  have hbn : IsBCentrallyNilpotent (⊤ : Ideal ExABrace) :=
    htop ▸ isBCentrallyNilpotent_fittingIdeal_of_finite
  obtain ⟨n, hn⟩ := isBCentrallyNilpotent_iff.mp hbn
  have h100 : (CocycleBrace.ofAdd (1, 0, 0) : ExABrace) ∈ (⊥ : Ideal ExABrace) :=
    hn ▸ hiter n (by rw [mem_exAI₈_iff]; decide)
  rw [Ideal.mem_bot] at h100; have h := congrArg CocycleBrace.toAdd h100; revert h; decide

/-- The Fitting ideal of `ExABrace` has order $16$. -/
theorem card_fittingIdeal_exABrace : Nat.card (fittingIdeal ExABrace) = 16 := by
  rw [fittingIdeal_exABrace, card_exA_pred exAFitP (fun _ ↦ Iff.rfl)]; decide

/-- Explicit characterization of $\zeta(\mathrm{Fit}(B))$:
$x \in \zeta(F) \iff x \in \{0, 2a_1, a_1 + 2a_2 + a_3, 3a_1 + 2a_2 + a_3\}$. -/
theorem mem_center_exAFit_iff {x : exAFit} :
    x ∈ center exAFit ↔
      (x.1.toAdd == (0, 0, 0) || x.1.toAdd == (2, 0, 0) ||
       x.1.toAdd == (1, 2, 1) || x.1.toAdd == (3, 2, 1)) = true := by
  rw [mem_center_iff_star_eq_zero]
  constructor
  · intro ⟨h1, h2, _⟩
    refine (by decide : ∀ v, exAFitP v = true →
      (∀ w, exAFitP w = true →
        exAAct (exADeltaInv v) w - w = (0, 0, 0) ∧ exAAct (exADeltaInv w) v - v = (0, 0, 0)) →
      exACentP v = true) x.1.toAdd x.2 fun w hw ↦ ⟨?_, ?_⟩
    · have hs : (star x.1 (CocycleBrace.ofAdd w)).toAdd = (0, 0, 0) :=
        congrArg (fun z : exAFit ↦ z.1.toAdd) (h1 ⟨CocycleBrace.ofAdd w, hw⟩)
      rwa [exABrace_star_toAdd] at hs
    · have hs : (star (CocycleBrace.ofAdd w) x.1).toAdd = (0, 0, 0) :=
        congrArg (fun z : exAFit ↦ z.1.toAdd) (h2 ⟨CocycleBrace.ofAdd w, hw⟩)
      rwa [exABrace_star_toAdd] at hs
  · intro hx
    refine ⟨fun y ↦ Subtype.ext (CocycleBrace.ext (by
        change (star x.1 y.1).toAdd = (0, 0, 0); rw [exABrace_star_toAdd]
        exact (by decide : ∀ v w, exACentP v = true → exAFitP w = true →
          exAAct (exADeltaInv v) w - w = (0, 0, 0)) x.1.toAdd y.1.toAdd hx y.2)),
      fun y ↦ Subtype.ext (CocycleBrace.ext (by
        change (star y.1 x.1).toAdd = (0, 0, 0); rw [exABrace_star_toAdd]
        exact (by decide : ∀ v w, exACentP v = true → exAFitP w = true →
          exAAct (exADeltaInv w) v - v = (0, 0, 0)) x.1.toAdd y.1.toAdd hx y.2)),
      fun y ↦ Subtype.ext (by
        change x.1 + y.1 - x.1 - y.1 = 0; rw [add_comm x.1 y.1, add_sub_cancel_right, sub_self])⟩

/-- The centralizer $\mathrm{C}_B(\mathrm{Fit}(B))$ in `ExABrace` equals `exAI₂` ($\{0, 2a_1\}$). -/
theorem centralizer_fittingIdeal_exABrace : Ideal.centralizer (fittingIdeal ExABrace) = exAI₂ := by
  rw [fittingIdeal_exABrace]
  refine le_antisymm ?_ (Ideal.le_centralizer_iff.mpr idealCommutator_exAI₂_exAFit)
  have hleF : Ideal.centralizer exAFit ≤ exAFit :=
    fittingIdeal_exABrace ▸ centralizer_fittingIdeal_le_of_isSolvable isSolvable_exABrace
  have hmemC : ∀ {z : ExABrace} (_ : z ∈ Ideal.centralizer exAFit), exACentP z.toAdd = true :=
    fun {z} hz ↦ by
      have hsub :=
        (ideal_toSubbrace_le_center_iff hleF).mpr (Ideal.idealCommutator_centralizer_eq_bot _)
      obtain ⟨y, hyC, hyEq⟩ := hsub hz
      exact mem_center_exAFit_iff.mp ((Subtype.ext hyEq : y = (⟨z, hleF hz⟩ : exAFit)) ▸ hyC)
  intro x hx; by_contra hxNot
  have hlam := hmemC ((Ideal.centralizer exAFit).lambda_mem' (CocycleBrace.ofAdd (1, 3, 0)) x hx)
  rw [exABrace_lambda_toAdd] at hlam
  exact (by decide : ∀ v, exACentP v = true → exAI₂P v ≠ true →
    exACentP (exAAct (exADeltaInv (1, 3, 0)) v) ≠ true) x.toAdd (hmemC hx) hxNot hlam

/-- $|\mathrm{C}_B(\mathrm{Fit}(B))| = 2$ in `ExABrace`. -/
theorem card_centralizer_fittingIdeal_exABrace :
    Nat.card (Ideal.centralizer (fittingIdeal ExABrace)) = 2 := by
  rw [centralizer_fittingIdeal_exABrace, card_exA_pred exAI₂P (fun _ ↦ Iff.rfl)]; decide

/-- $|\zeta(\mathrm{Fit}(B))| = 4$ in `ExABrace`. -/
theorem card_center_fittingIdeal_exABrace :
    Nat.card (center (fittingIdeal ExABrace)) = 4 := by
  rw [fittingIdeal_exABrace]
  have e : center exAFit ≃ {v : ExAB // exACentP v = true} :=
    ⟨fun x ↦ ⟨x.1.1.toAdd, mem_center_exAFit_iff.mp x.2⟩,
     fun v ↦ ⟨⟨CocycleBrace.ofAdd v.1,
       (by decide : ∀ u, exACentP u = true → exAFitP u = true) v.1 v.2⟩,
       mem_center_exAFit_iff.mpr v.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- **Erratum 2 counterexample**: in the finite solvable left brace `ExABrace`,
$\mathrm{C}_B(\mathrm{Fit}(B)) \neq \zeta(\mathrm{Fit}(B))$ ($2 \neq 4$). -/
theorem centralizer_fittingIdeal_ne_center_exABrace :
    (Ideal.centralizer (fittingIdeal ExABrace)).toSubbrace ≠
      (center (fittingIdeal ExABrace)).toSubbrace.map (fittingIdeal ExABrace).subtype := by
  intro heq
  have hcard := congrArg (fun S : Subbrace ExABrace ↦ Nat.card S) heq
  have h1 : Nat.card (Ideal.centralizer (fittingIdeal ExABrace)).toSubbrace = 2 :=
    card_centralizer_fittingIdeal_exABrace
  have h2 : Nat.card ((center (fittingIdeal ExABrace)).toSubbrace.map
      (fittingIdeal ExABrace).subtype) = 4 :=
    (Nat.card_congr (Equiv.ofBijective (fun x : center (fittingIdeal ExABrace) ↦
        (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ :
          (center (fittingIdeal ExABrace)).toSubbrace.map (fittingIdeal ExABrace).subtype))
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
       fun ⟨_, ⟨y, hy, hyEq⟩⟩ ↦ ⟨⟨y, hy⟩, Subtype.ext hyEq⟩⟩).symm).trans
      card_center_fittingIdeal_exABrace
  omega

/-- $\zeta(\mathrm{Fit}(B))$ (viewed as a subbrace of `ExABrace`) is not an ideal of `ExABrace`. -/
theorem not_isIdeal_center_fittingIdeal_exABrace :
    ¬ ((center (fittingIdeal ExABrace)).toSubbrace.map
      (fittingIdeal ExABrace).subtype).IsIdeal := fun hI ↦
  let K : Ideal ExABrace := Ideal.ofSubbrace _ hI
  have hK : K = Ideal.centralizer (fittingIdeal ExABrace) := by
    rw [centralizer_fittingIdeal_eq_idealCore_center_of_isSolvable isSolvable_exABrace]
    exact (idealCore_ideal_eq_self K).symm
  centralizer_fittingIdeal_ne_center_exABrace (congrArg Ideal.toSubbrace hK.symm)

/-- **Existential Erratum 2 counterexample** (Theorem `\ref{prop:Fiting_autocent_soluble}`, L948):
there exists a finite solvable classical left brace $A$ of order $32$ with
$\mathrm{C}_A(\mathrm{Fit}(A)) \neq \zeta(\mathrm{Fit}(A))$. -/
theorem exists_solvable_leftBrace_centralizer_fittingIdeal_ne_center :
    ∃ (A : Type) (_ : LeftBrace A), Finite A ∧ IsSolvable A ∧
      (Ideal.centralizer (fittingIdeal A)).toSubbrace ≠
        (center (fittingIdeal A)).toSubbrace.map (fittingIdeal A).subtype :=
  ⟨ExABrace, inferInstance, Finite.of_equiv ExAB (CocycleBrace.equiv exACocycle).symm,
    isSolvable_exABrace, centralizer_fittingIdeal_ne_center_exABrace⟩

end ExampleA

end Papers.arxiv_2310_07474
