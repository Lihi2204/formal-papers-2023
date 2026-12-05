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
public import Papers.arxiv_2310_07474.CentralNilpotency
public import Papers.arxiv_2310_07474.Fitting
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Section 6 Example B (`SmallBrace(32, 23060)`): Failure of Fitting and Erratum 1 Disproof

Formalization of Example `\ref{ex:nofitting}` and Table `\ref{tab-exempleFitting}`
(`main.tex`, L1250–1318), constructing `SmallBrace(32, 23060)` via
`BijectiveCocycle.ofTrifactorizationCard`, verifying all $32$ entries (true $\delta(g_5 g_2) =
2a + c + e$ vs L1296 misprint $2a + c + d$), proving $\zeta(B) = 0$, classifying all $6$ ideals
($J$ unique minimal of order $8$ with $B/J$ abelian; exact three order-$16$ ideals $I_1, I_2, I_3$),
proving $c$-series with $I_1 \sqcup I_2 = \top$, and proving Erratum 1 (L859).

## Main declarations

- Construction: `ExBB`, `ExBC`, `card_exBC`, `exBG1`–`exBG5`, `exBC_relations`, `exBAction`,
  `exBAction_gens`, `exBAction_injective`, `exBD`, `mem_exBD_iff`, `exBCocycle`, `ExBBrace`,
  `exBCocycle_g5_mul_g2`, `exBCocycle_table`, `card_exBBrace`.
- Ideals & Fitting failure: `center_exBBrace_eq_bot`, `not_isCentrallyNilpotent_exBBrace`, `exBJ`,
  `exBI₁`, `exBI₂`, `exBI₃`, `card_exBJ`, `card_exBI₁`, `card_exBI₂`, `card_exBI₃`,
  `exBJ_le_of_ne_bot`, `isMinimal_exBJ`, `isAbelian_quotient_exBJ`, `ideal_eq_or_of_exBBrace`,
  `unique_ideal_card_eight`, `ideal_of_card_16_eq`, `isCentrallyNilpotent_exBI₁`,
  `isCentrallyNilpotent_exBI₂`, `isCentrallyNilpotent_exBI₃`, `exBI₁_sup_exBI₂`,
  `exBI₁_sup_exBI₃`, `exBI₂_sup_exBI₃`,
  `exists_leftBrace_sup_centrallyNilpotent_not_centrallyNilpotent`.
- Erratum 1: `not_isBCentrallyNilpotent_exBI₁`,
  `exists_leftBrace_ideal_isCentrallyNilpotent_not_isBCentrallyNilpotent`.

## Source correspondence & errata

- `main.tex` (arXiv:2310.07474): Example `\label{ex:nofitting}`,
  Table `\label{tab-exempleFitting}` (L1250–1318), Def. `\label{definitioncentralnilp}` (L859).
- Table `\ref{tab-exempleFitting}` (L1296): prints $\delta(g_5 g_2) = 2a + c + d$ (duplicating
  L1293 $\delta(g_5 g_1)$); true value $2a + c + e$ (`exBCocycle_g5_mul_g2`). Descending words
  follow GAP's right-cocycle convention $\delta_R(w) = \delta_L(w^{-1})$.
- **Erratum 1** (L859): `exBI₁` is centrally nilpotent as a brace, yet not $B$-centrally nilpotent
  since $[J, I_1]^B = J \neq 0$, refuting L859.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

section ExampleB

/-- Additive carrier $B = C_4 \times C_2 \times C_2 \times C_2$ of Example `\ref{ex:nofitting}`. -/
abbrev ExBB : Type := ZMod 4 × ZMod 2 × ZMod 2 × ZMod 2

/-- Multiplicative group $C$ of order $32$ in Example `\ref{ex:nofitting}`, in normal form
$g_1^{e_1} g_2^{e_2} g_3^{e_3} g_4^{e_4} g_5^{e_5}$. -/
@[ext] structure ExBC where
  /-- Exponent of $g_1$. -/ e₁ : Bool
  /-- Exponent of $g_2$. -/ e₂ : Bool
  /-- Exponent of $g_3$. -/ e₃ : Bool
  /-- Exponent of $g_4$. -/ e₄ : Bool
  /-- Exponent of $g_5$. -/ e₅ : Bool
  deriving DecidableEq

/-- Equivalence `ExBC ≃ Bool × Bool × Bool × Bool × Bool`. -/
@[expose] def exBCEquiv : ExBC ≃ Bool × Bool × Bool × Bool × Bool :=
  ⟨fun g ↦ (g.e₁, g.e₂, g.e₃, g.e₄, g.e₅),
   fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Finite instance on `ExBC`. -/
instance instFintypeExBC : Fintype ExBC :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool) exBCEquiv.symm

/-- Multiplication on `ExBC` in normal form $g_1^{e_1} g_2^{e_2} g_3^{e_3} g_4^{e_4} g_5^{e_5}$. -/
@[expose] def exBCMul (x y : ExBC) : ExBC :=
  ⟨x.e₁ != y.e₁, x.e₂ != y.e₂, x.e₃ != y.e₃,
   (x.e₄ != y.e₄) != (x.e₂ && y.e₁), (x.e₅ != y.e₅) != (x.e₃ && y.e₁)⟩
/-- Inversion on `ExBC` in normal form $g_1^{e_1} g_2^{e_2} g_3^{e_3} g_4^{e_4} g_5^{e_5}$. -/
@[expose] def exBCInv (x : ExBC) : ExBC :=
  ⟨x.e₁, x.e₂, x.e₃, x.e₄ != (x.e₁ && x.e₂), x.e₅ != (x.e₁ && x.e₃)⟩

/-- Group structure on `ExBC` ($|C| = 32$). -/
instance instGroupExBC : Group ExBC where
  one := ⟨false, false, false, false, false⟩
  mul := exBCMul
  inv := exBCInv
  mul_assoc := fun ⟨x₁, x₂, x₃, x₄, x₅⟩ ⟨y₁, y₂, y₃, y₄, y₅⟩ ⟨z₁, z₂, z₃, z₄, z₅⟩ ↦ by
    change exBCMul (exBCMul ⟨x₁, x₂, x₃, x₄, x₅⟩ ⟨y₁, y₂, y₃, y₄, y₅⟩) ⟨z₁, z₂, z₃, z₄, z₅⟩ =
      exBCMul ⟨x₁, x₂, x₃, x₄, x₅⟩ (exBCMul ⟨y₁, y₂, y₃, y₄, y₅⟩ ⟨z₁, z₂, z₃, z₄, z₅⟩)
    ext <;> dsimp only [exBCMul]
    · cases x₁ <;> cases y₁ <;> cases z₁ <;> rfl
    · cases x₂ <;> cases y₂ <;> cases z₂ <;> rfl
    · cases x₃ <;> cases y₃ <;> cases z₃ <;> rfl
    · cases x₂ <;> cases y₁ <;> cases y₂ <;> cases z₁ <;> cases x₄ <;> cases y₄ <;> cases z₄ <;> rfl
    · cases x₃ <;> cases y₁ <;> cases y₃ <;> cases z₁ <;> cases x₅ <;> cases y₅ <;> cases z₅ <;> rfl
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- Generator $g_1 \in C$. -/ @[expose] def exBG1 : ExBC := ⟨true, false, false, false, false⟩
/-- Generator $g_2 \in C$. -/ @[expose] def exBG2 : ExBC := ⟨false, true, false, false, false⟩
/-- Generator $g_3 \in C$. -/ @[expose] def exBG3 : ExBC := ⟨false, false, true, false, false⟩
/-- Generator $g_4 \in C$. -/ @[expose] def exBG4 : ExBC := ⟨false, false, false, true, false⟩
/-- Generator $g_5 \in C$. -/ @[expose] def exBG5 : ExBC := ⟨false, false, false, false, true⟩

/-- Cardinality $|C| = 32$. -/
theorem card_exBC : Nat.card ExBC = 32 := by rw [Nat.card_eq_fintype_card]; decide

/-- Defining presentation relations of $C$ (L1262 & L1270–1275). -/
theorem exBC_relations :
    exBG1 ^ 2 = 1 ∧ exBG2 ^ 2 = 1 ∧ exBG3 ^ 2 = 1 ∧ exBG4 ^ 2 = 1 ∧ exBG5 ^ 2 = 1 ∧
      exBG1 * exBG2 * exBG1⁻¹ = exBG4 * exBG2 ∧ exBG1 * exBG3 * exBG1⁻¹ = exBG5 * exBG3 ∧
      exBG2 * exBG3 * exBG2⁻¹ = exBG3 ∧ exBG1 * exBG4 * exBG1⁻¹ = exBG4 ∧
      exBG2 * exBG4 * exBG2⁻¹ = exBG4 ∧ exBG3 * exBG4 * exBG3⁻¹ = exBG4 ∧
      exBG1 * exBG5 * exBG1⁻¹ = exBG5 ∧ exBG2 * exBG5 * exBG2⁻¹ = exBG5 ∧
      exBG3 * exBG5 * exBG3⁻¹ = exBG5 ∧ exBG4 * exBG5 * exBG4⁻¹ = exBG5 ∧
      exBG1 * exBG2 * exBG1⁻¹ * exBG2⁻¹ = exBG4 ∧
      exBG1 * exBG3 * exBG1⁻¹ * exBG3⁻¹ = exBG5 := by
  repeat (apply And.intro; decide)
  decide

/-- Helper converting a `ZMod 2` bit into a `ZMod 4` multiple of $2$. -/
@[expose] def zmod2ToTwo (x : ZMod 2) : ZMod 4 := if x == 1 then 2 else 0
/-- Helper projecting a `ZMod 4` element modulo $2$ to `ZMod 2`. -/
@[expose] def exBZMod4To2 (x : ZMod 4) : ZMod 2 := if x == 1 || x == 3 then 1 else 0

/-- Linear action $\lambda_g : B \to B$ of Example `\ref{ex:nofitting}` (L1257–1268). -/
@[expose] def exBAct (g : ExBC) (v : ExBB) : ExBB :=
  let (a, c, d, e) := v
  ((if g.e₁ != g.e₄ then 3 * a else a) + (if g.e₂ then zmod2ToTwo d else 0) +
    (if g.e₃ then zmod2ToTwo c else 0) + (if (g.e₂ != g.e₃) != g.e₅ then zmod2ToTwo e else 0),
   c + (if g.e₁ then e else 0), d + (if g.e₁ then exBZMod4To2 a else 0), e)

private lemma zmod2ToTwo_add (x y : ZMod 2) :
    zmod2ToTwo (x + y) = zmod2ToTwo x + zmod2ToTwo y := by revert x y; decide
private lemma exBZMod4To2_add (x y : ZMod 4) :
    exBZMod4To2 (x + y) = exBZMod4To2 x + exBZMod4To2 y := by revert x y; decide

private lemma exBAct_add (g : ExBC) (v w : ExBB) :
    exBAct g (v + w) = exBAct g v + exBAct g w := by
  rcases g with ⟨e₁, e₂, e₃, e₄, e₅⟩; rcases v with ⟨a₁, c₁, d₁, e₁'⟩
  rcases w with ⟨a₂, c₂, d₂, e₂'⟩
  ext <;> dsimp only [exBAct, Prod.fst_add, Prod.snd_add]
  · rw [zmod2ToTwo_add, zmod2ToTwo_add, zmod2ToTwo_add]
    cases e₁ <;> cases e₂ <;> cases e₃ <;> cases e₄ <;> cases e₅ <;>
      simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true] <;> ring
  · cases e₁ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
  · rw [exBZMod4To2_add]; cases e₁ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private lemma exBAct_one (v : ExBB) : exBAct 1 v = v := by revert v; decide

private lemma exBAct_mul (g h : ExBC) (v : ExBB) :
    exBAct (g * h) v = exBAct g (exBAct h v) := by
  have hb := (by decide : ∀ g h : ExBC,
      exBAct (g * h) (1, 0, 0, 0) = exBAct g (exBAct h (1, 0, 0, 0)) ∧
      exBAct (g * h) (0, 1, 0, 0) = exBAct g (exBAct h (0, 1, 0, 0)) ∧
      exBAct (g * h) (0, 0, 1, 0) = exBAct g (exBAct h (0, 0, 1, 0)) ∧
      exBAct (g * h) (0, 0, 0, 1) = exBAct g (exBAct h (0, 0, 0, 1))) g h
  have hns : ∀ (k : ExBC) (n : ℕ) (u : ExBB), exBAct k (n • u) = n • exBAct k u := fun k n u ↦ by
    induction n with
    | zero => simp only [zero_smul]; revert k; decide
    | succ n ih => rw [succ_nsmul, exBAct_add, ih, succ_nsmul]
  rcases v with ⟨a, c, d, e⟩
  have hdec : (a, c, d, e) = a.val • (1, 0, 0, 0) + c.val • (0, 1, 0, 0) +
      d.val • (0, 0, 1, 0) + e.val • (0, 0, 0, 1) := by revert a c d e; decide
  rw [hdec]; simp only [exBAct_add, hns, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

/-- Action homomorphism $\lambda : C \to \mathrm{Aut}(\mathrm{Multiplicative}(B))$ (L1257–1268). -/
def exBAction : ExBC →* MulAut (Multiplicative ExBB) :=
  { toFun := fun g ↦
      { toFun := fun m ↦ Multiplicative.ofAdd (exBAct g m.toAdd),
        invFun := fun m ↦ Multiplicative.ofAdd (exBAct g⁻¹ m.toAdd),
        left_inv := fun m ↦ congrArg Multiplicative.ofAdd (show exBAct g⁻¹ (exBAct g m.toAdd) =
          m.toAdd by rw [← exBAct_mul, inv_mul_cancel, exBAct_one]),
        right_inv := fun m ↦ congrArg Multiplicative.ofAdd (show exBAct g (exBAct g⁻¹ m.toAdd) =
          m.toAdd by rw [← exBAct_mul, mul_inv_cancel, exBAct_one]),
        map_mul' := fun m n ↦ congrArg Multiplicative.ofAdd (exBAct_add g m.toAdd n.toAdd) },
    map_one' := MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (exBAct_one m.toAdd),
    map_mul' := fun g h ↦ MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (exBAct_mul g h _) }

/-- Verification of all generator action formulas of Example `\ref{ex:nofitting}` (L1257–1268). -/
theorem exBAction_gens :
    exBAct exBG1 (1, 0, 0, 0) = (3, 0, 1, 0) ∧ exBAct exBG1 (0, 1, 0, 0) = (0, 1, 0, 0) ∧
    exBAct exBG1 (0, 0, 1, 0) = (0, 0, 1, 0) ∧ exBAct exBG1 (0, 0, 0, 1) = (0, 1, 0, 1) ∧
    exBAct exBG2 (1, 0, 0, 0) = (1, 0, 0, 0) ∧ exBAct exBG2 (0, 1, 0, 0) = (0, 1, 0, 0) ∧
    exBAct exBG2 (0, 0, 1, 0) = (2, 0, 1, 0) ∧ exBAct exBG2 (0, 0, 0, 1) = (2, 0, 0, 1) ∧
    exBAct exBG3 (1, 0, 0, 0) = (1, 0, 0, 0) ∧ exBAct exBG3 (0, 1, 0, 0) = (2, 1, 0, 0) ∧
    exBAct exBG3 (0, 0, 1, 0) = (0, 0, 1, 0) ∧ exBAct exBG3 (0, 0, 0, 1) = (2, 0, 0, 1) ∧
    exBAct exBG4 (1, 0, 0, 0) = (3, 0, 0, 0) ∧ exBAct exBG4 (0, 1, 0, 0) = (0, 1, 0, 0) ∧
    exBAct exBG4 (0, 0, 1, 0) = (0, 0, 1, 0) ∧ exBAct exBG4 (0, 0, 0, 1) = (0, 0, 0, 1) ∧
    exBAct exBG5 (1, 0, 0, 0) = (1, 0, 0, 0) ∧ exBAct exBG5 (0, 1, 0, 0) = (0, 1, 0, 0) ∧
    exBAct exBG5 (0, 0, 1, 0) = (0, 0, 1, 0) ∧ exBAct exBG5 (0, 0, 0, 1) = (2, 0, 0, 1) := by
  repeat first | (apply And.intro; decide) | decide

/-- The action $\lambda : C \to \mathrm{Aut}(B)$ is injective ($\mathrm{Ker}\,\lambda = 1$). -/
theorem exBAction_injective : Function.Injective exBAction := fun g h hgh ↦
  (by decide : ∀ g h : ExBC, (∀ v : ExBB, exBAct g v = exBAct h v) → g = h) g h fun v ↦
    Multiplicative.ofAdd.injective (MulEquiv.congr_fun hgh (Multiplicative.ofAdd v))

/-- Explicit closed-form formula for the left bijective $1$-cocycle $\delta_L : C \to B$. -/
@[expose] def exBDelta (g : ExBC) : ExBB :=
  ((if g.e₁ then 2 else 0) + (if g.e₃ then (if g.e₁ then 1 else 3) else 0) +
    (if g.e₃ && g.e₄ then 2 else 0) + (if g.e₂ && g.e₅ then 2 else 0),
   if ((((g.e₁ != g.e₂) != g.e₃) != g.e₄) != (g.e₁ && g.e₂)) then 1 else 0,
   if ((g.e₂ != g.e₅) != (g.e₁ && g.e₃)) then 1 else 0, if g.e₂ then 1 else 0)
/-- Explicit inverse of `exBDelta`. -/
@[expose] def exBDeltaInv (v : ExBB) : ExBC :=
  let (a, c, d, e) := v
  let e₂ : Bool := e == 1; let e₃ : Bool := a == 1 || a == 3
  let cB : Bool := c == 1; let dB : Bool := d == 1
  let e₁ : Bool := if !e₃ then ((a - (if e₂ && (dB != e₂) then 2 else 0)) == 2)
    else (((a == 3) != cB) != (e₂ && dB))
  ⟨e₁, e₂, e₃, (((cB != e₁) != e₂) != e₃) != (e₁ && e₂), (dB != e₂) != (e₁ && e₃)⟩

private lemma exBDelta_left_inv : ∀ g : ExBC, exBDeltaInv (exBDelta g) = g := by decide
private lemma exBDelta_right_inv : ∀ v : ExBB, exBDelta (exBDeltaInv v) = v := by decide
private lemma exBDelta_cocycle : ∀ g h : ExBC,
    exBDelta (g * h) = exBDelta g + exBAct g (exBDelta h) := by decide
private lemma exBDelta_inv_eq : ∀ g : ExBC, exBAct g⁻¹ (-exBDelta g) = exBDelta g⁻¹ := by decide

/-- The subgroup $D = \langle a^2 c g_1, c d e g_2, a^3 c g_3 \rangle$ (L1278). -/
noncomputable def exBD : Subgroup (SemidirectProduct (Multiplicative ExBB) ExBC exBAction) :=
  Subgroup.closure {⟨Multiplicative.ofAdd (2, 1, 0, 0), exBG1⟩,
    ⟨Multiplicative.ofAdd (0, 1, 1, 1), exBG2⟩, ⟨Multiplicative.ofAdd (3, 1, 0, 0), exBG3⟩}

/-- Exact membership characterization of $D$: $(b, g) \in D \iff b = \delta_L(g)$. -/
theorem mem_exBD_iff {x : SemidirectProduct (Multiplicative ExBB) ExBC exBAction} :
    x ∈ exBD ↔ x.left = Multiplicative.ofAdd (exBDelta x.right) := by
  let S : Subgroup (SemidirectProduct (Multiplicative ExBB) ExBC exBAction) :=
    { carrier := {y | y.left = Multiplicative.ofAdd (exBDelta y.right)}, one_mem' := rfl,
      mul_mem' := fun {y z} hy hz ↦ by
        change y.left * exBAction y.right z.left =
          Multiplicative.ofAdd (exBDelta (y.right * z.right))
        rw [hy, hz, exBDelta_cocycle]; rfl,
      inv_mem' := fun {y} hy ↦ by
        change exBAction y.right⁻¹ y.left⁻¹ = Multiplicative.ofAdd (exBDelta y.right⁻¹)
        rw [hy]; exact congrArg Multiplicative.ofAdd (exBDelta_inv_eq y.right) }
  have hle : exBD ≤ S := (Subgroup.closure_le (K := S)).mpr (by rintro y (rfl | rfl | rfl) <;> rfl)
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  let d₁ : SemidirectProduct _ _ exBAction := ⟨Multiplicative.ofAdd (2, 1, 0, 0), exBG1⟩
  let d₂ : SemidirectProduct _ _ exBAction := ⟨Multiplicative.ofAdd (0, 1, 1, 1), exBG2⟩
  let d₃ : SemidirectProduct _ _ exBAction := ⟨Multiplicative.ofAdd (3, 1, 0, 0), exBG3⟩
  have hd₁ : d₁ ∈ exBD := Subgroup.subset_closure (Set.mem_insert _ _)
  have hd₂ : d₂ ∈ exBD := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hd₃ : d₃ ∈ exBD := Subgroup.subset_closure
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let d₄ := d₁ * d₂ * d₁⁻¹ * d₂⁻¹; let d₅ := d₁ * d₃ * d₁⁻¹ * d₃⁻¹
  have hcomm_mem {u v} (hu : u ∈ exBD) (hv : v ∈ exBD) : u * v * u⁻¹ * v⁻¹ ∈ exBD :=
    exBD.mul_mem (exBD.mul_mem (exBD.mul_mem hu hv) (exBD.inv_mem hu)) (exBD.inv_mem hv)
  have hite : ∀ {b : Bool} {y}, y ∈ exBD → (if b then y else 1) ∈ exBD := fun hy ↦ by
    split_ifs; exacts [hy, exBD.one_mem]
  let p := (if x.right.e₁ then d₁ else 1) * (if x.right.e₂ then d₂ else 1) *
    (if x.right.e₃ then d₃ else 1) * (if x.right.e₄ then d₄ else 1) * (if x.right.e₅ then d₅ else 1)
  have hpD : p ∈ exBD := exBD.mul_mem (exBD.mul_mem (exBD.mul_mem (exBD.mul_mem (hite hd₁)
    (hite hd₂)) (hite hd₃)) (hite (hcomm_mem hd₁ hd₂))) (hite (hcomm_mem hd₁ hd₃))
  have hpR : p.right = x.right := by
    have h : ∀ g : ExBC,
        (if g.e₁ then exBG1 else 1) * (if g.e₂ then exBG2 else 1) * (if g.e₃ then exBG3 else 1) *
          (if g.e₄ then exBG1 * exBG2 * exBG1⁻¹ * exBG2⁻¹ else 1) *
          (if g.e₅ then exBG1 * exBG3 * exBG1⁻¹ * exBG3⁻¹ else 1) = g := by decide
    simpa only [p, d₁, d₂, d₃, d₄, d₅, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      apply_ite SemidirectProduct.right, SemidirectProduct.one_right] using h x.right
  exact (SemidirectProduct.ext (hx.trans (by rw [← hpR, ← hle hpD])) hpR.symm : x = p) ▸ hpD

/-- The bijective $1$-cocycle of Example `\ref{ex:nofitting}` (`SmallBrace(32, 23060)`). -/
noncomputable def exBCocycle : BijectiveCocycle ExBB ExBC :=
  BijectiveCocycle.ofTrifactorizationCard exBAction exBD
    (by rw [Nat.card_eq_fintype_card, card_exBC]; decide)
    (Nat.card_congr
      ⟨fun d ↦ d.1.right, fun g ↦ ⟨⟨Multiplicative.ofAdd (exBDelta g), g⟩, mem_exBD_iff.mpr rfl⟩,
       fun ⟨_, hd⟩ ↦ Subtype.ext (SemidirectProduct.ext (mem_exBD_iff.mp hd).symm rfl),
       fun _ ↦ rfl⟩)
    (Subgroup.disjoint_def.mpr fun {x} hxK hxD ↦ by
      have hr : x.right = 1 := by obtain ⟨_, rfl⟩ := hxK; rfl
      exact SemidirectProduct.ext (by rw [mem_exBD_iff.mp hxD, hr]; rfl) hr)
    (Subgroup.disjoint_def.mpr fun {x} hxD hxR ↦ by
      have hl : x.left = 1 := by obtain ⟨_, rfl⟩ := hxR; rfl
      have hdel : exBDelta x.right = (0, 0, 0, 0) :=
        Multiplicative.ofAdd.injective (hl ▸ mem_exBD_iff.mp hxD).symm
      exact SemidirectProduct.ext hl (by
        have h := congrArg exBDeltaInv hdel; rwa [exBDelta_left_inv] at h))

/-- The classical left brace `SmallBrace(32, 23060)` of order $32$. -/
abbrev ExBBrace : Type := CocycleBrace exBCocycle
/-- Evaluation formula for `exBCocycle.toEquiv`. -/
@[simp, grind =] theorem exBCocycle_apply (g : ExBC) : exBCocycle.toEquiv g = exBDelta g :=
  (BijectiveCocycle.ofTrifactorizationCard_mem_D_iff _ _ _ _ _ _ _ _).mp (mem_exBD_iff.mpr rfl)
/-- Inverse evaluation formula for `exBCocycle.toEquiv.symm`. -/
@[simp, grind =] theorem exBCocycle_symm_apply (v : ExBB) :
    exBCocycle.toEquiv.symm v = exBDeltaInv v :=
  exBCocycle.toEquiv.injective (by
    rw [Equiv.apply_symm_apply, exBCocycle_apply, exBDelta_right_inv])
/-- True cocycle value $\delta(g_5 g_2) = 2a + c + e$ (vs L1296 misprint $2a + c + d$). -/
theorem exBCocycle_g5_mul_g2 : exBCocycle.toEquiv (exBG5 * exBG2) = (2, 1, 0, 1) := by
  rw [exBCocycle_apply]; decide

/-- Verification of all $32$ entries of Table `\ref{tab-exempleFitting}` (L1284–1299), via
$\delta_R(w) = \delta_L(w^{-1})$ for the $31$ accurate rows and true value $2a + c + e$ at
$g_5 g_2$ (L1296). -/
theorem exBCocycle_table :
    exBCocycle.toEquiv (1 : ExBC)⁻¹ = (0, 0, 0, 0) ∧ exBCocycle.toEquiv exBG1⁻¹ = (2, 1, 0, 0) ∧
    exBCocycle.toEquiv exBG2⁻¹ = (0, 1, 1, 1) ∧ exBCocycle.toEquiv exBG3⁻¹ = (3, 1, 0, 0) ∧
    exBCocycle.toEquiv exBG4⁻¹ = (0, 1, 0, 0) ∧ exBCocycle.toEquiv exBG5⁻¹ = (0, 0, 1, 0) ∧
    exBCocycle.toEquiv (exBG2 * exBG1)⁻¹ = (2, 1, 1, 1) ∧
    exBCocycle.toEquiv (exBG3 * exBG1)⁻¹ = (3, 0, 1, 0) ∧
    exBCocycle.toEquiv (exBG4 * exBG1)⁻¹ = (2, 0, 0, 0) ∧
    exBCocycle.toEquiv (exBG5 * exBG1)⁻¹ = (2, 1, 1, 0) ∧
    exBCocycle.toEquiv (exBG3 * exBG2)⁻¹ = (3, 0, 1, 1) ∧
    exBCocycle.toEquiv (exBG4 * exBG2)⁻¹ = (0, 0, 1, 1) ∧
    exBCocycle.toEquiv (exBG5 * exBG2)⁻¹ = (2, 1, 0, 1) ∧
    exBCocycle.toEquiv (exBG4 * exBG3)⁻¹ = (1, 0, 0, 0) ∧
    exBCocycle.toEquiv (exBG5 * exBG3)⁻¹ = (3, 1, 1, 0) ∧
    exBCocycle.toEquiv (exBG5 * exBG4)⁻¹ = (0, 1, 1, 0) ∧
    exBCocycle.toEquiv (exBG5 * exBG3 * exBG2)⁻¹ = (1, 0, 0, 1) ∧
    exBCocycle.toEquiv (exBG3 * exBG2 * exBG1)⁻¹ = (3, 0, 0, 1) ∧
    exBCocycle.toEquiv (exBG4 * exBG2 * exBG1)⁻¹ = (2, 0, 1, 1) ∧
    exBCocycle.toEquiv (exBG5 * exBG2 * exBG1)⁻¹ = (0, 1, 0, 1) ∧
    exBCocycle.toEquiv (exBG4 * exBG3 * exBG1)⁻¹ = (1, 1, 1, 0) ∧
    exBCocycle.toEquiv (exBG5 * exBG3 * exBG1)⁻¹ = (3, 0, 0, 0) ∧
    exBCocycle.toEquiv (exBG5 * exBG4 * exBG1)⁻¹ = (2, 0, 1, 0) ∧
    exBCocycle.toEquiv (exBG4 * exBG3 * exBG2)⁻¹ = (1, 1, 1, 1) ∧
    exBCocycle.toEquiv (exBG5 * exBG4 * exBG2)⁻¹ = (2, 0, 0, 1) ∧
    exBCocycle.toEquiv (exBG5 * exBG4 * exBG3)⁻¹ = (1, 0, 1, 0) ∧
    exBCocycle.toEquiv (exBG4 * exBG3 * exBG2 * exBG1)⁻¹ = (1, 1, 0, 1) ∧
    exBCocycle.toEquiv (exBG5 * exBG3 * exBG2 * exBG1)⁻¹ = (1, 0, 1, 1) ∧
    exBCocycle.toEquiv (exBG5 * exBG4 * exBG2 * exBG1)⁻¹ = (0, 0, 0, 1) ∧
    exBCocycle.toEquiv (exBG5 * exBG4 * exBG3 * exBG1)⁻¹ = (1, 1, 0, 0) ∧
    exBCocycle.toEquiv (exBG5 * exBG4 * exBG3 * exBG2)⁻¹ = (3, 1, 0, 1) ∧
    exBCocycle.toEquiv (exBG5 * exBG4 * exBG3 * exBG2 * exBG1)⁻¹ = (3, 1, 1, 1) := by
  simp only [exBCocycle_apply]; repeat (apply And.intro; decide)
  decide

/-- `ExBBrace` has order $32$. -/
theorem card_exBBrace : Nat.card ExBBrace = 32 := by
  rw [Nat.card_congr (CocycleBrace.equiv exBCocycle), Nat.card_eq_fintype_card]; decide

private lemma exBBrace_lambda_toAdd (x y : ExBBrace) :
    (lambdaFun x y).toAdd = exBAct (exBDeltaInv x.toAdd) y.toAdd := by
  rw [CocycleBrace.lambdaFun_toAdd, exBCocycle_symm_apply]; rfl
private lemma exBBrace_star_toAdd (x y : ExBBrace) :
    (star x y).toAdd = exBAct (exBDeltaInv x.toAdd) y.toAdd - y.toAdd := by
  rw [CocycleBrace.star_toAdd, exBCocycle_symm_apply]; rfl

/-! ### 1. Trivial Center and Non-Central-Nilpotency (L1305) -/

/-- $\zeta(\mathrm{ExBBrace}) = 0$ (L1305). -/
theorem center_exBBrace_eq_bot : center ExBBrace = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr ?_
  have hact : exBAction (exBDeltaInv x.toAdd) = exBAction 1 := MulEquiv.ext fun m ↦ by
    have hs := congrArg CocycleBrace.toAdd
      ((mem_center_iff_star_eq_zero.mp hx).1 (CocycleBrace.ofAdd m.toAdd))
    rw [exBBrace_star_toAdd, CocycleBrace.toAdd_zero, sub_eq_zero] at hs
    change Multiplicative.ofAdd (exBAct (exBDeltaInv x.toAdd) m.toAdd) =
      Multiplicative.ofAdd (exBAct 1 m.toAdd)
    rw [hs, exBAct_one]
  exact CocycleBrace.ext (by rw [← exBDelta_right_inv x.toAdd, exBAction_injective hact]; rfl)

/-- `ExBBrace` is not centrally nilpotent (L1305). -/
theorem not_isCentrallyNilpotent_exBBrace : ¬ IsCentrallyNilpotent ExBBrace := fun hcn ↦ by
  have hzero : ∀ n : ℕ, upperCentralSeries ExBBrace n = ⊥ := fun n ↦ by
    induction n with
    | zero => exact upperCentralSeries_zero
    | succ n ih =>
      refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr ?_
      rw [upperCentralSeries_succ, ih] at hx
      have hq0 {a b : ExBBrace}
          (hq : star (Ideal.Quotient.mk ⊥ a) (Ideal.Quotient.mk ⊥ b) = 0) : star a b = 0 := by
        rw [← SkewLeftBraceHom.map_star (Ideal.Quotient.mk ⊥)] at hq
        exact Ideal.mem_bot.mp ((Ideal.Quotient.mk_eq_zero_iff ⊥).mp hq)
      have hxC : x ∈ center ExBBrace := mem_center_iff_star_eq_zero.mpr
        ⟨fun y ↦ hq0 ((mem_center_iff_star_eq_zero.mp hx).1 (Ideal.Quotient.mk ⊥ y)),
         fun y ↦ hq0 ((mem_center_iff_star_eq_zero.mp hx).2.1 (Ideal.Quotient.mk ⊥ y)),
         fun y ↦ by rw [add_comm x y, add_sub_cancel_right, sub_self]⟩
      rw [center_exBBrace_eq_bot, Ideal.mem_bot] at hxC; exact hxC
  obtain ⟨n, hn⟩ := hcn.exists_upperCentralSeries_eq_top
  rw [hzero n] at hn
  have htop : (CocycleBrace.ofAdd (1, 0, 0, 0) : ExBBrace) ∈ (⊥ : Ideal ExBBrace) :=
    hn ▸ Ideal.mem_top _
  rw [Ideal.mem_bot] at htop; have h := congrArg CocycleBrace.toAdd htop; revert h; decide

/-! ### 2. Ideal Lattice: Unique Minimal Ideal $J$ and Order-$16$ Ideals (L1307–1317) -/

private abbrev exBJP (v : ExBB) : Bool := (v.1 == 0 || v.1 == 2) && (v.2.2.2 == 0)
private abbrev exBI₁P (v : ExBB) : Bool := v.1 == 0 || v.1 == 2
private abbrev exBI₂P (v : ExBB) : Bool := (v.1 == 0 || v.1 == 2) == (v.2.2.2 == 0)
private abbrev exBI₃P (v : ExBB) : Bool := v.2.2.2 == 0

private noncomputable def exB_ideal_of_pred (P : ExBB → Bool)
    (hP : P (0, 0, 0, 0) = true ∧ (∀ v w, P v = true → P w = true → P (v + w) = true) ∧
      (∀ v, P v = true → P (-v) = true) ∧
      (∀ g : ExBC, ∀ v : ExBB, P v = true → P (exBAct g v) = true) ∧
      (∀ v w : ExBB, P v = true → P (exBAct (exBDeltaInv v) w - w) = true)) : Ideal ExBBrace :=
  { carrier := {x : ExBBrace | P x.toAdd = true}, zero_mem' := hP.1,
    add_mem' := fun ha hb ↦ hP.2.1 _ _ ha hb, neg_mem' := fun ha ↦ hP.2.2.1 _ ha,
    mul_mem' := fun {x y} hx hy ↦ by
      change P (x * y).toAdd = true; rw [mul_eq_add_lambdaFun, CocycleBrace.toAdd_add,
        exBBrace_lambda_toAdd]; exact hP.2.1 _ _ hx (hP.2.2.2.1 _ _ hy),
    inv_mem' := fun {x} hx ↦ by
      change P x⁻¹.toAdd = true; rw [inv_eq_lambdaFun_inv_neg, exBBrace_lambda_toAdd,
        CocycleBrace.toAdd_neg]; exact hP.2.2.2.1 _ _ (hP.2.2.1 _ hx),
    add_normal' := fun n hn g ↦ by
      change P (g + n + -g).toAdd = true; rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]
      exact hn,
    lambda_mem' := fun a x hx ↦ by
      change P (lambdaFun a x).toAdd = true; rw [exBBrace_lambda_toAdd]; exact hP.2.2.2.1 _ _ hx,
    star_right_mem' := fun u hu a ↦ by
      change P (star u a).toAdd = true; rw [exBBrace_star_toAdd]; exact hP.2.2.2.2 _ _ hu }

/-- Unique minimal nonzero ideal $J = \langle 2a, c, d \rangle_+$ of order $8$ (L1313). -/
noncomputable def exBJ : Ideal ExBBrace := exB_ideal_of_pred exBJP (by decide)
/-- Order-$16$ ideal $I_1 = \langle 2a, c, d, e \rangle_+$ of `ExBBrace` (L1313). -/
noncomputable def exBI₁ : Ideal ExBBrace := exB_ideal_of_pred exBI₁P (by decide)
/-- Order-$16$ ideal $I_2 = \langle a + e, 2a, c, d \rangle_+$ of `ExBBrace` (L1313). -/
noncomputable def exBI₂ : Ideal ExBBrace := exB_ideal_of_pred exBI₂P (by decide)
/-- Order-$16$ ideal $I_3 = \langle a, c, d \rangle_+$ of `ExBBrace` (L1313). -/
noncomputable def exBI₃ : Ideal ExBBrace := exB_ideal_of_pred exBI₃P (by decide)

@[simp, grind =] theorem mem_exBJ_iff {x : ExBBrace} :
    x ∈ exBJ ↔ ((x.toAdd.1 == 0 || x.toAdd.1 == 2) && (x.toAdd.2.2.2 == 0)) = true := Iff.rfl
@[simp, grind =] theorem mem_exBI₁_iff {x : ExBBrace} :
    x ∈ exBI₁ ↔ (x.toAdd.1 == 0 || x.toAdd.1 == 2) = true := Iff.rfl
@[simp, grind =] theorem mem_exBI₂_iff {x : ExBBrace} :
    x ∈ exBI₂ ↔ ((x.toAdd.1 == 0 || x.toAdd.1 == 2) == (x.toAdd.2.2.2 == 0)) = true := Iff.rfl
@[simp, grind =] theorem mem_exBI₃_iff {x : ExBBrace} :
    x ∈ exBI₃ ↔ (x.toAdd.2.2.2 == 0) = true := Iff.rfl

private lemma card_exB_ideal_pred {I : Ideal ExBBrace} (P : ExBB → Bool)
    (hI : ∀ x : ExBBrace, x ∈ I ↔ P x.toAdd = true) :
    Nat.card I = Fintype.card {v : ExBB // P v = true} := by
  have e : I ≃ {v : ExBB // P v = true} :=
    ⟨fun x ↦ ⟨x.1.toAdd, (hI x.1).mp x.2⟩, fun v ↦ ⟨CocycleBrace.ofAdd v.1, (hI _).mpr v.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

/-- Cardinality $|J| = 8$. -/
theorem card_exBJ : Nat.card exBJ = 8 := by rw [card_exB_ideal_pred exBJP fun _ ↦ .rfl]; decide
/-- Cardinality $|I_1| = 16$. -/
theorem card_exBI₁ : Nat.card exBI₁ = 16 := by rw [card_exB_ideal_pred exBI₁P fun _ ↦ .rfl]; decide
/-- Cardinality $|I_2| = 16$. -/
theorem card_exBI₂ : Nat.card exBI₂ = 16 := by rw [card_exB_ideal_pred exBI₂P fun _ ↦ .rfl]; decide
/-- Cardinality $|I_3| = 16$. -/
theorem card_exBI₃ : Nat.card exBI₃ = 16 := by rw [card_exB_ideal_pred exBI₃P fun _ ↦ .rfl]; decide

private lemma exB_mul_conj_mem {I : Ideal ExBBrace} {g h : ExBC}
    (hg : CocycleBrace.ofAdd (exBDelta g) ∈ I) : CocycleBrace.ofAdd (exBDelta (h * g * h⁻¹)) ∈ I :=
  (CocycleBrace.ext (by simp only [CocycleBrace.toAdd_mul, CocycleBrace.toAdd_inv,
    exBCocycle_apply, exBCocycle_symm_apply, exBDelta_left_inv]) :
    CocycleBrace.ofAdd (exBDelta h) * CocycleBrace.ofAdd (exBDelta g) *
      (CocycleBrace.ofAdd (exBDelta h) : ExBBrace)⁻¹ = CocycleBrace.ofAdd (exBDelta (h * g * h⁻¹)))
    ▸ I.mul_conj_mem hg (CocycleBrace.ofAdd (exBDelta h))

private lemma exB_mul_mem {I : Ideal ExBBrace} {g h : ExBC}
    (hg : CocycleBrace.ofAdd (exBDelta g) ∈ I) (hh : CocycleBrace.ofAdd (exBDelta h) ∈ I) :
    CocycleBrace.ofAdd (exBDelta (g * h)) ∈ I :=
  (CocycleBrace.ext (by simp only [CocycleBrace.toAdd_mul, exBCocycle_apply, exBCocycle_symm_apply,
    exBDelta_left_inv]) : (CocycleBrace.ofAdd (exBDelta g) : ExBBrace) *
      CocycleBrace.ofAdd (exBDelta h) = CocycleBrace.ofAdd (exBDelta (g * h))) ▸ I.mul_mem' hg hh

/-- Every nonzero ideal of `ExBBrace` contains $J = \langle 2a, c, d \rangle_+$ (L1307–1313). -/
theorem exBJ_le_of_ne_bot {I : Ideal ExBBrace} (hI : I ≠ ⊥) : exBJ ≤ I := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hI (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
  let g : ExBC := exBDeltaInv x.toAdd
  have hg_ne : g ≠ 1 := fun h1 ↦ hx0 (CocycleBrace.ext (by
    rw [← exBDelta_right_inv x.toAdd]; change exBDelta g = _; rw [h1]; rfl))
  have hgI : CocycleBrace.ofAdd (exBDelta g) ∈ I :=
    (CocycleBrace.ext (exBDelta_right_inv x.toAdd) : CocycleBrace.ofAdd (exBDelta g) = x) ▸ hxI
  have hcomm (h : ExBC) : CocycleBrace.ofAdd (exBDelta (h * g * h⁻¹ * g⁻¹)) ∈ I :=
    exB_mul_mem (exB_mul_conj_mem hgI)
      ((CocycleBrace.ext (by simp only [CocycleBrace.toAdd_inv, exBCocycle_apply,
        exBCocycle_symm_apply, exBDelta_left_inv]) :
        (CocycleBrace.ofAdd (exBDelta g) : ExBBrace)⁻¹ = CocycleBrace.ofAdd (exBDelta g⁻¹)) ▸
        I.inv_mem' hgI)
  have hZ : CocycleBrace.ofAdd (exBDelta exBG4) ∈ I ∨ CocycleBrace.ofAdd (exBDelta exBG5) ∈ I ∨
      CocycleBrace.ofAdd (exBDelta (exBG4 * exBG5)) ∈ I := by
    have hcases : ∀ k : ExBC, k ≠ 1 → (k = exBG4 ∨ k = exBG5 ∨ k = exBG4 * exBG5) ∨
        (exBG1 * k * exBG1⁻¹ * k⁻¹ = exBG4 ∨ exBG1 * k * exBG1⁻¹ * k⁻¹ = exBG5 ∨
          exBG1 * k * exBG1⁻¹ * k⁻¹ = exBG4 * exBG5) ∨
        (exBG2 * k * exBG2⁻¹ * k⁻¹ = exBG4 ∨ exBG2 * k * exBG2⁻¹ * k⁻¹ = exBG5 ∨
          exBG2 * k * exBG2⁻¹ * k⁻¹ = exBG4 * exBG5) := by decide
    have hput {k : ExBC} (hk : CocycleBrace.ofAdd (exBDelta k) ∈ I)
        (h : k = exBG4 ∨ k = exBG5 ∨ k = exBG4 * exBG5) :
        CocycleBrace.ofAdd (exBDelta exBG4) ∈ I ∨ CocycleBrace.ofAdd (exBDelta exBG5) ∈ I ∨
          CocycleBrace.ofAdd (exBDelta (exBG4 * exBG5)) ∈ I := by
      rcases h with rfl | rfl | rfl; exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]
    rcases hcases g hg_ne with h | h | h
    exacts [hput hgI h, hput (hcomm exBG1) h, hput (hcomm exBG2) h]
  have hstar {u v w : ExBB} (hv : CocycleBrace.ofAdd v ∈ I)
      (he : exBAct (exBDeltaInv u) v - v = w) : CocycleBrace.ofAdd w ∈ I :=
    (CocycleBrace.ext (by rw [exBBrace_star_toAdd]; exact he) :
      star (CocycleBrace.ofAdd u : ExBBrace) (CocycleBrace.ofAdd v) = CocycleBrace.ofAdd w) ▸
      I.star_mem_left _ hv
  have h2a_g (h : (CocycleBrace.ofAdd (2, 0, 0, 0) : ExBBrace) ∈ I) :
      CocycleBrace.ofAdd (exBDelta (exBG4 * exBG1)) ∈ I :=
    (by decide : exBDelta (exBG4 * exBG1) = (2, 0, 0, 0)).symm ▸ h
  have hgens : (CocycleBrace.ofAdd (2, 0, 0, 0) : ExBBrace) ∈ I ∧
      (CocycleBrace.ofAdd (0, 1, 0, 0) : ExBBrace) ∈ I ∧
      (CocycleBrace.ofAdd (0, 0, 1, 0) : ExBBrace) ∈ I := by
    rcases hZ with h4 | h5 | h45
    · have h2a := hstar (u := (3, 1, 0, 0)) (w := (2, 0, 0, 0)) h4 (by decide)
      have h1 : CocycleBrace.ofAdd (exBDelta exBG1) ∈ I :=
        (by decide : exBG4 * (exBG4 * exBG1) = exBG1) ▸ exB_mul_mem h4 (h2a_g h2a)
      have h51 : CocycleBrace.ofAdd (exBDelta (exBG5 * exBG1)) ∈ I :=
        (by decide : exBG3 * exBG1 * exBG3⁻¹ = exBG5 * exBG1) ▸ exB_mul_conj_mem h1
      exact ⟨h2a, h4, (by decide : exBDelta ((exBG5 * exBG1) * exBG1) = (0, 0, 1, 0)) ▸
        exB_mul_mem h51 h1⟩
    · have h2a := hstar (u := (0, 1, 1, 1)) (w := (2, 0, 0, 0)) h5 (by decide)
      have h1 : CocycleBrace.ofAdd (exBDelta exBG1) ∈ I :=
        (by decide : exBG2 * (exBG4 * exBG1) * exBG2⁻¹ = exBG1) ▸ exB_mul_conj_mem (h2a_g h2a)
      exact ⟨h2a, (by decide : exBDelta ((exBG4 * exBG1) * exBG1) = (0, 1, 0, 0)) ▸
        exB_mul_mem (h2a_g h2a) h1, h5⟩
    · have h2a := hstar (u := (0, 1, 1, 1)) (w := (2, 0, 0, 0)) h45 (by decide)
      have h541 : CocycleBrace.ofAdd (exBDelta (exBG5 * exBG4 * exBG1)) ∈ I :=
        (by decide : exBG3 * (exBG4 * exBG1) * exBG3⁻¹ = exBG5 * exBG4 * exBG1) ▸
          exB_mul_conj_mem (h2a_g h2a)
      have h5 : CocycleBrace.ofAdd (exBDelta exBG5) ∈ I :=
        (by decide : (exBG5 * exBG4 * exBG1) * (exBG4 * exBG1) = exBG5) ▸
          exB_mul_mem h541 (h2a_g h2a)
      exact ⟨h2a, (by decide : exBDelta ((exBG4 * exBG5) * exBG5) = (0, 1, 0, 0)) ▸
        exB_mul_mem h45 h5, h5⟩
  obtain ⟨h2a, hc, hd⟩ := hgens
  rintro ⟨⟨a, c, d, e⟩⟩ hJ
  obtain ⟨ha, rfl⟩ := (by decide : ∀ (a : ZMod 4) (c d e : ZMod 2),
    exBJP (a, c, d, e) = true → (a = 0 ∨ a = 2) ∧ e = 0) a c d e hJ
  have heq : (if a == 2 then (CocycleBrace.ofAdd (2, 0, 0, 0) : ExBBrace) else 0) +
      (if c == 1 then CocycleBrace.ofAdd (0, 1, 0, 0) else 0) +
      (if d == 1 then CocycleBrace.ofAdd (0, 0, 1, 0) else 0) =
      CocycleBrace.ofAdd (a, c, d, 0) := by
    apply CocycleBrace.ext; rcases ha with rfl | rfl <;> fin_cases c <;> fin_cases d <;> decide
  exact heq ▸ I.add_mem' (I.add_mem' (by split_ifs; exacts [h2a, I.zero_mem'])
    (by split_ifs; exacts [hc, I.zero_mem'])) (by split_ifs; exacts [hd, I.zero_mem'])

/-- $J$ is the unique minimal ideal of `ExBBrace`. -/
theorem isMinimal_exBJ : Ideal.IsMinimal exBJ := Ideal.isMinimal_iff.mpr
  ⟨fun hbot ↦ by
    have hc : (CocycleBrace.ofAdd (0, 1, 0, 0) : ExBBrace) ∈ (⊥ : Ideal ExBBrace) :=
      hbot ▸ (by rw [mem_exBJ_iff]; decide)
    rw [Ideal.mem_bot] at hc; have h := congrArg CocycleBrace.toAdd hc; revert h; decide,
   fun K hKJ ↦ by
    by_cases hK : K = ⊥
    exacts [Or.inl hK, Or.inr (le_antisymm hKJ (exBJ_le_of_ne_bot hK))]⟩

/-- The quotient `ExBBrace ⧸ exBJ` is an abelian brace (L1313). -/
theorem isAbelian_quotient_exBJ : IsAbelian (ExBBrace ⧸ exBJ.toAddSubgroup) := by
  rw [isAbelian_iff_derivedIdeal_eq_bot, eq_bot_iff]
  have hcomm : idealCommutator (⊤ : Ideal ExBBrace) ⊤ ≤ exBJ := by
    rw [idealCommutator_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
    have hs : ∀ v w : ExBB, exBJP (exBAct (exBDeltaInv v) w - w) = true := by decide
    refine ⟨fun x _ y _ ↦ ?_, fun y _ x _ ↦ ?_, fun x _ y _ ↦
      (by rw [add_comm x y, add_sub_cancel_right, sub_self] : x + y - x - y = 0) ▸ exBJ.zero_mem'⟩
    · change exBJP (star x y).toAdd = true; rw [exBBrace_star_toAdd]; exact hs _ _
    · change exBJP (star y x).toAdd = true; rw [exBBrace_star_toAdd]; exact hs _ _
  have htop : (⊤ : Ideal ExBBrace).map (Ideal.Quotient.mk_surjective exBJ) = ⊤ :=
    eq_top_iff.mpr fun q _ ↦
      let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective exBJ q; ⟨a, Ideal.mem_top a, ha⟩
  rw [derivedIdeal_def, ← htop, ← map_idealCommutator]
  rintro _ ⟨a, ha, rfl⟩
  exact Ideal.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff exBJ).mpr (hcomm ha))

/-- Complete classification of all $6$ ideals of `ExBBrace`. -/
theorem ideal_eq_or_of_exBBrace (I : Ideal ExBBrace) :
    I = ⊥ ∨ I = exBJ ∨ I = exBI₁ ∨ I = exBI₂ ∨ I = exBI₃ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  have hJ : exBJ ≤ I := exBJ_le_of_ne_bot hbot
  have hcoset {x y : ExBBrace} (hx : x ∈ I) (h1 : exBI₁P x.toAdd = exBI₁P y.toAdd)
      (h2 : exBI₃P x.toAdd = exBI₃P y.toAdd) : y ∈ I :=
    (by simp only [add_assoc, neg_add_cancel, add_zero] : (y + -x) + x = y) ▸ I.add_mem' (hJ (by
      rw [mem_exBJ_iff, CocycleBrace.toAdd_add, CocycleBrace.toAdd_neg]
      exact (by decide : ∀ (a₁ a₂ : ZMod 4) (e₁ e₂ : ZMod 2),
        (a₁ == 0 || a₁ == 2) = (a₂ == 0 || a₂ == 2) → (e₁ == 0) = (e₂ == 0) →
        (((a₂ + -a₁) == 0 || (a₂ + -a₁) == 2) && ((e₂ + -e₁) == 0)) = true)
        x.toAdd.1 y.toAdd.1 x.toAdd.2.2.2 y.toAdd.2.2.2 h1 h2)) hx
  have hgoal (P : ExBB → Bool) (h00 : P (0, 0, 0, 0) = true)
      (h01 : P (0, 0, 0, 1) = true ↔ (CocycleBrace.ofAdd (0, 0, 0, 1) : ExBBrace) ∈ I)
      (h10 : P (1, 0, 0, 0) = true ↔ (CocycleBrace.ofAdd (1, 0, 0, 0) : ExBBrace) ∈ I)
      (h11 : P (1, 0, 0, 1) = true ↔ (CocycleBrace.ofAdd (1, 0, 0, 1) : ExBBrace) ∈ I)
      (hP : ∀ u v : ExBB, exBI₁P u = exBI₁P v → exBI₃P u = exBI₃P v → P u = P v) :
      ∀ y : ExBBrace, y ∈ I ↔ P y.toAdd = true := fun y ↦ by
    have hrep (r : ExBBrace) (h1 : exBI₁P y.toAdd = exBI₁P r.toAdd)
        (h2 : exBI₃P y.toAdd = exBI₃P r.toAdd) : y ∈ I ↔ r ∈ I :=
      ⟨fun hy ↦ hcoset hy h1 h2, fun hr ↦ hcoset hr h1.symm h2.symm⟩
    cases h1 : exBI₁P y.toAdd <;> cases h2 : exBI₃P y.toAdd
    · rw [hrep (CocycleBrace.ofAdd (1, 0, 0, 1)) (by rw [h1]; rfl) (by rw [h2]; rfl),
        hP y.toAdd (1, 0, 0, 1) (by rw [h1]; rfl) (by rw [h2]; rfl)]; exact h11.symm
    · rw [hrep (CocycleBrace.ofAdd (1, 0, 0, 0)) (by rw [h1]; rfl) (by rw [h2]; rfl),
        hP y.toAdd (1, 0, 0, 0) (by rw [h1]; rfl) (by rw [h2]; rfl)]; exact h10.symm
    · rw [hrep (CocycleBrace.ofAdd (0, 0, 0, 1)) (by rw [h1]; rfl) (by rw [h2]; rfl),
        hP y.toAdd (0, 0, 0, 1) (by rw [h1]; rfl) (by rw [h2]; rfl)]; exact h01.symm
    · rw [hP y.toAdd (0, 0, 0, 0) (by rw [h1]; rfl) (by rw [h2]; rfl), h00]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hJ (show exBJP y.toAdd = true by simp [exBJP, h1, h2])⟩
  have hT {b : Bool} {p : Prop} (hb : b = true) (hp : p) : b = true ↔ p := by simp [hb, hp]
  have hF {b : Bool} {p : Prop} (hb : b = false) (hp : ¬ p) : b = true ↔ p := by simp [hb, hp]
  by_cases he : (CocycleBrace.ofAdd (0, 0, 0, 1) : ExBBrace) ∈ I <;>
    by_cases ha : (CocycleBrace.ofAdd (1, 0, 0, 0) : ExBBrace) ∈ I <;>
    by_cases hae : (CocycleBrace.ofAdd (1, 0, 0, 1) : ExBBrace) ∈ I
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| Ideal.ext fun y ↦ by
      rw [hgoal (fun _ ↦ true) rfl (hT rfl he) (hT rfl ha) (hT rfl hae) (by decide) y]; simp
  · exact absurd ((CocycleBrace.ext (by decide) : (CocycleBrace.ofAdd (1, 0, 0, 0) : ExBBrace) +
      CocycleBrace.ofAdd (0, 0, 0, 1) = CocycleBrace.ofAdd (1, 0, 0, 1)) ▸ I.add_mem' ha he) hae
  · exact absurd ((CocycleBrace.ext (by decide) : (CocycleBrace.ofAdd (1, 0, 0, 1) : ExBBrace) +
      CocycleBrace.ofAdd (0, 0, 0, 1) = CocycleBrace.ofAdd (1, 0, 0, 0)) ▸ I.add_mem' hae he) ha
  · exact .inr <| .inr <| .inl <| Ideal.ext <| hgoal exBI₁P rfl (hT rfl he) (hF rfl ha) (hF rfl hae)
      (by decide)
  · exact absurd ((CocycleBrace.ext (by decide) : (CocycleBrace.ofAdd (1, 0, 0, 1) : ExBBrace) +
      -CocycleBrace.ofAdd (1, 0, 0, 0) = CocycleBrace.ofAdd (0, 0, 0, 1)) ▸
      I.add_mem' hae (I.neg_mem' ha)) he
  · exact .inr <| .inr <| .inr <| .inr <| .inl <| Ideal.ext <| hgoal exBI₃P rfl (hF rfl he)
      (hT rfl ha) (hF rfl hae) (by decide)
  · exact .inr <| .inr <| .inr <| .inl <| Ideal.ext <| hgoal exBI₂P rfl (hF rfl he) (hF rfl ha)
      (hT rfl hae) (by decide)
  · exact .inr <| .inl <| Ideal.ext <| hgoal exBJP rfl (hF rfl he) (hF rfl ha) (hF rfl hae)
      (by decide)

private lemma card_bot_exBBrace : Nat.card (⊥ : Ideal ExBBrace) = 1 := by
  rw [card_exB_ideal_pred (fun v ↦ v == (0, 0, 0, 0)) (fun x ↦
    ⟨fun h ↦ by rw [Ideal.mem_bot.mp h]; rfl,
     fun h ↦ Ideal.mem_bot.mpr (CocycleBrace.ext (beq_iff_eq.mp h))⟩)]; decide
private lemma card_top_exBBrace : Nat.card (⊤ : Ideal ExBBrace) = 32 := by
  rw [card_exB_ideal_pred (fun _ ↦ true) (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Ideal.mem_top _⟩)]; decide

/-- $J$ is the unique ideal of `ExBBrace` of order $8$ (L1313). -/
theorem unique_ideal_card_eight {I : Ideal ExBBrace} (hcard : Nat.card I = 8) : I = exBJ := by
  rcases ideal_eq_or_of_exBBrace I with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [card_bot_exBBrace, card_exBJ, card_exBI₁, card_exBI₂, card_exBI₃,
      card_top_exBBrace] at hcard <;> first | rfl | omega

/-- The only ideals of `ExBBrace` of order $16$ are $I_1$, $I_2$, and $I_3$ (L1313). -/
theorem ideal_of_card_16_eq {I : Ideal ExBBrace} (hcard : Nat.card I = 16) :
    I = exBI₁ ∨ I = exBI₂ ∨ I = exBI₃ := by
  rcases ideal_eq_or_of_exBBrace I with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [card_bot_exBBrace, card_exBJ, card_exBI₁, card_exBI₂, card_exBI₃,
      card_top_exBBrace] at hcard <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | omega

/-! ### 3. Explicit $c$-Series of $I_1, I_2, I_3$ and Failure of Fitting (L1315–1318) -/

private lemma isCentrallyNilpotent_of_chain3 {I : Ideal ExBBrace} (P Q₁ Q₂ : ExBB → Bool)
    (hI : ∀ x : ExBBrace, x ∈ I ↔ P x.toAdd = true)
    (hQ : ∀ Q, (Q = Q₁ ∨ Q = Q₂) → Q (0, 0, 0, 0) = true ∧
      (∀ v w, Q v = true → Q w = true → Q (v + w) = true) ∧ (∀ v, Q v = true → Q (-v) = true) ∧
      (∀ v w, P v = true → Q w = true → Q (exBAct (exBDeltaInv v) w) = true) ∧
      (∀ v w, Q v = true → P w = true → Q (exBAct (exBDeltaInv v) w - w) = true))
    (h12 : ∀ v : ExBB, Q₁ v = true → Q₂ v = true)
    (hs1 : ∀ v w, Q₁ v = true → P w = true →
      exBAct (exBDeltaInv v) w - w = (0, 0, 0, 0) ∧ exBAct (exBDeltaInv w) v - v = (0, 0, 0, 0))
    (hs2 : ∀ v w, Q₂ v = true → P w = true →
      Q₁ (exBAct (exBDeltaInv v) w - w) = true ∧ Q₁ (exBAct (exBDeltaInv w) v - v) = true)
    (hs3 : ∀ v w, P v = true → P w = true → Q₂ (exBAct (exBDeltaInv v) w - w) = true) :
    IsCentrallyNilpotent I := by
  let mkId (Q : ExBB → Bool) (hm : Q = Q₁ ∨ Q = Q₂) : Ideal I :=
    let ⟨h0, hadd, hneg, hlam, hst⟩ := hQ Q hm
    { carrier := {x : I | Q x.1.toAdd = true}, zero_mem' := h0,
      add_mem' := fun ha hb ↦ hadd _ _ ha hb, neg_mem' := fun ha ↦ hneg _ ha,
      mul_mem' := fun {x y} hx hy ↦ by
        change Q (x.1 * y.1).toAdd = true; rw [mul_eq_add_lambdaFun, CocycleBrace.toAdd_add,
          exBBrace_lambda_toAdd]; exact hadd _ _ hx (hlam _ _ ((hI x.1).mp x.2) hy),
      inv_mem' := fun {x} hx ↦ by
        change Q x.1⁻¹.toAdd = true; rw [inv_eq_lambdaFun_inv_neg, exBBrace_lambda_toAdd,
          CocycleBrace.toAdd_neg]; exact hlam _ _ ((hI _).mp (I.inv_mem' x.2)) (hneg _ hx),
      add_normal' := fun n hn g ↦ by
        change Q (g.1 + n.1 + -g.1).toAdd = true
        rw [add_comm g.1 n.1, add_assoc, add_neg_cancel, add_zero]; exact hn,
      lambda_mem' := fun a x hx ↦ by
        change Q (lambdaFun a.1 x.1).toAdd = true; rw [exBBrace_lambda_toAdd]
        exact hlam _ _ ((hI a.1).mp a.2) hx,
      star_right_mem' := fun u hu a ↦ by
        change Q (star u.1 a.1).toAdd = true; rw [exBBrace_star_toAdd]
        exact hst _ _ hu ((hI a.1).mp a.2) }
  refine isCentrallyNilpotent_iff_exists_finiteCSeries.mpr
    ⟨3, ![⊥, mkId Q₁ (.inl rfl), mkId Q₂ (.inr rfl), ⊤],
     (isFiniteCSeries_iff I).mpr ⟨rfl, rfl, fun k ↦ ?_⟩⟩
  rw [Ideal.isCFactor_iff_idealCommutator_top_le]
  have hcomm_le : ∀ {U V : Ideal I},
      (∀ x ∈ U, ∀ y : I, star x y ∈ V ∧ star y x ∈ V) → idealCommutator U ⊤ ≤ V :=
    fun {U V} hUV ↦ by
      rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
      exact ⟨fun x hx y _ ↦ (hUV x hx y).1, fun y _ x hx ↦ (hUV x hx y).2, fun x _ y _ ↦
        (Subtype.ext (by change x.1 + y.1 - x.1 - y.1 = 0; rw [add_comm x.1 y.1,
          add_sub_cancel_right, sub_self]) : x + y - x - y = 0) ▸ V.zero_mem'⟩
  fin_cases k
  · refine ⟨bot_le, hcomm_le fun x hx y ↦ ?_⟩
    have h := hs1 x.1.toAdd y.1.toAdd hx ((hI y.1).mp y.2)
    exact ⟨Ideal.mem_bot.mpr (Subtype.ext (CocycleBrace.ext (by
        change (star x.1 y.1).toAdd = (0, 0, 0, 0); rw [exBBrace_star_toAdd]; exact h.1))),
      Ideal.mem_bot.mpr (Subtype.ext (CocycleBrace.ext (by
        change (star y.1 x.1).toAdd = (0, 0, 0, 0); rw [exBBrace_star_toAdd]; exact h.2)))⟩
  · refine ⟨fun x hx ↦ h12 x.1.toAdd hx, hcomm_le fun x hx y ↦ ?_⟩
    have h := hs2 x.1.toAdd y.1.toAdd hx ((hI y.1).mp y.2)
    exact ⟨by change Q₁ (star x.1 y.1).toAdd = true; rw [exBBrace_star_toAdd]; exact h.1,
      by change Q₁ (star y.1 x.1).toAdd = true; rw [exBBrace_star_toAdd]; exact h.2⟩
  · refine ⟨le_top, hcomm_le fun x _ y ↦ ⟨?_, ?_⟩⟩
    · change Q₂ (star x.1 y.1).toAdd = true; rw [exBBrace_star_toAdd]
      exact hs3 x.1.toAdd y.1.toAdd ((hI x.1).mp x.2) ((hI y.1).mp y.2)
    · change Q₂ (star y.1 x.1).toAdd = true; rw [exBBrace_star_toAdd]
      exact hs3 y.1.toAdd x.1.toAdd ((hI y.1).mp y.2) ((hI x.1).mp x.2)

/-- $I_1$ is centrally nilpotent via $0 \le \langle c \rangle \le \langle 2a, c \rangle \le I_1$
(L1316). -/
theorem isCentrallyNilpotent_exBI₁ : IsCentrallyNilpotent exBI₁ :=
  isCentrallyNilpotent_of_chain3 exBI₁P (fun v ↦ v == (0, 0, 0, 0) || v == (0, 1, 0, 0))
    (fun v ↦ (v.1 == 0 || v.1 == 2) && v.2.2.1 == 0 && v.2.2.2 == 0) (fun _ ↦ Iff.rfl)
    (by rintro _ (rfl | rfl) <;> exact ⟨rfl, by decide, by decide, by decide, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- $I_2$ is centrally nilpotent via $0 \le \langle c + d \rangle \le \langle 2a, c + d \rangle
\le I_2$ (L1316). -/
theorem isCentrallyNilpotent_exBI₂ : IsCentrallyNilpotent exBI₂ :=
  isCentrallyNilpotent_of_chain3 exBI₂P (fun v ↦ v == (0, 0, 0, 0) || v == (0, 1, 1, 0))
    (fun v ↦ (v.1 == 0 || v.1 == 2) && (v.2.1 == v.2.2.1) && v.2.2.2 == 0) (fun _ ↦ Iff.rfl)
    (by rintro _ (rfl | rfl) <;> exact ⟨rfl, by decide, by decide, by decide, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- $I_3$ is centrally nilpotent via $0 \le \langle d \rangle \le \langle 2a, d \rangle \le I_3$
(L1317). -/
theorem isCentrallyNilpotent_exBI₃ : IsCentrallyNilpotent exBI₃ :=
  isCentrallyNilpotent_of_chain3 exBI₃P (fun v ↦ v == (0, 0, 0, 0) || v == (0, 0, 1, 0))
    (fun v ↦ (v.1 == 0 || v.1 == 2) && v.2.1 == 0 && v.2.2.2 == 0) (fun _ ↦ Iff.rfl)
    (by rintro _ (rfl | rfl) <;> exact ⟨rfl, by decide, by decide, by decide, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)

private lemma eq_top_of_witnesses {K : Ideal ExBBrace} {v₁ v₂ v₃ : ExBB}
    (h1 : CocycleBrace.ofAdd v₁ ∈ K) (hn1 : exBI₁P v₁ ≠ true)
    (h2 : CocycleBrace.ofAdd v₂ ∈ K) (hn2 : exBI₂P v₂ ≠ true)
    (h3 : CocycleBrace.ofAdd v₃ ∈ K) (hn3 : exBI₃P v₃ ≠ true) : K = ⊤ := by
  have hJ1 : exBJ ≤ exBI₁ := fun x hx ↦ (Bool.and_eq_true _ _).mp hx |>.1
  rcases ideal_eq_or_of_exBBrace K with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [absurd ((bot_le : (⊥ : Ideal ExBBrace) ≤ exBI₁) h1) hn1, absurd (hJ1 h1) hn1,
    absurd h1 hn1, absurd h2 hn2, absurd h3 hn3, rfl]

/-- $I_1 \sqcup I_2 = \top$ (L1317). -/
theorem exBI₁_sup_exBI₂ : exBI₁ ⊔ exBI₂ = ⊤ := eq_top_of_witnesses
  (le_sup_right (a := exBI₁) (b := exBI₂) (show exBI₂P (1, 0, 0, 1) = true by decide)) (by decide)
  (le_sup_left (a := exBI₁) (b := exBI₂) (show exBI₁P (0, 0, 0, 1) = true by decide)) (by decide)
  (le_sup_left (a := exBI₁) (b := exBI₂) (show exBI₁P (0, 0, 0, 1) = true by decide)) (by decide)
/-- $I_1 \sqcup I_3 = \top$ (L1317). -/
theorem exBI₁_sup_exBI₃ : exBI₁ ⊔ exBI₃ = ⊤ := eq_top_of_witnesses
  (le_sup_right (a := exBI₁) (b := exBI₃) (show exBI₃P (1, 0, 0, 0) = true by decide)) (by decide)
  (le_sup_left (a := exBI₁) (b := exBI₃) (show exBI₁P (0, 0, 0, 1) = true by decide)) (by decide)
  (le_sup_left (a := exBI₁) (b := exBI₃) (show exBI₁P (0, 0, 0, 1) = true by decide)) (by decide)
/-- $I_2 \sqcup I_3 = \top$ (L1317). -/
theorem exBI₂_sup_exBI₃ : exBI₂ ⊔ exBI₃ = ⊤ := eq_top_of_witnesses
  (le_sup_right (a := exBI₂) (b := exBI₃) (show exBI₃P (1, 0, 0, 0) = true by decide)) (by decide)
  (le_sup_right (a := exBI₂) (b := exBI₃) (show exBI₃P (1, 0, 0, 0) = true by decide)) (by decide)
  (le_sup_left (a := exBI₂) (b := exBI₃) (show exBI₂P (1, 0, 0, 1) = true by decide)) (by decide)

/-- **Headline theorem (Section 6, Example `\ref{ex:nofitting}`)**: there is no analogue of
Fitting's theorem for central nilpotency of classical left braces. -/
theorem exists_leftBrace_sup_centrallyNilpotent_not_centrallyNilpotent :
    ∃ (A : Type) (_ : LeftBrace A) (I J : Ideal A),
      Nat.card A = 32 ∧ IsCentrallyNilpotent I ∧ IsCentrallyNilpotent J ∧
      I ⊔ J = ⊤ ∧ ¬ IsCentrallyNilpotent A :=
  ⟨ExBBrace, inferInstance, exBI₁, exBI₂, card_exBBrace, isCentrallyNilpotent_exBI₁,
    isCentrallyNilpotent_exBI₂, exBI₁_sup_exBI₂, not_isCentrallyNilpotent_exBBrace⟩

/-! ### 4. Erratum 1 Counterexample (Definition `\ref{definitioncentralnilp}`, L859) -/

/-- **Erratum 1 counterexample**: `exBI₁` is centrally nilpotent as a brace, yet is NOT
`ExBBrace`-centrally nilpotent. -/
theorem not_isBCentrallyNilpotent_exBI₁ : ¬ IsBCentrallyNilpotent exBI₁ := fun hbn ↦ by
  have hcomm_ne : idealCommutator exBJ exBI₁ ≠ ⊥ := fun hbot ↦ by
    have h2a : (CocycleBrace.ofAdd (2, 0, 0, 0) : ExBBrace) ∈ idealCommutator exBJ exBI₁ :=
      (CocycleBrace.ext (by rw [exBBrace_star_toAdd]; decide) :
        star (CocycleBrace.ofAdd (0, 0, 1, 0) : ExBBrace) (CocycleBrace.ofAdd (0, 0, 0, 1)) =
          CocycleBrace.ofAdd (2, 0, 0, 0)) ▸
        star_mem_idealCommutator_left (by rw [mem_exBJ_iff]; decide) (by rw [mem_exBI₁_iff]; decide)
    rw [hbot, Ideal.mem_bot] at h2a; have h := congrArg CocycleBrace.toAdd h2a; revert h; decide
  have hiter : ∀ n : ℕ, exBJ ≤ lowerBCentralSeries exBI₁ n := fun n ↦ by
    induction n with
    | zero => rw [lowerBCentralSeries_zero]; exact fun x hx ↦ (Bool.and_eq_true _ _).mp hx |>.1
    | succ n ih =>
      rw [lowerBCentralSeries_succ]
      exact (exBJ_le_of_ne_bot hcomm_ne).trans (idealCommutator_mono ih le_rfl)
  obtain ⟨n, hn⟩ := isBCentrallyNilpotent_iff.mp hbn
  exact isMinimal_exBJ.ne_bot (le_bot_iff.mp ((hiter n).trans hn.le))

/-- **Existential Erratum 1 counterexample** (Definition `\ref{definitioncentralnilp}`, L859):
there exists a classical left brace $A$ of order $32$ and an ideal $I \trianglelefteq A$ which is
centrally nilpotent yet not $A$-centrally nilpotent. -/
theorem exists_leftBrace_ideal_isCentrallyNilpotent_not_isBCentrallyNilpotent :
    ∃ (A : Type) (_ : LeftBrace A) (I : Ideal A),
      Nat.card A = 32 ∧ IsCentrallyNilpotent I ∧ ¬ IsBCentrallyNilpotent I :=
  ⟨ExBBrace, inferInstance, exBI₁, card_exBBrace, isCentrallyNilpotent_exBI₁,
    not_isBCentrallyNilpotent_exBI₁⟩

end ExampleB

end Papers.arxiv_2310_07474
