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
public import Mathlib.Data.ZMod.Basic

/-!
# Section 6 Example D (`SmallBrace(32, 24003)`): Non-Solvable Brace With All Subbraces Subideals

Formalization of Example `\ref{ex:D}` and Table `\ref{tab:subid-nonilp}`
(`main.tex`, L1355–1447), constructing `SmallBrace(32, 24003)` on
$(B, +) \cong C_4 \times C_2^3$ and $(C, \cdot) \cong [C_2 \times \mathrm{Q}_8] C_2$ via
`BijectiveCocycle.ofTrifactorizationCard`, verifying all $32$ cocycle entries (recording the $3$
ground-truth values $\delta(e^2) = b + d$, $\delta(e^6 f) = 3a + b + c + d$,
$\delta(e^7 f h) = b + c$ vs L1376/L1394/L1399 misprints), proving $S_{18} = \langle 2a, b, c, d
\rangle_+$ is the unique proper nonzero ideal, establishing $\partial_n(B) = S_{18}$ for all
$n \ge 1$ (hence $B$ is neither solvable nor centrally nilpotent), classifying all $20$ subbraces
($\bot, S_1, \dots, S_{18}, \top$) and all $6$ left ideals ($\bot, S_5, S_8, S_{15}, S_{18},
\top$), verifying all true ideal-in chains (correcting the L1439–1444 permutation of
$S_{15}, S_{16}, S_{17}$), and proving that every subbrace of $B$ has a finite ideal-in chain to
$\top$.

## Source correspondence & errata

- `main.tex` (arXiv:2310.07474): Example `\label{ex:D}` and Table
  `\label{tab:subid-nonilp}` (L1355–1447).
- Table `\ref{tab:subid-nonilp}`: L1376 prints $\delta(e^2) = b + c$ (true value $b + d$); L1394
  prints key $e^6 h$ (duplicating L1393) for $3a + b + c + d$ (true key $e^6 f$); L1399 prints
  $\delta(e^7 f h) = b + d$ (true value $b + c$).
- Ideal-in chains (L1439–1444): the indices of $S_{15}, S_{16}, S_{17}$ are permuted relative to
  L1431–1433; the true order-$8$ parents are $S_9, S_{10} \trianglelefteq S_{15}$, $S_8, S_{11},
  S_{14} \trianglelefteq S_{16}$, and $S_{12}, S_{13} \trianglelefteq S_{17}$ (also $S_8
  \trianglelefteq S_{15}, S_{17}$).
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

section ExampleD

/-! ### 1. Groups $B = C_4 \times C_2^3$, $C \cong [C_2 \times \mathrm{Q}_8] C_2$, and Action -/

/-- Additive carrier $B = C_4 \times C_2^3$ of Example `\ref{ex:D}` (L1360), with generators
$a = (1,0,0,0)$, $b = (0,1,0,0)$, $c = (0,0,1,0)$, $d = (0,0,0,1)$. -/
abbrev ExDB : Type := ZMod 4 × ZMod 2 × ZMod 2 × ZMod 2

/-- Multiplicative group $C = \langle e, f, h \rangle \cong [C_2 \times \mathrm{Q}_8] C_2$
(L1361), in normal form $e^i f^j h^k$. -/
@[ext]
structure ExDC where
  /-- Exponent $i \in \mathbb{Z}/8\mathbb{Z}$ of $e$. -/ eExp : ZMod 8
  /-- Exponent $j \in \{0, 1\}$ of $f$. -/ fExp : Bool
  /-- Exponent $k \in \{0, 1\}$ of $h$. -/ hExp : Bool
  deriving DecidableEq

/-- Equivalence `ExDC ≃ ZMod 8 × Bool × Bool`. -/
@[expose] def exDCEquiv : ExDC ≃ ZMod 8 × Bool × Bool :=
  ⟨fun g ↦ (g.eExp, g.fExp, g.hExp), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite instance on `ExDC`. -/
instance instFintypeExDC : Fintype ExDC :=
  Fintype.ofEquiv (ZMod 8 × Bool × Bool) exDCEquiv.symm

/-- Multiplication on `ExDC` using $f^2 = e^4$, $h^2 = 1$, $h e = e^5 h$, $f e = e^7 f$,
$h f = f h$. -/
@[expose] def exDCMul (x y : ExDC) : ExDC :=
  let sign : ZMod 8 := (if x.fExp then 7 else 1) * (if x.hExp then 5 else 1)
  ⟨x.eExp + sign * y.eExp + if x.fExp && y.fExp then 4 else 0,
    x.fExp != y.fExp, x.hExp != y.hExp⟩

/-- Inversion on `ExDC` in normal form $e^i f^j h^k$. -/
@[expose] def exDCInv (x : ExDC) : ExDC :=
  let sign : ZMod 8 := (if x.fExp then 7 else 1) * (if x.hExp then 5 else 1)
  ⟨-(sign * x.eExp) + if x.fExp then 4 else 0, x.fExp, x.hExp⟩

/-- Group structure on `ExDC` ($|C| = 32$). -/
instance instGroupExDC : Group ExDC where
  one := ⟨0, false, false⟩
  mul := exDCMul
  inv := exDCInv
  mul_assoc := fun ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ ⟨i₃, j₃, k₃⟩ ↦ by
    change exDCMul (exDCMul ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩) ⟨i₃, j₃, k₃⟩ =
      exDCMul ⟨i₁, j₁, k₁⟩ (exDCMul ⟨i₂, j₂, k₂⟩ ⟨i₃, j₃, k₃⟩)
    cases j₁ <;> cases k₁ <;> cases j₂ <;> cases k₂ <;> cases j₃ <;> cases k₃ <;>
      ext <;> simp only [exDCMul, Bool.false_eq_true, Bool.and_self, Bool.and_false,
        Bool.false_and, Bool.bne_false, Bool.bne_true, Bool.not_true, Bool.not_false,
        ↓reduceIte]
    all_goals ring_nf
    all_goals simp only [show (20 : ZMod 8) = 4 from rfl, show (25 : ZMod 8) = 1 from rfl,
      show (28 : ZMod 8) = 4 from rfl, show (49 : ZMod 8) = 1 from rfl,
      show (140 : ZMod 8) = 4 from rfl, show (175 : ZMod 8) = 7 from rfl,
      show (245 : ZMod 8) = 5 from rfl, show (1225 : ZMod 8) = 1 from rfl, mul_one]
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- Generator $e \in C$ of order $8$. -/
@[expose] def exDE : ExDC := ⟨1, false, false⟩
/-- Generator $f \in C$ of order $4$ ($f^2 = e^4$). -/
@[expose] def exDF : ExDC := ⟨0, true, false⟩
/-- Generator $h \in C$ of order $2$. -/
@[expose] def exDH : ExDC := ⟨0, false, true⟩

/-- Cardinality $|C| = 32$. -/
theorem card_exDC : Nat.card ExDC = 32 := by rw [Nat.card_eq_fintype_card]; decide

/-- Defining presentation relations of $C = \langle e, f, h \rangle \cong
[C_2 \times \mathrm{Q}_8] C_2$ (L1361). -/
theorem exDC_relations :
    exDE ^ 8 = 1 ∧ exDF ^ 2 = exDE ^ 4 ∧ exDH ^ 2 = 1 ∧
    exDH * exDE = exDE ^ 5 * exDH ∧ exDF * exDE = exDE ^ 7 * exDF ∧
    exDH * exDF = exDF * exDH :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Lift `ZMod 2` to $\{0, 2\} \le \mathbb{Z}/4\mathbb{Z}$. -/
@[expose] def exDZ2ToZ4 (u : ZMod 2) : ZMod 4 := if u == 1 then 2 else 0
/-- Project `ZMod 4` modulo $2$ to `ZMod 2`. -/
@[expose] def exDZ4ToZ2 (u : ZMod 4) : ZMod 2 := if u.val % 2 == 1 then 1 else 0

/-- Action of $e$ on $B$ (L1405–1408). -/
@[expose] def exDActE (x : ExDB) : ExDB :=
  (x.1 + exDZ2ToZ4 x.2.1 + exDZ2ToZ4 x.2.2.2, x.2.2.1,
    exDZ4ToZ2 x.1 + x.2.1 + x.2.2.2, exDZ4ToZ2 x.1 + x.2.2.2)

/-- Action of $f$ on $B$ (L1405–1408). -/
@[expose] def exDActF (x : ExDB) : ExDB :=
  (x.1 + exDZ2ToZ4 x.2.1, exDZ4ToZ2 x.1 + x.2.1, exDZ4ToZ2 x.1 + x.2.2.1 + x.2.2.2, x.2.2.2)

/-- Action of $h$ on $B$ (L1405–1408). -/
@[expose] def exDActH (x : ExDB) : ExDB := (x.1 + exDZ2ToZ4 x.2.2.2, x.2.1, x.2.2.1, x.2.2.2)

/-- Linear action $\lambda_g : B \to B$ of $g = e^i f^j h^k \in C$ (L1404–1409). -/
@[expose] def exDAct (g : ExDC) (x : ExDB) : ExDB :=
  let y := if g.hExp then exDActH x else x
  exDActE^[g.eExp.val] (if g.fExp then exDActF y else y)

private lemma exDActE_add : ∀ x y : ExDB, exDActE (x + y) = exDActE x + exDActE y := by decide
private lemma exDActF_add : ∀ x y : ExDB, exDActF (x + y) = exDActF x + exDActF y := by decide
private lemma exDActH_add : ∀ x y : ExDB, exDActH (x + y) = exDActH x + exDActH y := by decide

private lemma exDAct_add (g : ExDC) (x y : ExDB) :
    exDAct g (x + y) = exDAct g x + exDAct g y := by
  have hit : ∀ (n : ℕ) (u v : ExDB), exDActE^[n] (u + v) = exDActE^[n] u + exDActE^[n] v :=
    fun n u v ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, exDActE_add]
  rcases g with ⟨i, j, k⟩; dsimp only [exDAct]
  cases j <;> cases k <;>
    simp only [Bool.false_eq_true, ↓reduceIte, exDActH_add, exDActF_add, hit]

private lemma exDAct_zero : ∀ g : ExDC, exDAct g 0 = 0 := by decide

private lemma exDB_eq_of_basis (f₁ f₂ : ExDB → ExDB)
    (h1 : ∀ u v, f₁ (u + v) = f₁ u + f₁ v) (h2 : ∀ u v, f₂ (u + v) = f₂ u + f₂ v)
    (h10 : f₁ 0 = 0) (h20 : f₂ 0 = 0)
    (hb : f₁ (1, 0, 0, 0) = f₂ (1, 0, 0, 0) ∧ f₁ (0, 1, 0, 0) = f₂ (0, 1, 0, 0) ∧
      f₁ (0, 0, 1, 0) = f₂ (0, 0, 1, 0) ∧ f₁ (0, 0, 0, 1) = f₂ (0, 0, 0, 1)) (x : ExDB) :
    f₁ x = f₂ x := by
  have hns : ∀ (f : ExDB → ExDB), (∀ u v, f (u + v) = f u + f v) → f 0 = 0 →
      ∀ (n : ℕ) (u : ExDB), f (n • u) = n • f u := fun f ha h0 n u ↦ by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul, ha, ih, succ_nsmul]
  have hdec : x = x.1.val • (1, 0, 0, 0) + x.2.1.val • (0, 1, 0, 0) +
      x.2.2.1.val • (0, 0, 1, 0) + x.2.2.2.val • (0, 0, 0, 1) := by
    rcases x with ⟨a, b, c, d⟩; revert a b c d; decide
  rw [hdec]
  simp only [h1, h2, hns f₁ h1 h10, hns f₂ h2 h20, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

private lemma exDAct_mul_gen :
    (∀ g : ExDC, ∀ x : ExDB, exDAct (exDE * g) x = exDActE (exDAct g x)) ∧
    (∀ g : ExDC, ∀ x : ExDB, exDAct (exDF * g) x = exDActF (exDAct g x)) ∧
    (∀ g : ExDC, ∀ x : ExDB, exDAct (exDH * g) x = exDActH (exDAct g x)) := by
  refine ⟨fun g x ↦ exDB_eq_of_basis (exDAct (exDE * g)) (fun u ↦ exDActE (exDAct g u))
      (exDAct_add _) (fun u v ↦ by rw [exDAct_add, exDActE_add]) (exDAct_zero _)
      (by rw [exDAct_zero]; rfl) ((by decide : ∀ g : ExDC,
        exDAct (exDE * g) (1, 0, 0, 0) = exDActE (exDAct g (1, 0, 0, 0)) ∧
        exDAct (exDE * g) (0, 1, 0, 0) = exDActE (exDAct g (0, 1, 0, 0)) ∧
        exDAct (exDE * g) (0, 0, 1, 0) = exDActE (exDAct g (0, 0, 1, 0)) ∧
        exDAct (exDE * g) (0, 0, 0, 1) = exDActE (exDAct g (0, 0, 0, 1))) g) x,
    fun g x ↦ exDB_eq_of_basis (exDAct (exDF * g)) (fun u ↦ exDActF (exDAct g u))
      (exDAct_add _) (fun u v ↦ by rw [exDAct_add, exDActF_add]) (exDAct_zero _)
      (by rw [exDAct_zero]; rfl) ((by decide : ∀ g : ExDC,
        exDAct (exDF * g) (1, 0, 0, 0) = exDActF (exDAct g (1, 0, 0, 0)) ∧
        exDAct (exDF * g) (0, 1, 0, 0) = exDActF (exDAct g (0, 1, 0, 0)) ∧
        exDAct (exDF * g) (0, 0, 1, 0) = exDActF (exDAct g (0, 0, 1, 0)) ∧
        exDAct (exDF * g) (0, 0, 0, 1) = exDActF (exDAct g (0, 0, 0, 1))) g) x,
    fun g x ↦ exDB_eq_of_basis (exDAct (exDH * g)) (fun u ↦ exDActH (exDAct g u))
      (exDAct_add _) (fun u v ↦ by rw [exDAct_add, exDActH_add]) (exDAct_zero _)
      (by rw [exDAct_zero]; rfl) ((by decide : ∀ g : ExDC,
        exDAct (exDH * g) (1, 0, 0, 0) = exDActH (exDAct g (1, 0, 0, 0)) ∧
        exDAct (exDH * g) (0, 1, 0, 0) = exDActH (exDAct g (0, 1, 0, 0)) ∧
        exDAct (exDH * g) (0, 0, 1, 0) = exDActH (exDAct g (0, 0, 1, 0)) ∧
        exDAct (exDH * g) (0, 0, 0, 1) = exDActH (exDAct g (0, 0, 0, 1))) g) x⟩

private lemma exDAct_mul (g h : ExDC) (x : ExDB) : exDAct (g * h) x = exDAct g (exDAct h x) := by
  have hnf : ∀ k : ExDC, exDE ^ k.eExp.val * (if k.fExp then exDF else 1) *
      (if k.hExp then exDH else 1) = k := by decide
  have hpow : ∀ (n : ℕ) (u : ExDC) (y : ExDB),
      exDAct (exDE ^ n * u) y = exDActE^[n] (exDAct u y) := fun n u y ↦ by
    induction n generalizing u with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, exDAct_mul_gen.1, ih, Function.iterate_succ_apply']
  conv_lhs => rw [← hnf g]
  rw [mul_assoc, mul_assoc, hpow]; conv_rhs => rw [exDAct]
  cases g.fExp <;> cases g.hExp <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, exDAct_mul_gen.2.1, exDAct_mul_gen.2.2]

/-- Action homomorphism $\lambda : C \to \mathrm{Aut}(\mathrm{Multiplicative}(B))$
(L1404–1409). -/
def exDAction : ExDC →* MulAut (Multiplicative ExDB) where
  toFun g :=
    { toFun := fun m ↦ Multiplicative.ofAdd (exDAct g m.toAdd)
      invFun := fun m ↦ Multiplicative.ofAdd (exDAct g⁻¹ m.toAdd)
      left_inv := fun m ↦ congrArg Multiplicative.ofAdd (show exDAct g⁻¹ (exDAct g m.toAdd) =
        m.toAdd by rw [← exDAct_mul, inv_mul_cancel]; rfl)
      right_inv := fun m ↦ congrArg Multiplicative.ofAdd (show exDAct g (exDAct g⁻¹ m.toAdd) =
        m.toAdd by rw [← exDAct_mul, mul_inv_cancel]; rfl)
      map_mul' := fun m n ↦ congrArg Multiplicative.ofAdd (exDAct_add g m.toAdd n.toAdd) }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' := fun g h ↦ MulEquiv.ext fun _ ↦ congrArg Multiplicative.ofAdd (exDAct_mul g h _)

/-- Verification of all $12$ generator action formulas of Example `\ref{ex:D}` (L1405–1408). -/
theorem exDAction_gens :
    exDAct exDE (1, 0, 0, 0) = (1, 0, 1, 1) ∧ exDAct exDE (0, 1, 0, 0) = (2, 0, 1, 0) ∧
    exDAct exDE (0, 0, 1, 0) = (0, 1, 0, 0) ∧ exDAct exDE (0, 0, 0, 1) = (2, 0, 1, 1) ∧
    exDAct exDF (1, 0, 0, 0) = (1, 1, 1, 0) ∧ exDAct exDF (0, 1, 0, 0) = (2, 1, 0, 0) ∧
    exDAct exDF (0, 0, 1, 0) = (0, 0, 1, 0) ∧ exDAct exDF (0, 0, 0, 1) = (0, 0, 1, 1) ∧
    exDAct exDH (1, 0, 0, 0) = (1, 0, 0, 0) ∧ exDAct exDH (0, 1, 0, 0) = (0, 1, 0, 0) ∧
    exDAct exDH (0, 0, 1, 0) = (0, 0, 1, 0) ∧ exDAct exDH (0, 0, 0, 1) = (2, 0, 0, 1) := by
  repeat (apply And.intro; decide)
  decide

/-! ### 2. Trifactorization, Bijective $1$-Cocycle, and Table `\ref{tab:subid-nonilp}` -/

/-- Exact bijective $1$-cocycle $\delta : C \to B$ of Example `\ref{ex:D}`
(Table `\ref{tab:subid-nonilp}`, L1366–1402, with the $3$ corrected entries). -/
@[expose] def exDDelta (g : ExDC) : ExDB :=
  match g.eExp.val, g.fExp, g.hExp with
  | 0, false, false => (0, 0, 0, 0) | 0, false, true => (0, 0, 1, 0)
  | 0, true,  false => (1, 0, 0, 0) | 0, true,  true => (1, 0, 1, 0)
  | 1, false, false => (3, 1, 0, 0) | 1, false, true => (3, 0, 0, 0)
  | 1, true,  false => (0, 1, 1, 1) | 1, true,  true => (0, 0, 1, 1)
  | 2, false, false => (0, 1, 0, 1) | 2, false, true => (2, 1, 1, 1)
  | 2, true,  false => (3, 0, 0, 1) | 2, true,  true => (1, 0, 1, 1)
  | 3, false, false => (3, 1, 0, 1) | 3, false, true => (1, 0, 0, 1)
  | 3, true,  false => (0, 1, 0, 0) | 3, true,  true => (2, 0, 0, 0)
  | 4, false, false => (2, 1, 1, 0) | 4, false, true => (2, 1, 0, 0)
  | 4, true,  false => (1, 1, 1, 0) | 4, true,  true => (1, 1, 0, 0)
  | 5, false, false => (3, 0, 1, 0) | 5, false, true => (3, 1, 1, 0)
  | 5, true,  false => (2, 0, 0, 1) | 5, true,  true => (2, 1, 0, 1)
  | 6, false, false => (2, 0, 1, 1) | 6, false, true => (0, 0, 0, 1)
  | 6, true,  false => (3, 1, 1, 1) | 6, true,  true => (1, 1, 0, 1)
  | 7, false, false => (3, 0, 1, 1) | 7, false, true => (1, 1, 1, 1)
  | 7, true,  false => (2, 0, 1, 0) | _, _,     _    => (0, 1, 1, 0)

/-- Explicit inverse $\delta^{-1} : B \to C$ of `exDDelta`. -/
@[expose] def exDDeltaInv (x : ExDB) : ExDC :=
  match x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val with
  | 0, 0, 0, 0 => ⟨0, false, false⟩ | 0, 0, 0, 1 => ⟨6, false, true⟩
  | 0, 0, 1, 0 => ⟨0, false, true⟩  | 0, 0, 1, 1 => ⟨1, true, true⟩
  | 0, 1, 0, 0 => ⟨3, true, false⟩  | 0, 1, 0, 1 => ⟨2, false, false⟩
  | 0, 1, 1, 0 => ⟨7, true, true⟩   | 0, 1, 1, 1 => ⟨1, true, false⟩
  | 1, 0, 0, 0 => ⟨0, true, false⟩  | 1, 0, 0, 1 => ⟨3, false, true⟩
  | 1, 0, 1, 0 => ⟨0, true, true⟩   | 1, 0, 1, 1 => ⟨2, true, true⟩
  | 1, 1, 0, 0 => ⟨4, true, true⟩   | 1, 1, 0, 1 => ⟨6, true, true⟩
  | 1, 1, 1, 0 => ⟨4, true, false⟩  | 1, 1, 1, 1 => ⟨7, false, true⟩
  | 2, 0, 0, 0 => ⟨3, true, true⟩   | 2, 0, 0, 1 => ⟨5, true, false⟩
  | 2, 0, 1, 0 => ⟨7, true, false⟩  | 2, 0, 1, 1 => ⟨6, false, false⟩
  | 2, 1, 0, 0 => ⟨4, false, true⟩  | 2, 1, 0, 1 => ⟨5, true, true⟩
  | 2, 1, 1, 0 => ⟨4, false, false⟩ | 2, 1, 1, 1 => ⟨2, false, true⟩
  | 3, 0, 0, 0 => ⟨1, false, true⟩  | 3, 0, 0, 1 => ⟨2, true, false⟩
  | 3, 0, 1, 0 => ⟨5, false, false⟩ | 3, 0, 1, 1 => ⟨7, false, false⟩
  | 3, 1, 0, 0 => ⟨1, false, false⟩ | 3, 1, 0, 1 => ⟨3, false, false⟩
  | 3, 1, 1, 0 => ⟨5, false, true⟩  | _, _, _, _ => ⟨6, true, false⟩

private lemma exDDelta_left_inv : ∀ g : ExDC, exDDeltaInv (exDDelta g) = g := by decide
private lemma exDDelta_right_inv : ∀ x : ExDB, exDDelta (exDDeltaInv x) = x := by decide

private lemma exDDelta_cocycle (g h : ExDC) :
    exDDelta (g * h) = exDDelta g + exDAct g (exDDelta h) := by
  have hgens : (∀ g : ExDC, exDDelta (g * exDE) = exDDelta g + exDAct g (exDDelta exDE)) ∧
      (∀ g : ExDC, exDDelta (g * exDF) = exDDelta g + exDAct g (exDDelta exDF)) ∧
      (∀ g : ExDC, exDDelta (g * exDH) = exDDelta g + exDAct g (exDDelta exDH)) :=
    ⟨by decide, by decide, by decide⟩
  have hstep : ∀ (u v : ExDC),
      (∀ g', exDDelta (g' * u) = exDDelta g' + exDAct g' (exDDelta u)) →
      (∀ g', exDDelta (g' * v) = exDDelta g' + exDAct g' (exDDelta v)) →
      ∀ g', exDDelta (g' * (u * v)) = exDDelta g' + exDAct g' (exDDelta (u * v)) :=
    fun u v hu hv g' ↦ by rw [← mul_assoc, hv, hu, add_assoc, exDAct_mul, ← exDAct_add, ← hv]
  have h1 : ∀ g', exDDelta (g' * 1) = exDDelta g' + exDAct g' (exDDelta 1) := fun g' ↦ by
    rw [mul_one, show exDDelta 1 = 0 from rfl, exDAct_zero, add_zero]
  have hpow : ∀ (n : ℕ) (g' : ExDC),
      exDDelta (g' * exDE ^ n) = exDDelta g' + exDAct g' (exDDelta (exDE ^ n)) := fun n ↦ by
    induction n with
    | zero => simpa using h1
    | succ n ih => intro g'; rw [pow_succ]; exact hstep _ _ ih hgens.1 g'
  rw [← (by decide : ∀ k : ExDC, exDE ^ k.eExp.val * (if k.fExp then exDF else 1) *
    (if k.hExp then exDH else 1) = k) h]
  have hf : ∀ g', exDDelta (g' * (if h.fExp then exDF else 1)) =
      exDDelta g' + exDAct g' (exDDelta (if h.fExp then exDF else 1)) := by
    cases h.fExp; exacts [h1, hgens.2.1]
  have hh : ∀ g', exDDelta (g' * (if h.hExp then exDH else 1)) =
      exDDelta g' + exDAct g' (exDDelta (if h.hExp then exDH else 1)) := by
    cases h.hExp; exacts [h1, hgens.2.2]
  exact hstep _ _ (hstep _ _ (hpow h.eExp.val) hf) hh g

private lemma exDDelta_inv_eq (g : ExDC) : exDAct g⁻¹ (-exDDelta g) = exDDelta g⁻¹ := by
  have h0 : exDDelta (g⁻¹ * g) = 0 := by rw [inv_mul_cancel]; rfl
  rw [exDDelta_cocycle] at h0
  have hneg : exDAct g⁻¹ (-exDDelta g) = -exDAct g⁻¹ (exDDelta g) := by
    have h := exDAct_add g⁻¹ (exDDelta g) (-exDDelta g)
    rw [add_neg_cancel, exDAct_zero] at h; exact eq_neg_of_add_eq_zero_right h.symm
  rw [hneg, eq_neg_of_add_eq_zero_right h0, neg_neg]

/-- The subgroup $D = \langle (3a + b, e), (a, f), (c, h) \rangle \le B \rtimes_\lambda C$. -/
noncomputable def exDD : Subgroup (SemidirectProduct (Multiplicative ExDB) ExDC exDAction) :=
  Subgroup.closure
    {⟨Multiplicative.ofAdd (3, 1, 0, 0), exDE⟩,
     ⟨Multiplicative.ofAdd (1, 0, 0, 0), exDF⟩,
     ⟨Multiplicative.ofAdd (0, 0, 1, 0), exDH⟩}

/-- Exact membership characterization of $D$: $(x, g) \in D \iff x = \delta(g)$. -/
theorem mem_exDD_iff {x : SemidirectProduct (Multiplicative ExDB) ExDC exDAction} :
    x ∈ exDD ↔ x.left = Multiplicative.ofAdd (exDDelta x.right) := by
  let S : Subgroup (SemidirectProduct (Multiplicative ExDB) ExDC exDAction) :=
    { carrier := {y | y.left = Multiplicative.ofAdd (exDDelta y.right)}
      one_mem' := rfl
      mul_mem' := fun {y z} hy hz ↦ by
        change y.left * exDAction y.right z.left =
          Multiplicative.ofAdd (exDDelta (y.right * z.right))
        rw [hy, hz, exDDelta_cocycle]; rfl
      inv_mem' := fun {y} hy ↦ by
        change exDAction y.right⁻¹ y.left⁻¹ = Multiplicative.ofAdd (exDDelta y.right⁻¹)
        rw [hy]; exact congrArg Multiplicative.ofAdd (exDDelta_inv_eq y.right) }
  have hle : exDD ≤ S := (Subgroup.closure_le (K := S)).mpr (by
    rintro y (rfl | rfl | rfl) <;> rfl)
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  let d₁ : SemidirectProduct _ _ exDAction := ⟨Multiplicative.ofAdd (3, 1, 0, 0), exDE⟩
  let d₂ : SemidirectProduct _ _ exDAction := ⟨Multiplicative.ofAdd (1, 0, 0, 0), exDF⟩
  let d₃ : SemidirectProduct _ _ exDAction := ⟨Multiplicative.ofAdd (0, 0, 1, 0), exDH⟩
  have hd₁ : d₁ ∈ exDD := Subgroup.subset_closure (Set.mem_insert _ _)
  have hd₂ : d₂ ∈ exDD := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hd₃ : d₃ ∈ exDD := Subgroup.subset_closure
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let p := d₁ ^ x.right.eExp.val * (if x.right.fExp then d₂ else 1) *
    (if x.right.hExp then d₃ else 1)
  have hpD : p ∈ exDD :=
    exDD.mul_mem (exDD.mul_mem (exDD.pow_mem hd₁ _) (by split_ifs; exacts [hd₂, exDD.one_mem]))
      (by split_ifs; exacts [hd₃, exDD.one_mem])
  have hpR : p.right = x.right := by
    have hpow : ∀ n : ℕ, (d₁ ^ n).right = exDE ^ n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, SemidirectProduct.mul_right, ih]
    simpa only [p, SemidirectProduct.mul_right, hpow, apply_ite SemidirectProduct.right,
      SemidirectProduct.one_right] using
      (by decide : ∀ g : ExDC, exDE ^ g.eExp.val * (if g.fExp then exDF else 1) *
        (if g.hExp then exDH else 1) = g) x.right
  exact (SemidirectProduct.ext (hx.trans (by rw [← hpR, ← hle hpD])) hpR.symm : x = p) ▸ hpD

/-- The bijective $1$-cocycle of Example `\ref{ex:D}` (`SmallBrace(32, 24003)`). -/
noncomputable def exDCocycle : BijectiveCocycle ExDB ExDC :=
  BijectiveCocycle.ofTrifactorizationCard exDAction exDD
    (by rw [Nat.card_eq_fintype_card, card_exDC]; decide)
    (Nat.card_congr
      ⟨fun d ↦ d.1.right, fun g ↦ ⟨⟨Multiplicative.ofAdd (exDDelta g), g⟩, mem_exDD_iff.mpr rfl⟩,
       fun ⟨_, hd⟩ ↦ Subtype.ext (SemidirectProduct.ext (mem_exDD_iff.mp hd).symm rfl),
       fun _ ↦ rfl⟩)
    (Subgroup.disjoint_def.mpr fun {x} hxK hxD ↦ by
      have hr : x.right = 1 := by obtain ⟨_, rfl⟩ := hxK; rfl
      exact SemidirectProduct.ext (by rw [mem_exDD_iff.mp hxD, hr]; rfl) hr)
    (Subgroup.disjoint_def.mpr fun {x} hxD hxR ↦ by
      have hl : x.left = 1 := by obtain ⟨_, rfl⟩ := hxR; rfl
      have hdel : exDDelta x.right = (0, 0, 0, 0) :=
        Multiplicative.ofAdd.injective (hl ▸ mem_exDD_iff.mp hxD).symm
      exact SemidirectProduct.ext hl (by
        have h := congrArg exDDeltaInv hdel; rwa [exDDelta_left_inv] at h))

/-- The classical left brace `SmallBrace(32, 24003)` of order $32$. -/
abbrev ExDBrace : Type := CocycleBrace exDCocycle

/-- Evaluation formula for `exDCocycle.toEquiv`. -/
@[simp, grind =] theorem exDCocycle_apply (g : ExDC) : exDCocycle.toEquiv g = exDDelta g :=
  (BijectiveCocycle.ofTrifactorizationCard_mem_D_iff _ _ _ _ _ _ _ _).mp (mem_exDD_iff.mpr rfl)

/-- Inverse evaluation formula for `exDCocycle.toEquiv.symm`. -/
@[simp, grind =] theorem exDCocycle_symm_apply (x : ExDB) :
    exDCocycle.toEquiv.symm x = exDDeltaInv x :=
  exDCocycle.toEquiv.injective (by
    rw [Equiv.apply_symm_apply, exDCocycle_apply, exDDelta_right_inv])

/-- `ExDBrace` has order $32$ (L1358). -/
theorem card_exDBrace : Nat.card ExDBrace = 32 := by
  rw [Nat.card_congr (CocycleBrace.equiv exDCocycle), Nat.card_eq_fintype_card]; decide

/-- Three ground-truth cocycle values correcting misprints in Table `\ref{tab:subid-nonilp}`:
$\delta(e^2) = b + d$ (L1376 misprinted $b + c$), $\delta(e^6 f) = 3a + b + c + d$ (L1394
misprinted key $e^6 h$), and $\delta(e^7 f h) = b + c$ (L1399 misprinted $b + d$). -/
theorem exDCocycle_errata_entries :
    exDCocycle.toEquiv (exDE ^ 2) = (0, 1, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 6 * exDF) = (3, 1, 1, 1) ∧
    exDCocycle.toEquiv (exDE ^ 7 * exDF * exDH) = (0, 1, 1, 0) := by
  simp only [exDCocycle_apply]; exact ⟨by decide, by decide, by decide⟩

/-- Complete verification of all $32$ entries of Table `\ref{tab:subid-nonilp}` (L1366–1402):
the $29$ verbatim entries together with the $3$ corrected entries of `exDCocycle_errata_entries`. -/
theorem exDCocycle_table :
    exDCocycle.toEquiv (1 : ExDC) = (0, 0, 0, 0) ∧ exDCocycle.toEquiv exDH = (0, 0, 1, 0) ∧
    exDCocycle.toEquiv exDF = (1, 0, 0, 0) ∧ exDCocycle.toEquiv (exDF * exDH) = (1, 0, 1, 0) ∧
    exDCocycle.toEquiv exDE = (3, 1, 0, 0) ∧ exDCocycle.toEquiv (exDE * exDH) = (3, 0, 0, 0) ∧
    exDCocycle.toEquiv (exDE * exDF) = (0, 1, 1, 1) ∧
    exDCocycle.toEquiv (exDE * exDF * exDH) = (0, 0, 1, 1) ∧
    exDCocycle.toEquiv (exDE ^ 2) = (0, 1, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 2 * exDH) = (2, 1, 1, 1) ∧
    exDCocycle.toEquiv (exDE ^ 2 * exDF) = (3, 0, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 2 * exDF * exDH) = (1, 0, 1, 1) ∧
    exDCocycle.toEquiv (exDE ^ 3) = (3, 1, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 3 * exDH) = (1, 0, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 3 * exDF) = (0, 1, 0, 0) ∧
    exDCocycle.toEquiv (exDE ^ 3 * exDF * exDH) = (2, 0, 0, 0) ∧
    exDCocycle.toEquiv (exDE ^ 4) = (2, 1, 1, 0) ∧
    exDCocycle.toEquiv (exDE ^ 4 * exDH) = (2, 1, 0, 0) ∧
    exDCocycle.toEquiv (exDE ^ 4 * exDF) = (1, 1, 1, 0) ∧
    exDCocycle.toEquiv (exDE ^ 4 * exDF * exDH) = (1, 1, 0, 0) ∧
    exDCocycle.toEquiv (exDE ^ 5) = (3, 0, 1, 0) ∧
    exDCocycle.toEquiv (exDE ^ 5 * exDH) = (3, 1, 1, 0) ∧
    exDCocycle.toEquiv (exDE ^ 5 * exDF) = (2, 0, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 5 * exDF * exDH) = (2, 1, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 6) = (2, 0, 1, 1) ∧
    exDCocycle.toEquiv (exDE ^ 6 * exDH) = (0, 0, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 6 * exDF) = (3, 1, 1, 1) ∧
    exDCocycle.toEquiv (exDE ^ 6 * exDF * exDH) = (1, 1, 0, 1) ∧
    exDCocycle.toEquiv (exDE ^ 7) = (3, 0, 1, 1) ∧
    exDCocycle.toEquiv (exDE ^ 7 * exDH) = (1, 1, 1, 1) ∧
    exDCocycle.toEquiv (exDE ^ 7 * exDF) = (2, 0, 1, 0) ∧
    exDCocycle.toEquiv (exDE ^ 7 * exDF * exDH) = (0, 1, 1, 0) := by
  simp only [exDCocycle_apply]; repeat (apply And.intro; decide)
  decide

private lemma exDBrace_lambda_toAdd (x y : ExDBrace) :
    (lambdaFun x y).toAdd = exDAct (exDDeltaInv x.toAdd) y.toAdd := by
  rw [CocycleBrace.lambdaFun_toAdd, exDCocycle_symm_apply]; rfl

private lemma exDBrace_star_toAdd (x y : ExDBrace) :
    (star x y).toAdd = exDAct (exDDeltaInv x.toAdd) y.toAdd - y.toAdd := by
  rw [CocycleBrace.star_toAdd, exDCocycle_symm_apply]; rfl

private lemma exDBrace_mul_toAdd (x y : ExDBrace) :
    (x * y).toAdd = x.toAdd + exDAct (exDDeltaInv x.toAdd) y.toAdd := by
  rw [mul_eq_add_lambdaFun, CocycleBrace.toAdd_add, exDBrace_lambda_toAdd]

private lemma exDBrace_nsmul_toAdd (n : ℕ) (x : ExDBrace) : (n • x).toAdd = n • x.toAdd := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, succ_nsmul, CocycleBrace.toAdd_add, ih]

/-! ### 3. Unique Proper Nonzero Ideal $S_{18}$, Derived Series, and Non-Solvability -/

private lemma exDAct_fst_mod (g : ExDC) (x : ExDB) : (exDAct g x).1.val % 2 = x.1.val % 2 := by
  have he : ∀ u : ExDB, (exDActE u).1.val % 2 = u.1.val % 2 := by decide
  have hf : ∀ u : ExDB, (exDActF u).1.val % 2 = u.1.val % 2 := by decide
  have hh : ∀ u : ExDB, (exDActH u).1.val % 2 = u.1.val % 2 := by decide
  have hit : ∀ (n : ℕ) (y : ExDB), (exDActE^[n] y).1.val % 2 = y.1.val % 2 := fun n y ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', he, ih]
  rcases g with ⟨i, j, k⟩; dsimp only [exDAct]; rw [hit]
  cases j <;> cases k <;> simp only [Bool.false_eq_true, ↓reduceIte, hf, hh]

private abbrev exDS₁₈P (x : ExDB) : Bool := x.1.val % 2 == 0

private lemma exDS₁₈P_sub {u v : ExDB} (h : u.1.val % 2 = v.1.val % 2) : (u - v).1.val % 2 = 0 :=
  (by decide : ∀ a b : ZMod 4, a.val % 2 = b.val % 2 → (a - b).val % 2 = 0) u.1 v.1 h

/-- The unique proper nonzero ideal $S_{18} = \langle 2a, b, c, d \rangle_+ =
\{(a,b,c,d) \in B \mid 2 \mid a\}$ of order $16$ (L1435). -/
noncomputable def exDS₁₈ : Ideal ExDBrace where
  carrier := {x : ExDBrace | x.toAdd.1.val % 2 = 0}
  zero_mem' := rfl
  add_mem' := fun {x y} hx hy ↦
    (by decide : ∀ a b : ZMod 4, a.val % 2 = 0 → b.val % 2 = 0 → (a + b).val % 2 = 0)
      x.toAdd.1 y.toAdd.1 hx hy
  neg_mem' := fun {x} hx ↦
    (by decide : ∀ a : ZMod 4, a.val % 2 = 0 → (-a).val % 2 = 0) x.toAdd.1 hx
  mul_mem' := fun {x y} hx hy ↦ by
    change (x * y).toAdd.1.val % 2 = 0; rw [exDBrace_mul_toAdd]
    exact (by decide : ∀ a b : ZMod 4, a.val % 2 = 0 → b.val % 2 = 0 → (a + b).val % 2 = 0)
      _ _ hx ((exDAct_fst_mod _ _).trans hy)
  inv_mem' := fun {x} hx ↦ by
    change x⁻¹.toAdd.1.val % 2 = 0
    rw [inv_eq_lambdaFun_inv_neg, exDBrace_lambda_toAdd, CocycleBrace.toAdd_neg, exDAct_fst_mod]
    exact (by decide : ∀ a : ZMod 4, a.val % 2 = 0 → (-a).val % 2 = 0) x.toAdd.1 hx
  add_normal' := fun n hn g ↦ by
    change (g + n + -g).toAdd.1.val % 2 = 0
    rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]; exact hn
  lambda_mem' := fun a x hx ↦ by
    change (lambdaFun a x).toAdd.1.val % 2 = 0; rw [exDBrace_lambda_toAdd, exDAct_fst_mod]; exact hx
  star_right_mem' := fun u _ a ↦ by
    change (star u a).toAdd.1.val % 2 = 0; rw [exDBrace_star_toAdd]
    exact exDS₁₈P_sub (exDAct_fst_mod _ _)

/-- Membership characterization of `exDS₁₈`: $x \in S_{18} \iff x_a \equiv 0 \pmod 2$. -/
@[simp, grind =] theorem mem_exDS₁₈_iff {x : ExDBrace} : x ∈ exDS₁₈ ↔ x.toAdd.1.val % 2 = 0 :=
  Iff.rfl

/-- Cardinality $|S_{18}| = 16$ (L1435). -/
theorem card_exDS₁₈ : Nat.card exDS₁₈ = 16 := by
  have e : exDS₁₈ ≃ {v : ExDB // exDS₁₈P v = true} :=
    ⟨fun x ↦ ⟨x.1.toAdd, beq_iff_eq.mpr x.2⟩,
     fun v ↦ ⟨CocycleBrace.ofAdd v.1, beq_iff_eq.mp v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma exDS₁₈_add_self {x : ExDBrace} (hx : x ∈ exDS₁₈) : x + x = 0 :=
  CocycleBrace.ext ((by decide : ∀ u : ExDB, exDS₁₈P u = true → u + u = (0, 0, 0, 0))
    x.toAdd (beq_iff_eq.mpr hx))

private lemma exDS₁₈_basis_decomp {x : ExDBrace} (hx : x ∈ exDS₁₈) :
    (x.toAdd.1.val / 2) • (CocycleBrace.ofAdd (2, 0, 0, 0) : ExDBrace) +
      x.toAdd.2.1.val • CocycleBrace.ofAdd (0, 1, 0, 0) +
      x.toAdd.2.2.1.val • CocycleBrace.ofAdd (0, 0, 1, 0) +
      x.toAdd.2.2.2.val • CocycleBrace.ofAdd (0, 0, 0, 1) = x :=
  CocycleBrace.ext (by
    simp only [CocycleBrace.toAdd_add, exDBrace_nsmul_toAdd]
    exact (by decide : ∀ u : ExDB, exDS₁₈P u = true →
      (u.1.val / 2) • ((2, 0, 0, 0) : ExDB) + u.2.1.val • (0, 1, 0, 0) +
      u.2.2.1.val • (0, 0, 1, 0) + u.2.2.2.val • (0, 0, 0, 1) = u) x.toAdd (beq_iff_eq.mpr hx))

private def exDHasMulOrd8 (x : ExDB) : Bool :=
  let g := exDDeltaInv x; g.eExp.val % 2 == 1 && !g.fExp

private lemma exD_span_pows_of_ord8 :
    ∀ y z : ExDB, exDHasMulOrd8 y = true →
      ∃ k₁ k₂ k₃ k₄ : Fin 4,
        let y₂ := exDDelta (exDDeltaInv y * exDDeltaInv y)
        let y₃ := exDDelta (exDDeltaInv y * exDDeltaInv y * exDDeltaInv y)
        let y₄ := exDDelta (exDDeltaInv y * exDDeltaInv y * exDDeltaInv y * exDDeltaInv y)
        k₁.val • y + k₂.val • y₂ + k₃.val • y₃ + k₄.val • y₄ = z := by decide

/-- Every element outside $S_{18}$ generates all of `ExDBrace` as a subbrace; hence every proper
subbrace of `ExDBrace` is contained in $S_{18}$. -/
theorem subbrace_eq_top_of_not_le_exDS₁₈ {S : Subbrace ExDBrace}
    (hS : ¬ S ≤ exDS₁₈.toSubbrace) : S = ⊤ := by
  have hex : ∃ x ∈ S, x.toAdd.1.val % 2 = 1 := by
    by_contra h; push Not at h
    exact hS fun x hx ↦ by have hne := h x hx; change x.toAdd.1.val % 2 = 0; omega
  obtain ⟨x, hxS, hxodd⟩ := hex
  have hneg8 : ∀ u : ExDB, u.1.val % 2 = 1 → exDHasMulOrd8 u = true ∨ exDHasMulOrd8 (-u) = true :=
    by decide
  obtain ⟨y, hyS, hy8⟩ : ∃ y ∈ S, exDHasMulOrd8 y.toAdd = true := by
    rcases hneg8 x.toAdd hxodd with h1 | h2
    · exact ⟨x, hxS, h1⟩
    · exact ⟨-x, S.neg_mem' hxS, h2⟩
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨k₁, k₂, k₃, k₄, hsum⟩ := exD_span_pows_of_ord8 y.toAdd z.toAdd hy8
  have h2 : (y * y).toAdd = exDDelta (exDDeltaInv y.toAdd * exDDeltaInv y.toAdd) := by
    simp only [CocycleBrace.toAdd_mul, exDCocycle_apply, exDCocycle_symm_apply]
  have h3 : (y * y * y).toAdd =
      exDDelta (exDDeltaInv y.toAdd * exDDeltaInv y.toAdd * exDDeltaInv y.toAdd) := by
    simp only [CocycleBrace.toAdd_mul, exDCocycle_apply, exDCocycle_symm_apply, exDDelta_left_inv]
  have h4 : (y * y * y * y).toAdd =
      exDDelta (exDDeltaInv y.toAdd * exDDeltaInv y.toAdd * exDDeltaInv y.toAdd *
        exDDeltaInv y.toAdd) := by
    simp only [CocycleBrace.toAdd_mul, exDCocycle_apply, exDCocycle_symm_apply, exDDelta_left_inv]
  have hz : k₁.val • y + k₂.val • (y * y) + k₃.val • (y * y * y) + k₄.val • (y * y * y * y) = z :=
    CocycleBrace.ext (by
      simp only [CocycleBrace.toAdd_add, exDBrace_nsmul_toAdd, h2, h3, h4]
      exact hsum)
  have hy2 := S.mul_mem' hyS hyS; have hy3 := S.mul_mem' hy2 hyS; have hy4 := S.mul_mem' hy3 hyS
  exact hz ▸ S.add_mem' (S.add_mem' (S.add_mem' (S.toAddSubgroup.nsmul_mem hyS _)
    (S.toAddSubgroup.nsmul_mem hy2 _)) (S.toAddSubgroup.nsmul_mem hy3 _))
    (S.toAddSubgroup.nsmul_mem hy4 _)

/-- $S_{18}$ is the **unique** proper nonzero ideal of `ExDBrace` (L1435). -/
theorem eq_bot_or_exDS₁₈_or_top_of_ideal (I : Ideal ExDBrace) :
    I = ⊥ ∨ I = exDS₁₈ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  by_cases hle : I.toSubbrace ≤ exDS₁₈.toSubbrace
  · right; left
    have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra h; push Not at h
      exact hbot (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (h x hx))
    obtain ⟨x, hxI, hx0⟩ := hne
    have hstar : ∀ u : ExDB, exDS₁₈P u = true → u ≠ (0, 0, 0, 0) →
        u = (2, 0, 0, 0) ∨ exDAct (exDDeltaInv (3, 1, 0, 0)) u - u = (2, 0, 0, 0) ∨
        exDAct (exDDeltaInv (1, 0, 0, 0)) u - u = (2, 0, 0, 0) ∨
        exDAct (exDDeltaInv (0, 0, 1, 0)) u - u = (2, 0, 0, 0) ∨
        exDAct (exDDeltaInv (0, 0, 0, 1)) u - u = (2, 0, 0, 0) := by decide
    have h2a : (CocycleBrace.ofAdd (2, 0, 0, 0) : ExDBrace) ∈ I := by
      have step : ∀ a : ExDB, exDAct (exDDeltaInv a) x.toAdd - x.toAdd = (2, 0, 0, 0) →
          (CocycleBrace.ofAdd (2, 0, 0, 0) : ExDBrace) ∈ I := fun a ha ↦
        (CocycleBrace.ext (by rw [exDBrace_star_toAdd]; exact ha) :
          star (CocycleBrace.ofAdd a : ExDBrace) x = CocycleBrace.ofAdd (2, 0, 0, 0)) ▸
          I.star_mem_left _ hxI
      rcases hstar x.toAdd (beq_iff_eq.mpr (hle hxI)) (fun h ↦ hx0 (CocycleBrace.ext h))
        with h | h | h | h | h
      · exact (CocycleBrace.ext h : x = CocycleBrace.ofAdd (2, 0, 0, 0)) ▸ hxI
      · exact step _ h
      · exact step _ h
      · exact step _ h
      · exact step _ h
    have h2abcd : (CocycleBrace.ofAdd (2, 1, 1, 1) : ExDBrace) ∈ I :=
      (CocycleBrace.ext (by rw [exDBrace_star_toAdd]; decide) :
        star (CocycleBrace.ofAdd (2, 0, 0, 0) : ExDBrace) (CocycleBrace.ofAdd (1, 0, 0, 0)) =
          CocycleBrace.ofAdd (2, 1, 1, 1)) ▸ I.star_mem_right h2a _
    have h2abc : (CocycleBrace.ofAdd (2, 1, 1, 0) : ExDBrace) ∈ I :=
      (CocycleBrace.ext (by rw [exDBrace_star_toAdd]; decide) :
        star (CocycleBrace.ofAdd (2, 0, 0, 0) : ExDBrace) (CocycleBrace.ofAdd (0, 1, 0, 0)) =
          CocycleBrace.ofAdd (2, 1, 1, 0)) ▸ I.star_mem_right h2a _
    have hd : (CocycleBrace.ofAdd (0, 0, 0, 1) : ExDBrace) ∈ I :=
      (CocycleBrace.ext (by decide) :
        (CocycleBrace.ofAdd (2, 1, 1, 1) : ExDBrace) + CocycleBrace.ofAdd (2, 1, 1, 0) =
          CocycleBrace.ofAdd (0, 0, 0, 1)) ▸ I.add_mem' h2abcd h2abc
    have hc : (CocycleBrace.ofAdd (0, 0, 1, 0) : ExDBrace) ∈ I :=
      (CocycleBrace.ext (by rw [exDBrace_star_toAdd]; decide) :
        star (CocycleBrace.ofAdd (1, 0, 0, 0) : ExDBrace) (CocycleBrace.ofAdd (0, 0, 0, 1)) =
          CocycleBrace.ofAdd (0, 0, 1, 0)) ▸ I.star_mem_left _ hd
    have hb : (CocycleBrace.ofAdd (0, 1, 0, 0) : ExDBrace) ∈ I :=
      (CocycleBrace.ext (by rw [exDBrace_lambda_toAdd]; decide) :
        lambdaFun (CocycleBrace.ofAdd (3, 1, 0, 0) : ExDBrace) (CocycleBrace.ofAdd (0, 0, 1, 0)) =
          CocycleBrace.ofAdd (0, 1, 0, 0)) ▸ I.lambdaFun_mem _ hc
    refine le_antisymm hle fun y hy ↦ exDS₁₈_basis_decomp hy ▸
      I.add_mem' (I.add_mem' (I.add_mem' (I.toAddSubgroup.nsmul_mem h2a _)
        (I.toAddSubgroup.nsmul_mem hb _)) (I.toAddSubgroup.nsmul_mem hc _))
        (I.toAddSubgroup.nsmul_mem hd _)
  · right; right; exact Ideal.toSubbrace_injective (subbrace_eq_top_of_not_le_exDS₁₈ hle)

/-- $[S_{18}, S_{18}]^B = S_{18}$, so $S_{18}$ is perfect inside `ExDBrace`. -/
theorem idealCommutator_exDS₁₈_self : idealCommutator exDS₁₈ exDS₁₈ = exDS₁₈ := by
  have hle : idealCommutator exDS₁₈ exDS₁₈ ≤ exDS₁₈ := idealCommutator_le_left _ _
  have hmem : (CocycleBrace.ofAdd (2, 0, 0, 0) : ExDBrace) ∈ idealCommutator exDS₁₈ exDS₁₈ :=
    (CocycleBrace.ext (by rw [exDBrace_star_toAdd]; decide) :
      star (CocycleBrace.ofAdd (0, 0, 0, 1) : ExDBrace) (CocycleBrace.ofAdd (0, 0, 1, 0)) =
        CocycleBrace.ofAdd (2, 0, 0, 0)) ▸
      star_mem_idealCommutator_left (by rw [mem_exDS₁₈_iff]; decide)
        (by rw [mem_exDS₁₈_iff]; decide)
  rcases eq_bot_or_exDS₁₈_or_top_of_ideal (idealCommutator exDS₁₈ exDS₁₈) with hbot | h18 | htop
  · exfalso; rw [hbot, Ideal.mem_bot] at hmem
    exact (by decide : ((2, 0, 0, 0) : ExDB) ≠ (0, 0, 0, 0)) (congrArg CocycleBrace.toAdd hmem)
  · exact h18
  · exfalso
    have ha : (CocycleBrace.ofAdd (1, 0, 0, 0) : ExDBrace) ∈ exDS₁₈ := hle (htop ▸ Ideal.mem_top _)
    rw [mem_exDS₁₈_iff] at ha; revert ha; decide

/-- The derived ideal of `ExDBrace` is $\partial(B) = S_{18}$. -/
theorem derivedIdeal_exDBrace : derivedIdeal ExDBrace = exDS₁₈ := by
  rw [derivedIdeal_def]
  have hle : idealCommutator (⊤ : Ideal ExDBrace) ⊤ ≤ exDS₁₈ := by
    rw [idealCommutator_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
    refine ⟨fun x _ y _ ↦ ?_, fun y _ x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · change (star x y).toAdd.1.val % 2 = 0
      rw [exDBrace_star_toAdd]; exact exDS₁₈P_sub (exDAct_fst_mod _ _)
    · change (star y x).toAdd.1.val % 2 = 0
      rw [exDBrace_star_toAdd]; exact exDS₁₈P_sub (exDAct_fst_mod _ _)
    · have h0 : x + y - x - y = 0 := by abel
      rw [h0]; exact exDS₁₈.toAddSubgroup.zero_mem
  exact le_antisymm hle (idealCommutator_exDS₁₈_self ▸ idealCommutator_mono le_top le_top)

/-- For every $n \in \mathbb{N}$, $\partial_{n+1}(B) = S_{18}$. -/
theorem derivedSeries_exDBrace_succ (n : ℕ) :
    derivedSeries (⊤ : Ideal ExDBrace) (n + 1) = exDS₁₈ := by
  induction n with
  | zero =>
    rw [derivedSeries_succ, derivedSeries_zero, ← derivedIdeal_def]
    exact derivedIdeal_exDBrace
  | succ n ih => rw [derivedSeries_succ, ih, idealCommutator_exDS₁₈_self]

/-- `ExDBrace` is **not** solvable (L1446). -/
theorem not_isSolvable_exDBrace : ¬ IsSolvable ExDBrace := fun hsol ↦ by
  obtain ⟨n, hn⟩ := (isSolvable_iff ExDBrace).mp hsol
  have hmem : (CocycleBrace.ofAdd (2, 0, 0, 0) : ExDBrace) ∈ (⊥ : Ideal ExDBrace) := by
    cases n with
    | zero => rw [derivedSeries_zero] at hn; exact hn ▸ Ideal.mem_top _
    | succ n => rw [derivedSeries_exDBrace_succ] at hn; exact hn ▸ (by rw [mem_exDS₁₈_iff]; decide)
  rw [Ideal.mem_bot] at hmem
  exact (by decide : ((2, 0, 0, 0) : ExDB) ≠ (0, 0, 0, 0)) (congrArg CocycleBrace.toAdd hmem)

/-- `ExDBrace` is **not** centrally nilpotent (L1355). -/
theorem not_isCentrallyNilpotent_exDBrace : ¬ IsCentrallyNilpotent ExDBrace := fun _ ↦
  not_isSolvable_exDBrace (isCentrallyNilpotent_isSolvable_and_derivedLength_le (A := ExDBrace)).1

/-! ### 4. Complete Classification of All $18$ Nontrivial Proper Subbraces and Left Ideals -/

private noncomputable def mkExDSubbrace (P : ExDB → Bool)
    (h : P (0, 0, 0, 0) = true ∧
      (∀ x y, P x = true → P y = true → P (x + y) = true) ∧
      (∀ x, P x = true → P (-x) = true) ∧
      (∀ x y, P x = true → P y = true → P (x + exDAct (exDDeltaInv x) y) = true) ∧
      (∀ x, P x = true → P (exDAct (exDDeltaInv x)⁻¹ (-x)) = true)) : Subbrace ExDBrace where
  carrier := {x : ExDBrace | P x.toAdd = true}
  zero_mem' := h.1
  add_mem' := fun hx hy ↦ h.2.1 _ _ hx hy
  neg_mem' := fun hx ↦ h.2.2.1 _ hx
  mul_mem' := fun {x y} hx hy ↦ by
    change P (x * y).toAdd = true; rw [exDBrace_mul_toAdd]; exact h.2.2.2.1 _ _ hx hy
  inv_mem' := fun {x} hx ↦ by
    change P x⁻¹.toAdd = true
    rw [inv_eq_lambdaFun_inv_neg, exDBrace_lambda_toAdd, CocycleBrace.toAdd_neg]
    have hinv : exDDeltaInv x⁻¹.toAdd = (exDDeltaInv x.toAdd)⁻¹ := by
      have hm : (x⁻¹).toAdd = exDDelta (exDDeltaInv x.toAdd)⁻¹ := by
        simp only [CocycleBrace.toAdd_inv, exDCocycle_apply, exDCocycle_symm_apply]
      rw [hm, exDDelta_left_inv]
    rw [hinv]; exact h.2.2.2.2 _ hx

private abbrev pS₁ (x : ExDB) : Bool := x == (0, 0, 0, 0) || x == (2, 1, 0, 1)
private abbrev pS₂ (x : ExDB) : Bool := x == (0, 0, 0, 0) || x == (0, 0, 1, 0)
private abbrev pS₃ (x : ExDB) : Bool := x == (0, 0, 0, 0) || x == (0, 1, 1, 0)
private abbrev pS₄ (x : ExDB) : Bool := x == (0, 0, 0, 0) || x == (0, 0, 1, 1)
private abbrev pS₅ (x : ExDB) : Bool := x == (0, 0, 0, 0) || x == (2, 0, 0, 0)
private abbrev pS₆ (x : ExDB) : Bool := x == (0, 0, 0, 0) || x == (2, 1, 0, 0)
private abbrev pS₇ (x : ExDB) : Bool := x == (0, 0, 0, 0) || x == (2, 1, 1, 0)
private abbrev pS₈ (x : ExDB) : Bool :=
  x == (0, 0, 0, 0) || x == (2, 0, 0, 0) || x == (0, 1, 1, 0) || x == (2, 1, 1, 0)
private abbrev pS₉ (x : ExDB) : Bool :=
  x == (0, 0, 0, 0) || x == (2, 1, 0, 0) || x == (0, 0, 1, 0) || x == (2, 1, 1, 0)
private abbrev pS₁₀ (x : ExDB) : Bool :=
  x == (0, 0, 0, 0) || x == (0, 1, 0, 0) || x == (2, 0, 1, 0) || x == (2, 1, 1, 0)
private abbrev pS₁₁ (x : ExDB) : Bool :=
  x == (0, 0, 0, 0) || x == (0, 0, 1, 1) || x == (2, 1, 0, 1) || x == (2, 1, 1, 0)
private abbrev pS₁₂ (x : ExDB) : Bool :=
  x == (0, 0, 0, 0) || x == (2, 0, 0, 1) || x == (0, 1, 1, 1) || x == (2, 1, 1, 0)
private abbrev pS₁₃ (x : ExDB) : Bool :=
  x == (0, 0, 0, 0) || x == (0, 0, 0, 1) || x == (2, 1, 1, 0) || x == (2, 1, 1, 1)
private abbrev pS₁₄ (x : ExDB) : Bool :=
  x == (0, 0, 0, 0) || x == (2, 1, 1, 0) || x == (0, 1, 0, 1) || x == (2, 0, 1, 1)
private abbrev pS₁₅ (x : ExDB) : Bool := x.1.val % 2 == 0 && x.2.2.2 == 0
private abbrev pS₁₆ (x : ExDB) : Bool := x.1.val % 2 == 0 && x.2.1 + x.2.2.1 + x.2.2.2 == 0
private abbrev pS₁₇ (x : ExDB) : Bool := x.1.val % 2 == 0 && x.2.1 + x.2.2.1 == 0

/-- Order-$2$ subbrace $S_1 = \langle 2a + b + d \rangle_+$ (L1413). -/
noncomputable def exDS₁ : Subbrace ExDBrace := mkExDSubbrace pS₁ (by decide)
/-- Order-$2$ subbrace $S_2 = \langle c \rangle_+$ (L1413). -/
noncomputable def exDS₂ : Subbrace ExDBrace := mkExDSubbrace pS₂ (by decide)
/-- Order-$2$ subbrace $S_3 = \langle b + c \rangle_+$ (L1413). -/
noncomputable def exDS₃ : Subbrace ExDBrace := mkExDSubbrace pS₃ (by decide)
/-- Order-$2$ subbrace $S_4 = \langle c + d \rangle_+$ (L1414). -/
noncomputable def exDS₄ : Subbrace ExDBrace := mkExDSubbrace pS₄ (by decide)
/-- Order-$2$ subbrace $S_5 = \langle 2a \rangle_+$ (unique left ideal of order $2$, L1414). -/
noncomputable def exDS₅ : Subbrace ExDBrace := mkExDSubbrace pS₅ (by decide)
/-- Order-$2$ subbrace $S_6 = \langle 2a + b \rangle_+$ (L1414). -/
noncomputable def exDS₆ : Subbrace ExDBrace := mkExDSubbrace pS₆ (by decide)
/-- Order-$2$ subbrace $S_7 = \langle 2a + b + c \rangle_+$ (L1415). -/
noncomputable def exDS₇ : Subbrace ExDBrace := mkExDSubbrace pS₇ (by decide)
/-- Order-$4$ subbrace $S_8 = \langle 2a, b + c \rangle_+$ (unique left ideal of order $4$). -/
noncomputable def exDS₈ : Subbrace ExDBrace := mkExDSubbrace pS₈ (by decide)
/-- Order-$4$ subbrace $S_9 = \langle 2a + b, c \rangle_+$ (L1422). -/
noncomputable def exDS₉ : Subbrace ExDBrace := mkExDSubbrace pS₉ (by decide)
/-- Order-$4$ subbrace $S_{10} = \langle b, 2a + c \rangle_+$ (L1423). -/
noncomputable def exDS₁₀ : Subbrace ExDBrace := mkExDSubbrace pS₁₀ (by decide)
/-- Order-$4$ subbrace $S_{11} = \langle c + d, 2a + b + d \rangle_+$ (L1423). -/
noncomputable def exDS₁₁ : Subbrace ExDBrace := mkExDSubbrace pS₁₁ (by decide)
/-- Order-$4$ subbrace $S_{12} = \langle 2a + d, b + c + d \rangle_+$ (L1424). -/
noncomputable def exDS₁₂ : Subbrace ExDBrace := mkExDSubbrace pS₁₂ (by decide)
/-- Order-$4$ subbrace $S_{13} = \langle d, 2a + b + c \rangle_+$ (L1424). -/
noncomputable def exDS₁₃ : Subbrace ExDBrace := mkExDSubbrace pS₁₃ (by decide)
/-- Order-$4$ subbrace $S_{14} = \langle 2a + b + c, b + d \rangle_+$ (L1425). -/
noncomputable def exDS₁₄ : Subbrace ExDBrace := mkExDSubbrace pS₁₄ (by decide)
/-- Order-$8$ subbrace $S_{15} = \langle 2a, b, c \rangle_+$ (unique left ideal of order $8$). -/
noncomputable def exDS₁₅ : Subbrace ExDBrace := mkExDSubbrace pS₁₅ (by decide)
/-- Order-$8$ subbrace $S_{16} = \langle 2a, b + c, b + d \rangle_+$ (L1432). -/
noncomputable def exDS₁₆ : Subbrace ExDBrace := mkExDSubbrace pS₁₆ (by decide)
/-- Order-$8$ subbrace $S_{17} = \langle 2a, b + c, d \rangle_+$ (L1433). -/
noncomputable def exDS₁₇ : Subbrace ExDBrace := mkExDSubbrace pS₁₇ (by decide)

private lemma card_mkExDSubbrace {P : ExDB → Bool} {h} {n : ℕ}
    (hc : Fintype.card {v : ExDB // P v = true} = n) : Nat.card (mkExDSubbrace P h) = n := by
  have e : mkExDSubbrace P h ≃ {v : ExDB // P v = true} :=
    ⟨fun x ↦ ⟨x.1.toAdd, x.2⟩, fun v ↦ ⟨CocycleBrace.ofAdd v.1, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, hc]

/-- All seven subbraces $S_1, \dots, S_7$ have order $2$ (L1411–1416). -/
theorem card_exDS_order_two :
    Nat.card exDS₁ = 2 ∧ Nat.card exDS₂ = 2 ∧ Nat.card exDS₃ = 2 ∧ Nat.card exDS₄ = 2 ∧
    Nat.card exDS₅ = 2 ∧ Nat.card exDS₆ = 2 ∧ Nat.card exDS₇ = 2 :=
  ⟨card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide),
   card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide),
   card_mkExDSubbrace (by decide)⟩

/-- All seven subbraces $S_8, \dots, S_{14}$ have order $4$ (L1417–1426). -/
theorem card_exDS_order_four :
    Nat.card exDS₈ = 4 ∧ Nat.card exDS₉ = 4 ∧ Nat.card exDS₁₀ = 4 ∧ Nat.card exDS₁₁ = 4 ∧
    Nat.card exDS₁₂ = 4 ∧ Nat.card exDS₁₃ = 4 ∧ Nat.card exDS₁₄ = 4 :=
  ⟨card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide),
   card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide),
   card_mkExDSubbrace (by decide)⟩

/-- All three subbraces $S_{15}, S_{16}, S_{17}$ have order $8$ (L1427–1434). -/
theorem card_exDS_order_eight :
    Nat.card exDS₁₅ = 8 ∧ Nat.card exDS₁₆ = 8 ∧ Nat.card exDS₁₇ = 8 :=
  ⟨card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide), card_mkExDSubbrace (by decide)⟩

private lemma exD_mulSubgroup_1gen {P : ExDB → Bool} {h} (g₁ : ExDC)
    (hH : P (exDDelta 1) = true ∧ P (exDDelta g₁) = true ∧
      (∀ a b : ExDC, P (exDDelta a) = true → P (exDDelta b) = true → P (exDDelta (a * b)) = true) ∧
      (∀ a : ExDC, P (exDDelta a) = true → P (exDDelta a⁻¹) = true) ∧
      (∀ g : ExDC, P (exDDelta g) = true → g = 1 ∨ g = g₁ ∨ g = g₁ ^ 2 ∨ g = g₁ ^ 3)) :
    ∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ mkExDSubbrace P h ↔
      g ∈ Subgroup.closure ({g₁} : Set ExDC) := fun g ↦ by
  let H : Subgroup ExDC :=
    { carrier := {a | P (exDDelta a) = true}
      one_mem' := hH.1
      mul_mem' := fun ha hb ↦ hH.2.2.1 _ _ ha hb
      inv_mem' := fun ha ↦ hH.2.2.2.1 _ ha }
  have h1 : g₁ ∈ Subgroup.closure ({g₁} : Set ExDC) := Subgroup.subset_closure rfl
  have heq : Subgroup.closure ({g₁} : Set ExDC) = H :=
    le_antisymm ((Subgroup.closure_le (K := H)).mpr (by rintro _ rfl; exact hH.2.1)) fun x hx ↦ by
      rcases hH.2.2.2.2 x hx with rfl | rfl | rfl | rfl
      exacts [one_mem _, h1, pow_mem h1 2, pow_mem h1 3]
  rw [heq]; rfl

private lemma exD_mulSubgroup_2gen {P : ExDB → Bool} {h} (g₁ g₂ : ExDC)
    (hH : P (exDDelta 1) = true ∧ P (exDDelta g₁) = true ∧ P (exDDelta g₂) = true ∧
      (∀ a b : ExDC, P (exDDelta a) = true → P (exDDelta b) = true → P (exDDelta (a * b)) = true) ∧
      (∀ a : ExDC, P (exDDelta a) = true → P (exDDelta a⁻¹) = true) ∧
      (∀ g : ExDC, P (exDDelta g) = true → g = 1 ∨ g = g₁ ∨ g = g₂ ∨ g = g₂ ^ 2 ∨ g = g₂ ^ 3 ∨
        g = g₁ * g₂ ∨ g = g₁ * g₂ ^ 2 ∨ g = g₁ * g₂ ^ 3)) :
    ∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ mkExDSubbrace P h ↔
      g ∈ Subgroup.closure ({g₁, g₂} : Set ExDC) := fun g ↦ by
  let H : Subgroup ExDC :=
    { carrier := {a | P (exDDelta a) = true}
      one_mem' := hH.1
      mul_mem' := fun ha hb ↦ hH.2.2.2.1 _ _ ha hb
      inv_mem' := fun ha ↦ hH.2.2.2.2.1 _ ha }
  have h1 : g₁ ∈ Subgroup.closure ({g₁, g₂} : Set ExDC) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have h2 : g₂ ∈ Subgroup.closure ({g₁, g₂} : Set ExDC) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have heq : Subgroup.closure ({g₁, g₂} : Set ExDC) = H :=
    le_antisymm ((Subgroup.closure_le (K := H)).mpr (by
      rintro _ (rfl | rfl); exacts [hH.2.1, hH.2.2.1])) fun x hx ↦ by
        rcases hH.2.2.2.2.2 x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [one_mem _, h1, h2, pow_mem h2 2, pow_mem h2 3, mul_mem h1 h2,
          mul_mem h1 (pow_mem h2 2), mul_mem h1 (pow_mem h2 3)]
  rw [heq]; rfl

/-- Verification of the multiplicative subgroup descriptions $\delta^{-1}(S_k) \le C$ in L1422–1434
for $S_8, \dots, S_{17}$. -/
theorem exDS_mulSubgroup_generators :
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₈ ↔
      g ∈ Subgroup.closure {exDE ^ 3 * exDF * exDH, exDE ^ 7 * exDF * exDH}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₉ ↔
      g ∈ Subgroup.closure {exDE ^ 4, exDH}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₁₀ ↔
      g ∈ Subgroup.closure {exDE ^ 3 * exDF}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₁₁ ↔
      g ∈ Subgroup.closure {exDE * exDF * exDH, exDE ^ 5 * exDF * exDH}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₁₂ ↔
      g ∈ Subgroup.closure {exDE ^ 5 * exDF}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₁₃ ↔
      g ∈ Subgroup.closure {exDE ^ 6 * exDH}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₁₄ ↔
      g ∈ Subgroup.closure {exDE ^ 2}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₁₅ ↔
      g ∈ Subgroup.closure {exDE ^ 3 * exDF * exDH, exDE ^ 3 * exDF}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₁₆ ↔
      g ∈ Subgroup.closure {exDE ^ 3 * exDF * exDH, exDE ^ 2}) ∧
    (∀ g : ExDC, CocycleBrace.ofAdd (exDDelta g) ∈ exDS₁₇ ↔
      g ∈ Subgroup.closure {exDE ^ 3 * exDF * exDH, exDE ^ 6 * exDH}) :=
  ⟨exD_mulSubgroup_2gen _ _ (by decide), exD_mulSubgroup_2gen _ _ (by decide),
   exD_mulSubgroup_1gen _ (by decide), exD_mulSubgroup_2gen _ _ (by decide),
   exD_mulSubgroup_1gen _ (by decide), exD_mulSubgroup_1gen _ (by decide),
   exD_mulSubgroup_1gen _ (by decide), exD_mulSubgroup_2gen _ _ (by decide),
   exD_mulSubgroup_2gen _ _ (by decide), exD_mulSubgroup_2gen _ _ (by decide)⟩

private def exDMulB (u v : ExDB) : ExDB := u + exDAct (exDDeltaInv u) v

private def exDIn4 (a b u : ExDB) : Bool :=
  u == (0, 0, 0, 0) || u == a || u == b || u == a + b

private def exDDot (w : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) (u : ExDB) : ZMod 2 :=
  (u.1.val / 2 : ℕ) • w.1 + u.2.1.val • w.2.1 + u.2.2.1.val • w.2.2.1 + u.2.2.2.val • w.2.2.2

private def exDAll (P : ExDB → Bool) : Bool :=
  (List.finRange 4).all fun a ↦ (List.finRange 2).all fun b ↦
    (List.finRange 2).all fun c ↦ (List.finRange 2).all fun d ↦ P (a, b, c, d)

private lemma exDAll_eq_true {P : ExDB → Bool} : exDAll P = true ↔ ∀ x : ExDB, P x = true := by
  simp only [exDAll, List.all_eq_true, List.mem_finRange, true_implies]
  exact ⟨fun h ⟨a, b, c, d⟩ ↦ h a b c d, fun h a b c d ↦ h (a, b, c, d)⟩

private lemma exD_dec_card2 : ∀ u : ExDB,
    (exDS₁₈P u && (u != (0, 0, 0, 0)) && (exDMulB u u == (0, 0, 0, 0) || exDMulB u u == u)) =
      true →
    (u == (2, 1, 0, 1) || u == (0, 0, 1, 0) || u == (0, 1, 1, 0) || u == (0, 0, 1, 1) ||
      u == (2, 0, 0, 0) || u == (2, 1, 0, 0) || u == (2, 1, 1, 0)) = true := by decide

private lemma exD_dec_card4 : ∀ a b : ExDB,
    (exDS₁₈P a && exDS₁₈P b && (a != (0, 0, 0, 0)) && (b != (0, 0, 0, 0)) && (b != a) &&
      exDAll (fun u ↦ exDAll (fun v ↦
        !(exDIn4 a b u && exDIn4 a b v) || exDIn4 a b (exDMulB u v)))) = true →
    (exDAll (fun z ↦ exDIn4 a b z == pS₈ z) || exDAll (fun z ↦ exDIn4 a b z == pS₉ z) ||
     exDAll (fun z ↦ exDIn4 a b z == pS₁₀ z) || exDAll (fun z ↦ exDIn4 a b z == pS₁₁ z) ||
     exDAll (fun z ↦ exDIn4 a b z == pS₁₂ z) || exDAll (fun z ↦ exDIn4 a b z == pS₁₃ z) ||
     exDAll (fun z ↦ exDIn4 a b z == pS₁₄ z)) = true := by decide

private lemma exD_dec_card8 : ∀ w : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
    ((w != (0, 0, 0, 0)) && exDAll (fun u ↦ exDAll (fun v ↦
        !(exDS₁₈P u && (exDDot w u == 0) && exDS₁₈P v && (exDDot w v == 0)) ||
          (exDDot w (exDMulB u v) == 0)))) = true →
    (w == (0, 0, 0, 1) || w == (0, 1, 1, 1) || w == (0, 1, 1, 0)) = true := by decide

private lemma exD_dec_card8_iff :
    (∀ u : ExDB, (exDS₁₈P u = true ∧ exDDot (0, 0, 0, 1) u = 0) ↔ pS₁₅ u = true) ∧
    (∀ u : ExDB, (exDS₁₈P u = true ∧ exDDot (0, 1, 1, 1) u = 0) ↔ pS₁₆ u = true) ∧
    (∀ u : ExDB, (exDS₁₈P u = true ∧ exDDot (0, 1, 1, 0) u = 0) ↔ pS₁₇ u = true) :=
  ⟨by decide, by decide, by decide⟩

private lemma exDBrace_subbrace_card_two {S : Subbrace ExDBrace}
    (hle : S ≤ exDS₁₈.toSubbrace) (hcard : Nat.card S = 2) :
    S = exDS₁ ∨ S = exDS₂ ∨ S = exDS₃ ∨ S = exDS₄ ∨ S = exDS₅ ∨ S = exDS₆ ∨ S = exDS₇ := by
  classical
  have hne : ∃ x ∈ S, x ≠ 0 := by
    by_contra h; push Not at h
    have h1 : Nat.card S = 1 := Nat.card_eq_one_iff_exists.mpr
      ⟨⟨0, S.zero_mem'⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (h x hx)⟩
    omega
  obtain ⟨x, hxS, hx0⟩ := hne
  let F : Finset ExDBrace := {0, x}
  have hEq : F = (S : Set ExDBrace).toFinset :=
    Finset.eq_of_subset_of_card_le (fun y hy ↦ Set.mem_toFinset.mpr (by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl; exacts [S.zero_mem', hxS]))
      (by rw [Finset.card_pair hx0.symm, Set.toFinset_card, ← Nat.card_eq_fintype_card];
          exact hcard.le)
  have hmem : ∀ y : ExDBrace, y ∈ S ↔ y = 0 ∨ y = x := fun y ↦ by
    change y ∈ (S : Set ExDBrace) ↔ _; rw [← Set.mem_toFinset, ← hEq]; simp [F]
  have hmul : exDMulB x.toAdd x.toAdd = (0, 0, 0, 0) ∨ exDMulB x.toAdd x.toAdd = x.toAdd := by
    have hm : (x * x).toAdd = exDMulB x.toAdd x.toAdd := exDBrace_mul_toAdd x x
    rw [← hm]
    exact ((hmem (x * x)).mp (S.mul_mem' hxS hxS)).imp
      (congrArg CocycleBrace.toAdd) (congrArg CocycleBrace.toAdd)
  have hres := exD_dec_card2 x.toAdd (by
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hle hxS, fun h ↦ hx0 (CocycleBrace.ext h)⟩, hmul⟩)
  simp only [Bool.or_eq_true, beq_iff_eq] at hres
  have mkEq : ∀ (P : ExDB → Bool) (h) (g : ExDB), x.toAdd = g →
      (∀ u : ExDB, P u = true ↔ u = (0, 0, 0, 0) ∨ u = g) → S = mkExDSubbrace P h :=
    fun P h g hg hP ↦ by
      ext y; rw [hmem, show y ∈ mkExDSubbrace P h ↔ P y.toAdd = true from Iff.rfl, hP, ← hg]
      exact ⟨fun hy ↦ hy.imp (congrArg CocycleBrace.toAdd) (congrArg CocycleBrace.toAdd),
        fun hy ↦ hy.imp CocycleBrace.ext CocycleBrace.ext⟩
  rcases hres with (((((h | h) | h) | h) | h) | h) | h
  · exact Or.inl (mkEq pS₁ _ _ h (by decide))
  · exact Or.inr (Or.inl (mkEq pS₂ _ _ h (by decide)))
  · exact Or.inr (Or.inr (Or.inl (mkEq pS₃ _ _ h (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mkEq pS₄ _ _ h (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkEq pS₅ _ _ h (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkEq pS₆ _ _ h (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mkEq pS₇ _ _ h (by decide)))))))

private lemma exDBrace_subbrace_card_four {S : Subbrace ExDBrace}
    (hle : S ≤ exDS₁₈.toSubbrace) (hcard : Nat.card S = 4) :
    S = exDS₈ ∨ S = exDS₉ ∨ S = exDS₁₀ ∨ S = exDS₁₁ ∨ S = exDS₁₂ ∨ S = exDS₁₃ ∨ S = exDS₁₄ := by
  classical
  have hScard : (S : Set ExDBrace).toFinset.card = 4 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hcard
  have h1 : ∃ x ∈ S, x ≠ 0 := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show (S : Set ExDBrace).toFinset ⊆ {0} from
      fun y hy ↦ Finset.mem_singleton.mpr (h y (Set.mem_toFinset.mp hy)))
    simp [hScard] at this
  obtain ⟨x, hxS, hx0⟩ := h1
  have h2 : ∃ y ∈ S, y ≠ 0 ∧ y ≠ x := by
    by_contra h; push Not at h
    have hsub : (S : Set ExDBrace).toFinset ⊆ {0, x} := fun y hy ↦ by
      by_cases hy0 : y = 0
      · simp [hy0]
      · simp [h y (Set.mem_toFinset.mp hy) hy0]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  obtain ⟨y, hyS, hy0, hyx⟩ := h2
  have hxy0 : x + y ≠ 0 := fun h ↦ hyx (by
    calc y = (x + x) + y := by rw [exDS₁₈_add_self (hle hxS), zero_add]
      _ = x + (x + y) := add_assoc x x y
      _ = x := by rw [h, add_zero])
  have hxyx : x + y ≠ x := fun h ↦ hy0 (add_left_cancel (h.trans (add_zero x).symm))
  have hxyy : x + y ≠ y := fun h ↦ hx0 (add_right_cancel (h.trans (zero_add y).symm))
  let F : Finset ExDBrace := {0, x, y, x + y}
  have hFcard : F.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxyy.symm]
    · simp [hyx.symm, hxyx.symm]
    · simp [hx0.symm, hy0.symm, hxy0.symm]
  have hEq : F = (S : Set ExDBrace).toFinset :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ Set.mem_toFinset.mpr (by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl; exacts [S.zero_mem', hxS, hyS, S.add_mem' hxS hyS]))
      (by rw [hFcard, hScard])
  have hmem : ∀ z : ExDBrace, z ∈ S ↔ exDIn4 x.toAdd y.toAdd z.toAdd = true := fun z ↦ by
    change z ∈ (S : Set ExDBrace) ↔ _
    rw [← Set.mem_toFinset, ← hEq]
    simp only [F, Finset.mem_insert, Finset.mem_singleton, exDIn4, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    · rintro (((h | h) | h) | h)
      · exact Or.inl (CocycleBrace.ext h)
      · exact Or.inr (Or.inl (CocycleBrace.ext h))
      · exact Or.inr (Or.inr (Or.inl (CocycleBrace.ext h)))
      · exact Or.inr (Or.inr (Or.inr (CocycleBrace.ext h)))
  have hres := exD_dec_card4 x.toAdd y.toAdd (by
    simp only [Bool.and_eq_true, bne_iff_ne, exDAll_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff]
    refine ⟨⟨⟨⟨⟨beq_iff_eq.mpr (hle hxS), beq_iff_eq.mpr (hle hyS)⟩,
      fun h ↦ hx0 (CocycleBrace.ext h)⟩, fun h ↦ hy0 (CocycleBrace.ext h)⟩,
      fun h ↦ hyx (CocycleBrace.ext h)⟩, fun u v ↦ ?_⟩
    by_cases hu : exDIn4 x.toAdd y.toAdd u = true
    · by_cases hv : exDIn4 x.toAdd y.toAdd v = true
      · right
        have hmul := (hmem _).mp (S.mul_mem' ((hmem (CocycleBrace.ofAdd u)).mpr hu)
          ((hmem (CocycleBrace.ofAdd v)).mpr hv))
        rwa [exDBrace_mul_toAdd] at hmul
      · left; right; exact Bool.eq_false_iff.mpr hv
    · left; left; exact Bool.eq_false_iff.mpr hu)
  simp only [Bool.or_eq_true, exDAll_eq_true, beq_iff_eq] at hres
  have mkEq : ∀ (P : ExDB → Bool) (h),
      (∀ z : ExDB, exDIn4 x.toAdd y.toAdd z = P z) → S = mkExDSubbrace P h := fun P h hP ↦ by
    ext z; rw [hmem, show z ∈ mkExDSubbrace P h ↔ P z.toAdd = true from Iff.rfl, hP z.toAdd]
  rcases hres with (((((h | h) | h) | h) | h) | h) | h
  · exact Or.inl (mkEq pS₈ _ h)
  · exact Or.inr (Or.inl (mkEq pS₉ _ h))
  · exact Or.inr (Or.inr (Or.inl (mkEq pS₁₀ _ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mkEq pS₁₁ _ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkEq pS₁₂ _ h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkEq pS₁₃ _ h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mkEq pS₁₄ _ h))))))

private lemma exDBrace_subbrace_card_eight {S : Subbrace ExDBrace}
    (hle : S ≤ exDS₁₈.toSubbrace) (hcard : Nat.card S = 8) :
    S = exDS₁₅ ∨ S = exDS₁₆ ∨ S = exDS₁₇ := by
  classical
  let f : ExDBrace → ZMod 2 := fun x ↦ if x ∈ S then 0 else 1
  have hadd_f : ∀ x y : ExDBrace, x ∈ exDS₁₈ → y ∈ exDS₁₈ → f (x + y) = f x + f y := by
    intro x y hx hy
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · have hxy : x + y ∈ S := S.add_mem' hxS hyS
      simp only [f, hxS, hyS, hxy, ↓reduceIte, add_zero]
    · have hxy : x + y ∉ S := fun h ↦ hyS ((by rw [← add_assoc, exDS₁₈_add_self hx, zero_add] :
        x + (x + y) = y) ▸ S.add_mem' hxS h)
      simp only [f, hxS, hyS, hxy, ↓reduceIte, zero_add]
    · have hxy : x + y ∉ S := fun h ↦ hxS ((by rw [add_assoc, exDS₁₈_add_self hy, add_zero] :
        (x + y) + y = x) ▸ S.add_mem' h hyS)
      simp only [f, hxS, hyS, hxy, ↓reduceIte, add_zero]
    · have hxy : x + y ∈ S := by
        let T := (S : Set ExDBrace).toFinset
        let Ty := T.image (fun s ↦ y + s)
        have hdisj : Disjoint T Ty := Finset.disjoint_left.mpr fun z hzT hzTy ↦ by
          obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp hzTy
          have hsS := Set.mem_toFinset.mp hsT
          exact hyS ((by rw [add_assoc, exDS₁₈_add_self (hle hsS), add_zero] : (y + s) + s = y) ▸
            S.add_mem' (Set.mem_toFinset.mp hzT) hsS)
        have hTcard : T.card = 8 := by
          rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hcard
        have h18card : (exDS₁₈ : Set ExDBrace).toFinset.card = 16 := by
          rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact card_exDS₁₈
        have hEq : T ∪ Ty = (exDS₁₈ : Set ExDBrace).toFinset :=
          Finset.eq_of_subset_of_card_le (fun z hz ↦ Set.mem_toFinset.mpr (by
            rcases Finset.mem_union.mp hz with h | h
            · exact hle (Set.mem_toFinset.mp h)
            · obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp h
              exact exDS₁₈.add_mem' hy (hle (Set.mem_toFinset.mp hsT))))
            (by rw [Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ (add_right_injective y), hTcard, h18card])
        rcases Finset.mem_union.mp (hEq.symm ▸ Set.mem_toFinset.mpr hx) with hxT | hxTy
        · exact absurd (Set.mem_toFinset.mp hxT) hxS
        · obtain ⟨s, hsT, hys⟩ := Finset.mem_image.mp hxTy
          exact (by rw [← hys, add_comm y s, add_assoc, exDS₁₈_add_self hy, add_zero] :
            x + y = s) ▸ Set.mem_toFinset.mp hsT
      simp only [f, hxS, hyS, hxy, ↓reduceIte]; rfl
  let w : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
    (f (CocycleBrace.ofAdd (2, 0, 0, 0)), f (CocycleBrace.ofAdd (0, 1, 0, 0)),
     f (CocycleBrace.ofAdd (0, 0, 1, 0)), f (CocycleBrace.ofAdd (0, 0, 0, 1)))
  have hf_eq : ∀ x : ExDBrace, x ∈ exDS₁₈ → f x = exDDot w x.toAdd := fun x hx ↦ by
    have hns : ∀ (n : ℕ) (u : ExDBrace), u ∈ exDS₁₈ → f (n • u) = n • f u := fun n u hu ↦ by
      induction n with
      | zero => simp [f]
      | succ n ih =>
        rw [succ_nsmul, hadd_f _ _ (exDS₁₈.toAddSubgroup.nsmul_mem hu _) hu, ih, succ_nsmul]
    have h2a : (CocycleBrace.ofAdd (2, 0, 0, 0) : ExDBrace) ∈ exDS₁₈ := by
      rw [mem_exDS₁₈_iff]; decide
    have hb : (CocycleBrace.ofAdd (0, 1, 0, 0) : ExDBrace) ∈ exDS₁₈ := by
      rw [mem_exDS₁₈_iff]; decide
    have hc : (CocycleBrace.ofAdd (0, 0, 1, 0) : ExDBrace) ∈ exDS₁₈ := by
      rw [mem_exDS₁₈_iff]; decide
    have hd : (CocycleBrace.ofAdd (0, 0, 0, 1) : ExDBrace) ∈ exDS₁₈ := by
      rw [mem_exDS₁₈_iff]; decide
    conv_lhs => rw [← exDS₁₈_basis_decomp hx]
    rw [hadd_f _ _ (exDS₁₈.add_mem' (exDS₁₈.add_mem' (exDS₁₈.toAddSubgroup.nsmul_mem h2a _)
          (exDS₁₈.toAddSubgroup.nsmul_mem hb _)) (exDS₁₈.toAddSubgroup.nsmul_mem hc _))
        (exDS₁₈.toAddSubgroup.nsmul_mem hd _),
      hadd_f _ _ (exDS₁₈.add_mem' (exDS₁₈.toAddSubgroup.nsmul_mem h2a _)
        (exDS₁₈.toAddSubgroup.nsmul_mem hb _)) (exDS₁₈.toAddSubgroup.nsmul_mem hc _),
      hadd_f _ _ (exDS₁₈.toAddSubgroup.nsmul_mem h2a _) (exDS₁₈.toAddSubgroup.nsmul_mem hb _),
      hns _ _ h2a, hns _ _ hb, hns _ _ hc, hns _ _ hd]; rfl
  have hmem : ∀ x : ExDBrace, x ∈ S ↔ exDS₁₈P x.toAdd = true ∧ exDDot w x.toAdd = 0 := fun x ↦
    ⟨fun hx ↦ ⟨beq_iff_eq.mpr (hle hx), by rw [← hf_eq x (hle hx)]; simp [f, hx]⟩,
     fun ⟨hx18, hdot⟩ ↦ by
      have hfx : f x = 0 := (hf_eq x (beq_iff_eq.mp hx18)).trans hdot
      by_contra hxS; simp only [f, hxS, ↓reduceIte] at hfx; exact one_ne_zero hfx⟩
  have hw0 : w ≠ (0, 0, 0, 0) := fun h ↦ by
    have hEq : S = exDS₁₈.toSubbrace := by
      ext x; rw [hmem]; have : exDDot w x.toAdd = 0 := by simp [exDDot, h]
      simp [this, Ideal.mem_toSubbrace, mem_exDS₁₈_iff]
    rw [hEq] at hcard; have : Nat.card exDS₁₈.toSubbrace = 16 := card_exDS₁₈; omega
  have hres := exD_dec_card8 w (by
    simp only [Bool.and_eq_true, bne_iff_ne, exDAll_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
    refine ⟨hw0, fun u v ↦ ?_⟩
    by_cases h1 : exDS₁₈P u = true ∧ exDDot w u = 0 ∧ exDS₁₈P v = true ∧ exDDot w v = 0
    · right
      have hmul := ((hmem _).mp (S.mul_mem' ((hmem (CocycleBrace.ofAdd u)).mpr ⟨h1.1, h1.2.1⟩)
        ((hmem (CocycleBrace.ofAdd v)).mpr ⟨h1.2.2.1, h1.2.2.2⟩))).2
      rwa [exDBrace_mul_toAdd] at hmul
    · left; push Not at h1
      by_cases hu18 : exDS₁₈P u = true
      · by_cases hud : exDDot w u = 0
        · by_cases hv18 : exDS₁₈P v = true
          · exact Or.inr (h1 hu18 hud hv18)
          · exact Or.inl (Or.inr (fun h ↦ hv18 (beq_iff_eq.mpr h)))
        · exact Or.inl (Or.inl (Or.inr hud))
      · exact Or.inl (Or.inl (Or.inl (fun h ↦ hu18 (beq_iff_eq.mpr h)))))
  simp only [Bool.or_eq_true, beq_iff_eq] at hres
  rcases hres with (hw | hw) | hw
  · left; ext x; rw [hmem, hw]; exact exD_dec_card8_iff.1 x.toAdd
  · right; left; ext x; rw [hmem, hw]; exact exD_dec_card8_iff.2.1 x.toAdd
  · right; right; ext x; rw [hmem, hw]; exact exD_dec_card8_iff.2.2 x.toAdd

/-- **Complete classification of all $20$ subbraces of `ExDBrace`**: $\bot$, $S_1, \dots, S_{18}$,
and $\top$ (L1411–1435). -/
theorem exDBrace_subbrace_classification (S : Subbrace ExDBrace) :
    S = ⊥ ∨ S = exDS₁ ∨ S = exDS₂ ∨ S = exDS₃ ∨ S = exDS₄ ∨ S = exDS₅ ∨ S = exDS₆ ∨
    S = exDS₇ ∨ S = exDS₈ ∨ S = exDS₉ ∨ S = exDS₁₀ ∨ S = exDS₁₁ ∨ S = exDS₁₂ ∨ S = exDS₁₃ ∨
    S = exDS₁₄ ∨ S = exDS₁₅ ∨ S = exDS₁₆ ∨ S = exDS₁₇ ∨ S = exDS₁₈.toSubbrace ∨ S = ⊤ := by
  by_cases hle : S ≤ exDS₁₈.toSubbrace
  · have hdvd : Nat.card S ∣ 16 := by
      have h1 : Nat.card S.toAddSubgroup ∣ Nat.card exDS₁₈.toAddSubgroup :=
        AddSubgroup.card_dvd_of_le hle
      change Nat.card S ∣ Nat.card exDS₁₈ at h1; rwa [card_exDS₁₈] at h1
    have hcases : Nat.card S = 1 ∨ Nat.card S = 2 ∨ Nat.card S = 4 ∨ Nat.card S = 8 ∨
        Nat.card S = 16 :=
      (by decide : ∀ k : Fin 17, k.val ∣ 16 →
        k.val = 1 ∨ k.val = 2 ∨ k.val = 4 ∨ k.val = 8 ∨ k.val = 16)
        ⟨Nat.card S, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)⟩ hdvd
    rcases hcases with h1 | h2 | h4 | h8 | h16
    · left
      have : Subsingleton S := (Nat.card_eq_one_iff_unique.mp h1).1
      exact eq_bot_iff.mpr fun x hx ↦
        Subbrace.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ ⟨0, S.zero_mem'⟩))
    · rcases exDBrace_subbrace_card_two hle h2 with h | h | h | h | h | h | h <;> tauto
    · rcases exDBrace_subbrace_card_four hle h4 with h | h | h | h | h | h | h <;> tauto
    · rcases exDBrace_subbrace_card_eight hle h8 with h | h | h <;> tauto
    · right; right; right; right; right; right; right; right; right; right; right; right; right;
      right; right; right; right; right; left
      classical
      have hbij : Function.Bijective (Set.inclusion hle) :=
        (Fintype.bijective_iff_injective_and_card (Set.inclusion hle)).mpr
          ⟨Set.inclusion_injective hle, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
            exact h16.trans card_exDS₁₈.symm⟩
      refine le_antisymm hle fun x hx ↦ ?_
      obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
      have hval : y.1 = x := congrArg Subtype.val hy
      exact hval ▸ y.2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (subbrace_eq_top_of_not_le_exDS₁₈ hle)))))))))))))))))))

private lemma isLeftIdeal_mkExDSubbrace {P : ExDB → Bool} {h}
    (hL : ∀ (g : ExDC) (x : ExDB), P x = true → P (exDAct g x) = true) :
    (mkExDSubbrace P h).IsLeftIdeal := fun a x hx ↦ by
  change P (lambdaFun a x).toAdd = true; rw [exDBrace_lambda_toAdd]; exact hL _ _ hx

private lemma not_isLeftIdeal_mkExDSubbrace {P : ExDB → Bool} {h} (g : ExDC) (x : ExDB)
    (hx : P x = true) (hng : P (exDAct g x) = false) : ¬ (mkExDSubbrace P h).IsLeftIdeal :=
  fun hL ↦ by
    have hm := hL (CocycleBrace.ofAdd (exDDelta g)) (CocycleBrace.ofAdd x) hx
    change P (lambdaFun (CocycleBrace.ofAdd (exDDelta g)) (CocycleBrace.ofAdd x)).toAdd = true at hm
    rw [exDBrace_lambda_toAdd] at hm
    change P (exDAct (exDDeltaInv (exDDelta g)) x) = true at hm
    rw [exDDelta_left_inv, hng] at hm; exact Bool.false_ne_true hm

/-- **Complete classification of left ideals of `ExDBrace`**: the unique left ideals of orders
$2, 4, 8, 16$ are $S_5, S_8, S_{15}, S_{18}$ respectively (L1416, L1427, L1435). -/
theorem exDBrace_leftIdeal_classification (S : Subbrace ExDBrace) :
    S.IsLeftIdeal ↔ S = ⊥ ∨ S = exDS₅ ∨ S = exDS₈ ∨ S = exDS₁₅ ∨ S = exDS₁₈.toSubbrace ∨
      S = ⊤ := by
  constructor
  · intro hL
    rcases exDBrace_subbrace_classification S with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (2, 1, 0, 1) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (0, 0, 1, 0) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (0, 1, 1, 0) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (0, 0, 1, 1) (by decide) (by decide))
    · exact Or.inr (Or.inl rfl)
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (2, 1, 0, 0) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (2, 1, 1, 0) (by decide) (by decide))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDF (2, 1, 0, 0) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDF (0, 1, 0, 0) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (0, 0, 1, 1) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (2, 0, 0, 1) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (0, 0, 0, 1) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (0, 1, 0, 1) (by decide) (by decide))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDF (0, 1, 0, 1) (by decide) (by decide))
    · exact absurd hL (not_isLeftIdeal_mkExDSubbrace exDE (0, 0, 0, 1) (by decide) (by decide))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · intro a x hx; rw [Subbrace.mem_bot] at hx ⊢; rw [hx, lambdaFun_zero_right]
    · exact isLeftIdeal_mkExDSubbrace (by decide)
    · exact isLeftIdeal_mkExDSubbrace (by decide)
    · exact isLeftIdeal_mkExDSubbrace (by decide)
    · exact exDS₁₈.isIdeal_toSubbrace.1.1
    · intro _ _ _; exact Subbrace.mem_top _

/-! ### 5. True Ideal-In Chains and Headline Theorems (L1437–1447) -/

private lemma exD_le_and_isIdeal_comap {U V : Subbrace ExDBrace} {P Q : ExDB → Bool}
    (hU : ∀ x : ExDBrace, x ∈ U ↔ P x.toAdd = true)
    (hV : ∀ x : ExDBrace, x ∈ V ↔ Q x.toAdd = true)
    (hdec : (∀ x : ExDB, P x = true → Q x = true) ∧
      (∀ v u : ExDB, Q v = true → P u = true →
        P (exDAct (exDDeltaInv v) u) = true ∧ P (exDAct (exDDeltaInv u) v - v) = true)) :
    U ≤ V ∧ (U.comap V.subtype).IsIdeal := by
  refine ⟨fun x hx ↦ (hV x).mpr (hdec.1 x.toAdd ((hU x).mp hx)), ?_⟩
  rw [Subbrace.isIdeal_iff_star_mem, Subbrace.isStrongLeftIdeal_iff]
  refine ⟨⟨fun v u hu ↦ ?_, ⟨fun n hn g ↦ by
    rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]; exact hn⟩⟩, fun u hu v ↦ ?_⟩
  · change lambdaFun v.1 u.1 ∈ U; rw [hU, exDBrace_lambda_toAdd]
    exact (hdec.2 v.1.toAdd u.1.toAdd ((hV v.1).mp v.2) ((hU u.1).mp hu)).1
  · change star u.1 v.1 ∈ U; rw [hU, exDBrace_star_toAdd]
    exact (hdec.2 v.1.toAdd u.1.toAdd ((hV v.1).mp v.2) ((hU u.1).mp hu)).2

/-- All true ideal-in relations among $S_1, \dots, S_{18}$ (correcting the L1439–1444 permutation
of $S_{15}, S_{16}, S_{17}$ relative to L1431–1433). -/
theorem exDS_ideal_in_chains :
    (exDS₁ ≤ exDS₁₁ ∧ (exDS₁.comap exDS₁₁.subtype).IsIdeal) ∧
    (exDS₄ ≤ exDS₁₁ ∧ (exDS₄.comap exDS₁₁.subtype).IsIdeal) ∧
    (exDS₇ ≤ exDS₁₁ ∧ (exDS₇.comap exDS₁₁.subtype).IsIdeal) ∧
    (exDS₃ ≤ exDS₈ ∧ (exDS₃.comap exDS₈.subtype).IsIdeal) ∧
    (exDS₅ ≤ exDS₈ ∧ (exDS₅.comap exDS₈.subtype).IsIdeal) ∧
    (exDS₇ ≤ exDS₈ ∧ (exDS₇.comap exDS₈.subtype).IsIdeal) ∧
    (exDS₂ ≤ exDS₉ ∧ (exDS₂.comap exDS₉.subtype).IsIdeal) ∧
    (exDS₆ ≤ exDS₉ ∧ (exDS₆.comap exDS₉.subtype).IsIdeal) ∧
    (exDS₇ ≤ exDS₉ ∧ (exDS₇.comap exDS₉.subtype).IsIdeal) ∧
    (exDS₁₁ ≤ exDS₁₆ ∧ (exDS₁₁.comap exDS₁₆.subtype).IsIdeal) ∧
    (exDS₈ ≤ exDS₁₆ ∧ (exDS₈.comap exDS₁₆.subtype).IsIdeal) ∧
    (exDS₉ ≤ exDS₁₅ ∧ (exDS₉.comap exDS₁₅.subtype).IsIdeal) ∧
    (exDS₁₄ ≤ exDS₁₆ ∧ (exDS₁₄.comap exDS₁₆.subtype).IsIdeal) ∧
    (exDS₁₂ ≤ exDS₁₇ ∧ (exDS₁₂.comap exDS₁₇.subtype).IsIdeal) ∧
    (exDS₁₃ ≤ exDS₁₇ ∧ (exDS₁₃.comap exDS₁₇.subtype).IsIdeal) ∧
    (exDS₁₀ ≤ exDS₁₅ ∧ (exDS₁₀.comap exDS₁₅.subtype).IsIdeal) ∧
    (exDS₁₅ ≤ exDS₁₈.toSubbrace ∧ (exDS₁₅.comap exDS₁₈.toSubbrace.subtype).IsIdeal) ∧
    (exDS₁₆ ≤ exDS₁₈.toSubbrace ∧ (exDS₁₆.comap exDS₁₈.toSubbrace.subtype).IsIdeal) ∧
    (exDS₁₇ ≤ exDS₁₈.toSubbrace ∧ (exDS₁₇.comap exDS₁₈.toSubbrace.subtype).IsIdeal) := by
  have h18 : ∀ x : ExDBrace, x ∈ exDS₁₈.toSubbrace ↔ exDS₁₈P x.toAdd = true := fun x ↦ by
    rw [Ideal.mem_toSubbrace, mem_exDS₁₈_iff, beq_iff_eq]
  exact ⟨exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) h18 (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) h18 (by decide),
    exD_le_and_isIdeal_comap (fun _ ↦ Iff.rfl) h18 (by decide)⟩

private lemma exD_isIdeal_comap_top {I : Ideal ExDBrace} :
    I.toSubbrace ≤ (⊤ : Subbrace ExDBrace) ∧
      (I.toSubbrace.comap (⊤ : Subbrace ExDBrace).subtype).IsIdeal := by
  refine ⟨le_top, ?_⟩
  rw [Subbrace.isIdeal_iff_star_mem, Subbrace.isStrongLeftIdeal_iff]
  exact ⟨⟨fun v u hu ↦ I.lambdaFun_mem v.1 hu, ⟨fun n hn g ↦ by
    rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]; exact hn⟩⟩,
    fun u hu v ↦ I.star_mem_right hu v.1⟩

private lemma exD_chain_cons {U V : Subbrace ExDBrace}
    (hUV : U ≤ V ∧ (U.comap V.subtype).IsIdeal)
    (hV : ∃ (n : ℕ) (f : Fin (n + 1) → Subbrace ExDBrace),
      f 0 = V ∧ f (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, f i.castSucc ≤ f i.succ ∧
        ((f i.castSucc).comap (f i.succ).subtype).IsIdeal) :
    ∃ (m : ℕ) (g : Fin (m + 1) → Subbrace ExDBrace),
      g 0 = U ∧ g (Fin.last m) = ⊤ ∧
      ∀ i : Fin m, g i.castSucc ≤ g i.succ ∧
        ((g i.castSucc).comap (g i.succ).subtype).IsIdeal := by
  obtain ⟨n, f, hf0, hflast, hfstep⟩ := hV
  let g : Fin (n + 2) → Subbrace ExDBrace := Fin.cases U f
  refine ⟨n + 1, g, rfl, ?_, fun i ↦ ?_⟩
  · change g (Fin.last n).succ = ⊤; rw [show g (Fin.last n).succ = f (Fin.last n) from rfl]
    exact hflast
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · change U ≤ f 0 ∧ (U.comap (f 0).subtype).IsIdeal; subst hf0; exact hUV
    · exact hfstep j

/-- **Example `\ref{ex:D}` (subideality of every subbrace)**: every subbrace $S \le B$ of
`ExDBrace` admits a finite ideal-in chain $S = S_0 \trianglelefteq S_1 \trianglelefteq \dots
\trianglelefteq S_n = B$ (L1437–1446). -/
theorem all_subbraces_subideal_chain_exDBrace (S : Subbrace ExDBrace) :
    ∃ (n : ℕ) (f : Fin (n + 1) → Subbrace ExDBrace),
      f 0 = S ∧ f (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, f i.castSucc ≤ f i.succ ∧
        ((f i.castSucc).comap (f i.succ).subtype).IsIdeal := by
  have htop : ∃ (n : ℕ) (f : Fin (n + 1) → Subbrace ExDBrace),
      f 0 = (⊤ : Subbrace ExDBrace) ∧ f (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, f i.castSucc ≤ f i.succ ∧
        ((f i.castSucc).comap (f i.succ).subtype).IsIdeal :=
    ⟨0, fun _ ↦ ⊤, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  have c18 := exD_chain_cons (exD_isIdeal_comap_top (I := exDS₁₈)) htop
  obtain ⟨r1, r4, r7a, r3, r5, _, r2, r6, _, r11, r8, r9, r14, r12, r13, r10, r15, r16, r17⟩ :=
    exDS_ideal_in_chains
  have c15 := exD_chain_cons r15 c18; have c16 := exD_chain_cons r16 c18
  have c17 := exD_chain_cons r17 c18; have c8 := exD_chain_cons r8 c16
  have c9 := exD_chain_cons r9 c15; have c11 := exD_chain_cons r11 c16
  rcases exDBrace_subbrace_classification S with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact exD_chain_cons (exD_isIdeal_comap_top (I := ⊥)) htop
  · exact exD_chain_cons r1 c11
  · exact exD_chain_cons r2 c9
  · exact exD_chain_cons r3 c8
  · exact exD_chain_cons r4 c11
  · exact exD_chain_cons r5 c8
  · exact exD_chain_cons r6 c9
  · exact exD_chain_cons r7a c11
  · exact c8
  · exact c9
  · exact exD_chain_cons r10 c15
  · exact c11
  · exact exD_chain_cons r12 c17
  · exact exD_chain_cons r13 c17
  · exact exD_chain_cons r14 c16
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact htop

/-- **Headline theorem (Section 6, Example `\ref{ex:D}`)**: there exists a finite classical left
brace $A$ of order $32$ such that every subbrace of $A$ is a subideal (admits a finite ideal-in
chain to $A$), yet $A$ is neither solvable nor centrally nilpotent (L1355–1447). -/
theorem exists_leftBrace_all_subbraces_subideal_not_solvable :
    ∃ (A : Type) (_ : LeftBrace A),
      Nat.card A = 32 ∧
      (∀ S : Subbrace A, ∃ (n : ℕ) (f : Fin (n + 1) → Subbrace A),
        f 0 = S ∧ f (Fin.last n) = ⊤ ∧
        ∀ i : Fin n, f i.castSucc ≤ f i.succ ∧
          ((f i.castSucc).comap (f i.succ).subtype).IsIdeal) ∧
      ¬ IsSolvable A ∧ ¬ IsCentrallyNilpotent A :=
  ⟨ExDBrace, inferInstance, card_exDBrace, all_subbraces_subideal_chain_exDBrace,
    not_isSolvable_exDBrace, not_isCentrallyNilpotent_exDBrace⟩

end ExampleD

end Papers.arxiv_2310_07474
