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
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.FinCases

/-!
# Section 6 Example C (`SmallBrace(24, 57)`): Abelian Subideal Outside Centrally Nilpotent Ideals

Formalization of Example `\ref{ex:triv_nosubnilid}` and Table `\ref{tb:triv_nosubnilid}`
(`main.tex`, L1323–1353), constructing `SmallBrace(24, 57)` on
$(B, +) \cong C_2 \times C_{12}$ and $(C, \cdot) \cong \mathrm{Dih}_{24}$ via
`BijectiveCocycle.ofTrifactorizationCard`, verifying all $24$ cocycle entries (recording true
$\delta(\sigma^5) = a + 11b$ vs L1343 misprint $11b$), proving $I = \langle a, 2b \rangle_+$ is the
unique ideal of order $12$, computing $\mathrm{Soc}(I) = \langle a + 4b \rangle_+$ of order $6$,
establishing $(I, \cdot) \cong \mathrm{Dih}_{12}$ (hence neither $I$ nor $B$ is centrally
nilpotent), and proving that the abelian subideal $\mathrm{Soc}(I) \trianglelefteq I \trianglelefteq
B$ is not contained in any centrally nilpotent ideal of $B$.

## Main declarations

- Construction: `ExCB`, `ExCC`, `card_exCC`, `exCSigma`, `exCTau`, `exCC_relations`,
  `exCCMulEquivDihedral`, `exCAction`, `exCAction_gens`, `exCD`, `mem_exCD_iff`, `exCCocycle`,
  `ExCBrace`, `exCCocycle_sigma_pow_five`, `exCCocycle_table`, `card_exCBrace`.
- Unique order-$12$ ideal & socle: `exCI`, `mem_exCI_iff`, `card_exCI`, `unique_ideal_card_twelve`,
  `exCSocI`, `mem_exCSocI_iff`, `exCSocI_eq_socle`, `mem_exCSocI_iff_mem_zmultiples`,
  `card_exCSocI`, `isAbelian_exCSocI`, `not_isAbelian_exCI`, `exCIMulEquivDihedral`,
  `not_isNilpotent_exCI`, `not_isCentrallyNilpotent_exCI`, `not_isCentrallyNilpotent_exCBrace`.
- Subideal & headline theorem: `exCSocISubbrace`, `mem_exCSocISubbrace_iff`,
  `exCSocISubbrace_le_exCI`, `isIdeal_exCSocISubbrace_comap_exCI`, `not_isIdeal_exCSocISubbrace`,
  `isAbelian_exCSocISubbrace`, `card_exCSocISubbrace`, `exCI_le_of_exCSocISubbrace_le`,
  `not_isCentrallyNilpotent_of_exCSocISubbrace_le`,
  `exists_leftBrace_abelian_subideal_not_le_centrallyNilpotent_ideal`.

## Source correspondence & errata

- `main.tex` (arXiv:2310.07474): Example
  `\label{ex:triv_nosubnilid}` and Table `\label{tb:triv_nosubnilid}` (L1323–1353).
- Table `\ref{tb:triv_nosubnilid}` (L1343): prints $\delta(\sigma^5) = 11b$ (duplicating
  $\delta(\sigma^{11}\tau) = 11b$ on the same line); the $1$-cocycle from $D = \langle
  ab^7\sigma, b^6\tau \rangle$ uniquely yields $\delta(\sigma^5) = a + 11b$
  (`exCCocycle_sigma_pow_five`). All other $23$ entries and all arguments in L1350–1353 hold
  verbatim.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

section ExampleC

/-! ### 1. Groups $B = C_2 \times C_{12}$, $C \cong \mathrm{Dih}_{24}$, and Action $\lambda$ -/

/-- Additive carrier $B = C_2 \times C_{12}$ of Example `\ref{ex:triv_nosubnilid}` (L1328). -/
abbrev ExCB : Type := ZMod 2 × ZMod 12

/-- Multiplicative group $C = [\langle \sigma \rangle] \langle \tau \rangle \cong \mathrm{Dih}_{24}$
of Example `\ref{ex:triv_nosubnilid}`, represented in normal form $\sigma^r \tau^s$. -/
@[ext]
structure ExCC where
  /-- Exponent $r \in \mathbb{Z}/12\mathbb{Z}$ of $\sigma$. -/ r : ZMod 12
  /-- Exponent $s \in \{0, 1\}$ of $\tau$. -/ s : Bool
  deriving DecidableEq

/-- Equivalence `ExCC ≃ ZMod 12 × Bool`. -/
@[expose] def exCCEquiv : ExCC ≃ ZMod 12 × Bool :=
  ⟨fun g ↦ (g.r, g.s), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite instance on `ExCC`. -/
instance instFintypeExCC : Fintype ExCC :=
  Fintype.ofEquiv (ZMod 12 × Bool) exCCEquiv.symm

/-- Multiplication on `ExCC` in normal form $\sigma^r \tau^s$ using $\tau \sigma = \sigma^{-1}
\tau$. -/
@[expose] def exCCMul (x y : ExCC) : ExCC :=
  if x.s then ⟨x.r - y.r, !y.s⟩ else ⟨x.r + y.r, y.s⟩

/-- Inversion on `ExCC` in normal form $\sigma^r \tau^s$. -/
@[expose] def exCCInv (x : ExCC) : ExCC :=
  if x.s then x else ⟨-x.r, false⟩

/-- Group structure on `ExCC` ($|C| = 24$). -/
instance instGroupExCC : Group ExCC where
  one := ⟨0, false⟩
  mul := exCCMul
  inv := exCCInv
  mul_assoc := fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ⟨r₃, s₃⟩ ↦ by
    change exCCMul (exCCMul ⟨r₁, s₁⟩ ⟨r₂, s₂⟩) ⟨r₃, s₃⟩ =
      exCCMul ⟨r₁, s₁⟩ (exCCMul ⟨r₂, s₂⟩ ⟨r₃, s₃⟩)
    cases s₁ <;> cases s₂ <;> cases s₃ <;> ext <;>
      simp only [exCCMul, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;> ring
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- Rotation generator $\sigma \in C$ of order $12$. -/
@[expose] def exCSigma : ExCC := ⟨1, false⟩

/-- Reflection generator $\tau \in C$ of order $2$. -/
@[expose] def exCTau : ExCC := ⟨0, true⟩

/-- Cardinality $|C| = 24$. -/
theorem card_exCC : Nat.card ExCC = 24 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Defining dihedral presentation relations of $C \cong \mathrm{Dih}_{24}$ (L1328). -/
theorem exCC_relations :
    exCSigma ^ 12 = 1 ∧ exCTau ^ 2 = 1 ∧ exCTau * exCSigma * exCTau⁻¹ = exCSigma⁻¹ := by
  refine ⟨by decide, by decide, by decide⟩

/-- Explicit group isomorphism $C \cong \mathrm{Dih}_{24}$ (`DihedralGroup 12`). -/
def exCCMulEquivDihedral : ExCC ≃* DihedralGroup 12 where
  toFun g := if g.s then DihedralGroup.sr (-g.r) else DihedralGroup.r g.r
  invFun
    | DihedralGroup.r i => ⟨i, false⟩
    | DihedralGroup.sr i => ⟨-i, true⟩
  left_inv := fun ⟨r, s⟩ ↦ by cases s <;> simp
  right_inv := fun x ↦ by cases x <;> simp
  map_mul' := fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ↦ by
    cases s₁ <;> cases s₂ <;>
      simp only [HMul.hMul, Mul.mul, exCCMul, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
        Bool.not_false] <;>
      congr 1 <;> ring

/-- Helper embedding `ZMod 2` into the order-$2$ subgroup $\{0, 6\} \le \mathbb{Z}/12\mathbb{Z}$. -/
@[expose] def exCZMod2ToSix (u : ZMod 2) : ZMod 12 := if u == 1 then 6 else 0

/-- Helper projecting `ZMod 12` modulo $2$ to `ZMod 2`. -/
@[expose] def exCZMod12To2 (v : ZMod 12) : ZMod 2 := if v.val % 2 == 1 then 1 else 0

/-- Linear action $\lambda_g : B \to B$ of Example `\ref{ex:triv_nosubnilid}` (L1329–1332). -/
@[expose] def exCAct (g : ExCC) (x : ExCB) : ExCB :=
  let u := if g.s then x.1 + exCZMod12To2 x.2 else x.1
  let v := if g.s then -x.2 else x.2
  match g.r.val % 4 with
  | 0 => (u, v)
  | 1 => (u + exCZMod12To2 v, exCZMod2ToSix u + v)
  | 2 => (u, 7 * v)
  | _ => (u + exCZMod12To2 v, exCZMod2ToSix u + 7 * v)

private lemma exCZMod2ToSix_add (x y : ZMod 2) :
    exCZMod2ToSix (x + y) = exCZMod2ToSix x + exCZMod2ToSix y := by revert x y; decide

private lemma exCZMod12To2_add (x y : ZMod 12) :
    exCZMod12To2 (x + y) = exCZMod12To2 x + exCZMod12To2 y := by revert x y; decide

private lemma exCZMod12To2_neg (x : ZMod 12) : exCZMod12To2 (-x) = exCZMod12To2 x := by
  revert x; decide

private lemma exCAct_add (g : ExCC) (x y : ExCB) :
    exCAct g (x + y) = exCAct g x + exCAct g y := by
  rcases g with ⟨r, s⟩; rcases x with ⟨u₁, v₁⟩; rcases y with ⟨u₂, v₂⟩
  have hmod : r.val % 4 = 0 ∨ r.val % 4 = 1 ∨ r.val % 4 = 2 ∨ r.val % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> cases s <;>
    ext <;> simp only [exCAct, h, Prod.fst_add, Prod.snd_add, Bool.false_eq_true, ↓reduceIte,
      exCZMod12To2_add, exCZMod2ToSix_add, neg_add, exCZMod12To2_neg] <;> ring

private lemma exCAct_one (x : ExCB) : exCAct 1 x = x := by revert x; decide

private lemma exCAct_mul (g h : ExCC) (x : ExCB) :
    exCAct (g * h) x = exCAct g (exCAct h x) := by
  have hb := (by decide : ∀ g h : ExCC,
      exCAct (g * h) (1, 0) = exCAct g (exCAct h (1, 0)) ∧
      exCAct (g * h) (0, 1) = exCAct g (exCAct h (0, 1))) g h
  have hns : ∀ (k : ExCC) (n : ℕ) (u : ExCB), exCAct k (n • u) = n • exCAct k u := fun k n u ↦ by
    induction n with
    | zero => simp only [zero_smul]; revert k; decide
    | succ n ih => rw [succ_nsmul, exCAct_add, ih, succ_nsmul]
  rcases x with ⟨u, v⟩
  have hdec : (u, v) = u.val • (1, 0) + v.val • (0, 1) := by revert u v; decide
  rw [hdec]; simp only [exCAct_add, hns, hb.1, hb.2]

/-- Action homomorphism $\lambda : C \to \mathrm{Aut}(\mathrm{Multiplicative}(B))$
(L1329–1332). -/
def exCAction : ExCC →* MulAut (Multiplicative ExCB) where
  toFun g :=
    { toFun := fun m ↦ Multiplicative.ofAdd (exCAct g m.toAdd)
      invFun := fun m ↦ Multiplicative.ofAdd (exCAct g⁻¹ m.toAdd)
      left_inv := fun m ↦ congrArg Multiplicative.ofAdd (show exCAct g⁻¹ (exCAct g m.toAdd) =
        m.toAdd by rw [← exCAct_mul, inv_mul_cancel, exCAct_one])
      right_inv := fun m ↦ congrArg Multiplicative.ofAdd (show exCAct g (exCAct g⁻¹ m.toAdd) =
        m.toAdd by rw [← exCAct_mul, mul_inv_cancel, exCAct_one])
      map_mul' := fun m n ↦ congrArg Multiplicative.ofAdd (exCAct_add g m.toAdd n.toAdd) }
  map_one' := MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (exCAct_one m.toAdd)
  map_mul' := fun g h ↦ MulEquiv.ext fun m ↦ congrArg Multiplicative.ofAdd (exCAct_mul g h _)

/-- Verification of all four generator action formulas of Example `\ref{ex:triv_nosubnilid}`
(L1330–1331): $\lambda_\sigma(a) = a + 6b$, $\lambda_\sigma(b) = a + b$, $\lambda_\tau(a) = a$,
$\lambda_\tau(b) = a - b$. -/
theorem exCAction_gens :
    exCAct exCSigma (1, 0) = (1, 6) ∧ exCAct exCSigma (0, 1) = (1, 1) ∧
    exCAct exCTau (1, 0) = (1, 0) ∧ exCAct exCTau (0, 1) = (1, 11) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### 2. Trifactorization, Bijective $1$-Cocycle, and Table `\ref{tb:triv_nosubnilid}` -/

/-- Explicit closed-form formula for the bijective $1$-cocycle $\delta : C \to B$ of
Table `\ref{tb:triv_nosubnilid}`. -/
@[expose] def exCDelta (g : ExCC) : ExCB :=
  let m := g.r.val % 4
  let u : ZMod 2 := if m == 1 || m == 2 then 1 else 0
  let shift : ZMod 12 := if (m == 0) == g.s then 6 else 0
  (u, g.r + shift)

/-- Explicit inverse $\delta^{-1} : B \to C$ of `exCDelta`. -/
@[expose] def exCDeltaInv (x : ExCB) : ExCC :=
  let (u, v) := x
  let r4 : ℕ := if v.val % 2 == 1 then (if u == 1 then 1 else 3) else (if u == 1 then 2 else 0)
  let shift : ZMod 12 := if v.val % 4 == r4 then 0 else 6
  let s : Bool := if r4 == 0 then shift == 6 else shift == 0
  ⟨v - shift, s⟩

private lemma exCDelta_left_inv : ∀ g : ExCC, exCDeltaInv (exCDelta g) = g := by decide
private lemma exCDelta_right_inv : ∀ x : ExCB, exCDelta (exCDeltaInv x) = x := by decide
private lemma exCDelta_cocycle : ∀ g h : ExCC,
    exCDelta (g * h) = exCDelta g + exCAct g (exCDelta h) := by decide
private lemma exCDelta_inv_eq : ∀ g : ExCC, exCAct g⁻¹ (-exCDelta g) = exCDelta g⁻¹ := by decide

/-- The subgroup $D = \langle ab^7\sigma, b^6\tau \rangle$ of $B \rtimes_\lambda C$ (L1333). -/
noncomputable def exCD : Subgroup (SemidirectProduct (Multiplicative ExCB) ExCC exCAction) :=
  Subgroup.closure
    {⟨Multiplicative.ofAdd (1, 7), exCSigma⟩, ⟨Multiplicative.ofAdd (0, 6), exCTau⟩}

/-- Exact membership characterization of $D$: $(x, g) \in D \iff x = \delta(g)$. -/
theorem mem_exCD_iff {x : SemidirectProduct (Multiplicative ExCB) ExCC exCAction} :
    x ∈ exCD ↔ x.left = Multiplicative.ofAdd (exCDelta x.right) := by
  let S : Subgroup (SemidirectProduct (Multiplicative ExCB) ExCC exCAction) :=
    { carrier := {y | y.left = Multiplicative.ofAdd (exCDelta y.right)}
      one_mem' := rfl
      mul_mem' := fun {y z} hy hz ↦ by
        change y.left * exCAction y.right z.left =
          Multiplicative.ofAdd (exCDelta (y.right * z.right))
        rw [hy, hz, exCDelta_cocycle]; rfl
      inv_mem' := fun {y} hy ↦ by
        change exCAction y.right⁻¹ y.left⁻¹ = Multiplicative.ofAdd (exCDelta y.right⁻¹)
        rw [hy]; exact congrArg Multiplicative.ofAdd (exCDelta_inv_eq y.right) }
  have hle : exCD ≤ S := (Subgroup.closure_le (K := S)).mpr (by rintro y (rfl | rfl) <;> rfl)
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  let d₁ : SemidirectProduct _ _ exCAction := ⟨Multiplicative.ofAdd (1, 7), exCSigma⟩
  let d₂ : SemidirectProduct _ _ exCAction := ⟨Multiplicative.ofAdd (0, 6), exCTau⟩
  have hd₁ : d₁ ∈ exCD := Subgroup.subset_closure (Set.mem_insert _ _)
  have hd₂ : d₂ ∈ exCD := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let p := d₁ ^ x.right.r.val * (if x.right.s then d₂ else 1)
  have hpD : p ∈ exCD := exCD.mul_mem (exCD.pow_mem hd₁ _) (by
    split_ifs; exacts [hd₂, exCD.one_mem])
  have hpR : p.right = x.right := by
    have hpow : ∀ n : ℕ, (d₁ ^ n).right = exCSigma ^ n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, SemidirectProduct.mul_right, ih]
    have h : ∀ g : ExCC, exCSigma ^ g.r.val * (if g.s then exCTau else 1) = g := by decide
    simpa only [p, SemidirectProduct.mul_right, hpow,
      apply_ite SemidirectProduct.right, SemidirectProduct.one_right] using h x.right
  exact (SemidirectProduct.ext (hx.trans (by rw [← hpR, ← hle hpD])) hpR.symm : x = p) ▸ hpD

/-- The bijective $1$-cocycle of Example `\ref{ex:triv_nosubnilid}` (`SmallBrace(24, 57)`). -/
noncomputable def exCCocycle : BijectiveCocycle ExCB ExCC :=
  BijectiveCocycle.ofTrifactorizationCard exCAction exCD
    (by rw [Nat.card_eq_fintype_card, card_exCC]; decide)
    (Nat.card_congr
      ⟨fun d ↦ d.1.right, fun g ↦ ⟨⟨Multiplicative.ofAdd (exCDelta g), g⟩, mem_exCD_iff.mpr rfl⟩,
       fun ⟨_, hd⟩ ↦ Subtype.ext (SemidirectProduct.ext (mem_exCD_iff.mp hd).symm rfl),
       fun _ ↦ rfl⟩)
    (Subgroup.disjoint_def.mpr fun {x} hxK hxD ↦ by
      have hr : x.right = 1 := by obtain ⟨_, rfl⟩ := hxK; rfl
      exact SemidirectProduct.ext (by rw [mem_exCD_iff.mp hxD, hr]; rfl) hr)
    (Subgroup.disjoint_def.mpr fun {x} hxD hxR ↦ by
      have hl : x.left = 1 := by obtain ⟨_, rfl⟩ := hxR; rfl
      have hdel : exCDelta x.right = (0, 0) :=
        Multiplicative.ofAdd.injective (hl ▸ mem_exCD_iff.mp hxD).symm
      exact SemidirectProduct.ext hl (by
        have h := congrArg exCDeltaInv hdel; rwa [exCDelta_left_inv] at h))

/-- The classical left brace `SmallBrace(24, 57)` of order $24$. -/
abbrev ExCBrace : Type := CocycleBrace exCCocycle

/-- Evaluation formula for `exCCocycle.toEquiv`. -/
@[simp, grind =] theorem exCCocycle_apply (g : ExCC) : exCCocycle.toEquiv g = exCDelta g :=
  (BijectiveCocycle.ofTrifactorizationCard_mem_D_iff _ _ _ _ _ _ _ _).mp (mem_exCD_iff.mpr rfl)

/-- Inverse evaluation formula for `exCCocycle.toEquiv.symm`. -/
@[simp, grind =] theorem exCCocycle_symm_apply (x : ExCB) :
    exCCocycle.toEquiv.symm x = exCDeltaInv x :=
  exCCocycle.toEquiv.injective (by
    rw [Equiv.apply_symm_apply, exCCocycle_apply, exCDelta_right_inv])

/-- True cocycle value $\delta(\sigma^5) = a + 11b$ (vs L1343 misprint $11b$, which duplicated
$\delta(\sigma^{11}\tau) = 11b$). -/
theorem exCCocycle_sigma_pow_five : exCCocycle.toEquiv (exCSigma ^ 5) = (1, 11) := by
  rw [exCCocycle_apply]; decide

/-- Verification of all $24$ entries of Table `\ref{tb:triv_nosubnilid}` (L1338–1343): the $23$
printed entries verbatim together with the true value $\delta(\sigma^5) = a + 11b$ at L1343. -/
theorem exCCocycle_table :
    exCCocycle.toEquiv (1 : ExCC) = (0, 0) ∧
    exCCocycle.toEquiv exCSigma = (1, 7) ∧
    exCCocycle.toEquiv (exCSigma ^ 2) = (1, 8) ∧
    exCCocycle.toEquiv (exCSigma ^ 3) = (0, 9) ∧
    exCCocycle.toEquiv (exCSigma ^ 4) = (0, 4) ∧
    exCCocycle.toEquiv (exCSigma ^ 5) = (1, 11) ∧
    exCCocycle.toEquiv (exCSigma ^ 6) = (1, 0) ∧
    exCCocycle.toEquiv (exCSigma ^ 7) = (0, 1) ∧
    exCCocycle.toEquiv (exCSigma ^ 8) = (0, 8) ∧
    exCCocycle.toEquiv (exCSigma ^ 9) = (1, 3) ∧
    exCCocycle.toEquiv (exCSigma ^ 10) = (1, 4) ∧
    exCCocycle.toEquiv (exCSigma ^ 11) = (0, 5) ∧
    exCCocycle.toEquiv exCTau = (0, 6) ∧
    exCCocycle.toEquiv (exCSigma * exCTau) = (1, 1) ∧
    exCCocycle.toEquiv (exCSigma ^ 2 * exCTau) = (1, 2) ∧
    exCCocycle.toEquiv (exCSigma ^ 3 * exCTau) = (0, 3) ∧
    exCCocycle.toEquiv (exCSigma ^ 4 * exCTau) = (0, 10) ∧
    exCCocycle.toEquiv (exCSigma ^ 5 * exCTau) = (1, 5) ∧
    exCCocycle.toEquiv (exCSigma ^ 6 * exCTau) = (1, 6) ∧
    exCCocycle.toEquiv (exCSigma ^ 7 * exCTau) = (0, 7) ∧
    exCCocycle.toEquiv (exCSigma ^ 8 * exCTau) = (0, 2) ∧
    exCCocycle.toEquiv (exCSigma ^ 9 * exCTau) = (1, 9) ∧
    exCCocycle.toEquiv (exCSigma ^ 10 * exCTau) = (1, 10) ∧
    exCCocycle.toEquiv (exCSigma ^ 11 * exCTau) = (0, 11) := by
  simp only [exCCocycle_apply]; repeat (apply And.intro; decide)
  decide

/-- `ExCBrace` has order $24$. -/
theorem card_exCBrace : Nat.card ExCBrace = 24 := by
  rw [Nat.card_congr (CocycleBrace.equiv exCCocycle), Nat.card_eq_fintype_card]; decide

private lemma exCBrace_lambda_toAdd (x y : ExCBrace) :
    (lambdaFun x y).toAdd = exCAct (exCDeltaInv x.toAdd) y.toAdd := by
  rw [CocycleBrace.lambdaFun_toAdd, exCCocycle_symm_apply]; rfl

private lemma exCBrace_star_toAdd (x y : ExCBrace) :
    (star x y).toAdd = exCAct (exCDeltaInv x.toAdd) y.toAdd - y.toAdd := by
  rw [CocycleBrace.star_toAdd, exCCocycle_symm_apply]; rfl

private lemma exC_mul_conj_mem {K : Ideal ExCBrace} {g h : ExCC}
    (hg : CocycleBrace.ofAdd (exCDelta g) ∈ K) :
    CocycleBrace.ofAdd (exCDelta (h * g * h⁻¹)) ∈ K :=
  (CocycleBrace.ext (by simp only [CocycleBrace.toAdd_mul, CocycleBrace.toAdd_inv,
    exCCocycle_apply, exCCocycle_symm_apply, exCDelta_left_inv]) :
    CocycleBrace.ofAdd (exCDelta h) * CocycleBrace.ofAdd (exCDelta g) *
      (CocycleBrace.ofAdd (exCDelta h) : ExCBrace)⁻¹ =
      CocycleBrace.ofAdd (exCDelta (h * g * h⁻¹))) ▸
    K.mul_conj_mem hg (CocycleBrace.ofAdd (exCDelta h))

/-! ### 3. Unique Ideal $I = \langle a, 2b \rangle_+$ of Order $12$ (L1350) -/

private abbrev exCIP (x : ExCB) : Bool := x.2.val % 2 == 0

/-- The ideal $I = \langle a, 2b \rangle_+ = \{(u, v) \in B \mid 2 \mid v\}$ of order $12$
(L1350). -/
noncomputable def exCI : Ideal ExCBrace :=
  have hP : exCIP (0, 0) = true ∧
      (∀ x y, exCIP x = true → exCIP y = true → exCIP (x + y) = true) ∧
      (∀ x, exCIP x = true → exCIP (-x) = true) ∧
      (∀ g : ExCC, ∀ x : ExCB, exCIP x = true → exCIP (exCAct g x) = true) ∧
      (∀ x y : ExCB, exCIP x = true → exCIP (exCAct (exCDeltaInv x) y - y) = true) := by decide
  { carrier := {x : ExCBrace | x.toAdd.2.val % 2 = 0}
    zero_mem' := beq_iff_eq.mp hP.1
    add_mem' := fun ha hb ↦ beq_iff_eq.mp (hP.2.1 _ _ (beq_iff_eq.mpr ha) (beq_iff_eq.mpr hb))
    neg_mem' := fun ha ↦ beq_iff_eq.mp (hP.2.2.1 _ (beq_iff_eq.mpr ha))
    mul_mem' := fun {x y} hx hy ↦ by
      change (x * y).toAdd.2.val % 2 = 0
      rw [mul_eq_add_lambdaFun, CocycleBrace.toAdd_add, exCBrace_lambda_toAdd]
      exact beq_iff_eq.mp
        (hP.2.1 _ _ (beq_iff_eq.mpr hx) (hP.2.2.2.1 _ _ (beq_iff_eq.mpr hy)))
    inv_mem' := fun {x} hx ↦ by
      change x⁻¹.toAdd.2.val % 2 = 0
      rw [inv_eq_lambdaFun_inv_neg, exCBrace_lambda_toAdd, CocycleBrace.toAdd_neg]
      exact beq_iff_eq.mp (hP.2.2.2.1 _ _ (hP.2.2.1 _ (beq_iff_eq.mpr hx)))
    add_normal' := fun n hn g ↦ by
      change (g + n + -g).toAdd.2.val % 2 = 0
      rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]; exact hn
    lambda_mem' := fun a x hx ↦ by
      change (lambdaFun a x).toAdd.2.val % 2 = 0; rw [exCBrace_lambda_toAdd]
      exact beq_iff_eq.mp (hP.2.2.2.1 _ _ (beq_iff_eq.mpr hx))
    star_right_mem' := fun u hu a ↦ by
      change (star u a).toAdd.2.val % 2 = 0; rw [exCBrace_star_toAdd]
      exact beq_iff_eq.mp (hP.2.2.2.2 _ _ (beq_iff_eq.mpr hu)) }

/-- Membership characterization of `exCI`: $(u, v) \in I \iff v \equiv 0 \pmod 2$. -/
@[simp, grind =] theorem mem_exCI_iff {x : ExCBrace} : x ∈ exCI ↔ x.toAdd.2.val % 2 = 0 := Iff.rfl

/-- Cardinality $|I| = 12$. -/
theorem card_exCI : Nat.card exCI = 12 := by
  have e : exCI ≃ {v : ExCB // exCIP v = true} :=
    ⟨fun x ↦ ⟨x.1.toAdd, beq_iff_eq.mpr x.2⟩,
     fun v ↦ ⟨CocycleBrace.ofAdd v.1, beq_iff_eq.mp v.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma exCI_le_of_mem_a_twoB {K : Ideal ExCBrace}
    (ha : (CocycleBrace.ofAdd (1, 0) : ExCBrace) ∈ K)
    (h2b : (CocycleBrace.ofAdd (0, 2) : ExCBrace) ∈ K) : exCI ≤ K := by
  rintro ⟨⟨u, v⟩⟩ hx
  rw [mem_exCI_iff] at hx
  have hdec : u.val • (CocycleBrace.ofAdd (1, 0) : ExCBrace) +
      (v.val / 2) • (CocycleBrace.ofAdd (0, 2) : ExCBrace) = CocycleBrace.ofAdd (u, v) := by
    apply CocycleBrace.ext
    change u.val • ((1, 0) : ExCB) + (v.val / 2) • ((0, 2) : ExCB) = (u, v)
    revert u v hx; decide
  exact hdec ▸ K.add_mem' (K.toAddSubgroup.nsmul_mem ha _) (K.toAddSubgroup.nsmul_mem h2b _)

/-- $I = \langle a, 2b \rangle_+$ is the **unique** ideal of `ExCBrace` of order $12$ (L1350). -/
theorem unique_ideal_card_twelve {K : Ideal ExCBrace} (hcard : Nat.card K = 12) : K = exCI := by
  have hfin : Finite ExCBrace := Finite.of_equiv ExCB (CocycleBrace.equiv exCCocycle).symm
  have hindex : K.toAddSubgroup.index = 2 := by
    have hlag := AddSubgroup.card_mul_index K.toAddSubgroup
    have hK : Nat.card K.toAddSubgroup = 12 := hcard
    rw [hK, card_exCBrace] at hlag; omega
  have h6b : (CocycleBrace.ofAdd (0, 6) : ExCBrace) ∈ K := by
    let q : ExCBrace ⧸ K.toAddSubgroup := QuotientAddGroup.mk (CocycleBrace.ofAdd (0, 3))
    have hqcard : Nat.card (ExCBrace ⧸ K.toAddSubgroup) = 2 := by
      rw [← AddSubgroup.index_eq_card, hindex]
    have h2 : (2 : ℕ) • q = 0 := by
      have hpow : (Multiplicative.ofAdd q) ^
          Nat.card (Multiplicative (ExCBrace ⧸ K.toAddSubgroup)) = 1 := pow_card_eq_one'
      have hcardM : Nat.card (Multiplicative (ExCBrace ⧸ K.toAddSubgroup)) = 2 := by
        rw [Nat.card_congr Multiplicative.toAdd, hqcard]
      rw [hcardM, ← ofAdd_nsmul] at hpow
      exact Multiplicative.ofAdd.injective hpow
    have hmem : (2 : ℕ) • (CocycleBrace.ofAdd (0, 3) : ExCBrace) ∈ K.toAddSubgroup := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact h2
    exact (CocycleBrace.ext (by decide) :
      (2 : ℕ) • (CocycleBrace.ofAdd (0, 3) : ExCBrace) = CocycleBrace.ofAdd (0, 6)) ▸ hmem
  have ha2b : (CocycleBrace.ofAdd (1, 2) : ExCBrace) ∈ K := by
    have htau : CocycleBrace.ofAdd (exCDelta exCTau) ∈ K :=
      (by decide : exCDelta exCTau = (0, 6)).symm ▸ h6b
    exact (by decide : exCDelta (exCSigma * exCTau * exCSigma⁻¹) = (1, 2)) ▸
      exC_mul_conj_mem (h := exCSigma) htau
  have ha : (CocycleBrace.ofAdd (1, 0) : ExCBrace) ∈ K := by
    have h3 : (3 : ℕ) • (CocycleBrace.ofAdd (1, 2) : ExCBrace) +
        (CocycleBrace.ofAdd (0, 6) : ExCBrace) = CocycleBrace.ofAdd (1, 0) :=
      CocycleBrace.ext (by decide)
    exact h3 ▸ K.add_mem' (K.toAddSubgroup.nsmul_mem ha2b 3) h6b
  have h2b : (CocycleBrace.ofAdd (0, 2) : ExCBrace) ∈ K := by
    have hsub : (CocycleBrace.ofAdd (1, 2) : ExCBrace) +
        -(CocycleBrace.ofAdd (1, 0) : ExCBrace) = CocycleBrace.ofAdd (0, 2) :=
      CocycleBrace.ext (by decide)
    exact hsub ▸ K.add_mem' ha2b (K.neg_mem' ha)
  have hle : exCI ≤ K := exCI_le_of_mem_a_twoB ha h2b
  classical
  have : Fintype ExCBrace := Fintype.ofFinite ExCBrace
  have hbij : Function.Bijective (Set.inclusion hle) :=
    (Fintype.bijective_iff_injective_and_card (Set.inclusion hle)).mpr
      ⟨Set.inclusion_injective hle, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact card_exCI.trans hcard.symm⟩
  refine le_antisymm (fun x hx ↦ ?_) hle
  obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
  have hval : y.1 = x := congrArg Subtype.val hy
  exact hval ▸ y.2

/-! ### 4. Socle of $I$, $(I, \cdot) \cong \mathrm{Dih}_{12}$, and Non-Central-Nilpotency (L1352) -/

private abbrev exCSocIP (x : ExCB) : Bool := x.2.val % 4 == 0

/-- The ideal $\mathrm{Soc}(I) = \langle a + 4b \rangle_+ = \{(u, v) \in I \mid 4 \mid v\}$ of
`exCI` (L1352). -/
noncomputable def exCSocI : Ideal exCI :=
  have hP : exCSocIP (0, 0) = true ∧
      (∀ x y, exCSocIP x = true → exCSocIP y = true → exCSocIP (x + y) = true) ∧
      (∀ x, exCSocIP x = true → exCSocIP (-x) = true) ∧
      (∀ x y : ExCB, exCIP x = true → exCSocIP y = true →
        exCSocIP (exCAct (exCDeltaInv x) y) = true) ∧
      (∀ x y : ExCB, exCSocIP x = true → exCIP y = true →
        exCSocIP (exCAct (exCDeltaInv x) y - y) = true) := by decide
  { carrier := {x : exCI | x.1.toAdd.2.val % 4 = 0}
    zero_mem' := beq_iff_eq.mp hP.1
    add_mem' := fun ha hb ↦ beq_iff_eq.mp (hP.2.1 _ _ (beq_iff_eq.mpr ha) (beq_iff_eq.mpr hb))
    neg_mem' := fun ha ↦ beq_iff_eq.mp (hP.2.2.1 _ (beq_iff_eq.mpr ha))
    mul_mem' := fun {x y} hx hy ↦ by
      change (x.1 * y.1).toAdd.2.val % 4 = 0
      rw [mul_eq_add_lambdaFun, CocycleBrace.toAdd_add, exCBrace_lambda_toAdd]
      exact beq_iff_eq.mp (hP.2.1 _ _ (beq_iff_eq.mpr hx)
        (hP.2.2.2.1 _ _ (beq_iff_eq.mpr x.2) (beq_iff_eq.mpr hy)))
    inv_mem' := fun {x} hx ↦ by
      change x.1⁻¹.toAdd.2.val % 4 = 0
      rw [inv_eq_lambdaFun_inv_neg, exCBrace_lambda_toAdd, CocycleBrace.toAdd_neg]
      exact beq_iff_eq.mp (hP.2.2.2.1 _ _ (beq_iff_eq.mpr (exCI.inv_mem' x.2))
        (hP.2.2.1 _ (beq_iff_eq.mpr hx)))
    add_normal' := fun n hn g ↦ by
      change (g.1 + n.1 + -g.1).toAdd.2.val % 4 = 0
      rw [add_comm g.1 n.1, add_assoc, add_neg_cancel, add_zero]; exact hn
    lambda_mem' := fun a x hx ↦ by
      change (lambdaFun a.1 x.1).toAdd.2.val % 4 = 0; rw [exCBrace_lambda_toAdd]
      exact beq_iff_eq.mp (hP.2.2.2.1 _ _ (beq_iff_eq.mpr a.2) (beq_iff_eq.mpr hx))
    star_right_mem' := fun u hu a ↦ by
      change (star u.1 a.1).toAdd.2.val % 4 = 0; rw [exCBrace_star_toAdd]
      exact beq_iff_eq.mp (hP.2.2.2.2 _ _ (beq_iff_eq.mpr hu) (beq_iff_eq.mpr a.2)) }

/-- Membership characterization of `exCSocI`:
$(u, v) \in \mathrm{Soc}(I) \iff v \equiv 0 \pmod 4$. -/
@[simp, grind =] theorem mem_exCSocI_iff {x : exCI} : x ∈ exCSocI ↔ x.1.toAdd.2.val % 4 = 0 :=
  Iff.rfl

/-- Exact identification `exCSocI = socle exCI` (L1352). -/
theorem exCSocI_eq_socle : exCSocI = socle exCI := by
  ext x
  rw [mem_exCSocI_iff, mem_socle_iff]
  have hdec : ∀ u : ExCB, exCIP u = true →
      (exCSocIP u = true ↔ ∀ v : ExCB, exCIP v = true → exCAct (exCDeltaInv u) v = v) := by
    decide
  constructor
  · intro hx
    refine ⟨fun y ↦ Subtype.ext (CocycleBrace.ext ?_), fun y ↦ add_comm x y⟩
    change (lambdaFun x.1 y.1).toAdd = y.1.toAdd
    rw [exCBrace_lambda_toAdd]
    exact (hdec x.1.toAdd (beq_iff_eq.mpr x.2)).mp (beq_iff_eq.mpr hx) y.1.toAdd
      (beq_iff_eq.mpr y.2)
  · rintro ⟨hlam, _⟩
    refine beq_iff_eq.mp ((hdec x.1.toAdd (beq_iff_eq.mpr x.2)).mpr fun v hv ↦ ?_)
    have h := congrArg (fun z : exCI ↦ z.1.toAdd) (hlam ⟨CocycleBrace.ofAdd v, beq_iff_eq.mp hv⟩)
    change (lambdaFun x.1 (CocycleBrace.ofAdd v)).toAdd = v at h
    rwa [exCBrace_lambda_toAdd] at h

/-- Exact additive generator characterization
$\mathrm{Soc}(I) = \langle a + 4b \rangle_+$ (L1352). -/
theorem mem_exCSocI_iff_mem_zmultiples {x : exCI} :
    x ∈ exCSocI ↔ x.1 ∈ AddSubgroup.zmultiples (CocycleBrace.ofAdd (1, 4) : ExCBrace) := by
  rw [mem_exCSocI_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    have h6 : ∀ v : ExCB, exCSocIP v = true →
        ∃ k : Fin 6, k.val • ((1, 4) : ExCB) = v := by decide
    obtain ⟨k, hk⟩ := h6 x.1.toAdd (beq_iff_eq.mpr hx)
    refine ⟨(k.val : ℤ), CocycleBrace.ext ?_⟩
    rw [natCast_zsmul]
    exact hk
  · rintro ⟨k, hk⟩
    have hmem : ∀ n : Fin 12, exCSocIP (n.val • ((1, 4) : ExCB)) = true := by decide
    have h12 : (12 : ℤ) • (CocycleBrace.ofAdd (1, 4) : ExCBrace) = 0 :=
      CocycleBrace.ext (by decide)
    have hdiv : k = 12 * (k / 12) + k % 12 := by omega
    have hmod_nonneg : 0 ≤ k % 12 := Int.emod_nonneg k (by decide)
    have hz : (k % 12) • (CocycleBrace.ofAdd (1, 4) : ExCBrace) = x.1 := by
      calc (k % 12) • (CocycleBrace.ofAdd (1, 4) : ExCBrace)
          = (12 * (k / 12)) • (CocycleBrace.ofAdd (1, 4) : ExCBrace) +
              (k % 12) • (CocycleBrace.ofAdd (1, 4) : ExCBrace) := by
            rw [mul_comm 12 (k / 12), mul_zsmul, h12, smul_zero, zero_add]
        _ = k • (CocycleBrace.ofAdd (1, 4) : ExCBrace) := by rw [← add_zsmul, ← hdiv]
        _ = x.1 := hk
    have hn : ((k % 12).toNat : ℕ) • (CocycleBrace.ofAdd (1, 4) : ExCBrace) = x.1 := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg hmod_nonneg]; exact hz
    have hk' : ((k % 12).toNat : ℕ) • ((1, 4) : ExCB) = x.1.toAdd :=
      congrArg CocycleBrace.toAdd hn
    have hlt : (k % 12).toNat < 12 := by omega
    rw [← hk']
    exact beq_iff_eq.mp (hmem ⟨(k % 12).toNat, hlt⟩)

/-- Cardinality $|\mathrm{Soc}(I)| = 6$ (L1352). -/
theorem card_exCSocI : Nat.card exCSocI = 6 := by
  have e : exCSocI ≃ {v : ExCB // exCSocIP v = true} :=
    ⟨fun x ↦ ⟨x.1.1.toAdd, beq_iff_eq.mpr x.2⟩,
     fun v ↦ ⟨⟨CocycleBrace.ofAdd v.1,
        (by decide : ∀ w : ExCB, exCSocIP w = true → w.2.val % 2 = 0) v.1 v.2⟩,
       beq_iff_eq.mp v.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- $\mathrm{Soc}(I)$ is an abelian brace (L1352). -/
theorem isAbelian_exCSocI : IsAbelian exCSocI := by
  rw [isAbelian_iff_socle_eq_top, eq_top_iff]
  intro x _
  rw [mem_socle_iff]
  refine ⟨fun y ↦ Subtype.ext (Subtype.ext (CocycleBrace.ext ?_)), fun y ↦ add_comm x y⟩
  change (lambdaFun x.1.1 y.1.1).toAdd = y.1.1.toAdd
  rw [exCBrace_lambda_toAdd]
  exact (by decide : ∀ u v : ExCB, exCSocIP u = true → exCSocIP v = true →
    exCAct (exCDeltaInv u) v = v) x.1.1.toAdd y.1.1.toAdd (beq_iff_eq.mpr x.2) (beq_iff_eq.mpr y.2)

/-- $I$ is not abelian (since $\mathrm{Soc}(I) \ne I$, L1352). -/
theorem not_isAbelian_exCI : ¬ IsAbelian exCI := fun hab ↦ by
  rw [isAbelian_iff_socle_eq_top, ← exCSocI_eq_socle] at hab
  have hmem : (⟨CocycleBrace.ofAdd (0, 2), by rw [mem_exCI_iff]; decide⟩ : exCI) ∈ exCSocI :=
    hab ▸ Ideal.mem_top _
  rw [mem_exCSocI_iff] at hmem; revert hmem; decide

/-- Explicit multiplicative group isomorphism $(I, \cdot) \cong \mathrm{Dih}_{12}$
(`DihedralGroup 6`, L1352). -/
noncomputable def exCIMulEquivDihedral : exCI ≃* DihedralGroup 6 where
  toFun x :=
    let g := exCDeltaInv x.1.toAdd
    let k : ZMod 6 := ((g.r.val / 2 : ℕ) : ZMod 6)
    if g.s then DihedralGroup.sr (-k) else DihedralGroup.r k
  invFun
    | DihedralGroup.r k =>
      ⟨CocycleBrace.ofAdd (exCDelta ⟨((2 * k.val : ℕ) : ZMod 12), false⟩),
       (by decide : ∀ k : ZMod 6,
         (exCDelta ⟨((2 * k.val : ℕ) : ZMod 12), false⟩).2.val % 2 = 0) k⟩
    | DihedralGroup.sr k =>
      ⟨CocycleBrace.ofAdd (exCDelta ⟨-(((2 * k.val : ℕ) : ZMod 12)), true⟩),
       (by decide : ∀ k : ZMod 6,
         (exCDelta ⟨-(((2 * k.val : ℕ) : ZMod 12)), true⟩).2.val % 2 = 0) k⟩
  left_inv x := Subtype.ext (CocycleBrace.ext (by
    have h : ∀ v : ExCB, exCIP v = true →
        let g := exCDeltaInv v
        let k : ZMod 6 := ((g.r.val / 2 : ℕ) : ZMod 6)
        (if g.s then exCDelta ⟨-(((2 * (-k).val : ℕ) : ZMod 12)), true⟩
         else exCDelta ⟨((2 * k.val : ℕ) : ZMod 12), false⟩) = v := by decide
    have hx := h x.1.toAdd (beq_iff_eq.mpr x.2)
    dsimp only at hx ⊢
    split_ifs at hx ⊢ <;> exact hx))
  right_inv y := by
    cases y with
    | r k =>
      have h : ∀ k : ZMod 6,
          let g := exCDeltaInv (exCDelta ⟨((2 * k.val : ℕ) : ZMod 12), false⟩)
          (if g.s then DihedralGroup.sr (-((g.r.val / 2 : ℕ) : ZMod 6))
           else DihedralGroup.r ((g.r.val / 2 : ℕ) : ZMod 6)) = DihedralGroup.r k := by decide
      exact h k
    | sr k =>
      have h : ∀ k : ZMod 6,
          let g := exCDeltaInv (exCDelta ⟨-(((2 * k.val : ℕ) : ZMod 12)), true⟩)
          (if g.s then DihedralGroup.sr (-((g.r.val / 2 : ℕ) : ZMod 6))
           else DihedralGroup.r ((g.r.val / 2 : ℕ) : ZMod 6)) = DihedralGroup.sr k := by decide
      exact h k
  map_mul' x y := by
    have hmul : (x * y).1.toAdd =
        exCDelta (exCDeltaInv x.1.toAdd * exCDeltaInv y.1.toAdd) := by
      change (x.1 * y.1).toAdd = _
      simp only [CocycleBrace.toAdd_mul, exCCocycle_apply, exCCocycle_symm_apply]
    have h : ∀ u v : ExCB, exCIP u = true → exCIP v = true →
        let gu := exCDeltaInv u
        let gv := exCDeltaInv v
        let guv := exCDeltaInv (exCDelta (gu * gv))
        let ku : ZMod 6 := ((gu.r.val / 2 : ℕ) : ZMod 6)
        let kv : ZMod 6 := ((gv.r.val / 2 : ℕ) : ZMod 6)
        let kuv : ZMod 6 := ((guv.r.val / 2 : ℕ) : ZMod 6)
        (if guv.s then DihedralGroup.sr (-kuv) else DihedralGroup.r kuv) =
          (if gu.s then DihedralGroup.sr (-ku) else DihedralGroup.r ku) *
          (if gv.s then DihedralGroup.sr (-kv) else DihedralGroup.r kv) := by decide
    simpa only [hmul] using h x.1.toAdd y.1.toAdd (beq_iff_eq.mpr x.2) (beq_iff_eq.mpr y.2)

private lemma not_isNilpotent_of_exCI_le {K : Ideal ExCBrace} (hIK : exCI ≤ K) :
    ¬ Group.IsNilpotent K := fun hnil ↦ by
  let x : K := ⟨CocycleBrace.ofAdd (0, 4), hIK (by rw [mem_exCI_iff]; decide)⟩
  let y : K := ⟨CocycleBrace.ofAdd (0, 6), hIK (by rw [mem_exCI_iff]; decide)⟩
  have hcomm : ⁅y, x⁆ = x := Subtype.ext (CocycleBrace.ext (by
    change (y.1 * x.1 * y.1⁻¹ * x.1⁻¹).toAdd = (0, 4)
    simp only [CocycleBrace.toAdd_mul, CocycleBrace.toAdd_inv, exCCocycle_apply,
      exCCocycle_symm_apply]
    change exCDelta (exCDeltaInv (exCDelta (exCDeltaInv (exCDelta
      (exCDeltaInv (0, 6) * exCDeltaInv (0, 4))) *
      exCDeltaInv (exCDelta (exCDeltaInv (0, 6))⁻¹))) *
      exCDeltaInv (exCDelta (exCDeltaInv (0, 4))⁻¹)) = (0, 4)
    decide))
  have hmem : ∀ n : ℕ, x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup K) n := fun n ↦ by
    induction n with
    | zero => exact Subgroup.mem_top x
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      have hxy : ⁅x, y⁆ ∈ ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup K) n, (⊤ : Subgroup K)⁆ :=
        Subgroup.commutator_mem_commutator ih (Subgroup.mem_top y)
      have hinv : ⁅x, y⁆⁻¹ = x := by rw [commutatorElement_inv, hcomm]
      exact hinv ▸ Subgroup.inv_mem _ hxy
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hx1 : x = 1 := Subgroup.mem_bot.mp (hn ▸ hmem n)
  have h := congrArg (fun z : K ↦ z.1.toAdd) hx1
  change ((0, 4) : ExCB) = (0, 0) at h
  revert h; decide

/-- The multiplicative group $(I, \cdot) \cong \mathrm{Dih}_{12}$ is not nilpotent (L1352). -/
theorem not_isNilpotent_exCI : ¬ Group.IsNilpotent exCI :=
  not_isNilpotent_of_exCI_le le_rfl

/-- $I$ is not centrally nilpotent (L1352). -/
theorem not_isCentrallyNilpotent_exCI : ¬ IsCentrallyNilpotent exCI := fun hcn ↦
  not_isNilpotent_exCI hcn.isNilpotent_mulGroup

/-- `ExCBrace` is not centrally nilpotent (L1352). -/
theorem not_isCentrallyNilpotent_exCBrace : ¬ IsCentrallyNilpotent ExCBrace := fun _ ↦
  not_isCentrallyNilpotent_exCI (instIsCentrallyNilpotentSubtype exCI.toSubbrace)

/-! ### 5. Subideal $\mathrm{Soc}(I)$ Outside All Centrally Nilpotent Ideals (L1352–1353) -/

/-- The subbrace $\mathrm{Soc}(I) \le B$, viewed inside `ExCBrace`. -/
noncomputable def exCSocISubbrace : Subbrace ExCBrace :=
  (socle exCI).toSubbrace.map exCI.subtype

/-- Membership characterization of `exCSocISubbrace` in `ExCBrace`. -/
@[simp, grind =] theorem mem_exCSocISubbrace_iff {x : ExCBrace} :
    x ∈ exCSocISubbrace ↔ x.toAdd.2.val % 4 = 0 := by
  rw [exCSocISubbrace, ← exCSocI_eq_socle, Subbrace.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    refine ⟨⟨x, (by omega : x.toAdd.2.val % 2 = 0)⟩, hx, rfl⟩

/-- $\mathrm{Soc}(I) \le I$ as subbraces of `ExCBrace`. -/
theorem exCSocISubbrace_le_exCI : exCSocISubbrace ≤ exCI.toSubbrace := fun _ hx ↦ by
  rw [mem_exCSocISubbrace_iff] at hx
  rw [Ideal.mem_toSubbrace, mem_exCI_iff]
  omega

/-- $\mathrm{Soc}(I)$ is an ideal of $I$, making $\mathrm{Soc}(I) \trianglelefteq I \trianglelefteq
B$ a subideal of `ExCBrace` of defect $2$ (L1352–1353). -/
theorem isIdeal_exCSocISubbrace_comap_exCI :
    (exCSocISubbrace.comap exCI.subtype).IsIdeal := by
  have heq : exCSocISubbrace.comap exCI.subtype = (socle exCI).toSubbrace := by
    ext x; rw [Subbrace.mem_comap, mem_exCSocISubbrace_iff, ← exCSocI_eq_socle]; rfl
  rw [heq]; exact (socle exCI).isIdeal_toSubbrace

/-- $\mathrm{Soc}(I)$ is NOT an ideal of `ExCBrace` (since $\lambda_\sigma(a) = a + 6b \notin
\mathrm{Soc}(I)$). -/
theorem not_isIdeal_exCSocISubbrace : ¬ exCSocISubbrace.IsIdeal := fun hid ↦ by
  have ha : (CocycleBrace.ofAdd (1, 0) : ExCBrace) ∈ exCSocISubbrace := by
    rw [mem_exCSocISubbrace_iff]; decide
  have hlam : lambdaFun (CocycleBrace.ofAdd (1, 7) : ExCBrace) (CocycleBrace.ofAdd (1, 0)) ∈
      exCSocISubbrace := hid.1.1 _ _ ha
  rw [mem_exCSocISubbrace_iff, exCBrace_lambda_toAdd] at hlam
  revert hlam; decide

/-- $\mathrm{Soc}(I)$ is an abelian subbrace of `ExCBrace` (L1352–1353). -/
theorem isAbelian_exCSocISubbrace : IsAbelian exCSocISubbrace := by
  rw [isAbelian_iff_socle_eq_top, eq_top_iff]
  intro x _
  rw [mem_socle_iff]
  refine ⟨fun y ↦ Subtype.ext (CocycleBrace.ext ?_), fun y ↦ add_comm x y⟩
  change (lambdaFun x.1 y.1).toAdd = y.1.toAdd
  rw [exCBrace_lambda_toAdd]
  exact (by decide : ∀ u v : ExCB, exCSocIP u = true → exCSocIP v = true →
    exCAct (exCDeltaInv u) v = v) x.1.toAdd y.1.toAdd
    (beq_iff_eq.mpr (mem_exCSocISubbrace_iff.mp x.2))
    (beq_iff_eq.mpr (mem_exCSocISubbrace_iff.mp y.2))

/-- Cardinality $|\mathrm{Soc}(I)| = 6$ as a subbrace of `ExCBrace` (L1352–1353). -/
theorem card_exCSocISubbrace : Nat.card exCSocISubbrace = 6 := by
  have e : exCSocISubbrace ≃ {v : ExCB // exCSocIP v = true} :=
    ⟨fun x ↦ ⟨x.1.toAdd, beq_iff_eq.mpr (mem_exCSocISubbrace_iff.mp x.2)⟩,
     fun v ↦ ⟨CocycleBrace.ofAdd v.1, mem_exCSocISubbrace_iff.mpr (beq_iff_eq.mp v.2)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- Every ideal $K$ of `ExCBrace` containing $\mathrm{Soc}(I)$ must contain $I$. -/
theorem exCI_le_of_exCSocISubbrace_le {K : Ideal ExCBrace}
    (hK : exCSocISubbrace ≤ K.toSubbrace) : exCI ≤ K := by
  have ha : (CocycleBrace.ofAdd (1, 0) : ExCBrace) ∈ K :=
    hK (mem_exCSocISubbrace_iff.mpr (by decide))
  have h6b : (CocycleBrace.ofAdd (0, 6) : ExCBrace) ∈ K :=
    (CocycleBrace.ext (by rw [exCBrace_star_toAdd]; decide) :
      star (CocycleBrace.ofAdd (1, 7) : ExCBrace) (CocycleBrace.ofAdd (1, 0)) =
        CocycleBrace.ofAdd (0, 6)) ▸ K.star_mem_left _ ha
  have ha2b : (CocycleBrace.ofAdd (1, 2) : ExCBrace) ∈ K := by
    have htau : CocycleBrace.ofAdd (exCDelta exCTau) ∈ K :=
      (by decide : exCDelta exCTau = (0, 6)).symm ▸ h6b
    exact (by decide : exCDelta (exCSigma * exCTau * exCSigma⁻¹) = (1, 2)) ▸
      exC_mul_conj_mem (h := exCSigma) htau
  have h2b : (CocycleBrace.ofAdd (0, 2) : ExCBrace) ∈ K :=
    (CocycleBrace.ext (by decide) :
      (CocycleBrace.ofAdd (1, 2) : ExCBrace) + -(CocycleBrace.ofAdd (1, 0) : ExCBrace) =
        CocycleBrace.ofAdd (0, 2)) ▸ K.add_mem' ha2b (K.neg_mem' ha)
  exact exCI_le_of_mem_a_twoB ha h2b

/-- No centrally nilpotent ideal of `ExCBrace` contains $\mathrm{Soc}(I)$ (L1352–1353). -/
theorem not_isCentrallyNilpotent_of_exCSocISubbrace_le {K : Ideal ExCBrace}
    (hK : exCSocISubbrace ≤ K.toSubbrace) : ¬ IsCentrallyNilpotent K := fun hcn ↦
  not_isNilpotent_of_exCI_le (exCI_le_of_exCSocISubbrace_le hK) hcn.isNilpotent_mulGroup

/-- **Headline theorem (Section 6, Example `\ref{ex:triv_nosubnilid}`)**: there exists a finite
classical left brace $A$ of order $24$ with an ideal $I \trianglelefteq A$ and an abelian subideal
$S \trianglelefteq I \trianglelefteq A$ of order $6$ that is not contained in any centrally
nilpotent ideal of $A$ (L1323–1353). -/
theorem exists_leftBrace_abelian_subideal_not_le_centrallyNilpotent_ideal :
    ∃ (A : Type) (_ : LeftBrace A) (I : Ideal A) (S : Subbrace A),
      Nat.card A = 24 ∧ S ≤ I.toSubbrace ∧ (S.comap I.subtype).IsIdeal ∧
      IsAbelian S ∧ Nat.card S = 6 ∧
      ∀ K : Ideal A, S ≤ K.toSubbrace → ¬ IsCentrallyNilpotent K :=
  ⟨ExCBrace, inferInstance, exCI, exCSocISubbrace, card_exCBrace, exCSocISubbrace_le_exCI,
    isIdeal_exCSocISubbrace_comap_exCI, isAbelian_exCSocISubbrace, card_exCSocISubbrace,
    fun _ hK ↦ not_isCentrallyNilpotent_of_exCSocISubbrace_le hK⟩

end ExampleC

end Papers.arxiv_2310_07474
