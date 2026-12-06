module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03439.ChevalleyCommutator

/-!
# Type-$F_4$ Commutator Table Evaluation and Refutation Engine

This module formalizes the decidable specification, symbolic/all-positive evaluation bridge, and
complex Chevalley-group refutation engine used to verify all 272 commutator formulas of §1.4 and all
272 special-case formulas of §2.2 of Kolesnikov–Polovinkina (`arXiv:2312.03439v1`), as well as the
concrete $F_4$ counterexample for the §1.3 line 2284 typo, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».CommMonomial`, `CommFactorSpec`, `CommFormulaSpec`: decidable
  specifications for commutator factor expressions $x_\gamma(c \cdot \sigma \cdot m(t, u))$.
* `Papers.«arxiv-2312.03439».evalCommFactor`, `evalCommRHS`, `evalCommRHS_allOnes_map_nil`:
  group-valued evaluation in `F4.chevalleyGroup valid_F4 R` over any commutative ring `R`.
* `Papers.«arxiv-2312.03439».expectedF4CommFactors`, `expectedF4CommFactors_false_eq_map`,
  `isExactF4CommFormulaSpec`, `isDisprovableF4CommSpec`: computable canonical commutator factor
  generator, specialization map, and boolean checkers for exact and disprovable formulas.
* `Papers.«arxiv-2312.03439».f4_commutator_eq_evalCommRHS_expected`,
  `f4_commutator_eq_evalCommRHS_of_isExact`,
  `f4_commutator_allOnes_eq_evalCommRHS_of_isExact`: sound verification theorems over arbitrary
  commutative rings `R`.
* `Papers.«arxiv-2312.03439».f4_line2284_counterexample` and
  `exists_complex_ne_evalCommRHS_of_isDisprovable`: complex Chevalley-group refutations in
  `F4.chevalleyGroup valid_F4 ℂ`.

## Source correspondence

* §1.3 (line 2284) and the common commutator-table engine supporting §1.4 and §2.2 of
  `arXiv:2312.03439v1`.

## Formalization Notes

* `f4_line2284_counterexample` exhibits a concrete $F_4$ witness over `ℂ` refuting the §1.3 line
  2284 typo ($x_{r+s}$ in place of $x_{-r-s}$).
* `exists_complex_ne_evalCommRHS_of_isDisprovable` provides uniform complex-group counterexamples
  at $(u, t) = (2, 1)$ for all root-valued formula mismatches in §1.4 and §2.2.
-/

public section

namespace Papers.arxiv_2312_03439

open TauCeti TauCeti.DynkinType

local notation "scDatum" => DynkinType.simplyConnectedRootDatum

/-- Monomial factor in $t$ and $u$ appearing inside a commutator factor $x_\gamma(c \cdot m(t, u))$
for $[x_s(u), x_r(t)]$: `tu` $= t u$, `t2u` $= t^2 u$, `tu2` $= t u^2$. -/
inductive CommMonomial : Type
  | tu
  | t2u
  | tu2
  deriving DecidableEq, Repr

/-- Evaluation of a `CommMonomial` at `(u, t)` (`u` parameter of $x_s(u)$, `t` of $x_r(t)$). -/
def CommMonomial.eval {R : Type*} [CommRing R] : CommMonomial → R → R → R
  | .tu, u, t => t * u
  | .t2u, u, t => t ^ 2 * u
  | .tu2, u, t => t * u ^ 2

@[simp] theorem CommMonomial.eval_tu {R : Type*} [CommRing R] (u t : R) :
    CommMonomial.tu.eval u t = t * u := by rfl

@[simp] theorem CommMonomial.eval_t2u {R : Type*} [CommRing R] (u t : R) :
    CommMonomial.t2u.eval u t = t ^ 2 * u := by rfl

@[simp] theorem CommMonomial.eval_tu2 {R : Type*} [CommRing R] (u t : R) :
    CommMonomial.tu2.eval u t = t * u ^ 2 := by rfl

/-- Specification of a single Chevalley root-subgroup factor
$x_\gamma(c \cdot \sigma \cdot m(t, u))$ with `root` in Table 1 lexicographic order (`Fin 48`:
`0..23` positive, `24..47` negative) and `signs` indexing `Fin 20` (`[]` for `allOnes`). -/
structure CommFactorSpec where
  /-- Root index in Table 1 lexicographic order (`0..23` positive, `24..47` negative). -/
  root : Fin 48
  /-- Monomial in `(u, t)`. -/
  monomial : CommMonomial
  /-- Integer scalar prefactor (`±1` or `±2`). -/
  coeff : ℤ
  /-- Active extraspecial sign indices in `Fin 20` (`[]` in §2.2). -/
  signs : List (Fin 20)
  deriving DecidableEq, Repr

/-- Specification of a single commutator formula entry
$(n): [x_s(u), x_r(t)] = \prod x_{\cdots}$. -/
structure CommFormulaSpec where
  /-- Formula number in the paper (`01..68` or `001..136`). -/
  id : ℕ
  /-- Left root index $s$ in Table 1 lexicographic order (`Fin 48`). -/
  sIdx : Fin 48
  /-- Right root index $r$ in Table 1 lexicographic order (`Fin 48`). -/
  rIdx : Fin 48
  /-- Ordered list of RHS factors. -/
  factors : List CommFactorSpec
  deriving DecidableEq, Repr

/-- Evaluation of a single `CommFactorSpec` in `F4.chevalleyGroup valid_F4 R`. -/
noncomputable def evalCommFactor (s : ExtraspecialSigns) (f : CommFactorSpec)
    {R : Type*} [CommRing R] (u t : R) : F4.chevalleyGroup valid_F4 R :=
  f4SignedRootSubgroup s (f4LexEquiv f.root)
    (((f.coeff * (s.evalList f.signs : ℤ) : ℤ) : R) * f.monomial.eval u t)

/-- Evaluation of a list of `CommFactorSpec` factors as their ordered group product. -/
noncomputable def evalCommRHS (s : ExtraspecialSigns) (fs : List CommFactorSpec)
    {R : Type*} [CommRing R] (u t : R) : F4.chevalleyGroup valid_F4 R :=
  (fs.map fun f ↦ evalCommFactor s f u t).prod

@[simp] theorem evalCommRHS_nil (s : ExtraspecialSigns) {R : Type*} [CommRing R] (u t : R) :
    evalCommRHS s [] u t = 1 := by rfl

@[simp] theorem evalCommRHS_singleton (s : ExtraspecialSigns) (f : CommFactorSpec)
    {R : Type*} [CommRing R] (u t : R) :
    evalCommRHS s [f] u t = evalCommFactor s f u t :=
  mul_one (evalCommFactor s f u t)

@[simp] theorem evalCommRHS_pair (s : ExtraspecialSigns) (f₁ f₂ : CommFactorSpec)
    {R : Type*} [CommRing R] (u t : R) :
    evalCommRHS s [f₁, f₂] u t = evalCommFactor s f₁ u t * evalCommFactor s f₂ u t := by
  simp [evalCommRHS, mul_one]

/-- Computable canonical RHS factor list for `[x_{sIdx}(u), x_{rIdx}(t)]` (`symbolic = true` for
symbolic §1.4 expressions, `false` for all-positive §2.2 expressions). -/
@[expose] def expectedF4CommFactors (symbolic : Bool) (sIdx rIdx : Fin 48) :
    List CommFactorSpec :=
  let α := f4LexEquiv sIdx
  let β := f4LexEquiv rIdx
  match f4AddRoot α β with
  | none => []
  | some γ =>
    let c1 := f4PosStructureConstant α β
    let m1 := coboundaryMask α β
    let signs1 := if symbolic then (List.finRange 20).filter (fun k ↦ m1.getLsbD k.1) else []
    let f1 : CommFactorSpec := ⟨f4LexEquiv.symm γ, .tu, c1, signs1⟩
    match f4AddRoot β γ with
    | some δ =>
      let c2 := -(c1 * f4PosStructureConstant β γ) / 2
      let m2 := m1 ^^^ coboundaryMask β γ
      let signs2 := if symbolic then (List.finRange 20).filter (fun k ↦ m2.getLsbD k.1) else []
      [f1, ⟨f4LexEquiv.symm δ, .t2u, c2, signs2⟩]
    | none =>
      match f4AddRoot α γ with
      | some δ =>
        let c2 := -(c1 * f4PosStructureConstant α γ) / 2
        let m2 := m1 ^^^ coboundaryMask α γ
        let signs2 :=
          if symbolic then (List.finRange 20).filter (fun k ↦ m2.getLsbD k.1) else []
        [f1, ⟨f4LexEquiv.symm δ, .tu2, c2, signs2⟩]
      | none => [f1]

/-- All-positive canonical factors (`symbolic = false`) are obtained from symbolic canonical
factors (`symbolic = true`) by clearing the extraspecial sign lists to `[]`. -/
theorem expectedF4CommFactors_false_eq_map (sIdx rIdx : Fin 48) :
    expectedF4CommFactors false sIdx rIdx =
      (expectedF4CommFactors true sIdx rIdx).map
        (fun f ↦ ⟨f.root, f.monomial, f.coeff, []⟩) := by
  dsimp only [expectedF4CommFactors]
  cases f4AddRoot (f4LexEquiv sIdx) (f4LexEquiv rIdx) with
  | none => rfl
  | some γ =>
    dsimp only
    cases f4AddRoot (f4LexEquiv rIdx) γ with
    | some δ => rfl
    | none =>
      dsimp only
      cases f4AddRoot (f4LexEquiv sIdx) γ <;> rfl

private theorem evalList_allOnes (l : List (Fin 20)) :
    ExtraspecialSigns.allOnes.evalList l = 1 := by
  induction l with
  | nil => simp
  | cons k ks ih => simp [ih]

/-- Evaluating a factor list at `ExtraspecialSigns.allOnes` is unchanged by clearing `signs`. -/
theorem evalCommRHS_allOnes_map_nil (fs : List CommFactorSpec) {R : Type*} [CommRing R]
    (u t : R) :
    evalCommRHS ExtraspecialSigns.allOnes
        (fs.map fun f ↦ ⟨f.root, f.monomial, f.coeff, []⟩) u t =
      evalCommRHS ExtraspecialSigns.allOnes fs u t := by
  simp [evalCommRHS, evalCommFactor, Function.comp_def, evalList_allOnes]

/-- Decidable exactness test for a `CommFormulaSpec`. -/
@[expose] def isExactF4CommFormulaSpec (symbolic : Bool) (spec : CommFormulaSpec) : Bool :=
  (f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome &&
    (spec.factors == expectedF4CommFactors symbolic spec.sIdx spec.rIdx)

/-- Decidable complex-counterexample test covering all root-valued mismatches in §1.4 and §2.2. -/
@[expose] def isDisprovableF4CommSpec (symbolic : Bool) (spec : CommFormulaSpec) : Bool :=
  if (f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome then
    match expectedF4CommFactors symbolic spec.sIdx spec.rIdx, spec.factors with
    | [e1, _], [p1] => p1.root == e1.root
    | [e1, e2], [p1, p2] =>
      (p1 == e1 && p2.root != e2.root) ||
      (p1 == e1 && p2.root == e2.root && p2.signs == e2.signs &&
        (e2.coeff * (match e2.monomial with | .tu => 2 | .t2u => 2 | .tu2 => 4) !=
         p2.coeff * (match p2.monomial with | .tu => 2 | .t2u => 2 | .tu2 => 4)))
    | [e1], [p1] =>
      (p1.root != e1.root) ||
      (p1.root == e1.root && p1.monomial == e1.monomial && p1.signs == e1.signs &&
        p1.coeff != e1.coeff)
    | _, _ => false
  else false

private def smul4 (k : ℤ) (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (k * v.1, k * v.2.1, k * v.2.2.1, k * v.2.2.2)

private def isRoot4 (v : ℤ × ℤ × ℤ × ℤ) : Bool :=
  f4Root4 (candRoot4 v) == v

private def f4NonG2Check (α β : Fin 48) : Bool :=
  match f4AddRoot α β with
  | none => true
  | some γ =>
    let va := f4Root4 α
    let vb := f4Root4 β
    !isRoot4 (add4 (smul4 3 vb) va) &&
    !isRoot4 (add4 vb (smul4 3 va)) &&
    !isRoot4 (add4 (smul4 3 vb) (smul4 2 va)) &&
    !((f4AddRoot β γ).isSome && (f4AddRoot α γ).isSome)

private theorem f4NonG2Check_all : ∀ α β : Fin 48, f4NonG2Check α β = true := by decide

private theorem f4Root4_eq_local (α : Fin 48) :
    f4Root4 α = (f4Root α 0, f4Root α 1, f4Root α 2, f4Root α 3) := by
  fin_cases α <;> rfl

private theorem candRoot4_f4Root4_local (δ : Fin 48) : candRoot4 (f4Root4 δ) = δ := by
  fin_cases δ <;> rfl

private theorem f4_scDatum_root_add_eq {α β γ : Fin 48} (h : f4AddRoot α β = some γ) :
    (scDatum .F4 valid_F4).root (f4RootIndex γ) =
      (scDatum .F4 valid_F4).root (f4RootIndex α) +
        (scDatum .F4 valid_F4).root (f4RootIndex β) := by
  have aux {P₁ P₂ : RootDatum (Fin 48) (Fin 4 → ℤ) (Fin 4 → ℤ)} (hP : P₁ = P₂)
      (a b c : Fin 48) (hc : P₂.root c = P₂.root a + P₂.root b) :
      P₁.root c = P₁.root a + P₁.root b := by subst hP; exact hc
  exact aux (simplyConnectedRootDatum_F4 valid_F4) α β γ ((f4AddRoot_eq_some_iff_root α β γ).mp h)

private theorem f4_scDatum_root_add_notMem {a b : ℤ} {α β : Fin 48}
    (h : isRoot4 (add4 (smul4 a (f4Root4 α)) (smul4 b (f4Root4 β))) = false) :
    a • (scDatum .F4 valid_F4).root (f4RootIndex α) +
      b • (scDatum .F4 valid_F4).root (f4RootIndex β) ∉
        Set.range (scDatum .F4 valid_F4).root := by
  let v := add4 (smul4 a (f4Root4 α)) (smul4 b (f4Root4 β))
  have aux {P₁ P₂ : RootDatum (Fin 48) (Fin 4 → ℤ) (Fin 4 → ℤ)} (hP : P₁ = P₂)
      (hnot : a • P₂.root α + b • P₂.root β ∉ Set.range P₂.root) :
      a • P₁.root α + b • P₁.root β ∉ Set.range P₁.root := by subst hP; exact hnot
  refine aux (simplyConnectedRootDatum_F4 valid_F4) ?_
  rintro ⟨δ, hδ⟩
  have hfv : f4Root4 δ = v := by
    have h0 := congr_fun hδ 0
    have h1 := congr_fun hδ 1
    have h2 := congr_fun hδ 2
    have h3 := congr_fun hδ 3
    simp only [f4SimplyConnectedRootDatum_root, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at h0 h1 h2 h3
    have hv_eq : v =
        (a * f4Root α 0 + b * f4Root β 0, a * f4Root α 1 + b * f4Root β 1,
          a * f4Root α 2 + b * f4Root β 2, a * f4Root α 3 + b * f4Root β 3) := by
      change add4 (smul4 a (f4Root4 α)) (smul4 b (f4Root4 β)) = _
      rw [f4Root4_eq_local α, f4Root4_eq_local β]
      rfl
    rw [hv_eq, f4Root4_eq_local, h0, h1, h2, h3]
  have hir : isRoot4 v = true := by
    simp only [isRoot4, ← hfv, candRoot4_f4Root4_local, beq_self_eq_true]
  exact Bool.false_ne_true (h.symm.trans hir)

private theorem smul4_one (v : ℤ × ℤ × ℤ × ℤ) : smul4 1 v = v := by
  rcases v with ⟨a, b, c, d⟩; simp [smul4]

private theorem f4_scDatum_root_natAdd_notMem {a b : ℕ} {α β : Fin 48}
    (h : isRoot4 (add4 (smul4 (a : ℤ) (f4Root4 α)) (smul4 (b : ℤ) (f4Root4 β))) = false) :
    a • (scDatum .F4 valid_F4).root (f4RootIndex α) +
      b • (scDatum .F4 valid_F4).root (f4RootIndex β) ∉
        Set.range (scDatum .F4 valid_F4).root := by
  have hsmul {m : ℕ} (n : ℕ) (x : Fin m → ℤ) : n • x = (n : ℤ) • x := by ext k; simp
  rw [hsmul, hsmul]
  exact f4_scDatum_root_add_notMem h

private theorem f4_scDatum_root_add_notMem_pair {α β : Fin 48} (h : f4AddRoot α β = none) :
    (scDatum .F4 valid_F4).root (f4RootIndex α) +
      (scDatum .F4 valid_F4).root (f4RootIndex β) ∉
        Set.range (scDatum .F4 valid_F4).root := by
  have aux {P₁ P₂ : RootDatum (Fin 48) (Fin 4 → ℤ) (Fin 4 → ℤ)} (hP : P₁ = P₂)
      (hnot : P₂.root α + P₂.root β ∉ Set.range P₂.root) :
      P₁.root α + P₁.root β ∉ Set.range P₁.root := by subst hP; exact hnot
  exact aux (simplyConnectedRootDatum_F4 valid_F4) ((f4AddRoot_eq_none_iff_root α β).mp h)

private theorem notMem_of_eq {α : Type*} {s : Set α} {x y : α} (h : x = y) (hy : y ∉ s) :
    x ∉ s :=
  h ▸ hy

private theorem int_neg_mul_ediv_two_eq {a u : ℤ} (ha : 2 ∣ a) :
    -(a * u) / 2 = (-a / 2) * u := by
  rcases ha with ⟨q, rfl⟩
  have h1 : -(2 * q * u) = 2 * (-q * u) := by ring
  have h2 : -(2 * q) = 2 * (-q) := by ring
  rw [h1, h2, Int.mul_ediv_cancel_left (-q * u) (by decide),
    Int.mul_ediv_cancel_left (-q) (by decide)]

private theorem f4PosStructureConstant_ne_zero {α β γ : Fin 48} (h : f4AddRoot α β = some γ) :
    f4PosStructureConstant α β ≠ 0 := by
  have habs := abs_f4StructureConstant_of_add_some ExtraspecialSigns.allOnes h
  rw [f4StructureConstant_allOnes] at habs
  intro hz
  rw [hz, abs_zero] at habs
  omega

/-- Master evaluation theorem: for every root pair `(sIdx, rIdx)` whose sum is a root of $F_4$,
`evalCommRHS s (expectedF4CommFactors symbolic sIdx rIdx) u t` equals `[x_s(u), x_r(t)]` over any
commutative ring `R`. -/
theorem f4_commutator_eq_evalCommRHS_expected (symbolic : Bool) (sIdx rIdx : Fin 48)
    (hsum : (f4AddRoot (f4LexEquiv sIdx) (f4LexEquiv rIdx)).isSome = true)
    (s : ExtraspecialSigns) (hs : symbolic = true ∨ s = ExtraspecialSigns.allOnes)
    {R : Type*} [CommRing R] (u t : R) :
    iteratedCommutator
      (f4SignedRootSubgroup s (f4LexEquiv sIdx) u)
      (f4SignedRootSubgroup s (f4LexEquiv rIdx) t) 1 =
      evalCommRHS s (expectedF4CommFactors symbolic sIdx rIdx) u t := by
  let α := f4LexEquiv sIdx
  let β := f4LexEquiv rIdx
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp hsum
  change f4AddRoot α β = some γ at hγ
  have hchk := f4NonG2Check_all α β
  simp only [f4NonG2Check, hγ, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨h3r, h3s⟩, h3r2s⟩, hnotboth⟩
  have hγ_sc := f4_scDatum_root_add_eq hγ
  have hγ_rs : (scDatum .F4 valid_F4).root (f4RootIndex γ) =
      (scDatum .F4 valid_F4).root (f4RootIndex β) +
        (scDatum .F4 valid_F4).root (f4RootIndex α) := hγ_sc.trans (add_comm _ _)
  have h3r_sc : 3 • (scDatum .F4 valid_F4).root (f4RootIndex β) +
      (scDatum .F4 valid_F4).root (f4RootIndex α) ∉
      Set.range (scDatum .F4 valid_F4).root := by
    rw [← one_nsmul ((scDatum .F4 valid_F4).root (f4RootIndex α))]
    exact f4_scDatum_root_natAdd_notMem (a := 3) (b := 1)
      (by rw [Nat.cast_one, smul4_one]; exact h3r)
  have h3s_sc : (scDatum .F4 valid_F4).root (f4RootIndex β) +
      3 • (scDatum .F4 valid_F4).root (f4RootIndex α) ∉
      Set.range (scDatum .F4 valid_F4).root := by
    rw [← one_nsmul ((scDatum .F4 valid_F4).root (f4RootIndex β))]
    exact f4_scDatum_root_natAdd_notMem (a := 1) (b := 3)
      (by rw [Nat.cast_one, smul4_one]; exact h3s)
  have h3r2s_sc : 3 • (scDatum .F4 valid_F4).root (f4RootIndex β) +
      2 • (scDatum .F4 valid_F4).root (f4RootIndex α) ∉
      Set.range (scDatum .F4 valid_F4).root :=
    f4_scDatum_root_natAdd_notMem (a := 3) (b := 2) h3r2s
  have hsign_sr : (signedStructureConstant (f4SignChoice s) (f4RootIndex α)
      (f4RootIndex β) : R) =
      (((f4PosStructureConstant α β *
        (s.evalList (if symbolic then (List.finRange 20).filter
          (fun k ↦ (coboundaryMask α β).getLsbD k.1) else []) : ℤ) : ℤ) : R)) := by
    rw [signedStructureConstant_f4SignChoice, f4StructureConstant_eq_evalMask]
    rcases hs with rfl | rfl
    · simp [ExtraspecialSigns.evalMask_eq_evalList, mul_comm]
    · simp [ExtraspecialSigns.evalMask_allOnes, evalList_allOnes]
  have hsign_prod (q : Fin 48) (hq : q = α ∨ q = β) :
      ((-(signedStructureConstant (f4SignChoice s) (f4RootIndex α) (f4RootIndex β) *
        signedStructureConstant (f4SignChoice s) (f4RootIndex q) (f4RootIndex γ)) /
          2 : ℤ) : R) =
      ((((-(f4PosStructureConstant α β * f4PosStructureConstant q γ) / 2) *
        (s.evalList (if symbolic then (List.finRange 20).filter
          (fun k ↦ (coboundaryMask α β ^^^ coboundaryMask q γ).getLsbD k.1) else []) : ℤ) :
          ℤ) : R)) := by
    rw [signedStructureConstant_f4SignChoice, signedStructureConstant_f4SignChoice,
      f4StructureConstant_eq_evalMask, f4StructureConstant_eq_evalMask]
    have hdvd : 2 ∣ f4PosStructureConstant α β * f4PosStructureConstant q γ := by
      have h1 : f4PosStructureConstant α β =
          signedStructureConstant f4AllOnesSignChoice (f4RootIndex α) (f4RootIndex β) :=
        (signedStructureConstant_f4AllOnesSignChoice α β).symm
      have h2 : f4PosStructureConstant q γ =
          signedStructureConstant f4AllOnesSignChoice (f4RootIndex q) (f4RootIndex γ) :=
        (signedStructureConstant_f4AllOnesSignChoice q γ).symm
      rw [h1, h2]
      rcases hq with rfl | rfl
      · exact two_dvd_signedStructureConstant_mul f4AllOnesSignChoice hγ_sc
      · have hd' := two_dvd_signedStructureConstant_mul f4AllOnesSignChoice hγ_rs
        rw [signedStructureConstant_skew f4AllOnesSignChoice (f4RootIndex α) (f4RootIndex β),
          neg_mul, dvd_neg] at hd'
        exact hd'
    have hmul :
        ((s.evalMask (coboundaryMask α β) : ℤ) * f4PosStructureConstant α β) *
          ((s.evalMask (coboundaryMask q γ) : ℤ) * f4PosStructureConstant q γ) =
        (f4PosStructureConstant α β * f4PosStructureConstant q γ) *
          (s.evalMask (coboundaryMask α β ^^^ coboundaryMask q γ) : ℤ) := by
      rw [ExtraspecialSigns.evalMask_xor, Units.val_mul]; ring
    rw [hmul, int_neg_mul_ediv_two_eq hdvd]
    rcases hs with rfl | rfl
    · simp [ExtraspecialSigns.evalMask_eq_evalList]
    · simp [ExtraspecialSigns.evalMask_allOnes, evalList_allOnes]
  dsimp only [expectedF4CommFactors]
  change iteratedCommutator (f4SignedRootSubgroup s α u) (f4SignedRootSubgroup s β t) 1 = _
  rw [show f4AddRoot (f4LexEquiv sIdx) (f4LexEquiv rIdx) = some γ from hγ]
  dsimp only
  cases hβγ : f4AddRoot β γ with
  | some δ =>
    have hδ_sc := f4_scDatum_root_add_eq hβγ
    have hδ_2rs : (scDatum .F4 valid_F4).root (f4RootIndex δ) =
        2 • (scDatum .F4 valid_F4).root (f4RootIndex β) +
          (scDatum .F4 valid_F4).root (f4RootIndex α) := by
      rw [hδ_sc, hγ_rs]; module
    have hαγ : f4AddRoot α γ = none := by
      cases hαγ' : f4AddRoot α γ with
      | none => rfl
      | some δ' => simp [hβγ, hαγ'] at hnotboth
    have h2s_sc : (scDatum .F4 valid_F4).root (f4RootIndex β) +
        2 • (scDatum .F4 valid_F4).root (f4RootIndex α) ∉
        Set.range (scDatum .F4 valid_F4).root := by
      refine notMem_of_eq ?_ (f4_scDatum_root_add_notMem_pair hαγ)
      rw [hγ_sc]; module
    dsimp only
    rw [evalCommRHS_pair, evalCommFactor, evalCommFactor,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [f4SignedRootSubgroup_comm_case2 s hγ_rs hδ_2rs h3r_sc h2s_sc h3r2s_sc u t,
      hsign_sr, hsign_prod β (Or.inr rfl)]
    simp only [CommMonomial.eval_tu, CommMonomial.eval_t2u]
    dsimp only [α, β]
  | none =>
    have h2r_sc : 2 • (scDatum .F4 valid_F4).root (f4RootIndex β) +
        (scDatum .F4 valid_F4).root (f4RootIndex α) ∉
        Set.range (scDatum .F4 valid_F4).root := by
      refine notMem_of_eq ?_ (f4_scDatum_root_add_notMem_pair hβγ)
      rw [hγ_sc]; module
    dsimp only
    cases hαγ : f4AddRoot α γ with
    | some δ =>
      have hδ_sc := f4_scDatum_root_add_eq hαγ
      have hδ_r2s : (scDatum .F4 valid_F4).root (f4RootIndex δ) =
          (scDatum .F4 valid_F4).root (f4RootIndex β) +
            2 • (scDatum .F4 valid_F4).root (f4RootIndex α) := by
        rw [hδ_sc, hγ_sc]; module
      dsimp only
      rw [evalCommRHS_pair, evalCommFactor, evalCommFactor,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [f4SignedRootSubgroup_comm_case3 s hγ_rs hδ_r2s h3s_sc h2r_sc u t,
        hsign_sr, hsign_prod α (Or.inl rfl)]
      simp only [CommMonomial.eval_tu, CommMonomial.eval_tu2]
      dsimp only [α, β]
    | none =>
      have h2s_sc : (scDatum .F4 valid_F4).root (f4RootIndex β) +
          2 • (scDatum .F4 valid_F4).root (f4RootIndex α) ∉
          Set.range (scDatum .F4 valid_F4).root := by
        refine notMem_of_eq ?_ (f4_scDatum_root_add_notMem_pair hαγ)
        rw [hγ_sc]; module
      dsimp only
      rw [evalCommRHS_singleton, evalCommFactor, Equiv.apply_symm_apply]
      rw [f4SignedRootSubgroup_comm_case1 s hγ_rs h2r_sc h2s_sc u t, hsign_sr]
      simp only [CommMonomial.eval_tu]
      dsimp only [α, β]

/-- Exact verification bridge for §1.4 symbolic commutator formulas over arbitrary commutative
rings `R`. -/
theorem f4_commutator_eq_evalCommRHS_of_isExact (spec : CommFormulaSpec)
    (hex : isExactF4CommFormulaSpec true spec = true) (s : ExtraspecialSigns)
    {R : Type*} [CommRing R] (u t : R) :
    iteratedCommutator
      (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
      (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 =
      evalCommRHS s spec.factors u t := by
  simp only [isExactF4CommFormulaSpec, Bool.and_eq_true, beq_iff_eq] at hex
  rw [hex.2]
  exact f4_commutator_eq_evalCommRHS_expected true spec.sIdx spec.rIdx hex.1 s (Or.inl rfl) u t

/-- Exact verification bridge for §2.2 all-positive commutator formulas over arbitrary commutative
rings `R`. -/
theorem f4_commutator_allOnes_eq_evalCommRHS_of_isExact (spec : CommFormulaSpec)
    (hex : isExactF4CommFormulaSpec false spec = true) {R : Type*} [CommRing R] (u t : R) :
    iteratedCommutator
      (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
      (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 =
      evalCommRHS ExtraspecialSigns.allOnes spec.factors u t := by
  simp only [isExactF4CommFormulaSpec, Bool.and_eq_true, beq_iff_eq] at hex
  rw [hex.2]
  exact f4_commutator_eq_evalCommRHS_expected false spec.sIdx spec.rIdx hex.1
    ExtraspecialSigns.allOnes (Or.inr rfl) u t

/-- Concrete $F_4$ witness over `ℂ` refuting the §1.3 line 2284 typo (`x_{r+s}` vs `x_{-r-s}`)
for $s = d$, $r = c$, $r + s = c + d$, and every `es : ExtraspecialSigns`. -/
theorem f4_line2284_counterexample (es : ExtraspecialSigns) :
    iteratedCommutator
        (f4SignedRootSubgroup es (f4LexEquiv 24) (1 : ℂ))
        (f4SignedRootSubgroup es (f4LexEquiv 25) (1 : ℂ)) 1 =
      f4SignedRootSubgroup es (f4LexEquiv 26) ((-(es.ε₁ : ℤ) : ℂ)) ∧
    iteratedCommutator
        (f4SignedRootSubgroup es (f4LexEquiv 24) (1 : ℂ))
        (f4SignedRootSubgroup es (f4LexEquiv 25) (1 : ℂ)) 1 ≠
      f4SignedRootSubgroup es (f4LexEquiv 2) ((-(es.ε₁ : ℤ) : ℂ)) := by
  have hex : expectedF4CommFactors true 24 25 = [⟨26, .tu, -1, [0]⟩] := by decide
  have heq := f4_commutator_eq_evalCommRHS_expected true 24 25 (by decide) es (Or.inl rfl)
    (1 : ℂ) (1 : ℂ)
  rw [hex, evalCommRHS_singleton, evalCommFactor] at heq
  rw [ExtraspecialSigns.evalList_cons, ExtraspecialSigns.evalList_nil, mul_one] at heq
  have h0 : es.get 0 = es.ε₁ := rfl
  rw [h0] at heq
  simp only [CommMonomial.eval_tu, Int.cast_neg, neg_mul, one_mul, mul_one] at heq
  have hne_coeff : -((es.ε₁ : ℤ) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Int.cast_ne_zero.mpr (Units.ne_zero _))
  refine ⟨heq, ?_⟩
  rw [heq]
  exact f4SignedRootSubgroup_ne_of_ne es (f4LexEquiv.injective.ne (by decide)) hne_coeff

private theorem expectedF4CommFactors_valid (symbolic : Bool) (sIdx rIdx : Fin 48)
    (hsum : (f4AddRoot (f4LexEquiv sIdx) (f4LexEquiv rIdx)).isSome = true) :
    match expectedF4CommFactors symbolic sIdx rIdx with
    | [e1] => e1.coeff ≠ 0
    | [e1, e2] => e1.coeff ≠ 0 ∧ e2.coeff ≠ 0 ∧ e1.root ≠ e2.root
    | _ => False := by
  let α := f4LexEquiv sIdx
  let β := f4LexEquiv rIdx
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp hsum
  change f4AddRoot α β = some γ at hγ
  dsimp only [expectedF4CommFactors]
  rw [show f4AddRoot (f4LexEquiv sIdx) (f4LexEquiv rIdx) = some γ from hγ]
  dsimp only
  have hc1 : f4PosStructureConstant α β ≠ 0 := f4PosStructureConstant_ne_zero hγ
  have hdvd (q : Fin 48) (hq : q = α ∨ q = β) :
      2 ∣ f4PosStructureConstant α β * f4PosStructureConstant q γ := by
    have h1 : f4PosStructureConstant α β =
        signedStructureConstant f4AllOnesSignChoice (f4RootIndex α) (f4RootIndex β) :=
      (signedStructureConstant_f4AllOnesSignChoice α β).symm
    have h2 : f4PosStructureConstant q γ =
        signedStructureConstant f4AllOnesSignChoice (f4RootIndex q) (f4RootIndex γ) :=
      (signedStructureConstant_f4AllOnesSignChoice q γ).symm
    rw [h1, h2]
    rcases hq with rfl | rfl
    · exact two_dvd_signedStructureConstant_mul f4AllOnesSignChoice (f4_scDatum_root_add_eq hγ)
    · have hd' := two_dvd_signedStructureConstant_mul f4AllOnesSignChoice
        ((f4_scDatum_root_add_eq hγ).trans (add_comm _ _))
      rw [signedStructureConstant_skew f4AllOnesSignChoice (f4RootIndex α) (f4RootIndex β),
        neg_mul, dvd_neg] at hd'
      exact hd'
  have root_ne_of_add {q δ : Fin 48} (hq : f4AddRoot q γ = some δ) :
      f4LexEquiv.symm γ ≠ f4LexEquiv.symm δ := by
    intro heq
    have hγδ : γ = δ := f4LexEquiv.symm.injective heq
    subst hγδ
    have hadd := (f4AddRoot_eq_some_iff_root q γ γ).mp hq
    have hqz : f4SimplyConnectedRootDatum.root q = 0 := by
      ext k
      have hk := congr_fun hadd k
      simp only [Pi.add_apply] at hk
      simp only [Pi.zero_apply]
      omega
    exact f4SimplyConnectedRootDatum.ne_zero q hqz
  cases hβγ : f4AddRoot β γ with
  | some δ =>
    have hc2 : f4PosStructureConstant β γ ≠ 0 := f4PosStructureConstant_ne_zero hβγ
    refine ⟨hc1, ?_, root_ne_of_add hβγ⟩
    rcases hdvd β (Or.inr rfl) with ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun hz ↦ by simp [hz, mul_eq_zero, hc1, hc2] at hq
    intro h0
    have hneg : -(2 * q) / 2 = 0 := by rw [← hq]; exact h0
    omega
  | none =>
    cases hαγ : f4AddRoot α γ with
    | some δ =>
      have hc2 : f4PosStructureConstant α γ ≠ 0 := f4PosStructureConstant_ne_zero hαγ
      refine ⟨hc1, ?_, root_ne_of_add hαγ⟩
      rcases hdvd α (Or.inl rfl) with ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun hz ↦ by simp [hz, mul_eq_zero, hc1, hc2] at hq
      intro h0
      have hneg : -(2 * q) / 2 = 0 := by rw [← hq]; exact h0
      omega
    | none => exact hc1

private theorem factorScalar_ne_zero (s : ExtraspecialSigns) (f : CommFactorSpec)
    (hf : f.coeff ≠ 0) :
    (((f.coeff * (s.evalList f.signs : ℤ) : ℤ) : ℂ) * f.monomial.eval 2 1) ≠ 0 := by
  have h1 : (f.coeff * (s.evalList f.signs : ℤ) : ℤ) ≠ 0 := mul_ne_zero hf (Units.ne_zero _)
  have h2 : f.monomial.eval (2 : ℂ) 1 ≠ 0 := by cases f.monomial <;> norm_num
  exact mul_ne_zero (Int.cast_ne_zero.mpr h1) h2

/-- General complex-group disproof engine: any formula in §1.4 or §2.2 flagged by
`isDisprovableF4CommSpec` fails over `F4.chevalleyGroup valid_F4 ℂ` at `(u, t) = (2, 1)`. -/
theorem exists_complex_ne_evalCommRHS_of_isDisprovable
    (symbolic : Bool) (spec : CommFormulaSpec)
    (hbad : isDisprovableF4CommSpec symbolic spec = true)
    (s : ExtraspecialSigns) (hs : symbolic = true ∨ s = ExtraspecialSigns.allOnes) :
    ∃ u t : ℂ,
      iteratedCommutator
        (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
        (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 ≠
        evalCommRHS s spec.factors u t := by
  dsimp only [isDisprovableF4CommSpec] at hbad
  split_ifs at hbad with hsum
  refine ⟨2, 1, fun heq ↦ ?_⟩
  rw [f4_commutator_eq_evalCommRHS_expected symbolic spec.sIdx spec.rIdx hsum s hs] at heq
  have hval := expectedF4CommFactors_valid symbolic spec.sIdx spec.rIdx hsum
  cases hexp : expectedF4CommFactors symbolic spec.sIdx spec.rIdx with
  | nil => simp [hexp] at hval
  | cons e1 rest =>
    cases rest with
    | nil =>
      rw [hexp] at hbad hval heq
      cases hfac : spec.factors with
      | nil => simp [hfac] at hbad
      | cons p1 restp =>
        cases restp with
        | cons _ _ => simp [hfac] at hbad
        | nil =>
          rw [hfac, evalCommRHS_singleton, evalCommRHS_singleton, evalCommFactor, evalCommFactor]
            at heq
          simp only [hfac, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hbad
          rcases hbad with hroot_ne | ⟨⟨⟨hroot_eq, hmon_eq⟩, hsign_eq⟩, hcoeff_ne⟩
          · exact f4SignedRootSubgroup_ne_of_ne s (f4LexEquiv.injective.ne hroot_ne.symm)
              (factorScalar_ne_zero s e1 hval) heq
          · rw [hroot_eq] at heq
            have hsc := f4SignedRootSubgroup_injective s (f4LexEquiv e1.root) ℂ heq
            rw [hmon_eq, hsign_eq] at hsc
            have hmon0 : e1.monomial.eval (2 : ℂ) 1 ≠ 0 := by cases e1.monomial <;> norm_num
            have hs0 : ((s.evalList e1.signs : ℤ) : ℂ) ≠ 0 :=
              Int.cast_ne_zero.mpr (Units.ne_zero _)
            have h1 := mul_right_cancel₀ hmon0 hsc
            push_cast at h1
            have h2 : (e1.coeff : ℂ) = (p1.coeff : ℂ) := mul_right_cancel₀ hs0 h1
            exact hcoeff_ne (Int.cast_injective h2).symm
    | cons e2 rest2 =>
      cases rest2 with
      | cons _ _ => simp [hexp] at hval
      | nil =>
        rw [hexp] at hbad hval heq
        rcases hval with ⟨he1_c, he2_c, h12_ne⟩
        cases hfac : spec.factors with
        | nil => simp [hfac] at hbad
        | cons p1 restp =>
          cases restp with
          | nil =>
            rw [hfac, evalCommRHS_pair, evalCommRHS_singleton, evalCommFactor, evalCommFactor,
              evalCommFactor] at heq
            simp only [hfac, beq_iff_eq] at hbad
            have hmul := congr_arg (fun g ↦
              (f4SignedRootSubgroup s (f4LexEquiv e1.root)
                (((e1.coeff * (s.evalList e1.signs : ℤ) : ℤ) : ℂ) *
                  e1.monomial.eval 2 1))⁻¹ * g) heq
            rw [inv_mul_cancel_left, ← f4SignedRootSubgroup_neg, hbad,
              ← f4SignedRootSubgroup_add] at hmul
            exact f4SignedRootSubgroup_ne_of_ne s (f4LexEquiv.injective.ne h12_ne.symm)
              (factorScalar_ne_zero s e2 he2_c) hmul
          | cons p2 restp2 =>
            cases restp2 with
            | cons _ _ => simp [hfac] at hbad
            | nil =>
              rw [hfac, evalCommRHS_pair, evalCommRHS_pair] at heq
              simp only [hfac, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hbad
              rcases hbad with ⟨hp1, hroot_ne⟩ | ⟨⟨⟨hp1, hp2root⟩, hp2sign⟩, hm_ne⟩
              · rw [hp1] at heq
                have heq2 := mul_left_cancel heq
                rw [evalCommFactor, evalCommFactor] at heq2
                exact f4SignedRootSubgroup_ne_of_ne s (f4LexEquiv.injective.ne hroot_ne.symm)
                  (factorScalar_ne_zero s e2 he2_c) heq2
              · rw [hp1] at heq
                have heq2 := mul_left_cancel heq
                rw [evalCommFactor, evalCommFactor, hp2root] at heq2
                have hsc := f4SignedRootSubgroup_injective s (f4LexEquiv e2.root) ℂ heq2
                have hmon_cast (m : CommMonomial) :
                    m.eval (2 : ℂ) 1 = ((m.eval (2 : ℤ) 1 : ℤ) : ℂ) := by
                  cases m <;> norm_num
                rw [hp2sign, hmon_cast, hmon_cast] at hsc
                have hmon_int (m : CommMonomial) :
                    m.eval (2 : ℤ) 1 = match m with | .tu => 2 | .t2u => 2 | .tu2 => 4 := by
                  cases m <;> rfl
                have hs0 : ((s.evalList e2.signs : ℤ) : ℂ) ≠ 0 :=
                  Int.cast_ne_zero.mpr (Units.ne_zero _)
                have hcast : (((e2.coeff * e2.monomial.eval 2 1 : ℤ) : ℂ) *
                      ((s.evalList e2.signs : ℤ) : ℂ)) =
                    (((p2.coeff * p2.monomial.eval 2 1 : ℤ) : ℂ) *
                      ((s.evalList e2.signs : ℤ) : ℂ)) := by
                  calc
                    _ = (((e2.coeff * (s.evalList e2.signs : ℤ) : ℤ) : ℂ) *
                        ((e2.monomial.eval 2 1 : ℤ) : ℂ)) := by push_cast; ring
                    _ = (((p2.coeff * (s.evalList e2.signs : ℤ) : ℤ) : ℂ) *
                        ((p2.monomial.eval 2 1 : ℤ) : ℂ)) := hsc
                    _ = _ := by push_cast; ring
                have hint := Int.cast_injective (mul_right_cancel₀ hs0 hcast)
                rw [hmon_int, hmon_int] at hint
                exact hm_ne hint

end Papers.arxiv_2312_03439
