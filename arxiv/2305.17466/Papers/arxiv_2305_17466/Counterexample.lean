module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskiǐ, "Semiring
   identities in the semigroup $B_0$", arXiv:2305.17466v1, https://arxiv.org/abs/2305.17466v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Brandt
public import Papers.arxiv_2305_17466.FiniteBasis

/-!
# Counterexample to Lemma 6(3) and Theorem 1, Brandt Bridge, and Subsemirings of $B_2$

This module provides:
- the multiplicative isomorphism `brandtB2MulEquivBrandtSemigroup` identifying `BrandtB2` with
  the canonical Brandt semigroup `Semigroup.BrandtSemigroup Unit (Fin 2)`;
- uniqueness of the two 4-element subsemirings $B_2 \setminus \{e_{21}\}$ and
  $B_2 \setminus \{e_{12}\}$ of $B_2$ (`brandtB2_four_element_substructures`, `main.tex:84`);
- a 4-element additively idempotent semiring `CounterexampleSemiring` satisfying all axioms in
  `baseAxioms = aiAxioms ∪ Σ` (`satisfies_baseAxioms_counterexampleSemiring`) while falsifying the
  3-variable identity $x + t y^2 + x y^2 \approx x + t y^2$ satisfied by $B_0$;
- Case-2 disproofs (under standard Lean axioms) of the unrestricted form of Lemma 6(3)
  (`\label{isomorphism}`, `main.tex:257–265`) and Theorem 1 (`\label{main}`, `main.tex:91–109`) of
  Vyacheslav Yu. Shaprynskiǐ, *Semiring identities in the semigroup $B_0$* (`arXiv:2305.17466`),
  together with standing-hypothesis non-vacuity witnesses.
-/

public section

universe u

namespace Papers.arxiv_2305_17466

open FirstOrder FirstOrder.Language AddIdempSemiring
open CategoryTheory (Bundled)

/-! ### Multiplicative Isomorphism `BrandtB2 ≃* BrandtSemigroup Unit (Fin 2)` -/

/-- Canonical multiplicative isomorphism between `BrandtB2` and the 5-element Brandt semigroup
`Semigroup.BrandtSemigroup Unit (Fin 2)`. -/
@[expose] def brandtB2MulEquivBrandtSemigroup :
    BrandtB2 ≃* Semigroup.BrandtSemigroup Unit (Fin 2) where
  toFun
    | .zero => 0
    | .e11 => .mk 0 () 0
    | .e12 => .mk 0 () 1
    | .e21 => .mk 1 () 0
    | .e22 => .mk 1 () 1
  invFun
    | .zero => .zero
    | .mk ⟨0, _⟩ () ⟨0, _⟩ => .e11
    | .mk ⟨0, _⟩ () ⟨1, _⟩ => .e12
    | .mk ⟨1, _⟩ () ⟨0, _⟩ => .e21
    | .mk ⟨1, _⟩ () ⟨1, _⟩ => .e22
  left_inv x := by cases x <;> rfl
  right_inv y := by
    cases y with
    | zero => rfl
    | mk i g j => cases g; fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    cases x <;> cases y <;>
      simp only [Semigroup.BrandtSemigroup.zero_mul, Semigroup.BrandtSemigroup.mul_zero,
        Semigroup.BrandtSemigroup.mk_mul_mk] <;> decide

/-! ### Uniqueness of the Two 4-Element Subsemirings of $B_2$ -/

/-- Every 4-element subsemiring of `BrandtB2` is either `BrandtB0.brandtB0Substructure`
($B_2 \setminus \{e_{21}\}$) or `BrandtB0.brandtB0DualSubstructure` ($B_2 \setminus \{e_{12}\}$). -/
theorem brandtB2_four_element_substructures
    (S : addIdempSemiring.Substructure BrandtB2) [Fintype S] (hcard : Fintype.card S = 4) :
    S = BrandtB0.brandtB0Substructure ∨ S = BrandtB0.brandtB0DualSubstructure := by
  classical
  let T : Finset BrandtB2 := Finset.univ.filter (· ∈ S)
  have hTcard : T.card = 4 := by
    rw [← Fintype.card_subtype (· ∈ S)]; exact hcard
  have hcomp : Tᶜ.card = 1 := by rw [Finset.card_compl, BrandtB2.card_eq, hTcard]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp
  have hmem : ∀ y : BrandtB2, y ∈ S ↔ y ≠ x := fun y ↦ by
    have hy : y ∉ Tᶜ ↔ y ∈ T := by simp
    rw [hx, Finset.mem_singleton] at hy; simpa [T] using hy.symm
  have add_mem : ∀ {a b : BrandtB2}, a ∈ S → b ∈ S → a + b ∈ S := fun ha hb ↦ by
    simpa [AddIdempSemiring.coe_substructure_add] using ((⟨_, ha⟩ + ⟨_, hb⟩ : S)).2
  have mul_mem : ∀ {a b : BrandtB2}, a ∈ S → b ∈ S → a * b ∈ S := fun ha hb ↦ by
    simpa [AddIdempSemiring.coe_substructure_mul] using ((⟨_, ha⟩ * ⟨_, hb⟩ : S)).2
  cases x with
  | zero =>
    have h0 : (BrandtB2.e11 + .e22) ∈ S :=
      add_mem ((hmem .e11).mpr (by decide)) ((hmem .e22).mpr (by decide))
    exact ((hmem .zero).mp h0 rfl).elim
  | e11 =>
    have h11 : (BrandtB2.e12 * .e21) ∈ S :=
      mul_mem ((hmem .e12).mpr (by decide)) ((hmem .e21).mpr (by decide))
    exact ((hmem .e11).mp h11 rfl).elim
  | e22 =>
    have h22 : (BrandtB2.e21 * .e12) ∈ S :=
      mul_mem ((hmem .e21).mpr (by decide)) ((hmem .e12).mpr (by decide))
    exact ((hmem .e22).mp h22 rfl).elim
  | e21 => exact Or.inl (FirstOrder.Language.Substructure.ext fun y ↦ hmem y)
  | e12 => exact Or.inr (FirstOrder.Language.Substructure.ext fun y ↦ hmem y)

/-! ### 4-Element Counterexample Semiring Separating $\Sigma$ from $B_0$ -/

/-- A 4-element additively idempotent semiring `{zero, e, a, b}` with lower semilattice
`0 < b < a`, `0 < e` (`e` incomparable to `a, b`) and multiplication `e * e = e`, `a * e = a`,
and all other products `zero`. -/
inductive CounterexampleSemiring : Type
  | zero | e | a | b
  deriving DecidableEq

namespace CounterexampleSemiring

/-- `Fintype` instance on `CounterexampleSemiring`. -/
instance instFintype : Fintype CounterexampleSemiring :=
  ⟨{.zero, .e, .a, .b}, fun x ↦ by cases x <;> simp⟩

/-- `CounterexampleSemiring` is nonempty. -/
instance instNonempty : Nonempty CounterexampleSemiring := ⟨.zero⟩

/-- `CounterexampleSemiring` is nontrivial. -/
instance instNontrivial : Nontrivial CounterexampleSemiring := ⟨.zero, .e, by decide⟩

/-- Cardinality of `CounterexampleSemiring` is `4`. -/
@[simp] theorem card_eq : Fintype.card CounterexampleSemiring = 4 := rfl

/-- Meet addition on `CounterexampleSemiring` for the poset `0 < b < a`, `0 < e`. -/
@[expose] def addOp (x y : CounterexampleSemiring) : CounterexampleSemiring :=
  if x = y then x else if (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) then .b else .zero

/-- Multiplication on `CounterexampleSemiring`: `e * e = e`, `a * e = a`, else `zero`. -/
@[expose] def mulOp : CounterexampleSemiring → CounterexampleSemiring → CounterexampleSemiring
  | .e, .e => .e
  | .a, .e => .a
  | _, _ => .zero

/-- `Mul` instance on `CounterexampleSemiring`. -/
instance instMul : Mul CounterexampleSemiring := ⟨mulOp⟩

/-- `Add` instance on `CounterexampleSemiring`. -/
instance instAdd : Add CounterexampleSemiring := ⟨addOp⟩

/-- Definitional expansion of addition on `CounterexampleSemiring`. -/
@[simp] theorem add_def (x y : CounterexampleSemiring) : x + y = addOp x y := rfl

/-- Definitional expansion of multiplication on `CounterexampleSemiring`. -/
@[simp] theorem mul_def (x y : CounterexampleSemiring) : x * y = mulOp x y := rfl

/-- `AddIdempSemiring` instance on `CounterexampleSemiring`. -/
instance instAddIdempSemiring : AddIdempSemiring CounterexampleSemiring where
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_self x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  left_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl
  right_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

end CounterexampleSemiring

private def evalOptLeftCE (b : Bool) (x y : CounterexampleSemiring) : CounterexampleSemiring :=
  if b then x * y else y
private def evalOptRightCE (b : Bool) (y z : CounterexampleSemiring) : CounterexampleSemiring :=
  if b then y * z else y

private lemma realize_optLeftMul_ce (b : Bool) (x y : addIdempSemiring.Term (Fin 5))
    (v : Fin 5 → CounterexampleSemiring) :
    (optLeftMul b x y).realize v = evalOptLeftCE b (x.realize v) (y.realize v) := by cases b <;> rfl

private lemma realize_optRightMul_ce (b : Bool) (y z : addIdempSemiring.Term (Fin 5))
    (v : Fin 5 → CounterexampleSemiring) :
    (optRightMul b y z).realize v = evalOptRightCE b (y.realize v) (z.realize v) := by
      cases b <;> rfl

private lemma crossing_eval_ce (bx1 bz1 bx2 bz2 : Bool)
    (x₁ y z₁ x₂ z₂ : CounterexampleSemiring) :
    let t₁ := evalOptRightCE bz1 (evalOptLeftCE bx1 x₁ y) z₁
    let t₂ := evalOptRightCE bz2 (evalOptLeftCE bx2 x₂ y) z₂
    let t₃ := evalOptRightCE bz2 (evalOptLeftCE bx1 x₁ y) z₂
    (t₁ + t₂) + t₃ = t₁ + t₂ := by
  have hb_imp : evalOptLeftCE bx1 x₁ y = .b → y = .b := by
    cases bx1 <;> cases x₁ <;> cases y <;> intro h <;> first | rfl | exact absurd h (by decide)
  have hba : evalOptLeftCE bx1 x₁ y = .b → evalOptLeftCE bx2 x₂ y ≠ .a := fun hb ↦ by
    rw [hb_imp hb]; cases bx2 <;> cases x₂ <;> decide
  generalize evalOptLeftCE bx1 x₁ y = u₁ at hba ⊢
  generalize evalOptLeftCE bx2 x₂ y = u₂ at hba ⊢
  cases bz2 with
  | false => cases bz1 <;> cases u₁ <;> cases u₂ <;> cases z₁ <;> rfl
  | true =>
    cases z₂ with
    | e =>
      cases bz1 <;> cases u₁ <;> cases u₂ <;> cases z₁ <;>
        first | rfl | exact (hba rfl rfl).elim
    | zero | a | b =>
      generalize evalOptRightCE bz1 u₁ z₁ = t₁
      cases t₁ <;> cases u₁ <;> cases u₂ <;> rfl

/-- `CounterexampleSemiring` satisfies every equation in `baseAxioms = aiAxioms ∪ Σ`. -/
theorem satisfies_baseAxioms_counterexampleSemiring :
    ∀ eq ∈ baseAxioms, SatisfiesEquation CounterexampleSemiring eq.2.1 eq.2.2 := by
  intro eq heq
  rcases heq with hai | hsig
  · exact satisfies_aiAxioms eq (Finset.mem_coe.mp hai)
  · simp only [sigmaFinEquations_def, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hsig
    rcases hsig with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨⟨bx1, bz1, bx2, bz2⟩, rfl⟩
    · rw [periodicityEq_def]; intro v; simp only [realize_powSuccTerm, Term.realize_var]
      generalize v 0 = x; cases x <;> rfl
    · rw [semigroupEq₁_def]; intro v
      simp only [realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize v 0 = x; generalize v 1 = y; cases x <;> cases y <;> rfl
    · rw [semigroupEq₂_def]; intro v
      simp only [realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize v 0 = x; generalize v 1 = y; cases x <;> cases y <;> rfl
    · rw [squareSummandEq_def]; intro v
      simp only [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize v 0 = x; generalize v 1 = y; cases x <;> cases y <;> rfl
    · rw [squaringEqLeft_def]; intro v
      simp only [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize v 0 = x; generalize v 1 = y; cases x <;> cases y <;> rfl
    · rw [squaringEqRight_def]; intro v
      simp only [realize_addTerm, realize_mulTerm, realize_powSuccTerm, Term.realize_var]
      generalize v 0 = x; generalize v 1 = y; cases x <;> cases y <;> rfl
    · rw [rookMonoidEq_def]; intro v; simp only [realize_addTerm, realize_mulTerm, Term.realize_var]
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; generalize v 3 = t
      cases x <;> cases y <;> cases z <;> cases t <;> rfl
    · rw [crossingFinEquation_def]; intro v
      simp only [realize_addTerm, realize_optRightMul_ce, realize_optLeftMul_ce, Term.realize_var]
      exact crossing_eval_ce bx1 bz1 bx2 bz2 (v 0) (v 1) (v 2) (v 3) (v 4)

/-- Every $\Sigma$-inequality `SigmaLe p q` holds semantically in `CounterexampleSemiring`. -/
theorem satisfies_of_sigmaLe_counterexampleSemiring {α : Type u}
    {p q : addIdempSemiring.Term α} (hpq : SigmaLe p q) :
    SatisfiesEquation CounterexampleSemiring (addTerm p q) p :=
  Derives.sound satisfies_baseAxioms_counterexampleSemiring hpq

/-! ### The 3-Variable Counterexample Identity $x + t y^2 + x y^2 \approx x + t y^2$ -/

/-- The 3-variable term $\mathbf{q} = x + t y^2$ over `Fin 3` (`x = 0`, `t = 1`, `y = 2`). -/
@[expose] def counterexampleQ : addIdempSemiring.Term (Fin 3) :=
  addTerm (.var 0) (mulTerm (.var 1) (powSuccTerm (.var 2) 1))

/-- The 3-variable term $\mathbf{p} = x + t y^2 + x y^2$ over `Fin 3`. -/
@[expose] def counterexampleP : addIdempSemiring.Term (Fin 3) :=
  addTerm counterexampleQ (mulTerm (.var 0) (powSuccTerm (.var 2) 1))

/-- `BrandtB0` satisfies the identity $\mathbf{p} \approx \mathbf{q}$. -/
theorem satisfies_counterexample_brandtB0 :
    SatisfiesEquation BrandtB0 counterexampleP counterexampleQ := by
  intro v
  simp only [counterexampleP, counterexampleQ, realize_addTerm, realize_mulTerm,
    realize_powSuccTerm, Term.realize_var]
  generalize v 0 = x; generalize v 1 = t; generalize v 2 = y
  cases x <;> cases t <;> cases y <;> rfl

private def ceVal : Fin 3 → CounterexampleSemiring
  | 0 => .b
  | 1 => .a
  | 2 => .e

/-- `CounterexampleSemiring` falsifies the identity $\mathbf{p} \approx \mathbf{q}$. -/
theorem not_satisfies_counterexample_counterexampleSemiring :
    ¬ SatisfiesEquation CounterexampleSemiring counterexampleP counterexampleQ := by
  intro h
  have hv := h ceVal
  simp only [counterexampleP, counterexampleQ, realize_addTerm, realize_mulTerm,
    realize_powSuccTerm, Term.realize_var, ceVal] at hv
  exact absurd hv (by decide)

/-- Both `counterexampleP` and `counterexampleQ` have variable set `{0, 1, 2}`. -/
theorem counterexample_varFinset_eq :
    counterexampleP.varFinset = {0, 1, 2} ∧ counterexampleQ.varFinset = {0, 1, 2} := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [Term.varFinset_eq_biUnion_vars, counterexampleP, counterexampleQ,
      Term.wordSupport_addTerm, Term.wordSupport_mulTerm, powSuccTerm_succ, powSuccTerm_zero,
      mem_mulFinset]

private lemma listProd_ne_e12_of_two_e12 (l₁ l₂ l₃ : List BrandtB0) :
    listProd (l₁ ++ [.e12] ++ l₂ ++ [.e12] ++ l₃) (by simp) ≠ .e12 := by
  intro h
  obtain ⟨a₁, a₂, hsplit, h1, h2⟩ := (BrandtB0.listProd_eq_e12_iff _ _).mp h
  have hcount := congrArg (List.count BrandtB0.e12) hsplit
  have h1c : List.count BrandtB0.e12 a₁ = 0 :=
    List.count_eq_zero.mpr fun hm ↦ by cases h1 .e12 hm
  have h2c : List.count BrandtB0.e12 a₂ = 0 :=
    List.count_eq_zero.mpr fun hm ↦ by cases h2 .e12 hm
  simp only [List.count_append, List.count_singleton_self, h1c, h2c] at hcount
  omega

private lemma not_occursBefore_e12_of_sigmaLe_b0 {α : Type*} (v : α → BrandtB0)
    {p : addIdempSemiring.Term α} (hp : p.realize v = .e12) {w : FreeSemigroup α}
    (hw : SigmaLe p w.toTerm) {x y : α} (hx : v x = .e12) (hy : v y = .e12) :
    ¬ OccursBefore w x y := by
  rintro ⟨l₁, l₂, l₃, hsplit⟩
  have hsat := Derives.sound theorem1_soundness_brandtB0 hw v
  simp only [realize_addTerm, hp, FreeSemigroup.realize_toTerm, BrandtB0.lift_eq_listProd] at hsat
  have hmap : w.toList.map v = l₁.map v ++ [.e12] ++ l₂.map v ++ [.e12] ++ l₃.map v := by
    simp [hsplit, hx, hy, List.append_assoc]
  have hne : listProd (w.toList.map v) (by simp) ≠ .e12 := by
    rw [listProd_eq_of_eq hmap (by simp) (by simp)]
    exact listProd_ne_e12_of_two_e12 _ _ _
  have heq : listProd (w.toList.map v) (by simp) = .e12 := by
    generalize listProd (w.toList.map v) (by simp) = z at hsat
    cases z <;> first | rfl | exact absurd hsat (by decide)
  exact hne heq

private def b0RareVal : Fin 3 → BrandtB0 | 0 => .e12 | 1 => .e12 | 2 => .e22

/-- Both `counterexampleP` and `counterexampleQ` have rare-letter set `{0, 1}`. -/
theorem counterexample_rareLetters_eq :
    rareLetters counterexampleP = {0, 1} ∧ rareLetters counterexampleQ = {0, 1} := by
  let w122 : FreeSemigroup (Fin 3) :=
    FreeSemigroup.of 1 * (FreeSemigroup.of 2 * FreeSemigroup.of 2)
  have hw_q : w122 ∈ counterexampleQ.wordSupport := by
    simp [w122, counterexampleQ, Term.wordSupport_addTerm, Term.wordSupport_mulTerm,
      powSuccTerm_succ, powSuccTerm_zero, mem_mulFinset]
  have hw_p : w122 ∈ counterexampleP.wordSupport := by
    simp only [counterexampleP, Term.wordSupport_addTerm, Finset.mem_union]; exact Or.inl hw_q
  have rare_eq : ∀ {p : addIdempSemiring.Term (Fin 3)}, p.varFinset = {0, 1, 2} →
      p.realize b0RareVal = .e12 → w122 ∈ p.wordSupport → rareLetters p = {0, 1} := by
    intro p hvars hval hw
    have h0 : IsRare p 0 := ⟨by simp [hvars],
      fun w hw' ↦ not_occursBefore_e12_of_sigmaLe_b0 b0RareVal hval hw' rfl rfl⟩
    have h1 : IsRare p 1 := ⟨by simp [hvars],
      fun w hw' ↦ not_occursBefore_e12_of_sigmaLe_b0 b0RareVal hval hw' rfl rfl⟩
    have h2 : ¬ IsRare p 2 := fun h ↦ h.2 w122 (sigmaLe_of_mem_wordSupport hw) ⟨[1], [], [], rfl⟩
    ext i; fin_cases i
    · simpa [mem_rareLetters] using h0
    · simpa [mem_rareLetters] using h1
    · simpa [mem_rareLetters] using h2
  exact ⟨rare_eq counterexample_varFinset_eq.1 rfl hw_p,
    rare_eq counterexample_varFinset_eq.2 rfl hw_q⟩

/-- In `counterexampleP`, variable `0` precedes variable `2`. -/
theorem counterexample_precedes_p_0_2 : Precedes counterexampleP 0 2 := by
  let w022 : FreeSemigroup (Fin 3) :=
    FreeSemigroup.of 0 * (FreeSemigroup.of 2 * FreeSemigroup.of 2)
  have hw : w022 ∈ counterexampleP.wordSupport := by
    simp [w022, counterexampleP, Term.wordSupport_addTerm, Term.wordSupport_mulTerm,
      powSuccTerm_succ, powSuccTerm_zero, mem_mulFinset]
  exact Or.inr ⟨w022, sigmaLe_of_mem_wordSupport hw, [], [], [2], rfl⟩

private lemma lift_eq_listProd_ce {α : Type*} (v : α → CounterexampleSemiring)
    (w : FreeSemigroup α) :
    FreeSemigroup.lift v w = listProd (w.toList.map v) (by simp) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rfl
  | ih2 u w' ihu ihw =>
    rw [map_mul, ihu, ihw, ← listProd_append]
    exact listProd_eq_of_eq (by simp) _ _

private lemma listProd_ce_b_cons (c : CounterexampleSemiring) (cs : List CounterexampleSemiring) :
    listProd (.b :: c :: cs) (List.cons_ne_nil .b (c :: cs)) = .zero := by
  rw [listProd_cons_cons]
  generalize listProd (c :: cs) (List.cons_ne_nil c cs) = z
  cases z <;> rfl

private lemma listProd_ce_append_zero (l₁ l₂ : List CounterexampleSemiring) (h₂ : l₂ ≠ [])
    (hz : listProd l₂ h₂ = .zero) :
    listProd (l₁ ++ l₂) (List.append_ne_nil_of_right_ne_nil l₁ h₂) = .zero := by
  cases l₁ with
  | nil => exact (listProd_eq_of_eq (List.nil_append l₂) _ h₂).trans hz
  | cons x xs =>
    rw [listProd_append (x :: xs) l₂ (List.cons_ne_nil x xs) h₂, hz]
    generalize listProd (x :: xs) (List.cons_ne_nil x xs) = z
    cases z <;> rfl

private lemma realize_ceVal_eq_zero_of_occursBefore {w : FreeSemigroup (Fin 3)}
    (hocc : OccursBefore w 0 2) : w.toTerm.realize ceVal = .zero := by
  rcases hocc with ⟨l₁, l₂, l₃, hsplit⟩
  rw [FreeSemigroup.realize_toTerm, lift_eq_listProd_ce]
  let r : List (Fin 3) := l₂ ++ [2] ++ l₃
  have hr : r.map ceVal ≠ [] := by simp [r]
  obtain ⟨c, cs, hrm⟩ := List.exists_cons_of_ne_nil hr
  have hcons : listProd ((0 :: r).map ceVal) (by simp) = .zero :=
    (listProd_eq_of_eq (by simp [ceVal, hrm]) _ _).trans (listProd_ce_b_cons c cs)
  have hmap : w.toList.map ceVal = l₁.map ceVal ++ (0 :: r).map ceVal := by
    simp [hsplit, r, List.append_assoc]
  rw [listProd_eq_of_eq hmap (by simp) (List.append_ne_nil_of_right_ne_nil _ (by simp))]
  exact listProd_ce_append_zero _ _ _ hcons

/-- In `counterexampleQ`, variable `0` does not precede variable `2`. -/
theorem counterexample_not_precedes_q_0_2 : ¬ Precedes counterexampleQ 0 2 := by
  rintro (h02 | ⟨w, hw, hocc⟩)
  · exact absurd h02 (by decide)
  · have hsat := satisfies_of_sigmaLe_counterexampleSemiring hw ceVal
    have hw0 : w.toTerm.realize ceVal = .zero := realize_ceVal_eq_zero_of_occursBefore hocc
    have hq : counterexampleQ.realize ceVal = .b := rfl
    simp only [realize_addTerm, hq, hw0] at hsat
    exact absurd hsat (by decide)

/-! ### Case-2 Disproofs and Non-Vacuity Witnesses -/

/-- Disproof of the unrestricted precedence-invariance assertion: the 3-variable identity
$x + t y^2 + x y^2 \approx x + t y^2$ holds in $B_0$ between two non-degenerate polynomials with
identical variable sets and rare-letter sets, yet their precedence quasiorders differ
($0 \xrightarrow{\mathbf{p}} 2$ while $0 \not\xrightarrow{\mathbf{q}} 2$). -/
theorem lemma6_part3_disproof :
    ∃ p q : addIdempSemiring.Term (Fin 3),
      SatisfiesEquation BrandtB0 p q ∧
      ¬ IsDegenerate p ∧ ¬ IsDegenerate q ∧
      p.varFinset = q.varFinset ∧
      rareLetters p = rareLetters q ∧
      (∃ x ∈ p.varFinset, ∃ y ∈ p.varFinset, Precedes p x y ∧ ¬ Precedes q x y) ∧
      Precedes p ≠ Precedes q := by
  refine ⟨counterexampleP, counterexampleQ, satisfies_counterexample_brandtB0, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [isDegenerate_def, counterexample_rareLetters_eq.1]; decide
  · rw [isDegenerate_def, counterexample_rareLetters_eq.2]; decide
  · exact counterexample_varFinset_eq.1.trans counterexample_varFinset_eq.2.symm
  · exact counterexample_rareLetters_eq.1.trans counterexample_rareLetters_eq.2.symm
  · exact ⟨0, by simp [counterexample_varFinset_eq.1], 2, by simp [counterexample_varFinset_eq.1],
      counterexample_precedes_p_0_2, counterexample_not_precedes_q_0_2⟩
  · exact fun h ↦ counterexample_not_precedes_q_0_2 (h ▸ counterexample_precedes_p_0_2)

/-- Syntactic disproof of the finite-basis claim: the $B_0$-identity
$x + t y^2 + x y^2 \approx x + t y^2$ is not derivable from `baseAxioms = aiAxioms ∪ Σ`. -/
theorem theorem1_disproof_not_derives :
    ∃ p q : addIdempSemiring.Term (Fin 3),
      SatisfiesEquation BrandtB0 p q ∧ ¬ Derives baseAxioms p q :=
  ⟨counterexampleP, counterexampleQ, satisfies_counterexample_brandtB0, fun hd ↦
    not_satisfies_counterexample_counterexampleSemiring
      (Derives.sound satisfies_baseAxioms_counterexampleSemiring hd)⟩

/-- Equational-basis disproof: `baseAxioms = aiAxioms ∪ Σ` is not an equational basis for
`finEqTheory addIdempSemiring BrandtB0`. -/
theorem theorem1_disproof_not_isBasisFor :
    ¬ IsBasisFor baseAxioms (finEqTheory addIdempSemiring BrandtB0) := by
  intro hbasis
  let e : addIdempSemiring.FinEquation := ⟨3, counterexampleP, counterexampleQ⟩
  exact not_satisfies_counterexample_counterexampleSemiring
    (Derives.sound satisfies_baseAxioms_counterexampleSemiring
      (hbasis.2 e satisfies_counterexample_brandtB0))

/-- Variety-separating model disproof: `CounterexampleSemiring` belongs to
`modelsFinEquations baseAxioms` but not to `AddIdempSemiring.variety BrandtB0`. -/
theorem theorem1_disproof_model_separating :
    Bundled.of (c := addIdempSemiring.Structure) CounterexampleSemiring ∈
      modelsFinEquations.{0, 0, 0} baseAxioms ∧
    Bundled.of (c := addIdempSemiring.Structure) CounterexampleSemiring ∉
      AddIdempSemiring.variety BrandtB0 := by
  refine ⟨mem_modelsFinEquations_iff.mpr satisfies_baseAxioms_counterexampleSemiring, fun hmem ↦ ?_⟩
  exact not_satisfies_counterexample_counterexampleSemiring
    ((AddIdempSemiring.mem_variety_iff.mp hmem)
      ⟨3, counterexampleP, counterexampleQ⟩ satisfies_counterexample_brandtB0)

private def b0ChainVal : Fin 2 → BrandtB0
  | 0 => .e12
  | 1 => .e22

/-- Non-vacuity witness inhabiting the standing hypotheses for $B_0$, `CounterexampleSemiring`,
and both the chain and non-chain rare-letter poset regimes. -/
theorem theorem1_standing_hypotheses_nonvacuous :
    Nontrivial BrandtB0 ∧ Fintype.card BrandtB0 = 4 ∧ IsFlatSemiring BrandtB0 ∧
    (∀ e ∈ baseAxioms, SatisfiesEquation BrandtB0 e.2.1 e.2.2) ∧
    Nontrivial CounterexampleSemiring ∧ Fintype.card CounterexampleSemiring = 4 ∧
    (∀ e ∈ baseAxioms, SatisfiesEquation CounterexampleSemiring e.2.1 e.2.2) ∧
    (∃ p : addIdempSemiring.Term (Fin 2),
      ¬ IsDegenerate p ∧ IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ) ∧
    (∃ p q : addIdempSemiring.Term (Fin 3),
      SatisfiesEquation BrandtB0 p q ∧ ¬ IsDegenerate p ∧
      ¬ IsChain (fun a b : RarePoset p ↦ a ≤ b) Set.univ) := by
  refine ⟨inferInstance, BrandtB0.card_eq, inferInstance, theorem1_soundness_brandtB0,
    inferInstance, CounterexampleSemiring.card_eq, satisfies_baseAxioms_counterexampleSemiring,
    ?_, ?_⟩
  · let p2 : addIdempSemiring.Term (Fin 2) := mulTerm (.var 0) (.var 1)
    have hp2_vars : p2.varFinset = {0, 1} := by
      ext i; fin_cases i <;>
        simp [Term.varFinset_eq_biUnion_vars, p2, Term.wordSupport_mulTerm, mem_mulFinset]
    have h0_rare : IsRare p2 0 := ⟨by simp [hp2_vars],
      fun w hw ↦ not_occursBefore_e12_of_sigmaLe_b0 b0ChainVal rfl hw rfl rfl⟩
    have h01 : Precedes p2 0 1 := by
      let w01 : FreeSemigroup (Fin 2) := FreeSemigroup.of 0 * FreeSemigroup.of 1
      have hw01 : w01 ∈ p2.wordSupport := by simp [w01, p2, Term.wordSupport_mulTerm, mem_mulFinset]
      exact Or.inr ⟨w01, sigmaLe_of_mem_wordSupport hw01, [], [], [], rfl⟩
    refine ⟨p2, ?_, fun ⟨a, _⟩ _ ⟨b, _⟩ _ _ ↦ ?_⟩
    · rw [isDegenerate_def]; exact Finset.ne_empty_of_mem (mem_rareLetters.mpr h0_rare)
    · change Precedes p2 a b ∨ Precedes p2 b a
      fin_cases a <;> fin_cases b
      · exact Or.inl (precedes_refl p2 0)
      · exact Or.inl h01
      · exact Or.inr h01
      · exact Or.inl (precedes_refl p2 1)
  · refine ⟨counterexampleP, counterexampleQ, satisfies_counterexample_brandtB0,
      by rw [isDegenerate_def, counterexample_rareLetters_eq.1]; decide, fun hch ↦ ?_⟩
    let r0 : RarePoset counterexampleP := ⟨0, by simp [counterexample_rareLetters_eq.1]⟩
    let r1 : RarePoset counterexampleP := ⟨1, by simp [counterexample_rareLetters_eq.1]⟩
    have hne : r0 ≠ r1 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
    rcases hch (Set.mem_univ r0) (Set.mem_univ r1) hne with
        (h | ⟨w, hw, hocc⟩) | (h | ⟨w, hw, hocc⟩)
    · exact absurd h (by decide)
    · exact not_occursBefore_e12_of_sigmaLe_b0 b0RareVal rfl hw rfl rfl hocc
    · exact absurd h (by decide)
    · exact not_occursBefore_e12_of_sigmaLe_b0 b0RareVal rfl hw rfl rfl hocc

end Papers.arxiv_2305_17466
