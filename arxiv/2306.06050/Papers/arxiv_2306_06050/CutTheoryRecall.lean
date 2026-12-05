module

/-
Source paper attribution (adapted work):
Authors: Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Title: "Branching via Cutting Plane Selection: Improving Hybrid Branching",
arXiv:2306.06050 (v2), https://arxiv.org/abs/2306.06050v2.
Copyright © 2023 Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode; disclaimer of warranties in
Section 5). This Lean 4 file is an AI-generated formalization adapted from the source
preprint; the source authors do not endorse this adaptation (no endorsement).
-/

public import PaperLib.Optimization.GomoryCut.Disjunction
public import PaperLib.Optimization.GomoryCut.Hierarchy
public import PaperLib.Optimization.GomoryCut.Inequality
public import PaperLib.Optimization.GomoryCut.SimplexTableau

/-!
# Cutting-Plane Theory Recall (`arXiv:2306.06050v2`, Sections 1, 3, and 4)

Faithful 1-to-1 recalls and local formalizations of the MILP relaxation, elementary branching
partition (`elementaryBranchPartition_milp`), general-to-standard-form MILP equivalence
(`stdFormOfGeneralMatrix`, `stdFormOfGeneralRhs`, `stdFormOfGeneralIntVars`,
`stdFormOfGeneralObj`, `stdFormOfGeneralProj`, `generalMilp_equiv_stdForm`), primal degeneracy
(`exists_degenerate_bases_same_basicSol_ne_cornerPolyhedron`), cutting-plane hierarchy strict
separations (`cuttingPlaneHierarchy_strict_separations`), GMI derivation, simplex-tableau
separation (`gmiTableauCut_separates_basicSol`), literal weak-GMI tableau formula and dominance
(`weakGmiTableauCutVector`, `weakGmiTableauCut_twoPart_formula`,
`gmiTableauCut_dominates_weakGmiTableauCut`), and Euclidean efficacy theory matched to Sections 1,
3, and 4 of `arXiv:2306.06050v2` under standard Lean axioms. All declarations live strictly in
`namespace Papers.arxiv_2306_06050`.
-/

@[expose] public section
open Set Optimization
open scoped Matrix
namespace Papers.arxiv_2306_06050

/-! ### Section 1: MILP Formulation, Relaxations, and Valid Cuts (`main.tex` L90–188) -/

/-- LP relaxation feasible region `\mathcal{P}` of `\eqref{eq:mip}` (`main.tex` §1, L90–94). -/
abbrev milpLPFeasibleSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (l u : n → EReal) : Set (n → ℝ) :=
  lpRelaxSet A b l u

/-- Mixed-integer feasible region of `\eqref{eq:mip}` (`main.tex` §1, L90–95). -/
abbrev milpFeasibleRegion {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (l u : n → EReal) (J : Set n) : Set (n → ℝ) :=
  milpFeasibleSet A b l u J

/-- Extended-real optimal objective value of `\eqref{eq:mip}` (`main.tex` §1, L90–95). -/
noncomputable abbrev milpOptimalValue {n : Type*} [Fintype n] (c : n → ℝ)
    (S : Set (n → ℝ)) : EReal :=
  milpOptValue c S

/-- LP-relaxation optimal solution `\mathbf{x}^{LP}` of `\eqref{eq:mip}` (`main.tex` §1, L94–95). -/
abbrev IsMILPLPRelaxOptimal {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (l u : n → EReal) (c xStar : n → ℝ) : Prop :=
  IsLPOptimal A b l u c xStar

/-- MILP optimal solution `\mathbf{x}^*` of `\eqref{eq:mip}` (`main.tex` §1, L95). -/
abbrev IsMILPOptimalSolution {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (l u : n → EReal) (J : Set n) (c xStar : n → ℝ) : Prop :=
  IsMILPOptimal A b l u J c xStar

/-- Classical cutting plane preserving all integer-feasible solutions (`main.tex` §1, L186). -/
abbrev IsClassicalCuttingPlane {n : Type*} [Fintype n] (P : Set (n → ℝ)) (J : Set n)
    (α : n → ℝ) (β : ℝ) : Prop :=
  IsClassicalCut P J α β

/-- Optimality-preserving cutting plane valid for `\eqref{eq:mip}` (`main.tex` §1, L185–187). -/
abbrev IsOptimalityPreservingCut {n : Type*} [Fintype n] (P : Set (n → ℝ)) (J : Set n)
    (c α : n → ℝ) (β : ℝ) : Prop :=
  IsValuePreservingCut P J c α β

/-- Linear polyhedral disjunction `\mathcal{D} = \bigcup_i \mathcal{D}_i`
(`main.tex` §3.2, L236–240). -/
abbrev PolyhedralDisjunction {n : Type*} (P : Set (n → ℝ)) (J : Set n) {k : ℕ}
    (D : Fin k → Set (n → ℝ)) : Prop :=
  IsPolyhedralDisjunction P J D

/-- Disjunctive cutting plane derived from a polyhedral disjunction (`main.tex` §3.2, L234–240). -/
abbrev IsDisjunctiveCuttingPlane {n : Type*} [Fintype n] (P : Set (n → ℝ)) (J : Set n)
    (α : n → ℝ) (β : ℝ) : Prop :=
  IsDisjunctiveCut P J α β

/-- Split vector `\boldsymbol{\pi} \in \mathbb{Z}^{|\mathcal{J}|} \times 0^{n-|\mathcal{J}|}`
(`main.tex` §3.2, L363). -/
abbrev SplitVector {n : Type*} (J : Set n) (π : n → ℤ) : Prop :=
  IsSplitVector J π

/-- Left split disjunct `\mathcal{D}_1` in `\eqref{eq:split}` (`main.tex` §3.2, L364–371). -/
abbrev splitDisjunctLeft {n : Type*} [Fintype n] (P : Set (n → ℝ)) (π : n → ℤ)
    (π₀ : ℤ) : Set (n → ℝ) :=
  splitLeft P π π₀

/-- Right split disjunct `\mathcal{D}_2` in `\eqref{eq:split}` (`main.tex` §3.2, L364–372). -/
abbrev splitDisjunctRight {n : Type*} [Fintype n] (P : Set (n → ℝ)) (π : n → ℤ)
    (π₀ : ℤ) : Set (n → ℝ) :=
  splitRight P π π₀

/-- Open split slab `\mathcal{S}` in `\eqref{eq:sset}` (`main.tex` §3.2, L375–378). -/
abbrev splitOpenSlab {n : Type*} [Fintype n] (π : n → ℤ) (π₀ : ℤ) : Set (n → ℝ) :=
  splitOpenSet π π₀

/-- Split cutting plane derived from a split disjunction (`main.tex` §3.2, L381). -/
abbrev IsSplitCuttingPlane {n : Type*} [Fintype n] (P : Set (n → ℝ)) (J : Set n)
    (α : n → ℝ) (β : ℝ) : Prop :=
  IsSplitCut P J α β

/-- Elementary (simple) split vector `\mathbf{e}_j` (`main.tex` §3.2, L381). -/
abbrev elementarySplitVector {n : Type*} [DecidableEq n] (j : n) : n → ℤ :=
  elemSplitVec j

/-- Standard-form equality MILP feasible region `\eqref{eq:mip_equality}`
(`main.tex` §3.2, L487–492). -/
abbrev stdFormMilpFeasibleSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) : Set (n → ℝ) :=
  milpStdFeasibleSet A b J

/-- Augmented constraint matrix `[A | I]` with slack variables (`main.tex` §3.2, L489–492). -/
noncomputable abbrev stdFormSlackMatrix {m n : Type*} (A : Matrix m n ℝ) :
    Matrix m (n ⊕ m) ℝ :=
  slackStdMatrix A

/-- Equivalence between inequality MILP and slack standard form (`main.tex` §3.2, L489–492). -/
abbrev stdFormSlackEquiv {m n : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n) :=
  slackStdFeasibleEquiv A b J

/-- Simplex basis `\mathcal{B}` of a standard-form constraint matrix (`main.tex` §3.2, L494). -/
abbrev SimplexBasis {m n : Type*} (A : Matrix m n ℝ) :=
  Optimization.SimplexBasis A

/-- Corner polyhedron / LP cone `\mathcal{C}(\mathcal{B})` of a simplex basis
(`main.tex` §3.2, L494). -/
abbrev simplexCornerPolyhedron {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) (b : m → ℝ) : Set (n → ℝ) :=
  B.cornerPolyhedron b

/-- Minkowski-gauge intersection cutting plane (`main.tex` §3.2, L584–586). -/
abbrev IsIntersectionCuttingPlane {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) (α : n → ℝ) (β : ℝ) : Prop :=
  IsIntersectionCut A b J α β

/-- GMI cut generated from a primal-feasible basic solution (`main.tex` §3.2, L225–228). -/
abbrev IsBFSGmiCuttingPlane {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) (α : n → ℝ) (β : ℝ) : Prop :=
  IsBFSGmiCut A b J α β

/-- Intersection cut derived from a split closed slab (`main.tex` §3.2, L225–228, L589–716). -/
abbrev IsSplitIntersectionCuttingPlane {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (J : Set n) (α : n → ℝ) (β : ℝ) : Prop :=
  IsSplitIntersectionCut A b J α β

/-- Intersection cut from a convex polyhedral lattice-free set (`main.tex` §3.2, L584–587). -/
abbrev IsPolyhedralIntersectionCuttingPlane {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (J : Set n) (α : n → ℝ) (β : ℝ) : Prop :=
  IsPolyhedralIntersectionCut A b J α β

/-- Individual coefficient of the GMI inequality `\eqref{eq:gomory}`
(`main.tex` §3.3, Definition 1, L723–728). -/
noncomputable abbrev gmiCutCoeff {n : Type*} (J : Set n) (a : n → ℝ) (b : ℝ) (i : n) : ℝ :=
  gmiCoeff J a b i

/-- Coefficient vector of the GMI inequality `\eqref{eq:gomory}` (`main.tex` §3.3, L723–728). -/
noncomputable abbrev gmiCutVector {n : Type*} (J : Set n) (a : n → ℝ) (b : ℝ) : n → ℝ :=
  gmiCutVec J a b

/-- Left-hand side linear form of the GMI inequality `\eqref{eq:gomory}`
(`main.tex` §3.3, L723–728). -/
noncomputable abbrev gmiCutLinearForm {n : Type*} [Fintype n] (J : Set n) (a : n → ℝ) (b : ℝ)
    (x : n → ℝ) : ℝ :=
  gmiCutLhs J a b x

/-- Cutting plane efficacy `\mathtt{eff}(\boldsymbol{\alpha}, \beta, \mathbf{x}^{LP})`
in `\eqref{eq:efficacy}` (`main.tex` §4, L793–796). -/
noncomputable abbrev cuttingPlaneEfficacy {n : Type*} [Fintype n] (α : n → ℝ) (β : ℝ)
    (x : n → ℝ) : ℝ :=
  cutEfficacy α β x

/-- GMI split vector `\boldsymbol{\pi}^G` for tableau row `j` (`main.tex` §3.4, L769–779). -/
noncomputable abbrev gmiTableauSplitVector {m n : Type*} {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) (J : Set n) (j : n) (b : m → ℝ) : n → ℤ :=
  B.gmiSplitVec J j b

/-- Individual coefficient of the weak-GMI inequality `\eqref{eq:weak_gomory}`
(`main.tex` §3.4, L781–785). -/
noncomputable abbrev weakGmiCutCoeff {n : Type*} (a : n → ℝ) (b : ℝ) (i : n) : ℝ :=
  weakGmiCoeff a b i

/-- Coefficient vector of the weak-GMI inequality `\eqref{eq:weak_gomory}`
(`main.tex` §3.4, L781–785). -/
noncomputable abbrev weakGmiCutVector {n : Type*} (a : n → ℝ) (b : ℝ) : n → ℝ :=
  weakGmiCutVec a b

/-- Left-hand side linear form of the weak-GMI inequality `\eqref{eq:weak_gomory}`
(`main.tex` §3.4, L781–785). -/
noncomputable abbrev weakGmiCutLinearForm {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ)
    (x : n → ℝ) : ℝ :=
  weakGmiCutLhs a b x

end Papers.arxiv_2306_06050
end

public section
open Set Optimization
open scoped Matrix
namespace Papers.arxiv_2306_06050

/-- Explicit standard-form constraint matrix on `m' := m ⊕ n ⊕ n` rows and `n' := n ⊕ n ⊕ m'`
columns encoding `A (y⁺ - y⁻) + s_A = b`, lower-bound rows for `l`, and upper-bound rows for `u`
(`main.tex` §3.2, L489–492). -/
noncomputable def stdFormOfGeneralMatrix {m n : Type*} (A : Matrix m n ℝ) (l u : n → EReal) :
    Matrix (m ⊕ n ⊕ n) (n ⊕ n ⊕ (m ⊕ n ⊕ n)) ℝ :=
  let := Classical.propDecidable
  fun r' k ↦ match r', k with
  | .inl r, .inl j => A r j
  | .inl r, .inr (.inl j) => -A r j
  | .inl r, .inr (.inr (.inl s)) => if s = r then 1 else 0
  | .inl _, .inr (.inr (.inr _)) => 0
  | .inr (.inl i), .inl j => if l i = ⊥ ∨ l i = ⊤ then 0 else if j = i then 1 else 0
  | .inr (.inl i), .inr (.inl j) => if l i = ⊥ ∨ l i = ⊤ then 0 else if j = i then -1 else 0
  | .inr (.inl i), .inr (.inr (.inr (.inl s))) =>
      if s = i then (if l i = ⊥ ∨ l i = ⊤ then 1 else -1) else 0
  | .inr (.inl _), .inr (.inr _) => 0
  | .inr (.inr i), .inl j => if u i = ⊥ ∨ u i = ⊤ then 0 else if j = i then 1 else 0
  | .inr (.inr i), .inr (.inl j) => if u i = ⊥ ∨ u i = ⊤ then 0 else if j = i then -1 else 0
  | .inr (.inr i), .inr (.inr (.inr (.inr s))) => if s = i then 1 else 0
  | .inr (.inr _), .inr (.inr _) => 0

/-- Standard-form right-hand side vector for general extended-real MILP bounds `(b, l, u)`
(`main.tex` §3.2, L489–492). -/
noncomputable def stdFormOfGeneralRhs {m n : Type*} (b : m → ℝ) (l u : n → EReal) :
    (m ⊕ n ⊕ n) → ℝ :=
  let := Classical.propDecidable
  fun r' ↦ match r' with
  | .inl r => b r
  | .inr (.inl i) => if l i = ⊥ then 0 else if l i = ⊤ then -1 else (l i).toReal
  | .inr (.inr i) => if u i = ⊤ then 0 else if u i = ⊥ then -1 else (u i).toReal

/-- Integer-constrained coordinate set on `n ⊕ n ⊕ (m ⊕ n ⊕ n)` enforcing integrality on `y⁺` and
`y⁻` for `j ∈ J` and leaving all slack variables continuous (`main.tex` §3.2, L489–492). -/
def stdFormOfGeneralIntVars {m n : Type*} (J : Set n) : Set (n ⊕ n ⊕ (m ⊕ n ⊕ n)) :=
  {k | match k with | .inl j => j ∈ J | .inr (.inl j) => j ∈ J | .inr (.inr _) => False}

/-- Objective vector `(c, -c, 0)` on split nonnegative coordinates `(y⁺, y⁻, s)`
(`main.tex` §3.2, L489–492). -/
def stdFormOfGeneralObj {m n : Type*} (c : n → ℝ) : (n ⊕ n ⊕ (m ⊕ n ⊕ n)) → ℝ :=
  fun k ↦ match k with | .inl j => c j | .inr (.inl j) => -c j | .inr (.inr _) => 0

/-- Coordinate projection `x j = y⁺ j - y⁻ j` from standard-form variables to `n → ℝ`
(`main.tex` §3.2, L489–492). -/
def stdFormOfGeneralProj {m n : Type*} (y : n ⊕ n ⊕ (m ⊕ n ⊕ n) → ℝ) : n → ℝ :=
  fun j ↦ y (.inl j) - y (.inr (.inl j))

/-- Tableau weak-GMI cut vector supported on nonbasic columns `i ∉ B.carrier`
(`main.tex` §3.4, `\eqref{eq:weak_gomory}`, L781–785). -/
noncomputable def weakGmiTableauCutVector {m n : Type*} {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) (j : n) (b : m → ℝ) (i : n) : ℝ := by
  classical
  exact if i ∈ B.carrier then 0 else weakGmiCutCoeff (B.tableauCoeff j) (B.basicSol b j) i

/-- LP relaxation optimal value lower-bounds the MILP optimal value (`main.tex` §1, L103). -/
theorem lpRelaxValue_le_milpOptimalValue {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (l u : n → EReal) (J : Set n) (c : n → ℝ) :
    milpOptimalValue c (milpLPFeasibleSet A b l u) ≤
      milpOptimalValue c (milpFeasibleRegion A b l u J) :=
  milpOptValue_lpRelaxSet_le_milpFeasibleSet A b l u J c

/-- Any LP-optimal solution lower-bounds any MILP-optimal solution (`main.tex` §1, L95, L103). -/
theorem lpOptimal_obj_le_milpOptimal {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {l u : n → EReal} {J : Set n} {c xLP xMILP : n → ℝ}
    (hLP : IsMILPLPRelaxOptimal A b l u c xLP)
    (hMILP : IsMILPOptimalSolution A b l u J c xMILP) : c ⬝ᵥ xLP ≤ c ⬝ᵥ xMILP :=
  lp_obj_le_milp_obj hLP hMILP

/-- An LP-optimal solution satisfying integrality on `J` is MILP-optimal
(`main.tex` §1, L95, L188). -/
theorem lpOptimal_isMILPOptimal_of_mixedInt {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {l u : n → EReal} {J : Set n} {c xStar : n → ℝ}
    (hx : IsMILPLPRelaxOptimal A b l u c xStar) (hint : xStar ∈ mixedIntPoints J) :
    IsMILPOptimalSolution A b l u J c xStar :=
  hx.isMILPOptimal_of_mem_mixedIntPoints hint

/-- Every classical cut is optimality-preserving (`main.tex` §1, L185–186). -/
theorem classicalCut_isOptimalityPreserving {n : Type*} [Fintype n] {P : Set (n → ℝ)}
    {J : Set n} {α : n → ℝ} {β : ℝ} (h : IsClassicalCuttingPlane P J α β) (c : n → ℝ) :
    IsOptimalityPreservingCut P J c α β :=
  h.isValuePreservingCut c

/-- Optimality-preserving cuts strictly generalize classical cuts (`main.tex` §1, L186–187). -/
theorem exists_optimalityPreservingCut_not_classical :
    ∃ (P : Set (Fin 2 → ℝ)) (c α : Fin 2 → ℝ) (β : ℝ),
      Convex ℝ P ∧ IsClosed P ∧ IsOptimalityPreservingCut P univ c α β ∧
        ¬ IsClassicalCuttingPlane P univ α β :=
  exists_isValuePreservingCut_not_isClassicalCut_fin_two

/-- Adding an optimality-preserving cut tightens the dual bound without raising MILP optimum
(`main.tex` §1, L185–188). -/
theorem cutTightenedDualBound_chain {n : Type*} [Fintype n] {P : Set (n → ℝ)} {J : Set n}
    {c α : n → ℝ} {β : ℝ} (h : IsOptimalityPreservingCut P J c α β) :
    milpOptimalValue c P ≤ milpOptimalValue c (P ∩ cutHalfspace α β) ∧
      milpOptimalValue c (P ∩ cutHalfspace α β) ≤
        milpOptimalValue c ((P ∩ cutHalfspace α β) ∩ mixedIntPoints J) ∧
      milpOptimalValue c ((P ∩ cutHalfspace α β) ∩ mixedIntPoints J) =
        milpOptimalValue c (P ∩ mixedIntPoints J) :=
  ⟨milpOptValue_anti inter_subset_left, milpOptValue_anti inter_subset_left, h.milpOptValue_eq⟩

/-- Every disjunctive cut is a classical cutting plane (`main.tex` §3.2, L234–235). -/
theorem disjunctiveCut_isClassical {n : Type*} [Fintype n] {P : Set (n → ℝ)} {J : Set n}
    {α : n → ℝ} {β : ℝ} (h : IsDisjunctiveCuttingPlane P J α β) :
    IsClassicalCuttingPlane P J α β :=
  h.isClassicalCut

/-- Validity of a split disjunction for all MILP-feasible points (`main.tex` §3.2, L374). -/
theorem splitDisjunction_valid_for_milp {n : Type*} [Fintype n] {J : Set n} {π : n → ℤ}
    (hπ : SplitVector J π) (P : Set (n → ℝ)) (π₀ : ℤ) :
    P ∩ mixedIntPoints J ⊆ splitDisjunctLeft P π π₀ ∪ splitDisjunctRight P π π₀ :=
  hπ.inter_mixedIntPoints_subset_splitLeft_union_splitRight P π₀

/-- Complement representation `\mathcal{D}_1 \cup \mathcal{D}_2 = \mathcal{P} \setminus \mathcal{S}`
(`main.tex` §3.2, `\eqref{eq:sset}`, L375–378). -/
theorem splitDisjuncts_union_eq_diff_openSlab {n : Type*} [Fintype n] (P : Set (n → ℝ))
    (π : n → ℤ) (π₀ : ℤ) :
    splitDisjunctLeft P π π₀ ∪ splitDisjunctRight P π π₀ = P \ splitOpenSlab π π₀ :=
  splitLeft_union_splitRight_eq_diff P π π₀

/-- Every split cut on a convex polyhedron is disjunctive (`main.tex` §3.2, L225–228, L381). -/
theorem splitCut_isDisjunctive {n : Type*} [Fintype n] {P : Set (n → ℝ)} {J : Set n}
    {α : n → ℝ} {β : ℝ} (hP : TauCeti.IsConvexPolyhedron P)
    (h : IsSplitCuttingPlane P J α β) : IsDisjunctiveCuttingPlane P J α β :=
  h.isDisjunctiveCut hP

/-- Elementary branching partition of the LP relaxation into `P_down` (`x_i ≤ ⌊x^{LP}_i⌋`) and
`P_up` (`⌈x^{LP}_i⌉ ≤ x_i`) at a fractional integer variable `i ∈ J` (`main.tex` §1, L101–103). -/
theorem elementaryBranchPartition_milp {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) (J : Set n) {i : n} {xLP : n → ℝ}
    (hiJ : i ∈ J) (hfrac : 0 < Int.fract (xLP i)) :
    let P := milpLPFeasibleSet A b l u
    let P_down := splitDisjunctLeft P (elementarySplitVector i) ⌊xLP i⌋
    let P_up := splitDisjunctRight P (elementarySplitVector i) ⌊xLP i⌋
    P_down = P ∩ {x | x i ≤ (⌊xLP i⌋ : ℝ)} ∧
      P_up = P ∩ {x | (⌈xLP i⌉ : ℝ) ≤ x i} ∧
      P_down = milpLPFeasibleSet A b l (Function.update u i (min (u i) ((⌊xLP i⌋ : ℝ) : EReal))) ∧
      P_up = milpLPFeasibleSet A b (Function.update l i (max (l i) ((⌈xLP i⌉ : ℝ) : EReal))) u ∧
      (xLP ∉ P_down ∧ xLP ∉ P_up) ∧
      Disjoint P_down P_up ∧
      milpFeasibleRegion A b l u J ⊆ P_down ∪ P_up ∧
      ∀ c : n → ℝ,
        milpOptimalValue c P ≤ min (milpOptimalValue c P_down) (milpOptimalValue c P_up) ∧
        min (milpOptimalValue c (P_down ∩ mixedIntPoints J))
          (milpOptimalValue c (P_up ∩ mixedIntPoints J)) =
          milpOptimalValue c (milpFeasibleRegion A b l u J) := by
  dsimp only
  have hxnot : xLP i ∉ range (Int.cast : ℤ → ℝ) := fract_pos_iff_notMem_range_intCast.mp hfrac
  have hdown : splitDisjunctLeft (milpLPFeasibleSet A b l u) (elementarySplitVector i) ⌊xLP i⌋ =
      milpLPFeasibleSet A b l u ∩ {x | x i ≤ (⌊xLP i⌋ : ℝ)} :=
    splitLeft_elemSplitVec (milpLPFeasibleSet A b l u) i ⌊xLP i⌋
  have hup : splitDisjunctRight (milpLPFeasibleSet A b l u) (elementarySplitVector i) ⌊xLP i⌋ =
      milpLPFeasibleSet A b l u ∩ {x | (⌈xLP i⌉ : ℝ) ≤ x i} :=
    splitRight_elemSplitVec_floor_eq_ceil (milpLPFeasibleSet A b l u) hxnot
  have hdown_lp : splitDisjunctLeft (milpLPFeasibleSet A b l u)
      (elementarySplitVector i) ⌊xLP i⌋ =
      milpLPFeasibleSet A b l (Function.update u i (min (u i) ((⌊xLP i⌋ : ℝ) : EReal))) := by
    rw [hdown]; ext x; simp only [mem_inter_iff, mem_lpRelaxSet_iff, mem_ofPred_eq]
    refine ⟨fun ⟨⟨hAx, hlu⟩, hle⟩ ↦ ⟨hAx, fun j ↦ ?_⟩, fun ⟨hAx, hlu⟩ ↦ ⟨⟨hAx, fun j ↦ ?_⟩, ?_⟩⟩
    · by_cases hij : j = i
      · subst hij; simpa [Function.update] using ⟨(hlu j).1, (hlu j).2, hle⟩
      · simpa [Function.update, hij] using hlu j
    · by_cases hij : j = i
      · subst hij; have h := hlu j; simp only [Function.update_self, le_min_iff] at h
        exact ⟨h.1, h.2.1⟩
      · have h := hlu j; simp only [Function.update_of_ne hij] at h; exact h
    · have h := hlu i; simp only [Function.update_self, le_min_iff] at h
      exact EReal.coe_le_coe_iff.mp h.2.2
  have hup_lp : splitDisjunctRight (milpLPFeasibleSet A b l u)
      (elementarySplitVector i) ⌊xLP i⌋ =
      milpLPFeasibleSet A b (Function.update l i (max (l i) ((⌈xLP i⌉ : ℝ) : EReal))) u := by
    rw [hup]; ext x; simp only [mem_inter_iff, mem_lpRelaxSet_iff, mem_ofPred_eq]
    refine ⟨fun ⟨⟨hAx, hlu⟩, hge⟩ ↦ ⟨hAx, fun j ↦ ?_⟩, fun ⟨hAx, hlu⟩ ↦ ⟨⟨hAx, fun j ↦ ?_⟩, ?_⟩⟩
    · by_cases hij : j = i
      · subst hij; simpa [Function.update] using ⟨⟨(hlu j).1, hge⟩, (hlu j).2⟩
      · simpa [Function.update, hij] using hlu j
    · by_cases hij : j = i
      · subst hij; have h := hlu j; simp only [Function.update_self, max_le_iff] at h
        exact ⟨h.1.1, h.2⟩
      · have h := hlu j; simp only [Function.update_of_ne hij] at h; exact h
    · have h := hlu i; simp only [Function.update_self, max_le_iff] at h
      exact EReal.coe_le_coe_iff.mp h.1.2
  have hdisj : Disjoint
      (splitDisjunctLeft (milpLPFeasibleSet A b l u) (elementarySplitVector i) ⌊xLP i⌋)
      (splitDisjunctRight (milpLPFeasibleSet A b l u) (elementarySplitVector i) ⌊xLP i⌋) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    rw [hdown] at hx1
    change x ∈ splitRight (milpLPFeasibleSet A b l u) (elemSplitVec i) ⌊xLP i⌋ at hx2
    rw [splitRight_elemSplitVec] at hx2
    simp only [mem_inter_iff, mem_ofPred_eq] at hx1 hx2
    linarith [hx1.2, hx2.2]
  have hcov : milpFeasibleRegion A b l u J ⊆
      splitDisjunctLeft (milpLPFeasibleSet A b l u) (elementarySplitVector i) ⌊xLP i⌋ ∪
        splitDisjunctRight (milpLPFeasibleSet A b l u) (elementarySplitVector i) ⌊xLP i⌋ :=
    splitDisjunction_valid_for_milp (isSplitVector_elemSplitVec hiJ)
      (milpLPFeasibleSet A b l u) ⌊xLP i⌋
  refine ⟨hdown, hup, hdown_lp, hup_lp,
    notMem_splitLeft_and_notMem_splitRight_elemSplitVec_floor _ hxnot, hdisj, hcov, fun c ↦ ?_⟩
  refine ⟨le_min (milpOptValue_anti inter_subset_left) (milpOptValue_anti inter_subset_left), ?_⟩
  have hunion :
      (splitDisjunctLeft (milpLPFeasibleSet A b l u) (elementarySplitVector i) ⌊xLP i⌋ ∩
          mixedIntPoints J) ∪
        (splitDisjunctRight (milpLPFeasibleSet A b l u) (elementarySplitVector i) ⌊xLP i⌋ ∩
          mixedIntPoints J) =
        milpFeasibleRegion A b l u J := by
    refine Subset.antisymm
      (union_subset (inter_subset_inter_left _ inter_subset_left)
        (inter_subset_inter_left _ inter_subset_left)) ?_
    rw [← union_inter_distrib_right]; exact subset_inter hcov inter_subset_right
  rw [← hunion]
  change min (milpOptValue c _) (milpOptValue c _) = milpOptValue c _
  rw [milpOptValue_def, milpOptValue_def, milpOptValue_def, image_union, sInf_union]

/-- Equality of optimal values under slack-variable reformulation (`main.tex` §3.2, L489–492). -/
theorem stdFormSlackOptValue_eq {m n : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (J : Set n) :
    milpOptimalValue (Sum.elim c 0)
        (stdFormMilpFeasibleSet (stdFormSlackMatrix A) b (Sum.inl '' J)) =
      milpOptimalValue c ({x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J) :=
  milpOptValue_slackStdMatrix_sumElim A b c J

/-- Coordinate maps of the slack-variable equivalence `stdFormSlackEquiv`
(`main.tex` §3.2, L489–492). -/
theorem stdFormSlackEquiv_apply_symm {m n : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n)
    (x : ↥({x : n → ℝ | A *ᵥ x ≤ b ∧ ∀ i, 0 ≤ x i} ∩ mixedIntPoints J))
    (z : ↥(stdFormMilpFeasibleSet (stdFormSlackMatrix A) b (Sum.inl '' J))) :
    ((stdFormSlackEquiv A b J x : n ⊕ m → ℝ) = Sum.elim x.1 (b - A *ᵥ x.1)) ∧
      (((stdFormSlackEquiv A b J).symm z : n → ℝ) = fun i ↦ z.1 (Sum.inl i)) :=
  ⟨coe_slackStdFeasibleEquiv_apply A b J x, coe_slackStdFeasibleEquiv_symm_apply A b J z⟩

/-- Definition of `stdFormOfGeneralMatrix` (untagged). -/
theorem stdFormOfGeneralMatrix_def {m n : Type*} (A : Matrix m n ℝ) (l u : n → EReal) :
    stdFormOfGeneralMatrix A l u =
      let := Classical.propDecidable
      fun r' k ↦ match r', k with
      | .inl r, .inl j => A r j
      | .inl r, .inr (.inl j) => -A r j
      | .inl r, .inr (.inr (.inl s)) => if s = r then 1 else 0
      | .inl _, .inr (.inr (.inr _)) => 0
      | .inr (.inl i), .inl j => if l i = ⊥ ∨ l i = ⊤ then 0 else if j = i then 1 else 0
      | .inr (.inl i), .inr (.inl j) => if l i = ⊥ ∨ l i = ⊤ then 0 else if j = i then -1 else 0
      | .inr (.inl i), .inr (.inr (.inr (.inl s))) =>
          if s = i then (if l i = ⊥ ∨ l i = ⊤ then 1 else -1) else 0
      | .inr (.inl _), .inr (.inr _) => 0
      | .inr (.inr i), .inl j => if u i = ⊥ ∨ u i = ⊤ then 0 else if j = i then 1 else 0
      | .inr (.inr i), .inr (.inl j) => if u i = ⊥ ∨ u i = ⊤ then 0 else if j = i then -1 else 0
      | .inr (.inr i), .inr (.inr (.inr (.inr s))) => if s = i then 1 else 0
      | .inr (.inr _), .inr (.inr _) => 0 := by
  unfold stdFormOfGeneralMatrix; rfl

/-- Definition of `stdFormOfGeneralRhs` (untagged). -/
theorem stdFormOfGeneralRhs_def {m n : Type*} (b : m → ℝ) (l u : n → EReal) :
    stdFormOfGeneralRhs b l u =
      let := Classical.propDecidable
      fun r' ↦ match r' with
      | .inl r => b r
      | .inr (.inl i) => if l i = ⊥ then 0 else if l i = ⊤ then -1 else (l i).toReal
      | .inr (.inr i) => if u i = ⊤ then 0 else if u i = ⊥ then -1 else (u i).toReal := by
  unfold stdFormOfGeneralRhs; rfl

/-- Definition of `stdFormOfGeneralIntVars` (untagged). -/
theorem stdFormOfGeneralIntVars_def {m n : Type*} (J : Set n) :
    stdFormOfGeneralIntVars (m := m) J =
      {k | match k with | .inl j => j ∈ J | .inr (.inl j) => j ∈ J | .inr (.inr _) => False} := by
  unfold stdFormOfGeneralIntVars; rfl

/-- Definition of `stdFormOfGeneralObj` (untagged). -/
theorem stdFormOfGeneralObj_def {m n : Type*} (c : n → ℝ) :
    stdFormOfGeneralObj (m := m) c =
      fun k ↦ match k with | .inl j => c j | .inr (.inl j) => -c j | .inr (.inr _) => 0 := by
  unfold stdFormOfGeneralObj; rfl

/-- Definition of `stdFormOfGeneralProj` (untagged). -/
theorem stdFormOfGeneralProj_def {m n : Type*} (y : n ⊕ n ⊕ (m ⊕ n ⊕ n) → ℝ) :
    stdFormOfGeneralProj y = fun j ↦ y (.inl j) - y (.inr (.inl j)) := by
  unfold stdFormOfGeneralProj; rfl

private lemma stdFormOfGeneralMatrix_mulVec_inl {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (l u : n → EReal) (y : n ⊕ n ⊕ (m ⊕ n ⊕ n) → ℝ) (r : m) :
    (stdFormOfGeneralMatrix A l u *ᵥ y) (.inl r) =
      (A *ᵥ stdFormOfGeneralProj y) r + y (.inr (.inr (.inl r))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stdFormOfGeneralMatrix_def,
    stdFormOfGeneralProj_def, zero_mul, Finset.sum_const_zero, add_zero]
  have h1 : (∑ x : n, A r x * y (.inl x)) + ∑ x : n, -A r x * y (.inr (.inl x)) =
      ∑ x : n, A r x * (y (.inl x) - y (.inr (.inl x))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [← add_assoc, h1]; congr 1
  simp [ite_mul, one_mul, zero_mul]

private lemma stdFormOfGeneralMatrix_mulVec_inr_inl {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (l u : n → EReal) (y : n ⊕ n ⊕ (m ⊕ n ⊕ n) → ℝ) (i : n) :
    (stdFormOfGeneralMatrix A l u *ᵥ y) (.inr (.inl i)) =
      if l i = ⊥ ∨ l i = ⊤ then y (.inr (.inr (.inr (.inl i))))
      else stdFormOfGeneralProj y i - y (.inr (.inr (.inr (.inl i)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stdFormOfGeneralMatrix_def,
    stdFormOfGeneralProj_def, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  by_cases hli : l i = ⊥ ∨ l i = ⊤
  · simp [hli, ite_mul, one_mul, zero_mul]
  · simp only [hli, ↓reduceIte, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
    ring

private lemma stdFormOfGeneralMatrix_mulVec_inr_inr {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (l u : n → EReal) (y : n ⊕ n ⊕ (m ⊕ n ⊕ n) → ℝ) (i : n) :
    (stdFormOfGeneralMatrix A l u *ᵥ y) (.inr (.inr i)) =
      if u i = ⊥ ∨ u i = ⊤ then y (.inr (.inr (.inr (.inr i))))
      else stdFormOfGeneralProj y i + y (.inr (.inr (.inr (.inr i)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stdFormOfGeneralMatrix_def,
    stdFormOfGeneralProj_def, zero_mul, Finset.sum_const_zero, zero_add]
  by_cases hui : u i = ⊥ ∨ u i = ⊤
  · simp [hui, ite_mul, one_mul, zero_mul]
  · simp only [hui, ↓reduceIte, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
    ring

private lemma stdFormOfGeneralObj_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (c : n → ℝ) (y : n ⊕ n ⊕ (m ⊕ n ⊕ n) → ℝ) :
    stdFormOfGeneralObj (m := m) c ⬝ᵥ y = c ⬝ᵥ stdFormOfGeneralProj y := by
  simp only [dotProduct, Fintype.sum_sum_type, stdFormOfGeneralObj_def, stdFormOfGeneralProj_def,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def stdFormOfGeneralLift {m n : Type*} (A : Matrix m n ℝ) (b : m → ℝ)
    (l u : n → EReal) [Fintype n] (x : n → ℝ) :
    (n ⊕ n ⊕ (m ⊕ n ⊕ n)) → ℝ := by
  classical
  exact fun k ↦ match k with
  | .inl j => max (x j) 0
  | .inr (.inl j) => max (-x j) 0
  | .inr (.inr (.inl r)) => b r - (A *ᵥ x) r
  | .inr (.inr (.inr (.inl i))) => if l i = ⊥ ∨ l i = ⊤ then 0 else x i - (l i).toReal
  | .inr (.inr (.inr (.inr i))) => if u i = ⊥ ∨ u i = ⊤ then 0 else (u i).toReal - x i

private lemma stdFormOfGeneralProj_lift {m n : Type*} (A : Matrix m n ℝ) (b : m → ℝ)
    (l u : n → EReal) [Fintype n] (x : n → ℝ) :
    stdFormOfGeneralProj (stdFormOfGeneralLift A b l u x) = x := by
  ext j
  simp only [stdFormOfGeneralProj_def, stdFormOfGeneralLift]
  rcases le_total 0 (x j) with hj | hj <;>
    [rw [max_eq_left hj, max_eq_right (by linarith), sub_zero];
     rw [max_eq_right hj, max_eq_left (by linarith), zero_sub, neg_neg]]

private lemma stdFormOfGeneralLift_isPrimalFeasible {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u : n → EReal}
    {x : n → ℝ} (hx : x ∈ milpLPFeasibleSet A b l u) :
    LinearProgramming.IsPrimalFeasible (stdFormOfGeneralMatrix A l u)
      (stdFormOfGeneralRhs b l u) (stdFormOfGeneralLift A b l u x) := by
  classical
  rw [mem_lpRelaxSet_iff] at hx
  rw [LinearProgramming.isPrimalFeasible_iff]
  have hproj := stdFormOfGeneralProj_lift A b l u x
  refine ⟨?_, ?_⟩
  · ext (r | i | i)
    · rw [stdFormOfGeneralMatrix_mulVec_inl, hproj]
      simp [stdFormOfGeneralRhs_def, stdFormOfGeneralLift]
    · rw [stdFormOfGeneralMatrix_mulVec_inr_inl, hproj]
      cases hli : l i with
      | bot => simp [stdFormOfGeneralRhs_def, stdFormOfGeneralLift, hli]
      | top => exact absurd (top_le_iff.mp (hli ▸ (hx.2 i).1)) (EReal.coe_ne_top _)
      | coe r =>
        simp [stdFormOfGeneralRhs_def, stdFormOfGeneralLift, hli, EReal.coe_ne_bot,
          EReal.coe_ne_top]
    · rw [stdFormOfGeneralMatrix_mulVec_inr_inr, hproj]
      cases hui : u i with
      | top => simp [stdFormOfGeneralRhs_def, stdFormOfGeneralLift, hui]
      | bot => exact absurd (le_bot_iff.mp (hui ▸ (hx.2 i).2)) (EReal.coe_ne_bot _)
      | coe r =>
        simp [stdFormOfGeneralRhs_def, stdFormOfGeneralLift, hui, EReal.coe_ne_bot,
          EReal.coe_ne_top]
  · rintro (j | j | (r | i | i))
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact sub_nonneg.mpr (hx.1 r)
    · cases hli : l i with
      | bot => simp [stdFormOfGeneralLift, hli]
      | top => exact absurd (top_le_iff.mp (hli ▸ (hx.2 i).1)) (EReal.coe_ne_top _)
      | coe r =>
        have hnot : ¬ (l i = ⊥ ∨ l i = ⊤) := by
          simp [hli, EReal.coe_ne_bot, EReal.coe_ne_top]
        have hle : r ≤ x i := EReal.coe_le_coe_iff.mp (hli ▸ (hx.2 i).1)
        simpa [stdFormOfGeneralLift, hli, hnot] using sub_nonneg.mpr hle
    · cases hui : u i with
      | top => simp [stdFormOfGeneralLift, hui]
      | bot => exact absurd (le_bot_iff.mp (hui ▸ (hx.2 i).2)) (EReal.coe_ne_bot _)
      | coe r =>
        have hnot : ¬ (u i = ⊥ ∨ u i = ⊤) := by
          simp [hui, EReal.coe_ne_bot, EReal.coe_ne_top]
        have hle : x i ≤ r := EReal.coe_le_coe_iff.mp (hui ▸ (hx.2 i).2)
        simpa [stdFormOfGeneralLift, hui, hnot] using sub_nonneg.mpr hle

/-- Exact equivalence between an arbitrary extended-real bounded MILP `\eqref{eq:mip}` and its
explicit standard-form equality MILP reformulation for all `l, u : n → EReal`
(`main.tex` §3.2, L489–492). -/
theorem generalMilp_equiv_stdForm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (l u : n → EReal) (J : Set n) (c : n → ℝ) :
    let A' := stdFormOfGeneralMatrix A l u
    let b' := stdFormOfGeneralRhs b l u
    let J' := stdFormOfGeneralIntVars (m := m) J
    let c' := stdFormOfGeneralObj (m := m) c
    let proj := stdFormOfGeneralProj (m := m) (n := n)
    (∀ y, LinearProgramming.IsPrimalFeasible A' b' y → proj y ∈ milpLPFeasibleSet A b l u) ∧
      (∀ y, y ∈ stdFormMilpFeasibleSet A' b' J' → proj y ∈ milpFeasibleRegion A b l u J) ∧
      (∀ x ∈ milpLPFeasibleSet A b l u, ∃ y,
        LinearProgramming.IsPrimalFeasible A' b' y ∧ proj y = x ∧ c' ⬝ᵥ y = c ⬝ᵥ x) ∧
      (∀ x ∈ milpFeasibleRegion A b l u J, ∃ y ∈ stdFormMilpFeasibleSet A' b' J',
        proj y = x ∧ c' ⬝ᵥ y = c ⬝ᵥ x) ∧
      (∀ y, c' ⬝ᵥ y = c ⬝ᵥ proj y) ∧
      milpOptimalValue c' {y | LinearProgramming.IsPrimalFeasible A' b' y} =
        milpOptimalValue c (milpLPFeasibleSet A b l u) ∧
      milpOptimalValue c' (stdFormMilpFeasibleSet A' b' J') =
        milpOptimalValue c (milpFeasibleRegion A b l u J) := by
  classical
  dsimp only
  set A' := stdFormOfGeneralMatrix A l u
  set b' := stdFormOfGeneralRhs b l u
  set J' := stdFormOfGeneralIntVars (m := m) J
  set c' := stdFormOfGeneralObj (m := m) c
  set proj := stdFormOfGeneralProj (m := m) (n := n)
  have hfwd_lp : ∀ y, LinearProgramming.IsPrimalFeasible A' b' y →
      proj y ∈ milpLPFeasibleSet A b l u := by
    intro y hy
    rw [LinearProgramming.isPrimalFeasible_iff] at hy
    rw [mem_lpRelaxSet_iff]
    refine ⟨fun r ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · have hr := congrFun hy.1 (.inl r)
      rw [stdFormOfGeneralMatrix_mulVec_inl] at hr
      have hb : b' (.inl r) = b r := by simp [b', stdFormOfGeneralRhs_def]
      linarith [hy.2 (.inr (.inr (.inl r)))]
    · have hi := congrFun hy.1 (.inr (.inl i))
      rw [stdFormOfGeneralMatrix_mulVec_inr_inl] at hi
      have hnn := hy.2 (.inr (.inr (.inr (.inl i))))
      cases hli : l i with
      | bot => exact bot_le
      | top =>
        have hbot : b' (.inr (.inl i)) = -1 := by simp [b', stdFormOfGeneralRhs_def, hli]
        simp only [hli, or_true, ↓reduceIte] at hi
        linarith
      | coe r =>
        have hcoe : b' (.inr (.inl i)) = r := by
          simp [b', stdFormOfGeneralRhs_def, hli, EReal.coe_ne_bot, EReal.coe_ne_top]
        have hnot : ¬ (l i = ⊥ ∨ l i = ⊤) := by
          simp [hli, EReal.coe_ne_bot, EReal.coe_ne_top]
        simp only [hnot, ↓reduceIte] at hi
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    · have hi := congrFun hy.1 (.inr (.inr i))
      rw [stdFormOfGeneralMatrix_mulVec_inr_inr] at hi
      have hnn := hy.2 (.inr (.inr (.inr (.inr i))))
      cases hui : u i with
      | top => exact le_top
      | bot =>
        have hbot : b' (.inr (.inr i)) = -1 := by simp [b', stdFormOfGeneralRhs_def, hui]
        simp only [hui, true_or, ↓reduceIte] at hi
        linarith
      | coe r =>
        have hcoe : b' (.inr (.inr i)) = r := by
          simp [b', stdFormOfGeneralRhs_def, hui, EReal.coe_ne_bot, EReal.coe_ne_top]
        have hnot : ¬ (u i = ⊥ ∨ u i = ⊤) := by
          simp [hui, EReal.coe_ne_bot, EReal.coe_ne_top]
        simp only [hnot, ↓reduceIte] at hi
        exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hfwd_milp : ∀ y, y ∈ stdFormMilpFeasibleSet A' b' J' →
      proj y ∈ milpFeasibleRegion A b l u J := by
    intro y hy
    rcases mem_milpStdFeasibleSet_iff.mp hy with ⟨hfeas, hyJ⟩
    refine mem_milpFeasibleSet_iff.mpr ⟨hfwd_lp y hfeas, mem_mixedIntPoints_iff.mpr fun j hj ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := mem_mixedIntPoints_iff.mp hyJ (.inl j)
      (by simp [J', stdFormOfGeneralIntVars_def, hj])
    obtain ⟨z₂, hz₂⟩ := mem_mixedIntPoints_iff.mp hyJ (.inr (.inl j))
      (by simp [J', stdFormOfGeneralIntVars_def, hj])
    refine ⟨z₁ - z₂, ?_⟩
    simp [proj, stdFormOfGeneralProj_def, ← hz₁, ← hz₂]
  have hbwd_lp : ∀ x ∈ milpLPFeasibleSet A b l u, ∃ y,
      LinearProgramming.IsPrimalFeasible A' b' y ∧ proj y = x ∧ c' ⬝ᵥ y = c ⬝ᵥ x := by
    intro x hx
    have hproj := stdFormOfGeneralProj_lift A b l u x
    exact ⟨stdFormOfGeneralLift A b l u x, stdFormOfGeneralLift_isPrimalFeasible hx,
      hproj, by rw [stdFormOfGeneralObj_dotProduct, hproj]⟩
  have hbwd_milp : ∀ x ∈ milpFeasibleRegion A b l u J, ∃ y ∈ stdFormMilpFeasibleSet A' b' J',
      proj y = x ∧ c' ⬝ᵥ y = c ⬝ᵥ x := by
    intro x hx
    rcases mem_milpFeasibleSet_iff.mp hx with ⟨hx_lp, hxJ⟩
    have hproj := stdFormOfGeneralProj_lift A b l u x
    refine ⟨stdFormOfGeneralLift A b l u x, mem_milpStdFeasibleSet_iff.mpr
        ⟨stdFormOfGeneralLift_isPrimalFeasible hx_lp, mem_mixedIntPoints_iff.mpr ?_⟩,
      hproj, by rw [stdFormOfGeneralObj_dotProduct, hproj]⟩
    rintro (j | j | _) hj
    · obtain ⟨z, hz⟩ :=
      mem_mixedIntPoints_iff.mp hxJ j (by simpa [J', stdFormOfGeneralIntVars_def] using hj)
      refine ⟨max z 0, ?_⟩
      simp [stdFormOfGeneralLift, ← hz]
    · obtain ⟨z, hz⟩ :=
      mem_mixedIntPoints_iff.mp hxJ j (by simpa [J', stdFormOfGeneralIntVars_def] using hj)
      refine ⟨max (-z) 0, ?_⟩
      simp [stdFormOfGeneralLift, ← hz]
    · simp [J', stdFormOfGeneralIntVars_def] at hj
  have hobj : ∀ y, c' ⬝ᵥ y = c ⬝ᵥ proj y := fun y ↦ stdFormOfGeneralObj_dotProduct c y
  have hopt_lp : milpOptimalValue c' {y | LinearProgramming.IsPrimalFeasible A' b' y} =
      milpOptimalValue c (milpLPFeasibleSet A b l u) := by
    change milpOptValue c' {y | LinearProgramming.IsPrimalFeasible A' b' y} =
      milpOptValue c (milpLPFeasibleSet A b l u)
    rw [milpOptValue_def, milpOptValue_def]; congr 1; ext v; simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨proj y, hfwd_lp y hy, by rw [hobj y]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, _, hcy⟩ := hbwd_lp x hx
      exact ⟨y, hy, by rw [hcy]⟩
  have hopt_milp : milpOptimalValue c' (stdFormMilpFeasibleSet A' b' J') =
      milpOptimalValue c (milpFeasibleRegion A b l u J) := by
    change milpOptValue c' (stdFormMilpFeasibleSet A' b' J') =
      milpOptValue c (milpFeasibleRegion A b l u J)
    rw [milpOptValue_def, milpOptValue_def]; congr 1; ext v; simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨proj y, hfwd_milp y hy, by rw [hobj y]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, _, hcy⟩ := hbwd_milp x hx
      exact ⟨y, hy, by rw [hcy]⟩
  exact ⟨hfwd_lp, hfwd_milp, hbwd_lp, hbwd_milp, hobj, hopt_lp, hopt_milp⟩

/-- Every simplex basis has cardinality `|\mathcal{B}| = m` (`main.tex` §3.2, L494). -/
theorem simplexBasis_card_eq {m n : Type*} [Fintype m] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) : B.carrier.card = Fintype.card m :=
  B.card_carrier

/-- Conic ray representation of `\mathcal{C}(\mathcal{B})` (`main.tex` §3.2, L494, Fig. 4). -/
theorem simplexCornerPolyhedron_conic_rep {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) (b : m → ℝ) :
    simplexCornerPolyhedron B b =
      {y | ∃ c : n → ℝ, (∀ i, i ∉ B.carrier → 0 ≤ c i) ∧
        y = B.basicSol b + ∑ i : n, c i • B.cornerRay i} :=
  B.cornerPolyhedron_eq_setOf_exists_nonneg_sum_cornerRay b

/-- Existence of primal-feasible and primal-infeasible simplex bases on the same LP
(`main.tex` §3.2, Fig. 4, L580). -/
theorem exists_feasible_and_infeasible_simplexBasis :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (B_feas B_infeas : Optimization.SimplexBasis A),
      LinearProgramming.IsPrimalFeasible A b (B_feas.basicSol b) ∧
        ¬ LinearProgramming.IsPrimalFeasible A b (B_infeas.basicSol b) :=
  exists_feasible_and_infeasible_simplexBasis_fin_two

/-- Primal degeneracy witness (`main.tex` §3.2, L494): two distinct simplex bases `B₁ ≠ B₂`
inducing the same feasible basic solution and LP extreme point, yet strictly distinct corner
polyhedra `simplexCornerPolyhedron B₁ b ≠ simplexCornerPolyhedron B₂ b`. -/
theorem exists_degenerate_bases_same_basicSol_ne_cornerPolyhedron :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 2 → ℝ)
      (B₁ B₂ : Optimization.SimplexBasis A),
      B₁ ≠ B₂ ∧
        LinearProgramming.IsPrimalFeasible A b (B₁.basicSol b) ∧
        B₁.basicSol b = B₂.basicSol b ∧
        B₁.basicSol b ∈ ({x | LinearProgramming.IsPrimalFeasible A b x}).extremePoints ℝ ∧
        (![1, -1, 1, 0] : Fin 4 → ℝ) ∈ simplexCornerPolyhedron B₁ b ∧
        (![1, -1, 1, 0] : Fin 4 → ℝ) ∉ simplexCornerPolyhedron B₂ b ∧
        simplexCornerPolyhedron B₁ b ≠ simplexCornerPolyhedron B₂ b ∧
        (stdFormMilpFeasibleSet A b univ).Nonempty := by
  let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 1], ![0, 1, 1, -1]]
  let b : Fin 2 → ℝ := ![1, 0]
  have h1 : (Finset.univ : Finset ({0, 1} : Finset (Fin 4))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by ext ⟨x, hx⟩; fin_cases x <;> simp_all
  have h2 : (Finset.univ : Finset ({0, 2} : Finset (Fin 4))) =
      {⟨0, by decide⟩, ⟨2, by decide⟩} := by ext ⟨x, hx⟩; fin_cases x <;> simp_all
  let B₁ : Optimization.SimplexBasis A := Optimization.SimplexBasis.mkOfLinearInv
    (A := A) ({0, 1} : Finset (Fin 4))
    { toFun := fun y j ↦ if j.1 = 0 then y 0 else y 1
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl }
    (fun v ⟨j, hj⟩ ↦ by
      rcases (by simpa using hj : j = 0 ∨ j = 1) with rfl | rfl <;>
        [change ∑ k : ({0, 1} : Finset (Fin 4)), A 0 k.1 * v k = v ⟨0, hj⟩;
         change ∑ k : ({0, 1} : Finset (Fin 4)), A 1 k.1 * v k = v ⟨1, hj⟩] <;>
        [rw [h1, Finset.sum_pair (by decide)]; rw [h1, Finset.sum_pair (by decide)]] <;>
        simp [A])
    (fun y r ↦ by
      rw [h1, Finset.sum_pair (by decide)]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [A])
  let B₂ : Optimization.SimplexBasis A := Optimization.SimplexBasis.mkOfLinearInv
    (A := A) ({0, 2} : Finset (Fin 4))
    { toFun := fun y j ↦ if j.1 = 0 then y 0 else y 1
      map_add' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by ext j; dsimp; split_ifs <;> rfl }
    (fun v ⟨j, hj⟩ ↦ by
      rcases (by simpa using hj : j = 0 ∨ j = 2) with rfl | rfl <;>
        [change ∑ k : ({0, 2} : Finset (Fin 4)), A 0 k.1 * v k = v ⟨0, hj⟩;
         change ∑ k : ({0, 2} : Finset (Fin 4)), A 1 k.1 * v k = v ⟨2, hj⟩] <;>
        [rw [h2, Finset.sum_pair (by decide)]; rw [h2, Finset.sum_pair (by decide)]] <;>
        simp [A])
    (fun y r ↦ by
      rw [h2, Finset.sum_pair (by decide)]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [A])
  have hB1c : B₁.carrier = {0, 1} := rfl
  have hB2c : B₂.carrier = {0, 2} := rfl
  have hmul : A *ᵥ ![1, 0, 0, 0] = b := by
    ext r; fin_cases r <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hs₁ : B₁.basicSol b = ![1, 0, 0, 0] :=
    (B₁.eq_basicSol_of_mulVec_eq hmul fun i hi ↦ by
      rw [hB1c] at hi
      fin_cases i <;> [exact (hi (by decide)).elim; exact (hi (by decide)).elim; rfl; rfl]).symm
  have hs₂ : B₂.basicSol b = ![1, 0, 0, 0] :=
    (B₂.eq_basicSol_of_mulVec_eq hmul fun i hi ↦ by
      rw [hB2c] at hi
      fin_cases i <;> [exact (hi (by decide)).elim; rfl; exact (hi (by decide)).elim; rfl]).symm
  have hfeas : LinearProgramming.IsPrimalFeasible A b (B₁.basicSol b) := by
    rw [hs₁, LinearProgramming.isPrimalFeasible_iff]
    exact ⟨hmul, fun i ↦ by fin_cases i <;> norm_num⟩
  have hm₁ : (![1, -1, 1, 0] : Fin 4 → ℝ) ∈ simplexCornerPolyhedron B₁ b := by
    rw [Optimization.SimplexBasis.mem_cornerPolyhedron_iff]
    refine ⟨by ext r; fin_cases r <;>
        simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four],
      fun i hi ↦ by
        rw [hB1c] at hi
        fin_cases i <;> [exact (hi (by decide)).elim; exact (hi (by decide)).elim;
          norm_num; norm_num]⟩
  have hm₂ : (![1, -1, 1, 0] : Fin 4 → ℝ) ∉ simplexCornerPolyhedron B₂ b := fun hm ↦ by
    have hn := (Optimization.SimplexBasis.mem_cornerPolyhedron_iff.mp hm).2 1
      (by rw [hB2c]; decide)
    norm_num at hn
  refine ⟨A, b, B₁, B₂, fun h ↦ by
      have hm : (1 : Fin 4) ∈ B₂.carrier := h ▸ (by rw [hB1c]; decide : (1 : Fin 4) ∈ B₁.carrier)
      rw [hB2c] at hm; revert hm; decide,
    hfeas, hs₁.trans hs₂.symm, B₁.basicSol_mem_extremePoints_of_isPrimalFeasible hfeas,
    hm₁, hm₂, fun heq ↦ hm₂ (heq ▸ hm₁),
    ⟨![1, 0, 0, 0], mem_milpStdFeasibleSet_iff.mpr ⟨by rwa [← hs₁],
      mem_mixedIntPoints_iff.mpr fun i _ ↦ by
        fin_cases i <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩;
          exact ⟨0, by norm_num⟩; exact ⟨0, by norm_num⟩]⟩⟩⟩

/-- Validity of intersection cuts for all standard-form MILP points (`main.tex` §3.2, L584–586). -/
theorem intersectionCut_valid_for_milp {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) {b : m → ℝ} {J : Set n} {K : Set (n → ℝ)}
    (hconv : Convex ℝ K) (hxbar : B.basicSol b ∈ interior K)
    (hdisj : Disjoint (interior K) (mixedIntPoints J)) {x : n → ℝ}
    (hx : x ∈ stdFormMilpFeasibleSet A b J) : 1 ≤ B.intersectionCutLhs b K x :=
  B.one_le_intersectionCutLhs_of_mem_milpStdFeasibleSet hconv hxbar hdisj hx

/-- Complete inclusion chain of cutting-plane families (`main.tex` §3.2, L225–228). -/
theorem cuttingPlaneHierarchy_inclusions {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (J : Set n) (α : n → ℝ) (β : ℝ) :
    (IsBFSGmiCuttingPlane A b J α β → IsSplitIntersectionCuttingPlane A b J α β) ∧
      (IsSplitIntersectionCuttingPlane A b J α β →
        IsSplitCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α β) ∧
      (IsSplitIntersectionCuttingPlane A b J α β →
        IsPolyhedralIntersectionCuttingPlane A b J α β) ∧
      (IsPolyhedralIntersectionCuttingPlane A b J α β →
        IsIntersectionCuttingPlane A b J α β) ∧
      (IsPolyhedralIntersectionCuttingPlane A b J α β →
        IsDisjunctiveCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α β) ∧
      (IsSplitCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α β →
        IsDisjunctiveCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α β) :=
  ⟨IsBFSGmiCut.isSplitIntersectionCut, IsSplitIntersectionCut.isSplitCut,
    IsSplitIntersectionCut.isPolyhedralIntersectionCut,
    IsPolyhedralIntersectionCut.isIntersectionCut,
    IsPolyhedralIntersectionCut.isDisjunctiveCut,
    fun h ↦ h.isDisjunctiveCut (isConvexPolyhedron_setOf_isPrimalFeasible A b)⟩

/-- Strict separations across all levels of the Subsection 3.2 cutting-plane hierarchy
(`main.tex` §3.2, L225–228). -/
theorem cuttingPlaneHierarchy_strict_separations :
    (∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 2 → ℝ) (J : Set (Fin 4)) (α : Fin 4 → ℝ),
      (stdFormMilpFeasibleSet A b J).Nonempty ∧
        IsSplitIntersectionCuttingPlane A b J α (-1) ∧
        IsSplitCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1) ∧
        ¬ IsBFSGmiCuttingPlane A b J α (-1) ∧
        ∀ α' β', IsBFSGmiCuttingPlane A b J α' β' →
          {x | LinearProgramming.IsPrimalFeasible A b x} ∩ cutHalfspace α' β' ≠
            {x | LinearProgramming.IsPrimalFeasible A b x} ∩ cutHalfspace α (-1)) ∧
    (∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 2 → ℝ) (J : Set (Fin 4)),
      (stdFormMilpFeasibleSet A b J).Nonempty ∧
        (∀ θ ∈ Set.Ioo (1 / 2 : ℝ) 1,
          IsSplitCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J
            ![θ, 1 - θ, 0, 0] (1 / 6)) ∧
        (∀ θ ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ α' β', IsBFSGmiCuttingPlane A b J α' β' →
          {x | LinearProgramming.IsPrimalFeasible A b x} ∩ cutHalfspace α' β' ≠
            {x | LinearProgramming.IsPrimalFeasible A b x} ∩
              cutHalfspace ![θ, 1 - θ, 0, 0] (1 / 6)) ∧
        {S : Set (Fin 4 → ℝ) | ∃ θ ∈ Set.Ioo (1 / 2 : ℝ) 1,
          S = {x | LinearProgramming.IsPrimalFeasible A b x} ∩
            cutHalfspace ![θ, 1 - θ, 0, 0] (1 / 6)}.Infinite) ∧
    (∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 2 → ℝ) (J : Set (Fin 4)) (α : Fin 4 → ℝ),
      (stdFormMilpFeasibleSet A b J).Nonempty ∧
        IsPolyhedralIntersectionCuttingPlane A b J α (-1) ∧
        IsIntersectionCuttingPlane A b J α (-1) ∧
        ¬ IsSplitCuttingPlane {v | LinearProgramming.IsPrimalFeasible A b v} J α (-1) ∧
        ¬ IsSplitIntersectionCuttingPlane A b J α (-1) ∧
        ∀ α' β', IsSplitCuttingPlane {v | LinearProgramming.IsPrimalFeasible A b v} J α' β' →
          {v | LinearProgramming.IsPrimalFeasible A b v} ∩ cutHalfspace α' β' ≠
            {v | LinearProgramming.IsPrimalFeasible A b v} ∩ cutHalfspace α (-1)) ∧
    (∃ (A : Matrix (Fin 3) (Fin 5) ℝ) (b : Fin 3 → ℝ) (J : Set (Fin 5)) (α : Fin 5 → ℝ),
      (stdFormMilpFeasibleSet A b J).Nonempty ∧
        IsDisjunctiveCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1) ∧
        ¬ IsIntersectionCuttingPlane A b J α (-1) ∧
        ∀ (B : Optimization.SimplexBasis A) (K : Set (Fin 5 → ℝ)),
          Convex ℝ K → IsClosed K → B.basicSol b ∈ interior K →
          Disjoint (interior K) (mixedIntPoints J) →
            -B.intersectionCutVec b K ≠ α ∧
            {x | LinearProgramming.IsPrimalFeasible A b x} ∩
                cutHalfspace (-B.intersectionCutVec b K) (-1) ≠
              {x | LinearProgramming.IsPrimalFeasible A b x} ∩ cutHalfspace α (-1)) := by
  obtain ⟨A₂, b₂, J₂, hne₂, hsp₂, _, hnb₂, hinf₂⟩ :=
    exists_infinite_splitCuts_distinct_from_isBFSGmiCut
  exact ⟨exists_isSplitCut_not_isBFSGmiCut, ⟨A₂, b₂, J₂, hne₂, hsp₂, hnb₂, hinf₂⟩,
    exists_isIntersectionCut_not_isSplitCut, exists_isDisjunctiveCut_not_isIntersectionCut⟩

/-- Hierarchy memberships for any separating elementary-split intersection cut
(`main.tex` §3.2, L381, L584–716; §4, L800). -/
theorem elementarySplitIntersectionCut_mem_hierarchy {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {J : Set n} (B : Optimization.SimplexBasis A) {j : n}
    {π₀ : ℤ} (hjJ : j ∈ J) (hxbar : B.basicSol b ∈ splitOpenSlab (elementarySplitVector j) π₀)
    (hsep : ∃ x ∈ {x | LinearProgramming.IsPrimalFeasible A b x},
      (-1 : ℝ) < (-B.intersectionCutVec b (splitClosedSlab (elementarySplitVector j) π₀)) ⬝ᵥ x) :
    let α := -B.intersectionCutVec b (splitClosedSlab (elementarySplitVector j) π₀)
    IsSplitIntersectionCuttingPlane A b J α (-1) ∧
      IsSplitCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1) ∧
      IsIntersectionCuttingPlane A b J α (-1) ∧
      (Finite m →
        IsDisjunctiveCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1)) := by
  have hsi : IsSplitIntersectionCut A b J
      (-B.intersectionCutVec b (splitClosedSlab (elemSplitVec j) π₀)) (-1) :=
    ⟨B, elemSplitVec j, π₀, isSplitVector_elemSplitVec hjJ, elemSplitVec_ne_zero j, hxbar, hsep,
      rfl, rfl⟩
  exact ⟨hsi, hsi.isSplitCut, hsi.isIntersectionCut, fun _ ↦ hsi.isDisjunctiveCut⟩

/-! ### Subsection 3.3: GMI Inequality Derivation (`main.tex` Definition 1, L723–751) -/

/-- Exact four-part `Finset` sum formula of Definition 1 `\eqref{eq:gomory}`
(`main.tex` §3.3, L725–727). -/
theorem gmiCut_fourPart_formula {n : Type*} [Fintype n] (J : Set n) [DecidablePred (· ∈ J)]
    (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ J ∧ Int.fract (a i) ≤ Int.fract b),
        (Int.fract (a i) / Int.fract b) * x i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ J ∧ Int.fract b < Int.fract (a i)),
        ((1 - Int.fract (a i)) / (1 - Int.fract b)) * x i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ J ∧ 0 ≤ a i), (a i / Int.fract b) * x i) -
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ J ∧ a i < 0), (a i / (1 - Int.fract b)) * x i) =
      gmiCutLinearForm J a b x :=
  sum_gmi_four_parts_eq_gmiCutLhs J a b x

/-- Fractional remainder identity `\eqref{eq:frac_sum}` (`main.tex` §3.3, L730–733). -/
theorem gmiDerivation_fractionalRemainder_sum {n : Type*} [Fintype n] {J : Set n}
    {a x : n → ℝ} {b : ℝ} (hxJ : x ∈ mixedIntPoints J) (heq : a ⬝ᵥ x = b) :
    ∃ k : ℤ, ∑ i, gmiRemainderCoeff J a b i * x i = (k : ℝ) + Int.fract b :=
  exists_int_gmi_fract_sum_eq hxJ heq

/-- Strict coefficient strengthening `(1 - f_i)/(1 - f_0) < f_i/f_0` for `f_i > f_0`
(`main.tex` §3.3, L734). -/
theorem gmiDerivation_strengthening_strict_ineq {f₀ fᵢ : ℝ} (hf₀ : 0 < f₀) (hlt : f₀ < fᵢ)
    (hfᵢ : fᵢ < 1) : (1 - fᵢ) / (1 - f₀) < fᵢ / f₀ :=
  gmi_strengthening_lt hf₀ hlt hfᵢ

/-- Lower disjunct `\eqref{eq:gomory_disjunction_1}` for `k ≤ -1` (`main.tex` §3.3, L737–741). -/
theorem gmiDerivation_lowerDisjunct_valid {n : Type*} [Fintype n] {J : Set n} {a x : n → ℝ}
    {b : ℝ} {k : ℤ} (hsum : ∑ i, gmiRemainderCoeff J a b i * x i = (k : ℝ) + Int.fract b)
    (hk : k ≤ -1) :
    1 ≤ (fun i ↦ -gmiRemainderCoeff J a b i / (1 - Int.fract b)) ⬝ᵥ x :=
  one_le_gmiLowerBranch_of_le_neg_one hsum hk

/-- Upper disjunct `\eqref{eq:gomory_disjunction_2}` for `k ≥ 0` (`main.tex` §3.3, L742–746). -/
theorem gmiDerivation_upperDisjunct_valid {n : Type*} [Fintype n] {J : Set n} {a x : n → ℝ}
    {b : ℝ} {k : ℤ} (hb : 0 < Int.fract b)
    (hsum : ∑ i, gmiRemainderCoeff J a b i * x i = (k : ℝ) + Int.fract b) (hk : 0 ≤ k) :
    1 ≤ (fun i ↦ gmiRemainderCoeff J a b i / Int.fract b) ⬝ᵥ x :=
  one_le_gmiUpperBranch_of_nonneg hb hsum hk

/-- Componentwise maximum across the two disjunctive branches recovers `\eqref{eq:gomory}`
(`main.tex` §3.3, L748–750). -/
theorem gmiDerivation_maxCoeff_disjunction {n : Type*} [Fintype n] {J : Set n} {a x : n → ℝ}
    {b : ℝ} (hb : 0 < Int.fract b) (hx : ∀ i, 0 ≤ x i) :
    (∀ u v : n → ℝ, (1 ≤ u ⬝ᵥ x ∨ 1 ≤ v ⬝ᵥ x) → 1 ≤ (fun i ↦ max (u i) (v i)) ⬝ᵥ x) ∧
      (∀ i, max (-gmiRemainderCoeff J a b i / (1 - Int.fract b))
          (gmiRemainderCoeff J a b i / Int.fract b) = gmiCutCoeff J a b i) :=
  ⟨fun _ _ hor ↦ one_le_dotProduct_max_of_or hx hor, max_gmiBranchCoeff_eq_gmiCoeff hb⟩

/-- Global validity of the GMI inequality `\eqref{eq:gomory}` for standard-form MILP solutions
(`main.tex` §3.3, Definition 1, L723–751). -/
theorem gmiInequality_valid_for_milp {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {J : Set n} {a : n → ℝ} {rhs : ℝ}
    (hvalid : ∀ x, LinearProgramming.IsPrimalFeasible A b x → a ⬝ᵥ x = rhs)
    (hrhs : 0 < Int.fract rhs) {x : n → ℝ} (hx : x ∈ stdFormMilpFeasibleSet A b J) :
    1 ≤ gmiCutLinearForm J a rhs x :=
  one_le_gmiCutLhs_of_mem_milpStdFeasibleSet hvalid hrhs hx

/-! ### Section 4: Cutting Plane Efficacy (`main.tex` `\eqref{eq:efficacy}`, L787–801) -/

/-- Efficacy equals Euclidean distance from `\mathbf{x}^{LP}` to the cut hyperplane
(`main.tex` §4, L793–796). -/
theorem cuttingPlaneEfficacy_eq_hyperplaneDist {n : Type*} [Fintype n] {α : n → ℝ} (hα : α ≠ 0)
    {β : ℝ} {x : n → ℝ} (hsep : β ≤ α ⬝ᵥ x) :
    cuttingPlaneEfficacy α β x =
      Metric.infDist (WithLp.toLp 2 x) {y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y = β} :=
  cutEfficacy_eq_infDist_hyperplane hα hsep

/-- Efficacy equals Euclidean distance from `\mathbf{x}^{LP}` to the cut halfspace
(`main.tex` §4, L793–796). -/
theorem cuttingPlaneEfficacy_eq_halfspaceDist {n : Type*} [Fintype n] {α : n → ℝ} (hα : α ≠ 0)
    {β : ℝ} {x : n → ℝ} (hsep : β ≤ α ⬝ᵥ x) :
    cuttingPlaneEfficacy α β x =
      Metric.infDist (WithLp.toLp 2 x) {y : EuclideanSpace ℝ n | α ⬝ᵥ WithLp.ofLp y ≤ β} :=
  cutEfficacy_eq_infDist_halfspace hα hsep

/-! ### Subsection 3.4: GMI Cuts in Practice and Weak-GMI (`main.tex` L754–786) -/

/-- Simplex tableau row equality `\eqref{eq:simplex_row}` (`main.tex` §3.4, L760–764). -/
theorem simplexTableauRow_identity {m n : Type*} [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) {b : m → ℝ} {x : n → ℝ} (hx : A *ᵥ x = b) {j : n}
    (hj : j ∈ B.carrier) :
    x j = B.basicSol b j - ∑ i ∈ Finset.univ.filter (· ∉ B.carrier), B.tableauCoeff j i * x i ∧
      B.tableauRowVec j ⬝ᵥ x = B.basicSol b j :=
  ⟨B.eq_basicSol_sub_sum_tableauCoeff hx hj, B.tableauRowVec_dotProduct_eq_basicSol hx hj⟩

/-- Equivalence of tableau GMI cut with the intersection cut of `\mathcal{D}(\boldsymbol{\pi}^G,
\lfloor \bar{x}_j \rfloor)` (`main.tex` §3.4, L768–779). -/
theorem gmiTableauCut_eq_splitIntersectionCut {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) {J : Set n} {j : n} {b : m → ℝ}
    (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    B.intersectionCutVec b (splitClosedSlab (gmiTableauSplitVector B J j b) ⌊B.basicSol b j⌋) =
      gmiCutVector J (B.tableauRowVec j) (B.basicSol b j) :=
  B.intersectionCutVec_splitClosedSlab_gmiSplitVec hjB hjJ hfrac

/-- Every tableau GMI cut from a primal-feasible basis is a BFS GMI, split-intersection, split,
intersection, disjunctive, and classical cut (`main.tex` §3.4, L766–779). -/
theorem gmiTableauCut_hierarchy_memberships {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) {J : Set n} {j : n} {b : m → ℝ}
    (hfeas : LinearProgramming.IsPrimalFeasible A b (B.basicSol b))
    (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    let α := -gmiCutVector J (B.tableauRowVec j) (B.basicSol b j)
    IsBFSGmiCuttingPlane A b J α (-1) ∧
      IsSplitIntersectionCuttingPlane A b J α (-1) ∧
      IsSplitCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1) ∧
      IsIntersectionCuttingPlane A b J α (-1) ∧
      (Finite m →
        IsDisjunctiveCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1)) ∧
      IsClassicalCuttingPlane {x | LinearProgramming.IsPrimalFeasible A b x} J α (-1) := by
  have hbfs : IsBFSGmiCut A b J (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) :=
    ⟨B, j, hfeas, hjB, hjJ, hfrac, rfl, rfl⟩
  exact ⟨hbfs, hbfs.isSplitIntersectionCut, hbfs.isSplitCut, hbfs.isIntersectionCut,
    fun _ ↦ hbfs.isDisjunctiveCut,
    B.isClassicalCut_neg_gmiCutVec_tableauRowVec hfeas hjB hjJ hfrac⟩

/-- Two-part `Finset` sum formula of `\eqref{eq:weak_gomory}` (`main.tex` §3.4, L782–784). -/
theorem weakGmiCut_twoPart_formula {n : Type*} [Fintype n] (a : n → ℝ) (b : ℝ) (x : n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ a i), (a i / Int.fract b) * x i) -
      (∑ i ∈ Finset.univ.filter (fun i ↦ a i < 0), (a i / (1 - Int.fract b)) * x i) =
      weakGmiCutLinearForm a b x :=
  sum_weakGmi_two_parts_eq_weakGmiCutLhs a b x

/-- Weak-GMI cut vector coincides with the continuous-only (`J = ∅`) GMI cut vector
(`main.tex` §3.4, L781–785). -/
theorem weakGmiCutVector_eq_gmiCutVector_empty {n : Type*} (a : n → ℝ) (b : ℝ) :
    weakGmiCutVector a b = gmiCutVector (∅ : Set n) a b :=
  (gmiCutVec_empty_eq a b).symm

/-- Equivalence of weak-GMI cut with the elementary-split intersection cut of
`\mathcal{D}(\mathbf{e}_j, \lfloor \bar{x}_j \rfloor)` (`main.tex` §3.4, L781–785). -/
theorem weakGmiTableauCut_eq_elementarySplitIntersectionCut {m n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (B : Optimization.SimplexBasis A) {j : n} {b : m → ℝ}
    (hjB : j ∈ B.carrier) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    B.intersectionCutVec b (splitClosedSlab (elementarySplitVector j) ⌊B.basicSol b j⌋) =
        gmiCutVector ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) ∧
      ∀ i, gmiCutVector ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) i =
        if i ∈ B.carrier then 0 else weakGmiCutCoeff (B.tableauCoeff j) (B.basicSol b j) i :=
  B.intersectionCutVec_splitClosedSlab_elemSplitVec hjB hfrac

/-- Dominance of the strengthened GMI cut `\eqref{eq:gomory}` over weak-GMI `\eqref{eq:weak_gomory}`
(`main.tex` §3.4, L785). -/
theorem gmiCut_dominates_weakGmiCut {n : Type*} [Fintype n] {J : Set n} {a x : n → ℝ} {b : ℝ}
    (hb : 0 < Int.fract b) (hx : ∀ i, 0 ≤ x i) :
    gmiCutLinearForm J a b x ≤ weakGmiCutLinearForm a b x ∧
      (1 ≤ gmiCutLinearForm J a b x → 1 ≤ weakGmiCutLinearForm a b x) :=
  ⟨gmiCutLhs_le_weakGmiCutLhs hb hx, one_le_weakGmiCutLhs_of_one_le_gmiCutLhs hb hx⟩

/-- Coordinatewise definition of `weakGmiTableauCutVector`. -/
theorem weakGmiTableauCutVector_def {m n : Type*} [DecidableEq n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) (j : n) (b : m → ℝ) (i : n) :
    weakGmiTableauCutVector B j b i =
      if i ∈ B.carrier then 0 else weakGmiCutCoeff (B.tableauCoeff j) (B.basicSol b j) i := by
  unfold weakGmiTableauCutVector; split_ifs <;> rfl

/-- Literal two-part weak-GMI tableau formula `\eqref{eq:weak_gomory}`
(`main.tex` §3.4, L781–785). -/
theorem weakGmiTableauCut_twoPart_formula {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (B : Optimization.SimplexBasis A) (j : n) (b : m → ℝ) (x : n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ 0 ≤ B.tableauCoeff j i),
        (B.tableauCoeff j i / Int.fract (B.basicSol b j)) * x i) -
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ B.tableauCoeff j i < 0),
        (B.tableauCoeff j i / (1 - Int.fract (B.basicSol b j))) * x i) =
      weakGmiTableauCutVector B j b ⬝ᵥ x := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ 0 ≤ B.tableauCoeff j i))
      (Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ B.tableauCoeff j i < 0)) :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2
  have hunion :
      Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ 0 ≤ B.tableauCoeff j i) ∪
        Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ B.tableauCoeff j i < 0) =
        Finset.univ.filter (· ∉ B.carrier) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hi ↦ (le_or_gt 0 (B.tableauCoeff j i)).imp (And.intro hi) (And.intro hi)⟩
  have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ 0 ≤ B.tableauCoeff j i),
        (B.tableauCoeff j i / Int.fract (B.basicSol b j)) * x i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ 0 ≤ B.tableauCoeff j i),
        weakGmiTableauCutVector B j b i * x i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rcases Finset.mem_filter.mp hi with ⟨_, hiB, hnn⟩
      rw [weakGmiTableauCutVector_def]; simp only [hiB, ↓reduceIte]
      change B.tableauCoeff j i / Int.fract (B.basicSol b j) * x i =
        weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j) i * x i
      rw [weakGmiCoeff_of_nonneg hnn]
  have h2 : -(∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ B.tableauCoeff j i < 0),
        (B.tableauCoeff j i / (1 - Int.fract (B.basicSol b j))) * x i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ B.carrier ∧ B.tableauCoeff j i < 0),
        weakGmiTableauCutVector B j b i * x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rcases Finset.mem_filter.mp hi with ⟨_, hiB, hneg⟩
      rw [weakGmiTableauCutVector_def]; simp only [hiB, ↓reduceIte]
      change -(B.tableauCoeff j i / (1 - Int.fract (B.basicSol b j)) * x i) =
        weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j) i * x i
      rw [weakGmiCoeff_of_neg hneg]; ring
  rw [sub_eq_add_neg, h1, h2, ← Finset.sum_union hdisj, hunion, dotProduct]
  refine Finset.sum_subset (Finset.filter_subset (· ∉ B.carrier) Finset.univ) fun i _ hi ↦ ?_
  have hiB : i ∈ B.carrier := by simpa using hi
  rw [weakGmiTableauCutVector_def]; simp [hiB]

/-- Tableau GMI cut separates `B.basicSol b` and has positive efficacy whenever the MILP is
nonempty (`main.tex` §3.4, L766; §4, L793–796). -/
theorem gmiTableauCut_separates_basicSol {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) {J : Set n} {j : n} {b : m → ℝ}
    (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    gmiCutLinearForm J (B.tableauRowVec j) (B.basicSol b j) (B.basicSol b) = 0 ∧
      (-1 : ℝ) < (-gmiCutVector J (B.tableauRowVec j) (B.basicSol b j)) ⬝ᵥ B.basicSol b ∧
      (∀ x ∈ stdFormMilpFeasibleSet A b J,
        1 ≤ gmiCutLinearForm J (B.tableauRowVec j) (B.basicSol b j) x) ∧
      ((stdFormMilpFeasibleSet A b J).Nonempty →
        gmiCutVector J (B.tableauRowVec j) (B.basicSol b j) ≠ 0 ∧
        0 < cuttingPlaneEfficacy (-gmiCutVector J (B.tableauRowVec j) (B.basicSol b j))
          (-1) (B.basicSol b)) := by
  have h0 : gmiCutLinearForm J (B.tableauRowVec j) (B.basicSol b j) (B.basicSol b) = 0 :=
    B.gmiCutLhs_tableauRowVec_basicSol b hjB hjJ
  have hneg : (-1 : ℝ) <
      (-gmiCutVector J (B.tableauRowVec j) (B.basicSol b j)) ⬝ᵥ B.basicSol b := by
    change (-1 : ℝ) < (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) ⬝ᵥ B.basicSol b
    rw [neg_dotProduct, ← gmiCutLhs_def]
    change -(gmiCutLinearForm J (B.tableauRowVec j) (B.basicSol b j) (B.basicSol b)) > -1
    rw [h0, neg_zero]; norm_num
  refine ⟨h0, hneg, fun x hx ↦ one_le_gmiCutLhs_of_mem_milpStdFeasibleSet
    (fun _ hy ↦ B.tableauRowVec_dotProduct_eq_basicSol hy.mulVec_eq hjB) hfrac hx, fun hne ↦ ?_⟩
  have hnz := B.gmiCutVec_tableauRowVec_ne_zero_of_nonempty hne Subset.rfl hjB hfrac
  exact ⟨hnz, (cutEfficacy_pos_iff (neg_ne_zero.mpr hnz) _ _).mpr hneg⟩

/-- Strengthened tableau GMI cut dominates the tableau weak-GMI cut `\eqref{eq:weak_gomory}`
coordinatewise and on `x ≥ 0` (`main.tex` §3.4, L781–785). -/
theorem gmiTableauCut_dominates_weakGmiTableauCut {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : Optimization.SimplexBasis A) {J : Set n} {j : n} {b : m → ℝ}
    (hjB : j ∈ B.carrier) (hjJ : j ∈ J) (hfrac : 0 < Int.fract (B.basicSol b j)) :
    weakGmiTableauCutVector B j b =
        gmiCutVector ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) ∧
      (∀ i, gmiCutVector J (B.tableauRowVec j) (B.basicSol b j) i ≤
        weakGmiTableauCutVector B j b i) ∧
      (∀ x : n → ℝ, (∀ i, 0 ≤ x i) →
        gmiCutLinearForm J (B.tableauRowVec j) (B.basicSol b j) x ≤
          weakGmiTableauCutVector B j b ⬝ᵥ x ∧
        (1 ≤ gmiCutLinearForm J (B.tableauRowVec j) (B.basicSol b j) x →
          1 ≤ weakGmiTableauCutVector B j b ⬝ᵥ x)) ∧
      ((∃ i ∉ B.carrier, i ∈ J ∧ B.tableauCoeff j i ∉
          Set.Icc (Int.fract (B.basicSol b j) - 1) (Int.fract (B.basicSol b j))) →
        ∃ i, gmiCutVector J (B.tableauRowVec j) (B.basicSol b j) i <
          weakGmiTableauCutVector B j b i) := by
  classical
  have hwk : weakGmiTableauCutVector B j b =
      gmiCutVector ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) := by
    ext i
    rw [weakGmiTableauCutVector_def]
    change (if i ∈ B.carrier then 0 else weakGmiCoeff (B.tableauCoeff j) (B.basicSol b j) i) =
      gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j) i
    exact ((B.intersectionCutVec_splitClosedSlab_elemSplitVec hjB hfrac).2 i).symm
  have hj_sub : ({j} : Set n) ⊆ J := Set.singleton_subset_iff.mpr hjJ
  refine ⟨hwk, fun i ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [hwk]; exact gmiCoeff_antitone hfrac hj_sub i
  · rw [hwk, ← gmiCutLhs_def]
    exact ⟨gmiCutLhs_le_of_subset hfrac hj_sub hx, one_le_gmiCutLhs_of_subset hfrac hj_sub hx⟩
  · rintro ⟨i, hiB, hiJ, ha⟩
    refine ⟨i, ?_⟩
    rw [hwk]
    exact gmiCoeff_lt_of_mem_diff hfrac hiJ (fun h ↦ hiB (Set.mem_singleton_iff.mp h ▸ hjB))
      (by rwa [B.tableauRowVec_of_notMem hjB hiB])

end Papers.arxiv_2306_06050
