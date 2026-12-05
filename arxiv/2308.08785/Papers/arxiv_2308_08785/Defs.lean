module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningyi Xie, Xinwei Lee, Dongsheng Cai,
   Yoshiyuki Saito, Nobuyoshi Asai, Hoong Chuin Lau, "A Feasibility-Preserved Quantum
   Approximate Solver for the Capacitated Vehicle Routing Problem", arXiv:2308.08785,
   https://arxiv.org/abs/2308.08785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Capacitated Vehicle Routing Problem and Permutation-Bit Encoding

Core definitions for the Capacitated Vehicle Routing Problem (CVRP) and the binary problem
encoding introduced in Sections 1 and 3.1 of Xie, Lee, Cai, Saito, Asai, and Lau,
*A Feasibility-Preserved Quantum Approximate Solver for the Capacitated Vehicle Routing Problem*
(`arXiv:2308.08785`, `main.tex:121-135`, `main.tex:346-392`).

## Main definitions

- `CVRPInstance`: an $N$-customer CVRP instance with directed edge weights on
  `Fin (N + 1)` (vertex `0` is the depot, vertices `i.succ` are customers `1..N`),
  nonnegative integer demands `q_i`, and vehicle capacity `Q ≥ q_i`.
- `routeEdges`, `IsFeasibleSolution`, `solutionCost`: formal specification of CVRP routes
  satisfying the depot, customer-visit, and vehicle-capacity constraints (`main.tex:129-133`).
- `IsPermMatrix`, `feasibleX`, `feasibleY`, `feasibleSet`: the permutation-matrix feasible space
  $F_x \subseteq \{0,1\}^{N \times N}$ (`eqn:fx`, `main.tex:364-371`), unconstrained return-bit
  space $F_y = \{0,1\}^{N-1}$ (`main.tex:382`), and combined feasible space $F = F_x \times F_y$.
- `matrixOfPerm`, `permOfMatrix`, `permMatrixEquivPerm`: canonical equivalence between $F_x$
  and `Equiv.Perm (Fin N)`.
- `maxDemand`, `demandQubits`: maximum customer demand and demand-register bit width
  $K = \lceil \log_2(Q + \max(q) + 1) \rceil$ (`main.tex:534, 665`).

## Main results

- `card_feasibleX`: $|F_x| = N!$ (`main.tex:411`).
- `card_feasibleY`: $|F_y| = 2^{N-1}$ (`main.tex:423`).
- `card_feasibleSet`: $|F| = N! \cdot 2^{N-1}$.
- `capacity_add_maxDemand_lt_two_pow`: $Q + \max(q) < 2^K$, guaranteeing overflow-free modular
  arithmetic in the $K$-qubit demand register (`main.tex:664-665`).
-/

public section

namespace Papers.arxiv_2308_08785

/-- An $N$-customer Capacitated Vehicle Routing Problem (CVRP) instance on the directed graph
with vertex set $V = \{V_0, V_1, \dots, V_N\}$, where `0 : Fin (N + 1)` is the depot and
`i.succ : Fin (N + 1)` represents customer `i : Fin N` (`main.tex:121-135`). -/
@[ext]
structure CVRPInstance (N : ℕ) where
  /-- Customer demand $q_i \in \mathbb{N}$ for each customer $i \in \{1, \dots, N\}$. -/
  demand : Fin N → ℕ
  /-- Common vehicle carrying capacity $Q \in \mathbb{N}$. -/
  capacity : ℕ
  /-- Directed travel distance $w_{ij}$ from vertex $i$ to vertex $j$ in $V = \{0, \dots, N\}$. -/
  weight : Fin (N + 1) → Fin (N + 1) → ℝ
  /-- Feasibility prerequisite $q_i \le Q$ for every customer $i$ (`main.tex:128`). -/
  demand_le_capacity : ∀ i : Fin N, demand i ≤ capacity

/-- The depot vertex $V_0$ in `Fin (N + 1)`. -/
def depot {N : ℕ} : Fin (N + 1) := 0

/-- Embed customer index `i : Fin N` as vertex $V_{i+1}$ in `Fin (N + 1)`. -/
def customerVertex {N : ℕ} (i : Fin N) : Fin (N + 1) := i.succ

@[simp]
theorem depot_ne_customerVertex {N : ℕ} (i : Fin N) : depot ≠ customerVertex i :=
  (Fin.succ_ne_zero i).symm

@[simp]
theorem customerVertex_ne_depot {N : ℕ} (i : Fin N) : customerVertex i ≠ depot :=
  Fin.succ_ne_zero i

@[simp]
theorem customerVertex_inj {N : ℕ} {i j : Fin N} :
    customerVertex i = customerVertex j ↔ i = j :=
  Fin.succ_inj

/-- Helper stepping along customer transitions inside a single route, finishing with a
return edge `(customerVertex prev, depot)` (`main.tex:130`). -/
def routeTailEdges {N : ℕ} (prev : Fin N) :
    List (Fin N) → List (Fin (N + 1) × Fin (N + 1))
  | [] => [(customerVertex prev, depot)]
  | next :: rest => (customerVertex prev, customerVertex next) :: routeTailEdges next rest

/-- Directed edges traversed along a non-empty customer sequence `[c₁, …, cₖ]`,
starting from the depot `0` and returning to the depot `0` (`main.tex:130`).
For the empty customer list, returns `[]`. -/
def routeEdges {N : ℕ} : List (Fin N) → List (Fin (N + 1) × Fin (N + 1))
  | [] => []
  | c :: cs => (depot, customerVertex c) :: routeTailEdges c cs

@[simp]
theorem routeTailEdges_nil {N : ℕ} (prev : Fin N) :
    routeTailEdges prev [] = [(customerVertex prev, depot)] := by rfl

@[simp]
theorem routeTailEdges_cons {N : ℕ} (prev next : Fin N) (rest : List (Fin N)) :
    routeTailEdges prev (next :: rest) =
      (customerVertex prev, customerVertex next) :: routeTailEdges next rest := by rfl

@[simp]
theorem routeEdges_nil {N : ℕ} : routeEdges ([] : List (Fin N)) = [] := by rfl

@[simp]
theorem routeEdges_cons {N : ℕ} (c : Fin N) (cs : List (Fin N)) :
    routeEdges (c :: cs) = (depot, customerVertex c) :: routeTailEdges c cs := by rfl

/-- Total directed edge weight of an edge list in a CVRP instance. -/
def edgeListCost {N : ℕ} (inst : CVRPInstance N)
    (edges : List (Fin (N + 1) × Fin (N + 1))) : ℝ :=
  (edges.map fun e ↦ inst.weight e.1 e.2).sum

@[simp]
theorem edgeListCost_nil {N : ℕ} (inst : CVRPInstance N) :
    edgeListCost inst [] = 0 := by rfl

@[simp]
theorem edgeListCost_cons {N : ℕ} (inst : CVRPInstance N)
    (e : Fin (N + 1) × Fin (N + 1)) (es : List (Fin (N + 1) × Fin (N + 1))) :
    edgeListCost inst (e :: es) = inst.weight e.1 e.2 + edgeListCost inst es := by rfl

@[simp]
theorem edgeListCost_append {N : ℕ} (inst : CVRPInstance N)
    (es₁ es₂ : List (Fin (N + 1) × Fin (N + 1))) :
    edgeListCost inst (es₁ ++ es₂) = edgeListCost inst es₁ + edgeListCost inst es₂ := by
  simp [edgeListCost]

/-- Every non-empty route starts at the depot (`main.tex:130`). -/
theorem routeEdges_head_eq_depot {N : ℕ} {r : List (Fin N)} (hr : r ≠ []) :
    ∃ e es, routeEdges r = e :: es ∧ e.1 = depot := by
  cases r with
  | nil => exact (hr rfl).elim
  | cons c cs => exact ⟨(depot, customerVertex c), routeTailEdges c cs, routeEdges_cons c cs, rfl⟩

/-- Every non-empty route ends at the depot (`main.tex:130`). -/
theorem routeEdges_getLast_eq_depot {N : ℕ} {r : List (Fin N)} (hr : r ≠ []) :
    ∃ es e, routeEdges r = es ++ [e] ∧ e.2 = depot := by
  cases r with
  | nil => exact (hr rfl).elim
  | cons c cs =>
    rw [routeEdges_cons]
    suffices ∀ prev l, ∃ es e, routeTailEdges prev l = es ++ [e] ∧ e.2 = depot by
      obtain ⟨es, e, heq, hdep⟩ := this c cs
      exact ⟨(depot, customerVertex c) :: es, e, by simp [heq], hdep⟩
    intro prev l
    induction l generalizing prev with
    | nil => exact ⟨[], (customerVertex prev, depot), rfl, rfl⟩
    | cons next rest ih =>
      obtain ⟨es, e, heq, hdep⟩ := ih next
      exact ⟨(customerVertex prev, customerVertex next) :: es, e, by simp [heq], hdep⟩

/-- Total customer demand served along a single route. -/
def routeDemand {N : ℕ} (inst : CVRPInstance N) (r : List (Fin N)) : ℕ :=
  (r.map inst.demand).sum

@[simp]
theorem routeDemand_nil {N : ℕ} (inst : CVRPInstance N) :
    routeDemand inst [] = 0 := by rfl

@[simp]
theorem routeDemand_cons {N : ℕ} (inst : CVRPInstance N) (c : Fin N) (cs : List (Fin N)) :
    routeDemand inst (c :: cs) = inst.demand c + routeDemand inst cs := by rfl

@[simp]
theorem routeDemand_append {N : ℕ} (inst : CVRPInstance N) (r₁ r₂ : List (Fin N)) :
    routeDemand inst (r₁ ++ r₂) = routeDemand inst r₁ + routeDemand inst r₂ := by
  simp [routeDemand]

/-- A list of customer routes is a feasible CVRP solution iff:
1. every route is non-empty (hence begins and ends at the depot via `routeEdges`),
2. every customer in `Fin N` is visited exactly once across all routes, and
3. the total demand along every route does not exceed vehicle capacity $Q$ (`main.tex:129-133`). -/
structure IsFeasibleSolution {N : ℕ} (inst : CVRPInstance N)
    (routes : List (List (Fin N))) : Prop where
  /-- Every route visits at least one customer and therefore starts and ends at the depot. -/
  routes_nonempty : ∀ r ∈ routes, r ≠ []
  /-- Every customer is visited exactly once across all routes. -/
  customer_visit : routes.flatten.Perm (List.finRange N)
  /-- Total demand along every route is at most vehicle capacity $Q$. -/
  capacity_le : ∀ r ∈ routes, routeDemand inst r ≤ inst.capacity

/-- All directed edges of a multi-route CVRP solution. -/
def solutionEdges {N : ℕ} (routes : List (List (Fin N))) :
    List (Fin (N + 1) × Fin (N + 1)) :=
  routes.flatMap routeEdges

@[simp]
theorem solutionEdges_nil {N : ℕ} :
    solutionEdges ([] : List (List (Fin N))) = [] := by rfl

@[simp]
theorem solutionEdges_cons {N : ℕ} (r : List (Fin N)) (rs : List (List (Fin N))) :
    solutionEdges (r :: rs) = routeEdges r ++ solutionEdges rs := by rfl

@[simp]
theorem solutionEdges_append {N : ℕ} (rs₁ rs₂ : List (List (Fin N))) :
    solutionEdges (rs₁ ++ rs₂) = solutionEdges rs₁ ++ solutionEdges rs₂ := by
  simp [solutionEdges]

/-- Total travel distance of a multi-route CVRP solution (`main.tex:120, 134`). -/
def solutionCost {N : ℕ} (inst : CVRPInstance N) (routes : List (List (Fin N))) : ℝ :=
  edgeListCost inst (solutionEdges routes)

/-- Express `solutionCost` via `edgeListCost` on `solutionEdges`. -/
theorem solutionCost_eq_edgeListCost {N : ℕ} (inst : CVRPInstance N)
    (routes : List (List (Fin N))) :
    solutionCost inst routes = edgeListCost inst (solutionEdges routes) := by rfl

theorem solutionCost_eq_sum_routeEdges {N : ℕ} (inst : CVRPInstance N)
    (routes : List (List (Fin N))) :
    solutionCost inst routes = (routes.map fun r ↦ edgeListCost inst (routeEdges r)).sum := by
  induction routes with
  | nil => simp [solutionCost]
  | cons r rs ih =>
    simp only [solutionCost, solutionEdges_cons, edgeListCost_append, List.map_cons, List.sum_cons]
    exact congrArg (edgeListCost inst (routeEdges r) + ·) ih

/-- Every customer-matrix entry is a Boolean bit (`Fin N → Fin N → Bool`). -/
abbrev PermBits (N : ℕ) := Fin N → Fin N → Bool

/-- Decision bitstring $y = y_2 \dots y_N \in \{0, 1\}^{N-1}$ (`main.tex:376, 382`). -/
abbrev DecisionBits (N : ℕ) := Fin (N - 1) → Bool

/-- Combined problem encoding $(x, y) \in \{0, 1\}^{N \times N} \times \{0, 1\}^{N-1}$
(`main.tex:355-383`). -/
abbrev Encoding (N : ℕ) := PermBits N × DecisionBits N

/-- Boolean-to-natural bit indicator (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def bitNat (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem bitNat_false : bitNat false = 0 := rfl
@[simp] theorem bitNat_true : bitNat true = 1 := rfl

/-- Boolean-to-real bit indicator (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def bitReal (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem bitReal_false : bitReal false = 0 := rfl
@[simp] theorem bitReal_true : bitReal true = 1 := rfl

/-- A binary $N \times N$ matrix $x$ belongs to the permutation-matrix space $F_x$
iff every row sums to $1$ and every column sums to $1$ (`eqn:fx`, `main.tex:364-371`). -/
@[expose] def IsPermMatrix {N : ℕ} (x : PermBits N) : Prop :=
  (∀ t : Fin N, ∑ i : Fin N, bitNat (x t i) = 1) ∧
  (∀ i : Fin N, ∑ t : Fin N, bitNat (x t i) = 1)

instance instDecidablePredIsPermMatrix (N : ℕ) : DecidablePred (@IsPermMatrix N) := by
  intro x
  unfold IsPermMatrix
  infer_instance

/-- The finite feasible permutation-matrix set $F_x \subseteq \{0, 1\}^{N \times N}$
(`eqn:fx`, `main.tex:364-371`). -/
def feasibleX (N : ℕ) : Finset (PermBits N) :=
  Finset.univ.filter IsPermMatrix

/-- The unconstrained feasible decision-bit set $F_y = \{0, 1\}^{N-1}$ (`main.tex:382`). -/
def feasibleY (N : ℕ) : Finset (DecisionBits N) :=
  Finset.univ

/-- The combined feasible encoding set $F = F_x \times F_y$ (`main.tex:364-383`). -/
def feasibleSet (N : ℕ) : Finset (Encoding N) :=
  feasibleX N ×ˢ feasibleY N

theorem mem_feasibleX_iff {N : ℕ} {x : PermBits N} :
    x ∈ feasibleX N ↔ IsPermMatrix x := by
  simp [feasibleX]

theorem mem_feasibleY {N : ℕ} (y : DecisionBits N) :
    y ∈ feasibleY N := by
  simp [feasibleY]

theorem mem_feasibleSet_iff {N : ℕ} {z : Encoding N} :
    z ∈ feasibleSet N ↔ IsPermMatrix z.1 := by
  simp [feasibleSet, feasibleX, feasibleY]

/-- Build the permutation matrix $x_{t,i} = \mathbf{1}_{\pi(t) = i}$ from a permutation $\pi$. -/
def matrixOfPerm {N : ℕ} (π : Equiv.Perm (Fin N)) : PermBits N :=
  fun t i ↦ decide (π t = i)

theorem matrixOfPerm_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (t i : Fin N) :
    matrixOfPerm π t i = decide (π t = i) := by rfl

theorem matrixOfPerm_isPermMatrix {N : ℕ} (π : Equiv.Perm (Fin N)) :
    IsPermMatrix (matrixOfPerm π) := by
  constructor
  · intro t
    have hsum : ∑ i : Fin N, bitNat (matrixOfPerm π t i) =
        ∑ i : Fin N, if π t = i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : π t = i <;> simp [matrixOfPerm, h]
    rw [hsum]
    simp
  · intro i
    have hsum : ∑ t : Fin N, bitNat (matrixOfPerm π t i) =
        ∑ t : Fin N, if t = π.symm i then 1 else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : t = π.symm i
      · subst h
        simp [matrixOfPerm]
      · have hne : π t ≠ i := fun hEq ↦ h (by rw [← hEq, Equiv.symm_apply_apply])
        simp [matrixOfPerm, h, hne]
    rw [hsum]
    simp

theorem matrixOfPerm_mem_feasibleX {N : ℕ} (π : Equiv.Perm (Fin N)) :
    matrixOfPerm π ∈ feasibleX N :=
  mem_feasibleX_iff.mpr (matrixOfPerm_isPermMatrix π)

private lemma existsUnique_true_of_sum_bitNat_eq_one {α : Type*} [Fintype α]
    {f : α → Bool} (hf : ∑ a : α, bitNat (f a) = 1) : ∃! a : α, f a = true := by
  classical
  have hcard : (Finset.univ.filter fun a ↦ f a = true).card = 1 := by
    have h1 : ∑ a : α, bitNat (f a) =
        ∑ a ∈ Finset.univ.filter (fun a ↦ f a = true), (1 : ℕ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      cases f a <;> simp
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one] at hf
    exact hf
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  refine ⟨a, ?_, ?_⟩
  · have hmem : a ∈ Finset.univ.filter fun x ↦ f x = true := by rw [ha]; simp
    exact (Finset.mem_filter.mp hmem).2
  · intro b hb
    have hmem : b ∈ Finset.univ.filter fun x ↦ f x = true := by simp [hb]
    rw [ha, Finset.mem_singleton] at hmem
    exact hmem

/-- Every permutation matrix $x \in F_x$ has a unique `true` entry in each row. -/
theorem IsPermMatrix.existsUnique_col {N : ℕ} {x : PermBits N} (hx : IsPermMatrix x)
    (t : Fin N) : ∃! i : Fin N, x t i = true :=
  existsUnique_true_of_sum_bitNat_eq_one (hx.1 t)

/-- Every permutation matrix $x \in F_x$ has a unique `true` entry in each column. -/
theorem IsPermMatrix.existsUnique_row {N : ℕ} {x : PermBits N} (hx : IsPermMatrix x)
    (i : Fin N) : ∃! t : Fin N, x t i = true :=
  existsUnique_true_of_sum_bitNat_eq_one (hx.2 i)

/-- Extract the customer permutation $\pi(t) = \arg\max_i x_{t,i}$ encoded by $x \in F_x$. -/
noncomputable def permOfMatrix {N : ℕ} (x : PermBits N) (hx : IsPermMatrix x) :
    Equiv.Perm (Fin N) :=
  let toFun : Fin N → Fin N := fun t ↦ (hx.existsUnique_col t).choose
  let invFun : Fin N → Fin N := fun i ↦ (hx.existsUnique_row i).choose
  { toFun := toFun
    invFun := invFun
    left_inv := fun t ↦ by
      have hcol : x t (toFun t) = true := (hx.existsUnique_col t).choose_spec.1
      exact ((hx.existsUnique_row (toFun t)).choose_spec.2 t hcol).symm
    right_inv := fun i ↦ by
      have hrow : x (invFun i) i = true := (hx.existsUnique_row i).choose_spec.1
      exact ((hx.existsUnique_col (invFun i)).choose_spec.2 i hrow).symm }

theorem permOfMatrix_spec {N : ℕ} {x : PermBits N} (hx : IsPermMatrix x) (t i : Fin N) :
    x t i = true ↔ permOfMatrix x hx t = i := by
  constructor
  · intro h
    exact ((hx.existsUnique_col t).choose_spec.2 i h).symm
  · intro h
    rw [← h]
    exact (hx.existsUnique_col t).choose_spec.1

theorem permOfMatrix_eq_false_of_ne {N : ℕ} {x : PermBits N} (hx : IsPermMatrix x)
    {t i : Fin N} (hne : permOfMatrix x hx t ≠ i) : x t i = false := by
  cases hv : x t i with
  | false => rfl
  | true => exact (hne ((permOfMatrix_spec hx t i).mp hv)).elim

theorem matrixOfPerm_permOfMatrix {N : ℕ} {x : PermBits N} (hx : IsPermMatrix x) :
    matrixOfPerm (permOfMatrix x hx) = x := by
  funext t i
  by_cases h : x t i = true
  · have hEq : permOfMatrix x hx t = i := (permOfMatrix_spec hx t i).mp h
    simp [matrixOfPerm, hEq, h]
  · have hne : permOfMatrix x hx t ≠ i := fun hEq ↦ h ((permOfMatrix_spec hx t i).mpr hEq)
    have hfalse : x t i = false := permOfMatrix_eq_false_of_ne hx hne
    simp [matrixOfPerm, hne, hfalse]

theorem permOfMatrix_matrixOfPerm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    permOfMatrix (matrixOfPerm π) (matrixOfPerm_isPermMatrix π) = π := by
  refine Equiv.ext fun t ↦ ?_
  have h : matrixOfPerm π t (π t) = true := by simp [matrixOfPerm]
  exact (permOfMatrix_spec (matrixOfPerm_isPermMatrix π) t (π t)).mp h

/-- Canonical bijection between the permutation-matrix feasible set $F_x$ and
the symmetric group `Equiv.Perm (Fin N)`. -/
noncomputable def permMatrixEquivPerm (N : ℕ) : {x // x ∈ feasibleX N} ≃ Equiv.Perm (Fin N) where
  toFun x := permOfMatrix x.1 (mem_feasibleX_iff.mp x.2)
  invFun π := ⟨matrixOfPerm π, matrixOfPerm_mem_feasibleX π⟩
  left_inv x := Subtype.ext (matrixOfPerm_permOfMatrix (mem_feasibleX_iff.mp x.2))
  right_inv π := permOfMatrix_matrixOfPerm π

/-- Cardinality of the permutation-matrix feasible space: $|F_x| = N!$ (`main.tex:411`). -/
theorem card_feasibleX (N : ℕ) : (feasibleX N).card = N.factorial := by
  rw [← Fintype.card_coe, Fintype.card_congr (permMatrixEquivPerm N), Fintype.card_perm,
    Fintype.card_fin]

/-- Cardinality of the unconstrained decision-bit space: $|F_y| = 2^{N-1}$ (`main.tex:423`). -/
theorem card_feasibleY (N : ℕ) : (feasibleY N).card = 2 ^ (N - 1) := by
  simp [feasibleY]

/-- Cardinality of the combined feasible encoding space: $|F| = N! \cdot 2^{N-1}$. -/
theorem card_feasibleSet (N : ℕ) :
    (feasibleSet N).card = N.factorial * 2 ^ (N - 1) := by
  rw [feasibleSet, Finset.card_product, card_feasibleX, card_feasibleY]

/-- For every $N$, the feasible encoding set $F$ is nonempty (inhabited by the identity
permutation and all-zero decision vector). -/
theorem feasibleSet_nonempty (N : ℕ) : (feasibleSet N).Nonempty :=
  ⟨(matrixOfPerm 1, fun _ ↦ false),
    mem_feasibleSet_iff.mpr (matrixOfPerm_isPermMatrix 1)⟩

/-- Row-indicator evaluation: summing $f(i) x_{t,i}$ over $i$ selects $f(\pi(t))$ for
$x \in F_x$. -/
theorem sum_mul_bitReal_permMatrix {N : ℕ} {x : PermBits N} (hx : IsPermMatrix x)
    (t : Fin N) (f : Fin N → ℝ) :
    ∑ i : Fin N, f i * bitReal (x t i) = f (permOfMatrix x hx t) := by
  have hcongr : ∑ i : Fin N, f i * bitReal (x t i) =
      ∑ i : Fin N, if permOfMatrix x hx t = i then f i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : permOfMatrix x hx t = i
    · have htrue : x t i = true := (permOfMatrix_spec hx t i).mpr h
      simp [htrue, h]
    · have hfalse : x t i = false := permOfMatrix_eq_false_of_ne hx h
      simp [hfalse, h]
  rw [hcongr]
  simp

/-- Maximum customer demand $\max_{i} q_i$ (taking value `0` when $N = 0$). -/
def maxDemand {N : ℕ} (inst : CVRPInstance N) : ℕ :=
  Finset.univ.sup inst.demand

theorem le_maxDemand {N : ℕ} (inst : CVRPInstance N) (i : Fin N) :
    inst.demand i ≤ maxDemand inst :=
  Finset.le_sup (Finset.mem_univ i)

theorem maxDemand_le_capacity {N : ℕ} (inst : CVRPInstance N) :
    maxDemand inst ≤ inst.capacity :=
  Finset.sup_le fun i _ ↦ inst.demand_le_capacity i

/-- Minimum customer demand $\min_i q_i$ for a non-empty customer set ($N \ge 1$). -/
def minDemand {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) inst.demand

theorem minDemand_le {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (i : Fin N) :
    minDemand hN inst ≤ inst.demand i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Number of qubits in register $d$:
$K = \lceil \log_2(Q + \max(q) + 1) \rceil$ (`main.tex:534, 606, 665`). -/
def demandQubits {N : ℕ} (inst : CVRPInstance N) : ℕ :=
  Nat.clog 2 (inst.capacity + maxDemand inst + 1)

/-- The demand register width $K = \lceil \log_2(Q + \max(q) + 1) \rceil$ strictly exceeds
$Q + \max(q)$, guaranteeing zero modular overflow during Algorithm 2 (`main.tex:664-665`). -/
theorem capacity_add_maxDemand_lt_two_pow {N : ℕ} (inst : CVRPInstance N) :
    inst.capacity + maxDemand inst < 2 ^ demandQubits inst := by
  have hle : inst.capacity + maxDemand inst + 1 ≤ 2 ^ demandQubits inst :=
    Nat.le_pow_clog (by decide : 1 < 2) (inst.capacity + maxDemand inst + 1)
  omega

/-- Every single customer demand strictly fits inside the $K$-qubit register $d$. -/
theorem demand_lt_two_pow_demandQubits {N : ℕ} (inst : CVRPInstance N) (i : Fin N) :
    inst.demand i < 2 ^ demandQubits inst := by
  have h1 := inst.demand_le_capacity i
  have h2 := capacity_add_maxDemand_lt_two_pow inst
  omega

/-- For $Q + \max(q) \ge 1$, the demand register uses at least $1$ qubit. -/
theorem demandQubits_pos {N : ℕ} (inst : CVRPInstance N)
    (hpos : 1 ≤ inst.capacity + maxDemand inst) : 0 < demandQubits inst :=
  Nat.clog_pos (by decide : 1 < 2) (by omega)

/-- Characterization of `demandQubits inst` as the minimal bit-width strictly exceeding
$Q + \max(q)$ (`main.tex:534, 665`). -/
theorem demandQubits_le_iff {N : ℕ} (inst : CVRPInstance N) {k : ℕ} :
    demandQubits inst ≤ k ↔ inst.capacity + maxDemand inst < 2 ^ k := by
  rw [demandQubits, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  omega

end Papers.arxiv_2308_08785

end
