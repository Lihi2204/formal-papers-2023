module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Nodal Network Economic Dispatch Types and Formulation `(3a)–(3f)`

Core data types and LP formulation for the nodal network-constrained economic dispatch problem
`(3a)–(3f)` from Section III-A of David
Cardona-Vasquez, Thomas Klatzer, and Sonja Wogrin, *Enhancing Time Series Aggregation For Power
System Optimization Models: Incorporating Network and Ramping Constraints* (`arXiv:2310.19369v1`).

## Main declarations

- `Papers.arxiv_2310_19369.NodalNetwork`, `Papers.arxiv_2310_19369.NwHourlyDispatch`,
  `Papers.arxiv_2310_19369.NwHourlyDual`.
- `Papers.arxiv_2310_19369.nwBusGen`, `Papers.arxiv_2310_19369.nwHourlyObj`,
  `Papers.arxiv_2310_19369.IsNwHourlyFeasible`, `Papers.arxiv_2310_19369.IsNwFullFeasible`,
  `Papers.arxiv_2310_19369.IsNwHourlyOptimal`, `Papers.arxiv_2310_19369.nwFullObj`,
  `Papers.arxiv_2310_19369.nwFullObj_eq_sum_nwHourlyObj`,
  `Papers.arxiv_2310_19369.IsNwFullOptimal`.
- `Papers.arxiv_2310_19369.IsNwHourlyDualFeasible`,
  `Papers.arxiv_2310_19369.nwHourlyDualObj`,
  `Papers.arxiv_2310_19369.IsNwHourlyDualOptimal`.

## Source correspondence

- `bare_jrnl.tex`, Section III-A (`\label{ssec:basisNetwork}`,
  lines 749–765): Equations `(3a)–(3f)`, making nonnegativity
  `0 ≤ nsp` and `0 ≤ f` as well as per-corridor bounds `lineCap` explicit.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Nodal network and dispatch carrier structures -/

/-- Nodal network-constrained economic dispatch problem parameters over buses `Node`, wind units
`W`, and thermal units `Th`. -/
@[ext]
structure NodalNetwork (Node W Th : Type*) where
  /-- Bus hosting each wind generator `w`. -/
  windBus : W → Node
  /-- Bus hosting each thermal generator `t`. -/
  thermBus : Th → Node
  /-- Lower generation limit of each wind unit (MW). -/
  pWMin : W → ℝ
  /-- Installed capacity of each wind unit (MW). -/
  pWMax : W → ℝ
  /-- Lower generation limit of each thermal unit (MW). -/
  pTMin : Th → ℝ
  /-- Installed capacity of each thermal unit (MW). -/
  pTMax : Th → ℝ
  /-- Variable production cost of each wind unit (€/MWh). -/
  cW : W → ℝ
  /-- Variable production cost of each thermal unit (€/MWh). -/
  cT : Th → ℝ
  /-- Non-supplied power penalty cost (€/MWh). -/
  cNsp : ℝ
  /-- Linear transmission cost (€/MWh). -/
  cN : ℝ
  /-- Maximum total export capacity out of each bus (MW). -/
  outCap : Node → ℝ
  /-- Maximum total import capacity into each bus (MW). -/
  inCap : Node → ℝ
  /-- Directed flow limit on each transmission corridor `(i, j)` (MW). -/
  lineCap : Node → Node → ℝ

/-- Single-hour decision vector for the nodal network-constrained economic dispatch LP. -/
@[ext]
structure NwHourlyDispatch (Node W Th : Type*) where
  /-- Power dispatched by each wind generator (MWh). -/
  pW : W → ℝ
  /-- Power dispatched by each thermal generator (MWh). -/
  pT : Th → ℝ
  /-- Non-supplied power at each bus (MWh). -/
  nsp : Node → ℝ
  /-- Directed power flow along corridor `(i, j)` (MWh). -/
  f : Node → Node → ℝ

/-- Dual multiplier vector for a single hour of the network-constrained economic dispatch LP. -/
@[ext]
structure NwHourlyDual (Node W Th : Type*) where
  /-- Dual multiplier for nodal power balance at each bus `i`. -/
  lam : Node → ℝ
  /-- Dual multiplier for the upper generation limit of each wind unit `w`. -/
  muW : W → ℝ
  /-- Dual multiplier for the upper generation limit of each thermal unit `t`. -/
  muT : Th → ℝ
  /-- Dual multiplier for total export capacity out of each bus `i`. -/
  nuOut : Node → ℝ
  /-- Dual multiplier for total import capacity into each bus `i`. -/
  nuIn : Node → ℝ
  /-- Dual multiplier for directed flow capacity on corridor `(i, j)`. -/
  muLine : Node → Node → ℝ

/-! ### 2. Primal objectives, feasibility, and optimality `(3a)–(3f)` -/

section DispatchGen
variable {Node W Th : Type*} [Fintype W] [Fintype Th]

/-- Total generation dispatched at bus `i` (`∑_{g ∈ i} p_{g,k}` in `(3d)`). -/
noncomputable def nwBusGen (net : NodalNetwork Node W Th)
    (x : NwHourlyDispatch Node W Th) (i : Node) : ℝ :=
  let _ := Classical.decEq Node
  (∑ w, if net.windBus w = i then x.pW w else 0) +
    (∑ t, if net.thermBus t = i then x.pT t else 0)

lemma nwBusGen_def (net : NodalNetwork Node W Th) (x : NwHourlyDispatch Node W Th)
    (i : Node) : nwBusGen net x i = let _ := Classical.decEq Node
      (∑ w, if net.windBus w = i then x.pW w else 0) +
        (∑ t, if net.thermBus t = i then x.pT t else 0) := rfl

end DispatchGen

section DispatchHourly
variable {K Node W Th : Type*} [Fintype Node] [Fintype W] [Fintype Th]

/-- Single-hour total operating and transmission cost. -/
def nwHourlyObj (net : NodalNetwork Node W Th) (x : NwHourlyDispatch Node W Th) : ℝ :=
  (∑ w, net.cW w * x.pW w) + (∑ t, net.cT t * x.pT t) +
    (∑ i, net.cNsp * x.nsp i) + ∑ i, ∑ j, net.cN * x.f j i

lemma nwHourlyObj_def (net : NodalNetwork Node W Th) (x : NwHourlyDispatch Node W Th) :
    nwHourlyObj net x = (∑ w, net.cW w * x.pW w) + (∑ t, net.cT t * x.pT t) +
      (∑ i, net.cNsp * x.nsp i) + ∑ i, ∑ j, net.cN * x.f j i := rfl

/-- Single-hour feasibility for `(3b)–(3f)` together with nonnegativity and per-line bounds. -/
def IsNwHourlyFeasible (net : NodalNetwork Node W Th) (cf : ℝ) (demand : Node → ℝ)
    (x : NwHourlyDispatch Node W Th) : Prop :=
  (∀ w, net.pWMin w ≤ x.pW w ∧ x.pW w ≤ cf * net.pWMax w) ∧
  (∀ t, net.pTMin t ≤ x.pT t ∧ x.pT t ≤ net.pTMax t) ∧
  (∀ i, (∑ j, x.f j i) - (∑ j, x.f i j) + x.nsp i + nwBusGen net x i = demand i) ∧
  (∀ i, ∑ j, x.f i j ≤ net.outCap i) ∧ (∀ i, ∑ j, x.f j i ≤ net.inCap i) ∧
  (∀ i, 0 ≤ x.nsp i) ∧ (∀ i j, 0 ≤ x.f i j ∧ x.f i j ≤ net.lineCap i j)

@[simp, grind =]
lemma isNwHourlyFeasible_iff {net : NodalNetwork Node W Th} {cf : ℝ}
    {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th} :
    IsNwHourlyFeasible net cf demand x ↔
      (∀ w, net.pWMin w ≤ x.pW w ∧ x.pW w ≤ cf * net.pWMax w) ∧
      (∀ t, net.pTMin t ≤ x.pT t ∧ x.pT t ≤ net.pTMax t) ∧
      (∀ i, (∑ j, x.f j i) - (∑ j, x.f i j) + x.nsp i + nwBusGen net x i = demand i) ∧
      (∀ i, ∑ j, x.f i j ≤ net.outCap i) ∧ (∀ i, ∑ j, x.f j i ≤ net.inCap i) ∧
      (∀ i, 0 ≤ x.nsp i) ∧ (∀ i j, 0 ≤ x.f i j ∧ x.f i j ≤ net.lineCap i j) := Iff.rfl

/-- Full-horizon feasibility for the network-constrained economic dispatch LP `(3b)–(3f)`. -/
def IsNwFullFeasible (net : NodalNetwork Node W Th) (cf : K → ℝ)
    (demand : K → Node → ℝ) (x : K → NwHourlyDispatch Node W Th) : Prop :=
  ∀ k, IsNwHourlyFeasible net (cf k) (demand k) (x k)

@[simp, grind =]
lemma isNwFullFeasible_iff {net : NodalNetwork Node W Th} {cf : K → ℝ}
    {demand : K → Node → ℝ} {x : K → NwHourlyDispatch Node W Th} :
    IsNwFullFeasible net cf demand x ↔ ∀ k, IsNwHourlyFeasible net (cf k) (demand k) (x k) :=
  Iff.rfl

/-- Single-hour optimality for the network-constrained economic dispatch LP. -/
def IsNwHourlyOptimal (net : NodalNetwork Node W Th) (cf : ℝ) (demand : Node → ℝ)
    (x : NwHourlyDispatch Node W Th) : Prop :=
  IsNwHourlyFeasible net cf demand x ∧
    ∀ x', IsNwHourlyFeasible net cf demand x' → nwHourlyObj net x ≤ nwHourlyObj net x'

@[simp, grind =]
lemma isNwHourlyOptimal_iff {net : NodalNetwork Node W Th} {cf : ℝ}
    {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th} :
    IsNwHourlyOptimal net cf demand x ↔ IsNwHourlyFeasible net cf demand x ∧
      ∀ x', IsNwHourlyFeasible net cf demand x' →
        nwHourlyObj net x ≤ nwHourlyObj net x' := Iff.rfl

end DispatchHourly

section DispatchFull
variable {K Node W Th : Type*} [Fintype K] [Fintype Node] [Fintype W] [Fintype Th]

/-- Full multi-hour network-constrained economic dispatch objective (`(3a)`). -/
def nwFullObj (net : NodalNetwork Node W Th) (x : K → NwHourlyDispatch Node W Th) : ℝ :=
  (∑ k, ∑ w, net.cW w * (x k).pW w) + (∑ k, ∑ t, net.cT t * (x k).pT t) +
    (∑ k, ∑ i, net.cNsp * (x k).nsp i) + ∑ k, ∑ i, ∑ j, net.cN * (x k).f j i

lemma nwFullObj_def (net : NodalNetwork Node W Th) (x : K → NwHourlyDispatch Node W Th) :
    nwFullObj net x = (∑ k, ∑ w, net.cW w * (x k).pW w) +
      (∑ k, ∑ t, net.cT t * (x k).pT t) + (∑ k, ∑ i, net.cNsp * (x k).nsp i) +
      ∑ k, ∑ i, ∑ j, net.cN * (x k).f j i := rfl

/-- The full network ED objective `(3a)` decomposes additively over hours. -/
theorem nwFullObj_eq_sum_nwHourlyObj (net : NodalNetwork Node W Th)
    (x : K → NwHourlyDispatch Node W Th) : nwFullObj net x = ∑ k, nwHourlyObj net (x k) := by
  simp only [nwFullObj_def, nwHourlyObj_def, Finset.sum_add_distrib]

/-- Full-horizon optimality for the network-constrained economic dispatch LP `(3a)–(3f)`. -/
def IsNwFullOptimal (net : NodalNetwork Node W Th) (cf : K → ℝ)
    (demand : K → Node → ℝ) (x : K → NwHourlyDispatch Node W Th) : Prop :=
  IsNwFullFeasible net cf demand x ∧
    ∀ x', IsNwFullFeasible net cf demand x' → nwFullObj net x ≤ nwFullObj net x'

@[simp, grind =]
lemma isNwFullOptimal_iff {net : NodalNetwork Node W Th} {cf : K → ℝ}
    {demand : K → Node → ℝ} {x : K → NwHourlyDispatch Node W Th} :
    IsNwFullOptimal net cf demand x ↔ IsNwFullFeasible net cf demand x ∧
      ∀ x', IsNwFullFeasible net cf demand x' → nwFullObj net x ≤ nwFullObj net x' := Iff.rfl

end DispatchFull

/-! ### 3. Dual feasibility, objective, and optimality for `(3a)–(3f)` -/

section DualFeas
variable {Node W Th : Type*}

/-- Dual feasibility for the single-hour network-constrained economic dispatch LP. Note that dual
feasibility depends only on the network and unit parameters `net`, not on hourly `cf` or
`demand`. -/
def IsNwHourlyDualFeasible (net : NodalNetwork Node W Th)
    (d : NwHourlyDual Node W Th) : Prop :=
  (∀ w, 0 ≤ d.muW w) ∧ (∀ t, 0 ≤ d.muT t) ∧ (∀ i, 0 ≤ d.nuOut i) ∧
  (∀ i, 0 ≤ d.nuIn i) ∧ (∀ i j, 0 ≤ d.muLine i j) ∧
  (∀ w, d.lam (net.windBus w) - d.muW w ≤ net.cW w) ∧
  (∀ t, d.lam (net.thermBus t) - d.muT t ≤ net.cT t) ∧
  (∀ i, d.lam i ≤ net.cNsp) ∧
  (∀ i j, d.lam j - d.lam i - d.nuOut i - d.nuIn j - d.muLine i j ≤ net.cN)

@[simp, grind =]
lemma isNwHourlyDualFeasible_iff {net : NodalNetwork Node W Th}
    {d : NwHourlyDual Node W Th} : IsNwHourlyDualFeasible net d ↔
      (∀ w, 0 ≤ d.muW w) ∧ (∀ t, 0 ≤ d.muT t) ∧ (∀ i, 0 ≤ d.nuOut i) ∧
      (∀ i, 0 ≤ d.nuIn i) ∧ (∀ i j, 0 ≤ d.muLine i j) ∧
      (∀ w, d.lam (net.windBus w) - d.muW w ≤ net.cW w) ∧
      (∀ t, d.lam (net.thermBus t) - d.muT t ≤ net.cT t) ∧
      (∀ i, d.lam i ≤ net.cNsp) ∧
      (∀ i j, d.lam j - d.lam i - d.nuOut i - d.nuIn j - d.muLine i j ≤ net.cN) := Iff.rfl

end DualFeas

section DualDefs
variable {Node W Th : Type*} [Fintype Node] [Fintype W] [Fintype Th]

/-- Single-hour dual objective value evaluated at capacity factor `cf` and nodal demand `demand`. -/
def nwHourlyDualObj (net : NodalNetwork Node W Th) (cf : ℝ) (demand : Node → ℝ)
    (d : NwHourlyDual Node W Th) : ℝ :=
  (∑ i, d.lam i * demand i) +
    (∑ w, ((net.cW w - d.lam (net.windBus w) + d.muW w) * net.pWMin w -
      d.muW w * (cf * net.pWMax w))) +
    (∑ t, ((net.cT t - d.lam (net.thermBus t) + d.muT t) * net.pTMin t -
      d.muT t * net.pTMax t)) -
    (∑ i, d.nuOut i * net.outCap i) - (∑ i, d.nuIn i * net.inCap i) -
    (∑ i, ∑ j, d.muLine i j * net.lineCap i j)

lemma nwHourlyDualObj_def (net : NodalNetwork Node W Th) (cf : ℝ) (demand : Node → ℝ)
    (d : NwHourlyDual Node W Th) : nwHourlyDualObj net cf demand d =
      (∑ i, d.lam i * demand i) +
        (∑ w, ((net.cW w - d.lam (net.windBus w) + d.muW w) * net.pWMin w -
          d.muW w * (cf * net.pWMax w))) +
        (∑ t, ((net.cT t - d.lam (net.thermBus t) + d.muT t) * net.pTMin t -
          d.muT t * net.pTMax t)) -
        (∑ i, d.nuOut i * net.outCap i) - (∑ i, d.nuIn i * net.inCap i) -
        (∑ i, ∑ j, d.muLine i j * net.lineCap i j) := rfl

/-- Single-hour dual optimality for the network-constrained economic dispatch LP. -/
def IsNwHourlyDualOptimal (net : NodalNetwork Node W Th) (cf : ℝ) (demand : Node → ℝ)
    (d : NwHourlyDual Node W Th) : Prop :=
  IsNwHourlyDualFeasible net d ∧
    ∀ d', IsNwHourlyDualFeasible net d' →
      nwHourlyDualObj net cf demand d' ≤ nwHourlyDualObj net cf demand d

@[simp, grind =]
lemma isNwHourlyDualOptimal_iff {net : NodalNetwork Node W Th} {cf : ℝ}
    {demand : Node → ℝ} {d : NwHourlyDual Node W Th} :
    IsNwHourlyDualOptimal net cf demand d ↔ IsNwHourlyDualFeasible net d ∧
      ∀ d', IsNwHourlyDualFeasible net d' →
        nwHourlyDualObj net cf demand d' ≤ nwHourlyDualObj net cf demand d := Iff.rfl

end DualDefs

section Projections

variable {K Node W Th : Type*}

lemma IsNwHourlyFeasible.pW_bounds [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyFeasible net cf demand x) (w : W) :
    net.pWMin w ≤ x.pW w ∧ x.pW w ≤ cf * net.pWMax w := h.1 w

lemma IsNwHourlyFeasible.pT_bounds [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyFeasible net cf demand x) (t : Th) :
    net.pTMin t ≤ x.pT t ∧ x.pT t ≤ net.pTMax t := h.2.1 t

lemma IsNwHourlyFeasible.balance_eq [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyFeasible net cf demand x) (i : Node) :
    (∑ j, x.f j i) - (∑ j, x.f i j) + x.nsp i + nwBusGen net x i = demand i := h.2.2.1 i

lemma IsNwHourlyFeasible.out_le [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyFeasible net cf demand x) (i : Node) : ∑ j, x.f i j ≤ net.outCap i :=
  h.2.2.2.1 i

lemma IsNwHourlyFeasible.in_le [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyFeasible net cf demand x) (i : Node) : ∑ j, x.f j i ≤ net.inCap i :=
  h.2.2.2.2.1 i

lemma IsNwHourlyFeasible.nsp_nonneg [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyFeasible net cf demand x) (i : Node) : 0 ≤ x.nsp i := h.2.2.2.2.2.1 i

lemma IsNwHourlyFeasible.f_bounds [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyFeasible net cf demand x) (i j : Node) :
    0 ≤ x.f i j ∧ x.f i j ≤ net.lineCap i j := h.2.2.2.2.2.2 i j

lemma IsNwHourlyOptimal.isNwHourlyFeasible [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyOptimal net cf demand x) : IsNwHourlyFeasible net cf demand x := h.1

lemma IsNwHourlyOptimal.le_obj [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {x x' : NwHourlyDispatch Node W Th}
    (h : IsNwHourlyOptimal net cf demand x) (h' : IsNwHourlyFeasible net cf demand x') :
    nwHourlyObj net x ≤ nwHourlyObj net x' := h.2 x' h'

lemma IsNwFullOptimal.isNwFullFeasible [Fintype K] [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : K → ℝ} {demand : K → Node → ℝ}
    {x : K → NwHourlyDispatch Node W Th} (h : IsNwFullOptimal net cf demand x) :
    IsNwFullFeasible net cf demand x := h.1

lemma IsNwFullOptimal.le_obj [Fintype K] [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : K → ℝ} {demand : K → Node → ℝ}
    {x x' : K → NwHourlyDispatch Node W Th} (h : IsNwFullOptimal net cf demand x)
    (h' : IsNwFullFeasible net cf demand x') : nwFullObj net x ≤ nwFullObj net x' := h.2 x' h'

lemma IsNwHourlyDualOptimal.isNwHourlyDualFeasible [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {d : NwHourlyDual Node W Th}
    (h : IsNwHourlyDualOptimal net cf demand d) : IsNwHourlyDualFeasible net d := h.1

lemma IsNwHourlyDualOptimal.le_dualObj [Fintype Node] [Fintype W] [Fintype Th]
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ} {d d' : NwHourlyDual Node W Th}
    (h : IsNwHourlyDualOptimal net cf demand d) (h' : IsNwHourlyDualFeasible net d') :
    nwHourlyDualObj net cf demand d' ≤ nwHourlyDualObj net cf demand d := h.2 d' h'

end Projections

end Papers.arxiv_2310_19369
