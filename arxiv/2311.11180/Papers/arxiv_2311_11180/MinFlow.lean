module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kamiar Asgari, Michael J. Neely,
"Nonsmooth Projection-Free Optimization with Functional Constraints", arXiv:2311.11180,
https://arxiv.org/abs/2311.11180. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.NonsmoothOptimization.ConvexMcShane

/-!
# Minimum-Cost Flow Reformulations and Auxiliary-Set McShane–Whitney Example

Formalization of Section 4.2 (Minimum-Cost Flow in a Convex-Cost Network, Table 1) and Appendix D
(Auxiliary Set Selection & 1D `max (exp (-x)) (exp x)` example) from Kamiar Asgari and Michael J.
Neely, *Nonsmooth Projection-Free Optimization with Functional Constraints* (`arXiv:2311.11180`).

## Main declarations

- **Min-Flow sets & functions**: `flowDemand`, `flowPolytope`, `capacitatedFlowSet`, `flowBoxSet`,
  `minFlowCost`, `capConstraint`, `dagWitness_flow_mem_capacitatedFlowSet`.
- **DAG cut bound & Table 1 reformulations**: `flow_le_demand_of_dag`,
  `flowPolytope_subset_flowBoxSet`, `capacitatedFlowSet_subset_flowBoxSet`,
  `mem_capacitatedFlowSet_iff_mem_flowPolytope_and_capConstraint_le_zero`.
- **Convexity, compactness, & Lipschitz regularity**: `convex_flowPolytope`,
  `isClosed_flowPolytope`, `convex_capacitatedFlowSet`, `isClosed_capacitatedFlowSet`,
  `convex_flowBoxSet`, `isClosed_flowBoxSet`, `isCompact_flowBoxSet`,
  `isCompact_flowPolytope_of_dag`, `isCompact_capacitatedFlowSet`, `convexOn_minFlowCost`,
  `lipschitzWith_minFlowCost`, `convexOn_capConstraint`, `lipschitzWith_capConstraint`.
- **Appendix D example**: `auxExpFun`, `auxExpDomain`, `auxExpBall`, `convexOn_auxExpFun`,
  `diam_auxExpDomain`, `not_exists_lipschitzWith_auxExpFun`, `auxExpBall_eq_Icc`,
  `auxExpDomain_subset_auxExpBall`, `lipschitzOnWith_auxExpFun_domain`,
  `lipschitzOnWith_auxExpFun_ball`, `appendixD_mcShaneExtension_properties`.

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{sec:second-experiment}`, `\label{tab1}`: `flowDemand`,
  `flowPolytope`, `capacitatedFlowSet`, `flowBoxSet`, `minFlowCost`, `capConstraint`,
  `flow_le_demand_of_dag`, `flowPolytope_subset_flowBoxSet`,
  `capacitatedFlowSet_subset_flowBoxSet`, `isCompact_flowPolytope_of_dag`,
  `isCompact_capacitatedFlowSet`, `convexOn_minFlowCost`, `lipschitzWith_minFlowCost`,
  `convexOn_capConstraint`, `lipschitzWith_capConstraint`,
  `mem_capacitatedFlowSet_iff_mem_flowPolytope_and_capConstraint_le_zero`.
- `\label{apx: Y}`, `\label{eq:mack-whit}`: `auxExpFun`, `auxExpDomain`, `auxExpBall`,
  `convexOn_auxExpFun`, `not_exists_lipschitzWith_auxExpFun`, `diam_auxExpDomain`,
  `auxExpBall_eq_Icc`, `auxExpDomain_subset_auxExpBall`, `lipschitzOnWith_auxExpFun_domain`,
  `lipschitzOnWith_auxExpFun_ball`, `appendixD_mcShaneExtension_properties`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11180

open Metric Set
open scoped NNReal

section FlowEdgeObjects

variable {V : Type*}

/-- Auxiliary projection box $\mathcal{Y}_{\mathrm{box}} = \{x : 0 \le x_e \le \max(d, k_e)\}$. -/
def flowBoxSet (E : Finset (V × V)) (d : ℝ) (k : E → ℝ) : Set (EuclideanSpace ℝ E) :=
  {x | ∀ e : E, 0 ≤ x e ∧ x e ≤ max d (k e)}
theorem flowBoxSet_def (E : Finset (V × V)) (d : ℝ) (k : E → ℝ) :
    flowBoxSet E d k = {x | ∀ e : E, 0 ≤ x e ∧ x e ≤ max d (k e)} := rfl
@[simp, grind =] theorem mem_flowBoxSet_iff {E : Finset (V × V)} {d : ℝ} {k : E → ℝ}
    {x : EuclideanSpace ℝ E} : x ∈ flowBoxSet E d k ↔ ∀ e : E, 0 ≤ x e ∧ x e ≤ max d (k e) :=
  Iff.rfl

/-- Piecewise-linear convex network flow objective `f(x) = ∑ e, max (a e * x e + b e) (c e)`. -/
def minFlowCost {E : Finset (V × V)} (a b c : E → ℝ) (x : EuclideanSpace ℝ E) : ℝ :=
  ∑ e : E, max (a e * x e + b e) (c e)
theorem minFlowCost_def {E : Finset (V × V)} (a b c : E → ℝ) (x : EuclideanSpace ℝ E) :
    minFlowCost a b c x = ∑ e : E, max (a e * x e + b e) (c e) := rfl

/-- Functional capacity constraint `h_cap(x) = max_{e ∈ E} (x e - k e)` for a nonempty edge set. -/
def capConstraint {E : Finset (V × V)} [Nonempty E] (k : E → ℝ) (x : EuclideanSpace ℝ E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun e : E ↦ x e - k e)
theorem capConstraint_def {E : Finset (V × V)} [Nonempty E] (k : E → ℝ) (x : EuclideanSpace ℝ E) :
    capConstraint k x = Finset.univ.sup' Finset.univ_nonempty (fun e : E ↦ x e - k e) := rfl
@[simp, grind =] theorem capConstraint_le_iff {E : Finset (V × V)} [Nonempty E] {k : E → ℝ}
    {x : EuclideanSpace ℝ E} {r : ℝ} : capConstraint k x ≤ r ↔ ∀ e : E, x e - k e ≤ r := by
  simp [capConstraint_def, Finset.sup'_le_iff]

/-- `flowBoxSet E d k` is convex in `EuclideanSpace ℝ E`. -/
theorem convex_flowBoxSet (E : Finset (V × V)) (d : ℝ) (k : E → ℝ) :
    Convex ℝ (flowBoxSet E d k) := fun _ hx _ hy _ _ ha hb hab e ↦
  ⟨add_nonneg (mul_nonneg ha (hx e).1) (mul_nonneg hb (hy e).1),
    (add_le_add (mul_le_mul_of_nonneg_left (hx e).2 ha)
      (mul_le_mul_of_nonneg_left (hy e).2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩

/-- `flowBoxSet E d k` is closed in `EuclideanSpace ℝ E`. -/
theorem isClosed_flowBoxSet (E : Finset (V × V)) (d : ℝ) (k : E → ℝ) :
    IsClosed (flowBoxSet E d k) := by
  rw [show flowBoxSet E d k =
      ⋂ e : E, ({x : EuclideanSpace ℝ E | 0 ≤ x e} ∩ {x | x e ≤ max d (k e)}) by
    ext x; simp [flowBoxSet_def]]
  exact isClosed_iInter fun e : E ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ e)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ e) continuous_const)

/-- `flowBoxSet E d k` is compact in `EuclideanSpace ℝ E`. -/
theorem isCompact_flowBoxSet (E : Finset (V × V)) (d : ℝ) (k : E → ℝ) :
    IsCompact (flowBoxSet E d k) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_flowBoxSet E d k)
    ((Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ E)).mpr
      ⟨Real.sqrt (∑ e : E, (max 0 (max d (k e))) ^ 2), fun x hx ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hx e).1]
  exact pow_le_pow_left₀ (hx e).1 ((hx e).2.trans (le_max_right _ _)) 2

/-- `minFlowCost a b c` is globally convex on `EuclideanSpace ℝ E`. -/
theorem convexOn_minFlowCost {E : Finset (V × V)} (a b c : E → ℝ) :
    ConvexOn ℝ Set.univ (minFlowCost a b c) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [minFlowCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ max_le ?_ ?_
  · change a e * (α * x e + β * y e) + b e ≤ _
    rw [show a e * (α * x e + β * y e) + b e = α * (a e * x e + b e) + β * (a e * y e + b e) by
      linear_combination -b e * hαβ]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)
  · exact (show c e = α * c e + β * c e by linear_combination -c e * hαβ).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hα)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ))

/-- `minFlowCost a b c` is globally Lipschitz with constant `√(∑ e, (a e) ^ 2)`. -/
theorem lipschitzWith_minFlowCost {E : Finset (V × V)} (a b c : E → ℝ) :
    LipschitzWith ⟨Real.sqrt (∑ e : E, (a e) ^ 2), Real.sqrt_nonneg _⟩ (minFlowCost a b c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, minFlowCost_def, minFlowCost_def, ← Finset.sum_sub_distrib]
  change |∑ e : E, (max (a e * x e + b e) (c e) - max (a e * y e + b e) (c e))| ≤
    Real.sqrt (∑ e : E, (a e) ^ 2) * ‖x - y‖
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦
    (abs_max_sub_max_le_abs (a e * x e + b e) (a e * y e + b e) (c e)).trans_eq
      (by rw [show (a e * x e + b e) - (a e * y e + b e) = a e * (x e - y e) by ring, abs_mul]))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun e : E ↦ |a e|) (fun e ↦ |x e - y e|)
  simp only [sq_abs] at hcs
  have hnorm : Real.sqrt (∑ e : E, (x e - y e) ^ 2) = ‖x - y‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ by simp [PiLp.sub_apply, Real.norm_eq_abs]
  rw [hnorm] at hcs; exact h1.trans hcs

/-- `capConstraint k` is globally convex on `EuclideanSpace ℝ E`. -/
theorem convexOn_capConstraint {E : Finset (V × V)} [Nonempty E] (k : E → ℝ) :
    ConvexOn ℝ Set.univ (capConstraint k) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul, capConstraint_le_iff]; intro e
  have hx := Finset.le_sup' (fun e' : E ↦ x e' - k e') (Finset.mem_univ e)
  have hy := Finset.le_sup' (fun e' : E ↦ y e' - k e') (Finset.mem_univ e)
  change α * x e + β * y e - k e ≤ α * capConstraint k x + β * capConstraint k y
  have hk : k e = α * k e + β * k e := by linear_combination -k e * hαβ
  rw [capConstraint_def, capConstraint_def]; nlinarith

/-- `capConstraint k` is globally `1`-Lipschitz on `EuclideanSpace ℝ E`. -/
theorem lipschitzWith_capConstraint {E : Finset (V × V)} [Nonempty E] (k : E → ℝ) :
    LipschitzWith 1 (capConstraint k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have hone : ∀ u v : EuclideanSpace ℝ E, capConstraint k u - capConstraint k v ≤ ‖u - v‖ :=
    fun u v ↦ by
      have hle : capConstraint k u ≤ capConstraint k v + ‖u - v‖ := by
        rw [capConstraint_le_iff]; intro e
        have hv := Finset.le_sup' (fun e' : E ↦ v e' - k e') (Finset.mem_univ e)
        have hcoord : u e - v e ≤ ‖u - v‖ :=
          (le_abs_self _).trans (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) e)
        rw [capConstraint_def]; linarith
      linarith
  refine abs_le.mpr ⟨?_, hone x y⟩
  have hsym := hone y x; rw [norm_sub_rev] at hsym; linarith

end FlowEdgeObjects

section FlowConservation

variable {V : Type*} [DecidableEq V]

/-- Net supply/demand vector `r` for routing flow `d` from source `s` to target `t`. -/
def flowDemand (s t : V) (d : ℝ) (i : V) : ℝ := if i = s then d else if i = t then -d else 0
theorem flowDemand_def (s t : V) (d : ℝ) (i : V) :
    flowDemand s t d i = if i = s then d else if i = t then -d else 0 := rfl
@[simp, grind =] theorem flowDemand_source (s t : V) (d : ℝ) : flowDemand s t d s = d := by
  simp [flowDemand_def]
@[simp, grind =] theorem flowDemand_target {s t : V} (hst : s ≠ t) (d : ℝ) :
    flowDemand s t d t = -d := by simp [flowDemand_def, hst.symm]
theorem flowDemand_of_ne {s t i : V} (his : i ≠ s) (hit : i ≠ t) (d : ℝ) :
    flowDemand s t d i = 0 := by simp [flowDemand_def, his, hit]

/-- Uncapacitated flow-conservation polytope $\mathcal{P}$ on directed graph `(V, E)`. -/
def flowPolytope (E : Finset (V × V)) (s t : V) (d : ℝ) : Set (EuclideanSpace ℝ E) :=
  {x | (∀ e : E, 0 ≤ x e) ∧
    ∀ i : V, (∑ e : E with e.1.1 = i, x e) - (∑ e : E with e.1.2 = i, x e) = flowDemand s t d i}
theorem flowPolytope_def (E : Finset (V × V)) (s t : V) (d : ℝ) :
    flowPolytope E s t d = {x | (∀ e : E, 0 ≤ x e) ∧
      ∀ i : V, (∑ e : E with e.1.1 = i, x e) - (∑ e : E with e.1.2 = i, x e) =
        flowDemand s t d i} := rfl
@[simp, grind =] theorem mem_flowPolytope_iff {E : Finset (V × V)} {s t : V} {d : ℝ}
    {x : EuclideanSpace ℝ E} : x ∈ flowPolytope E s t d ↔ (∀ e : E, 0 ≤ x e) ∧
      ∀ i : V, (∑ e : E with e.1.1 = i, x e) - (∑ e : E with e.1.2 = i, x e) =
        flowDemand s t d i := Iff.rfl

/-- Capacitated feasible flow set $\mathcal{X}_{\mathrm{cap}} = \mathcal{P} \cap \{x_e \le k_e\}$.
-/
def capacitatedFlowSet (E : Finset (V × V)) (s t : V) (d : ℝ) (k : E → ℝ) :
    Set (EuclideanSpace ℝ E) := flowPolytope E s t d ∩ {x | ∀ e : E, x e ≤ k e}
theorem capacitatedFlowSet_def (E : Finset (V × V)) (s t : V) (d : ℝ) (k : E → ℝ) :
    capacitatedFlowSet E s t d k = flowPolytope E s t d ∩ {x | ∀ e : E, x e ≤ k e} := rfl
@[simp, grind =] theorem mem_capacitatedFlowSet_iff {E : Finset (V × V)} {s t : V} {d : ℝ}
    {k : E → ℝ} {x : EuclideanSpace ℝ E} :
    x ∈ capacitatedFlowSet E s t d k ↔ x ∈ flowPolytope E s t d ∧ ∀ e : E, x e ≤ k e := Iff.rfl
/-- Equivalence of Formulations 1–2 and Formulations 3–4 ($h_{\mathrm{cap}}(x) \le 0$). -/
theorem mem_capacitatedFlowSet_iff_mem_flowPolytope_and_capConstraint_le_zero
    {E : Finset (V × V)} [Nonempty E] {s t : V} {d : ℝ} {k : E → ℝ} {x : EuclideanSpace ℝ E} :
    x ∈ capacitatedFlowSet E s t d k ↔ x ∈ flowPolytope E s t d ∧ capConstraint k x ≤ 0 := by simp

/-- `flowPolytope E s t d` is convex in `EuclideanSpace ℝ E`. -/
theorem convex_flowPolytope (E : Finset (V × V)) (s t : V) (d : ℝ) :
    Convex ℝ (flowPolytope E s t d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)), fun i ↦ ?_⟩
  have hx' := hx.2 i; have hy' := hy.2 i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination a * hx' + b * hy' + flowDemand s t d i * hab

/-- `flowPolytope E s t d` is closed in `EuclideanSpace ℝ E`. -/
theorem isClosed_flowPolytope (E : Finset (V × V)) (s t : V) (d : ℝ) :
    IsClosed (flowPolytope E s t d) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ E | ∀ e : E, 0 ≤ x e} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun e : E ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ e)
  have h2 : IsClosed {x : EuclideanSpace ℝ E | ∀ i : V,
      (∑ e : E with e.1.1 = i, x e) - (∑ e : E with e.1.2 = i, x e) = flowDemand s t d i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i : V ↦ isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

/-- `capacitatedFlowSet E s t d k` is convex in `EuclideanSpace ℝ E`. -/
theorem convex_capacitatedFlowSet (E : Finset (V × V)) (s t : V) (d : ℝ) (k : E → ℝ) :
    Convex ℝ (capacitatedFlowSet E s t d k) :=
  (convex_flowPolytope E s t d).inter fun _ hx _ hy _ _ ha hb hab e ↦
    (add_le_add (mul_le_mul_of_nonneg_left (hx e) ha)
      (mul_le_mul_of_nonneg_left (hy e) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- `capacitatedFlowSet E s t d k` is closed in `EuclideanSpace ℝ E`. -/
theorem isClosed_capacitatedFlowSet (E : Finset (V × V)) (s t : V) (d : ℝ) (k : E → ℝ) :
    IsClosed (capacitatedFlowSet E s t d k) :=
  (isClosed_flowPolytope E s t d).inter (by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun e : E ↦ isClosed_le (PiLp.continuous_apply 2 _ e) continuous_const)

/-- `capacitatedFlowSet E s t d k ⊆ flowBoxSet E d k` (validating Table 1 Formulation 2). -/
theorem capacitatedFlowSet_subset_flowBoxSet (E : Finset (V × V)) (s t : V) (d : ℝ) (k : E → ℝ) :
    capacitatedFlowSet E s t d k ⊆ flowBoxSet E d k := fun _ hx e ↦
  ⟨hx.1.1 e, (hx.2 e).trans (le_max_right _ _)⟩

/-- `capacitatedFlowSet E s t d k` is compact in `EuclideanSpace ℝ E`. -/
theorem isCompact_capacitatedFlowSet (E : Finset (V × V)) (s t : V) (d : ℝ) (k : E → ℝ) :
    IsCompact (capacitatedFlowSet E s t d k) :=
  (isCompact_flowBoxSet E d k).of_isClosed_subset (isClosed_capacitatedFlowSet E s t d k)
    (capacitatedFlowSet_subset_flowBoxSet E s t d k)

/-- **Topological-order cut bound for DAG flows**: if `(V, E)` admits a strict topological ordering
`ord : V → ℕ` (`ord u < ord v` for every edge `(u, v) ∈ E`) and `0 ≤ d`, then every flow
`x ∈ flowPolytope E s t d` satisfies `x e ≤ d` on every edge `e : E`. -/
theorem flow_le_demand_of_dag {E : Finset (V × V)} {s t : V} {d : ℝ} (hd : 0 ≤ d)
    (ord : V → ℕ) (hord : ∀ e : E, ord e.1.1 < ord e.1.2)
    {x : EuclideanSpace ℝ E} (hx : x ∈ flowPolytope E s t d) (e₀ : E) : x e₀ ≤ d := by
  let S : Finset V := (E.image Prod.fst ∪ E.image Prod.snd).filter (fun v ↦ ord v ≤ ord e₀.1.1)
  have hcons : ∑ v ∈ S, ((∑ e : E with e.1.1 = v, x e) - (∑ e : E with e.1.2 = v, x e)) =
      ∑ v ∈ S, flowDemand s t d v := Finset.sum_congr rfl fun v _ ↦ hx.2 v
  have hdem : ∑ v ∈ S, flowDemand s t d v ≤ d := by
    calc ∑ v ∈ S, flowDemand s t d v ≤ ∑ v ∈ S, (if v = s then d else 0) :=
          Finset.sum_le_sum fun v _ ↦ by rw [flowDemand_def]; split_ifs <;> linarith
      _ = if s ∈ S then d else 0 := by simp [Finset.sum_ite_eq']
      _ ≤ d := by split_ifs <;> linarith
  have hcut : ∑ v ∈ S, ((∑ e : E with e.1.1 = v, x e) - (∑ e : E with e.1.2 = v, x e)) =
      ∑ e : E, ((if e.1.1 ∈ S then x e else 0) - (if e.1.2 ∈ S then x e else 0)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    congr 1 <;> exact Finset.sum_congr rfl fun e _ ↦ by simp [Finset.sum_ite_eq]
  have hterm_nonneg : ∀ e ∈ (Finset.univ : Finset E),
      0 ≤ (if e.1.1 ∈ S then x e else 0) - (if e.1.2 ∈ S then x e else 0) := fun e _ ↦ by
    by_cases h2 : e.1.2 ∈ S
    · have h1 : e.1.1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image] at h2 ⊢
        exact ⟨Or.inl ⟨e.1, e.2, rfl⟩, (hord e).le.trans h2.2⟩
      simp [h1, h2]
    · by_cases h1 : e.1.1 ∈ S <;> simp [h1, h2, hx.1 e]
  have he₀_src : e₀.1.1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ e₀.2), le_rfl⟩
  have he₀_dst : e₀.1.2 ∉ S := fun h ↦ (hord e₀).not_ge (Finset.mem_filter.mp h).2
  have hsingle := Finset.single_le_sum hterm_nonneg (Finset.mem_univ e₀)
  simp only [he₀_src, he₀_dst, ↓reduceIte, sub_zero] at hsingle; linarith

/-- On a directed acyclic graph with `0 ≤ d`, `flowPolytope E s t d ⊆ flowBoxSet E d k`
(validating Table 1 Formulation 4). -/
theorem flowPolytope_subset_flowBoxSet {E : Finset (V × V)} {s t : V} {d : ℝ} (hd : 0 ≤ d)
    (k : E → ℝ) (ord : V → ℕ) (hord : ∀ e : E, ord e.1.1 < ord e.1.2) :
    flowPolytope E s t d ⊆ flowBoxSet E d k := fun _ hx e ↦
  ⟨hx.1 e, (flow_le_demand_of_dag hd ord hord hx e).trans (le_max_left _ _)⟩

/-- On a directed acyclic graph with `0 ≤ d`, `flowPolytope E s t d` is compact. -/
theorem isCompact_flowPolytope_of_dag {E : Finset (V × V)} {s t : V} {d : ℝ} (hd : 0 ≤ d)
    (ord : V → ℕ) (hord : ∀ e : E, ord e.1.1 < ord e.1.2) :
    IsCompact (flowPolytope E s t d) :=
  (isCompact_flowBoxSet E d 0).of_isClosed_subset (isClosed_flowPolytope E s t d)
    (flowPolytope_subset_flowBoxSet hd 0 ord hord)

/-- Concrete non-degenerate DAG witness on `Fin 3` (`0 → 1`, `1 → 2`, `0 → 2`). -/
theorem dagWitness_flow_mem_capacitatedFlowSet :
    let E : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (0, 2)}
    ∃ x : EuclideanSpace ℝ E,
      x ∈ capacitatedFlowSet E (0 : Fin 3) 2 1 (fun _ ↦ 1) ∧ x ∈ flowBoxSet E 1 (fun _ ↦ 1) := by
  intro E
  let f : Fin 3 × Fin 3 → ℝ := fun p ↦ if p = (0, 2) then 0 else 1
  let x : EuclideanSpace ℝ E := WithLp.toLp 2 fun e : E ↦ f e.1
  have hmem : x ∈ capacitatedFlowSet E (0 : Fin 3) 2 1 (fun _ ↦ 1) := by
    refine ⟨⟨fun e ↦ ?_, fun i ↦ ?_⟩, fun e ↦ ?_⟩
    · change 0 ≤ f e.1; dsimp [f]; split_ifs <;> norm_num
    · have hsum : ∀ p : Fin 3 × Fin 3 → Prop, [DecidablePred p] →
          (∑ e : E with p e.1, x e) = ∑ e ∈ E, if p e then f e else 0 := fun p _ ↦ by
        simp only [x, Finset.sum_filter]
        exact Finset.sum_coe_sort E (fun e ↦ if p e then f e else 0)
      rw [hsum (fun e ↦ e.1 = i), hsum (fun e ↦ e.2 = i)]
      fin_cases i <;> simp [E, f, flowDemand_def]
    · change f e.1 ≤ 1; dsimp [f]; split_ifs <;> norm_num
  exact ⟨x, hmem, capacitatedFlowSet_subset_flowBoxSet E 0 2 1 (fun _ ↦ 1) hmem⟩

end FlowConservation

section AppendixDExample

/-- The Appendix D objective `f(x) = max (exp (-x)) (exp x)` on `ℝ`. -/
noncomputable def auxExpFun (x : ℝ) : ℝ := max (Real.exp (-x)) (Real.exp x)
theorem auxExpFun_def (x : ℝ) : auxExpFun x = max (Real.exp (-x)) (Real.exp x) := rfl
@[simp, grind =] theorem auxExpFun_eq_exp_abs (x : ℝ) : auxExpFun x = Real.exp |x| := by
  rw [auxExpFun_def]; rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonpos hx, max_eq_left (Real.exp_le_exp.mpr (by linarith))]

/-- The Appendix D feasible interval `X = [-1, 1]`. -/
def auxExpDomain : Set ℝ := Set.Icc (-1 : ℝ) 1
theorem auxExpDomain_def : auxExpDomain = Set.Icc (-1 : ℝ) 1 := rfl

/-- The Appendix D auxiliary ball `Y = closedBall (1 / 2) 2 = [-3 / 2, 5 / 2]`. -/
noncomputable def auxExpBall : Set ℝ := Metric.closedBall (1 / 2 : ℝ) 2
theorem auxExpBall_def : auxExpBall = Metric.closedBall (1 / 2 : ℝ) 2 := rfl

/-- `auxExpFun` is globally convex on `ℝ`. -/
theorem convexOn_auxExpFun : ConvexOn ℝ Set.univ auxExpFun := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [auxExpFun_def, smul_eq_mul]
  have hpos := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
  have hneg := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at hpos hneg; rw [show -(a * x + b * y) = a * (-x) + b * (-y) by ring]
  exact max_le
    (hneg.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
    (hpos.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))

private lemma lipschitzOnWith_auxExpFun_of_abs_le {R : ℝ} {S : Set ℝ} (hS : ∀ x ∈ S, |x| ≤ R) :
    LipschitzOnWith ⟨Real.exp R, (Real.exp_pos R).le⟩ auxExpFun S := by
  have hone : ∀ {a b : ℝ}, a ≤ b → b ≤ R → Real.exp b - Real.exp a ≤ Real.exp R * (b - a) :=
    fun {a b} hab hbR ↦ by
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos b).le
      rw [← Real.exp_add, show b + (a - b) = a by ring] at hmul
      nlinarith [Real.exp_le_exp.mpr hbR, sub_nonneg.mpr hab]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, auxExpFun_eq_exp_abs, auxExpFun_eq_exp_abs]
  change abs (Real.exp |x| - Real.exp |y|) ≤ Real.exp R * |x - y|
  have h1 : abs (Real.exp |x| - Real.exp |y|) ≤ Real.exp R * abs (|x| - |y|) := by
    rcases le_total |x| |y| with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)),
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]; exact hone hxy (hS y hy)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hone hyx (hS x hx)
  exact h1.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (Real.exp_pos R).le)

/-- `auxExpFun` is `e`-Lipschitz on `auxExpDomain = [-1, 1]`. -/
theorem lipschitzOnWith_auxExpFun_domain :
    LipschitzOnWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩ auxExpFun auxExpDomain :=
  lipschitzOnWith_auxExpFun_of_abs_le fun _ hx ↦ abs_le.mpr ⟨hx.1, hx.2⟩

/-- The diameter of `auxExpDomain = [-1, 1]` is `2`. -/
theorem diam_auxExpDomain : Metric.diam auxExpDomain = 2 := by
  rw [auxExpDomain_def, Real.diam_Icc (by norm_num)]; norm_num
/-- The auxiliary ball `closedBall (1 / 2) 2` equals `[-3 / 2, 5 / 2]`. -/
theorem auxExpBall_eq_Icc : auxExpBall = Set.Icc (-3 / 2 : ℝ) (5 / 2) := by
  rw [auxExpBall_def, Real.closedBall_eq_Icc]; norm_num
/-- The feasible set `[-1, 1]` is contained in the auxiliary ball `closedBall (1 / 2) 2`. -/
theorem auxExpDomain_subset_auxExpBall : auxExpDomain ⊆ auxExpBall := by
  rw [auxExpDomain_def, auxExpBall_eq_Icc]
  exact fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
/-- `auxExpFun` is `e^(5/2)`-Lipschitz on `auxExpBall = closedBall (1 / 2) 2`. -/
theorem lipschitzOnWith_auxExpFun_ball :
    LipschitzOnWith ⟨Real.exp (5 / 2), (Real.exp_pos _).le⟩ auxExpFun auxExpBall := by
  rw [auxExpBall_eq_Icc]
  exact lipschitzOnWith_auxExpFun_of_abs_le fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

/-- `auxExpFun` is not globally Lipschitz on `ℝ`. -/
theorem not_exists_lipschitzWith_auxExpFun : ¬ ∃ K : ℝ≥0, LipschitzWith K auxExpFun := by
  rintro ⟨K, hK⟩
  set t : ℝ := max 0 (Real.log ((K : ℝ) + 1))
  have ht0 : 0 ≤ t := le_max_left _ _
  have hdist := hK.dist_le_mul (t + 1) t
  rw [Real.dist_eq, Real.dist_eq, auxExpFun_eq_exp_abs, auxExpFun_eq_exp_abs,
    show t + 1 - t = 1 by ring, abs_one, mul_one, abs_of_nonneg (show 0 ≤ t + 1 by linarith),
    abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))] at hdist
  have hexp_t : (K : ℝ) + 1 ≤ Real.exp t :=
    (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr (le_max_right _ _))
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : Real.exp (t + 1) - Real.exp t = (Real.exp 1 - 1) * Real.exp t := by
    rw [Real.exp_add]; ring
  nlinarith [Real.exp_pos t]

private lemma mcShane_sub_mul_le {Y : Set ℝ} {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w u : ℝ} (hw : w ∈ Y) (hu : u ∈ Y) (x : ℝ) :
    f w - L * ‖x - w‖ ≤ f u + L * ‖x - u‖ := by
  have h1 : f w - f u ≤ L * ‖w - u‖ := (le_abs_self _).trans (hlip w hw u hu)
  have h2 : ‖w - u‖ ≤ ‖x - w‖ + ‖x - u‖ := by
    calc ‖w - u‖ = ‖(x - u) - (x - w)‖ := by congr 1; ring
      _ ≤ ‖x - u‖ + ‖x - w‖ := norm_sub_le _ _
      _ = ‖x - w‖ + ‖x - u‖ := add_comm _ _
  nlinarith

private lemma mcShane_le {Y : Set ℝ} {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {w : ℝ} (hw : w ∈ Y) (x : ℝ) :
    NonsmoothOptimization.convexMcShaneExtension Y L f x ≤ f w + L * ‖x - w‖ := by
  rw [NonsmoothOptimization.convexMcShaneExtension_def]
  refine csInf_le ⟨f w - L * ‖x - w‖, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact mcShane_sub_mul_le hL hlip hw hu x

private lemma mcShane_eq_of_mem {Y : Set ℝ} {L : ℝ} {f : ℝ → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖)
    {x : ℝ} (hx : x ∈ Y) :
    NonsmoothOptimization.convexMcShaneExtension Y L f x = f x := by
  refine le_antisymm (by simpa using mcShane_le hL hlip hx x) ?_
  rw [NonsmoothOptimization.convexMcShaneExtension_def]
  refine le_csInf (Set.Nonempty.image _ ⟨x, hx⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  simpa using mcShane_sub_mul_le hL hlip hx hu x

private lemma mcShane_sub_le {Y : Set ℝ} {L : ℝ} {f : ℝ → ℝ}
    (hYne : Y.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (x y : ℝ) :
    NonsmoothOptimization.convexMcShaneExtension Y L f x -
      NonsmoothOptimization.convexMcShaneExtension Y L f y ≤ L * ‖x - y‖ := by
  have hle : NonsmoothOptimization.convexMcShaneExtension Y L f x - L * ‖x - y‖ ≤
      NonsmoothOptimization.convexMcShaneExtension Y L f y := by
    rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f y]
    refine le_csInf (hYne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 := mcShane_le hL hlip hw x
    have h2 : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - y) (y - w)
    nlinarith
  linarith

private lemma mcShane_convexOn {Y : Set ℝ} {L : ℝ} {f : ℝ → ℝ}
    (hY : Convex ℝ Y) (hYne : Y.Nonempty) (hf : ConvexOn ℝ Y f)
    (hlip : ∀ x ∈ Y, ∀ y ∈ Y, |f x - f y| ≤ L * ‖x - y‖) (hL : 0 ≤ L) :
    ConvexOn ℝ Set.univ (NonsmoothOptimization.convexMcShaneExtension Y L f) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases ha0 : a = 0
  · simp [ha0, show b = 1 by linarith]
  by_cases hb0 : b = 0
  · simp [show a = 1 by linarith, hb0]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hpair : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y,
      NonsmoothOptimization.convexMcShaneExtension Y L f (a * x₁ + b * x₂) ≤
        a * (f w₁ + L * ‖x₁ - w₁‖) + b * (f w₂ + L * ‖x₂ - w₂‖) := by
    intro w₁ hw₁ w₂ hw₂
    have hle := mcShane_le hL hlip (hY hw₁ hw₂ ha hb hab) (a * x₁ + b * x₂)
    have hf_conv : f (a * w₁ + b * w₂) ≤ a * f w₁ + b * f w₂ := by
      simpa only [smul_eq_mul] using hf.2 hw₁ hw₂ ha hb hab
    have hnorm : ‖(a * x₁ + b * x₂) - (a * w₁ + b * w₂)‖ ≤ a * ‖x₁ - w₁‖ + b * ‖x₂ - w₂‖ := by
      calc ‖(a * x₁ + b * x₂) - (a * w₁ + b * w₂)‖
          = ‖a • (x₁ - w₁) + b • (x₂ - w₂)‖ := by congr 1; simp only [smul_eq_mul]; ring
        _ ≤ ‖a • (x₁ - w₁)‖ + ‖b • (x₂ - w₂)‖ := norm_add_le _ _
        _ = a * ‖x₁ - w₁‖ + b * ‖x₂ - w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    simp only [smul_eq_mul] at hle
    nlinarith
  have hfinal : (NonsmoothOptimization.convexMcShaneExtension Y L f (a * x₁ + b * x₂) -
      b * NonsmoothOptimization.convexMcShaneExtension Y L f x₂) / a ≤
      NonsmoothOptimization.convexMcShaneExtension Y L f x₁ := by
    rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f x₁]
    refine le_csInf (hYne.image _) ?_
    rintro _ ⟨w₁, hw₁, rfl⟩
    dsimp only
    have hstep2 : (NonsmoothOptimization.convexMcShaneExtension Y L f (a * x₁ + b * x₂) -
        a * (f w₁ + L * ‖x₁ - w₁‖)) / b ≤
        NonsmoothOptimization.convexMcShaneExtension Y L f x₂ := by
      rw [NonsmoothOptimization.convexMcShaneExtension_def Y L f x₂]
      refine le_csInf (hYne.image _) ?_
      rintro _ ⟨w₂, hw₂, rfl⟩
      dsimp only; rw [div_le_iff₀ hb_pos]; linarith [hpair w₁ hw₁ w₂ hw₂]
    rw [div_le_iff₀ hb_pos] at hstep2
    rw [div_le_iff₀ ha_pos]; linarith
  rw [div_le_iff₀ ha_pos] at hfinal; linarith

/-- Complete Appendix D McShane–Whitney extension summary for `auxExpFun` from `auxExpDomain`. -/
theorem appendixD_mcShaneExtension_properties :
    let fTilde := NonsmoothOptimization.convexMcShaneExtension auxExpDomain (Real.exp 1) auxExpFun
    ConvexOn ℝ Set.univ fTilde ∧ LipschitzWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩ fTilde ∧
    (∀ x ∈ auxExpDomain, fTilde x = auxExpFun x) ∧
    (∀ x : ℝ, fTilde x = if 1 < x then Real.exp 1 * x
      else if x < -1 then -(Real.exp 1 * x) else auxExpFun x) := by
  have hL : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hYne : auxExpDomain.Nonempty := ⟨0, by norm_num [auxExpDomain_def]⟩
  have hlip : ∀ x ∈ auxExpDomain, ∀ y ∈ auxExpDomain,
      |auxExpFun x - auxExpFun y| ≤ Real.exp 1 * ‖x - y‖ := fun x hx y hy ↦ by
    have h := lipschitzOnWith_auxExpFun_domain.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.dist_eq, ← Real.norm_eq_abs (x - y)] at h
    exact h
  have h1mem : (1 : ℝ) ∈ auxExpDomain := ⟨by norm_num, le_rfl⟩
  have hm1mem : (-1 : ℝ) ∈ auxExpDomain := ⟨le_rfl, by norm_num⟩
  have hf1 : auxExpFun 1 = Real.exp 1 := by rw [auxExpFun_eq_exp_abs, abs_one]
  have hfm1 : auxExpFun (-1) = Real.exp 1 := by rw [auxExpFun_eq_exp_abs, abs_neg, abs_one]
  have heq : ∀ x : ℝ,
      NonsmoothOptimization.convexMcShaneExtension auxExpDomain (Real.exp 1) auxExpFun x =
        if 1 < x then Real.exp 1 * x else if x < -1 then -(Real.exp 1 * x) else auxExpFun x := by
    intro x
    split_ifs with hx1 hxm1
    · apply le_antisymm
      · have hle := mcShane_le hL hlip h1mem x
        rw [hf1, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx1)] at hle; linarith
      · rw [NonsmoothOptimization.convexMcShaneExtension_def]
        refine le_csInf (hYne.image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        dsimp only
        have h := (le_abs_self _).trans (hlip 1 h1mem w hw)
        rw [hf1, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.2)] at h
        rw [Real.norm_eq_abs, abs_of_pos (by linarith [hw.2] : 0 < x - w)]; linarith
    · apply le_antisymm
      · have hle := mcShane_le hL hlip hm1mem x
        rw [hfm1, Real.norm_eq_abs, abs_of_neg (by linarith : x - (-1) < 0)] at hle; linarith
      · rw [NonsmoothOptimization.convexMcShaneExtension_def]
        refine le_csInf (hYne.image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        dsimp only
        have h := (le_abs_self _).trans (hlip (-1) hm1mem w hw)
        rw [hfm1, Real.norm_eq_abs, abs_of_nonpos (by linarith [hw.1] : -1 - w ≤ 0)] at h
        rw [Real.norm_eq_abs, abs_of_neg (by linarith [hw.1] : x - w < 0)]; linarith
    · exact mcShane_eq_of_mem hL hlip ⟨by linarith, by linarith⟩
  have hconv : ConvexOn ℝ Set.univ
      (NonsmoothOptimization.convexMcShaneExtension auxExpDomain (Real.exp 1) auxExpFun) :=
    mcShane_convexOn (convex_Icc (-1 : ℝ) 1) hYne
      (convexOn_auxExpFun.subset (Set.subset_univ _) (convex_Icc (-1 : ℝ) 1)) hlip hL
  have hlip_ext : LipschitzWith ⟨Real.exp 1, hL⟩
      (NonsmoothOptimization.convexMcShaneExtension auxExpDomain (Real.exp 1) auxExpFun) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      change |NonsmoothOptimization.convexMcShaneExtension auxExpDomain (Real.exp 1) auxExpFun x -
        NonsmoothOptimization.convexMcShaneExtension auxExpDomain (Real.exp 1) auxExpFun y| ≤
        Real.exp 1 * ‖x - y‖
      refine abs_le.mpr ⟨?_, mcShane_sub_le hYne hL hlip x y⟩
      have hsym := mcShane_sub_le hYne hL hlip y x
      rw [norm_sub_rev] at hsym; linarith
  refine ⟨hconv, hlip_ext, fun x hx ↦ ?_, heq⟩
  rw [heq x, ite_eq_right (not_lt.mpr hx.2), ite_eq_right (not_lt.mpr hx.1)]

end AppendixDExample

end Papers.arxiv_2311_11180
