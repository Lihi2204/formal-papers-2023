module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Limiting Sets in Digital
   Topology", arXiv:2302.01383 (v1), https://arxiv.org/abs/2302.01383v1. Original paper copyright
   (c) 2023 Laurence Boxer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Basic
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Papers.arxiv_2302_01383.LimitingSets
public import Papers.arxiv_2302_01383.Preliminaries

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Limiting Sets for Retracts, Cartesian Products, and Infinite Digital Images

This module formalizes Sections 7–9 (*Limiting sets and retracts*, *Cartesian products*, and
*Infinite $X$*) of Laurence Boxer, *"Limiting Sets in Digital Topology"*, `arXiv:2302.01383v1`,
under standard Lean axioms on canonical `SimpleGraph` and `Combinatorics.Grid` carriers.

## Main declarations

- **Retracts and limiting sets**: `IsDigitalRetraction.connected_induce`,
  `natCast_floor_graphHausdorffDist_univ`, `exists_dist_le_floor_graphHausdorffDist_univ`,
  `isNMap_of_isDigitalRetraction`, `isLimitingSet_of_isDigitalRetraction`,
  `isNMap_of_isDigitalRetraction_hausdorff`, `isLimitingSet_of_isDigitalRetraction_hausdorff`,
  `singleton_induce_isLimitingSet_zero_zero`, `floor_graphHausdorffDist_univ_singleton_eq`,
  `singleton_isLimitingSet_three_mul_hausdorffDist`,
  `singletonRetract_not_isLimitingSet_hausdorff_witness`,
  `diam_le_two_mul_floor_graphHausdorffDist_singleton`, `singleton_isLimitingSet_zero_two_mul`,
  `singleton_isLimitingSet_zero_diam_and_two_mul_hausdorffDist`.
- **Cartesian and generalized normal products**: `normalProd_adj_iff`, `genNormalProd`,
  `genNormalProd_def`, `genNormalProd_adj`, `genNormalProd_adj_iff_exists_finset`,
  `genNormalProd_mono`, `genNormalProd_top_eq_piStrongProd`, `genNormalProdFinTwoIso`, `piMap`,
  `piMap_def`, `piMap_apply`, `isDigitalContinuous_piMap_of_forall`,
  `isDigitalContinuous_piMap_iff`, `isDigitalContinuous_piMap_genNormalProd_top_iff`,
  `IsLimitingSet.proj_piStrongProd`, `isLimitingSet_proj_genNormalProd_top`.
- **Infinite digital images**: `cylBaseGraph`, `cylEmbed`, `cylInfPt`, `cylInfSet`,
  `cylInfSet_def`, `mem_cylInfSet_iff`, `cylFreezeSet`, `cylFreezeSet_def`,
  `mem_cylFreezeSet_iff`, `cylInfSet_infinite`, `cylInfGraph_connected`, `cylFreezeSet_finite`,
  `cylFreezeSet_nonempty`, `cylFreezeSet_isFreezingSet`, `cylInfGraph_isLimitingSet_zero`,
  `exists_infinite_connected_cuAdj_limitingSet_counterexample`, `intClamp`, `intClamp_def`,
  `gridClamp`, `gridClamp_def`, `gridClamp_apply`, `isDigitalContinuous_gridClamp`,
  `ambientGrid_not_isLimitingSet`, `infinite_cuAdj_not_isLimitingSet_of_finite_retract`,
  `infinite_cuAdj_not_isLimitingSet_of_clamp_closed`, `mulIntSet`, `mulIntSet_def`,
  `mem_mulIntSet_iff`, `mulIntSet_isLimitingSet`, `mulIntSet_zero_not_isLimitingSet`.

## Source correspondence

- **§7 Limiting sets and retracts** (`arXiv:2302.01383v1`, lines 1191–1254):
  - Theorem 7.1 (, lines 1198–1234): `isNMap_of_isDigitalRetraction`,
    `isLimitingSet_of_isDigitalRetraction` (generalized to arbitrary connected graphs with an
    integer distance-cover bound, without requiring $A \neq \emptyset$ or $A \subseteq Y$), and
    `isNMap_of_isDigitalRetraction_hausdorff`, `isLimitingSet_of_isDigitalRetraction_hausdorff`
    (on finite connected graphs using `graphHausdorffDist`).
  - Example 7.2 (, lines 1240–1253):
    `singleton_isLimitingSet_three_mul_hausdorffDist`, counterexample
    `singletonRetract_not_isLimitingSet_hausdorff_witness`, and sharp repairs
    `singleton_isLimitingSet_zero_two_mul`,
    `singleton_isLimitingSet_zero_diam_and_two_mul_hausdorffDist`.
- **§8 Cartesian products** (`arXiv:2302.01383v1`, lines 1255–1348; lines 1349–1409 are uncompiled
  `\begin{comment}...\end{comment}` blocks and are excluded):
  - Definition 8.1 (, lines 1267–1278): `SimpleGraph.strongProd` and
    `normalProd_adj_iff`.
  - Definition 8.2 (lines 1280–1292): `genNormalProd`, `genNormalProd_adj_iff_exists_finset`,
    `genNormalProd_top_eq_piStrongProd`, `genNormalProdFinTwoIso`.
  - Product functions and Theorem 8.3 (, lines 1294–1309): `piMap`,
    `isDigitalContinuous_piMap_of_forall`, `isDigitalContinuous_piMap_iff`,
    `isDigitalContinuous_piMap_genNormalProd_top_iff`.
  - Theorem 8.4 (, lines 1311–1347): `IsLimitingSet.proj_piStrongProd`,
    `isLimitingSet_proj_genNormalProd_top` (generalized without requiring $A \neq \emptyset$).
- **§9 Infinite $X$** (`arXiv:2302.01383v1`, lines 1411–1485):
  - Proposition 9.1 (lines 1416–1443): counterexample on an infinite $c_{22}$-connected digital
    image (`cylInfSet`, `cylInfGraph_isLimitingSet_zero`,
    `exists_infinite_connected_cuAdj_limitingSet_counterexample`) and sharp repaired theorems
    (`ambientGrid_not_isLimitingSet`, `infinite_cuAdj_not_isLimitingSet_of_finite_retract`,
    `infinite_cuAdj_not_isLimitingSet_of_clamp_closed`).
  - Example 9.2 (lines 1445–1484): `mulIntSet`, `mulIntSet_isLimitingSet`, and sharpness at
    $m = 0$ (`mulIntSet_zero_not_isLimitingSet`).

## Formalization Notes

- **Example 7.2** (`arXiv:2302.01383v1`, , line 1251): for a finite
  connected digital image $(X, \kappa)$, $x_0 \in X$, $A = Y = \{x_0\}$, and
  $h = H_{d_{(X,\kappa)}}(X, \{x_0\}) = \max_{x \in X} d(x, x_0)$, line 1251 asserts that
  $(X, \kappa)$ is $(A, 0, h)$-limited by appealing to Remark 3.3 (`\ref{elementaryProps}`).
  Remark 3.3 gives $(A, 0, \mathrm{diam}(X, \kappa))$-limitation rather than $(A, 0, h)$-limitation:
  on $X = [-1, 1]_{\mathbb{Z}}$ under $c_1$-adjacency with $x_0 = 0$, $h = 1$ while $f(x) = |x|$ is
  $c_1$-continuous, fixes $0$, and moves $-1$ to $1$ at distance $2 > 1$
  (`singletonRetract_not_isLimitingSet_hausdorff_witness`). In general $(X, \kappa)$ is both
  $(\{x_0\}, 0, \mathrm{diam}(X, \kappa))$-limited and $(\{x_0\}, 0, 2h)$-limited, with
  $\mathrm{diam}(X, \kappa) \le 2h$ strictly improving $3h$ whenever $h > 0$
  (`singleton_isLimitingSet_zero_diam_and_two_mul_hausdorffDist`).
- **Proposition 9.1** (`arXiv:2302.01383v1`, lines 1416–1443): asserts that for every infinite
  subset $X \subseteq \mathbb{Z}^d$, $1 \le u \le d$, $m, n \in \mathbb{N}^* = \{0, 1, 2, \dots\}$,
  and finite $A \subset X$, $(X, c_u)$ is not $(A, m, n)$-limited. The proof applies the coordinate
  clamping retraction $r_d : \mathbb{Z}^d \to [-k, k]_{\mathbb{Z}}^d$ of the ambient grid without
  ensuring $r_d(X) \subseteq X$. For general infinite (even $c_u$-connected) subsets
  $X \subseteq \mathbb{Z}^d$, `cylInfSet` in $\mathbb{Z}^{22}$ under $c_{22}$-adjacency is infinite
  and $c_{22}$-connected, yet its $7$-element base layer `cylFreezeSet` is a finite nonempty
  freezing set, so $(X, c_{22})$ is $(A, 0, n)$-limited for every $n \in \mathbb{N}$
  (`cylInfGraph_isLimitingSet_zero`, `exists_infinite_connected_cuAdj_limitingSet_counterexample`).
  The conclusion holds on the full grid $X = \mathbb{Z}^d$ (`ambientGrid_not_isLimitingSet`) and
  whenever $X$ is infinite, $c_u$-connected, and retracts onto finite subsets containing $A$ or is
  closed under coordinate clamping (`infinite_cuAdj_not_isLimitingSet_of_finite_retract`,
  `infinite_cuAdj_not_isLimitingSet_of_clamp_closed`).
-/

@[expose] public section

namespace Papers.arxiv_2302_01383

open Combinatorics.Grid SimpleGraph PaperLib

/-! ### 1. Limiting Sets and Retracts -/

section Retracts

variable {V : Type*}

/-- Every digital retract `Y` of a connected simple graph `G` is connected in the induced
subgraph topology `G.induce Y`. -/
theorem IsDigitalRetraction.connected_induce {G : SimpleGraph V} {Y : Set V}
    {r : DigitalMap G (G.induce Y)} (hG : G.Connected) (hr : G.IsDigitalRetraction Y r) :
    (G.induce Y).Connected where
  preconnected y₁ y₂ := by
    have hreach := IsDigitalContinuous.reachable r.isDigitalContinuous (hG y₁.1 y₂.1)
    rwa [hr y₁, hr y₂] at hreach
  nonempty := let ⟨v⟩ := hG.nonempty; ⟨r v⟩

/-- On a finite connected simple graph `G`, for every nonempty subset `Y ⊆ V`, the graph Hausdorff
distance `graphHausdorffDist hG Set.univ Y` is a nonnegative integer equal to the cast of its
natural-number floor. -/
theorem natCast_floor_graphHausdorffDist_univ [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {Y : Set V} (hY : Y.Nonempty) :
    ((⌊graphHausdorffDist hG Set.univ Y⌋₊ : ℕ) : ℝ) = graphHausdorffDist hG Set.univ Y := by
  let _ := hG.metricSpace; have _ : Nonempty V := hG.nonempty
  have hleast := isLeast_hausdorffDist_of_finite Set.finite_univ Set.univ_nonempty
    (Set.toFinite Y) hY
  obtain ⟨h0, hcov, _⟩ := hleast.1
  set H : ℝ := graphHausdorffDist hG Set.univ Y
  refine le_antisymm (Nat.floor_le h0) (hleast.2 ⟨Nat.cast_nonneg _, fun x hx ↦ ?_, fun y _ ↦ ?_⟩)
  · obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact ⟨y, hy, Nat.cast_le.mpr ((Nat.le_floor_iff h0).mpr hxy)⟩
  · refine ⟨y, trivial, ?_⟩; change (G.dist y y : ℝ) ≤ (⌊H⌋₊ : ℝ)
    rw [SimpleGraph.dist_self, Nat.cast_zero]; exact Nat.cast_nonneg _

/-- On a finite connected simple graph `G`, for every nonempty subset `Y ⊆ V` and every vertex
`x : V`, there exists `y ∈ Y` at graph distance at most `⌊graphHausdorffDist hG Set.univ Y⌋₊`. -/
theorem exists_dist_le_floor_graphHausdorffDist_univ [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {Y : Set V} (hY : Y.Nonempty) (x : V) :
    ∃ y ∈ Y, G.dist x y ≤ ⌊graphHausdorffDist hG Set.univ Y⌋₊ := by
  let _ := hG.metricSpace; have _ : Nonempty V := hG.nonempty
  obtain ⟨⟨h0, hcov, _⟩, _⟩ := isLeast_hausdorffDist_of_finite Set.finite_univ Set.univ_nonempty
    (Set.toFinite Y) hY
  obtain ⟨y, hy, hxy⟩ := hcov x trivial
  exact ⟨y, hy, (Nat.le_floor_iff h0).mpr hxy⟩

/-- If `r` is a digital retraction of a connected graph `G` onto `Y` whose ambient displacement is
bounded by `eps`, every vertex of `G` lies within distance `h` of `Y`, and `G.induce Y` is
`({y : Y | y.1 ∈ A}, m, n)`-limited, then every digitally continuous self-map `f` on `G` that is an
`m`-map on `A` is globally an `(n + 2 * h + eps)`-map (holding without finiteness, `A.Nonempty`,
or `A ⊆ Y`). -/
theorem isNMap_of_isDigitalRetraction {G : SimpleGraph V} (hG : G.Connected) {Y A : Set V}
    {r : DigitalMap G (G.induce Y)} (hr : G.IsDigitalRetraction Y r) {eps h m n : ℕ}
    (hr_eps : IsNMap G eps (fun x ↦ (r x).1))
    (hcov : ∀ x : V, ∃ y ∈ Y, G.dist x y ≤ h)
    (hlimY : IsLimitingSet (G.induce Y) {y : Y | y.1 ∈ A} m n)
    {f : V → V} (hf : G.IsDigitalContinuous G f) (hfA : IsNMapOn G m A f) :
    IsNMap G (n + 2 * h + eps) f := by
  have hY_conn : (G.induce Y).Connected := IsDigitalRetraction.connected_induce hG hr
  let g : Y → Y := fun y ↦ r (f y.1)
  have hg_cont : (G.induce Y).IsDigitalContinuous (G.induce Y) g :=
    r.isDigitalContinuous.comp (hf.comp (DigitalMap.subtypeVal G Y).isDigitalContinuous)
  have hg_A : IsNMapOn (G.induce Y) m {y : Y | y.1 ∈ A} g := fun y hyA ↦ by
    have hdist_r := DigitalMap.dist_le hG r y.1 (f y.1)
    rw [hr y] at hdist_r; exact hdist_r.trans (hfA y.1 hyA)
  have hg_n : IsNMap (G.induce Y) n g := hlimY g hg_cont hg_A
  have hrf_cont : G.IsDigitalContinuous G (fun z ↦ (r (f z)).1) :=
    ((DigitalMap.subtypeVal G Y).isDigitalContinuous.comp r.isDigitalContinuous).comp hf
  intro x; obtain ⟨y, hyY, hxy⟩ := hcov x
  have hy_n : G.dist y (r (f y)).1 ≤ n :=
    (dist_le_induce_dist hY_conn ⟨y, hyY⟩ (r (f y))).trans (hg_n ⟨y, hyY⟩)
  have hrf_yx : G.dist (r (f y)).1 (r (f x)).1 ≤ h :=
    (IsDigitalContinuous.dist_le hG hrf_cont y x).trans
      (SimpleGraph.dist_comm (u := y) (v := x) ▸ hxy)
  have hr_fx : G.dist (r (f x)).1 (f x) ≤ eps :=
    SimpleGraph.dist_comm (u := (r (f x)).1) (v := f x) ▸ hr_eps (f x)
  calc
    G.dist x (f x) ≤ G.dist x y + G.dist y (f x) := hG.dist_triangle
    _ ≤ G.dist x y + (G.dist y (r (f y)).1 + G.dist (r (f y)).1 (f x)) :=
      Nat.add_le_add_left hG.dist_triangle _
    _ ≤ G.dist x y + (G.dist y (r (f y)).1 +
          (G.dist (r (f y)).1 (r (f x)).1 + G.dist (r (f x)).1 (f x))) :=
      Nat.add_le_add_left (Nat.add_le_add_left hG.dist_triangle _) _
    _ ≤ h + (n + (h + eps)) :=
      Nat.add_le_add hxy (Nat.add_le_add hy_n (Nat.add_le_add hrf_yx hr_fx))
    _ = n + 2 * h + eps := by omega

/-- Retract extension for limiting sets (metric-cover form): under the hypotheses of
`isNMap_of_isDigitalRetraction`, `G` is `(A, m, n + 2 * h + eps)`-limited. -/
theorem isLimitingSet_of_isDigitalRetraction {G : SimpleGraph V} (hG : G.Connected)
    {Y A : Set V} {r : DigitalMap G (G.induce Y)} (hr : G.IsDigitalRetraction Y r)
    {eps h m n : ℕ} (hr_eps : IsNMap G eps (fun x ↦ (r x).1))
    (hcov : ∀ x : V, ∃ y ∈ Y, G.dist x y ≤ h)
    (hlimY : IsLimitingSet (G.induce Y) {y : Y | y.1 ∈ A} m n) :
    IsLimitingSet G A m (n + 2 * h + eps) :=
  fun _ hf hfA ↦ isNMap_of_isDigitalRetraction hG hr hr_eps hcov hlimY hf hfA

/-- Hausdorff-metric form of retract displacement extension on a finite connected graph `G`:
with `h = ⌊graphHausdorffDist hG Set.univ Y⌋₊` (whose real cast equals `graphHausdorffDist hG
Set.univ Y`), every digitally continuous self-map `f` that is an `m`-map on `A` is globally an
`(n + 2 * h + eps)`-map. -/
theorem isNMap_of_isDigitalRetraction_hausdorff [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {Y A : Set V} {r : DigitalMap G (G.induce Y)} (hr : G.IsDigitalRetraction Y r)
    {eps m n : ℕ} (hr_eps : IsNMap G eps (fun x ↦ (r x).1))
    (hlimY : IsLimitingSet (G.induce Y) {y : Y | y.1 ∈ A} m n)
    {f : V → V} (hf : G.IsDigitalContinuous G f) (hfA : IsNMapOn G m A f) :
    IsNMap G (n + 2 * ⌊graphHausdorffDist hG Set.univ Y⌋₊ + eps) f := by
  have _ : Nonempty V := hG.nonempty
  exact isNMap_of_isDigitalRetraction hG hr hr_eps
    (exists_dist_le_floor_graphHausdorffDist_univ hG hr.isDigitalRetract.nonempty_of_nonempty)
    hlimY hf hfA

/-- Hausdorff-metric form of retract limiting-set extension on a finite connected graph `G`:
`G` is `(A, m, n + 2 * ⌊graphHausdorffDist hG Set.univ Y⌋₊ + eps)`-limited. -/
theorem isLimitingSet_of_isDigitalRetraction_hausdorff [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {Y A : Set V} {r : DigitalMap G (G.induce Y)}
    (hr : G.IsDigitalRetraction Y r) {eps m n : ℕ}
    (hr_eps : IsNMap G eps (fun x ↦ (r x).1))
    (hlimY : IsLimitingSet (G.induce Y) {y : Y | y.1 ∈ A} m n) :
    IsLimitingSet G A m (n + 2 * ⌊graphHausdorffDist hG Set.univ Y⌋₊ + eps) :=
  fun _ hf hfA ↦ isNMap_of_isDigitalRetraction_hausdorff hG hr hr_eps hlimY hf hfA

/-- Any singleton induced subgraph `G.induce {x₀}` is `(A, 0, 0)`-limited for its full singleton
subset. -/
theorem singleton_induce_isLimitingSet_zero_zero (G : SimpleGraph V) (x₀ : V) :
    IsLimitingSet (G.induce ({x₀} : Set V)) {y | y.1 ∈ ({x₀} : Set V)} 0 0 := by
  intro f _ _ y; rw [Subsingleton.elim (f y) y, SimpleGraph.dist_self]

/-- On a finite connected simple graph `G`, `⌊graphHausdorffDist hG Set.univ {x₀}⌋₊` equals the
eccentricity `sSup (Set.range fun x : V ↦ G.dist x x₀)` of `x₀`. -/
theorem floor_graphHausdorffDist_univ_singleton_eq [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (x₀ : V) :
    ⌊graphHausdorffDist hG Set.univ ({x₀} : Set V)⌋₊ =
      sSup (Set.range fun x : V ↦ G.dist x x₀) := by
  have hbdd : BddAbove (Set.range fun x : V ↦ G.dist x x₀) := Finite.bddAbove_range _
  refine le_antisymm ?_ (csSup_le ⟨G.dist x₀ x₀, x₀, rfl⟩ ?_)
  · let _ := hG.metricSpace; have _ : Nonempty V := hG.nonempty
    have hleast := isLeast_hausdorffDist_of_finite Set.finite_univ Set.univ_nonempty
      (Set.finite_singleton x₀) (Set.singleton_nonempty x₀)
    set S : ℕ := sSup (Set.range fun x : V ↦ G.dist x x₀)
    have hH_le : graphHausdorffDist hG Set.univ ({x₀} : Set V) ≤ (S : ℝ) := by
      refine hleast.2 ⟨Nat.cast_nonneg S, fun x _ ↦ ⟨x₀, rfl, ?_⟩, fun y hy ↦ ?_⟩
      · exact Nat.cast_le.mpr (le_csSup hbdd ⟨x, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hy]; refine ⟨x₀, trivial, ?_⟩
        change (G.dist x₀ x₀ : ℝ) ≤ (S : ℝ); rw [SimpleGraph.dist_self, Nat.cast_zero]
        exact Nat.cast_nonneg S
    exact (Nat.floor_le_floor hH_le).trans_eq (Nat.floor_natCast S)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ :=
      exists_dist_le_floor_graphHausdorffDist_univ hG (Set.singleton_nonempty x₀) x
    rwa [Set.mem_singleton_iff.mp hy] at hxy

/-- Specializing retract extension to `A = Y = {x₀}` via the constant retraction `x ↦ x₀` yields
`(A, 0, 3 * h)`-limitation where `h = ⌊graphHausdorffDist hG Set.univ {x₀}⌋₊`. -/
theorem singleton_isLimitingSet_three_mul_hausdorffDist [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (x₀ : V) :
    IsLimitingSet G ({x₀} : Set V) 0 (3 * ⌊graphHausdorffDist hG Set.univ ({x₀} : Set V)⌋₊) := by
  let r : DigitalMap G (G.induce ({x₀} : Set V)) :=
    ⟨fun _ ↦ ⟨x₀, rfl⟩, fun _ ↦ adjOrEq_iff.mpr (Or.inr rfl)⟩
  have hr : G.IsDigitalRetraction ({x₀} : Set V) r := fun y ↦ Subtype.ext y.2.symm
  have hr_eps : IsNMap G ⌊graphHausdorffDist hG Set.univ ({x₀} : Set V)⌋₊
      (fun x ↦ (r x).1) := fun x ↦ by
    obtain ⟨y, hy, hxy⟩ :=
      exists_dist_le_floor_graphHausdorffDist_univ hG (Set.singleton_nonempty x₀) x
    rwa [Set.mem_singleton_iff.mp hy] at hxy
  have hlim := isLimitingSet_of_isDigitalRetraction_hausdorff hG hr hr_eps
    (singleton_induce_isLimitingSet_zero_zero G x₀)
  simpa [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using
    IsLimitingSet.mono_params le_rfl (by omega) hlim

/-- Counterexample to `(A, 0, h)`-limitation for singleton retracts: on
`X = [-1, 1]_ℤ` under `c_1`-adjacency with `x₀ = 0` and `A = Y = {x₀}`, `X` is finite and
`c_1`-connected with `graphHausdorffDist hG Set.univ {x₀} = 1` (`h = 1`), yet `(X, c_1)` is not
`({x₀}, 0, 1)`-limited because `f(x) = |x|` is `c_1`-continuous, fixes `0`, and moves `-1` to `1`
at distance `2`. -/
theorem singletonRetract_not_isLimitingSet_hausdorff_witness :
    let X := intInterval (-1) 1
    let G := (cuAdjGraph 1 1).induce X
    let hG : G.Connected := intIntervalDigitalImage_connected (-1) 1 (by decide)
    let p₀ : X := ⟨fun _ ↦ 0, by simp [X]⟩
    graphHausdorffDist hG Set.univ ({p₀} : Set X) = 1 ∧
      ⌊graphHausdorffDist hG Set.univ ({p₀} : Set X)⌋₊ = 1 ∧
      ¬ IsLimitingSet G ({p₀} : Set X) 0 1 := by
  intro X G hG p₀
  have _ : Finite X := Finite.of_equiv _ (intIntervalIsoPathGraph (-1) 1).toEquiv.symm
  have hdom : G.IsDominatingSet ({p₀} : Set X) := symmUnitIntervalAbsMap_witness.1
  have hsup : sSup (Set.range fun x : X ↦ G.dist x p₀) = 1 := by
    refine le_antisymm (csSup_le ⟨G.dist p₀ p₀, p₀, rfl⟩ ?_) ?_
    · rintro _ ⟨x, rfl⟩; dsimp only
      by_cases hx : x ∈ ({p₀} : Set X)
      · rw [Set.mem_singleton_iff.mp hx, SimpleGraph.dist_self]; exact Nat.zero_le 1
      · obtain ⟨y, hy, hadj⟩ := hdom x hx
        rw [Set.mem_singleton_iff.mp hy] at hadj
        exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)
    · let pm1 : X := ⟨fun _ ↦ -1, by simp [X]⟩
      have hne : pm1 ∉ ({p₀} : Set X) := fun h ↦ by
        have h0 := congrFun (congrArg Subtype.val (Set.mem_singleton_iff.mp h)) 0
        simp [pm1, p₀] at h0
      obtain ⟨y, hy, hadj⟩ := hdom pm1 hne
      rw [Set.mem_singleton_iff.mp hy] at hadj
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).symm.le.trans
        (le_csSup (Finite.bddAbove_range fun x : X ↦ G.dist x p₀) ⟨pm1, rfl⟩)
  have hfloor : ⌊graphHausdorffDist hG Set.univ ({p₀} : Set X)⌋₊ = 1 :=
    (floor_graphHausdorffDist_univ_singleton_eq hG p₀).trans hsup
  have hreal : graphHausdorffDist hG Set.univ ({p₀} : Set X) = 1 := by
    rw [← natCast_floor_graphHausdorffDist_univ hG (Set.singleton_nonempty p₀), hfloor,
      Nat.cast_one]
  exact ⟨hreal, hfloor, symmUnitIntervalAbsMap_witness.2.2.2.2.2⟩

/-- On a finite connected simple graph `G`, `G.diam ≤ 2 * ⌊graphHausdorffDist hG Set.univ {x₀}⌋₊`
for every vertex `x₀ : V`. -/
theorem diam_le_two_mul_floor_graphHausdorffDist_singleton [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (x₀ : V) :
    G.diam ≤ 2 * ⌊graphHausdorffDist hG Set.univ ({x₀} : Set V)⌋₊ := by
  rw [diam_le_iff_forall_dist_le hG]; intro x y
  obtain ⟨u, hu, hxu⟩ :=
    exists_dist_le_floor_graphHausdorffDist_univ hG (Set.singleton_nonempty x₀) x
  obtain ⟨v, hv, hyv⟩ :=
    exists_dist_le_floor_graphHausdorffDist_univ hG (Set.singleton_nonempty x₀) y
  rw [Set.mem_singleton_iff.mp hu] at hxu; rw [Set.mem_singleton_iff.mp hv] at hyv
  calc
    G.dist x y ≤ G.dist x x₀ + G.dist x₀ y := hG.dist_triangle
    _ = G.dist x x₀ + G.dist y x₀ := by rw [SimpleGraph.dist_comm (u := x₀) (v := y)]
    _ ≤ ⌊graphHausdorffDist hG Set.univ ({x₀} : Set V)⌋₊ +
          ⌊graphHausdorffDist hG Set.univ ({x₀} : Set V)⌋₊ := Nat.add_le_add hxu hyv
    _ = 2 * ⌊graphHausdorffDist hG Set.univ ({x₀} : Set V)⌋₊ := (Nat.two_mul _).symm

/-- Sharp pure-`ℕ` singleton bound: on any connected graph `G`, if every vertex lies within
distance `h` of `x₀`, then `G` is `({x₀}, 0, 2 * h)`-limited. -/
theorem singleton_isLimitingSet_zero_two_mul {G : SimpleGraph V} (hG : G.Connected) {x₀ : V}
    {h : ℕ} (hcov : ∀ x : V, G.dist x x₀ ≤ h) :
    IsLimitingSet G ({x₀} : Set V) 0 (2 * h) := by
  simpa using isLimitingSet_add_two_mul_of_dist_cover hG (m := 0) (A := {x₀}) (k := h)
    fun x ↦ ⟨x₀, rfl, hcov x⟩

/-- Sharp repaired bounds for singleton retracts on a finite connected graph `G`: for `x₀ : V` and
`h = ⌊graphHausdorffDist hG Set.univ {x₀}⌋₊`, `G` is both `({x₀}, 0, G.diam)`-limited and
`({x₀}, 0, 2 * h)`-limited, with `G.diam ≤ 2 * h` strictly improving `3 * h` whenever `0 < h`. -/
theorem singleton_isLimitingSet_zero_diam_and_two_mul_hausdorffDist [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (x₀ : V) :
    let h := ⌊graphHausdorffDist hG Set.univ ({x₀} : Set V)⌋₊
    IsLimitingSet G ({x₀} : Set V) 0 G.diam ∧
      IsLimitingSet G ({x₀} : Set V) 0 (2 * h) ∧
      G.diam ≤ 2 * h := by
  refine ⟨isLimitingSet_diam hG {x₀} 0, singleton_isLimitingSet_zero_two_mul hG fun x ↦ ?_,
    diam_le_two_mul_floor_graphHausdorffDist_singleton hG x₀⟩
  obtain ⟨y, hy, hxy⟩ :=
    exists_dist_le_floor_graphHausdorffDist_univ hG (Set.singleton_nonempty x₀) x
  rwa [Set.mem_singleton_iff.mp hy] at hxy

end Retracts

/-! ### 2. Cartesian and Generalized Normal Products -/

section CartesianProducts

/-- Three-clause normal product adjacency characterization for the binary strong product `G ⊠ H`:
`(x, y)` and `(x', y')` are adjacent in `G ⊠ H` if and only if either `x = x'` and `H.Adj y y'`,
or `G.Adj x x'` and `y = y'`, or both `G.Adj x x'` and `H.Adj y y'`. -/
theorem normalProd_adj_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {p q : V × W} :
    (G ⊠ H).Adj p q ↔
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨
      (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨
      (G.Adj p.1 q.1 ∧ H.Adj p.2 q.2) := by
  rw [strongProd_adj]
  constructor
  · rintro ⟨hne, h1, h2⟩
    rcases h1 with heq1 | hadj1 <;> rcases h2 with heq2 | hadj2
    · exact False.elim (hne (Prod.ext heq1 heq2))
    · exact Or.inl ⟨heq1, hadj2⟩
    · exact Or.inr (Or.inl ⟨hadj1, heq2⟩)
    · exact Or.inr (Or.inr ⟨hadj1, hadj2⟩)
  · rintro (⟨heq1, hadj2⟩ | ⟨hadj1, heq2⟩ | ⟨hadj1, hadj2⟩)
    · exact ⟨fun h ↦ hadj2.ne (congrArg Prod.snd h), Or.inl heq1, Or.inr hadj2⟩
    · exact ⟨fun h ↦ hadj1.ne (congrArg Prod.fst h), Or.inr hadj1, Or.inl heq2⟩
    · exact ⟨fun h ↦ hadj1.ne (congrArg Prod.fst h), Or.inr hadj1, Or.inr hadj2⟩

/-- The *generalized normal product* $NP_u(G_0, \dots, G_{v-1})$ of a finite family of simple
graphs `G : ∀ i : Fin v, SimpleGraph (V i)`: two distinct tuples `x, y` are adjacent if and only if
at most `u` coordinates satisfy `x i ≠ y i` and at every coordinate either `x i = y i` or
`(G i).Adj (x i) (y i)`. -/
def genNormalProd {v : ℕ} (u : ℕ) {V : Fin v → Type*}
    (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (∀ i, V i) where
  Adj x y :=
    x ≠ y ∧ Set.ncard {i : Fin v | x i ≠ y i} ≤ u ∧
      ∀ i, x i = y i ∨ (G i).Adj (x i) (y i)
  symm := ⟨by
    rintro x y ⟨hne, hcard, hcoord⟩
    have hset : {i : Fin v | y i ≠ x i} = {i : Fin v | x i ≠ y i} :=
      Set.ext fun _ ↦ ne_comm
    exact ⟨hne.symm, hset ▸ hcard, fun i ↦ (hcoord i).imp Eq.symm (G i).adj_symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `genNormalProd`. -/
lemma genNormalProd_def {v : ℕ} (u : ℕ) {V : Fin v → Type*} (G : ∀ i, SimpleGraph (V i))
    (x y : ∀ i, V i) :
    (genNormalProd u G).Adj x y =
      (x ≠ y ∧ Set.ncard {i : Fin v | x i ≠ y i} ≤ u ∧
        ∀ i, x i = y i ∨ (G i).Adj (x i) (y i)) := rfl

/-- Adjacency characterization for `genNormalProd`. -/
@[simp, grind =]
lemma genNormalProd_adj {v u : ℕ} {V : Fin v → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} :
    (genNormalProd u G).Adj x y ↔
      x ≠ y ∧ Set.ncard {i : Fin v | x i ≠ y i} ≤ u ∧
        ∀ i, x i = y i ∨ (G i).Adj (x i) (y i) := Iff.rfl

/-- Explicit index-finset characterization of `genNormalProd`: `x` and `y` are adjacent in
`genNormalProd u G` if and only if there exists a finset `S` of indices with `1 ≤ S.card ≤ u` such
that `(G i).Adj (x i) (y i)` for all `i ∈ S` and `x j = y j` for all `j ∉ S`. -/
theorem genNormalProd_adj_iff_exists_finset {v u : ℕ} {V : Fin v → Type*}
    {G : ∀ i, SimpleGraph (V i)} {x y : ∀ i, V i} :
    (genNormalProd u G).Adj x y ↔
      ∃ S : Finset (Fin v), 1 ≤ S.card ∧ S.card ≤ u ∧
        (∀ i ∈ S, (G i).Adj (x i) (y i)) ∧ (∀ j ∉ S, x j = y j) := by
  classical
  rw [genNormalProd_adj]
  constructor
  · rintro ⟨hne, hcard, hcoord⟩
    let S : Finset (Fin v) := Finset.univ.filter fun i ↦ x i ≠ y i
    have hcoe : (S : Set (Fin v)) = {i : Fin v | x i ≠ y i} := by ext i; simp [S]
    have hneS : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      refine hne (funext fun i ↦ ?_); by_contra hnei
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnei⟩
      rw [hempty] at hi; exact Finset.notMem_empty i hi
    refine ⟨S, Finset.one_le_card.mpr hneS, ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [← Set.ncard_coe_finset S, hcoe]; exact hcard
    · exact (hcoord i).resolve_left (Finset.mem_filter.mp hi).2
    · by_contra hnej; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnej⟩)
  · rintro ⟨S, h1, hle, hadj, heq⟩
    obtain ⟨i₀, hi₀⟩ := Finset.one_le_card.mp h1
    have hne : x ≠ y := fun hxy ↦ (hadj i₀ hi₀).ne (congrFun hxy i₀)
    have hset : {i : Fin v | x i ≠ y i} = (S : Set (Fin v)) := by
      ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
      exact ⟨fun hnei ↦ by_contra fun hnS ↦ hnei (heq i hnS), fun hiS ↦ (hadj i hiS).ne⟩
    refine ⟨hne, by rw [hset, Set.ncard_coe_finset]; exact hle, fun i ↦ ?_⟩
    by_cases hiS : i ∈ S
    · exact Or.inr (hadj i hiS)
    · exact Or.inl (heq i hiS)

/-- Parameter monotonicity of `genNormalProd` in the coordinate bound `u`. -/
theorem genNormalProd_mono {v u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) {V : Fin v → Type*}
    (G : ∀ i, SimpleGraph (V i)) : genNormalProd u₁ G ≤ genNormalProd u₂ G := by
  intro _ _ h; exact ⟨h.1, h.2.1.trans hu, h.2.2⟩

/-- When `v ≤ u` (in particular for `u = v`), `genNormalProd u G` coincides with the indexed strong
product `SimpleGraph.piStrongProd G`. -/
theorem genNormalProd_top_eq_piStrongProd {v u : ℕ} (hvu : v ≤ u) {V : Fin v → Type*}
    (G : ∀ i, SimpleGraph (V i)) :
    genNormalProd u G = SimpleGraph.piStrongProd G := by
  ext x y; simp only [genNormalProd_adj, SimpleGraph.piStrongProd_adj]
  refine ⟨fun ⟨hne, _, hcoord⟩ ↦ ⟨hne, hcoord⟩, fun ⟨hne, hcoord⟩ ↦ ⟨hne, ?_, hcoord⟩⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans
    ((by simp : (Set.univ : Set (Fin v)).ncard = v).le.trans hvu)

/-- Canonical graph isomorphism `genNormalProd 2 G ≃g G 0 ⊠ G 1` identifying the two-factor
generalized normal product $NP_2(G_0, G_1)$ with the binary normal product $NP(G_0, G_1)$. -/
def genNormalProdFinTwoIso {V : Fin 2 → Type*} (G : ∀ i : Fin 2, SimpleGraph (V i)) :
    genNormalProd 2 G ≃g G 0 ⊠ G 1 :=
  (genNormalProd_top_eq_piStrongProd (u := 2) le_rfl G).symm ▸ SimpleGraph.Iso.piStrongProdFinTwo G

/-- The coordinatewise product function $\prod_i f_i : (\forall i, V_i) \to (\forall i, W_i)$
sending a tuple `x` to `i ↦ f i (x i)`. -/
def piMap {ι : Type*} {V W : ι → Type*} (f : ∀ i, V i → W i) (x : ∀ i, V i) (i : ι) : W i :=
  f i (x i)

/-- Definitional unfolding of `piMap`. -/
lemma piMap_def {ι : Type*} {V W : ι → Type*} (f : ∀ i, V i → W i) (x : ∀ i, V i) (i : ι) :
    piMap f x i = f i (x i) := rfl

/-- Coordinate evaluation of `piMap`. -/
@[simp, grind =]
lemma piMap_apply {ι : Type*} {V W : ι → Type*} (f : ∀ i, V i → W i) (x : ∀ i, V i) (i : ι) :
    piMap f x i = f i (x i) := rfl

/-- If every factor map `f i` is digitally continuous from `G i` to `H i`, then the product map
`piMap f` is digitally continuous from `SimpleGraph.piStrongProd G` to
`SimpleGraph.piStrongProd H` (holding unconditionally without nonemptiness assumptions). -/
theorem isDigitalContinuous_piMap_of_forall {ι : Type*} {V W : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ i, SimpleGraph (W i)} {f : ∀ i, V i → W i}
    (hf : ∀ i, (G i).IsDigitalContinuous (H i) (f i)) :
    (SimpleGraph.piStrongProd G).IsDigitalContinuous (SimpleGraph.piStrongProd H) (piMap f) := by
  rw [isDigitalContinuous_iff_adjOrEq]; intro x y hadj
  by_cases hEq : piMap f x = piMap f y
  · exact adjOrEq_iff.mpr (Or.inr hEq)
  · refine adjOrEq_iff.mpr (Or.inl (SimpleGraph.piStrongProd_adj.mpr ⟨hEq, fun i ↦ ?_⟩))
    rcases (SimpleGraph.piStrongProd_adj.mp hadj).2 i with hxi | hadji
    · exact Or.inl (congrArg (f i) hxi)
    · exact (adjOrEq_iff.mp ((hf i).adjOrEq hadji)).elim Or.inr Or.inl

/-- Over nonempty factor vertex types, `piMap f` is digitally continuous between indexed strong
products if and only if every coordinate map `f i` is digitally continuous. -/
theorem isDigitalContinuous_piMap_iff {ι : Type*} {V W : ι → Type*} [hne : ∀ i, Nonempty (V i)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ i, SimpleGraph (W i)} {f : ∀ i, V i → W i} :
    (SimpleGraph.piStrongProd G).IsDigitalContinuous (SimpleGraph.piStrongProd H) (piMap f) ↔
      ∀ i, (G i).IsDigitalContinuous (H i) (f i) := by
  classical
  refine ⟨fun hF i ↦ isDigitalContinuous_iff_adjOrEq.mpr fun u v hadj ↦ ?_,
    isDigitalContinuous_piMap_of_forall⟩
  let base : ∀ j, V j := fun j ↦ Classical.choice (hne j)
  let x : ∀ j, V j := Function.update base i u
  let y : ∀ j, V j := Function.update base i v
  have hxy_ne : x ≠ y := fun hEq ↦ hadj.ne (by simpa [x, y] using congrFun hEq i)
  have hxy_adj : (SimpleGraph.piStrongProd G).Adj x y :=
    SimpleGraph.piStrongProd_adj.mpr ⟨hxy_ne, fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [x, y] using Or.inr hadj
      · simp [x, y, hji]⟩
  rcases adjOrEq_iff.mp (hF.adjOrEq hxy_adj) with hFadj | hFeq
  · rcases (SimpleGraph.piStrongProd_adj.mp hFadj).2 i with hci | hci
    · exact adjOrEq_iff.mpr (Or.inr (by simpa [x, y] using hci))
    · exact adjOrEq_iff.mpr (Or.inl (by simpa [x, y] using hci))
  · exact adjOrEq_iff.mpr (Or.inr (by simpa [x, y] using congrFun hFeq i))

/-- Specialization of `isDigitalContinuous_piMap_iff` to generalized normal products
`genNormalProd v G` and `genNormalProd v H` over `Fin v` with nonempty factor vertex types. -/
theorem isDigitalContinuous_piMap_genNormalProd_top_iff {v : ℕ} {V W : Fin v → Type*}
    [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)} {H : ∀ i, SimpleGraph (W i)}
    {f : ∀ i, V i → W i} :
    (genNormalProd v G).IsDigitalContinuous (genNormalProd v H) (piMap f) ↔
      ∀ i, (G i).IsDigitalContinuous (H i) (f i) := by
  rw [genNormalProd_top_eq_piStrongProd le_rfl G, genNormalProd_top_eq_piStrongProd le_rfl H]
  exact isDigitalContinuous_piMap_iff

/-- If a finite indexed strong product `SimpleGraph.piStrongProd G` of connected graphs is
`(A, m, n)`-limited, then for every index `i`, the factor `G i` is `(A_i, m, n)`-limited where
`A_i = (fun x ↦ x i) '' A` is the `i`-th coordinate projection of `A` (holding without requiring
`A.Nonempty`). -/
theorem IsLimitingSet.proj_piStrongProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected) {A : Set (∀ i, V i)} {m n : ℕ}
    (hlim : IsLimitingSet (SimpleGraph.piStrongProd G) A m n) (i : ι) :
    IsLimitingSet (G i) ((fun x : ∀ j, V j ↦ x i) '' A) m n := by
  classical
  have _ : Nonempty ι := ⟨i⟩
  intro fi hfi_cont hfi_A u
  let f : ∀ j, V j → V j := fun j ↦ if h : j = i then h ▸ fi else id
  have hf_cont : ∀ j, (G j).IsDigitalContinuous (G j) (f j) := fun j ↦ by
    dsimp only [f]; split_ifs with h
    · subst h; exact hfi_cont
    · exact SimpleGraph.isDigitalContinuous_id (G j)
  have hF_A : IsNMapOn (SimpleGraph.piStrongProd G) m A (piMap f) := fun a ha ↦ by
    rw [SimpleGraph.dist_piStrongProd hG]; refine ciSup_le fun j ↦ ?_
    dsimp only [piMap, f]; split_ifs with h
    · subst h; exact hfi_A (a j) ⟨a, ha, rfl⟩
    · simp
  have hF_n := hlim (piMap f) (isDigitalContinuous_piMap_of_forall hf_cont) hF_A
  let x : ∀ j, V j := Function.update (fun j ↦ Classical.choice (hG j).nonempty) i u
  have hx_dist := hF_n x; rw [SimpleGraph.dist_piStrongProd hG] at hx_dist
  have hi_le := le_ciSup (Finite.bddAbove_range fun j ↦ (G j).dist (x j) (piMap f x j)) i
  have hval : (G i).dist (x i) (piMap f x i) = (G i).dist u (fi u) := by simp [x, piMap, f]
  exact hval ▸ hi_le.trans hx_dist

/-- Specialization of `IsLimitingSet.proj_piStrongProd` to the full generalized normal product
`genNormalProd v G` over `Fin v`. -/
theorem isLimitingSet_proj_genNormalProd_top {v : ℕ} {V : Fin v → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected) {A : Set (∀ i, V i)} {m n : ℕ}
    (hlim : IsLimitingSet (genNormalProd v G) A m n) (i : Fin v) :
    IsLimitingSet (G i) ((fun x : ∀ j, V j ↦ x i) '' A) m n := by
  rw [genNormalProd_top_eq_piStrongProd le_rfl G] at hlim
  exact hlim.proj_piStrongProd hG i

end CartesianProducts

/-! ### 3. Infinite Digital Images -/

section InfiniteImages

/-! #### 3.1 Counterexample to Unrestricted Infinite Non-Limitation -/

/-- Fiber-dependent modular step `1, 2, 3 (mod 7)` on the `3` layers of the base cylinder. -/
def cylStep (r : ZMod 3) : ZMod 7 :=
  if r = 0 then 1 else if r = 1 then 2 else 3

/-- Directed inter-layer adjacency relation on `ZMod 3 × ZMod 7`. -/
def cylDirEdge (p q : ZMod 3 × ZMod 7) : Prop :=
  q.1 = p.1 + 1 ∧ (q.2 = p.2 ∨ q.2 = p.2 + cylStep p.1)

instance instDecidableRelCylDirEdge : DecidableRel cylDirEdge :=
  fun p q ↦ inferInstanceAs (Decidable (q.1 = p.1 + 1 ∧ (q.2 = p.2 ∨ q.2 = p.2 + cylStep p.1)))

/-- The `21`-vertex tripartite step-cylinder graph on `ZMod 3 × ZMod 7`. -/
def cylBaseGraph : SimpleGraph (ZMod 3 × ZMod 7) where
  Adj p q := cylDirEdge p q ∨ cylDirEdge q p
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact absurd (by linear_combination h1 : (0 : ZMod 3) = 1) (by decide)⟩

instance instDecidableRelCylBaseGraphAdj : DecidableRel cylBaseGraph.Adj :=
  fun p q ↦ inferInstanceAs (Decidable (cylDirEdge p q ∨ cylDirEdge q p))

instance instDecidableRelCylBaseGraphAdjOrEq : DecidableRel cylBaseGraph.AdjOrEq :=
  fun p q ↦ decidable_of_iff (cylBaseGraph.Adj p q ∨ p = q) SimpleGraph.adjOrEq_iff.symm

private lemma cylBaseGraph_adj_shift (r₁ r₂ : ZMod 3) (i₁ i₂ t : ZMod 7) :
    cylBaseGraph.Adj (r₁, i₁ + t) (r₂, i₂ + t) ↔ cylBaseGraph.Adj (r₁, i₁) (r₂, i₂) := by
  change (cylDirEdge (r₁, i₁ + t) (r₂, i₂ + t) ∨ cylDirEdge (r₂, i₂ + t) (r₁, i₁ + t)) ↔
    (cylDirEdge (r₁, i₁) (r₂, i₂) ∨ cylDirEdge (r₂, i₂) (r₁, i₁))
  have hshift : ∀ a b s : ZMod 7, a + t = b + t + s ↔ a = b + s := fun a b s ↦ by
    rw [show b + t + s = (b + s) + t by ring]; exact add_left_inj t
  simp only [cylDirEdge, add_left_inj, hshift]

private lemma cylBaseGraph_unique_common_adjOrEq (r : ZMod 3) (i : ZMod 7)
    (p : ZMod 3 × ZMod 7) (hp₀ : cylBaseGraph.AdjOrEq p (r, i))
    (hp₁ : cylBaseGraph.AdjOrEq p (r, i - cylStep r)) : p = (r + 1, i) := by
  have hbase : ∀ (r₀ : ZMod 3) (q : ZMod 3 × ZMod 7), cylBaseGraph.AdjOrEq q (r₀, 0) →
      cylBaseGraph.AdjOrEq q (r₀, 0 - cylStep r₀) → q = (r₀ + 1, 0) := by decide
  let q : ZMod 3 × ZMod 7 := (p.1, p.2 - i)
  have hq₀ : cylBaseGraph.AdjOrEq q (r, 0) := by
    rw [SimpleGraph.adjOrEq_iff] at hp₀ ⊢
    rcases hp₀ with hadj | heq
    · exact Or.inl ((cylBaseGraph_adj_shift q.1 r q.2 0 i).mp (by simpa [q] using hadj))
    · rcases Prod.mk.inj heq with ⟨h1, h2⟩; exact Or.inr (Prod.ext h1 (by simp [q, h2]))
  have hq₁ : cylBaseGraph.AdjOrEq q (r, 0 - cylStep r) := by
    rw [SimpleGraph.adjOrEq_iff] at hp₁ ⊢
    rcases hp₁ with hadj | heq
    · left; apply (cylBaseGraph_adj_shift q.1 r q.2 (0 - cylStep r) i).mp
      rw [show (0 - cylStep r) + i = i - cylStep r by ring]; simpa [q] using hadj
    · rcases Prod.mk.inj heq with ⟨h1, h2⟩; exact Or.inr (Prod.ext h1 (by linear_combination h2))
  rcases Prod.mk.inj (hbase r q hq₀ hq₁) with ⟨hq1, hq2⟩
  exact Prod.ext hq1 (by linear_combination hq2)

private lemma cylBaseGraph_connected : cylBaseGraph.Connected where
  preconnected := by
    have hstep0 : ∀ i : ZMod 7, cylBaseGraph.Reachable (0, i) (0, i + 1) := fun i ↦ by
      have hadj1 : cylBaseGraph.Adj (0, i) (1, i + 1) :=
        Or.inl ⟨(by decide : (1 : ZMod 3) = 0 + 1), Or.inr (by simp [cylStep])⟩
      have hadj2 : cylBaseGraph.Adj (1, i + 1) (0, i + 1) :=
        Or.inr ⟨(by decide : (1 : ZMod 3) = 0 + 1), Or.inl rfl⟩
      exact hadj1.reachable.trans hadj2.reachable
    have hreach0_nat : ∀ n : ℕ, cylBaseGraph.Reachable (0, 0) (0, (n : ZMod 7)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ]; exact ih.trans (hstep0 (n : ZMod 7))
    have hreach0 : ∀ p : ZMod 3 × ZMod 7, cylBaseGraph.Reachable (0, 0) p := by
      rintro ⟨r, i⟩
      have hi : cylBaseGraph.Reachable (0, 0) (0, i) := by
        simpa [ZMod.natCast_zmod_val] using hreach0_nat i.val
      have h01 : cylBaseGraph.Adj (0, i) (1, i) :=
        Or.inl ⟨(by decide : (1 : ZMod 3) = 0 + 1), Or.inl rfl⟩
      have h12 : cylBaseGraph.Adj (1, i) (2, i) :=
        Or.inl ⟨(by decide : (2 : ZMod 3) = 1 + 1), Or.inl rfl⟩
      fin_cases r
      · exact hi
      · exact hi.trans h01.reachable
      · exact hi.trans (h01.reachable.trans h12.reachable)
    exact fun u v ↦ (hreach0 u).symm.trans (hreach0 v)
  nonempty := ⟨(0, 0)⟩

/-- Canonical equivalence `Fin n ≃ ZMod n` for positive `n`. -/
def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun x := (x.1 : ZMod n)
  invFun r := ⟨r.val, r.val_lt⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv r := ZMod.natCast_zmod_val r

/-- Explicit enumeration `Fin 21 ≃ ZMod 3 × ZMod 7` of the vertices of `cylBaseGraph`. -/
def cylEquiv : Fin 21 ≃ ZMod 3 × ZMod 7 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (finZModEquiv 3) (finZModEquiv 7))

/-- Fréchet–Kuratowski distance embedding of `cylBaseGraph` into `ℤ^{21}`. -/
noncomputable def cylEmbed (u : ZMod 3 × ZMod 7) (m : Fin 21) : ℤ :=
  (cylBaseGraph.dist (cylEquiv m) u : ℤ)

private lemma cylEmbed_injective : Function.Injective cylEmbed := fun u v huv ↦ by
  have hm := congrFun huv (cylEquiv.symm u)
  simp only [cylEmbed, Equiv.apply_symm_apply, SimpleGraph.dist_self, Nat.cast_zero] at hm
  exact cylBaseGraph_connected.dist_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hm.symm)

private lemma cylEmbed_intLInfDist_le_one_iff {u v : ZMod 3 × ZMod 7} :
    intLInfDist (cylEmbed u) (cylEmbed v) ≤ 1 ↔ cylBaseGraph.AdjOrEq u v := by
  rw [intLInfDist_le_iff]; constructor
  · intro hle; have hm := hle (cylEquiv.symm u)
    simp only [cylEmbed, Equiv.apply_symm_apply, SimpleGraph.dist_self, Nat.cast_zero, zero_sub,
      Int.natAbs_neg, Int.natAbs_natCast] at hm
    by_cases huv : u = v
    · exact adjOrEq_iff.mpr (Or.inr huv)
    · have hpos : 0 < cylBaseGraph.dist u v :=
        Nat.pos_of_ne_zero fun h0 ↦ huv (cylBaseGraph_connected.dist_eq_zero_iff.mp h0)
      exact adjOrEq_iff.mpr (Or.inl (SimpleGraph.dist_eq_one_iff_adj.mp (by omega)))
  · intro haoe m
    rcases adjOrEq_iff.mp haoe with hadj | rfl
    · have hd1 : cylBaseGraph.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have htri1 : cylBaseGraph.dist (cylEquiv m) u ≤
          cylBaseGraph.dist (cylEquiv m) v + cylBaseGraph.dist v u :=
        cylBaseGraph_connected.dist_triangle
      have htri2 : cylBaseGraph.dist (cylEquiv m) v ≤
          cylBaseGraph.dist (cylEquiv m) u + cylBaseGraph.dist u v :=
        cylBaseGraph_connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := v) (v := u), hd1] at htri1; rw [hd1] at htri2
      simp only [cylEmbed]; omega
    · simp

/-- Lattice point in `ℤ^{22}` representing vertex `i : ZMod 7` at height `k : ℕ` of the infinite
periodic cylinder. -/
noncomputable def cylInfPt (k : ℕ) (i : ZMod 7) : Fin 22 → ℤ :=
  Fin.cons (k : ℤ) (cylEmbed ((k : ZMod 3), i))

private lemma cylInfPt_injective : Function.Injective2 cylInfPt := fun k₁ k₂ i₁ i₂ h ↦ by
  have hk : k₁ = k₂ := Int.ofNat.inj (congrFun h 0); subst hk
  have hembed : cylEmbed ((k₁ : ZMod 3), i₁) = cylEmbed ((k₁ : ZMod 3), i₂) :=
    funext fun m ↦ congrFun h m.succ
  exact ⟨rfl, (Prod.mk.inj (cylEmbed_injective hembed)).2⟩

/-- Infinite `c_{22}`-connected cylinder subset of `ℤ^{22}` built by lifting the Fréchet–Kuratowski
isometric embedding of `cylBaseGraph` along a nonnegative ray `k ∈ ℕ`. -/
def cylInfSet : Set (Fin 22 → ℤ) := {x | ∃ (k : ℕ) (i : ZMod 7), x = cylInfPt k i}

/-- Definitional unfolding of `cylInfSet`. -/
lemma cylInfSet_def : cylInfSet = {x | ∃ (k : ℕ) (i : ZMod 7), x = cylInfPt k i} := rfl

/-- Membership characterization for `cylInfSet`. -/
@[simp, grind =]
lemma mem_cylInfSet_iff {x : Fin 22 → ℤ} :
    x ∈ cylInfSet ↔ ∃ (k : ℕ) (i : ZMod 7), x = cylInfPt k i := Iff.rfl

/-- The `7`-point base slice `{x ∈ cylInfSet | x 0 = 0}` of `cylInfSet`. -/
def cylFreezeSet : Set cylInfSet := {x | x.1 0 = 0}

/-- Definitional unfolding of `cylFreezeSet`. -/
lemma cylFreezeSet_def : cylFreezeSet = {x | x.1 0 = 0} := rfl

/-- Membership characterization for `cylFreezeSet`. -/
@[simp, grind =]
lemma mem_cylFreezeSet_iff {x : cylInfSet} : x ∈ cylFreezeSet ↔ x.1 0 = 0 := Iff.rfl

/-- `cylInfSet` is an infinite subset of `ℤ^{22}`. -/
theorem cylInfSet_infinite : cylInfSet.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ cylInfPt k 0)
    (fun _ _ h ↦ (cylInfPt_injective h).1) fun k ↦ ⟨k, 0, rfl⟩

private lemma cylInfSet_adjOrEq_iff {k₁ k₂ : ℕ} {i₁ i₂ : ZMod 7} :
    ((cuAdjGraph 22 22).induce cylInfSet).AdjOrEq
      ⟨cylInfPt k₁ i₁, k₁, i₁, rfl⟩ ⟨cylInfPt k₂ i₂, k₂, i₂, rfl⟩ ↔
      ((k₁ : ℤ) - (k₂ : ℤ)).natAbs ≤ 1 ∧
        cylBaseGraph.AdjOrEq ((k₁ : ZMod 3), i₁) ((k₂ : ZMod 3), i₂) := by
  have hstar : cuAdjGraph 22 22 = intStarGraph 22 :=
    cuAdjGraph_eq_intStarGraph_of_le (by decide) le_rfl
  rw [SimpleGraph.adjOrEq_iff, SimpleGraph.induce_adj, hstar, intStarGraph_adj_iff, Subtype.ext_iff]
  dsimp only
  have hlinf : intLInfDist (cylInfPt k₁ i₁) (cylInfPt k₂ i₂) ≤ 1 ↔
      ((k₁ : ℤ) - (k₂ : ℤ)).natAbs ≤ 1 ∧
        intLInfDist (cylEmbed ((k₁ : ZMod 3), i₁)) (cylEmbed ((k₂ : ZMod 3), i₂)) ≤ 1 := by
    rw [intLInfDist_le_iff, intLInfDist_le_iff]
    exact ⟨fun h ↦ ⟨h 0, fun m ↦ h m.succ⟩, fun ⟨h0, hs⟩ j ↦ Fin.cases h0 hs j⟩
  rw [← cylEmbed_intLInfDist_le_one_iff, ← hlinf]
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro (h1 | hEq)
    · exact h1.le
    · rw [hEq, intLInfDist_self]; exact Nat.zero_le 1
  · by_cases h0 : intLInfDist (cylInfPt k₁ i₁) (cylInfPt k₂ i₂) = 0
    · exact Or.inr (intLInfDist_eq_zero_iff.mp h0)
    · exact Or.inl (by omega)

private lemma cylInfSet_adj_succ (k : ℕ) (i j : ZMod 7)
    (hadj : cylBaseGraph.Adj ((k : ZMod 3), j) (((k + 1 : ℕ) : ZMod 3), i)) :
    ((cuAdjGraph 22 22).induce cylInfSet).Adj
      ⟨cylInfPt k j, k, j, rfl⟩ ⟨cylInfPt (k + 1) i, k + 1, i, rfl⟩ := by
  have haoe : ((cuAdjGraph 22 22).induce cylInfSet).AdjOrEq
      ⟨cylInfPt k j, k, j, rfl⟩ ⟨cylInfPt (k + 1) i, k + 1, i, rfl⟩ :=
    cylInfSet_adjOrEq_iff.mpr ⟨by omega, adjOrEq_iff.mpr (Or.inl hadj)⟩
  rcases adjOrEq_iff.mp haoe with h | hEq
  · exact h
  · have hk := (cylInfPt_injective (congrArg Subtype.val hEq)).1; omega

/-- The infinite digital image `(cylInfSet, c_{22})` is connected. -/
theorem cylInfGraph_connected : ((cuAdjGraph 22 22).induce cylInfSet).Connected where
  preconnected := by
    let G := (cuAdjGraph 22 22).induce cylInfSet
    let pt (k : ℕ) (i : ZMod 7) : cylInfSet := ⟨cylInfPt k i, k, i, rfl⟩
    have hbase_step : ∀ i : ZMod 7, G.Reachable (pt 0 i) (pt 0 (i + 1)) := fun i ↦ by
      have h01_eq : ((0 + 1 : ℕ) : ZMod 3) = (0 : ZMod 3) + 1 := by decide
      have h1 : G.Adj (pt 0 i) (pt 1 (i + 1)) :=
        cylInfSet_adj_succ 0 (i + 1) i (Or.inl ⟨h01_eq, Or.inr (by simp [cylStep])⟩)
      have h2 : G.Adj (pt 0 (i + 1)) (pt 1 (i + 1)) :=
        cylInfSet_adj_succ 0 (i + 1) (i + 1) (Or.inl ⟨h01_eq, Or.inl rfl⟩)
      exact h1.reachable.trans h2.symm.reachable
    have hbase_nat : ∀ n : ℕ, G.Reachable (pt 0 0) (pt 0 (n : ZMod 7)) := fun n ↦ by
      induction n with
      | zero => simp [pt]
      | succ n ih => rw [Nat.cast_succ]; exact ih.trans (hbase_step (n : ZMod 7))
    have hlayer : ∀ (k : ℕ) (i : ZMod 7), G.Reachable (pt 0 i) (pt k i) := fun k i ↦ by
      induction k with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        exact ih.trans
          (cylInfSet_adj_succ k i i (Or.inl ⟨by push_cast; rfl, Or.inl rfl⟩)).reachable
    have hreach0 : ∀ x : cylInfSet, G.Reachable (pt 0 0) x := by
      rintro ⟨_, k, i, rfl⟩
      have h0i : G.Reachable (pt 0 0) (pt 0 i) := by
        simpa [ZMod.natCast_zmod_val] using hbase_nat i.val
      exact h0i.trans (hlayer k i)
    exact fun u v ↦ (hreach0 u).symm.trans (hreach0 v)
  nonempty := ⟨⟨cylInfPt 0 0, 0, 0, rfl⟩⟩

/-- `cylFreezeSet` is a finite subset of `cylInfSet`. -/
theorem cylFreezeSet_finite : cylFreezeSet.Finite := by
  refine (Set.finite_range fun i : ZMod 7 ↦ (⟨cylInfPt 0 i, 0, i, rfl⟩ : cylInfSet)).subset ?_
  rintro ⟨_, k, i, rfl⟩ hx0
  have hk0 : k = 0 := Int.ofNat_eq_zero.mp hx0
  subst hk0; exact ⟨i, rfl⟩

/-- `cylFreezeSet` is nonempty. -/
theorem cylFreezeSet_nonempty : cylFreezeSet.Nonempty := ⟨⟨cylInfPt 0 0, 0, 0, rfl⟩, rfl⟩

/-- `cylFreezeSet` is a freezing set for the infinite connected digital image
`(cylInfSet, c_{22})`: every `c_{22}`-continuous self-map fixing `cylFreezeSet` pointwise equals
`id`. -/
theorem cylFreezeSet_isFreezingSet :
    IsFreezingSet ((cuAdjGraph 22 22).induce cylInfSet) cylFreezeSet := by
  let G := (cuAdjGraph 22 22).induce cylInfSet
  let pt (k : ℕ) (i : ZMod 7) : cylInfSet := ⟨cylInfPt k i, k, i, rfl⟩
  intro f hf hfix
  have hlayer : ∀ (k : ℕ) (i : ZMod 7), f (pt k i) = pt k i := fun k ↦ by
    induction k with
    | zero => exact fun i ↦ hfix (pt 0 i) rfl
    | succ k ih =>
      intro i
      let r : ZMod 3 := (k : ZMod 3)
      have hadj₀ : G.Adj (pt (k + 1) i) (pt k i) :=
        (cylInfSet_adj_succ k i i (Or.inl ⟨by push_cast; rfl, Or.inl rfl⟩)).symm
      have hadj₁ : G.Adj (pt (k + 1) i) (pt k (i - cylStep r)) :=
        (cylInfSet_adj_succ k i (i - cylStep r)
          (Or.inl ⟨by push_cast; rfl, Or.inr (sub_add_cancel i (cylStep r)).symm⟩)).symm
      have haoe₀ : G.AdjOrEq (f (pt (k + 1) i)) (pt k i) := ih i ▸ hf.adjOrEq hadj₀
      have haoe₁ : G.AdjOrEq (f (pt (k + 1) i)) (pt k (i - cylStep r)) :=
        ih (i - cylStep r) ▸ hf.adjOrEq hadj₁
      obtain ⟨k', j, hfq_val⟩ := (f (pt (k + 1) i)).2
      have hfq : f (pt (k + 1) i) = pt k' j := Subtype.ext hfq_val
      rw [hfq] at haoe₀ haoe₁
      obtain ⟨hk_diff, hbase₀⟩ := cylInfSet_adjOrEq_iff.mp haoe₀
      obtain ⟨_, hbase₁⟩ := cylInfSet_adjOrEq_iff.mp haoe₁
      rcases Prod.mk.inj (cylBaseGraph_unique_common_adjOrEq r i ((k' : ZMod 3), j)
        hbase₀ hbase₁) with ⟨hr_eq, rfl⟩
      have hk'_eq : k' = k + 1 := by
        rcases (by omega : k' = k + 1 ∨ k' = k ∨ k = k' + 1) with hk1 | hk0 | hk_prev
        · exact hk1
        · subst hk0; dsimp only [r] at hr_eq
          exact absurd (add_left_cancel ((add_zero (k' : ZMod 3)).trans hr_eq)) (by decide)
        · subst hk_prev; dsimp only [r] at hr_eq; push_cast at hr_eq
          have h02 : (k' : ZMod 3) + 0 = (k' : ZMod 3) + 2 := by linear_combination hr_eq
          exact absurd (add_left_cancel h02) (by decide)
      subst hk'_eq; exact hfq
  funext x; obtain ⟨_, k, i, rfl⟩ := x; exact hlayer k i

/-- On the infinite `c_{22}`-connected digital image `(cylInfSet, c_{22})`, the finite nonempty
subset `cylFreezeSet` is a `(0, n)`-limiting set for every `n : ℕ`. -/
theorem cylInfGraph_isLimitingSet_zero (n : ℕ) :
    IsLimitingSet ((cuAdjGraph 22 22).induce cylInfSet) cylFreezeSet 0 n :=
  IsLimitingSet.mono_params le_rfl (Nat.zero_le n)
    ((isLimitingSet_zero_zero_iff cylInfGraph_connected).mpr cylFreezeSet_isFreezingSet)

/-- Counterexample summary refuting unrestricted infinite non-limitation: there exist dimensions
`1 ≤ u ≤ d`, an infinite `c_u`-connected subset `X ⊆ ℤ^d`, and a nonempty finite proper subset
`A ⊂ X` such that `(X, c_u)` is `(A, 0, n)`-limited for every `n ∈ ℕ`. -/
theorem exists_infinite_connected_cuAdj_limitingSet_counterexample :
    ∃ (d u : ℕ) (X : Set (Fin d → ℤ)) (A : Set X),
      1 ≤ u ∧ u ≤ d ∧ X.Infinite ∧ ((cuAdjGraph d u).induce X).Connected ∧
      A.Nonempty ∧ A.Finite ∧ A ≠ Set.univ ∧
      ∀ n : ℕ, IsLimitingSet ((cuAdjGraph d u).induce X) A 0 n := by
  refine ⟨22, 22, cylInfSet, cylFreezeSet, by decide, le_rfl, cylInfSet_infinite,
    cylInfGraph_connected, cylFreezeSet_nonempty, cylFreezeSet_finite, ?_,
    cylInfGraph_isLimitingSet_zero⟩
  intro huniv
  have h1 : (⟨cylInfPt 1 0, 1, 0, rfl⟩ : cylInfSet) ∈ (Set.univ : Set cylInfSet) := trivial
  rw [← huniv] at h1; change (1 : ℤ) = 0 at h1; omega

/-! #### 3.2 Sharp Repaired Non-Limitation Theorems on Infinite Grids and Clamping-Closed Sets -/

/-- One-dimensional integer clamping onto `[-k, k]_ℤ`. -/
def intClamp (k : ℕ) (z : ℤ) : ℤ := max (-(k : ℤ)) (min (k : ℤ) z)

/-- Definitional unfolding of `intClamp`. -/
lemma intClamp_def (k : ℕ) (z : ℤ) : intClamp k z = max (-(k : ℤ)) (min (k : ℤ) z) := rfl

private lemma intClamp_eq_self {k : ℕ} {z : ℤ} (hlo : -(k : ℤ) ≤ z) (hhi : z ≤ (k : ℤ)) :
    intClamp k z = z := by simp [intClamp, min_eq_right hhi, max_eq_right hlo]

private lemma intClamp_bounds (k : ℕ) (z : ℤ) :
    -(k : ℤ) ≤ intClamp k z ∧ intClamp k z ≤ (k : ℤ) := by dsimp only [intClamp]; omega

private lemma abs_intClamp_sub_le (k : ℕ) {z₁ z₂ : ℤ} (h : |z₁ - z₂| ≤ 1) :
    |intClamp k z₁ - intClamp k z₂| ≤ 1 := by dsimp only [intClamp]; rw [abs_le] at h ⊢; omega

/-- Coordinatewise clamping `r_d : ℤ^d → [-k, k]_ℤ^d` mapping `x ↦ (intClamp k (x i))_i`. -/
def gridClamp (d k : ℕ) (x : Fin d → ℤ) (i : Fin d) : ℤ := intClamp k (x i)

/-- Definitional unfolding of `gridClamp`. -/
lemma gridClamp_def (d k : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    gridClamp d k x i = intClamp k (x i) := rfl

/-- Coordinate evaluation of `gridClamp`. -/
@[simp, grind =]
lemma gridClamp_apply (d k : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    gridClamp d k x i = intClamp k (x i) := rfl

/-- Coordinatewise clamping `gridClamp d k` is digitally continuous on `cuAdjGraph d u` for all
`d, u, k : ℕ`. -/
theorem isDigitalContinuous_gridClamp (d u k : ℕ) :
    (cuAdjGraph d u).IsDigitalContinuous (cuAdjGraph d u) (gridClamp d k) := by
  rw [isDigitalContinuous_iff_adjOrEq]; intro x y hadj
  obtain ⟨_, hcard, hrest⟩ := cuAdj_iff.mp (cuAdjGraph_adj.mp hadj)
  by_cases hEq : gridClamp d k x = gridClamp d k y
  · exact adjOrEq_iff.mpr (Or.inr hEq)
  · refine adjOrEq_iff.mpr (Or.inl (cuAdjGraph_adj.mpr (cuAdj_iff.mpr ⟨hEq, ?_, ?_⟩)))
    · refine (Finset.card_le_card fun i hi ↦ ?_).trans hcard
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hnot1; simp [gridClamp, hrest i hnot1] at hi
    · intro j hj
      by_cases hxy1 : |x j - y j| = 1
      · have hle1 : |gridClamp d k x j - gridClamp d k y j| ≤ 1 := abs_intClamp_sub_le k hxy1.le
        rw [abs_le] at hle1; by_contra hne_j; apply hj; rw [abs_eq (by positivity)]; omega
      · simp [gridClamp, hrest j hxy1]

private lemma intLInfDist_le_cuAdjGraph_walk_length {d u : ℕ} {x y : Fin d → ℤ}
    (w : (cuAdjGraph d u).Walk x y) : intLInfDist x y ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hab := (cuAdj_iff_intLInfDist_eq_one_and_card_le.mp (cuAdjGraph_adj.mp hadj)).1
    rw [Walk.length_cons, ← hab, Nat.add_comm p.length]
    exact (intLInfDist_triangle a b c).trans (Nat.add_le_add_left ih _)

private lemma intLInfDist_le_cuAdjGraph_induce_walk_length {d u : ℕ} {X : Set (Fin d → ℤ)}
    {x y : X} (w : ((cuAdjGraph d u).induce X).Walk x y) : intLInfDist x.1 y.1 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hab := (cuAdj_iff_intLInfDist_eq_one_and_card_le.mp
      (cuAdjGraph_adj.mp (SimpleGraph.induce_adj.mp hadj))).1
    rw [Walk.length_cons, ← hab, Nat.add_comm p.length]
    exact (intLInfDist_triangle a.1 b.1 c.1).trans (Nat.add_le_add_left ih _)

private lemma intLInfDist_le_cuAdjGraph_induce_dist {d u : ℕ} {X : Set (Fin d → ℤ)}
    (hconn : ((cuAdjGraph d u).induce X).Connected) (x y : X) :
    intLInfDist x.1 y.1 ≤ ((cuAdjGraph d u).induce X).dist x y := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  exact (intLInfDist_le_cuAdjGraph_induce_walk_length w).trans_eq hw

/-- Sharp repair on the full integer grid `ℤ^d` (`0 < d`, `1 ≤ u`): for every finite subset
`A ⊆ ℤ^d` and all `m, n ∈ ℕ`, `(ℤ^d, c_u)` is not `(A, m, n)`-limited. -/
theorem ambientGrid_not_isLimitingSet {d u : ℕ} (hd : 0 < d) (hu : 1 ≤ u)
    {A : Set (Fin d → ℤ)} (hA : A.Finite) (m n : ℕ) :
    ¬ IsLimitingSet (cuAdjGraph d u) A m n := by
  intro hlim
  have hconn : (cuAdjGraph d u).Connected :=
    (cuAdjGraph_one_eq_intLatticeGraph d ▸ connected_intLatticeGraph d).mono (cuAdjGraph_mono hu)
  obtain ⟨k, hk⟩ := (hA.image intLInfNorm).bddAbove
  have hfixA : IsNMapOn (cuAdjGraph d u) m A (gridClamp d k) := fun a ha ↦ by
    have ha_eq : gridClamp d k a = a := funext fun i ↦ by
      have hi : (a i).natAbs ≤ k := (natAbs_le_intLInfNorm a i).trans (hk ⟨a, ha, rfl⟩)
      exact intClamp_eq_self (by omega) (by omega)
    rw [ha_eq, SimpleGraph.dist_self]; exact Nat.zero_le m
  let z : Fin d → ℤ := fun _ ↦ (k + n + 1 : ℤ)
  have hn := hlim (gridClamp d k) (isDigitalContinuous_gridClamp d u k) hfixA z
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist z (gridClamp d k z)
  have hc0 := intLInfDist_le_iff.mp
    ((intLInfDist_le_cuAdjGraph_walk_length w).trans (hw.trans_le hn)) ⟨0, hd⟩
  have hclamp_val : gridClamp d k z ⟨0, hd⟩ = (k : ℤ) := by
    dsimp only [gridClamp, intClamp, z]; omega
  rw [hclamp_val] at hc0; dsimp only [z] at hc0; omega

/-- Sharp repair for infinite `c_u`-connected subsets `X ⊆ ℤ^d` admitting a `c_u`-retraction onto
a finite subset containing `A`: for all `m, n ∈ ℕ`, `(X, c_u)` is not `(A, m, n)`-limited. -/
theorem infinite_cuAdj_not_isLimitingSet_of_finite_retract {d u : ℕ} {X : Set (Fin d → ℤ)}
    (hX_inf : X.Infinite) (hX_conn : ((cuAdjGraph d u).induce X).Connected) {A : Set X}
    {Y : Set (Fin d → ℤ)} (hY_fin : Y.Finite) (hAY : Subtype.val '' A ⊆ Y)
    (hret : ((cuAdjGraph d u).induce X).IsDigitalRetract {x : X | x.1 ∈ Y}) (m n : ℕ) :
    ¬ IsLimitingSet ((cuAdjGraph d u).induce X) A m n := by
  intro hlim; let GX := (cuAdjGraph d u).induce X
  obtain ⟨r, hr⟩ := hret; let f : X → X := fun x ↦ (r x).1
  have hf_cont : GX.IsDigitalContinuous GX f :=
    (DigitalMap.subtypeVal GX {x : X | x.1 ∈ Y}).isDigitalContinuous.comp r.isDigitalContinuous
  have hf_A : IsNMapOn GX m A f := fun a ha ↦ by
    have hra : f a = a := congrArg Subtype.val (hr ⟨a, hAY ⟨a, ha, rfl⟩⟩)
    rw [hra, SimpleGraph.dist_self]; exact Nat.zero_le m
  have hf_n : IsNMap GX n f := hlim f hf_cont hf_A
  let B : Set (Fin d → ℤ) := ⋃ y ∈ Y, (intLInfBall y n : Set (Fin d → ℤ))
  have hB_fin : B.Finite := hY_fin.biUnion fun y _ ↦ Finset.finite_toSet (intLInfBall y n)
  obtain ⟨z, hzX, hzB⟩ := (hX_inf.sdiff hB_fin).nonempty
  let xz : X := ⟨z, hzX⟩
  have hlinf := (intLInfDist_le_cuAdjGraph_induce_dist hX_conn xz (f xz)).trans (hf_n xz)
  exact hzB (Set.mem_iUnion₂.mpr ⟨(f xz).1, (r xz).2, by
    rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_comm]; exact hlinf⟩)

/-- Sharp repair for infinite `c_u`-connected subsets `X ⊆ ℤ^d` closed under coordinate clamping
`gridClamp d k` at arbitrarily large cube radii `k`: for every finite `A ⊆ X` and all `m, n ∈ ℕ`,
`(X, c_u)` is not `(A, m, n)`-limited. -/
theorem infinite_cuAdj_not_isLimitingSet_of_clamp_closed {d u : ℕ} {X : Set (Fin d → ℤ)}
    (hX_inf : X.Infinite) (hX_conn : ((cuAdjGraph d u).induce X).Connected)
    (hclamp : ∀ k₀ : ℕ, ∃ k : ℕ, k₀ ≤ k ∧ ∀ x ∈ X, gridClamp d k x ∈ X)
    {A : Set X} (hA : A.Finite) (m n : ℕ) :
    ¬ IsLimitingSet ((cuAdjGraph d u).induce X) A m n := by
  obtain ⟨k₀, hk₀⟩ := (hA.image fun a : X ↦ intLInfNorm a.1).bddAbove
  obtain ⟨k, hk_ge, hkX⟩ := hclamp k₀
  let R : GenIntRect d := GenIntRect.ofLInfBall 0 k
  have hY_fin : R.toSet.Finite := R.coe_toFinset ▸ Finset.finite_toSet R.toFinset
  have hAY : Subtype.val '' A ⊆ R.toSet := by
    rintro _ ⟨a, ha, rfl⟩ i
    have hi : (a.1 i).natAbs ≤ k :=
      ((natAbs_le_intLInfNorm a.1 i).trans (hk₀ ⟨a, ha, rfl⟩)).trans hk_ge
    simp only [R, GenIntRect.ofLInfBall_lower, GenIntRect.ofLInfBall_upper, Pi.zero_apply, zero_sub,
      zero_add]; omega
  have hret : ((cuAdjGraph d u).induce X).IsDigitalRetract {x : X | x.1 ∈ R.toSet} := by
    refine isDigitalRetract_iff_exists_endo.mpr
      ⟨⟨fun x ↦ ⟨gridClamp d k x.1, hkX x.1 x.2⟩, fun {x₁ x₂} hadj ↦ ?_⟩, ?_, ?_⟩
    · rcases adjOrEq_iff.mp ((isDigitalContinuous_gridClamp d u k).adjOrEq hadj) with hadj' | hEq
      · exact adjOrEq_iff.mpr (Or.inl hadj')
      · exact adjOrEq_iff.mpr (Or.inr (Subtype.ext hEq))
    · rintro _ ⟨x, rfl⟩ i; simpa [R, gridClamp] using intClamp_bounds k (x.1 i)
    · intro x hx; ext i; have hxi := hx i
      simp only [R, GenIntRect.ofLInfBall_lower, GenIntRect.ofLInfBall_upper, Pi.zero_apply,
        zero_sub, zero_add] at hxi
      exact intClamp_eq_self hxi.1 hxi.2
  exact infinite_cuAdj_not_isLimitingSet_of_finite_retract hX_inf hX_conn hY_fin hAY hret m n

/-! #### 3.3 Multiples of `m` as an `(m, m)`-Limiting Set in `(ℤ, c_1)` -/

/-- The subset `mℤ = {x ∈ ℤ^1 | ∃ k ∈ ℤ, x_0 = m * k}` of integer multiples of `m` in
`ℤ^1` (`Fin 1 → ℤ`). -/
def mulIntSet (m : ℕ) : Set (Fin 1 → ℤ) := {x | ∃ k : ℤ, x 0 = (m : ℤ) * k}

/-- Definitional unfolding of `mulIntSet`. -/
lemma mulIntSet_def (m : ℕ) : mulIntSet m = {x | ∃ k : ℤ, x 0 = (m : ℤ) * k} := rfl

/-- Membership characterization for `mulIntSet`. -/
@[simp, grind =]
lemma mem_mulIntSet_iff {m : ℕ} {x : Fin 1 → ℤ} :
    x ∈ mulIntSet m ↔ ∃ k : ℤ, x 0 = (m : ℤ) * k := Iff.rfl

private lemma cuAdjGraph_one_one_connected : (cuAdjGraph 1 1).Connected :=
  cuAdjGraph_one_eq_intLatticeGraph 1 ▸ connected_intLatticeGraph 1

private lemma cuAdjGraph_one_one_dist (x y : Fin 1 → ℤ) :
    (cuAdjGraph 1 1).dist x y = (x 0 - y 0).natAbs := by
  rw [cuAdjGraph_one_eq_intLatticeGraph 1, intLatticeGraph_dist_eq_intL1Dist, intL1Dist_def,
    intL1Norm_def, Fin.sum_univ_one, Pi.sub_apply]

/-- For every positive integer `1 ≤ m`, `mulIntSet m` (`mℤ`) is an `(m, m)`-limiting set for the
infinite digital line `(ℤ, c_1)` (`cuAdjGraph 1 1`). -/
theorem mulIntSet_isLimitingSet {m : ℕ} (hm : 1 ≤ m) :
    IsLimitingSet (cuAdjGraph 1 1) (mulIntSet m) m m := by
  intro f hf hfA z
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  let k : ℤ := z 0 / (m : ℤ); let q : ℤ := z 0 % (m : ℤ)
  have hdiv : (m : ℤ) * k + q = z 0 := Int.mul_ediv_add_emod (z 0) (m : ℤ)
  have hq0 : 0 ≤ q := Int.emod_nonneg (z 0) (by omega)
  have hqm : q < (m : ℤ) := Int.emod_lt_of_pos (z 0) hm_pos
  let aL : Fin 1 → ℤ := fun _ ↦ (m : ℤ) * k
  let aR : Fin 1 → ℤ := fun _ ↦ (m : ℤ) * (k + 1)
  have haL : ((m : ℤ) * k - f aL 0).natAbs ≤ m := by
    simpa [cuAdjGraph_one_one_dist, aL] using hfA aL ⟨k, rfl⟩
  have haR : ((m : ℤ) * (k + 1) - f aR 0).natAbs ≤ m := by
    simpa [cuAdjGraph_one_one_dist, aR] using hfA aR ⟨k + 1, rfl⟩
  have hlipL : (f z 0 - f aL 0).natAbs ≤ (z 0 - (m : ℤ) * k).natAbs := by
    simpa [cuAdjGraph_one_one_dist, aL] using
      IsDigitalContinuous.dist_le cuAdjGraph_one_one_connected hf z aL
  have hlipR : (f z 0 - f aR 0).natAbs ≤ (z 0 - (m : ℤ) * (k + 1)).natAbs := by
    simpa [cuAdjGraph_one_one_dist, aR] using
      IsDigitalContinuous.dist_le cuAdjGraph_one_one_connected hf z aR
  rw [cuAdjGraph_one_one_dist]
  rw [show (m : ℤ) * (k + 1) = (m : ℤ) * k + (m : ℤ) by ring] at haR hlipR; omega

/-- Sharpness of `1 ≤ m` in `mulIntSet_isLimitingSet`: at `m = 0`, `0ℤ = {0}` is finite, so
`mulIntSet 0` is not `(0, n)`-limiting for `(ℤ, c_1)` for any `n : ℕ`. -/
theorem mulIntSet_zero_not_isLimitingSet (n : ℕ) :
    ¬ IsLimitingSet (cuAdjGraph 1 1) (mulIntSet 0) 0 n := by
  refine ambientGrid_not_isLimitingSet (by decide) le_rfl ?_ 0 n
  refine (Set.finite_singleton (0 : Fin 1 → ℤ)).subset fun x ⟨k, hk⟩ ↦ ?_
  ext i; rw [Fin.eq_zero i]; simpa using hk

end InfiniteImages

end Papers.arxiv_2302_01383
