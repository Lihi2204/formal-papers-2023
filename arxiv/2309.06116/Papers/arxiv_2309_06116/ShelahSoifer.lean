module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitayu Banerjee, Zalán Molnár, Alexa
   Gopaulsingh, "Distinguishing colorings, proper colorings, and covering properties without the
   Axiom of Choice", arXiv:2309.06116, https://arxiv.org/abs/2309.06116, DOI:
   https://doi.org/10.26493/1855-3974.3233.185. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2309_06116.Defs
import PaperLib.MeasureTheory.Group.SteinhausWeil
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability
import Mathlib.NumberTheory.Real.Irrational

/-!
# Shelah–Soifer Graph, Positive-Measure Difference Sets, and Domination under $\mathsf{AC}_2$

Formalizes the Shelah–Soifer graph $G = (\mathbb{R}, \rho)$, the Herrlich–Rhineghost positive
Lebesgue measure difference property, and the $\mathsf{ZF}$ properties of $G$ (minimal dominating
sets under $\mathsf{AC}_2$ via relativized Dedekind reals and two-coloring of components, and
non-measurability or zero Lebesgue measure of independent sets) from Amitayu Banerjee, Zalán
Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings, proper colorings, and covering
properties without the Axiom of Choice"* (`arXiv:2309.06116`), proved under standard Lean axioms.
-/

public section
universe u
namespace Papers.arxiv_2309_06116

open scoped Pointwise

/-! ### 1. Canonical Real Shelah–Soifer Graph and Component Parity Structure -/

/-- Difference predicate $d \in (\mathbb{Q} + \sqrt{2}) \cup (\mathbb{Q} - \sqrt{2})$. -/
def IsShelahSoiferDiff (d : ℝ) : Prop :=
  (∃ q : ℚ, d = (q : ℝ) + Real.sqrt 2) ∨ (∃ q : ℚ, d = (q : ℝ) - Real.sqrt 2)

theorem isShelahSoiferDiff_def (d : ℝ) : IsShelahSoiferDiff d =
    ((∃ q : ℚ, d = (q : ℝ) + Real.sqrt 2) ∨ (∃ q : ℚ, d = (q : ℝ) - Real.sqrt 2)) := by rfl

@[grind =] theorem isShelahSoiferDiff_iff {d : ℝ} : IsShelahSoiferDiff d ↔
    (∃ q : ℚ, d = (q : ℝ) + Real.sqrt 2) ∨ (∃ q : ℚ, d = (q : ℝ) - Real.sqrt 2) := by rfl

theorem not_isShelahSoiferDiff_zero : ¬ IsShelahSoiferDiff 0 := by
  rintro (⟨q, hq⟩ | ⟨q, hq⟩)
  · exact irrational_sqrt_two.ne_rat (-q) (by push_cast; linarith)
  · exact irrational_sqrt_two.ne_rat q (by linarith)

theorem IsShelahSoiferDiff.neg {d : ℝ} (h : IsShelahSoiferDiff d) : IsShelahSoiferDiff (-d) := by
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inr ⟨-q, by push_cast; ring⟩
  · exact Or.inl ⟨-q, by push_cast; ring⟩

theorem isShelahSoiferDiff_neg_iff {d : ℝ} :
    IsShelahSoiferDiff (-d) ↔ IsShelahSoiferDiff d :=
  ⟨fun h ↦ by simpa using h.neg, IsShelahSoiferDiff.neg⟩

theorem eq_and_eq_of_rat_add_int_mul_sqrt_two {q₁ q₂ : ℚ} {z₁ z₂ : ℤ}
    (h : (q₁ : ℝ) + (z₁ : ℝ) * Real.sqrt 2 = (q₂ : ℝ) + (z₂ : ℝ) * Real.sqrt 2) :
    q₁ = q₂ ∧ z₁ = z₂ := by
  have hz : z₁ = z₂ := by
    by_contra hne
    have hzne : ((z₁ - z₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hmul : ((z₁ - z₂ : ℤ) : ℝ) * Real.sqrt 2 = ((q₂ - q₁ : ℚ) : ℝ) := by push_cast; linarith
    have hrat : Real.sqrt 2 = (((q₂ - q₁) / ((z₁ - z₂ : ℤ) : ℚ) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_intCast]
      exact (eq_div_iff hzne).mpr (by rw [mul_comm]; exact hmul)
    exact irrational_sqrt_two.ne_rat _ hrat
  subst hz; exact ⟨Rat.cast_injective (add_right_cancel h), rfl⟩

/-- The Shelah–Soifer graph $G = (\mathbb{R}, \rho)$ with adjacency
$x \rho y \iff x - y \in (\mathbb{Q} + \sqrt{2}) \cup (\mathbb{Q} - \sqrt{2})$. -/
def shelahSoiferGraph : SimpleGraph ℝ where
  Adj x y := IsShelahSoiferDiff (x - y)
  symm := ⟨fun _ _ h ↦ by simpa [neg_sub] using h.neg⟩
  loopless := ⟨fun _ h ↦ not_isShelahSoiferDiff_zero (by simpa using h)⟩

theorem shelahSoiferGraph_def : shelahSoiferGraph =
    { Adj := fun x y : ℝ ↦ IsShelahSoiferDiff (x - y)
      symm := ⟨fun _ _ h ↦ by simpa [neg_sub] using h.neg⟩
      loopless := ⟨fun _ h ↦ not_isShelahSoiferDiff_zero (by simpa using h)⟩ } := by rfl

@[simp, grind =] theorem shelahSoiferGraph_adj {x y : ℝ} :
    shelahSoiferGraph.Adj x y ↔ IsShelahSoiferDiff (x - y) := by rfl

theorem shelahSoiferGraph_adj_add_sqrt_two (x : ℝ) : shelahSoiferGraph.Adj x (x + Real.sqrt 2) :=
  Or.inr ⟨0, by simp⟩

theorem shelahSoiferGraph_adj_sub_sqrt_two (x : ℝ) : shelahSoiferGraph.Adj x (x - Real.sqrt 2) :=
  Or.inl ⟨0, by simp⟩

theorem shelahSoiferGraph_exists_adj (x : ℝ) : ∃ y : ℝ, shelahSoiferGraph.Adj x y :=
  ⟨x + Real.sqrt 2, shelahSoiferGraph_adj_add_sqrt_two x⟩

private lemma walk_diff_and_parity : ∀ {x y : ℝ} (w : shelahSoiferGraph.Walk x y),
    ∃ (q : ℚ) (z : ℤ), x - y = (q : ℝ) + (z : ℝ) * Real.sqrt 2 ∧ (Even w.length ↔ Even z)
  | _, _, .nil => ⟨0, 0, by simp, by simp⟩
  | _, _, .cons hadj w => by
      obtain ⟨q₂, z₂, hvy, hpar⟩ := walk_diff_and_parity w
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, hpar]
      rcases hadj with ⟨q₁, hxv⟩ | ⟨q₁, hxv⟩
      · refine ⟨q₁ + q₂, z₂ + 1, by push_cast; linarith, ?_⟩; rw [Int.even_add_one]
      · refine ⟨q₁ + q₂, z₂ - 1, by push_cast; linarith, ?_⟩
        have hz2 : z₂ = (z₂ - 1) + 1 := by omega
        conv_lhs => rw [hz2, Int.even_add_one]
        tauto

private lemma reachable_add_rat (y : ℝ) (q : ℚ) : shelahSoiferGraph.Reachable y (y + (q : ℝ)) :=
  (shelahSoiferGraph_adj_add_sqrt_two y).reachable.trans
    (SimpleGraph.Adj.reachable (Or.inl ⟨-q, by push_cast; ring⟩))

private lemma reachable_add_nat_mul_sqrt_two (y : ℝ) :
    ∀ n : ℕ, shelahSoiferGraph.Reachable y (y + (n : ℝ) * Real.sqrt 2)
  | 0 => by simp
  | n + 1 => (reachable_add_nat_mul_sqrt_two y n).trans <| by
      have hEq : y + ((n + 1 : ℕ) : ℝ) * Real.sqrt 2 =
          (y + (n : ℝ) * Real.sqrt 2) + Real.sqrt 2 := by push_cast; ring
      rw [hEq]; exact (shelahSoiferGraph_adj_add_sqrt_two _).reachable

theorem shelahSoiferGraph_reachable_iff (x y : ℝ) : shelahSoiferGraph.Reachable x y ↔
    ∃ (q : ℚ) (z : ℤ), x - y = (q : ℝ) + (z : ℝ) * Real.sqrt 2 := by
  refine ⟨fun ⟨w⟩ ↦ let ⟨q, z, hEq, _⟩ := walk_diff_and_parity w; ⟨q, z, hEq⟩,
    fun ⟨q, z, hEq⟩ ↦ ?_⟩
  have hx : x = (y + (z : ℝ) * Real.sqrt 2) + (q : ℝ) := by linarith
  have hz : shelahSoiferGraph.Reachable y (y + (z : ℝ) * Real.sqrt 2) := by
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · simpa using reachable_add_nat_mul_sqrt_two y n
    · have h1 := reachable_add_nat_mul_sqrt_two (y + ((- (n : ℤ) : ℤ) : ℝ) * Real.sqrt 2) n
      have hEq' : y + ((- (n : ℤ) : ℤ) : ℝ) * Real.sqrt 2 + (n : ℝ) * Real.sqrt 2 = y := by
        push_cast; ring
      rw [hEq'] at h1; exact h1.symm
  rw [hx]; exact (hz.trans (reachable_add_rat _ q)).symm

theorem infinite_connectedComponentSupp_shelahSoiferGraph
    (c : shelahSoiferGraph.ConnectedComponent) : Infinite c.supp := by
  obtain ⟨x, hx⟩ := c.nonempty_supp
  refine Infinite.of_injective (fun n : ℕ ↦ (⟨x + (n : ℝ) * Real.sqrt 2, ?_⟩ : c.supp)) ?_
  · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx, SimpleGraph.ConnectedComponent.eq]; exact (reachable_add_nat_mul_sqrt_two x n).symm
  · intro m n hmn
    have hEq : ((0 : ℚ) : ℝ) + ((m : ℤ) : ℝ) * Real.sqrt 2 =
        ((0 : ℚ) : ℝ) + ((n : ℤ) : ℝ) * Real.sqrt 2 := by
      simpa using congrArg (fun u : c.supp ↦ u.1 - x) hmn
    exact Int.ofNat.inj (eq_and_eq_of_rat_add_int_mul_sqrt_two hEq).2

theorem even_length_walk_self_shelahSoiferGraph {x : ℝ} (w : shelahSoiferGraph.Walk x x) :
    Even w.length := by
  obtain ⟨q, z, hEq, hpar⟩ := walk_diff_and_parity w
  have hz : z = 0 := (eq_and_eq_of_rat_add_int_mul_sqrt_two
    (q₁ := q) (z₁ := z) (q₂ := 0) (z₂ := 0) (by simpa using hEq.symm)).2
  exact hpar.mpr (hz ▸ ⟨0, rfl⟩)

theorem not_odd_length_walk_self_shelahSoiferGraph {x : ℝ} (w : shelahSoiferGraph.Walk x x) :
    ¬ Odd w.length :=
  Nat.not_odd_iff_even.mpr (even_length_walk_self_shelahSoiferGraph w)

theorem even_and_four_le_length_of_isCycle_shelahSoiferGraph {x : ℝ}
    {w : shelahSoiferGraph.Walk x x} (hw : w.IsCycle) : Even w.length ∧ 4 ≤ w.length := by
  obtain ⟨k, hk⟩ := even_length_walk_self_shelahSoiferGraph w
  have h3 := hw.three_le_length
  exact ⟨even_length_walk_self_shelahSoiferGraph w, by omega⟩

theorem shelahSoiferGraph_isBipartite : shelahSoiferGraph.IsBipartite := by
  classical
  let rep : shelahSoiferGraph.ConnectedComponent → ℝ := fun c ↦ Classical.choose c.nonempty_supp
  have hrep : ∀ x : ℝ,
      shelahSoiferGraph.Reachable x (rep (shelahSoiferGraph.connectedComponentMk x)) := fun x ↦ by
    have hm := Classical.choose_spec (shelahSoiferGraph.connectedComponentMk x).nonempty_supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hm
    exact hm.symm
  have hex : ∀ x : ℝ, ∃ (q : ℚ) (z : ℤ),
      x - rep (shelahSoiferGraph.connectedComponentMk x) = (q : ℝ) + (z : ℝ) * Real.sqrt 2 :=
    fun x ↦ (shelahSoiferGraph_reachable_iff _ _).mp (hrep x)
  refine ⟨⟨fun x ↦
      if Even (Classical.choose (Classical.choose_spec (hex x))) then (0 : Fin 2) else 1,
    fun {x y} hadj hcol ↦ ?_⟩⟩
  have hcc := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  set qx := Classical.choose (hex x); set zx := Classical.choose (Classical.choose_spec (hex x))
  have hxEq : x - rep (shelahSoiferGraph.connectedComponentMk x) =
      (qx : ℝ) + (zx : ℝ) * Real.sqrt 2 := Classical.choose_spec (Classical.choose_spec (hex x))
  set qy := Classical.choose (hex y); set zy := Classical.choose (Classical.choose_spec (hex y))
  have hyEq : y - rep (shelahSoiferGraph.connectedComponentMk y) =
      (qy : ℝ) + (zy : ℝ) * Real.sqrt 2 := Classical.choose_spec (Classical.choose_spec (hex y))
  rw [← hcc] at hyEq
  have hdiff : x - y = ((qx - qy : ℚ) : ℝ) + ((zx - zy : ℤ) : ℝ) * Real.sqrt 2 := by
    push_cast; linarith
  have hpar : ¬ (Even zx ↔ Even zy) := by
    rcases hadj with ⟨q₀, hxy⟩ | ⟨q₀, hxy⟩
    · have hEq : ((qx - qy : ℚ) : ℝ) + ((zx - zy : ℤ) : ℝ) * Real.sqrt 2 =
          (q₀ : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 2 := by simpa using hdiff.symm.trans hxy
      have hz : zx - zy = 1 := (eq_and_eq_of_rat_add_int_mul_sqrt_two hEq).2
      have hzx : zx = zy + 1 := by omega
      rw [hzx, Int.even_add_one]; tauto
    · have hEq : ((qx - qy : ℚ) : ℝ) + ((zx - zy : ℤ) : ℝ) * Real.sqrt 2 =
          (q₀ : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 2 := by push_cast; linarith [hdiff.symm.trans hxy]
      have hz : zx - zy = -1 := (eq_and_eq_of_rat_add_int_mul_sqrt_two hEq).2
      have hzy : zy = zx + 1 := by omega
      rw [hzy, Int.even_add_one]; tauto
  by_cases hex1 : Even zx <;> by_cases hey1 : Even zy <;> simp_all

/-! ### 2. Positive-Measure Difference Sets and Measure of Independent Sets -/

/-- **Herrlich–Rhineghost positive-measure difference property** (null-measurable form): every
Lebesgue null-measurable subset $X \subseteq \mathbb{R}$ of positive measure contains $x, y \in X$
with $y - x \in \mathbb{Q} + \sqrt{2}$. -/
theorem exists_sub_mem_rat_add_sqrt_two_of_volume_pos {X : Set ℝ}
    (hX : MeasureTheory.NullMeasurableSet X MeasureTheory.volume)
    (hpos : 0 < MeasureTheory.volume X) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ q : ℚ, y - x = (q : ℝ) + Real.sqrt 2 := by
  have hnhds : X - X ∈ nhds (0 : ℝ) :=
    MeasureTheory.sub_mem_nhds_zero_of_nullMeasurableSet_addHaar_pos MeasureTheory.volume hX hpos
  obtain ⟨r, _, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (show -Real.sqrt 2 - r < -Real.sqrt 2 + r by linarith)
  have hmem : (q : ℝ) + Real.sqrt 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith, by linarith⟩
  obtain ⟨y, hy, x, hx, hyx⟩ := Set.mem_sub.mp (hball hmem)
  exact ⟨x, hx, y, hy, q, hyx⟩

/-- **Herrlich–Rhineghost positive-measure difference property** (Borel-measurable form). -/
theorem exists_sub_mem_rat_add_sqrt_two_of_measurableSet_volume_pos {X : Set ℝ}
    (hX : MeasurableSet X) (hpos : 0 < MeasureTheory.volume X) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ q : ℚ, y - x = (q : ℝ) + Real.sqrt 2 :=
  exists_sub_mem_rat_add_sqrt_two_of_volume_pos hX.nullMeasurableSet hpos

/-- Every independent set of the Shelah–Soifer graph is either not Lebesgue null-measurable or of
Lebesgue measure zero. -/
theorem shelahSoiferGraph_indepSet_not_nullMeasurable_or_volume_zero {S : Set ℝ}
    (hS : shelahSoiferGraph.IsIndepSet S) :
    ¬ MeasureTheory.NullMeasurableSet S MeasureTheory.volume ∨ MeasureTheory.volume S = 0 := by
  by_cases hm : MeasureTheory.NullMeasurableSet S MeasureTheory.volume
  · refine Or.inr (eq_zero_or_pos (MeasureTheory.volume S) |>.resolve_right fun hpos ↦ ?_)
    obtain ⟨x, hx, y, hy, q, hyx⟩ := exists_sub_mem_rat_add_sqrt_two_of_volume_pos hm hpos
    have hadj : shelahSoiferGraph.Adj y x := Or.inl ⟨q, hyx⟩
    exact hS hy hx hadj.ne hadj
  · exact Or.inl hm

/-- Every independent set of the Shelah–Soifer graph is either not Borel-measurable or of Lebesgue
measure zero. -/
theorem shelahSoiferGraph_indepSet_not_measurableSet_or_volume_zero {S : Set ℝ}
    (hS : shelahSoiferGraph.IsIndepSet S) :
    ¬ MeasurableSet S ∨ MeasureTheory.volume S = 0 :=
  (shelahSoiferGraph_indepSet_not_nullMeasurable_or_volume_zero hS).imp
    (fun h hm ↦ h hm.nullMeasurableSet) id

/-! ### 3. Relativized Dedekind Reals and Shelah–Soifer Graph in $\mathsf{ZF}$ Models -/

/-- Natural number `n` embedded as a von Neumann finite ordinal `(n : Ordinal.{u}).toZFSet`. -/
noncomputable def natZF (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

@[simp] lemma natZF_zero : natZF.{u} 0 = ∅ := Ordinal.toZFSet_zero

lemma natZF_succ (n : ℕ) : natZF.{u} (n + 1) = insert (natZF n) (natZF n) := by
  simp [natZF, Nat.cast_add, Nat.cast_one]

lemma natZF_injective : Function.Injective natZF.{u} :=
  fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)

@[simp] lemma mem_natZF_iff {m n : ℕ} : natZF.{u} m ∈ natZF.{u} n ↔ m < n := by
  rw [natZF, natZF, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt]

lemma mem_omega_iff_exists_natZF {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, x = natZF n := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨β, hβ, hEq⟩ ↦ ?_, fun ⟨n, hEq⟩ ↦ ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, hEq.symm⟩⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; exact ⟨n, hEq.symm⟩

lemma mem_omega_sdiff_zero_iff {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} \ {∅} ↔ ∃ c : ℕ, c ≠ 0 ∧ x = natZF c := by
  rw [ZFSet.mem_sdiff, mem_omega_iff_exists_natZF, ZFSet.mem_singleton]
  refine ⟨fun ⟨⟨c, hcEq⟩, hne⟩ ↦ ⟨c, fun hc ↦ hne (hcEq.trans (hc ▸ natZF_zero)), hcEq⟩,
    fun ⟨c, hc, hcEq⟩ ↦ ⟨⟨c, hcEq⟩, fun h ↦ hc (natZF_injective (hcEq.symm.trans
      (h.trans natZF_zero.symm)))⟩⟩

private lemma mem_two_toZFSet_iff {x : ZFSet.{u}} :
    x ∈ (2 : Ordinal.{u}).toZFSet ↔ x = ∅ ∨ x = {∅} := by
  have h1 : natZF.{u} 1 = {∅} := by rw [natZF_succ 0, natZF_zero]; ext z; simp
  have h2 : (2 : Ordinal.{u}).toZFSet = insert ({∅} : ZFSet.{u}) {∅} := by
    have h2' := natZF_succ.{u} 1; rwa [h1] at h2'
  rw [h2, ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_comm]

private lemma empty_ne_singleton_empty : (∅ : ZFSet.{u}) ≠ {∅} :=
  fun h ↦ by simpa using ZFSet.ext_iff.mp h ∅

/-- Difference-fraction code set $((\omega \times \omega) \times (\omega \setminus \{\emptyset\}))$
representing $((a : \mathbb{Q}) - b) / c$ for $a, b \in \mathbb{N}$ and $c \ge 1$. -/
noncomputable def fracCodeSet : ZFSet.{u} :=
  (ZFSet.omega.prod ZFSet.omega).prod (ZFSet.omega \ {∅})

theorem fracCodeSet_def : fracCodeSet.{u} =
    (ZFSet.omega.prod ZFSet.omega).prod (ZFSet.omega \ {∅}) := by rfl

theorem fracCodeSet_mem {M : ZFClass.{u}} (hrud : M.IsRudimentaryClosed) : fracCodeSet.{u} ∈ M :=
  hrud.prod_mem (hrud.prod_mem hrud.omega_mem hrud.omega_mem)
    (hrud.sdiff_mem hrud.omega_mem (hrud.singleton_mem hrud.empty_mem))

lemma mem_fracCodeSet_iff {u : ZFSet.{u}} :
    u ∈ fracCodeSet.{u} ↔ ∃ a b c : ℕ, c ≠ 0 ∧
      u = ZFSet.pair (ZFSet.pair (natZF a) (natZF b)) (natZF c) := by
  rw [fracCodeSet_def, ZFSet.mem_prod]
  refine ⟨fun ⟨p, hp, q, hq, huEq⟩ ↦ ?_, fun ⟨a, b, c, hc, huEq⟩ ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hp
    obtain ⟨a, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
    obtain ⟨b, rfl⟩ := mem_omega_iff_exists_natZF.mp hy
    obtain ⟨c, hc, rfl⟩ := mem_omega_sdiff_zero_iff.mp hq
    exact ⟨a, b, c, hc, huEq⟩
  · exact ⟨_, ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨a, rfl⟩,
      mem_omega_iff_exists_natZF.mpr ⟨b, rfl⟩⟩,
      _, mem_omega_sdiff_zero_iff.mpr ⟨c, hc, rfl⟩, huEq⟩

/-- Rational value decoded from a difference-fraction code `u : ZFSet.{u}`. -/
noncomputable def decodeFrac (u : ZFSet.{u}) : ℚ :=
  @dite _ (∃ a b c : ℕ, c ≠ 0 ∧ u = ZFSet.pair (ZFSet.pair (natZF a) (natZF b)) (natZF c))
    (Classical.propDecidable _)
    (fun h ↦
      let a : ℕ := Classical.choose h
      let b : ℕ := Classical.choose (Classical.choose_spec h)
      let c : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      (((a : ℚ) - (b : ℚ)) / (c : ℚ)))
    (fun _ ↦ 0)

lemma decodeFrac_mk (a b : ℕ) {c : ℕ} (hc : c ≠ 0) :
    decodeFrac (ZFSet.pair (ZFSet.pair (natZF.{u} a) (natZF b)) (natZF c)) =
      ((a : ℚ) - (b : ℚ)) / (c : ℚ) := by
  have hex : ∃ a' b' c' : ℕ, c' ≠ 0 ∧
      ZFSet.pair (ZFSet.pair (natZF.{u} a) (natZF b)) (natZF c) =
        ZFSet.pair (ZFSet.pair (natZF.{u} a') (natZF b')) (natZF c') := ⟨a, b, c, hc, rfl⟩
  rw [decodeFrac, dite_eq_left hex]
  have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2
  obtain ⟨hp, hcq⟩ := ZFSet.pair_injective hspec
  obtain ⟨haq, hbq⟩ := ZFSet.pair_injective hp
  have h1 : ((Classical.choose hex : ℕ) : ℚ) = a := congrArg Nat.cast (natZF_injective haq.symm)
  have h2 : ((Classical.choose (Classical.choose_spec hex) : ℕ) : ℚ) = b :=
    congrArg Nat.cast (natZF_injective hbq.symm)
  have h3 : ((Classical.choose (Classical.choose_spec (Classical.choose_spec hex)) : ℕ) : ℚ) =
      c := congrArg Nat.cast (natZF_injective hcq.symm)
  dsimp only; rw [h1, h2, h3]

/-- Canonical difference-fraction code in `fracCodeSet` representing `q : ℚ`. -/
noncomputable def encodeRat (q : ℚ) : ZFSet.{u} :=
  ZFSet.pair (ZFSet.pair (natZF q.num.toNat) (natZF (-q.num).toNat)) (natZF q.den)

lemma encodeRat_mem_fracCodeSet (q : ℚ) : encodeRat.{u} q ∈ fracCodeSet.{u} :=
  mem_fracCodeSet_iff.mpr ⟨q.num.toNat, (-q.num).toNat, q.den, q.den_nz, rfl⟩

lemma decodeFrac_encodeRat (q : ℚ) : decodeFrac (encodeRat.{u} q) = q := by
  rw [encodeRat, decodeFrac_mk q.num.toNat (-q.num).toNat q.den_nz]
  have hnum : ((q.num.toNat : ℕ) : ℚ) - ((-q.num).toNat : ℕ) = (q.num : ℚ) := by
    have hz : ((q.num.toNat : ℕ) : ℤ) - ((-q.num).toNat : ℤ) = q.num := by omega
    exact_mod_cast hz
  rw [hnum, Rat.num_div_den]

/-! #### Definability Helpers and Arithmetic Relations in `M` -/

private lemma vecCons_succ {α : Type*} {k : ℕ} (a : α) (xs : Fin k → α) :
    Matrix.vecCons a xs ∘ Fin.succ = xs := funext fun i ↦ Matrix.cons_val_succ a xs i

private def IsDT (M : ZFClass.{u}) (k : ℕ) (t : (Fin k → M) → ZFSet.{u}) : Prop :=
  (∀ xs, t xs ∈ M) ∧ ZFClass.IsDef M (k + 1) (fun xs ↦ (xs 0).1 = t (xs ∘ Fin.succ))

private lemma dtVar {M : ZFClass.{u}} {k : ℕ} (i : Fin k) : IsDT M k (fun xs ↦ (xs i).1) :=
  ⟨fun xs ↦ (xs i).2, ZFClass.IsDef.of_eq 0 i.succ⟩

private lemma dtConst {M : ZFClass.{u}} {k : ℕ} {c : ZFSet.{u}} (hc : c ∈ M) :
    IsDT M k (fun _ ↦ c) := ⟨fun _ ↦ hc, ZFClass.IsDef.of_const_eq 0 ⟨c, hc⟩⟩

private lemma IsDT.lift {M : ZFClass.{u}} {k : ℕ} {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) :
    IsDT M (k + 1) (fun xs ↦ t (xs ∘ Fin.succ)) :=
  ⟨fun xs ↦ ht.1 (xs ∘ Fin.succ),
    (ht.2.relabel (Fin.cases 0 (fun j ↦ j.succ.succ))).congr fun xs ↦ by
      rw [show (xs ∘ Fin.cases 0 (fun j : Fin k ↦ j.succ.succ)) ∘ Fin.succ =
        (xs ∘ Fin.succ) ∘ Fin.succ from funext fun _ ↦ rfl]; rfl⟩

private lemma IsDT.eq {M : ZFClass.{u}} {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) : ZFClass.IsDef M k (fun xs ↦ t₁ xs = t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and ht₂.2)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩

private lemma IsDT.mem {M : ZFClass.{u}} {k : ℕ} {t₁ t₂ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) : ZFClass.IsDef M k (fun xs ↦ t₁ xs ∈ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex
      (ht₂.lift.2.and (ZFClass.IsDef.of_mem 1 0))))).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_succ]
    exact ⟨fun h ↦ ⟨⟨t₁ xs, ht₁.1 xs⟩, rfl, ⟨t₂ xs, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hm⟩ ↦ h1 ▸ h2 ▸ hm⟩

private lemma IsDT.sub {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ : (Fin k → M) → ZFSet.{u}} (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    ZFClass.IsDef M k (fun xs ↦ t₁ xs ⊆ t₂ xs) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex (ht₂.lift.2.and
    ((ZFClass.zfDef_sub.toIsDef hM).relabel ![1, 0]))))).congr fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_succ]
    exact ⟨fun h ↦ ⟨⟨_, ht₁.1 xs⟩, rfl, ⟨_, ht₂.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, hs⟩ ↦ h1 ▸ h2 ▸ hs⟩

private lemma IsDT.pair {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ : (Fin k → M) → ZFSet.{u}} (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    IsDT M k (fun xs ↦ ZFSet.pair (t₁ xs) (t₂ xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.pair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hp⟩ ↦ h1 ▸ h2 ▸ hp⟩⟩

private lemma IsDT.upair {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ : (Fin k → M) → ZFSet.{u}} (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) :
    IsDT M k (fun xs ↦ ({t₁ xs, t₂ xs} : ZFSet.{u})) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.upair_mem (ht₁.1 xs) (ht₂.1 xs),
    (ZFClass.IsDef.ex (ht₁.lift.2.and (ZFClass.IsDef.ex (ht₂.lift.lift.2.and
      ((ZFClass.zfDef_isUpair.toIsDef hM).relabel ![1, 0, 2]))))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        vecCons_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht₁.1 (xs ∘ Fin.succ)⟩, rfl, ⟨_, ht₂.1 (xs ∘ Fin.succ)⟩, rfl, h⟩,
        fun ⟨_, h1, _, h2, hu⟩ ↦ h1 ▸ h2 ▸ hu⟩⟩

private lemma IsDT.succ {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) :
    IsDT M k (fun xs ↦ insert (t xs) (t xs)) :=
  ⟨fun xs ↦ hM.isRudimentaryClosed.succ_mem (ht.1 xs),
    (ZFClass.IsDef.ex (ht.lift.2.and
      ((ZFClass.zfDef_isInsert.toIsDef hM).relabel ![0, 0, 1]))).congr fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_succ]
      exact ⟨fun h ↦ ⟨⟨_, ht.1 (xs ∘ Fin.succ)⟩, rfl, h⟩, fun ⟨_, h1, hi⟩ ↦ h1 ▸ hi⟩⟩

private lemma IsDT.isFunc {M : ZFClass.{u}} (hM : M.IsZFModel) {k : ℕ}
    {t₁ t₂ t₃ : (Fin k → M) → ZFSet.{u}}
    (ht₁ : IsDT M k t₁) (ht₂ : IsDT M k t₂) (ht₃ : IsDT M k t₃) :
    ZFClass.IsDef M k (fun xs ↦ ZFSet.IsFunc (t₁ xs) (t₂ xs) (t₃ xs)) :=
  (ZFClass.IsDef.ex (ht₁.2.and (ZFClass.IsDef.ex (ht₂.lift.2.and
    (ZFClass.IsDef.ex (ht₃.lift.lift.2.and
      ((ZFClass.zfDef_isFunc.toIsDef hM).relabel ![2, 1, 0]))))))).congr fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      vecCons_succ]
    exact ⟨fun h ↦ ⟨⟨_, ht₁.1 xs⟩, rfl, ⟨_, ht₂.1 xs⟩, rfl, ⟨_, ht₃.1 xs⟩, rfl, h⟩,
      fun ⟨_, h1, _, h2, _, h3, hf⟩ ↦ h1 ▸ h2 ▸ h3 ▸ hf⟩

private lemma IsDT.bex {M : ZFClass.{u}} (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∃ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.ex (((dtVar 0).mem ht.lift).and hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ ⟨⟨z, htr.mem_of_mem (ht.1 xs) hz⟩, hz, hp⟩,
      fun ⟨z, hz, hp⟩ ↦ ⟨z.1, hz, hp⟩⟩

private lemma IsDT.ball {M : ZFClass.{u}} (htr : M.IsTransitiveClass) {k : ℕ}
    {t : (Fin k → M) → ZFSet.{u}} (ht : IsDT M k t) {P : (Fin k → M) → ZFSet.{u} → Prop}
    (hP : ZFClass.IsDef M (k + 1) (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1)) :
    ZFClass.IsDef M k (fun xs ↦ ∀ z ∈ t xs, P xs z) :=
  (ZFClass.IsDef.all (((dtVar 0).mem ht.lift).imp hP)).congr fun xs ↦ by
    simp only [Matrix.cons_val_zero, vecCons_succ]
    exact ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem (ht.1 xs) hz⟩ hz⟩

private lemma sep_mem_isDef {M : ZFClass.{u}} (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : ZFSet.{u} → Prop} (hP : ZFClass.IsDef M 1 (fun xs ↦ P (xs 0).1)) : A.sep P ∈ M :=
  hP.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hAM

/-- Set-theoretic graph of natural number addition on `ZFSet.omega`. -/
noncomputable def natAddSet : ZFSet.{u} :=
  ((ZFSet.omega.prod ZFSet.omega).prod ZFSet.omega).sep fun p ↦
    ∃ a b : ℕ, p = ZFSet.pair (ZFSet.pair (natZF a) (natZF b)) (natZF (a + b))

lemma pair_mem_natAddSet_iff {a b c : ℕ} :
    ZFSet.pair (ZFSet.pair (natZF.{u} a) (natZF b)) (natZF c) ∈ natAddSet.{u} ↔ a + b = c := by
  rw [natAddSet, ZFSet.mem_sep]
  refine ⟨fun ⟨_, a', b', h⟩ ↦ ?_, fun h ↦ ⟨ZFSet.pair_mem_prod.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨a, rfl⟩,
      mem_omega_iff_exists_natZF.mpr ⟨b, rfl⟩⟩,
      mem_omega_iff_exists_natZF.mpr ⟨c, rfl⟩⟩, a, b, h ▸ rfl⟩⟩
  obtain ⟨hp, hc⟩ := ZFSet.pair_injective h; obtain ⟨ha, hb⟩ := ZFSet.pair_injective hp
  rw [natZF_injective ha, natZF_injective hb, natZF_injective hc]

lemma natAddSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : natAddSet.{u} ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let ω := ZFSet.omega.{u}; let ω2 := ω.prod ω
  have hωM : ω ∈ M := hrud.omega_mem; have hω2M : ω2 ∈ M := hrud.prod_mem hωM hωM
  have hdom : ω2.prod ω ∈ M := hrud.prod_mem hω2M hωM
  let P : ZFSet.{u} → Prop := fun p ↦ ∃ x ∈ ω, ∃ y ∈ ω, ∃ z ∈ ω,
    p = ZFSet.pair (ZFSet.pair x y) z ∧ ∃ f : M, f.1 ⊆ ω2 ∧
      ZFSet.pair ∅ x ∈ f.1 ∧ ZFSet.pair y z ∈ f.1 ∧
      (∀ k ∈ y, ∀ w ∈ ω, ZFSet.pair k w ∈ f.1 → ZFSet.pair (insert k k) (insert w w) ∈ f.1) ∧
      ∀ k ∈ ω, ∀ w₁ ∈ ω, ∀ w₂ ∈ ω, ZFSet.pair k w₁ ∈ f.1 → ZFSet.pair k w₂ ∈ f.1 → w₁ = w₂
  have hEq : natAddSet.{u} = (ω2.prod ω).sep P := by
    ext p; simp only [natAddSet, ZFSet.mem_sep]
    refine ⟨fun ⟨hpdom, a, b, hpEq⟩ ↦ ⟨hpdom, natZF a, mem_omega_iff_exists_natZF.mpr ⟨a, rfl⟩,
      natZF b, mem_omega_iff_exists_natZF.mpr ⟨b, rfl⟩,
      natZF (a + b), mem_omega_iff_exists_natZF.mpr ⟨a + b, rfl⟩, hpEq, ?_⟩,
      fun ⟨hpdom, x, hx, y, hy, z, hz, hpEq, f, _, hf0, hfy, hstep, huniq⟩ ↦ ⟨hpdom, ?_⟩⟩
    · let g : Fin (b + 1) → ZFSet.{u} := fun i ↦ ZFSet.pair (natZF i.1) (natZF (a + i.1))
      refine ⟨⟨ZFSet.range g, hrud.range_fin_mem fun i ↦
          hrud.pair_mem (hrud.natCast_toZFSet_mem _) (hrud.natCast_toZFSet_mem _)⟩,
        fun _ hq ↦ let ⟨i, hi⟩ := ZFSet.mem_range.mp hq; hi ▸ ZFSet.pair_mem_prod.mpr
          ⟨mem_omega_iff_exists_natZF.mpr ⟨_, rfl⟩, mem_omega_iff_exists_natZF.mpr ⟨_, rfl⟩⟩,
        ZFSet.mem_range.mpr ⟨0, by simp [g]⟩,
        ZFSet.mem_range.mpr ⟨Fin.last b, by simp [g, Fin.last]⟩, ?_, ?_⟩
      · intro k hk w _ hkw
        obtain ⟨i, hi⟩ := ZFSet.mem_range.mp hkw; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hi
        rw [← natZF_succ i.1, ← natZF_succ (a + i.1),
          show a + i.1 + 1 = a + (i.1 + 1) from (Nat.add_assoc a i.1 1).symm]
        exact ZFSet.mem_range.mpr ⟨⟨i.1 + 1, Nat.succ_lt_succ (mem_natZF_iff.mp hk)⟩, rfl⟩
      · intro k _ w₁ _ w₂ _ h₁ h₂
        obtain ⟨i₁, hi₁⟩ := ZFSet.mem_range.mp h₁; obtain ⟨i₂, hi₂⟩ := ZFSet.mem_range.mp h₂
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hi₁
        obtain ⟨hk, rfl⟩ := ZFSet.pair_injective hi₂; rw [natZF_injective hk]
    · subst hpEq
      obtain ⟨a, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
      obtain ⟨b, rfl⟩ := mem_omega_iff_exists_natZF.mp hy
      obtain ⟨c, rfl⟩ := mem_omega_iff_exists_natZF.mp hz
      have hind : ∀ m ≤ b, ZFSet.pair (natZF m) (natZF (a + m)) ∈ f.1 := fun m ↦ by
        induction m with
        | zero => intro _; rw [natZF_zero, Nat.add_zero]; exact hf0
        | succ m ih =>
          intro hmb
          have hs := hstep (natZF m) (mem_natZF_iff.mpr (Nat.lt_of_succ_le hmb)) (natZF (a + m))
            (mem_omega_iff_exists_natZF.mpr ⟨a + m, rfl⟩) (ih (Nat.le_of_succ_le hmb))
          simpa only [← natZF_succ, Nat.add_succ] using hs
      have hcEq := huniq (natZF b) (mem_omega_iff_exists_natZF.mpr ⟨b, rfl⟩) (natZF (a + b))
        (mem_omega_iff_exists_natZF.mpr ⟨a + b, rfl⟩) (natZF c)
        (mem_omega_iff_exists_natZF.mpr ⟨c, rfl⟩) (hind b le_rfl) hfy
      exact ⟨a, b, congrArg (ZFSet.pair _) hcEq.symm⟩
  rw [hEq]; refine sep_mem_isDef hM hdom ?_
  have hf0 := ((dtConst hrud.empty_mem).pair hM (dtVar (k := 5) 3)).mem (dtVar 0)
  have hstep : ZFClass.IsDef M 5 (fun ys ↦ ∀ k ∈ (ys 2).1, ∀ w ∈ ω,
      ZFSet.pair k w ∈ (ys 0).1 → ZFSet.pair (insert k k) (insert w w) ∈ (ys 0).1) :=
    (dtVar 2).ball htr (P := fun ys k ↦ ∀ w ∈ ω,
        ZFSet.pair k w ∈ (ys 0).1 → ZFSet.pair (insert k k) (insert w w) ∈ (ys 0).1) <|
      (dtConst hωM).ball htr (P := fun zs w ↦
          ZFSet.pair (zs 0).1 w ∈ (zs 1).1 →
          ZFSet.pair (insert (zs 0).1 (zs 0).1) (insert w w) ∈ (zs 1).1) <|
        (((dtVar 1).pair hM (dtVar 0)).mem (dtVar 2)).imp <|
          (((dtVar 1).succ hM).pair hM ((dtVar 0).succ hM)).mem (dtVar 2)
  have huniq : ZFClass.IsDef M 5 (fun ys ↦ ∀ k ∈ ω, ∀ w₁ ∈ ω, ∀ w₂ ∈ ω,
      ZFSet.pair k w₁ ∈ (ys 0).1 → ZFSet.pair k w₂ ∈ (ys 0).1 → w₁ = w₂) :=
    (dtConst hωM).ball htr (P := fun ys k ↦ ∀ w₁ ∈ ω, ∀ w₂ ∈ ω,
        ZFSet.pair k w₁ ∈ (ys 0).1 → ZFSet.pair k w₂ ∈ (ys 0).1 → w₁ = w₂) <|
      (dtConst hωM).ball htr (P := fun zs w₁ ↦ ∀ w₂ ∈ ω,
          ZFSet.pair (zs 0).1 w₁ ∈ (zs 1).1 → ZFSet.pair (zs 0).1 w₂ ∈ (zs 1).1 → w₁ = w₂) <|
        (dtConst hωM).ball htr (P := fun ws w₂ ↦
            ZFSet.pair (ws 1).1 (ws 0).1 ∈ (ws 2).1 →
            ZFSet.pair (ws 1).1 w₂ ∈ (ws 2).1 → (ws 0).1 = w₂) <|
          (((dtVar 2).pair hM (dtVar 1)).mem (dtVar 3)).imp <|
            (((dtVar 2).pair hM (dtVar 0)).mem (dtVar 3)).imp ((dtVar 1).eq (dtVar 0))
  have hbody : ZFClass.IsDef M 5 (fun ys ↦ (ys 0).1 ⊆ ω2 ∧
      ZFSet.pair ∅ (ys 3).1 ∈ (ys 0).1 ∧ ZFSet.pair (ys 2).1 (ys 1).1 ∈ (ys 0).1 ∧
      (∀ k ∈ (ys 2).1, ∀ w ∈ ω, ZFSet.pair k w ∈ (ys 0).1 →
        ZFSet.pair (insert k k) (insert w w) ∈ (ys 0).1) ∧
      ∀ k ∈ ω, ∀ w₁ ∈ ω, ∀ w₂ ∈ ω,
        ZFSet.pair k w₁ ∈ (ys 0).1 → ZFSet.pair k w₂ ∈ (ys 0).1 → w₁ = w₂) :=
    ((dtVar 0).sub hM (dtConst hω2M)).and
      (hf0.and ((((dtVar 2).pair hM (dtVar 1)).mem (dtVar 0)).and (hstep.and huniq)))
  exact (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hωM).bex htr <|
    ((dtVar 3).eq (((dtVar 2).pair hM (dtVar 1)).pair hM (dtVar 0))).and
      ((ZFClass.IsDef.ex hbody).congr fun _ ↦ Iff.rfl)

/-- Set-theoretic graph of natural number multiplication on `ZFSet.omega`. -/
noncomputable def natMulSet : ZFSet.{u} :=
  ((ZFSet.omega.prod ZFSet.omega).prod ZFSet.omega).sep fun p ↦
    ∃ a b : ℕ, p = ZFSet.pair (ZFSet.pair (natZF a) (natZF b)) (natZF (a * b))

lemma pair_mem_natMulSet_iff {a b c : ℕ} :
    ZFSet.pair (ZFSet.pair (natZF.{u} a) (natZF b)) (natZF c) ∈ natMulSet.{u} ↔ a * b = c := by
  rw [natMulSet, ZFSet.mem_sep]
  refine ⟨fun ⟨_, a', b', h⟩ ↦ ?_, fun h ↦ ⟨ZFSet.pair_mem_prod.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨mem_omega_iff_exists_natZF.mpr ⟨a, rfl⟩,
      mem_omega_iff_exists_natZF.mpr ⟨b, rfl⟩⟩,
      mem_omega_iff_exists_natZF.mpr ⟨c, rfl⟩⟩, a, b, h ▸ rfl⟩⟩
  obtain ⟨hp, hc⟩ := ZFSet.pair_injective h; obtain ⟨ha, hb⟩ := ZFSet.pair_injective hp
  rw [natZF_injective ha, natZF_injective hb, natZF_injective hc]

lemma natMulSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : natMulSet.{u} ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let ω := ZFSet.omega.{u}; let ω2 := ω.prod ω
  have hωM : ω ∈ M := hrud.omega_mem; have hω2M : ω2 ∈ M := hrud.prod_mem hωM hωM
  have hdom : ω2.prod ω ∈ M := hrud.prod_mem hω2M hωM
  have haddM : natAddSet.{u} ∈ M := natAddSet_mem hM
  let P : ZFSet.{u} → Prop := fun p ↦ ∃ x ∈ ω, ∃ y ∈ ω, ∃ z ∈ ω,
    p = ZFSet.pair (ZFSet.pair x y) z ∧ ∃ f : M, f.1 ⊆ ω2 ∧
      ZFSet.pair ∅ ∅ ∈ f.1 ∧ ZFSet.pair y z ∈ f.1 ∧
      (∀ k ∈ y, ∀ w ∈ ω, ∀ w' ∈ ω, ZFSet.pair k w ∈ f.1 →
        ZFSet.pair (ZFSet.pair w x) w' ∈ natAddSet → ZFSet.pair (insert k k) w' ∈ f.1) ∧
      ∀ k ∈ ω, ∀ w₁ ∈ ω, ∀ w₂ ∈ ω, ZFSet.pair k w₁ ∈ f.1 → ZFSet.pair k w₂ ∈ f.1 → w₁ = w₂
  have hEq : natMulSet.{u} = (ω2.prod ω).sep P := by
    ext p; simp only [natMulSet, ZFSet.mem_sep]
    refine ⟨fun ⟨hpdom, a, b, hpEq⟩ ↦ ⟨hpdom, natZF a, mem_omega_iff_exists_natZF.mpr ⟨a, rfl⟩,
      natZF b, mem_omega_iff_exists_natZF.mpr ⟨b, rfl⟩,
      natZF (a * b), mem_omega_iff_exists_natZF.mpr ⟨a * b, rfl⟩, hpEq, ?_⟩,
      fun ⟨hpdom, x, hx, y, hy, z, hz, hpEq, f, _, hf0, hfy, hstep, huniq⟩ ↦ ⟨hpdom, ?_⟩⟩
    · let g : Fin (b + 1) → ZFSet.{u} := fun i ↦ ZFSet.pair (natZF i.1) (natZF (a * i.1))
      refine ⟨⟨ZFSet.range g, hrud.range_fin_mem fun i ↦
          hrud.pair_mem (hrud.natCast_toZFSet_mem _) (hrud.natCast_toZFSet_mem _)⟩,
        fun _ hq ↦ let ⟨i, hi⟩ := ZFSet.mem_range.mp hq; hi ▸ ZFSet.pair_mem_prod.mpr
          ⟨mem_omega_iff_exists_natZF.mpr ⟨_, rfl⟩, mem_omega_iff_exists_natZF.mpr ⟨_, rfl⟩⟩,
        ZFSet.mem_range.mpr ⟨0, by simp [g]⟩,
        ZFSet.mem_range.mpr ⟨Fin.last b, by simp [g, Fin.last]⟩, ?_, ?_⟩
      · intro k hk w _ w' hw' hkw hadd
        obtain ⟨i, hi⟩ := ZFSet.mem_range.mp hkw; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hi
        obtain ⟨m, rfl⟩ := mem_omega_iff_exists_natZF.mp hw'
        rw [← natZF_succ i.1, ← pair_mem_natAddSet_iff.mp hadd, ← Nat.mul_succ]
        exact ZFSet.mem_range.mpr ⟨⟨i.1 + 1, Nat.succ_lt_succ (mem_natZF_iff.mp hk)⟩, rfl⟩
      · intro k _ w₁ _ w₂ _ h₁ h₂
        obtain ⟨i₁, hi₁⟩ := ZFSet.mem_range.mp h₁; obtain ⟨i₂, hi₂⟩ := ZFSet.mem_range.mp h₂
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hi₁
        obtain ⟨hk, rfl⟩ := ZFSet.pair_injective hi₂; rw [natZF_injective hk]
    · subst hpEq
      obtain ⟨a, rfl⟩ := mem_omega_iff_exists_natZF.mp hx
      obtain ⟨b, rfl⟩ := mem_omega_iff_exists_natZF.mp hy
      obtain ⟨c, rfl⟩ := mem_omega_iff_exists_natZF.mp hz
      have hind : ∀ m ≤ b, ZFSet.pair (natZF m) (natZF (a * m)) ∈ f.1 := fun m ↦ by
        induction m with
        | zero => intro _; rw [natZF_zero, Nat.mul_zero, natZF_zero]; exact hf0
        | succ m ih =>
          intro hmb
          have hs := hstep (natZF m) (mem_natZF_iff.mpr (Nat.lt_of_succ_le hmb)) (natZF (a * m))
            (mem_omega_iff_exists_natZF.mpr ⟨a * m, rfl⟩) (natZF (a * m + a))
            (mem_omega_iff_exists_natZF.mpr ⟨a * m + a, rfl⟩) (ih (Nat.le_of_succ_le hmb))
            (pair_mem_natAddSet_iff.mpr rfl)
          simpa only [← natZF_succ, Nat.mul_succ] using hs
      have hcEq := huniq (natZF b) (mem_omega_iff_exists_natZF.mpr ⟨b, rfl⟩) (natZF (a * b))
        (mem_omega_iff_exists_natZF.mpr ⟨a * b, rfl⟩) (natZF c)
        (mem_omega_iff_exists_natZF.mpr ⟨c, rfl⟩) (hind b le_rfl) hfy
      exact ⟨a, b, congrArg (ZFSet.pair _) hcEq.symm⟩
  rw [hEq]; refine sep_mem_isDef hM hdom ?_
  have hf0 := ((dtConst hrud.empty_mem).pair hM (dtConst (k := 5) hrud.empty_mem)).mem (dtVar 0)
  have hstep : ZFClass.IsDef M 5 (fun ys ↦ ∀ k ∈ (ys 2).1, ∀ w ∈ ω, ∀ w' ∈ ω,
      ZFSet.pair k w ∈ (ys 0).1 → ZFSet.pair (ZFSet.pair w (ys 3).1) w' ∈ natAddSet →
      ZFSet.pair (insert k k) w' ∈ (ys 0).1) :=
    (dtVar 2).ball htr (P := fun ys k ↦ ∀ w ∈ ω, ∀ w' ∈ ω,
        ZFSet.pair k w ∈ (ys 0).1 → ZFSet.pair (ZFSet.pair w (ys 3).1) w' ∈ natAddSet →
        ZFSet.pair (insert k k) w' ∈ (ys 0).1) <|
      (dtConst hωM).ball htr (P := fun zs w ↦ ∀ w' ∈ ω,
          ZFSet.pair (zs 0).1 w ∈ (zs 1).1 →
          ZFSet.pair (ZFSet.pair w (zs 4).1) w' ∈ natAddSet →
          ZFSet.pair (insert (zs 0).1 (zs 0).1) w' ∈ (zs 1).1) <|
        (dtConst hωM).ball htr (P := fun ws w' ↦
            ZFSet.pair (ws 1).1 (ws 0).1 ∈ (ws 2).1 →
            ZFSet.pair (ZFSet.pair (ws 0).1 (ws 5).1) w' ∈ natAddSet →
            ZFSet.pair (insert (ws 1).1 (ws 1).1) w' ∈ (ws 2).1) <|
          (((dtVar 2).pair hM (dtVar 1)).mem (dtVar 3)).imp <|
            ((((dtVar 1).pair hM (dtVar 6)).pair hM (dtVar 0)).mem (dtConst haddM)).imp <|
              (((dtVar 2).succ hM).pair hM (dtVar 0)).mem (dtVar 3)
  have huniq : ZFClass.IsDef M 5 (fun ys ↦ ∀ k ∈ ω, ∀ w₁ ∈ ω, ∀ w₂ ∈ ω,
      ZFSet.pair k w₁ ∈ (ys 0).1 → ZFSet.pair k w₂ ∈ (ys 0).1 → w₁ = w₂) :=
    (dtConst hωM).ball htr (P := fun ys k ↦ ∀ w₁ ∈ ω, ∀ w₂ ∈ ω,
        ZFSet.pair k w₁ ∈ (ys 0).1 → ZFSet.pair k w₂ ∈ (ys 0).1 → w₁ = w₂) <|
      (dtConst hωM).ball htr (P := fun zs w₁ ↦ ∀ w₂ ∈ ω,
          ZFSet.pair (zs 0).1 w₁ ∈ (zs 1).1 → ZFSet.pair (zs 0).1 w₂ ∈ (zs 1).1 → w₁ = w₂) <|
        (dtConst hωM).ball htr (P := fun ws w₂ ↦
            ZFSet.pair (ws 1).1 (ws 0).1 ∈ (ws 2).1 →
            ZFSet.pair (ws 1).1 w₂ ∈ (ws 2).1 → (ws 0).1 = w₂) <|
          (((dtVar 2).pair hM (dtVar 1)).mem (dtVar 3)).imp <|
            (((dtVar 2).pair hM (dtVar 0)).mem (dtVar 3)).imp ((dtVar 1).eq (dtVar 0))
  have hbody : ZFClass.IsDef M 5 (fun ys ↦ (ys 0).1 ⊆ ω2 ∧
      ZFSet.pair ∅ ∅ ∈ (ys 0).1 ∧ ZFSet.pair (ys 2).1 (ys 1).1 ∈ (ys 0).1 ∧
      (∀ k ∈ (ys 2).1, ∀ w ∈ ω, ∀ w' ∈ ω, ZFSet.pair k w ∈ (ys 0).1 →
        ZFSet.pair (ZFSet.pair w (ys 3).1) w' ∈ natAddSet →
        ZFSet.pair (insert k k) w' ∈ (ys 0).1) ∧
      ∀ k ∈ ω, ∀ w₁ ∈ ω, ∀ w₂ ∈ ω,
        ZFSet.pair k w₁ ∈ (ys 0).1 → ZFSet.pair k w₂ ∈ (ys 0).1 → w₁ = w₂) :=
    ((dtVar 0).sub hM (dtConst hω2M)).and
      (hf0.and ((((dtVar 2).pair hM (dtVar 1)).mem (dtVar 0)).and (hstep.and huniq)))
  exact (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hωM).bex htr <|
    ((dtVar 3).eq (((dtVar 2).pair hM (dtVar 1)).pair hM (dtVar 0))).and
      ((ZFClass.IsDef.ex hbody).congr fun _ ↦ Iff.rfl)

/-! #### Strict Rational Order and Canonical Sum on `fracCodeSet` -/

private lemma diffFrac_lt_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (((a₁ : ℚ) - (b₁ : ℚ)) / c₁) < (((a₂ : ℚ) - (b₂ : ℚ)) / c₂) ↔
      a₁ * c₂ + b₂ * c₁ < a₂ * c₁ + b₁ * c₂ := by
  have hc₁p : (0 : ℚ) < c₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc₁)
  have hc₂p : (0 : ℚ) < c₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc₂)
  rw [div_lt_div_iff₀ hc₁p hc₂p]
  have hq : ((a₁ : ℚ) - b₁) * c₂ < ((a₂ : ℚ) - b₂) * c₁ ↔
      (a₁ * c₂ + b₂ * c₁ : ℚ) < a₂ * c₁ + b₁ * c₂ := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hq]; exact_mod_cast Iff.rfl

/-- Strict rational inequality relation on `fracCodeSet`. -/
noncomputable def fracLtSet : ZFSet.{u} :=
  (fracCodeSet.prod fracCodeSet).sep fun p ↦
    ∃ u ∈ fracCodeSet, ∃ v ∈ fracCodeSet, p = ZFSet.pair u v ∧ decodeFrac u < decodeFrac v

theorem fracLtSet_def : fracLtSet.{u} = (fracCodeSet.prod fracCodeSet).sep fun p ↦
    ∃ u ∈ fracCodeSet, ∃ v ∈ fracCodeSet,
      p = ZFSet.pair u v ∧ decodeFrac u < decodeFrac v := by rfl

lemma pair_mem_fracLtSet_iff {u v : ZFSet.{u}} :
    ZFSet.pair u v ∈ fracLtSet.{u} ↔
      u ∈ fracCodeSet ∧ v ∈ fracCodeSet ∧ decodeFrac u < decodeFrac v := by
  rw [fracLtSet_def, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  refine ⟨fun ⟨⟨hu, hv⟩, _, _, _, _, hp, hlt⟩ ↦ ?_,
    fun ⟨hu, hv, hlt⟩ ↦ ⟨⟨hu, hv⟩, u, hu, v, hv, rfl, hlt⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp; exact ⟨hu, hv, hlt⟩

/-- Set of nonzero von Neumann natural numbers `ZFSet.omega \ {∅}`. -/
noncomputable def omegaPos : ZFSet.{u} := ZFSet.omega \ {∅}

lemma omegaPos_mem {M : ZFClass.{u}} (hrud : M.IsRudimentaryClosed) :
    omegaPos.{u} ∈ M :=
  hrud.sdiff_mem hrud.omega_mem (hrud.singleton_mem hrud.empty_mem)

lemma fracLtSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : fracLtSet.{u} ∈ M := by
  let htr := hM.isTransitiveClass
  have hωM := hM.isRudimentaryClosed.omega_mem; have hposM := omegaPos_mem hM.isRudimentaryClosed
  have hfcM := fracCodeSet_mem hM.isRudimentaryClosed
  let P : ZFSet.{u} → Prop := fun p ↦
    ∃ a₁ ∈ ZFSet.omega, ∃ b₁ ∈ ZFSet.omega, ∃ c₁ ∈ omegaPos,
    ∃ a₂ ∈ ZFSet.omega, ∃ b₂ ∈ ZFSet.omega, ∃ c₂ ∈ omegaPos,
      p = ZFSet.pair (ZFSet.pair (ZFSet.pair a₁ b₁) c₁) (ZFSet.pair (ZFSet.pair a₂ b₂) c₂) ∧
      ∃ m₁ ∈ ZFSet.omega, ∃ m₂ ∈ ZFSet.omega, ∃ m₃ ∈ ZFSet.omega,
      ∃ m₄ ∈ ZFSet.omega, ∃ l ∈ ZFSet.omega, ∃ r ∈ ZFSet.omega,
        ZFSet.pair (ZFSet.pair a₁ c₂) m₁ ∈ natMulSet ∧
        ZFSet.pair (ZFSet.pair b₂ c₁) m₂ ∈ natMulSet ∧
        ZFSet.pair (ZFSet.pair a₂ c₁) m₃ ∈ natMulSet ∧
        ZFSet.pair (ZFSet.pair b₁ c₂) m₄ ∈ natMulSet ∧
        ZFSet.pair (ZFSet.pair m₁ m₂) l ∈ natAddSet ∧
        ZFSet.pair (ZFSet.pair m₃ m₄) r ∈ natAddSet ∧ l ∈ r
  have hEq : fracLtSet.{u} = (fracCodeSet.prod fracCodeSet).sep P := by
    ext p; simp only [fracLtSet_def, ZFSet.mem_sep]
    refine ⟨fun ⟨hpdom, u, hu, v, hv, hpEq, hlt⟩ ↦ ⟨hpdom, ?_⟩,
      fun ⟨hpdom, xa₁, hxa₁, xb₁, hxb₁, xc₁, hxc₁, xa₂, hxa₂, xb₂, hxb₂, xc₂, hxc₂,
        hpEq, xm₁, hxm₁, xm₂, hxm₂, xm₃, hxm₃, xm₄, hxm₄, xl, hxl, xr, hxr,
        hm₁, hm₂, hm₃, hm₄, hl, hr, hlt⟩ ↦ ⟨hpdom, ?_⟩⟩
    · obtain ⟨a₁, b₁, c₁, hc₁, rfl⟩ := mem_fracCodeSet_iff.mp hu
      obtain ⟨a₂, b₂, c₂, hc₂, rfl⟩ := mem_fracCodeSet_iff.mp hv
      rw [decodeFrac_mk a₁ b₁ hc₁, decodeFrac_mk a₂ b₂ hc₂, diffFrac_lt_iff hc₁ hc₂] at hlt
      have hω : ∀ n : ℕ, natZF.{u} n ∈ ZFSet.omega :=
        fun n ↦ mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩
      refine ⟨natZF a₁, hω _, natZF b₁, hω _, natZF c₁, mem_omega_sdiff_zero_iff.mpr ⟨_, hc₁, rfl⟩,
        natZF a₂, hω _, natZF b₂, hω _, natZF c₂, mem_omega_sdiff_zero_iff.mpr ⟨_, hc₂, rfl⟩,
        hpEq, natZF (a₁ * c₂), hω _, natZF (b₂ * c₁), hω _, natZF (a₂ * c₁), hω _,
        natZF (b₁ * c₂), hω _, natZF (a₁ * c₂ + b₂ * c₁), hω _,
        natZF (a₂ * c₁ + b₁ * c₂), hω _,
        pair_mem_natMulSet_iff.mpr rfl, pair_mem_natMulSet_iff.mpr rfl,
        pair_mem_natMulSet_iff.mpr rfl, pair_mem_natMulSet_iff.mpr rfl,
        pair_mem_natAddSet_iff.mpr rfl, pair_mem_natAddSet_iff.mpr rfl, mem_natZF_iff.mpr hlt⟩
    · obtain ⟨a₁, rfl⟩ := mem_omega_iff_exists_natZF.mp hxa₁
      obtain ⟨b₁, rfl⟩ := mem_omega_iff_exists_natZF.mp hxb₁
      obtain ⟨c₁, hc₁, rfl⟩ := mem_omega_sdiff_zero_iff.mp hxc₁
      obtain ⟨a₂, rfl⟩ := mem_omega_iff_exists_natZF.mp hxa₂
      obtain ⟨b₂, rfl⟩ := mem_omega_iff_exists_natZF.mp hxb₂
      obtain ⟨c₂, hc₂, rfl⟩ := mem_omega_sdiff_zero_iff.mp hxc₂
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxm₁
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxm₂
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxm₃
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxm₄
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxl
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxr
      obtain rfl := pair_mem_natMulSet_iff.mp hm₁; obtain rfl := pair_mem_natMulSet_iff.mp hm₂
      obtain rfl := pair_mem_natMulSet_iff.mp hm₃; obtain rfl := pair_mem_natMulSet_iff.mp hm₄
      obtain rfl := pair_mem_natAddSet_iff.mp hl; obtain rfl := pair_mem_natAddSet_iff.mp hr
      refine ⟨_, mem_fracCodeSet_iff.mpr ⟨a₁, b₁, c₁, hc₁, rfl⟩,
        _, mem_fracCodeSet_iff.mpr ⟨a₂, b₂, c₂, hc₂, rfl⟩, hpEq, ?_⟩
      rw [decodeFrac_mk a₁ b₁ hc₁, decodeFrac_mk a₂ b₂ hc₂, diffFrac_lt_iff hc₁ hc₂]
      exact mem_natZF_iff.mp hlt
  rw [hEq]; refine sep_mem_isDef hM (hM.isRudimentaryClosed.prod_mem hfcM hfcM) ?_
  have haddM := natAddSet_mem hM; have hmulM := natMulSet_mem hM
  refine (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hposM).bex htr <|
    (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hposM).bex htr ?_
  refine ((dtVar 6).eq ((((dtVar 5).pair hM (dtVar 4)).pair hM (dtVar 3)).pair hM
    (((dtVar 2).pair hM (dtVar 1)).pair hM (dtVar 0)))).and <|
    (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hωM).bex htr <|
    (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hωM).bex htr ?_
  exact ((((dtVar 11).pair hM (dtVar 6)).pair hM (dtVar 5)).mem (dtConst hmulM)).and <|
    ((((dtVar 7).pair hM (dtVar 9)).pair hM (dtVar 4)).mem (dtConst hmulM)).and <|
    ((((dtVar 8).pair hM (dtVar 9)).pair hM (dtVar 3)).mem (dtConst hmulM)).and <|
    ((((dtVar 10).pair hM (dtVar 6)).pair hM (dtVar 2)).mem (dtConst hmulM)).and <|
    ((((dtVar 5).pair hM (dtVar 4)).pair hM (dtVar 1)).mem (dtConst haddM)).and <|
    ((((dtVar 3).pair hM (dtVar 2)).pair hM (dtVar 0)).mem (dtConst haddM)).and
      ((dtVar 1).mem (dtVar 0))

private noncomputable def fracSumSet : ZFSet.{u} :=
  ((fracCodeSet.prod fracCodeSet).prod fracCodeSet).sep fun p ↦
    ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      p = ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair (natZF a₁) (natZF b₁)) (natZF c₁))
        (ZFSet.pair (ZFSet.pair (natZF a₂) (natZF b₂)) (natZF c₂)))
        (ZFSet.pair (ZFSet.pair (natZF (a₁ * c₂ + a₂ * c₁)) (natZF (b₁ * c₂ + b₂ * c₁)))
          (natZF (c₁ * c₂)))

private lemma decodeFrac_eq_of_mem_fracSumSet {u v w : ZFSet.{u}}
    (h : ZFSet.pair (ZFSet.pair u v) w ∈ fracSumSet.{u}) :
    u ∈ fracCodeSet ∧ v ∈ fracCodeSet ∧ w ∈ fracCodeSet ∧
      decodeFrac u + decodeFrac v = decodeFrac w := by
  rw [fracSumSet, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_mem_prod] at h
  obtain ⟨⟨⟨huF, hvF⟩, hwF⟩, a₁, b₁, c₁, a₂, b₂, c₂, hc₁, hc₂, hp⟩ := h
  obtain ⟨huv, rfl⟩ := ZFSet.pair_injective hp; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective huv
  refine ⟨huF, hvF, hwF, ?_⟩
  rw [decodeFrac_mk a₁ b₁ hc₁, decodeFrac_mk a₂ b₂ hc₂,
    decodeFrac_mk (a₁ * c₂ + a₂ * c₁) (b₁ * c₂ + b₂ * c₁) (mul_ne_zero hc₁ hc₂)]
  have hc₁q : (c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁
  have hc₂q : (c₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂
  push_cast; field_simp; ring

private lemma exists_mem_fracSumSet {u v : ZFSet.{u}} (hu : u ∈ fracCodeSet)
    (hv : v ∈ fracCodeSet) :
    ∃ w ∈ fracCodeSet, ZFSet.pair (ZFSet.pair u v) w ∈ fracSumSet ∧
      decodeFrac u + decodeFrac v = decodeFrac w := by
  obtain ⟨a₁, b₁, c₁, hc₁, rfl⟩ := mem_fracCodeSet_iff.mp hu
  obtain ⟨a₂, b₂, c₂, hc₂, rfl⟩ := mem_fracCodeSet_iff.mp hv
  let w := ZFSet.pair (ZFSet.pair (natZF (a₁ * c₂ + a₂ * c₁)) (natZF (b₁ * c₂ + b₂ * c₁)))
    (natZF (c₁ * c₂))
  have hw : w ∈ fracCodeSet := mem_fracCodeSet_iff.mpr ⟨_, _, _, mul_ne_zero hc₁ hc₂, rfl⟩
  have hm : ZFSet.pair (ZFSet.pair _ _) w ∈ fracSumSet := ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hu, hv⟩, hw⟩,
      a₁, b₁, c₁, a₂, b₂, c₂, hc₁, hc₂, rfl⟩
  exact ⟨w, hw, hm, (decodeFrac_eq_of_mem_fracSumSet hm).2.2.2⟩

private lemma fracSumSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : fracSumSet.{u} ∈ M := by
  let htr := hM.isTransitiveClass
  have hωM := hM.isRudimentaryClosed.omega_mem; have hposM := omegaPos_mem hM.isRudimentaryClosed
  have hfcM := fracCodeSet_mem hM.isRudimentaryClosed
  let P : ZFSet.{u} → Prop := fun p ↦
    ∃ a₁ ∈ ZFSet.omega, ∃ b₁ ∈ ZFSet.omega, ∃ c₁ ∈ omegaPos,
    ∃ a₂ ∈ ZFSet.omega, ∃ b₂ ∈ ZFSet.omega, ∃ c₂ ∈ omegaPos,
      ∃ a₃ ∈ ZFSet.omega, ∃ b₃ ∈ ZFSet.omega, ∃ c₃ ∈ omegaPos,
      p = ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair a₁ b₁) c₁)
        (ZFSet.pair (ZFSet.pair a₂ b₂) c₂)) (ZFSet.pair (ZFSet.pair a₃ b₃) c₃) ∧
      ZFSet.pair (ZFSet.pair c₁ c₂) c₃ ∈ natMulSet ∧
      ∃ m₁ ∈ ZFSet.omega, ∃ m₂ ∈ ZFSet.omega, ∃ m₃ ∈ ZFSet.omega, ∃ m₄ ∈ ZFSet.omega,
        ZFSet.pair (ZFSet.pair a₁ c₂) m₁ ∈ natMulSet ∧
        ZFSet.pair (ZFSet.pair a₂ c₁) m₂ ∈ natMulSet ∧
        ZFSet.pair (ZFSet.pair m₁ m₂) a₃ ∈ natAddSet ∧
        ZFSet.pair (ZFSet.pair b₁ c₂) m₃ ∈ natMulSet ∧
        ZFSet.pair (ZFSet.pair b₂ c₁) m₄ ∈ natMulSet ∧
        ZFSet.pair (ZFSet.pair m₃ m₄) b₃ ∈ natAddSet
  have hEq : fracSumSet.{u} = ((fracCodeSet.prod fracCodeSet).prod fracCodeSet).sep P := by
    ext p; simp only [fracSumSet, ZFSet.mem_sep]
    refine ⟨fun ⟨hpdom, a₁, b₁, c₁, a₂, b₂, c₂, hc₁, hc₂, hpEq⟩ ↦ ⟨hpdom, ?_⟩,
      fun ⟨hpdom, xa₁, hxa₁, xb₁, hxb₁, xc₁, hxc₁, xa₂, hxa₂, xb₂, hxb₂, xc₂, hxc₂,
        xa₃, hxa₃, xb₃, hxb₃, xc₃, hxc₃, hpEq, hmc,
        xm₁, hxm₁, xm₂, hxm₂, xm₃, hxm₃, xm₄, hxm₄, hm₁, hm₂, ha, hm₃, hm₄, hb⟩ ↦ ⟨hpdom, ?_⟩⟩
    · have hω : ∀ n : ℕ, natZF.{u} n ∈ ZFSet.omega :=
        fun n ↦ mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩
      refine ⟨natZF a₁, hω _, natZF b₁, hω _, natZF c₁, mem_omega_sdiff_zero_iff.mpr ⟨_, hc₁, rfl⟩,
        natZF a₂, hω _, natZF b₂, hω _, natZF c₂, mem_omega_sdiff_zero_iff.mpr ⟨_, hc₂, rfl⟩,
        natZF (a₁ * c₂ + a₂ * c₁), hω _, natZF (b₁ * c₂ + b₂ * c₁), hω _,
        natZF (c₁ * c₂), mem_omega_sdiff_zero_iff.mpr ⟨_, mul_ne_zero hc₁ hc₂, rfl⟩,
        hpEq, pair_mem_natMulSet_iff.mpr rfl,
        natZF (a₁ * c₂), hω _, natZF (a₂ * c₁), hω _,
        natZF (b₁ * c₂), hω _, natZF (b₂ * c₁), hω _,
        pair_mem_natMulSet_iff.mpr rfl, pair_mem_natMulSet_iff.mpr rfl,
        pair_mem_natAddSet_iff.mpr rfl,
        pair_mem_natMulSet_iff.mpr rfl, pair_mem_natMulSet_iff.mpr rfl,
        pair_mem_natAddSet_iff.mpr rfl⟩
    · obtain ⟨a₁, rfl⟩ := mem_omega_iff_exists_natZF.mp hxa₁
      obtain ⟨b₁, rfl⟩ := mem_omega_iff_exists_natZF.mp hxb₁
      obtain ⟨c₁, hc₁, rfl⟩ := mem_omega_sdiff_zero_iff.mp hxc₁
      obtain ⟨a₂, rfl⟩ := mem_omega_iff_exists_natZF.mp hxa₂
      obtain ⟨b₂, rfl⟩ := mem_omega_iff_exists_natZF.mp hxb₂
      obtain ⟨c₂, hc₂, rfl⟩ := mem_omega_sdiff_zero_iff.mp hxc₂
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxa₃
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxb₃
      obtain ⟨_, _, rfl⟩ := mem_omega_sdiff_zero_iff.mp hxc₃
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxm₁
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxm₂
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxm₃
      obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxm₄
      obtain rfl := pair_mem_natMulSet_iff.mp hmc
      obtain rfl := pair_mem_natMulSet_iff.mp hm₁; obtain rfl := pair_mem_natMulSet_iff.mp hm₂
      obtain rfl := pair_mem_natMulSet_iff.mp hm₃; obtain rfl := pair_mem_natMulSet_iff.mp hm₄
      obtain rfl := pair_mem_natAddSet_iff.mp ha; obtain rfl := pair_mem_natAddSet_iff.mp hb
      exact ⟨a₁, b₁, c₁, a₂, b₂, c₂, hc₁, hc₂, hpEq⟩
  rw [hEq]; refine sep_mem_isDef hM
    (hM.isRudimentaryClosed.prod_mem (hM.isRudimentaryClosed.prod_mem hfcM hfcM) hfcM) ?_
  have haddM := natAddSet_mem hM; have hmulM := natMulSet_mem hM
  refine (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hposM).bex htr <|
    (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hposM).bex htr <|
    (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hposM).bex htr ?_
  let uT := ((dtVar (k := 10) 8).pair hM (dtVar 7)).pair hM (dtVar 6)
  let vT := ((dtVar (k := 10) 5).pair hM (dtVar 4)).pair hM (dtVar 3)
  let wT := ((dtVar (k := 10) 2).pair hM (dtVar 1)).pair hM (dtVar 0)
  refine ((dtVar 9).eq ((uT.pair hM vT).pair hM wT)).and <|
    (((dtVar 6).pair hM (dtVar 3)).pair hM (dtVar 0) |>.mem (dtConst hmulM)).and <|
    (dtConst hωM).bex htr <| (dtConst hωM).bex htr <|
    (dtConst hωM).bex htr <| (dtConst hωM).bex htr ?_
  exact ((((dtVar 12).pair hM (dtVar 7)).pair hM (dtVar 3)).mem (dtConst hmulM)).and <|
    ((((dtVar 9).pair hM (dtVar 10)).pair hM (dtVar 2)).mem (dtConst hmulM)).and <|
    ((((dtVar 3).pair hM (dtVar 2)).pair hM (dtVar 6)).mem (dtConst haddM)).and <|
    ((((dtVar 11).pair hM (dtVar 7)).pair hM (dtVar 1)).mem (dtConst hmulM)).and <|
    ((((dtVar 8).pair hM (dtVar 10)).pair hM (dtVar 0)).mem (dtConst hmulM)).and <|
    ((((dtVar 1).pair hM (dtVar 0)).pair hM (dtVar 5)).mem (dtConst haddM))

/-! #### Dedekind Cuts `realsZF M`, Closure Properties, and `shelahSoiferEdgesZF M` -/

/-- Set-theoretic Dedekind cut predicate on `fracCodeSet`: nonempty, proper, downward closed,
and without greatest element under strict rational inequality. -/
def IsZFDedekindCut (L : ZFSet.{u}) : Prop :=
  L ⊆ fracCodeSet ∧ (∃ u ∈ fracCodeSet, u ∈ L) ∧ (∃ v ∈ fracCodeSet, v ∉ L) ∧
    (∀ u ∈ fracCodeSet, ∀ v ∈ L, ZFSet.pair u v ∈ fracLtSet → u ∈ L) ∧
    (∀ u ∈ L, ∃ v ∈ fracCodeSet, ZFSet.pair u v ∈ fracLtSet ∧ v ∈ L)

theorem isZFDedekindCut_def (L : ZFSet.{u}) : IsZFDedekindCut L =
    (L ⊆ fracCodeSet ∧ (∃ u ∈ fracCodeSet, u ∈ L) ∧ (∃ v ∈ fracCodeSet, v ∉ L) ∧
      (∀ u ∈ fracCodeSet, ∀ v ∈ L, ZFSet.pair u v ∈ fracLtSet → u ∈ L) ∧
      (∀ u ∈ L, ∃ v ∈ fracCodeSet, ZFSet.pair u v ∈ fracLtSet ∧ v ∈ L)) := by rfl

@[grind =] theorem isZFDedekindCut_iff {L : ZFSet.{u}} : IsZFDedekindCut L ↔
    L ⊆ fracCodeSet ∧ (∃ u ∈ fracCodeSet, u ∈ L) ∧ (∃ v ∈ fracCodeSet, v ∉ L) ∧
      (∀ u ∈ fracCodeSet, ∀ v ∈ L, ZFSet.pair u v ∈ fracLtSet → u ∈ L) ∧
      (∀ u ∈ L, ∃ v ∈ fracCodeSet, ZFSet.pair u v ∈ fracLtSet ∧ v ∈ L) := by rfl

/-- Canonical Dedekind cut `ZFSet.{u}` of all difference-fraction codes strictly below `x : ℝ`. -/
noncomputable def realToZFSet (x : ℝ) : ZFSet.{u} :=
  fracCodeSet.sep fun u ↦ (decodeFrac u : ℝ) < x

theorem realToZFSet_def (x : ℝ) :
    realToZFSet.{u} x = fracCodeSet.sep fun u ↦ (decodeFrac u : ℝ) < x := by rfl

@[simp] theorem mem_realToZFSet_iff {x : ℝ} {u : ZFSet.{u}} :
    u ∈ realToZFSet.{u} x ↔ u ∈ fracCodeSet ∧ (decodeFrac u : ℝ) < x := ZFSet.mem_sep

theorem isZFDedekindCut_realToZFSet (x : ℝ) : IsZFDedekindCut (realToZFSet.{u} x) := by
  refine ⟨fun _ h ↦ (ZFSet.mem_sep.mp h).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨encodeRat q, encodeRat_mem_fracCodeSet q, mem_realToZFSet_iff.mpr
      ⟨encodeRat_mem_fracCodeSet q, by simpa [decodeFrac_encodeRat] using hq⟩⟩
  · obtain ⟨q, hq⟩ := exists_rat_gt x
    refine ⟨encodeRat q, encodeRat_mem_fracCodeSet q, fun h ↦ ?_⟩
    have hlt := (mem_realToZFSet_iff.mp h).2; rw [decodeFrac_encodeRat] at hlt
    exact not_lt_of_gt hq hlt
  · intro u hu v hv huv
    exact mem_realToZFSet_iff.mpr ⟨hu, (Rat.cast_lt.mpr (pair_mem_fracLtSet_iff.mp huv).2.2).trans
      (mem_realToZFSet_iff.mp hv).2⟩
  · intro u hu
    obtain ⟨huF, hux⟩ := mem_realToZFSet_iff.mp hu; obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hux
    refine ⟨encodeRat q, encodeRat_mem_fracCodeSet q,
      pair_mem_fracLtSet_iff.mpr ⟨huF, encodeRat_mem_fracCodeSet q, ?_⟩,
      mem_realToZFSet_iff.mpr ⟨encodeRat_mem_fracCodeSet q,
        by simpa [decodeFrac_encodeRat] using hq2⟩⟩
    rw [decodeFrac_encodeRat]; exact (Rat.cast_lt (K := ℝ)).mp hq1

theorem realToZFSet_injective : Function.Injective realToZFSet.{u} := by
  intro x y hxy; by_contra hne
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn hlt
    have hm : encodeRat.{u} q ∈ realToZFSet.{u} y := mem_realToZFSet_iff.mpr
      ⟨encodeRat_mem_fracCodeSet q, by simpa [decodeFrac_encodeRat] using hqy⟩
    rw [← hxy, mem_realToZFSet_iff, decodeFrac_encodeRat] at hm; exact not_lt_of_gt hqx hm.2
  · exact hne rfl
  · obtain ⟨q, hqy, hqx⟩ := exists_rat_btwn hgt
    have hm : encodeRat.{u} q ∈ realToZFSet.{u} x := mem_realToZFSet_iff.mpr
      ⟨encodeRat_mem_fracCodeSet q, by simpa [decodeFrac_encodeRat] using hqx⟩
    rw [hxy, mem_realToZFSet_iff, decodeFrac_encodeRat] at hm; exact not_lt_of_gt hqy hm.2

private lemma exists_real_eq_of_isZFDedekindCut {L : ZFSet.{u}} (hL : IsZFDedekindCut L) :
    ∃ x : ℝ, L = realToZFSet x := by
  obtain ⟨hsub, ⟨u₀, _, hu₀L⟩, ⟨v₀, hv₀F, hv₀L⟩, hdown, hopen⟩ := hL
  let S : Set ℝ := {r : ℝ | ∃ u ∈ L, r = decodeFrac u}
  have hne : S.Nonempty := ⟨decodeFrac u₀, u₀, hu₀L, rfl⟩
  have hbdd : BddAbove S := ⟨decodeFrac v₀, by
    rintro _ ⟨u, huL, rfl⟩; by_contra! hlt
    exact hv₀L (hdown v₀ hv₀F u huL
      (pair_mem_fracLtSet_iff.mpr ⟨hv₀F, hsub huL, (Rat.cast_lt (K := ℝ)).mp hlt⟩))⟩
  refine ⟨sSup S, ZFSet.ext fun u ↦ ?_⟩
  rw [mem_realToZFSet_iff]
  refine ⟨fun huL ↦ ⟨hsub huL, ?_⟩, fun ⟨huF, hlt⟩ ↦ ?_⟩
  · obtain ⟨w, _, huw, hwL⟩ := hopen u huL
    exact (Rat.cast_lt.mpr (pair_mem_fracLtSet_iff.mp huw).2.2).trans_le
      (le_csSup hbdd ⟨w, hwL, rfl⟩)
  · obtain ⟨_, ⟨w, hwL, rfl⟩, huw⟩ := (lt_csSup_iff hbdd hne).mp hlt
    exact hdown u huF w hwL
      (pair_mem_fracLtSet_iff.mpr ⟨huF, hsub hwL, (Rat.cast_lt (K := ℝ)).mp huw⟩)

/-- Relativized set of Dedekind reals inside a `ZFClass` model `M`. -/
noncomputable def realsZF (M : ZFClass.{u}) : ZFSet.{u} :=
  (fracCodeSet.powerset.sep (· ∈ M)).sep IsZFDedekindCut

theorem realsZF_def (M : ZFClass.{u}) :
    realsZF M = (fracCodeSet.powerset.sep (· ∈ M)).sep IsZFDedekindCut := by rfl

@[simp, grind =] theorem mem_realsZF_iff {M : ZFClass.{u}} {L : ZFSet.{u}} :
    L ∈ realsZF M ↔ L ∈ M ∧ IsZFDedekindCut L := by
  rw [realsZF_def, ZFSet.mem_sep, ZFSet.mem_sep, ZFSet.mem_powerset]
  exact ⟨fun ⟨⟨_, hM⟩, hcut⟩ ↦ ⟨hM, hcut⟩, fun ⟨hM, hcut⟩ ↦ ⟨⟨hcut.1, hM⟩, hcut⟩⟩

theorem mem_realsZF_iff_exists_real {M : ZFClass.{u}} {L : ZFSet.{u}} :
    L ∈ realsZF M ↔ L ∈ M ∧ ∃ x : ℝ, L = realToZFSet x :=
  mem_realsZF_iff.trans <| and_congr_right fun _ ↦
    ⟨exists_real_eq_of_isZFDedekindCut, fun ⟨x, hx⟩ ↦ hx ▸ isZFDedekindCut_realToZFSet x⟩

theorem realToZFSet_mem_realsZF_iff {M : ZFClass.{u}} {x : ℝ} :
    realToZFSet.{u} x ∈ realsZF M ↔ realToZFSet.{u} x ∈ M := by
  rw [mem_realsZF_iff]; exact and_iff_left (isZFDedekindCut_realToZFSet x)

theorem realsZF_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : realsZF M ∈ M := by
  let htr := hM.isTransitiveClass
  have hfcM : fracCodeSet.{u} ∈ M := fracCodeSet_mem hM.isRudimentaryClosed
  have hltM : fracLtSet.{u} ∈ M := fracLtSet_mem hM
  refine sep_mem_isDef hM (hM.satisfiesPowerset.powerset_sep_mem hfcM) ?_
  have hsub := (dtVar (k := 1) 0).sub hM (dtConst hfcM)
  have hne := (dtConst (k := 1) hfcM).bex htr (P := fun xs z ↦ z ∈ (xs 0).1)
    ((dtVar 0).mem (dtVar 1))
  have hprop := (dtConst (k := 1) hfcM).bex htr (P := fun xs z ↦ z ∉ (xs 0).1)
    ((dtVar 0).mem (dtVar 1)).not
  have hdown : ZFClass.IsDef M 1 (fun xs ↦
      ∀ u ∈ fracCodeSet, ∀ v ∈ (xs 0).1, ZFSet.pair u v ∈ fracLtSet → u ∈ (xs 0).1) :=
    (dtConst hfcM).ball htr <| (dtVar 1).ball htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hltM)).imp ((dtVar 1).mem (dtVar 2))
  have hopen : ZFClass.IsDef M 1 (fun xs ↦
      ∀ u ∈ (xs 0).1, ∃ v ∈ fracCodeSet, ZFSet.pair u v ∈ fracLtSet ∧ v ∈ (xs 0).1) :=
    (dtVar 0).ball htr <| (dtConst hfcM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).mem (dtConst hltM)).and ((dtVar 0).mem (dtVar 2))
  exact (hsub.and (hne.and (hprop.and (hdown.and hopen)))).congr fun _ ↦ isZFDedekindCut_iff

/-- Canonical equivalence between `↥(realsZF M)` and `{x : ℝ // realToZFSet x ∈ M}`. -/
noncomputable def realsZFEquiv (M : ZFClass.{u}) :
    ↥(realsZF M) ≃ {x : ℝ // realToZFSet.{u} x ∈ M} :=
  Equiv.ofBijective
    (fun L ↦
      let hex := (mem_realsZF_iff_exists_real.mp L.2).2
      ⟨Classical.choose hex, (Classical.choose_spec hex) ▸ (mem_realsZF_iff.mp L.2).1⟩)
    ⟨fun L₁ L₂ h ↦ Subtype.ext <|
        let h₁ := Classical.choose_spec (mem_realsZF_iff_exists_real.mp L₁.2).2
        let h₂ := Classical.choose_spec (mem_realsZF_iff_exists_real.mp L₂.2).2
        h₁.trans ((congrArg (fun z ↦ realToZFSet.{u} z.1) h).trans h₂.symm),
      fun ⟨x, hx⟩ ↦ ⟨⟨realToZFSet x, realToZFSet_mem_realsZF_iff.mpr hx⟩, Subtype.ext <|
        realToZFSet_injective
          (Classical.choose_spec (mem_realsZF_iff_exists_real.mp
            (realToZFSet_mem_realsZF_iff.mpr hx)).2).symm⟩⟩

@[simp] theorem realToZFSet_realsZFEquiv (M : ZFClass.{u}) (L : ↥(realsZF M)) :
    realToZFSet.{u} (realsZFEquiv M L).1 = L.1 :=
  (Classical.choose_spec (mem_realsZF_iff_exists_real.mp L.2).2).symm

@[simp] theorem realsZFEquiv_symm_apply (M : ZFClass.{u})
    (x : {x : ℝ // realToZFSet.{u} x ∈ M}) :
    ((realsZFEquiv M).symm x).1 = realToZFSet x.1 := by
  have h := realToZFSet_realsZFEquiv M ((realsZFEquiv M).symm x)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

theorem realToZFSet_ratCast_mem {M : ZFClass.{u}} (hM : M.IsZFModel) (q : ℚ) :
    realToZFSet.{u} (q : ℝ) ∈ M := by
  have hfcM : fracCodeSet.{u} ∈ M := fracCodeSet_mem hM.isRudimentaryClosed
  have hltM : fracLtSet.{u} ∈ M := fracLtSet_mem hM
  have huqM : encodeRat.{u} q ∈ M :=
    hM.isTransitiveClass.mem_of_mem hfcM (encodeRat_mem_fracCodeSet q)
  have hEq : realToZFSet.{u} (q : ℝ) =
      fracCodeSet.sep (fun u ↦ ZFSet.pair u (encodeRat.{u} q) ∈ fracLtSet) := by
    ext u; rw [mem_realToZFSet_iff, ZFSet.mem_sep]
    refine ⟨fun ⟨hu, hlt⟩ ↦ ⟨hu, pair_mem_fracLtSet_iff.mpr
      ⟨hu, encodeRat_mem_fracCodeSet q, ?_⟩⟩, fun ⟨hu, hm⟩ ↦ ⟨hu, ?_⟩⟩
    · rw [decodeFrac_encodeRat]; exact (Rat.cast_lt (K := ℝ)).mp hlt
    · have hlt := (pair_mem_fracLtSet_iff.mp hm).2.2
      rw [decodeFrac_encodeRat] at hlt; exact Rat.cast_lt.mpr hlt
  rw [hEq]; exact sep_mem_isDef hM hfcM (((dtVar 0).pair hM (dtConst huqM)).mem (dtConst hltM))

theorem realToZFSet_sqrt_two_mem {M : ZFClass.{u}} (hM : M.IsZFModel) :
    realToZFSet.{u} (Real.sqrt 2) ∈ M := by
  let htr := hM.isTransitiveClass
  have hωM := hM.isRudimentaryClosed.omega_mem; have hposM := omegaPos_mem hM.isRudimentaryClosed
  have hfcM := fracCodeSet_mem hM.isRudimentaryClosed
  let P : ZFSet.{u} → Prop := fun v ↦ ∃ av ∈ ZFSet.omega, ∃ bv ∈ ZFSet.omega, ∃ cv ∈ omegaPos,
    v = ZFSet.pair (ZFSet.pair av bv) cv ∧
    (av ∈ bv ∨ av = bv ∨ ∃ d ∈ ZFSet.omega, ZFSet.pair (ZFSet.pair bv d) av ∈ natAddSet ∧
      ∃ dd ∈ ZFSet.omega, ∃ cc ∈ ZFSet.omega, ∃ rhs ∈ ZFSet.omega,
      ZFSet.pair (ZFSet.pair d d) dd ∈ natMulSet ∧
      ZFSet.pair (ZFSet.pair cv cv) cc ∈ natMulSet ∧
      ZFSet.pair (ZFSet.pair cc cc) rhs ∈ natAddSet ∧ dd ∈ rhs)
  have hEq : realToZFSet.{u} (Real.sqrt 2) = fracCodeSet.sep P := by
    ext v; rw [mem_realToZFSet_iff, ZFSet.mem_sep]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨fun ⟨hv, hlt⟩ ↦ ⟨hv, ?_⟩,
      fun ⟨hv, xav, hxav, xbv, hxbv, xcv, hxcv, hvEq, hcond⟩ ↦ ⟨hv, ?_⟩⟩
    · obtain ⟨a, b, c, hc, rfl⟩ := mem_fracCodeSet_iff.mp hv
      rw [decodeFrac_mk a b hc] at hlt
      have hω : ∀ n : ℕ, natZF.{u} n ∈ ZFSet.omega :=
        fun n ↦ mem_omega_iff_exists_natZF.mpr ⟨n, rfl⟩
      refine ⟨natZF a, hω _, natZF b, hω _, natZF c, mem_omega_sdiff_zero_iff.mpr ⟨c, hc, rfl⟩,
        rfl, ?_⟩
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (mem_natZF_iff.mpr hab)
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨natZF (a - b), hω _, pair_mem_natAddSet_iff.mpr (by omega),
          natZF ((a - b) * (a - b)), hω _, natZF (c * c), hω _, natZF (c * c + c * c), hω _,
          pair_mem_natMulSet_iff.mpr rfl, pair_mem_natMulSet_iff.mpr rfl,
          pair_mem_natAddSet_iff.mpr rfl, mem_natZF_iff.mpr ?_⟩)
        have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
        have hltR : ((a - b : ℕ) : ℝ) < Real.sqrt 2 * (c : ℝ) := by
          have hsub : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := by
            have hz : ((a - b : ℕ) : ℤ) = (a : ℤ) - b := by omega
            exact_mod_cast hz
          rw [hsub]; exact (div_lt_iff₀ hcpos).mp (by push_cast at hlt; exact hlt)
        have hsq := (sq_lt_sq₀ (Nat.cast_nonneg (a - b)) (by positivity)).mpr hltR
        exact_mod_cast (show (((a - b) * (a - b) : ℕ) : ℝ) < ((c * c + c * c : ℕ) : ℝ) by
          push_cast; nlinarith [hsq, hsq2])
    · subst hvEq
      obtain ⟨a, rfl⟩ := mem_omega_iff_exists_natZF.mp hxav
      obtain ⟨b, rfl⟩ := mem_omega_iff_exists_natZF.mp hxbv
      obtain ⟨c, hc, rfl⟩ := mem_omega_sdiff_zero_iff.mp hxcv
      rw [decodeFrac_mk a b hc]
      have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      rcases hcond with hab | hab | ⟨xd, hxd, had, xdd, hxdd, xcc, hxcc, xrhs, hxrhs,
          hmdd, hmcc, harhs, hlt⟩
      · have : (a : ℝ) < b := Nat.cast_lt.mpr (mem_natZF_iff.mp hab)
        push_cast; exact (div_neg_of_neg_of_pos (by linarith) hcpos).trans hs2pos
      · have hab' : a = b := natZF_injective hab; subst hab'; simp [hs2pos]
      · obtain ⟨d, rfl⟩ := mem_omega_iff_exists_natZF.mp hxd
        obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxdd
        obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxcc
        obtain ⟨_, rfl⟩ := mem_omega_iff_exists_natZF.mp hxrhs
        obtain rfl := pair_mem_natAddSet_iff.mp had
        obtain rfl := pair_mem_natMulSet_iff.mp hmdd; obtain rfl := pair_mem_natMulSet_iff.mp hmcc
        obtain rfl := pair_mem_natAddSet_iff.mp harhs
        have hreal : ((d * d : ℕ) : ℝ) < ((c * c + c * c : ℕ) : ℝ) :=
          Nat.cast_lt.mpr (mem_natZF_iff.mp hlt)
        have hsq : (d : ℝ) ^ 2 < (Real.sqrt 2 * (c : ℝ)) ^ 2 := by
          push_cast at hreal; nlinarith [hreal, hsq2]
        have hdlt : (d : ℝ) / c < Real.sqrt 2 :=
          (div_lt_iff₀ hcpos).mpr ((sq_lt_sq₀ (Nat.cast_nonneg d) (by positivity)).mp hsq)
        push_cast at hdlt ⊢; exact lt_of_le_of_lt (le_of_eq (by ring)) hdlt
  rw [hEq]; refine sep_mem_isDef hM hfcM ?_
  have haddM := natAddSet_mem hM; have hmulM := natMulSet_mem hM
  refine (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hposM).bex htr ?_
  refine ((dtVar 3).eq (((dtVar 2).pair hM (dtVar 1)).pair hM (dtVar 0))).and <|
    ((dtVar 2).mem (dtVar 1)).or <| ((dtVar 2).eq (dtVar 1)).or <|
      (dtConst hωM).bex htr <|
        ((((dtVar 2).pair hM (dtVar 0)).pair hM (dtVar 3)).mem (dtConst haddM)).and <|
        (dtConst hωM).bex htr <| (dtConst hωM).bex htr <| (dtConst hωM).bex htr ?_
  exact ((((dtVar 3).pair hM (dtVar 3)).pair hM (dtVar 2)).mem (dtConst hmulM)).and <|
    ((((dtVar 4).pair hM (dtVar 4)).pair hM (dtVar 1)).mem (dtConst hmulM)).and <|
    ((((dtVar 1).pair hM (dtVar 1)).pair hM (dtVar 0)).mem (dtConst haddM)).and
      ((dtVar 2).mem (dtVar 0))

private lemma mem_realToZFSet_add_iff {x y : ℝ} {w : ZFSet.{u}} :
    w ∈ realToZFSet.{u} (x + y) ↔ w ∈ fracCodeSet ∧
      ∃ u ∈ realToZFSet.{u} x, ∃ v ∈ realToZFSet.{u} y, ∃ s ∈ fracCodeSet,
        ZFSet.pair (ZFSet.pair u v) s ∈ fracSumSet ∧ ZFSet.pair w s ∈ fracLtSet := by
  rw [mem_realToZFSet_iff]
  refine ⟨fun ⟨hw, hlt⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, u, hu, v, hv, s, _, hsum, hws⟩ ↦ ⟨hw, ?_⟩⟩
  · let ε := x + y - decodeFrac w
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨q₁, _, hq₁r⟩ := exists_rat_btwn (show x - ε / 3 < x by linarith)
    obtain ⟨q₂, _, hq₂r⟩ := exists_rat_btwn (show y - ε / 3 < y by linarith)
    obtain ⟨s, hsF, hsum, hsEq⟩ := exists_mem_fracSumSet.{u} (encodeRat_mem_fracCodeSet q₁)
      (encodeRat_mem_fracCodeSet q₂)
    refine ⟨encodeRat q₁, mem_realToZFSet_iff.mpr ⟨encodeRat_mem_fracCodeSet q₁,
        by simpa [decodeFrac_encodeRat] using hq₁r⟩,
      encodeRat q₂, mem_realToZFSet_iff.mpr ⟨encodeRat_mem_fracCodeSet q₂,
        by simpa [decodeFrac_encodeRat] using hq₂r⟩,
      s, hsF, hsum, pair_mem_fracLtSet_iff.mpr ⟨hw, hsF, ?_⟩⟩
    rw [← hsEq, decodeFrac_encodeRat, decodeFrac_encodeRat]
    exact (Rat.cast_lt (K := ℝ)).mp (by push_cast; dsimp [ε] at *; linarith)
  · have hEq := (decodeFrac_eq_of_mem_fracSumSet hsum).2.2.2
    have hlt : (decodeFrac w : ℝ) < decodeFrac s :=
      Rat.cast_lt.mpr (pair_mem_fracLtSet_iff.mp hws).2.2
    have hux := (mem_realToZFSet_iff.mp hu).2; have hvy := (mem_realToZFSet_iff.mp hv).2
    have hcast : (decodeFrac s : ℝ) = decodeFrac u + decodeFrac v := by exact_mod_cast hEq.symm
    linarith

theorem realToZFSet_add_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {x y : ℝ}
    (hx : realToZFSet.{u} x ∈ M) (hy : realToZFSet.{u} y ∈ M) :
    realToZFSet.{u} (x + y) ∈ M := by
  let htr := hM.isTransitiveClass
  have hfcM : fracCodeSet.{u} ∈ M := fracCodeSet_mem hM.isRudimentaryClosed
  have hsumM : fracSumSet.{u} ∈ M := fracSumSet_mem hM
  have hltM : fracLtSet.{u} ∈ M := fracLtSet_mem hM
  have hEq : realToZFSet.{u} (x + y) = fracCodeSet.sep (fun w ↦
      ∃ u ∈ realToZFSet.{u} x, ∃ v ∈ realToZFSet.{u} y, ∃ s ∈ fracCodeSet,
        ZFSet.pair (ZFSet.pair u v) s ∈ fracSumSet ∧ ZFSet.pair w s ∈ fracLtSet) := by
    ext w; rw [mem_realToZFSet_add_iff, ZFSet.mem_sep]
  rw [hEq]; refine sep_mem_isDef hM hfcM ?_
  exact (dtConst hx).bex htr <| (dtConst hy).bex htr <| (dtConst hfcM).bex htr <|
    ((((dtVar 2).pair hM (dtVar 1)).pair hM (dtVar 0)).mem (dtConst hsumM)).and
      (((dtVar 3).pair hM (dtVar 0)).mem (dtConst hltM))

theorem realToZFSet_neg_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ℝ}
    (hx : realToZFSet.{u} x ∈ M) : realToZFSet.{u} (-x) ∈ M := by
  let htr := hM.isTransitiveClass
  have hfcM : fracCodeSet.{u} ∈ M := fracCodeSet_mem hM.isRudimentaryClosed
  have hsumM : fracSumSet.{u} ∈ M := fracSumSet_mem hM
  have hltM : fracLtSet.{u} ∈ M := fracLtSet_mem hM
  have hz0 : encodeRat.{u} 0 ∈ M := htr.mem_of_mem hfcM (encodeRat_mem_fracCodeSet 0)
  have hEq : realToZFSet.{u} (-x) = fracCodeSet.sep (fun w ↦ ∃ u ∈ fracCodeSet,
      u ∉ realToZFSet.{u} x ∧ ∃ s ∈ fracCodeSet, ZFSet.pair (ZFSet.pair w u) s ∈ fracSumSet ∧
        ZFSet.pair s (encodeRat.{u} 0) ∈ fracLtSet) := by
    ext w; rw [mem_realToZFSet_iff, ZFSet.mem_sep]
    refine ⟨fun ⟨hw, hlt⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, u, huF, huNot, s, _, hsum, hslt⟩ ↦ ⟨hw, ?_⟩⟩
    · obtain ⟨q, hqx, hqw⟩ := exists_rat_btwn (show x < -(decodeFrac w : ℝ) by linarith)
      obtain ⟨s, hsF, hsum, hsEq⟩ := exists_mem_fracSumSet hw (encodeRat_mem_fracCodeSet q)
      refine ⟨encodeRat q, encodeRat_mem_fracCodeSet q, fun hm ↦ ?_,
        s, hsF, hsum, pair_mem_fracLtSet_iff.mpr ⟨hsF, encodeRat_mem_fracCodeSet 0, ?_⟩⟩
      · have hlt' := (mem_realToZFSet_iff.mp hm).2; rw [decodeFrac_encodeRat] at hlt'; linarith
      · rw [← hsEq, decodeFrac_encodeRat, decodeFrac_encodeRat]
        exact (Rat.cast_lt (K := ℝ)).mp (by push_cast; linarith)
    · have hge : x ≤ decodeFrac u := by
        by_contra! hlt; exact huNot (mem_realToZFSet_iff.mpr ⟨huF, hlt⟩)
      have hsEq := (decodeFrac_eq_of_mem_fracSumSet hsum).2.2.2
      have hneg : decodeFrac s < 0 := by
        simpa [decodeFrac_encodeRat] using (pair_mem_fracLtSet_iff.mp hslt).2.2
      have hnegR : (decodeFrac w : ℝ) + decodeFrac u < 0 := by exact_mod_cast hsEq.trans_lt hneg
      linarith
  rw [hEq]; refine sep_mem_isDef hM hfcM ?_
  exact (dtConst hfcM).bex htr <| ((dtVar 0).mem (dtConst hx)).not.and <|
    (dtConst hfcM).bex htr <|
      ((((dtVar 2).pair hM (dtVar 1)).pair hM (dtVar 0)).mem (dtConst hsumM)).and
        (((dtVar 0).pair hM (dtConst hz0)).mem (dtConst hltM))

theorem realToZFSet_sub_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {x y : ℝ}
    (hx : realToZFSet.{u} x ∈ M) (hy : realToZFSet.{u} y ∈ M) :
    realToZFSet.{u} (x - y) ∈ M := by
  rw [sub_eq_add_neg]; exact realToZFSet_add_mem hM hx (realToZFSet_neg_mem hM hy)

/-- Set-theoretic graph of Dedekind real addition on `realsZF M`. -/
noncomputable def realAddSet (M : ZFClass.{u}) : ZFSet.{u} :=
  (((realsZF M).prod (realsZF M)).prod (realsZF M)).sep fun p ↦
    ∃ A ∈ realsZF M, ∃ B ∈ realsZF M, ∃ C ∈ realsZF M,
      p = ZFSet.pair (ZFSet.pair A B) C ∧
      ∀ w ∈ fracCodeSet, w ∈ C ↔ ∃ u ∈ A, ∃ v ∈ B, ∃ s ∈ fracCodeSet,
        ZFSet.pair (ZFSet.pair u v) s ∈ fracSumSet ∧ ZFSet.pair w s ∈ fracLtSet

lemma pair_mem_realAddSet_iff {M : ZFClass.{u}} {x y z : ℝ}
    (hx : realToZFSet.{u} x ∈ M) (hy : realToZFSet.{u} y ∈ M) (hz : realToZFSet.{u} z ∈ M) :
    ZFSet.pair (ZFSet.pair (realToZFSet x) (realToZFSet y)) (realToZFSet z) ∈ realAddSet M ↔
      x + y = z := by
  rw [realAddSet, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_mem_prod]
  have hxR := realToZFSet_mem_realsZF_iff.mpr hx
  have hyR := realToZFSet_mem_realsZF_iff.mpr hy
  have hzR := realToZFSet_mem_realsZF_iff.mpr hz
  refine ⟨fun ⟨_, _, _, _, _, _, _, hp, hiff⟩ ↦ ?_,
    fun h ↦ ⟨⟨⟨hxR, hyR⟩, hzR⟩, _, hxR, _, hyR, _, hzR, rfl, fun w hw ↦ ?_⟩⟩
  · obtain ⟨hab, rfl⟩ := ZFSet.pair_injective hp; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hab
    refine realToZFSet_injective.{u} (ZFSet.ext fun w ↦ ?_)
    by_cases hw : w ∈ fracCodeSet
    · rw [mem_realToZFSet_add_iff, hiff w hw]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw, h⟩⟩
    · exact iff_of_false (fun hm ↦ hw (mem_realToZFSet_iff.mp hm).1)
        (fun hm ↦ hw (mem_realToZFSet_iff.mp hm).1)
  · subst h; rw [mem_realToZFSet_add_iff]; exact ⟨fun hm ↦ hm.2, fun hm ↦ ⟨hw, hm⟩⟩

lemma realAddSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : realAddSet M ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hrM : realsZF M ∈ M := realsZF_mem hM
  have hfcM : fracCodeSet.{u} ∈ M := fracCodeSet_mem hrud
  have hsumM : fracSumSet.{u} ∈ M := fracSumSet_mem hM
  have hltM : fracLtSet.{u} ∈ M := fracLtSet_mem hM
  refine sep_mem_isDef hM (hrud.prod_mem (hrud.prod_mem hrM hrM) hrM) ?_
  exact (dtConst hrM).bex htr <| (dtConst hrM).bex htr <| (dtConst hrM).bex htr <|
    ((dtVar 3).eq (((dtVar 2).pair hM (dtVar 1)).pair hM (dtVar 0))).and <|
    (dtConst hfcM).ball htr <| ((dtVar 0).mem (dtVar 1)).iff <|
      (dtVar 3).bex htr <| (dtVar 3).bex htr <| (dtConst hfcM).bex htr <|
        ((((dtVar 2).pair hM (dtVar 1)).pair hM (dtVar 0)).mem (dtConst hsumM)).and
          (((dtVar 3).pair hM (dtVar 0)).mem (dtConst hltM))

/-- Edge set of the relativized Shelah–Soifer graph on `realsZF M`. -/
noncomputable def shelahSoiferEdgesZF (M : ZFClass.{u}) : ZFSet.{u} :=
  ((realsZF M).powerset.sep (· ∈ M)).sep fun e ↦
    ∃ u ∈ realsZF M, ∃ v ∈ realsZF M, e = ({u, v} : ZFSet.{u}) ∧
      ∃ x y : ℝ, u = realToZFSet x ∧ v = realToZFSet y ∧ IsShelahSoiferDiff (x - y)

theorem shelahSoiferEdgesZF_def (M : ZFClass.{u}) : shelahSoiferEdgesZF M =
    ((realsZF M).powerset.sep (· ∈ M)).sep fun e ↦
      ∃ u ∈ realsZF M, ∃ v ∈ realsZF M, e = ({u, v} : ZFSet.{u}) ∧
        ∃ x y : ℝ, u = realToZFSet x ∧ v = realToZFSet y ∧ IsShelahSoiferDiff (x - y) := by rfl

@[grind =] theorem mem_shelahSoiferEdgesZF_iff {M : ZFClass.{u}} {e : ZFSet.{u}} :
    e ∈ shelahSoiferEdgesZF M ↔ e ∈ M ∧ ∃ u ∈ realsZF M, ∃ v ∈ realsZF M,
      e = ({u, v} : ZFSet.{u}) ∧
      ∃ x y : ℝ, u = realToZFSet x ∧ v = realToZFSet y ∧ IsShelahSoiferDiff (x - y) := by
  rw [shelahSoiferEdgesZF_def, ZFSet.mem_sep, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨fun ⟨⟨_, heM⟩, h⟩ ↦ ⟨heM, h⟩, fun ⟨heM, u, hu, v, hv, heEq, h⟩ ↦ ?_⟩
  refine ⟨⟨fun z hz ↦ ?_, heM⟩, u, hu, v, hv, heEq, h⟩
  rw [heEq, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

theorem isZFGraph_shelahSoifer (M : ZFClass.{u}) :
    IsZFGraph (realsZF M) (shelahSoiferEdgesZF M) := by
  rw [isZFGraph_iff]; intro e he
  obtain ⟨_, u, hu, v, hv, rfl, x, y, rfl, rfl, hdiff⟩ := mem_shelahSoiferEdgesZF_iff.mp he
  refine ⟨realToZFSet x, hu, realToZFSet y, hv, fun hEq ↦ ?_, rfl⟩
  rw [realToZFSet_injective hEq, sub_self] at hdiff; exact not_isShelahSoiferDiff_zero hdiff

theorem shelahSoiferEdgesZF_mem {M : ZFClass.{u}} (hM : M.IsZFModel) :
    shelahSoiferEdgesZF M ∈ M := by
  let htr := hM.isTransitiveClass
  have hrM : realsZF M ∈ M := realsZF_mem hM
  have hfcM : fracCodeSet.{u} ∈ M := fracCodeSet_mem hM.isRudimentaryClosed
  have hltM : fracLtSet.{u} ∈ M := fracLtSet_mem hM
  have hraddM : realAddSet M ∈ M := realAddSet_mem hM
  have hs2pM : realToZFSet.{u} (Real.sqrt 2) ∈ M := realToZFSet_sqrt_two_mem hM
  have hs2mM : realToZFSet.{u} (-Real.sqrt 2) ∈ M := realToZFSet_neg_mem hM hs2pM
  let ratCuts := (realsZF M).sep fun Q ↦
    ∃ c ∈ fracCodeSet, ∀ w ∈ fracCodeSet, w ∈ Q ↔ ZFSet.pair w c ∈ fracLtSet
  have hratM : ratCuts ∈ M := sep_mem_isDef hM hrM <|
    (dtConst hfcM).bex htr <| (dtConst hfcM).ball htr <|
      ((dtVar 0).mem (dtVar 2)).iff (((dtVar 0).pair hM (dtVar 1)).mem (dtConst hltM))
  have hmem_ratCuts : ∀ {Q}, Q ∈ ratCuts ↔ ∃ q : ℚ, Q = realToZFSet (q : ℝ) := by
    intro Q; simp only [ratCuts, ZFSet.mem_sep, mem_realsZF_iff_exists_real]
    refine ⟨fun ⟨⟨_, x, hQx⟩, c, hcF, hiff⟩ ↦ ⟨decodeFrac c, hQx.trans (congrArg realToZFSet ?_)⟩,
      fun ⟨q, hQq⟩ ↦ ?_⟩
    · refine realToZFSet_injective.{u} (ZFSet.ext fun w ↦ ?_)
      by_cases hw : w ∈ fracCodeSet
      · simp only [mem_realToZFSet_iff, hw, true_and]
        have hiffw := hiff w hw; rw [hQx, mem_realToZFSet_iff] at hiffw
        refine ⟨fun h ↦ Rat.cast_lt.mpr (pair_mem_fracLtSet_iff.mp (hiffw.mp ⟨hw, h⟩)).2.2,
          fun h ↦ ?_⟩
        exact (hiffw.mpr (pair_mem_fracLtSet_iff.mpr ⟨hw, hcF, (Rat.cast_lt (K := ℝ)).mp h⟩)).2
      · exact iff_of_false (fun h ↦ hw (mem_realToZFSet_iff.mp h).1)
          (fun h ↦ hw (mem_realToZFSet_iff.mp h).1)
    · subst hQq
      refine ⟨⟨realToZFSet_ratCast_mem hM q, q, rfl⟩,
        encodeRat q, encodeRat_mem_fracCodeSet q, fun w hw ↦ ?_⟩
      rw [mem_realToZFSet_iff, pair_mem_fracLtSet_iff, decodeFrac_encodeRat]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨hw, encodeRat_mem_fracCodeSet q, (Rat.cast_lt (K := ℝ)).mp h⟩,
        fun ⟨_, _, h⟩ ↦ ⟨hw, Rat.cast_lt.mpr h⟩⟩
  let unitCuts := (realsZF M).sep fun D ↦ ∃ Q ∈ ratCuts,
    ZFSet.pair (ZFSet.pair Q (realToZFSet (Real.sqrt 2))) D ∈ realAddSet M ∨
    ZFSet.pair (ZFSet.pair Q (realToZFSet (-Real.sqrt 2))) D ∈ realAddSet M
  have hunitM : unitCuts ∈ M := sep_mem_isDef hM hrM <| (dtConst hratM).bex htr <|
    ((((dtVar 0).pair hM (dtConst hs2pM)).pair hM (dtVar 1)).mem (dtConst hraddM)).or
      ((((dtVar 0).pair hM (dtConst hs2mM)).pair hM (dtVar 1)).mem (dtConst hraddM))
  have hmem_unitCuts : ∀ {D}, D ∈ unitCuts ↔
      ∃ d : ℝ, IsShelahSoiferDiff d ∧ D = realToZFSet d := by
    intro D; simp only [unitCuts, ZFSet.mem_sep, mem_realsZF_iff_exists_real]
    refine ⟨fun ⟨⟨hDM, d, hDd⟩, Q, hQ, hsum⟩ ↦ ?_, fun ⟨d, hd, hDd⟩ ↦ ?_⟩
    · subst hDd; obtain ⟨q, rfl⟩ := hmem_ratCuts.mp hQ
      rcases hsum with hsum | hsum
      · have heq := (pair_mem_realAddSet_iff (realToZFSet_ratCast_mem hM q) hs2pM hDM).mp hsum
        exact ⟨d, Or.inl ⟨q, heq.symm⟩, rfl⟩
      · have heq := (pair_mem_realAddSet_iff (realToZFSet_ratCast_mem hM q) hs2mM hDM).mp hsum
        exact ⟨d, Or.inr ⟨q, by linarith⟩, rfl⟩
    · subst hDd; rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hdM := realToZFSet_add_mem hM (realToZFSet_ratCast_mem hM q) hs2pM
        exact ⟨⟨hdM, _, rfl⟩, _, hmem_ratCuts.mpr ⟨q, rfl⟩, Or.inl
          ((pair_mem_realAddSet_iff (realToZFSet_ratCast_mem hM q) hs2pM hdM).mpr rfl)⟩
      · have hdM := realToZFSet_sub_mem hM (realToZFSet_ratCast_mem hM q) hs2pM
        exact ⟨⟨hdM, _, rfl⟩, _, hmem_ratCuts.mpr ⟨q, rfl⟩, Or.inr
          ((pair_mem_realAddSet_iff (realToZFSet_ratCast_mem hM q) hs2mM hdM).mpr (by ring))⟩
  have hpow : (realsZF M).powerset.sep (· ∈ M) ∈ M := hM.satisfiesPowerset.powerset_sep_mem hrM
  have hEq : shelahSoiferEdgesZF M = ((realsZF M).powerset.sep (· ∈ M)).sep fun e ↦
      ∃ u ∈ realsZF M, ∃ v ∈ realsZF M, e = ({u, v} : ZFSet.{u}) ∧
        ∃ D ∈ unitCuts, ZFSet.pair (ZFSet.pair v D) u ∈ realAddSet M := by
    ext e; simp only [shelahSoiferEdgesZF_def, ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun hu ↦
      exists_congr fun v ↦ and_congr_right fun hv ↦ and_congr_right fun _ ↦ ?_
    obtain ⟨huM, x, rfl⟩ := mem_realsZF_iff_exists_real.mp hu
    obtain ⟨hvM, y, rfl⟩ := mem_realsZF_iff_exists_real.mp hv
    refine ⟨fun ⟨x', y', hx', hy', hdiff⟩ ↦ ?_, fun ⟨D, hD, hadd⟩ ↦ ?_⟩
    · rw [← realToZFSet_injective hx', ← realToZFSet_injective hy'] at hdiff
      have hdM := realToZFSet_sub_mem hM huM hvM
      exact ⟨realToZFSet (x - y), hmem_unitCuts.mpr ⟨x - y, hdiff, rfl⟩,
        (pair_mem_realAddSet_iff hvM hdM huM).mpr (by ring)⟩
    · obtain ⟨d, hd, rfl⟩ := hmem_unitCuts.mp hD
      have hdM : realToZFSet.{u} d ∈ M := by
        rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact realToZFSet_add_mem hM (realToZFSet_ratCast_mem hM q) hs2pM
        · exact realToZFSet_sub_mem hM (realToZFSet_ratCast_mem hM q) hs2pM
      have hyd := (pair_mem_realAddSet_iff hvM hdM huM).mp hadd
      exact ⟨x, y, rfl, rfl, (show x - y = d by linarith) ▸ hd⟩
  rw [hEq]; refine sep_mem_isDef hM hpow ?_
  exact (dtConst hrM).bex htr <| (dtConst hrM).bex htr <|
    ((dtVar 2).eq ((dtVar 1).upair hM (dtVar 0))).and <| (dtConst hunitM).bex htr <|
      (((dtVar 1).pair hM (dtVar 0)).pair hM (dtVar 2)).mem (dtConst hraddM)

theorem upair_mem_shelahSoiferEdgesZF_iff {M : ZFClass.{u}}
    (hrud : M.IsRudimentaryClosed) {u v : ↥(realsZF M)} :
    ({u.1, v.1} : ZFSet.{u}) ∈ shelahSoiferEdgesZF M ↔
      shelahSoiferGraph.Adj (realsZFEquiv M u).1 (realsZFEquiv M v).1 := by
  rw [mem_shelahSoiferEdgesZF_iff, shelahSoiferGraph_adj]
  have huM : u.1 ∈ M := (mem_realsZF_iff.mp u.2).1
  have hvM : v.1 ∈ M := (mem_realsZF_iff.mp v.2).1
  refine ⟨fun ⟨_, _, _, _, _, hup, x, y, hux', hvy', hdiff⟩ ↦ ?_,
    fun hdiff ↦ ⟨hrud.upair_mem huM hvM, u.1, u.2, v.1, v.2, rfl,
      (realsZFEquiv M u).1, (realsZFEquiv M v).1,
      (realToZFSet_realsZFEquiv M u).symm, (realToZFSet_realsZFEquiv M v).symm, hdiff⟩⟩
  rw [hux', hvy'] at hup
  have hmemu : u.1 = realToZFSet x ∨ u.1 = realToZFSet y := by
    simpa using ZFSet.ext_iff.mp hup u.1
  have hmemv : v.1 = realToZFSet x ∨ v.1 = realToZFSet y := by
    simpa using ZFSet.ext_iff.mp hup v.1
  have hne : realToZFSet.{u} x ≠ realToZFSet y := fun h ↦
    not_isShelahSoiferDiff_zero (by rw [realToZFSet_injective h, sub_self] at hdiff; exact hdiff)
  have hneuv : u.1 ≠ v.1 := fun h ↦ by
    rw [h] at hup
    have hx : realToZFSet.{u} x = v.1 := by
      simpa using (ZFSet.ext_iff.mp hup (realToZFSet x)).mpr (by simp)
    have hy : realToZFSet.{u} y = v.1 := by
      simpa using (ZFSet.ext_iff.mp hup (realToZFSet y)).mpr (by simp)
    exact hne (hx.trans hy.symm)
  have hux := realToZFSet_realsZFEquiv M u; have hvy := realToZFSet_realsZFEquiv M v
  rcases hmemu with huEq | huEq <;> rcases hmemv with hvEq | hvEq
  · exact absurd (huEq.trans hvEq.symm) hneuv
  · rw [realToZFSet_injective (hux.trans huEq), realToZFSet_injective (hvy.trans hvEq)]
    exact hdiff
  · rw [realToZFSet_injective (hux.trans huEq), realToZFSet_injective (hvy.trans hvEq)]
    simpa [neg_sub] using hdiff.neg
  · exact absurd (huEq.trans hvEq.symm) hneuv

theorem zfSimpleGraph_shelahSoifer_adj {M : ZFClass.{u}}
    (hrud : M.IsRudimentaryClosed) {u v : ↥(realsZF M)} :
    (zfSimpleGraph (realsZF M) (shelahSoiferEdgesZF M)).Adj u v ↔
      shelahSoiferGraph.Adj (realsZFEquiv M u).1 (realsZFEquiv M v).1 := by
  rw [zfSimpleGraph_adj, upair_mem_shelahSoiferEdgesZF_iff hrud]
  exact ⟨fun h ↦ h.2,
    fun hadj ↦ ⟨fun h ↦ hadj.ne (congrArg (fun z ↦ (realsZFEquiv M z).1) h), hadj⟩⟩

attribute [nolint defsWithUnderscore]
  IsShelahSoiferDiff shelahSoiferGraph natZF fracCodeSet decodeFrac encodeRat natAddSet
  natMulSet fracLtSet omegaPos IsZFDedekindCut realToZFSet realsZF realsZFEquiv realAddSet
  shelahSoiferEdgesZF

end Papers.arxiv_2309_06116
