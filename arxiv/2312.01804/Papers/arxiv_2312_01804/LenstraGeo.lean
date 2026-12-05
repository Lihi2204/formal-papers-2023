module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.LenstraLinAlg
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyhedral Vertex-Extrema and Max-Volume Simplex Sandwich for Lenstra ILP

This module develops the real-polyhedral geometry needed by Lenstra's fixed-dimension ILP
algorithm:

1. **Bounded Polyhedron Vertex-Extrema Theorem** (`exists_vertex_ge_dotProduct`): every linear
   functional on a bounded rational polyhedron attains a value at least as large at some basic
   feasible vertex (`IsVertex`), proved purely algebraically by strong induction on the codimension
   of the tight constraint row space (no compactness or Krein-Milman theorem required).
2. **Affine-Span Hyperplane Lemma** (`inPolyhedron_hyperplane_of_vertices`): a bounded polyhedron
   lies in a hyperplane iff all of its vertices do.
3. **Max-Volume Simplex Sandwich** (`max_det_simplex_sandwich`): if `p + 1` vertices maximize the
   simplex determinant `|det [v₁ - v₀, ..., vₚ - v₀]| > 0`, the affine map `T(x) = A⁻¹(x - v₀)`
   sandwiches `T(P)` between the Euclidean balls `B(c̄, 1 / (p(p+1)))` and `B(c̄, 2p)` around the
   barycenter `c̄ = (1/(p+1), ..., 1/(p+1))`.
-/

namespace Papers.arxiv_2312_01804

public section

/-- Row `i` of `sys` as a real vector in `Fin sys.numVars → ℝ`. -/
@[expose]
def sysRowReal (sys : IntLinearSystem) (i : Fin sys.rows.length) : Fin sys.numVars → ℝ :=
  fun c => ((sys.rows[i].1.getD c.val 0 : ℤ) : ℝ)

theorem sysRowReal_apply (sys : IntLinearSystem) (i : Fin sys.rows.length) (c : Fin sys.numVars) :
    sysRowReal sys i c = ((sys.rows[i].1.getD c.val 0 : ℤ) : ℝ) := rfl

/-- Right-hand side of constraint `i` of `sys` as a real number. -/
@[expose]
def sysRhsReal (sys : IntLinearSystem) (i : Fin sys.rows.length) : ℝ :=
  (sys.rows[i].2 : ℝ)

theorem sysRhsReal_eq (sys : IntLinearSystem) (i : Fin sys.rows.length) :
    sysRhsReal sys i = (sys.rows[i].2 : ℝ) := rfl

/-- Basic feasible vertex of `sys`: a feasible point `v ∈ P(sys)` at which `sys.numVars`
linearly independent constraints are tight. -/
@[expose]
def IsVertex (sys : IntLinearSystem) (v : Fin sys.numVars → ℝ) : Prop :=
  InPolyhedron sys v ∧
  ∃ S : Fin sys.numVars → Fin sys.rows.length,
    (Matrix.of fun r c => sysRowReal sys (S r) c).det ≠ 0 ∧
    ∀ r : Fin sys.numVars, dotProduct (sysRowReal sys (S r)) v = sysRhsReal sys (S r)

/-- Rewrite `InPolyhedron sys x` directly in terms of `Fin sys.rows.length` and `dotProduct`. -/
theorem inPolyhedron_iff_fin (sys : IntLinearSystem) (x : Fin sys.numVars → ℝ) :
    InPolyhedron sys x ↔
      ∀ i : Fin sys.rows.length, dotProduct (sysRowReal sys i) x ≤ sysRhsReal sys i := by
  rw [inPolyhedron_iff]
  constructor
  · intro h i
    exact h sys.rows[i] (List.getElem_mem i.isLt)
  · intro h row hrow
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hrow
    exact h ⟨idx, hidx⟩

/-- `InPolyhedron sys` is closed under convex combinations. -/
theorem inPolyhedron_convex_sum {sys : IntLinearSystem} {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} {v : ι → Fin sys.numVars → ℝ}
    (hw_nn : ∀ k ∈ s, 0 ≤ w k) (hw_sum : ∑ k ∈ s, w k = 1)
    (hv : ∀ k ∈ s, InPolyhedron sys (v k)) :
    InPolyhedron sys (fun c => ∑ k ∈ s, w k * v k c) := by
  rw [inPolyhedron_iff_fin]
  intro i
  calc dotProduct (sysRowReal sys i) (fun c => ∑ k ∈ s, w k * v k c)
      = ∑ c : Fin sys.numVars, sysRowReal sys i c * ∑ k ∈ s, w k * v k c := rfl
    _ = ∑ k ∈ s, w k * dotProduct (sysRowReal sys i) (v k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
    _ ≤ ∑ k ∈ s, w k * sysRhsReal sys i :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left ((inPolyhedron_iff_fin sys (v k)).mp (hv k hk) i) (hw_nn k hk)
    _ = (∑ k ∈ s, w k) * sysRhsReal sys i := (Finset.sum_mul _ _ _).symm
    _ = sysRhsReal sys i := by rw [hw_sum, one_mul]

/-- **Bounded Polyhedron Vertex-Extrema Theorem**: On any bounded polyhedron `P(sys)`, for every
feasible point `x₀ ∈ P(sys)` and every linear objective `w : Fin p → ℝ`, there exists a vertex
`v` of `P(sys)` with `dotProduct w x₀ ≤ dotProduct w v`. -/
theorem exists_vertex_ge_dotProduct {sys : IntLinearSystem} (hb : IsBoundedLP sys)
    {x₀ : Fin sys.numVars → ℝ} (hx₀ : InPolyhedron sys x₀) (w : Fin sys.numVars → ℝ) :
    ∃ v : Fin sys.numVars → ℝ, IsVertex sys v ∧ dotProduct w x₀ ≤ dotProduct w v := by
  classical
  let p := sys.numVars
  let m := sys.rows.length
  obtain ⟨M, hM⟩ := (isBoundedLP_iff sys).mp hb
  let tightSpace (x : Fin p → ℝ) : Submodule ℝ (Fin p → ℝ) :=
    Submodule.span ℝ
      { a : Fin p → ℝ | ∃ i : Fin m, a = sysRowReal sys i ∧
        dotProduct (sysRowReal sys i) x = sysRhsReal sys i }
  have hgo : ∀ (d : ℕ) (x : Fin p → ℝ),
      InPolyhedron sys x → p - Module.finrank ℝ (tightSpace x) ≤ d →
      ∃ v : Fin p → ℝ, IsVertex sys v ∧ dotProduct w x ≤ dotProduct w v := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x hx hd
      have hle_p : Module.finrank ℝ (tightSpace x) ≤ p := by
        have h1 := Submodule.finrank_le (tightSpace x)
        simpa [Module.finrank_pi] using h1
      by_cases hfull : Module.finrank ℝ (tightSpace x) = p
      · -- Full rank tight row space: extract `p` linearly independent tight rows!
        have htop : tightSpace x = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using hfull)
        let tightSet : Set (Fin p → ℝ) :=
          { a | ∃ i : Fin m, a = sysRowReal sys i ∧
            dotProduct (sysRowReal sys i) x = sysRhsReal sys i }
        obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent ℝ tightSet
        have hs_fin : s.Finite := by
          refine Set.Finite.subset (Set.finite_range (sysRowReal sys)) fun a ha => ?_
          obtain ⟨i, rfl, _⟩ := hs_sub ha
          exact ⟨i, rfl⟩
        let _ : Fintype s := hs_fin.fintype
        have hspan_top : Submodule.span ℝ s = ⊤ := hspan_s.trans htop
        have hcard_s : Fintype.card s = p := by
          have h1 := finrank_span_eq_card hli_s
          rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_top, finrank_top,
            Module.finrank_pi, Fintype.card_fin] at h1
          exact h1.symm
        let e : Fin p ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
        have hchoose : ∀ r : Fin p, ∃ i : Fin m, (e r).1 = sysRowReal sys i ∧
            dotProduct (sysRowReal sys i) x = sysRhsReal sys i := fun r => hs_sub (e r).2
        choose S hS_eq hS_tight using hchoose
        have hli_rows : LinearIndependent ℝ (fun r : Fin p => sysRowReal sys (S r)) := by
          have hfun : (fun r : Fin p => sysRowReal sys (S r)) =
              (fun y : s => (y : Fin p → ℝ)) ∘ e :=
            funext fun r => (hS_eq r).symm
          rw [hfun]
          exact hli_s.comp e e.injective
        have hdet_ne : (Matrix.of fun r c => sysRowReal sys (S r) c).det ≠ 0 := by
          have hunit : IsUnit (Matrix.of fun r c => sysRowReal sys (S r) c).det := by
            rw [← Matrix.isUnit_iff_isUnit_det]
            exact (Matrix.linearIndependent_row_iff_isUnit).mp hli_rows
          exact hunit.ne_zero
        exact ⟨x, ⟨hx, S, hdet_ne, hS_tight⟩, le_rfl⟩
      · -- Codimension > 0: find nonzero `u` orthogonal to `tightSpace x` with `w ⬝ᵥ u ≥ 0`!
        have hlt_p : Module.finrank ℝ (tightSpace x) < p := by omega
        let r := Module.finrank ℝ (tightSpace x)
        let bT : Module.Basis (Fin r) ℝ (tightSpace x) := Module.finBasis ℝ (tightSpace x)
        let Φ : (Fin p → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
          { toFun := fun u j => dotProduct (bT j).1 u
            map_add' := fun u v => funext fun j => dotProduct_add _ _ _
            map_smul' := fun c u => funext fun j => by
              simp only [dotProduct_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker Φ
          have hrg : Module.finrank ℝ (LinearMap.range Φ) ≤ r := by
            have := Submodule.finrank_le (LinearMap.range Φ)
            simpa [Module.finrank_pi] using this
          rw [Module.finrank_pi, Fintype.card_fin] at hrn
          omega
        have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hker_pos
          omega
        obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        let u : Fin p → ℝ := if 0 ≤ dotProduct w u₀ then u₀ else -u₀
        have hu_ne : u ≠ 0 := by
          dsimp only [u]; split_ifs
          · exact hu₀_ne
          · exact neg_ne_zero.mpr hu₀_ne
        have hwu : 0 ≤ dotProduct w u := by
          dsimp only [u]; split_ifs with h
          · exact h
          · rw [dotProduct_neg]; linarith
        have hu_orth : ∀ a ∈ tightSpace x, dotProduct a u = 0 := by
          intro a ha
          have ha_span : (⟨a, ha⟩ : tightSpace x) ∈ Submodule.span ℝ (Set.range bT) := by
            rw [bT.span_eq]; trivial
          have hsub_orth : ∀ y : tightSpace x, dotProduct y.1 u₀ = 0 := by
            intro y
            have hy := bT.sum_repr y
            have hy_val : y.1 = ∑ j : Fin r, bT.repr y j • (bT j).1 := by
              calc y.1 = (∑ j : Fin r, bT.repr y j • bT j).1 := congrArg Subtype.val hy.symm
                _ = ∑ j : Fin r, bT.repr y j • (bT j).1 := by rw [Submodule.coe_sum]; rfl
            rw [hy_val, sum_dotProduct]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hj : dotProduct (bT j).1 u₀ = 0 := congrFun (LinearMap.mem_ker.mp hu₀_mem) j
            rw [smul_dotProduct, hj, smul_zero]
          have h0 := hsub_orth ⟨a, ha⟩
          dsimp only [u]; split_ifs
          · exact h0
          · rw [dotProduct_neg, h0, neg_zero]
        -- Since `P` is bounded and `u ≠ 0`, some constraint `i : Fin m` has `a_i ⬝ᵥ u > 0`!
        let posSet : Finset (Fin m) :=
          Finset.univ.filter fun i => 0 < dotProduct (sysRowReal sys i) u
        have hpos_ne : posSet.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hall_le : ∀ i : Fin m, dotProduct (sysRowReal sys i) u ≤ 0 := by
            intro i
            by_contra hgt
            have hmem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩
            rw [hemp] at hmem; exact Finset.notMem_empty i hmem
          obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin p, u j₀ ≠ 0 := by
            by_contra hall0
            push Not at hall0
            exact hu_ne (funext hall0)
          have hray : ∀ t : ℝ, 0 ≤ t → InPolyhedron sys (x + t • u) := by
            intro t ht
            rw [inPolyhedron_iff_fin]
            intro i
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            have h1 := (inPolyhedron_iff_fin sys x).mp hx i
            have h2 := mul_nonpos_of_nonneg_of_nonpos ht (hall_le i)
            linarith
          let tBig : ℝ := (|x j₀| + |M| + 1) / |u j₀|
          have htBig_nn : 0 ≤ tBig := div_nonneg (by positivity) (abs_nonneg _)
          have hbd := hM (x + tBig • u) (hray tBig htBig_nn) j₀
          have habs_u : 0 < |u j₀| := abs_pos.mpr hj₀
          have hval : |(x + tBig • u) j₀| ≥ |M| + 1 := by
            have h1 : (x + tBig • u) j₀ = x j₀ + tBig * u j₀ := by simp
            rw [h1]
            have h2 : |tBig * u j₀| = |x j₀| + |M| + 1 := by
              rw [abs_mul, abs_of_nonneg htBig_nn, div_mul_cancel₀ _ habs_u.ne']
            have h3 := abs_sub_abs_le_abs_sub (tBig * u j₀) (-x j₀)
            rw [sub_neg_eq_add, add_comm, abs_neg, h2] at h3
            linarith
          have hM_le : M ≤ |M| := le_abs_self M
          linarith
        -- Choose `i* ∈ posSet` minimizing `(b_i - a_i ⬝ᵥ x) / (a_i ⬝ᵥ u)`!
        let stepLen (i : Fin m) : ℝ :=
          (sysRhsReal sys i - dotProduct (sysRowReal sys i) x) / dotProduct (sysRowReal sys i) u
        obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image posSet stepLen hpos_ne
        set tStar := stepLen iStar
        have hiStar_pos : 0 < dotProduct (sysRowReal sys iStar) u :=
          (Finset.mem_filter.mp hiStar_mem).2
        have htStar_nn : 0 ≤ tStar := div_nonneg
          (sub_nonneg.mpr ((inPolyhedron_iff_fin sys x).mp hx iStar)) (le_of_lt hiStar_pos)
        let x' : Fin p → ℝ := x + tStar • u
        have hx'_in : InPolyhedron sys x' := by
          rw [inPolyhedron_iff_fin]
          intro i
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          by_cases hpos : 0 < dotProduct (sysRowReal sys i) u
          · have hi_mem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
            have hmin := hiStar_min i hi_mem
            dsimp only [tStar, stepLen] at hmin ⊢
            have hmul := (le_div_iff₀ hpos).mp hmin
            linarith
          · have hle0 : dotProduct (sysRowReal sys i) u ≤ 0 := not_lt.mp hpos
            have h1 := (inPolyhedron_iff_fin sys x).mp hx i
            have h2 := mul_nonpos_of_nonneg_of_nonpos htStar_nn hle0
            linarith
        have hwx' : dotProduct w x ≤ dotProduct w x' := by
          dsimp only [x']
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          nlinarith
        have htight_le : tightSpace x ≤ tightSpace x' := by
          refine Submodule.span_le.mpr ?_
          rintro a ⟨i, rfl, hti⟩
          refine Submodule.subset_span ⟨i, rfl, ?_⟩
          have hu0 : dotProduct (sysRowReal sys i) u = 0 :=
            hu_orth _ (Submodule.subset_span ⟨i, rfl, hti⟩)
          dsimp only [x']
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hu0, mul_zero, add_zero, hti]
        have hiStar_in' : sysRowReal sys iStar ∈ tightSpace x' := by
          refine Submodule.subset_span ⟨iStar, rfl, ?_⟩
          dsimp only [x', tStar, stepLen]
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hiStar_pos.ne']
          ring
        have hiStar_not_in : sysRowReal sys iStar ∉ tightSpace x := by
          intro hmem
          have h0 := hu_orth _ hmem
          linarith
        have htight_lt : tightSpace x < tightSpace x' :=
          lt_of_le_of_ne htight_le fun heq => hiStar_not_in (heq ▸ hiStar_in')
        have hrank_lt : Module.finrank ℝ (tightSpace x) < Module.finrank ℝ (tightSpace x') :=
          Submodule.finrank_lt_finrank_of_lt htight_lt
        have hd' : p - Module.finrank ℝ (tightSpace x') < d := by omega
        obtain ⟨v, hv_vert, hvw⟩ := ih (p - Module.finrank ℝ (tightSpace x')) hd' x' hx'_in le_rfl
        exact ⟨v, hv_vert, le_trans hwx' hvw⟩
  exact hgo (p - Module.finrank ℝ (tightSpace x₀)) x₀ hx₀ le_rfl

/-- A bounded polyhedron is nonempty iff it has a basic feasible vertex. -/
theorem polyhedron_nonempty_iff_exists_vertex {sys : IntLinearSystem} (hb : IsBoundedLP sys) :
    (∃ x, InPolyhedron sys x) ↔ ∃ v, IsVertex sys v := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, hv, _⟩ := exists_vertex_ge_dotProduct hb hx 0
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩; exact ⟨v, hv.1⟩

/-- If every vertex of a bounded polyhedron `P(sys)` lies on a hyperplane `h ⬝ᵥ x = c`, then
every point of `P(sys)` lies on that hyperplane. -/
theorem inPolyhedron_hyperplane_of_vertices {sys : IntLinearSystem} (hb : IsBoundedLP sys)
    (h : Fin sys.numVars → ℝ) (c : ℝ)
    (hverts : ∀ v, IsVertex sys v → dotProduct h v = c)
    {x : Fin sys.numVars → ℝ} (hx : InPolyhedron sys x) :
    dotProduct h x = c := by
  obtain ⟨v₁, hv₁, hle⟩ := exists_vertex_ge_dotProduct hb hx h
  obtain ⟨v₂, hv₂, hge⟩ := exists_vertex_ge_dotProduct hb hx (-h)
  rw [hverts v₁ hv₁] at hle
  rw [neg_dotProduct, neg_dotProduct, hverts v₂ hv₂] at hge
  linarith

/-- Simplex edge matrix whose columns are `v (j.succ) - v 0`. -/
@[expose]
def simplexMatrix {p : ℕ} (v : Fin (p + 1) → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r c => v c.succ r - v 0 r

theorem simplexMatrix_apply {p : ℕ} (v : Fin (p + 1) → Fin p → ℝ) (r c : Fin p) :
    simplexMatrix v r c = v c.succ r - v 0 r := rfl

/-- **Max-Volume Simplex Sandwich Theorem**: Let `sys` be a bounded system in dimension `p ≥ 1`,
and let `v : Fin (p + 1) → Fin p → ℝ` be `p + 1` vertices of `P(sys)` maximizing
`|det (simplexMatrix v)| > 0` among all `(p + 1)`-tuples of vertices of `P(sys)`. Set
`A := simplexMatrix v`, `T(x) := A⁻¹ *ᵥ (x - v 0)`, and `c̄ := (1/(p+1), ..., 1/(p+1))`. Then:
1. For every `x ∈ P(sys)`, `‖T(x) - c̄‖₂ ≤ 2p` (and `|T(x)_j| ≤ 1` for all `j`).
2. For every `y : Fin p → ℝ` with `‖y - c̄‖₂ ≤ 1 / (p(p+1))`, `v 0 + A *ᵥ y ∈ P(sys)`.
3. The barycenter `x_c := v 0 + A *ᵥ c̄` equals `(1/(p+1)) ∑ k, v k` and satisfies `T(x_c) = c̄`. -/
theorem max_det_simplex_sandwich {sys : IntLinearSystem} (hp : 1 ≤ sys.numVars)
    (hb : IsBoundedLP sys)
    (v : Fin (sys.numVars + 1) → Fin sys.numVars → ℝ)
    (hv : ∀ k, IsVertex sys (v k))
    (hdet : (simplexMatrix v).det ≠ 0)
    (hmax : ∀ w : Fin (sys.numVars + 1) → Fin sys.numVars → ℝ, (∀ k, IsVertex sys (w k)) →
      |(simplexMatrix w).det| ≤ |(simplexMatrix v).det|) :
    let p := sys.numVars
    let A := simplexMatrix v
    let cBar : Fin p → ℝ := fun _ => (1 : ℝ) / ((p + 1 : ℕ) : ℝ)
    (∀ x, InPolyhedron sys x →
      (∀ j : Fin p, |(A⁻¹.mulVec (x - v 0)) j| ≤ 1) ∧
      ‖WithLp.toLp 2 (A⁻¹.mulVec (x - v 0)) - WithLp.toLp 2 cBar‖ ≤ (2 * p : ℝ)) ∧
    (∀ y : Fin p → ℝ,
      ‖WithLp.toLp 2 y - WithLp.toLp 2 cBar‖ ≤ (1 : ℝ) / ((p * (p + 1) : ℕ) : ℝ) →
      InPolyhedron sys (v 0 + A.mulVec y)) ∧
    (v 0 + A.mulVec cBar = fun r => (∑ k : Fin (p + 1), v k r) / ((p + 1 : ℕ) : ℝ)) ∧
    A⁻¹.mulVec ((v 0 + A.mulVec cBar) - v 0) = cBar := by
  let p := sys.numVars
  let A := simplexMatrix v
  let cBar : Fin p → ℝ := fun _ => (1 : ℝ) / ((p + 1 : ℕ) : ℝ)
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  -- Step 1: For every vertex `u` of `P(sys)` and every `j : Fin p`, `|(A⁻¹ *ᵥ (u - v 0)) j| ≤ 1`!
  have hvert_box : ∀ u, IsVertex sys u → ∀ j : Fin p, |(A⁻¹.mulVec (u - v 0)) j| ≤ 1 := by
    intro u hu j
    set y := A⁻¹.mulVec (u - v 0)
    have hAy : A.mulVec y = u - v 0 := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, hA_mul_inv, Matrix.one_mulVec]
    -- Cramer's rule: `det(A.updateCol j (u - v 0)) = A.det * y j`!
    have hupd_det : (A.updateCol j (u - v 0)).det = A.det * y j := by
      rw [← hAy]
      have hc1 : (A.updateCol j (A.mulVec y)).det = A.cramer (A.mulVec y) j := by
        rw [Matrix.cramer_apply]
      rw [hc1, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    -- `A.updateCol j (u - v 0)` is `simplexMatrix (Function.update v j.succ u)`!
    let w : Fin (p + 1) → Fin p → ℝ := Function.update v j.succ u
    have hw_vert : ∀ k, IsVertex sys (w k) := fun k => by
      dsimp only [w]; by_cases h : k = j.succ
      · subst h; simpa using hu
      · simpa [Function.update_of_ne h] using hv k
    have hmat_w : simplexMatrix w = A.updateCol j (u - v 0) := by
      ext r c
      simp only [simplexMatrix, Matrix.of_apply, w]
      have h0ne : (0 : Fin (p + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      rw [Function.update_of_ne h0ne]
      by_cases hcj : c = j
      · subst hcj; simp [Matrix.updateCol_self]
      · have hne : c.succ ≠ j.succ := fun h => hcj (Fin.succ_injective _ h)
        simp [Matrix.updateCol_ne hcj, Function.update_of_ne hne, A, simplexMatrix]
    have hle := hmax w hw_vert
    rw [hmat_w, hupd_det, abs_mul] at hle
    have hdet_pos : 0 < |A.det| := abs_pos.mpr hdet
    nlinarith
  -- Step 2: By `exists_vertex_ge_dotProduct`, every `x ∈ P(sys)` satisfies `|T(x) j| ≤ 1`.
  have hpoly_box : ∀ x, InPolyhedron sys x → ∀ j : Fin p, |(A⁻¹.mulVec (x - v 0)) j| ≤ 1 := by
    intro x hx j
    let rowJ : Fin p → ℝ := fun c => A⁻¹ j c
    have hlin : ∀ z : Fin p → ℝ,
        (A⁻¹.mulVec (z - v 0)) j = dotProduct rowJ z - dotProduct rowJ (v 0) := by
      intro z; rw [Matrix.mulVec, dotProduct_sub]
    obtain ⟨u₁, hu₁, hle₁⟩ := exists_vertex_ge_dotProduct hb hx rowJ
    obtain ⟨u₂, hu₂, hle₂⟩ := exists_vertex_ge_dotProduct hb hx (-rowJ)
    have hb₁ := abs_le.mp (hvert_box u₁ hu₁ j)
    have hb₂ := abs_le.mp (hvert_box u₂ hu₂ j)
    rw [hlin u₁] at hb₁
    rw [hlin u₂] at hb₂
    rw [neg_dotProduct, neg_dotProduct] at hle₂
    rw [hlin x, abs_le]
    constructor <;> linarith
  -- Step 3: Outer Euclidean ball `‖T x - cBar‖₂ ≤ 2p`!
  have houter : ∀ x, InPolyhedron sys x →
      ‖WithLp.toLp 2 (A⁻¹.mulVec (x - v 0)) - WithLp.toLp 2 cBar‖ ≤ (2 * p : ℝ) := by
    intro x hx
    have hsq :
        ‖WithLp.toLp 2 (A⁻¹.mulVec (x - v 0)) - WithLp.toLp 2 cBar‖ ^ 2 ≤ (2 * p : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin p,
          ‖(WithLp.toLp 2 (A⁻¹.mulVec (x - v 0)) - WithLp.toLp 2 cBar) j‖ ^ 2 ≤ 4 := by
        intro j
        rw [PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
        have h1 := abs_le.mp (hpoly_box x hx j)
        have hcb0 : (0 : ℝ) ≤ cBar j := by dsimp [cBar]; positivity
        have hcb1 : cBar j ≤ 1 := by
          dsimp [cBar]
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : 1 ≤ p + 1)
        nlinarith
      have hsum : ∑ j : Fin p, ‖(WithLp.toLp 2 (A⁻¹.mulVec (x - v 0)) - WithLp.toLp 2 cBar) j‖ ^ 2 ≤
          4 * (p : ℝ) := by
        calc ∑ j : Fin p, ‖(WithLp.toLp 2 (A⁻¹.mulVec (x - v 0)) - WithLp.toLp 2 cBar) j‖ ^ 2
            ≤ ∑ _j : Fin p, (4 : ℝ) := Finset.sum_le_sum fun j _ => hterm j
          _ = 4 * (p : ℝ) := by simp [mul_comm]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith
    have hp_nn : (0 : ℝ) ≤ (2 * p : ℝ) := by positivity
    nlinarith [norm_nonneg (WithLp.toLp 2 (A⁻¹.mulVec (x - v 0)) - WithLp.toLp 2 cBar)]
  -- Step 4: Inner Euclidean ball `‖y - cBar‖₂ ≤ 1 / (p(p+1)) → v 0 + A *ᵥ y ∈ P(sys)`!
  have hinner : ∀ y : Fin p → ℝ,
      ‖WithLp.toLp 2 y - WithLp.toLp 2 cBar‖ ≤ (1 : ℝ) / ((p * (p + 1) : ℕ) : ℝ) →
      InPolyhedron sys (v 0 + A.mulVec y) := by
    intro y hy
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hprod_pos : (0 : ℝ) < ((p * (p + 1) : ℕ) : ℝ) := by positivity
    -- Each `y j ≥ 0`:
    have hy_nn : ∀ j : Fin p, 0 ≤ y j := by
      intro j
      have h1 : |y j - cBar j| ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 cBar‖ := by
        rw [← Real.norm_eq_abs]
        simpa [PiLp.sub_apply, PiLp.toLp_apply] using
          PiLp.norm_apply_le (WithLp.toLp 2 y - WithLp.toLp 2 cBar) j
      have h2 : (1 : ℝ) / ((p * (p + 1) : ℕ) : ℝ) ≤ cBar j := by
        dsimp only [cBar]
        rw [div_le_div_iff₀ hprod_pos hp1_pos, one_mul, one_mul]
        exact_mod_cast Nat.le_mul_of_pos_left (p + 1) hp
      have h3 := (abs_le.mp (le_trans h1 (le_trans hy h2))).1
      linarith
    -- Sum `∑ j, y j ≤ 1` by Cauchy-Schwarz `(∑ (y j - cBar j))² ≤ p * ‖y - cBar‖² ≤ 1 / (p+1)²`:
    have hy_sum : ∑ j : Fin p, y j ≤ 1 := by
      have hcs : (∑ j : Fin p, (y j - cBar j)) ^ 2 ≤
          (p : ℝ) * ∑ j : Fin p, (y j - cBar j) ^ 2 := by
        have hnn : (0 : ℝ) ≤ ∑ i : Fin p, ∑ j : Fin p, ((y i - cBar i) - (y j - cBar j)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ i : Fin p, ∑ j : Fin p, ((y i - cBar i) - (y j - cBar j)) ^ 2 =
            2 * ((p : ℝ) * ∑ i : Fin p, (y i - cBar i) ^ 2 -
              (∑ i : Fin p, (y i - cBar i)) ^ 2) := by
          have h1 : ∀ i : Fin p, ∑ j : Fin p, ((y i - cBar i) - (y j - cBar j)) ^ 2 =
              (p : ℝ) * (y i - cBar i) ^ 2 - 2 * (y i - cBar i) * (∑ j : Fin p, (y j - cBar j)) +
              ∑ j : Fin p, (y j - cBar j) ^ 2 := fun i => by
            calc ∑ j : Fin p, ((y i - cBar i) - (y j - cBar j)) ^ 2
                = ∑ j : Fin p, ((y i - cBar i) ^ 2 - 2 * (y i - cBar i) * (y j - cBar j) +
                    (y j - cBar j) ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
              _ = ∑ _j : Fin p, (y i - cBar i) ^ 2 -
                    ∑ j : Fin p, 2 * (y i - cBar i) * (y j - cBar j) +
                    ∑ j : Fin p, (y j - cBar j) ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = (p : ℝ) * (y i - cBar i) ^ 2 -
                    2 * (y i - cBar i) * (∑ j : Fin p, (y j - cBar j)) +
                    ∑ j : Fin p, (y j - cBar j) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← Finset.mul_sum]
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h2 : ∑ i : Fin p, 2 * (y i - cBar i) * (∑ j : Fin p, (y j - cBar j)) =
              2 * (∑ i : Fin p, (y i - cBar i)) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          rw [h2]; ring
        linarith
      have hnorm_sq : ∑ j : Fin p, (y j - cBar j) ^ 2 ≤
          (1 / ((p * (p + 1) : ℕ) : ℝ)) ^ 2 := by
        have h1 : ∑ j : Fin p, (y j - cBar j) ^ 2 =
            ‖WithLp.toLp 2 y - WithLp.toLp 2 cBar‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
        rw [h1]
        have hnn := norm_nonneg (WithLp.toLp 2 y - WithLp.toLp 2 cBar)
        nlinarith
      have hsq_le : (∑ j : Fin p, (y j - cBar j)) ^ 2 ≤ (1 / ((p + 1 : ℕ) : ℝ)) ^ 2 := by
        have hstep : (p : ℝ) * (1 / ((p * (p + 1) : ℕ) : ℝ)) ^ 2 ≤
            (1 / ((p + 1 : ℕ) : ℝ)) ^ 2 := by
          push_cast
          have h1 : (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) + 1))) ^ 2 =
              1 / ((p : ℝ) * ((p : ℝ) + 1) ^ 2) := by field_simp
          rw [h1, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          nlinarith
        exact le_trans hcs (le_trans (mul_le_mul_of_nonneg_left hnorm_sq (le_of_lt hp_pos)) hstep)
      have hdiff_le : ∑ j : Fin p, (y j - cBar j) ≤ 1 / ((p + 1 : ℕ) : ℝ) := by
        nlinarith [div_nonneg zero_le_one (le_of_lt hp1_pos)]
      have hsum_cBar : ∑ j : Fin p, cBar j = (p : ℝ) / ((p + 1 : ℕ) : ℝ) := by
        simp [cBar, div_eq_mul_inv]
      rw [Finset.sum_sub_distrib, hsum_cBar] at hdiff_le
      have hfrac : (p : ℝ) / ((p + 1 : ℕ) : ℝ) + 1 / ((p + 1 : ℕ) : ℝ) = 1 := by
        push_cast; field_simp
      linarith
    -- Write `v 0 + A *ᵥ y` as a convex combination of `v 0, v 1, ..., v p`!
    let lam : Fin (p + 1) → ℝ := Fin.cons (1 - ∑ j : Fin p, y j) y
    have hlam_nn : ∀ k ∈ (Finset.univ : Finset (Fin (p + 1))), 0 ≤ lam k := by
      intro k _
      refine Fin.cases ?_ (fun j => ?_) k
      · dsimp only [lam]; simp only [Fin.cons_zero]; linarith
      · dsimp only [lam]; simp only [Fin.cons_succ]; exact hy_nn j
    have hlam_sum : ∑ k : Fin (p + 1), lam k = 1 := by
      rw [Fin.sum_univ_succ]; dsimp only [lam]; simp
    have hcomb : v 0 + A.mulVec y = fun r => ∑ k : Fin (p + 1), lam k * v k r := by
      ext r
      rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      dsimp only [lam, A, simplexMatrix]
      simp only [Fin.cons_zero, Fin.cons_succ, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ x : Fin p, v x.succ r * y x = ∑ x : Fin p, y x * v x.succ r :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have h2 : ∑ x : Fin p, v 0 r * y x = (∑ x : Fin p, y x) * v 0 r := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [h1, h2]; ring
    rw [hcomb]
    exact inPolyhedron_convex_sum hlam_nn hlam_sum fun k _ => (hv k).1
  -- Step 5: Barycenter identity!
  have hbary : v 0 + A.mulVec cBar = fun r => (∑ k : Fin (p + 1), v k r) / ((p + 1 : ℕ) : ℝ) := by
    ext r
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    dsimp only [A, simplexMatrix, cBar]
    simp only [Matrix.of_apply]
    have hsum : ∑ j : Fin p, (v j.succ r - v 0 r) * (1 / ((p + 1 : ℕ) : ℝ)) =
        (∑ j : Fin p, v j.succ r) / ((p + 1 : ℕ) : ℝ) -
        ((p : ℝ) * v 0 r) / ((p + 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hp1_ne]; ring
  have hT_bary : A⁻¹.mulVec ((v 0 + A.mulVec cBar) - v 0) = cBar := by
    rw [add_sub_cancel_left, Matrix.mulVec_mulVec, hA_inv_mul, Matrix.one_mulVec]
  exact ⟨fun x hx => ⟨hpoly_box x hx, houter x hx⟩, hinner, hbary, hT_bary⟩

end

end Papers.arxiv_2312_01804
