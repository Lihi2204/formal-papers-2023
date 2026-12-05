module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.KernelDensity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import PaperLib.Combinatorics.DenseGraphLimits.FiniteRankKernel
import PaperLib.Combinatorics.DenseGraphLimits.KernelOperations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Algebraic, Graph-Theoretic, and Step-Kernel Helpers for Key Kernels

Reusable building blocks for the clique-favoring symmetric kernels on `(I, volume)`:
1. **Finite-step kernels** (`sym2Eval`, `finiteStepKernel`): pullback step kernels via
   `SymmKernel.ofMatrix`/`SymmKernel.comap` and `TauCeti.unitInterval.cellFin`, and finite-sum
   evaluation of `kernelHomDensity`.
2. **Non-clique graph combinatorics**: nonemptiness, edge existence, and `4 ≤ #G.edgeFinset` for
   non-cliques with minimum degree at least `2`.
3. **Matrix rank and kernel cardinality**: symmetric rank-one rigidity
   (`exists_ne_zero_entry_of_rank_le_one`), congruence rank preservation, and `card_ker_mulVecLin`.
4. **Edge-incidence bilinear sums**: reducing edge sums of `B (x a + x b) (y a + y b)` to vertex
   matrix-vector products.
5. **Small-clique kernel (`z = 3`)**: the rank-one constant `-1 / 2` kernel `threeCliqueKernel`
   via `SymmKernel.rankOne` and `t(K_3, U_3) + |t(G, U_3)| < 0`.

## Main declarations

- `sym2Eval`, `finiteStepKernel`, `kernelHomDensity_finiteStepKernel`
- `ne_top_iff_not_isClique_univ`, `exists_not_adj_of_ne_top`, `nonempty_of_ne_top`,
  `two_le_degree_of_two_le_natCard`, `forall_two_le_natCard_neighborSet_iff`,
  `ne_bot_of_ne_top_of_two_le_degree`, `four_le_card_edgeFinset_of_ne_top_of_two_le_degree`
- `exists_ne_zero_entry_of_rank_le_one`, `rank_eq_card_filter_diag_of_congr`, `card_ker_mulVecLin`
- `sum_edgeFinset_bilin_eval`, `sum_edgeFinset_ite_mem_eq_nat`
- `threeCliqueKernel`, `threeCliqueKernel_mem_Icc`, `kernelHomDensity_threeCliqueKernel`,
  `kernelHomDensity_top_three_threeCliqueKernel`, `abs_kernelHomDensity_threeCliqueKernel_le`,
  `exists_threeCliqueKernel_lt_zero`

## Source correspondence

- `main.tex`: Case `z = 3` (`threeCliqueKernel`) and shared step-kernel / rank-1 helpers.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.DenseGraphLimits

open scoped Matrix unitInterval

namespace Papers.arxiv_2306_13014

/-! ### 1. Finite-step symmetric kernels on `(I, volume)` -/

section StepKernels

/-- Orientation-free evaluation of a symmetric function `u : V → V → ℝ` on an unordered pair
`e : Sym2 W` at a vertex assignment `x : W → V`. -/
def sym2Eval {V W : Type*} (u : V → V → ℝ) (hu : ∀ a b, u a b = u b a) (x : W → V)
    (e : Sym2 W) : ℝ :=
  Sym2.lift ⟨fun a b ↦ u (x a) (x b), fun a b ↦ hu (x a) (x b)⟩ e

/-- Definitional formula for `sym2Eval`. -/
theorem sym2Eval_def {V W : Type*} (u : V → V → ℝ) (hu : ∀ a b, u a b = u b a) (x : W → V)
    (e : Sym2 W) :
    sym2Eval u hu x e = Sym2.lift ⟨fun a b ↦ u (x a) (x b), fun a b ↦ hu (x a) (x b)⟩ e := by
  unfold sym2Eval
  rfl

/-- Evaluating `sym2Eval` on `s(a, b)`. -/
@[simp, grind =]
theorem sym2Eval_mk {V W : Type*} (u : V → V → ℝ) (hu : ∀ a b, u a b = u b a) (x : W → V)
    (a b : W) : sym2Eval u hu x s(a, b) = u (x a) (x b) := by
  unfold sym2Eval
  rfl

/-- The step symmetric kernel on `(I, volume)` obtained by partitioning `[0, 1]` into
`Fintype.card V` equal intervals, identifying them with `V` via `Fintype.equivFin V`, and pulling
back a symmetric matrix `u : V → V → ℝ` via `SymmKernel.ofMatrix` and `SymmKernel.comap`. -/
def finiteStepKernel (V : Type*) [Fintype V] [Nonempty V] (u : V → V → ℝ)
    (hu : ∀ a b, u a b = u b a) : SymmKernel I (volume : Measure I) :=
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let eV := (Fintype.equivFin V).symm
  (SymmKernel.ofMatrix
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (Fintype.card V))))
    (fun i j ↦ u (eV i) (eV j)) (fun i j ↦ hu (eV i) (eV j))).comap
    (TauCeti.unitInterval.cellFin (Fintype.card V))
    TauCeti.unitInterval.measurable_cellFin (volume : Measure I)

/-- Definitional formula for `finiteStepKernel`. -/
theorem finiteStepKernel_def (V : Type*) [Fintype V] [Nonempty V] (u : V → V → ℝ)
    (hu : ∀ a b, u a b = u b a) (x y : I) :
    finiteStepKernel V u hu x y =
      u ((Fintype.equivFin V).symm
          (@TauCeti.unitInterval.cellFin (Fintype.card V) ⟨Fintype.card_ne_zero⟩ x))
        ((Fintype.equivFin V).symm
          (@TauCeti.unitInterval.cellFin (Fintype.card V) ⟨Fintype.card_ne_zero⟩ y)) := by
  rw [finiteStepKernel, SymmKernel.comap_apply, SymmKernel.ofMatrix_apply]

/-- Evaluating `finiteStepKernel` at `(x, y)`. -/
@[simp, grind =]
theorem finiteStepKernel_apply (V : Type*) [Fintype V] [Nonempty V] (u : V → V → ℝ)
    (hu : ∀ a b, u a b = u b a) (x y : I) :
    finiteStepKernel V u hu x y =
      u ((Fintype.equivFin V).symm
          (@TauCeti.unitInterval.cellFin (Fintype.card V) ⟨Fintype.card_ne_zero⟩ x))
        ((Fintype.equivFin V).symm
          (@TauCeti.unitInterval.cellFin (Fintype.card V) ⟨Fintype.card_ne_zero⟩ y)) :=
  finiteStepKernel_def V u hu x y

/-- If `u` takes values in `[-1, 1]`, then so does `finiteStepKernel V u hu`. -/
theorem finiteStepKernel_mem_Icc (V : Type*) [Fintype V] [Nonempty V] (u : V → V → ℝ)
    (hu : ∀ a b, u a b = u b a) (hIcc : ∀ a b, u a b ∈ Set.Icc (-1 : ℝ) 1) (x y : I) :
    finiteStepKernel V u hu x y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [finiteStepKernel_apply]
  exact hIcc _ _

/-- The homomorphism density of a finite graph `G` in `finiteStepKernel V u hu` equals the
normalized finite sum of edge products over all vertex colorings `W → V`. -/
theorem kernelHomDensity_finiteStepKernel {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (u : V → V → ℝ)
    (hu : ∀ a b, u a b = u b a) :
    kernelHomDensity G (finiteStepKernel V u hu) =
      ((Fintype.card V : ℝ) ^ Fintype.card W)⁻¹ *
        ∑ x : W → V, ∏ e ∈ G.edgeFinset, sym2Eval u hu x e := by
  rw [kernelHomDensity_def]
  let m := Fintype.card V
  have hm : 0 < m := Fintype.card_pos
  let _ : NeZero m := ⟨Fintype.card_ne_zero⟩
  let eV := (Fintype.equivFin V).symm
  let F : (W → ℕ) → ℝ := fun g ↦
    ∏ e ∈ G.edgeFinset, sym2Eval u hu (fun v ↦ eV ⟨g v % m, Nat.mod_lt (g v) hm⟩) e
  have hpoint : ∀ x : W → I,
      (∏ e ∈ G.edgeFinset, (finiteStepKernel V u hu).edgeFactor x e) =
        F (fun v ↦ TauCeti.unitInterval.cellIdx m (x v)) := by
    intro x
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hmod (y : I) :
          (⟨TauCeti.unitInterval.cellIdx m y % m,
              Nat.mod_lt (TauCeti.unitInterval.cellIdx m y) hm⟩ : Fin m) =
            @TauCeti.unitInterval.cellFin m ⟨Fintype.card_ne_zero⟩ y :=
        Fin.ext (by
          rw [TauCeti.unitInterval.coe_cellFin]
          simp only [Nat.mod_eq_of_lt (TauCeti.unitInterval.cellIdx_lt hm y)])
      simp only [SymmKernel.edgeFactor_mk, finiteStepKernel_apply, sym2Eval_mk]
      rw [hmod (x a), hmod (x b)]
  simp_rw [hpoint]
  rw [TauCeti.unitInterval.integral_pi_comp_cellIdx_eq_inv_smul_sum hm F, smul_eq_mul]
  congr 1
  have hfin : (∑ ψ : W → Fin m, F (fun v ↦ (ψ v : ℕ))) =
      ∑ ψ : W → Fin m, ∏ e ∈ G.edgeFinset, sym2Eval u hu (fun v ↦ eV (ψ v)) e := by
    refine Finset.sum_congr rfl fun ψ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hmod (v : W) : (⟨(ψ v : ℕ) % m, Nat.mod_lt (ψ v : ℕ) hm⟩ : Fin m) = ψ v :=
        Fin.ext (Nat.mod_eq_of_lt (ψ v).isLt)
      simp only [sym2Eval_mk]
      rw [hmod a, hmod b]
  have hpi :
      (∑ ψ : W → Fin m, ∏ e ∈ G.edgeFinset, sym2Eval u hu (fun v ↦ eV (ψ v)) e) =
        ∑ x : W → V, ∏ e ∈ G.edgeFinset, sym2Eval u hu x e :=
    Fintype.sum_equiv (Equiv.piCongrRight fun _ : W ↦ eV) _ _ fun _ ↦ rfl
  convert hfin.trans hpi

end StepKernels

/-! ### 2. Graph combinatorics for non-cliques with minimum degree at least 2 -/

section GraphCombinatorics

/-- A simple graph `G` is not the complete graph `⊤` iff `Set.univ` is not a clique for `G`. -/
theorem ne_top_iff_not_isClique_univ {W : Type*} (G : SimpleGraph W) :
    G ≠ ⊤ ↔ ¬ G.IsClique Set.univ := by
  rw [SimpleGraph.isClique_iff, not_iff_not]
  refine ⟨?_, fun h ↦ by ext a b; exact ⟨fun hab ↦ hab.ne,
    fun hab ↦ h (mem_univ a) (mem_univ b) hab⟩⟩
  rintro rfl a _ b _ hab
  simp [hab]

/-- A non-complete graph `G ≠ ⊤` has two distinct non-adjacent vertices. -/
theorem exists_not_adj_of_ne_top {W : Type*} {G : SimpleGraph W} (hG : G ≠ ⊤) :
    ∃ a b : W, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra h
  push Not at h
  exact hG (by ext a b; exact ⟨fun hab ↦ hab.ne, fun hab ↦ h a b hab⟩)

/-- Any vertex type carrying a non-complete graph `G ≠ ⊤` is nonempty. -/
theorem nonempty_of_ne_top {W : Type*} {G : SimpleGraph W} (hG : G ≠ ⊤) : Nonempty W :=
  let ⟨a, _⟩ := exists_not_adj_of_ne_top hG; ⟨a⟩

/-- Converting `2 ≤ Nat.card (G.neighborSet v)` to `2 ≤ G.degree v`. -/
theorem two_le_degree_of_two_le_natCard {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (v : W) :
    2 ≤ G.degree v := by
  rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact hdeg v

/-- Equivalently, `2 ≤ Nat.card (G.neighborSet v)` holds for all `v` iff `2 ≤ G.degree v` holds
for all `v`. -/
theorem forall_two_le_natCard_neighborSet_iff {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] :
    (∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) ↔ ∀ v : W, 2 ≤ G.degree v := by
  refine ⟨fun h v ↦ two_le_degree_of_two_le_natCard G h v, fun h v ↦ ?_⟩
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  exact h v

/-- A non-clique graph with minimum degree at least `2` is nonempty-edged (`G ≠ ⊥`). -/
theorem ne_bot_of_ne_top_of_two_le_degree {W : Type*} {G : SimpleGraph W}
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤) : G ≠ ⊥ := by
  obtain ⟨a⟩ := nonempty_of_ne_top hG
  have hpos : 0 < Nat.card (G.neighborSet a) := lt_of_lt_of_le (by norm_num) (hdeg a)
  obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  rintro rfl
  simp at hb

/-- A non-clique graph with minimum degree at least `2` has at least `4` vertices and at least `4`
edges. -/
theorem four_le_card_edgeFinset_of_ne_top_of_two_le_degree {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤) :
    4 ≤ Fintype.card W ∧ 4 ≤ G.edgeFinset.card := by
  classical
  obtain ⟨a, b, hab, hnadj⟩ := exists_not_adj_of_ne_top hG
  have ha_mem : a ∉ insert b (G.neighborFinset a) := by
    simp [hab, G.notMem_neighborFinset_self a]
  have hb_mem : b ∉ G.neighborFinset a := by
    simpa [SimpleGraph.mem_neighborFinset] using hnadj
  have hcardW : 4 ≤ Fintype.card W := by
    have hle := Finset.card_le_univ (insert a (insert b (G.neighborFinset a)))
    rw [Finset.card_insert_of_notMem ha_mem, Finset.card_insert_of_notMem hb_mem,
      G.card_neighborFinset_eq_degree] at hle
    have ha_deg : 2 ≤ G.degree a := two_le_degree_of_two_le_natCard G hdeg a
    omega
  have hshake := G.sum_degrees_eq_twice_card_edges
  have hsum : 2 * Fintype.card W ≤ ∑ v : W, G.degree v := by
    calc 2 * Fintype.card W
        = ∑ _v : W, 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v : W, G.degree v :=
          Finset.sum_le_sum fun v _ ↦ two_le_degree_of_two_le_natCard G hdeg v
  exact ⟨hcardW, by omega⟩

end GraphCombinatorics

/-! ### 3. Symmetric rank-1 matrix rigidity and finite-field kernel cardinality -/

section MatrixRank

/-- Over any field, if a symmetric matrix `M` on a nonempty finite index type has rank at most `1`
and no zero row, then every entry of `M` is nonzero. -/
theorem exists_ne_zero_entry_of_rank_le_one {K W : Type*} [Field K] [Fintype W] [Nonempty W]
    {M : Matrix W W K} (hM : M.IsSymm) (hrow : ∀ i : W, ∃ j : W, M i j ≠ 0)
    (hrk : M.rank ≤ 1) : ∀ i j : W, M i j ≠ 0 := by
  classical
  have hsymm (a b : W) : M a b = M b a := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hM b) a
  have hcol_mem (j : W) : M.col j ∈ LinearMap.range M.mulVecLin := by
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec_single]
  have hcol_ne (j : W) : M.col j ≠ 0 := by
    obtain ⟨i, hij⟩ := hrow j
    intro h0
    have hji : M i j = 0 := congrFun h0 i
    rw [hsymm i j] at hji
    exact hij hji
  have hspan_col (u : W) :
      Submodule.span K ({M.col u} : Set (W → K)) = LinearMap.range M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hcol_mem u))) ?_
    rw [finrank_span_singleton (hcol_ne u)]
    exact hrk
  have hmul_col (u j : W) : ∃ c : K, c ≠ 0 ∧ c • M.col u = M.col j := by
    have hmem : M.col j ∈ Submodule.span K ({M.col u} : Set (W → K)) := by
      rw [hspan_col u]; exact hcol_mem j
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    refine ⟨c, ?_, hc⟩
    rintro rfl
    rw [zero_smul] at hc
    exact hcol_ne j hc.symm
  let i₀ : W := Classical.arbitrary W
  obtain ⟨r, hr⟩ : ∃ r : W, M r i₀ ≠ 0 := by
    obtain ⟨r, hr⟩ := hrow i₀; rw [hsymm i₀ r] at hr; exact ⟨r, hr⟩
  have hrow_r (j : W) : M r j ≠ 0 := by
    obtain ⟨c, hc0, hc⟩ := hmul_col i₀ j
    have hrc : c * M r i₀ = M r j := congrFun hc r
    rw [← hrc]; exact mul_ne_zero hc0 hr
  have hcol_r (i : W) : M i r ≠ 0 := by rw [hsymm i r]; exact hrow_r i
  intro i j
  obtain ⟨d, hd0, hd⟩ := hmul_col r j
  have hdi : d * M i r = M i j := congrFun hd i
  rw [← hdi]
  exact mul_ne_zero hd0 (hcol_r i)

/-- Under congruence `Cᵀ * M * C = Matrix.diagonal d` with `IsUnit C`, the number of nonzero
diagonal entries of `d` equals `M.rank`. -/
theorem rank_eq_card_filter_diag_of_congr {K W : Type*} [Field K] [Fintype W] [DecidableEq W]
    [DecidableEq K] {M C : Matrix W W K} {d : W → K} (hC : IsUnit C)
    (hdiag : Cᵀ * M * C = Matrix.diagonal d) :
    (Finset.univ.filter fun i : W ↦ d i ≠ 0).card = M.rank := by
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hdetT : IsUnit Cᵀ.det := by simpa only [Matrix.det_transpose] using hdet
  have hrank : (Matrix.diagonal d).rank = M.rank := by
    rw [← hdiag, Matrix.rank_mul_eq_left_of_isUnit_det C (Cᵀ * M) hdet,
      Matrix.rank_mul_eq_right_of_isUnit_det Cᵀ M hdetT]
  rw [← hrank, Matrix.rank_diagonal, Fintype.card_subtype]

/-- Over a finite field `K`, the kernel of `M.mulVecLin` has cardinality
`Fintype.card K ^ (Fintype.card W - M.rank)`. -/
theorem card_ker_mulVecLin {K W : Type*} [Field K] [Fintype K] [Fintype W]
    (M : Matrix W W K) [Fintype (LinearMap.ker M.mulVecLin)] :
    Fintype.card (LinearMap.ker M.mulVecLin) = Fintype.card K ^ (Fintype.card W - M.rank) := by
  let b := Module.finBasis K (LinearMap.ker M.mulVecLin)
  have hcard : Fintype.card (LinearMap.ker M.mulVecLin) =
      Fintype.card K ^ Module.finrank K (LinearMap.ker M.mulVecLin) := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hrn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at hrn
  rw [hcard, show Module.finrank K (LinearMap.ker M.mulVecLin) = Fintype.card W - M.rank by omega]

end MatrixRank

/-! ### 4. Edge-incidence bilinear identity -/

section EdgeBilinear

private theorem sym2_mem_and_mem_iff_eq {W : Type*} {u v : W} (huv : u ≠ v) (e : Sym2 W) :
    (u ∈ e ∧ v ∈ e) ↔ e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl⟩
      · exact (huv rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (huv rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · exact ⟨Or.inr rfl, Or.inl rfl⟩

/-- Rewriting an edge-weighted sum of `B (x a + x b) (y a + y b)` as a double vertex sum weighted
by incidence counts. -/
theorem sum_edgeFinset_bilin_eval {W M R : Type*} [Fintype W] [DecidableEq W] [CommRing R]
    [AddCommGroup M] (G : SimpleGraph W) [DecidableRel G.Adj] (B : M → M → R)
    (hB_add_left : ∀ m₁ m₂ n : M, B (m₁ + m₂) n = B m₁ n + B m₂ n)
    (hB_add_right : ∀ m n₁ n₂ : M, B m (n₁ + n₂) = B m n₁ + B m n₂)
    (w : Sym2 W → R) (x y : W → M) :
    (∑ e ∈ G.edgeFinset,
        w e * Sym2.lift ⟨fun a b ↦ B (x a + x b) (y a + y b),
          fun a b ↦ by dsimp only; rw [add_comm (x a) (x b), add_comm (y a) (y b)]⟩ e) =
      ∑ u : W, ∑ v : W,
        (∑ e ∈ G.edgeFinset, if u ∈ e ∧ v ∈ e then w e else 0) * B (x u) (y v) := by
  have hedge (e : Sym2 W) (he : e ∈ G.edgeFinset) :
      w e * Sym2.lift ⟨fun a b ↦ B (x a + x b) (y a + y b),
        fun a b ↦ by dsimp only; rw [add_comm (x a) (x b), add_comm (y a) (y b)]⟩ e =
        ∑ u : W, ∑ v : W, (if u ∈ e ∧ v ∈ e then w e else 0) * B (x u) (y v) := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp he)
      have hsub (f : W → R) :
          (∑ u : W, if u ∈ s(a, b) then f u else 0) = f a + f b := by
        rw [← Finset.sum_filter]
        have hflt : (Finset.univ.filter fun u : W ↦ u ∈ s(a, b)) = {a, b} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
            Finset.mem_insert, Finset.mem_singleton]
        rw [hflt, Finset.sum_pair hab]
      have hterm (u : W) :
          (∑ v : W, (if u ∈ s(a, b) ∧ v ∈ s(a, b) then w s(a, b) else 0) * B (x u) (y v)) =
            if u ∈ s(a, b) then w s(a, b) * (B (x u) (y a) + B (x u) (y b)) else 0 := by
        by_cases hu : u ∈ s(a, b)
        · simp only [hu, true_and, ite_true]
          have hv := hsub (fun v ↦ w s(a, b) * B (x u) (y v))
          have hv' : (∑ v : W, (if v ∈ s(a, b) then w s(a, b) else 0) * B (x u) (y v)) =
              w s(a, b) * B (x u) (y a) + w s(a, b) * B (x u) (y b) := by
            refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hv
            split_ifs <;> simp
          rw [hv', mul_add]
        · simp [hu]
      simp_rw [hterm]
      rw [hsub fun u ↦ w s(a, b) * (B (x u) (y a) + B (x u) (y b))]
      simp only [Sym2.lift_mk, hB_add_left, hB_add_right]
      ring
  calc (∑ e ∈ G.edgeFinset,
          w e * Sym2.lift ⟨fun a b ↦ B (x a + x b) (y a + y b),
            fun a b ↦ by dsimp only; rw [add_comm (x a) (x b), add_comm (y a) (y b)]⟩ e)
      = ∑ e ∈ G.edgeFinset, ∑ u : W, ∑ v : W,
          (if u ∈ e ∧ v ∈ e then w e else 0) * B (x u) (y v) :=
        Finset.sum_congr rfl fun e he ↦ hedge e he
    _ = ∑ u : W, ∑ v : W, ∑ e ∈ G.edgeFinset,
          (if u ∈ e ∧ v ∈ e then w e else 0) * B (x u) (y v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ u : W, ∑ v : W,
          (∑ e ∈ G.edgeFinset, if u ∈ e ∧ v ∈ e then w e else 0) * B (x u) (y v) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_mul]

/-- The unweighted incidence count over `G.edgeFinset` equals `G.degree u` on the diagonal `u = v`
and `1` (resp. `0`) off the diagonal according to `G.Adj u v`. -/
theorem sum_edgeFinset_ite_mem_eq_nat {W R : Type*} [Fintype W] [DecidableEq W] [Semiring R]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u v : W) :
    (∑ e ∈ G.edgeFinset, if u ∈ e ∧ v ∈ e then (1 : R) else 0) =
      if u = v then (G.degree u : R) else if G.Adj u v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    simp only [and_self, ite_true, Finset.sum_boole]
    rw [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]
  · simp only [huv, ite_false]
    have hfilt : (∑ e ∈ G.edgeFinset, if u ∈ e ∧ v ∈ e then (1 : R) else 0) =
        ∑ e ∈ G.edgeFinset, if e = s(u, v) then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [sym2_mem_and_mem_iff_eq huv e]
    rw [hfilt, Finset.sum_ite_eq']
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]

end EdgeBilinear

/-! ### 5. Case `z = 3` (constant `-1/2` kernel) -/

section CaseThree

/-- Constant symmetric kernel `U_3 ≡ -1/2` on `I × I`, realized via `SymmKernel.rankOne`. -/
def threeCliqueKernel : SymmKernel I (volume : Measure I) :=
  SymmKernel.rankOne (volume : Measure I) (-(1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ))
    measurable_const ⟨1, fun _ ↦ by norm_num⟩

/-- Pointwise evaluation of `threeCliqueKernel`. -/
@[simp, grind =]
theorem threeCliqueKernel_apply (x y : I) : threeCliqueKernel x y = -(1 / 2 : ℝ) := by
  rw [threeCliqueKernel, SymmKernel.rankOne_apply, mul_one, mul_one]

/-- Underlying-function characterization of `threeCliqueKernel`. -/
theorem threeCliqueKernel_def : ⇑threeCliqueKernel = fun _ _ : I ↦ -(1 / 2 : ℝ) := by
  ext x y
  exact threeCliqueKernel_apply x y

/-- `threeCliqueKernel` takes values in `[-1, 1]`. -/
theorem threeCliqueKernel_mem_Icc (x y : I) :
    threeCliqueKernel x y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [threeCliqueKernel_apply]
  norm_num

/-- The homomorphism density of a finite graph `G` in `threeCliqueKernel` is
`(-1 / 2) ^ #G.edgeFinset`. -/
theorem kernelHomDensity_threeCliqueKernel {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] :
    kernelHomDensity G threeCliqueKernel = (-(1 / 2 : ℝ)) ^ G.edgeFinset.card := by
  rw [kernelHomDensity_def]
  have hprod : ∀ x : W → I,
      (∏ e ∈ G.edgeFinset, threeCliqueKernel.edgeFactor x e) =
        (-(1 / 2 : ℝ)) ^ G.edgeFinset.card := by
    intro x
    refine (Finset.prod_congr rfl fun e _ ↦ ?_).trans (Finset.prod_const _)
    induction e using Sym2.ind with | _ a b => simp
  simp_rw [hprod, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The `K_3` density of `threeCliqueKernel` is `-1/8`. -/
theorem kernelHomDensity_top_three_threeCliqueKernel :
    kernelHomDensity (⊤ : SimpleGraph (Fin 3)) threeCliqueKernel = -(1 / 8 : ℝ) := by
  classical
  rw [kernelHomDensity_threeCliqueKernel, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]
  norm_num

/-- Every non-clique graph `G` with minimum degree at least `2` satisfies
`|t(G, threeCliqueKernel)| ≤ 1/16`. -/
theorem abs_kernelHomDensity_threeCliqueKernel_le {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤) :
    |kernelHomDensity G threeCliqueKernel| ≤ (1 / 16 : ℝ) := by
  classical
  rw [kernelHomDensity_threeCliqueKernel, abs_pow, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h4 := (four_le_card_edgeFinset_of_ne_top_of_two_le_degree G hdeg hG).2
  calc ((1 / 2 : ℝ) ^ G.edgeFinset.card)
      ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
    _ = 1 / 16 := by norm_num

/-- `threeCliqueKernel` satisfies `t(K_3, U) + |t(G, U)| < 0` simultaneously for all non-clique
graphs `G` with minimum degree at least `2`. -/
theorem exists_threeCliqueKernel_lt_zero {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hdeg : ∀ v : W, 2 ≤ Nat.card (G.neighborSet v)) (hG : G ≠ ⊤) :
    kernelHomDensity (⊤ : SimpleGraph (Fin 3)) threeCliqueKernel +
      |kernelHomDensity G threeCliqueKernel| < 0 := by
  linarith [kernelHomDensity_top_three_threeCliqueKernel,
    abs_kernelHomDensity_threeCliqueKernel_le G hdeg hG]

end CaseThree

end Papers.arxiv_2306_13014
