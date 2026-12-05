module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2312_03906.CorrelationDecay

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Obstacles to Interpolation and Unrestricted Correlation Decay

Formalizes the two algorithmic obstacles discussed in Gamarnik--Smedira (`arXiv:2312.03906v1`):

1. **Interpolation method obstruction (`main.tex:280--285`)**: On the singleton graph, the
   discretized partition polynomial $p_N(z) = \sum_{k=0}^N z^k$ has roots
   $e^{2\pi i k / (N + 1)}$ ($1 \le k \le N$) accumulating at $z = 1$, obstructing any fixed
   zero-free connected region containing $1$.
2. **Failure of $\ell^1$-gradient contraction and Jacobian operator norm at $\alpha = 0$
   (`sections/obstacles.tex`)**: On an explicit 13-vertex depth-2 tree of maximum degree $4$ at
   $\alpha = 0, N = 1$, every child coordinate marginal equals $(4/5, 1/5)$ independently of prior
   coordinates, yielding $\|\nabla f_{0,0}(\mathbf{x})\|_1 = 1135360 / 776161 > 1$, and the
   tree-symmetric recursion map $f$ at $(4/5, 1/5)$ has Fréchet derivative satisfying
   $\|Df(4/5, 1/5)(1, -1)\| = \frac{800000}{776161}\|(1, -1)\| > \|(1, -1)\|$ and hence
   $\|Df(4/5, 1/5)\| > 1$.

## Source correspondence

- `main.tex` (lines 280--285): singleton interpolation polynomial
  and accumulating roots around $1$.
- `sections/obstacles.tex` (lines 5--11): gradient $\ell^1$
  norm exceeding $1$ and symmetric Jacobian operator norm exceeding $1$ at $\alpha = 0$.
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Interpolation Method Obstruction on a Singleton Graph -/

section InterpolationObstruction

/-- Partition polynomial $p_N(z) = \sum_{k=0}^N z^k$ of the discretized singleton graph. -/
def singletonPartitionPoly (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), z ^ k

lemma singletonPartitionPoly_def (N : ℕ) (z : ℂ) :
    singletonPartitionPoly N z = ∑ k ∈ Finset.range (N + 1), z ^ k := by rfl

@[simp]
lemma singletonPartitionPoly_one (N : ℕ) : singletonPartitionPoly N 1 = (N : ℂ) + 1 := by
  simp [singletonPartitionPoly_def]

/-- Partition function of the singleton graph with $M = N$ and unconstrained vertex equals
$N + 1$. -/
theorem partitionFn_singleton_eq (N : ℕ) :
    partitionFn (⊥ : SimpleGraph (Fin 1)) Finset.univ N N (fun _ ↦ none) = N + 1 := by
  rw [partitionFn_def, ← Finset.card_range (N + 1)]
  refine Finset.card_nbij' (fun x ↦ x 0) (fun k _ ↦ k) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx
    exact Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hx.1 0 (Finset.mem_univ 0))))
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
    refine ⟨fun _ _ ↦ Nat.lt_succ_iff.mp hk, fun v hv ↦ absurd (Finset.mem_univ v) hv,
      fun _ _ _ _ hadj ↦ by simp at hadj, fun _ _ _ hc ↦ by cases hc⟩
  · intro x _; ext i; fin_cases i; rfl
  · intro _ _; rfl

theorem singletonPartitionPoly_one_eq_partitionFn (N : ℕ) :
    singletonPartitionPoly N 1 =
      (partitionFn (⊥ : SimpleGraph (Fin 1)) Finset.univ N N (fun _ ↦ none) : ℂ) := by
  rw [singletonPartitionPoly_one, partitionFn_singleton_eq]
  push_cast
  rfl

/-- Root $e^{2\pi i k / (N + 1)}$ of the singleton partition polynomial. -/
noncomputable def interpolationObstructionRoot (N k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((N : ℂ) + 1))

lemma interpolationObstructionRoot_def (N k : ℕ) :
    interpolationObstructionRoot N k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((N : ℂ) + 1)) := by rfl

lemma interpolationObstructionRoot_pow (N k : ℕ) :
    interpolationObstructionRoot N k ^ (N + 1) = 1 := by
  rw [interpolationObstructionRoot_def, ← Complex.exp_nat_mul]
  have hne : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_pos N).ne'
  have heq :
      ((N + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / ((N : ℂ) + 1)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hne]
  rw [heq, Complex.exp_nat_mul_two_pi_mul_I]

/-- For $1 \le k \le N$, $e^{2\pi i k / (N + 1)} \ne 1$. -/
theorem interpolationObstructionRoot_ne_one {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    interpolationObstructionRoot N k ≠ 1 := by
  rw [interpolationObstructionRoot_def]
  have heq :
      2 * Real.pi * Complex.I * (k : ℂ) / ((N : ℂ) + 1) =
        2 * Real.pi * Complex.I * (k : ℂ) / ((Nat.succ N : ℕ) : ℂ) := by
    push_cast; rfl
  intro h
  rw [heq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (Nat.succ_ne_zero N)] at h
  exact Nat.not_dvd_of_pos_of_lt hk1 (Nat.lt_succ_of_le hkN) h

/-- Every root $e^{2\pi i k / (N + 1)}$ with $1 \le k \le N$ is a zero of
`singletonPartitionPoly N`. -/
theorem singletonPartitionPoly_interpolationObstructionRoot
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    singletonPartitionPoly N (interpolationObstructionRoot N k) = 0 := by
  have hmul :
      singletonPartitionPoly N (interpolationObstructionRoot N k) *
          (interpolationObstructionRoot N k - 1) =
        interpolationObstructionRoot N k ^ (N + 1) - 1 := by
    rw [singletonPartitionPoly_def]
    exact geom_sum_mul _ (N + 1)
  rw [interpolationObstructionRoot_pow, sub_self, mul_eq_zero] at hmul
  exact hmul.resolve_right (sub_ne_zero.mpr (interpolationObstructionRoot_ne_one hk1 hkN))

/-- The roots $e^{2\pi i / (N + 1)}$ converge to $1$ as $N \to \infty$, obstructing any fixed
zero-free region containing $1$. -/
theorem tendsto_interpolationObstructionRoot_one :
    Filter.Tendsto (fun N : ℕ ↦ interpolationObstructionRoot N 1) Filter.atTop (nhds 1) := by
  have hnat : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hinvC :
      Filter.Tendsto (fun N : ℕ ↦ ((N : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hinv
  have harg :
      Filter.Tendsto
        (fun N : ℕ ↦ 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((N : ℂ) + 1))
        Filter.atTop (nhds 0) := by
    have heq :
        (fun N : ℕ ↦ 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((N : ℂ) + 1)) =
          fun N : ℕ ↦ (2 * Real.pi * Complex.I) * ((N : ℂ) + 1)⁻¹ := by
      funext N
      push_cast
      rw [mul_one, div_eq_mul_inv]
    rw [heq]
    simpa only [mul_zero] using tendsto_const_nhds.mul hinvC
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp harg
  simpa only [interpolationObstructionRoot_def, Function.comp_def, Complex.exp_zero] using hexp

end InterpolationObstruction

/-! ### 2. Depth-2 Tree Counterexample and $\ell^1$-Gradient Exceeding $1$ at $\alpha = 0$ -/

section TreeObstacle

/-- Parent map on `Fin 13` defining the depth-2 tree with root `0`, four children `1..4`,
and two leaves per child (`5..12`). -/
def obstacleParent (v : Fin 13) : Fin 13 :=
  if v.1 ≤ 4 then 0 else ⟨(v.1 - 3) / 2, by omega⟩

lemma obstacleParent_def (v : Fin 13) :
    obstacleParent v = if v.1 ≤ 4 then 0 else ⟨(v.1 - 3) / 2, by omega⟩ := by rfl

private lemma obstacleParent_lt {v : Fin 13} (hv : v ≠ 0) :
    (obstacleParent v).1 < v.1 := by
  have hv0 : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
  rw [obstacleParent_def]
  split_ifs
  · omega
  · dsimp only; omega

/-- Explicit 13-vertex depth-2 tree: root `0` adjacent to `1, 2, 3, 4`, and each `i ∈ {1..4}`
adjacent to `2i + 3` and `2i + 4`. -/
def obstacleTree : SimpleGraph (Fin 13) where
  Adj u v := (u ≠ 0 ∧ obstacleParent u = v) ∨ (v ≠ 0 ∧ obstacleParent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩
    · have hlt := obstacleParent_lt hu
      omega
    · have hlt := obstacleParent_lt hu
      omega⟩

@[simp, grind =]
lemma obstacleTree_adj_iff (u v : Fin 13) :
    obstacleTree.Adj u v ↔
      (u ≠ 0 ∧ obstacleParent u = v) ∨ (v ≠ 0 ∧ obstacleParent v = u) := by rfl

instance instDecidableRelObstacleTreeAdj : DecidableRel obstacleTree.Adj :=
  fun u v ↦ decidable_of_iff
    ((u ≠ 0 ∧ obstacleParent u = v) ∨ (v ≠ 0 ∧ obstacleParent v = u))
    (obstacleTree_adj_iff u v).symm

/-- `obstacleTree` is a tree. -/
theorem obstacleTree_isTree : obstacleTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have hreach0 : ∀ w : Fin 13, obstacleTree.Reachable 0 w := by
      intro w
      by_cases hw0 : w = 0
      · subst hw0; exact SimpleGraph.Reachable.refl 0
      · by_cases hw4 : w.1 ≤ 4
        · refine SimpleGraph.Adj.reachable ?_
          exact (obstacleTree_adj_iff 0 w).mpr (Or.inr ⟨hw0, by simp [obstacleParent_def, hw4]⟩)
        · have hp0 : obstacleParent w ≠ 0 := by
            intro h; rw [obstacleParent_def, ite_eq_right hw4] at h
            have := congrArg Fin.val h; dsimp at this; omega
          have hp4 : (obstacleParent w).1 ≤ 4 := by
            rw [obstacleParent_def, ite_eq_right hw4]; dsimp; omega
          have h1 : obstacleTree.Adj 0 (obstacleParent w) :=
            (obstacleTree_adj_iff 0 _).mpr
              (Or.inr ⟨hp0, by rw [obstacleParent_def, ite_eq_left hp4]⟩)
          have h2 : obstacleTree.Adj (obstacleParent w) w :=
            (obstacleTree_adj_iff _ w).mpr (Or.inr ⟨hw0, rfl⟩)
          exact h1.reachable.trans h2.reachable
    exact (hreach0 u).symm.trans (hreach0 v)
  · let eEquiv : {v : Fin 13 // v ≠ 0} ≃ obstacleTree.edgeSet :=
      { toFun := fun v ↦
          ⟨s(v.1, obstacleParent v.1),
            (obstacleTree.mem_edgeSet).mpr ((obstacleTree_adj_iff _ _).mpr (Or.inl ⟨v.2, rfl⟩))⟩
        invFun := fun e ↦
          Classical.choose
            (show ∃ v : {v : Fin 13 // v ≠ 0}, s(v.1, obstacleParent v.1) = e.1 by
              obtain ⟨⟨a, b⟩, hab⟩ := e
              rw [SimpleGraph.mem_edgeSet, obstacleTree_adj_iff] at hab
              rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
              · exact ⟨⟨a, ha⟩, rfl⟩
              · exact ⟨⟨b, hb⟩, Sym2.eq_swap⟩)
        left_inv := fun v ↦ by
          have hinj : Function.Injective (fun w : {v : Fin 13 // v ≠ 0} ↦
              s(w.1, obstacleParent w.1)) := by
            intro w₁ w₂ hw
            rw [Sym2.eq_iff] at hw
            rcases hw with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact Subtype.ext h1
            · exfalso
              have hl1 := obstacleParent_lt w₁.2
              have hl2 := obstacleParent_lt w₂.2
              have e1 : w₁.1.1 = (obstacleParent w₂.1).1 := congrArg Fin.val h1
              have e2 : (obstacleParent w₁.1).1 = w₂.1.1 := congrArg Fin.val h2
              omega
          exact hinj (Classical.choose_spec
            (show ∃ w : {v : Fin 13 // v ≠ 0},
                s(w.1, obstacleParent w.1) = s(v.1, obstacleParent v.1) by exact ⟨v, rfl⟩))
        right_inv := fun e ↦ by
          apply Subtype.ext
          exact Classical.choose_spec
            (show ∃ v : {v : Fin 13 // v ≠ 0}, s(v.1, obstacleParent v.1) = e.1 by
              obtain ⟨⟨a, b⟩, hab⟩ := e
              rw [SimpleGraph.mem_edgeSet, obstacleTree_adj_iff] at hab
              rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
              · exact ⟨⟨a, ha⟩, rfl⟩
              · exact ⟨⟨b, hb⟩, Sym2.eq_swap⟩) }
    let fEquiv : {v : Fin 13 // v ≠ 0} ≃ Fin 12 :=
      { toFun := fun v ↦ ⟨v.1.1 - 1, by
          have hv0 : v.1.1 ≠ 0 := fun h ↦ v.2 (Fin.ext h)
          omega⟩
        invFun := fun k ↦ ⟨⟨k.1 + 1, by omega⟩, fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega⟩
        left_inv := fun v ↦ by
          apply Subtype.ext; apply Fin.ext
          have hv0 : v.1.1 ≠ 0 := fun h ↦ v.2 (Fin.ext h)
          dsimp; omega
        right_inv := fun k ↦ by apply Fin.ext; rfl }
    rw [← Nat.card_congr eEquiv, Nat.card_congr fEquiv, Nat.card_fin, Nat.card_fin]

/-- Root `0` of `obstacleTree` has degree `4`. -/
theorem obstacleTree_degree_zero : obstacleTree.degree 0 = 4 := by
  decide

/-- `obstacleTree` has maximum degree `4`. -/
theorem obstacleTree_degree_le_four : ∀ v : Fin 13, obstacleTree.degree v ≤ 4 := by
  intro v; fin_cases v <;> decide

private lemma adj_zero_iff_mem (u : Fin 13) :
    obstacleTree.Adj 0 u ↔ u ∈ ({1, 2, 3, 4} : Finset (Fin 13)) := by
  fin_cases u <;> decide

private lemma not_adj_children {u w : Fin 13}
    (hu : u ∈ ({1, 2, 3, 4} : Finset (Fin 13))) (hw : w ∈ ({1, 2, 3, 4} : Finset (Fin 13))) :
    ¬ obstacleTree.Adj u w := by
  fin_cases hu <;> fin_cases hw <;> decide

private lemma child_ne_zero {u : Fin 13} (hu : u ∈ ({1, 2, 3, 4} : Finset (Fin 13))) :
    u ≠ 0 := by
  fin_cases hu <;> decide

private lemma partitionFn_congr_assign {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {M N : ℕ}
    {β₁ β₂ : V → Option ℕ} (h : ∀ v ∈ U, β₁ v = β₂ v) :
    partitionFn G U M N β₁ = partitionFn G U M N β₂ := by
  rw [partitionFn_def, partitionFn_def]
  congr 1
  ext x
  simp only [mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun v hv c hc ↦ h4 v hv c (by rw [h v hv, hc])⟩
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun v hv c hc ↦ h4 v hv c (by rw [← h v hv, hc])⟩

private lemma partitionFn_component_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C U : Finset V} (hCU : C ⊆ U)
    (hiso : ∀ a ∈ C, ∀ b ∈ U \ C, ¬ G.Adj a b) (M N : ℕ) (β : V → Option ℕ) :
    partitionFn G U M N β = partitionFn G C M N β * partitionFn G (U \ C) M N β := by
  rw [partitionFn_def, partitionFn_def, partitionFn_def, ← Finset.card_product]
  refine Finset.card_nbij'
    (fun x ↦ (fun v ↦ if v ∈ C then x v else 0, fun v ↦ if v ∈ U \ C then x v else 0))
    (fun p v ↦ if v ∈ C then p.1 v else p.2 v) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx
    rw [Finset.mem_coe, Finset.mem_product, mem_relaxedIndepSetFinset_iff,
      mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def, isRelaxedIndepSet_def]
    refine ⟨⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun a ha b hb hadj ↦ ?_, fun v hv c hc ↦ ?_⟩,
      ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun a ha b hb hadj ↦ ?_, fun v hv c hc ↦ ?_⟩⟩
    · simp only [hv, ↓reduceIte]; exact hx.1 v (hCU hv)
    · simp only [hv, ↓reduceIte]
    · simp only [ha, hb, ↓reduceIte]; exact hx.2.2.1 a (hCU ha) b (hCU hb) hadj
    · simp only [hv, ↓reduceIte]; exact hx.2.2.2 v (hCU hv) c hc
    · simp only [hv, ↓reduceIte]; exact hx.1 v (Finset.mem_sdiff.mp hv).1
    · simp only [hv, ↓reduceIte]
    · simp only [ha, hb, ↓reduceIte]
      exact hx.2.2.1 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hadj
    · simp only [hv, ↓reduceIte]; exact hx.2.2.2 v (Finset.mem_sdiff.mp hv).1 c hc
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, mem_relaxedIndepSetFinset_iff,
      mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def, isRelaxedIndepSet_def] at hp
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun a ha b hb hadj ↦ ?_, fun v hv c hc ↦ ?_⟩
    · by_cases hC : v ∈ C
      · simp only [hC, ↓reduceIte]; exact hp.1.1 v hC
      · simp only [hC, ↓reduceIte]; exact hp.2.1 v (Finset.mem_sdiff.mpr ⟨hv, hC⟩)
    · have hvC : v ∉ C := fun h ↦ hv (hCU h)
      have hvUC : v ∉ U \ C := fun h ↦ hv (Finset.mem_sdiff.mp h).1
      simp only [hvC, ↓reduceIte]; exact hp.2.2.1 v hvUC
    · by_cases haC : a ∈ C
      · by_cases hbC : b ∈ C
        · simp only [haC, hbC, ↓reduceIte]; exact hp.1.2.2.1 a haC b hbC hadj
        · exact absurd hadj (hiso a haC b (Finset.mem_sdiff.mpr ⟨hb, hbC⟩))
      · by_cases hbC : b ∈ C
        · exact absurd hadj.symm (hiso b hbC a (Finset.mem_sdiff.mpr ⟨ha, haC⟩))
        · simp only [haC, hbC, ↓reduceIte]
          exact hp.2.2.2.1 a (Finset.mem_sdiff.mpr ⟨ha, haC⟩)
            b (Finset.mem_sdiff.mpr ⟨hb, hbC⟩) hadj
    · by_cases hC : v ∈ C
      · simp only [hC, ↓reduceIte]; exact hp.1.2.2.2 v hC c hc
      · simp only [hC, ↓reduceIte]; exact hp.2.2.2.2 v (Finset.mem_sdiff.mpr ⟨hv, hC⟩) c hc
  · intro x hx
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx
    ext v; dsimp only
    by_cases hC : v ∈ C
    · simp [hC]
    · by_cases hUC : v ∈ U \ C
      · simp [hC, hUC]
      · have hvU : v ∉ U := fun hv ↦ hUC (Finset.mem_sdiff.mpr ⟨hv, hC⟩)
        simp [hC, hUC, hx.2.1 v hvU]
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, mem_relaxedIndepSetFinset_iff,
      mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def, isRelaxedIndepSet_def] at hp
    ext v <;> dsimp only
    · by_cases hC : v ∈ C
      · simp [hC]
      · simp [hC, hp.1.2.1 v hC]
    · by_cases hUC : v ∈ U \ C
      · have hC : v ∉ C := (Finset.mem_sdiff.mp hUC).2
        simp [hUC, hC]
      · simp [hUC, hp.2.2.1 v hUC]

private def branchFinset (u : Fin 13) : Finset (Fin 13) :=
  if h : 1 ≤ u.1 ∧ u.1 ≤ 4 then {u, ⟨2 * u.1 + 3, by omega⟩, ⟨2 * u.1 + 4, by omega⟩} else ∅

private lemma branchFinset_subset {u : Fin 13} (hu : u ∈ ({1, 2, 3, 4} : Finset (Fin 13))) :
    branchFinset u ⊆ Finset.univ.erase 0 := by
  fin_cases hu <;> decide

private lemma branchFinset_isolated {u : Fin 13} (hu : u ∈ ({1, 2, 3, 4} : Finset (Fin 13))) :
    ∀ a ∈ branchFinset u, ∀ b ∈ (Finset.univ.erase 0) \ branchFinset u,
      ¬ obstacleTree.Adj a b := by
  fin_cases hu <;> decide

private lemma mem_branchFinset_self {u : Fin 13} (hu : u ∈ ({1, 2, 3, 4} : Finset (Fin 13))) :
    u ∈ branchFinset u := by
  fin_cases hu <;> decide

private lemma branchFinset_inter_children {u w : Fin 13}
    (hu : u ∈ ({1, 2, 3, 4} : Finset (Fin 13))) (hw : w ∈ ({1, 2, 3, 4} : Finset (Fin 13)))
    (hmem : w ∈ branchFinset u) : w = u := by
  fin_cases hu <;> fin_cases hw <;> revert hmem <;> decide

private lemma branchFinset_partitionFn_eq {u : Fin 13} (hu : u ∈ ({1, 2, 3, 4} : Finset (Fin 13)))
    {β : Fin 13 → Option ℕ} (hβ : ∀ w ∈ branchFinset u, w ≠ u → β w = none) :
    partitionFn obstacleTree (branchFinset u) 1 1 β =
      ((Finset.Icc 0 1 ×ˢ (Finset.Icc 0 1 ×ˢ Finset.Icc 0 1)).filter fun t ↦
        decide (t.1 + t.2.1 ≤ 1 ∧ t.1 + t.2.2 ≤ 1) &&
          (β u).all (fun k ↦ decide (t.1 = k))).card := by
  have hu14 : 1 ≤ u.1 ∧ u.1 ≤ 4 := by fin_cases hu <;> decide
  let l₁ : Fin 13 := ⟨2 * u.1 + 3, by omega⟩
  let l₂ : Fin 13 := ⟨2 * u.1 + 4, by omega⟩
  have hbr : branchFinset u = {u, l₁, l₂} := by simp [branchFinset, hu14, l₁, l₂]
  have hne1 : u ≠ l₁ := Fin.ne_of_val_ne (by dsimp [l₁]; omega)
  have hne2 : u ≠ l₂ := Fin.ne_of_val_ne (by dsimp [l₂]; omega)
  have hne12 : l₁ ≠ l₂ := Fin.ne_of_val_ne (by dsimp [l₁, l₂]; omega)
  have hl1_0 : l₁ ≠ 0 := Fin.ne_of_val_ne (by dsimp [l₁]; omega)
  have hl2_0 : l₂ ≠ 0 := Fin.ne_of_val_ne (by dsimp [l₂]; omega)
  have hadj1 : obstacleTree.Adj u l₁ := by
    rw [obstacleTree_adj_iff]
    refine Or.inr ⟨hl1_0, Fin.ext ?_⟩
    rw [obstacleParent_def, ite_eq_right (by dsimp [l₁]; omega)]
    dsimp [l₁]; omega
  have hadj2 : obstacleTree.Adj u l₂ := by
    rw [obstacleTree_adj_iff]
    refine Or.inr ⟨hl2_0, Fin.ext ?_⟩
    rw [obstacleParent_def, ite_eq_right (by dsimp [l₂]; omega)]
    dsimp [l₂]; omega
  have hβ1 : β l₁ = none := hβ l₁ (hbr ▸ by simp) hne1.symm
  have hβ2 : β l₂ = none := hβ l₂ (hbr ▸ by simp) hne2.symm
  rw [partitionFn_def]
  refine Finset.card_nbij' (fun x ↦ (x u, x l₁, x l₂))
    (fun t w ↦ if w = u then t.1 else if w = l₁ then t.2.1 else if w = l₂ then t.2.2 else 0)
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq]
    have huM : u ∈ branchFinset u := hbr ▸ by simp
    have hl1M : l₁ ∈ branchFinset u := hbr ▸ by simp
    have hl2M : l₂ ∈ branchFinset u := hbr ▸ by simp
    refine ⟨⟨⟨Nat.zero_le _, hx.1 u huM⟩, ⟨Nat.zero_le _, hx.1 l₁ hl1M⟩,
        ⟨Nat.zero_le _, hx.1 l₂ hl2M⟩⟩,
      ⟨⟨hx.2.2.1 u huM l₁ hl1M hadj1, hx.2.2.1 u huM l₂ hl2M hadj2⟩, ?_⟩⟩
    cases hbu : β u with
    | none => simp
    | some k =>
      simp only [Option.all_some, decide_eq_true_eq]
      exact hx.2.2.2 u huM k hbu
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun a ha b hb hadj ↦ ?_, fun w hw c hc ↦ ?_⟩
    · rw [hbr] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · simp [ht.1.1.2]
      · simp [hne1.symm, ht.1.2.1.2]
      · simp [hne2.symm, hne12.symm, ht.1.2.2.2]
    · rw [hbr] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2.1, hw.2.2]
    · have hcase : (a = u ∧ b = l₁) ∨ (a = l₁ ∧ b = u) ∨
          (a = u ∧ b = l₂) ∨ (a = l₂ ∧ b = u) := by
        rw [hbr] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl (obstacleTree.ne_of_adj hadj)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd rfl (obstacleTree.ne_of_adj hadj)
        · exfalso
          rw [obstacleTree_adj_iff] at hadj
          rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ <;>
            · rw [obstacleParent_def, ite_eq_right (by dsimp [l₁, l₂]; omega)] at h
              have := congrArg Fin.val h; dsimp [l₁, l₂] at this; omega
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exfalso
          rw [obstacleTree_adj_iff] at hadj
          rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ <;>
            · rw [obstacleParent_def, ite_eq_right (by dsimp [l₁, l₂]; omega)] at h
              have := congrArg Fin.val h; dsimp [l₁, l₂] at this; omega
        · exact absurd rfl (obstacleTree.ne_of_adj hadj)
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hne1.symm, ht.2.1.1]
      · simp [hne1.symm, Nat.add_comm, ht.2.1.1]
      · simp [hne2.symm, hne12.symm, ht.2.1.2]
      · simp [hne2.symm, hne12.symm, Nat.add_comm, ht.2.1.2]
    · rw [hbr] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · have hall := ht.2.2
        rw [hc, Option.all_some, decide_eq_true_eq] at hall
        simp [hall]
      · rw [hβ1] at hc; cases hc
      · rw [hβ2] at hc; cases hc
  · intro x hx
    rw [Finset.mem_coe, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def] at hx
    ext w; dsimp only
    split_ifs with h1 h2 h3
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · have hnot : w ∉ branchFinset u := by rw [hbr]; simp [h1, h2, h3]
      exact (hx.2.1 w hnot).symm
  · intro t _; simp [hne1.symm, hne2.symm, hne12.symm]

private lemma branchFinset_partitionFn_vals {u : Fin 13}
    (hu : u ∈ ({1, 2, 3, 4} : Finset (Fin 13)))
    {β : Fin 13 → Option ℕ} (hβ : ∀ w ∈ branchFinset u, β w = none) :
    partitionFn obstacleTree (branchFinset u) 1 1 β = 5 ∧
      partitionFn obstacleTree (branchFinset u) 1 1 (Function.update β u (some 0)) = 4 ∧
      partitionFn obstacleTree (branchFinset u) 1 1 (Function.update β u (some 1)) = 1 := by
  have h1 := branchFinset_partitionFn_eq hu (β := β) (fun w hw _ ↦ hβ w hw)
  have h2 := branchFinset_partitionFn_eq hu (β := Function.update β u (some 0))
    (fun w hw hne ↦ by rw [Function.update_of_ne hne]; exact hβ w hw)
  have h3 := branchFinset_partitionFn_eq hu (β := Function.update β u (some 1))
    (fun w hw hne ↦ by rw [Function.update_of_ne hne]; exact hβ w hw)
  rw [hβ u (mem_branchFinset_self hu)] at h1
  simp only [Function.update_self] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide

/-- `allowedUpper 0 1 = 1` at $\alpha = 0, N = 1$. -/
lemma allowedUpper_zero_one : allowedUpper 0 1 = 1 := by
  rw [allowedUpper_def]; norm_num

/-- The unconstrained neighbor list of root `0` in `obstacleTree` has length `4`. -/
theorem unconstrainedNeighbors_obstacleTree_length :
    (unconstrainedNeighbors obstacleTree Finset.univ (fun _ ↦ none) 0).length = 4 := by
  let vs := unconstrainedNeighbors obstacleTree Finset.univ (fun _ ↦ none) 0
  have hnd : vs.Nodup := nodup_unconstrainedNeighbors _ _ _ _
  have hset : vs.toFinset = ({1, 2, 3, 4} : Finset (Fin 13)) := by
    ext u
    rw [List.mem_toFinset, mem_unconstrainedNeighbors_iff]
    fin_cases u <;> decide
  rw [← List.toFinset_card_of_nodup hnd, hset]
  decide

/-- At $\alpha = 0, N = 1$, every child coordinate of root `0` in `obstacleTree` has exact true
marginal `(4 / 5, 1 / 5)` independently of all previous coordinates `≤ 1`. -/
theorem trueMarginals_obstacleTree_eq :
    let vs := unconstrainedNeighbors obstacleTree Finset.univ (fun _ ↦ none) 0
    ∀ (j : Fin vs.length) (tup : Fin (j.1 + 1) → ℕ),
      (∀ i : Fin j.1, tup i.castSucc ≤ 1) →
      trueMarginals obstacleTree (Finset.univ.erase 0) 1 1 (fun _ ↦ none) vs j tup =
        if tup (Fin.last j.1) = 0 then (4 / 5 : ℝ)
        else if tup (Fin.last j.1) = 1 then (1 / 5 : ℝ)
        else 0 := by
  intro vs j tup htup
  let U' : Finset (Fin 13) := Finset.univ.erase 0
  let β' : Fin 13 → Option ℕ :=
    assignPrefix (fun _ ↦ none) (vs.take j.1) fun i ↦
      tup ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩
  have hnd : vs.Nodup := nodup_unconstrainedNeighbors _ _ _ _
  have hmem_vs : ∀ w ∈ vs, w ∈ ({1, 2, 3, 4} : Finset (Fin 13)) := fun w hw ↦
    (adj_zero_iff_mem w).mp ((mem_unconstrainedNeighbors_iff _).mp hw).2.1
  let u : Fin 13 := vs[j.1]
  have hu14 : u ∈ ({1, 2, 3, 4} : Finset (Fin 13)) := hmem_vs u (List.getElem_mem j.2)
  have hnot_take : ∀ w ∈ branchFinset u, w ∉ vs.take j.1 := by
    intro w hw hwt
    have hw14 : w ∈ ({1, 2, 3, 4} : Finset (Fin 13)) := hmem_vs w (List.mem_of_mem_take hwt)
    have hwu : w = u := branchFinset_inter_children hu14 hw14 hw
    subst hwu
    obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hwt
    have hrj : r < j.1 := lt_of_lt_of_le hr (List.length_take_le _ _)
    rw [List.getElem_take] at hr_eq
    have hidx : (⟨r, lt_trans hrj j.2⟩ : Fin vs.length) = j :=
      (List.nodup_iff_injective_getElem.mp hnd) hr_eq
    exact (Nat.ne_of_lt hrj) (congrArg Fin.val hidx)
  have hβ'_branch : ∀ w ∈ branchFinset u, β' w = none := fun w hw ↦
    assignPrefix_apply_not_mem (fun _ ↦ none) (vs.take j.1) _ (hnot_take w hw)
  have hβ'_spec : ∀ w c, β' w = some c → w ∈ ({1, 2, 3, 4} : Finset (Fin 13)) ∧ c ≤ 1 := by
    intro w c hwc
    by_cases hwt : w ∈ vs.take j.1
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hwt
      have hrj : r < j.1 := lt_of_lt_of_le hr (List.length_take_le _ _)
      have hnd_take : (vs.take j.1).Nodup := hnd.take
      have heq := assignPrefix_apply_getElem (fun _ ↦ none) (vs.take j.1) hnd_take
        (fun i ↦ tup ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (List.length_take_le _ _))⟩)
        ⟨r, hr⟩
      rw [show β' _ = _ from heq, Option.some.injEq] at hwc
      refine ⟨hmem_vs _ (List.mem_of_mem_take (List.getElem_mem hr)), ?_⟩
      simpa [← hwc] using htup ⟨r, hrj⟩
    · rw [show β' w = _ from assignPrefix_apply_not_mem _ _ _ hwt] at hwc
      cases hwc
  have hfeas_comp : IsFeasibleAssign obstacleTree (U' \ branchFinset u) 1 1 β' := by
    rw [isFeasibleAssign_def]
    refine ⟨fun w _ c hc ↦ (hβ'_spec w c hc).2, fun a _ b _ hadj c₁ c₂ hc₁ hc₂ ↦ ?_⟩
    exact absurd hadj (not_adj_children (hβ'_spec a c₁ hc₁).1 (hβ'_spec b c₂ hc₂).1)
  have hpos_comp : 0 < partitionFn obstacleTree (U' \ branchFinset u) 1 1 β' :=
    (isFeasibleAssign_iff_partitionFn_pos le_rfl).mp hfeas_comp
  have hcomp_ne : (partitionFn obstacleTree (U' \ branchFinset u) 1 1 β' : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos_comp.ne'
  have hsub := branchFinset_subset hu14
  have hiso := branchFinset_isolated hu14
  have hden_split :
      partitionFn obstacleTree U' 1 1 β' =
        partitionFn obstacleTree (branchFinset u) 1 1 β' *
          partitionFn obstacleTree (U' \ branchFinset u) 1 1 β' :=
    partitionFn_component_mul hsub hiso 1 1 β'
  have hvals := branchFinset_partitionFn_vals hu14 hβ'_branch
  have hden_pos : partitionFn obstacleTree U' 1 1 β' ≠ 0 := by
    rw [hden_split, hvals.1]; exact mul_ne_zero (by decide) hpos_comp.ne'
  have hnum_split : ∀ m : ℕ,
      partitionFn obstacleTree U' 1 1 (Function.update β' u (some m)) =
        partitionFn obstacleTree (branchFinset u) 1 1 (Function.update β' u (some m)) *
          partitionFn obstacleTree (U' \ branchFinset u) 1 1 β' := by
    intro m
    rw [partitionFn_component_mul hsub hiso 1 1 (Function.update β' u (some m))]
    congr 1
    refine partitionFn_congr_assign fun w hw ↦ ?_
    have hwu : w ≠ u := fun h ↦
      (Finset.mem_sdiff.mp hw).2 (h.symm ▸ mem_branchFinset_self hu14)
    exact Function.update_of_ne hwu _ _
  have huU' : u ∈ U' := Finset.mem_erase.mpr ⟨child_ne_zero hu14, Finset.mem_univ _⟩
  rw [trueMarginals_def]
  change marginalProb obstacleTree U' 1 1 β' u (tup (Fin.last j.1)) = _
  split_ifs with h0 h1
  · rw [h0, marginalProb_def, ite_eq_right hden_pos,
      hden_split, hnum_split 0, hvals.1, hvals.2.1]
    push_cast; field_simp [hcomp_ne]
  · rw [h1, marginalProb_def, ite_eq_right hden_pos,
      hden_split, hnum_split 1, hvals.1, hvals.2.2]
    push_cast; field_simp [hcomp_ne]
  · refine marginalProb_eq_zero_of_gt u huU' (by omega)

end TreeObstacle

/-! ### 3. Exact $\ell^1$-Gradient and Tree-Symmetric Jacobian Operator Norm at $\alpha = 0$ -/

section GradientAndJacobianObstacle

/-- Symmetric neighbor-marginal vector sending each tuple `tup : Fin (j.1 + 1) → ℕ` to `x.1`
when its last entry `tup (Fin.last j.1)` is `0` and `x.2` otherwise. -/
def symmMarginal (x : ℝ × ℝ) (d : ℕ) : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ :=
  fun j tup ↦ if tup (Fin.last j.1) = 0 then x.1 else x.2

lemma symmMarginal_def (x : ℝ × ℝ) (d : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    symmMarginal x d j tup = if tup (Fin.last j.1) = 0 then x.1 else x.2 := by rfl

private lemma allowedRange_one_one_zero : allowedRange 1 1 0 = Finset.Icc 0 1 := by
  ext n; simp [mem_allowedRange_iff]

private lemma allowedRange_one_one_one : allowedRange 1 1 1 = {0} := by
  ext n; simp [mem_allowedRange_iff]; omega

private lemma recursionNum_congr {M N d : ℕ}
    {y₁ y₂ : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (h : ∀ j tup, (∀ i, tup i ≤ M) → y₁ j tup = y₂ j tup) (n : ℕ) :
    recursionNum M N d y₁ n = recursionNum M N d y₂ n := by
  rw [recursionNum_def, recursionNum_def]
  refine Finset.sum_congr rfl fun ns hns ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  refine h j _ fun i ↦ ?_
  exact (mem_allowedRange_iff.mp (Fintype.mem_piFinset.mp hns _)).1

private lemma recursionDenom_congr {M N b d : ℕ}
    {y₁ y₂ : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (h : ∀ j tup, (∀ i, tup i ≤ M) → y₁ j tup = y₂ j tup) :
    recursionDenom M N b d y₁ = recursionDenom M N b d y₂ := by
  rw [recursionDenom_def, recursionDenom_def]
  exact Finset.sum_congr rfl fun m _ ↦ recursionNum_congr h m

private lemma prefixProdB_congr {M d : ℕ}
    {y₁ y₂ : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (h : ∀ j tup, (∀ i, tup i ≤ M) → y₁ j tup = y₂ j tup)
    (j : Fin d) {p : Fin j.1 → ℕ} (hp : ∀ i, p i ≤ M) :
    prefixProdB d y₁ j p = prefixProdB d y₂ j p := by
  rw [prefixProdB_def, prefixProdB_def]
  exact Finset.prod_congr rfl fun r _ ↦ h _ _ fun i ↦ hp _

private lemma suffixSumA_congr {M N d : ℕ}
    {y₁ y₂ : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (h : ∀ j tup, (∀ i, tup i ≤ M) → y₁ j tup = y₂ j tup)
    (n : ℕ) (j : Fin d) {tup : Fin (j.1 + 1) → ℕ} (htup : ∀ i, tup i ≤ M) :
    suffixSumA M N d y₁ n j tup = suffixSumA M N d y₂ n j tup := by
  rw [suffixSumA_def, suffixSumA_def]
  refine Finset.sum_congr rfl fun suf hsuf ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  refine h _ _ fun i ↦ ?_
  split_ifs with hi
  · exact htup ⟨i.1, hi⟩
  · exact (mem_allowedRange_iff.mp (Fintype.mem_piFinset.mp hsuf _)).1

private lemma partialDerivU_congr {M N d : ℕ}
    {y₁ y₂ : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (h : ∀ j tup, (∀ i, tup i ≤ M) → y₁ j tup = y₂ j tup)
    (n : ℕ) (j : Fin d) {tup : Fin (j.1 + 1) → ℕ} (htup : ∀ i, tup i ≤ M) :
    partialDerivU M N d y₁ n j tup = partialDerivU M N d y₂ n j tup := by
  rw [partialDerivU_def, partialDerivU_def]
  split_ifs
  · rw [prefixProdB_congr h j (p := Fin.init tup) (fun i ↦ htup i.castSucc),
      suffixSumA_congr h n j htup]
  · rfl

private lemma partialDerivF_congr {M N b d : ℕ}
    {y₁ y₂ : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (h : ∀ j tup, (∀ i, tup i ≤ M) → y₁ j tup = y₂ j tup)
    (n : ℕ) (j : Fin d) {tup : Fin (j.1 + 1) → ℕ} (htup : ∀ i, tup i ≤ M) :
    partialDerivF M N b d y₁ n j tup = partialDerivF M N b d y₂ n j tup := by
  rw [partialDerivF_def, partialDerivF_def, recursionDenom_congr h, recursionNum_congr h,
    partialDerivU_congr h n j htup, partialDerivL_def, partialDerivL_def]
  congr 2
  refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ partialDerivU_congr h m j htup)

private lemma gradL1Norm_congr {M N b d : ℕ}
    {y₁ y₂ : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (h : ∀ j tup, (∀ i, tup i ≤ M) → y₁ j tup = y₂ j tup) (n : ℕ) :
    gradL1Norm M N b d y₁ n = gradL1Norm M N b d y₂ n := by
  rw [gradL1Norm_def, gradL1Norm_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun tup htup ↦ ?_
  have hle : ∀ i, tup i ≤ M := fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp htup i)).2
  rw [partialDerivF_congr h n j hle]

private lemma gradL1Norm_cast_dim {M N b d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (y : ∀ j : Fin d₁, (Fin (j.1 + 1) → ℕ) → ℝ)
    (y' : ∀ j : Fin d₂, (Fin (j.1 + 1) → ℕ) → ℝ)
    (hy : ∀ (j : Fin d₁) (tup : Fin (j.1 + 1) → ℕ),
      (∀ i, tup i ≤ M) → y j tup = y' ⟨j.1, hd ▸ j.2⟩ tup) (n : ℕ) :
    gradL1Norm M N b d₁ y n = gradL1Norm M N b d₂ y' n := by
  subst hd
  exact gradL1Norm_congr hy n

private lemma sum_piFinset_const_prod (k : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ ns ∈ Fintype.piFinset (fun _ : Fin k ↦ S), ∏ j, f (ns j)) = (∑ x ∈ S, f x) ^ k :=
  (Finset.sum_pow' S f k).symm

private lemma recursionNum_symmMarginal_zero (d : ℕ) (x : ℝ × ℝ) :
    recursionNum 1 1 d (symmMarginal x d) 0 = (x.1 + x.2) ^ d := by
  rw [recursionNum_def, allowedRange_one_one_zero]
  have heq :
      (∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 0 1),
        ∏ j : Fin d, symmMarginal x d j
          fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) =
      ∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 0 1),
        ∏ j : Fin d, (if ns j = 0 then x.1 else x.2) := by
    refine Finset.sum_congr rfl fun ns _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [symmMarginal_def]; rfl
  rw [heq, sum_piFinset_const_prod d (Finset.Icc 0 1) (fun a ↦ if a = 0 then x.1 else x.2)]
  have hsum : (∑ a ∈ Finset.Icc 0 1, if a = 0 then x.1 else x.2) = x.1 + x.2 := by
    rw [show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp
  rw [hsum]

private lemma recursionNum_symmMarginal_one (d : ℕ) (x : ℝ × ℝ) :
    recursionNum 1 1 d (symmMarginal x d) 1 = x.1 ^ d := by
  rw [recursionNum_def, allowedRange_one_one_one]
  have heq :
      (∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ ({0} : Finset ℕ)),
        ∏ j : Fin d, symmMarginal x d j
          fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) =
      ∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ ({0} : Finset ℕ)),
        ∏ j : Fin d, (if ns j = 0 then x.1 else x.2) := by
    refine Finset.sum_congr rfl fun ns _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [symmMarginal_def]; rfl
  rw [heq, sum_piFinset_const_prod d ({0} : Finset ℕ) (fun a ↦ if a = 0 then x.1 else x.2)]
  simp

private lemma recursionDenom_symmMarginal (d : ℕ) (x : ℝ × ℝ) :
    recursionDenom 1 1 0 d (symmMarginal x d) = (x.1 + x.2) ^ d + x.1 ^ d := by
  rw [recursionDenom_def, show min 1 (1 - 0) = 1 by decide,
    show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by decide),
    recursionNum_symmMarginal_zero, recursionNum_symmMarginal_one]

private lemma suffixSumA_symmMarginal_zero (d : ℕ) (x : ℝ × ℝ) (j : Fin d)
    (tup : Fin (j.1 + 1) → ℕ) :
    suffixSumA 1 1 d (symmMarginal x d) 0 j tup = (x.1 + x.2) ^ (d - (j.1 + 1)) := by
  rw [suffixSumA_def, allowedRange_one_one_zero]
  have heq :
      (∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - (j.1 + 1)) ↦ Finset.Icc 0 1),
        ∏ r : Fin (d - (j.1 + 1)), symmMarginal x d ⟨j.1 + 1 + r.1, by omega⟩
          fun i : Fin (j.1 + 1 + r.1 + 1) ↦
            if h : i.1 < j.1 + 1 then tup ⟨i.1, h⟩
            else suf ⟨i.1 - (j.1 + 1), by omega⟩) =
      ∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - (j.1 + 1)) ↦ Finset.Icc 0 1),
        ∏ r : Fin (d - (j.1 + 1)), (if suf r = 0 then x.1 else x.2) := by
    refine Finset.sum_congr rfl fun suf _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    rw [symmMarginal_def]
    have hnot : ¬ j.1 + 1 + r.1 < j.1 + 1 := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  rw [heq, sum_piFinset_const_prod (d - (j.1 + 1)) (Finset.Icc 0 1)
    (fun a ↦ if a = 0 then x.1 else x.2)]
  have hsum : (∑ a ∈ Finset.Icc 0 1, if a = 0 then x.1 else x.2) = x.1 + x.2 := by
    rw [show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp
  rw [hsum]

private lemma suffixSumA_symmMarginal_one (d : ℕ) (x : ℝ × ℝ) (j : Fin d)
    (tup : Fin (j.1 + 1) → ℕ) :
    suffixSumA 1 1 d (symmMarginal x d) 1 j tup = x.1 ^ (d - (j.1 + 1)) := by
  rw [suffixSumA_def, allowedRange_one_one_one]
  have heq :
      (∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - (j.1 + 1)) ↦ ({0} : Finset ℕ)),
        ∏ r : Fin (d - (j.1 + 1)), symmMarginal x d ⟨j.1 + 1 + r.1, by omega⟩
          fun i : Fin (j.1 + 1 + r.1 + 1) ↦
            if h : i.1 < j.1 + 1 then tup ⟨i.1, h⟩
            else suf ⟨i.1 - (j.1 + 1), by omega⟩) =
      ∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - (j.1 + 1)) ↦ ({0} : Finset ℕ)),
        ∏ r : Fin (d - (j.1 + 1)), (if suf r = 0 then x.1 else x.2) := by
    refine Finset.sum_congr rfl fun suf _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    rw [symmMarginal_def]
    have hnot : ¬ j.1 + 1 + r.1 < j.1 + 1 := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  rw [heq, sum_piFinset_const_prod (d - (j.1 + 1)) ({0} : Finset ℕ)
    (fun a ↦ if a = 0 then x.1 else x.2)]
  simp

private lemma prefixProdB_symmMarginal (d : ℕ) (x : ℝ × ℝ) (j : Fin d) (p : Fin j.1 → ℕ) :
    prefixProdB d (symmMarginal x d) j p = ∏ r : Fin j.1, (if p r = 0 then x.1 else x.2) := by
  rw [prefixProdB_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [symmMarginal_def]; rfl

private lemma sum_prefixProdB_symmMarginal (x : ℝ × ℝ) (d : ℕ) (j : Fin d) :
    ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 1),
      prefixProdB d (symmMarginal x d) j (Fin.init tup) = 2 * (x.1 + x.2) ^ j.1 := by
  rw [piFinset_snoc_sum]
  have hinner : ∀ p : Fin j.1 → ℕ,
      (∑ z ∈ Finset.Icc 0 1,
        prefixProdB d (symmMarginal x d) j (Fin.init (Fin.snoc (α := fun _ ↦ ℕ) p z))) =
        2 * prefixProdB d (symmMarginal x d) j p := fun p ↦ by
    have hcongr : ∀ z : ℕ,
        prefixProdB d (symmMarginal x d) j (Fin.init (Fin.snoc (α := fun _ ↦ ℕ) p z)) =
          prefixProdB d (symmMarginal x d) j p :=
      fun z ↦ congrArg _ (Fin.init_snoc (α := fun _ ↦ ℕ) z p)
    simp_rw [hcongr]
    simp [Nat.card_Icc]
  simp_rw [hinner, ← Finset.mul_sum, prefixProdB_symmMarginal]
  rw [sum_piFinset_const_prod j.1 (Finset.Icc 0 1) (fun a ↦ if a = 0 then x.1 else x.2)]
  have hsum : (∑ a ∈ Finset.Icc 0 1, if a = 0 then x.1 else x.2) = x.1 + x.2 := by
    rw [show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp
  rw [hsum]

private lemma gradL1Norm_symmMarginal_four :
    gradL1Norm 1 1 0 4 (symmMarginal (4 / 5, 1 / 5) 4) 0 = 1135360 / 776161 := by
  let x : ℝ × ℝ := (4 / 5, 1 / 5)
  let y := symmMarginal x 4
  have hx12 : x.1 + x.2 = 1 := by dsimp [x]; norm_num
  have hU0 : recursionNum 1 1 4 y 0 = 1 := by
    rw [recursionNum_symmMarginal_zero, hx12, one_pow]
  have hL0 : recursionDenom 1 1 0 4 y = 881 / 625 := by
    rw [recursionDenom_symmMarginal, hx12, one_pow]; dsimp [x]; norm_num
  have hcoord : ∀ j : Fin 4,
      (∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 1),
        |partialDerivF 1 1 0 4 y 0 j tup|) =
      ((64 / 125 : ℝ) + 512 / 625 - 2 * (256 / 625) * (4 / 5 : ℝ) ^ j.1) /
        (881 / 625 : ℝ) ^ 2 := by
    intro j
    let S := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 1)
    let z0 : Fin (j.1 + 1) → ℕ := fun _ ↦ 0
    have hz0 : z0 ∈ S := Fintype.mem_piFinset.mpr fun _ ↦ by dsimp [z0]; decide
    rw [← Finset.add_sum_erase S _ hz0]
    have hB0 : prefixProdB 4 y j (Fin.init z0) = (4 / 5 : ℝ) ^ j.1 := by
      rw [prefixProdB_symmMarginal]
      have hterm : ∀ r : Fin j.1, (if Fin.init z0 r = 0 then x.1 else x.2) = (4 / 5 : ℝ) := by
        intro r
        have hr : Fin.init z0 r = 0 := rfl
        rw [hr]; norm_num [x]
      rw [Finset.prod_eq_pow_card fun r _ ↦ hterm r, Finset.card_univ, Fintype.card_fin]
    have hU0_z0 : partialDerivU 1 1 4 y 0 j z0 = (4 / 5 : ℝ) ^ j.1 := by
      rw [partialDerivU_def, ite_eq_left (fun _ ↦ by rw [allowedRange_one_one_zero]; simp [z0]),
        hB0, suffixSumA_symmMarginal_zero, hx12, one_pow, mul_one]
    have hU1_z0 : partialDerivU 1 1 4 y 1 j z0 = 64 / 125 := by
      rw [partialDerivU_def, ite_eq_left (fun _ ↦ by rw [allowedRange_one_one_one]; simp [z0]),
        hB0, suffixSumA_symmMarginal_one, ← pow_add, show j.1 + (4 - (j.1 + 1)) = 3 by omega]
      norm_num [x]
    have hL_z0 : partialDerivL 1 1 0 4 y j z0 = (4 / 5 : ℝ) ^ j.1 + 64 / 125 := by
      rw [partialDerivL_def, show min 1 (1 - 0) = 1 by decide,
        show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by decide),
        hU0_z0, hU1_z0]
    have hpow_le : (4 / 5 : ℝ) ^ j.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hden_abs : |(881 / 625 : ℝ) ^ 2| = (881 / 625 : ℝ) ^ 2 := by norm_num
    have hF_z0 :
        |partialDerivF 1 1 0 4 y 0 j z0| =
          ((64 / 125 : ℝ) - (256 / 625) * (4 / 5 : ℝ) ^ j.1) / (881 / 625 : ℝ) ^ 2 := by
      rw [partialDerivF_def, hL0, hU0, hU0_z0, hL_z0, abs_div, hden_abs]
      have hnum : (881 / 625 : ℝ) * (4 / 5) ^ j.1 - 1 * ((4 / 5) ^ j.1 + 64 / 125) =
          -((64 / 125 : ℝ) - (256 / 625) * (4 / 5) ^ j.1) := by ring
      rw [hnum, abs_neg, abs_of_nonneg (by linarith)]
    have hF_ne : ∀ tup ∈ S.erase z0,
        |partialDerivF 1 1 0 4 y 0 j tup| =
          ((256 / 625 : ℝ) * prefixProdB 4 y j (Fin.init tup)) / (881 / 625 : ℝ) ^ 2 := by
      intro tup htup
      have hne : tup ≠ z0 := (Finset.mem_erase.mp htup).1
      have htupS : tup ∈ S := (Finset.mem_erase.mp htup).2
      have hB0_nonneg : 0 ≤ prefixProdB 4 y j (Fin.init tup) := by
        rw [prefixProdB_symmMarginal]
        exact Finset.prod_nonneg fun r _ ↦ by split_ifs <;> dsimp [x] <;> norm_num
      have hnot1 : ¬ (∀ i, tup i ∈ allowedRange 1 1 1) := by
        intro h; apply hne; ext i
        have := h i; rw [allowedRange_one_one_one, Finset.mem_singleton] at this; exact this
      have hU0_t : partialDerivU 1 1 4 y 0 j tup = prefixProdB 4 y j (Fin.init tup) := by
        rw [partialDerivU_def, ite_eq_left (fun i ↦ by
            rw [allowedRange_one_one_zero]; exact Fintype.mem_piFinset.mp htupS i),
          suffixSumA_symmMarginal_zero, hx12, one_pow, mul_one]
      have hU1_t : partialDerivU 1 1 4 y 1 j tup = 0 := by
        rw [partialDerivU_def, ite_eq_right hnot1]
      have hL_t : partialDerivL 1 1 0 4 y j tup = prefixProdB 4 y j (Fin.init tup) := by
        rw [partialDerivL_def, show min 1 (1 - 0) = 1 by decide,
          show (Finset.Icc 0 1 : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by decide),
          hU0_t, hU1_t, add_zero]
      rw [partialDerivF_def, hL0, hU0, hU0_t, hL_t, abs_div, hden_abs]
      have hnum : (881 / 625 : ℝ) * prefixProdB 4 y j (Fin.init tup) -
            1 * prefixProdB 4 y j (Fin.init tup) =
          (256 / 625 : ℝ) * prefixProdB 4 y j (Fin.init tup) := by ring
      rw [hnum, abs_of_nonneg (mul_nonneg (by norm_num) hB0_nonneg)]
    have hsum_B :
        ∑ tup ∈ S.erase z0, prefixProdB 4 y j (Fin.init tup) = 2 - (4 / 5 : ℝ) ^ j.1 := by
      have hadd := Finset.add_sum_erase S (fun tup ↦ prefixProdB 4 y j (Fin.init tup)) hz0
      have htot := sum_prefixProdB_symmMarginal x 4 j
      rw [hx12, one_pow, mul_one] at htot
      rw [htot, hB0] at hadd
      linarith
    rw [hF_z0, Finset.sum_congr rfl hF_ne, ← Finset.sum_div, ← Finset.mul_sum, hsum_B]
    ring
  rw [gradL1Norm_def, Finset.sum_congr rfl fun j _ ↦ hcoord j, Fin.sum_univ_four]
  norm_num

/-- Exact value of $\|\nabla f_{0,0}(\mathbf{x})\|_1$ at root `0` of `obstacleTree` for
$\alpha = 0, N = 1$, equal to $1135360 / 776161 = \frac{64}{125}\cdot 5.6768 / (881/625)^2$. -/
theorem gradL1Norm_obstacleTree_eq :
    let vs := unconstrainedNeighbors obstacleTree Finset.univ (fun _ ↦ none) 0
    gradL1Norm 1 1 0 vs.length
        (trueMarginals obstacleTree (Finset.univ.erase 0) 1 1 (fun _ ↦ none) vs) 0 =
      1135360 / 776161 := by
  intro vs
  have hlen : vs.length = 4 := unconstrainedNeighbors_obstacleTree_length
  have hy : ∀ (j : Fin vs.length) (tup : Fin (j.1 + 1) → ℕ),
      (∀ i, tup i ≤ 1) →
      trueMarginals obstacleTree (Finset.univ.erase 0) 1 1 (fun _ ↦ none) vs j tup =
        symmMarginal (4 / 5, 1 / 5) 4 ⟨j.1, hlen ▸ j.2⟩ tup := by
    intro j tup htup
    rw [trueMarginals_obstacleTree_eq j tup (fun i ↦ htup i.castSucc), symmMarginal_def]
    split_ifs with h0 h1
    · rfl
    · rfl
    · exfalso
      have hle := htup (Fin.last j.1)
      omega
  rw [gradL1Norm_cast_dim hlen _ (symmMarginal (4 / 5, 1 / 5) 4) hy 0,
    gradL1Norm_symmMarginal_four]

/-- Failure of $\ell^1$-gradient contraction at $\alpha = 0, N = 1$ on `obstacleTree`
(`sections/obstacles.tex`). -/
theorem one_lt_gradL1Norm_obstacleTree :
    let vs := unconstrainedNeighbors obstacleTree Finset.univ (fun _ ↦ none) 0
    1 < gradL1Norm 1 1 0 vs.length
      (trueMarginals obstacleTree (Finset.univ.erase 0) 1 1 (fun _ ↦ none) vs) 0 := by
  intro vs
  rw [gradL1Norm_obstacleTree_eq]
  norm_num

/-- Tree-symmetric recursion map $(x_0, x_1) \mapsto (f_0(\mathbf{x}), f_1(\mathbf{x}))$ at
$N = 1, b = 0$ on a $d$-regular neighborhood (`sections/obstacles.tex:10`). -/
noncomputable def symmRecursion (d : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (recursionMap 1 1 0 d (symmMarginal x d) 0, recursionMap 1 1 0 d (symmMarginal x d) 1)

lemma symmRecursion_def (d : ℕ) (x : ℝ × ℝ) :
    symmRecursion d x =
      (recursionMap 1 1 0 d (symmMarginal x d) 0,
        recursionMap 1 1 0 d (symmMarginal x d) 1) := by rfl

/-- Closed form for the tree-symmetric recursion map at $N = 1$. -/
theorem symmRecursion_eq (d : ℕ) (x : ℝ × ℝ) :
    symmRecursion d x =
      ((x.1 + x.2) ^ d / ((x.1 + x.2) ^ d + x.1 ^ d),
        x.1 ^ d / ((x.1 + x.2) ^ d + x.1 ^ d)) := by
  rw [symmRecursion_def, recursionMap_def, recursionMap_def]
  have hm : min 1 (1 - 0) = 1 := by decide
  rw [hm, ite_eq_left (by omega), ite_eq_left (by omega),
    recursionNum_symmMarginal_zero, recursionNum_symmMarginal_one, recursionDenom_symmMarginal]

/-- Exact directional derivative of `symmRecursion 4` at `(4 / 5, 1 / 5)` along `(1, -1)`. -/
theorem fderiv_symmRecursion_four_apply :
    fderiv ℝ (symmRecursion 4) (4 / 5, 1 / 5) (1, -1) =
      (-(800000 / 776161 : ℝ)) • (1, -1) := by
  let p : ℝ × ℝ := (4 / 5, 1 / 5)
  let F : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hsum : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + x.2) (F + S) p :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have hg : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.1 + x.2) ^ 4)
      ((4 : ℝ) • (F + S)) p := by
    have hpow := hsum.pow 4
    have hc : ((4 : ℕ) • (p.1 + p.2) ^ (4 - 1)) = (4 : ℝ) := by
      dsimp [p]; norm_num
    simpa only [hc] using hpow
  have hh : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 4)
      ((256 / 125 : ℝ) • F) p := by
    have hpow := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 4
    have hc : ((4 : ℕ) • p.1 ^ (4 - 1)) = (256 / 125 : ℝ) := by
      dsimp [p]; norm_num
    simpa only [hc] using hpow
  let D' : ℝ × ℝ →L[ℝ] ℝ := (4 : ℝ) • (F + S) + (256 / 125 : ℝ) • F
  have hden : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.1 + x.2) ^ 4 + x.1 ^ 4) D' p := hg.add hh
  have hden_ne : (p.1 + p.2) ^ 4 + p.1 ^ 4 ≠ 0 := by dsimp [p]; norm_num
  have hinv_pt : HasFDerivAt (fun y : ℝ ↦ y⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-((881 / 625 : ℝ) ^ 2)⁻¹))
      ((p.1 + p.2) ^ 4 + p.1 ^ 4) := by
    convert hasFDerivAt_inv hden_ne using 2
    dsimp [p]; norm_num
  have hinv : HasFDerivAt (fun x : ℝ × ℝ ↦ ((x.1 + x.2) ^ 4 + x.1 ^ 4)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((881 / 625 : ℝ) ^ 2)⁻¹)).comp D') p :=
    hinv_pt.comp p hden
  let L₀ := (1 : ℝ) •
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((881 / 625 : ℝ) ^ 2)⁻¹)).comp D') +
    (625 / 881 : ℝ) • ((4 : ℝ) • (F + S))
  let L₁ := (256 / 625 : ℝ) •
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((881 / 625 : ℝ) ^ 2)⁻¹)).comp D') +
    (625 / 881 : ℝ) • ((256 / 125 : ℝ) • F)
  have hf0 : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.1 + x.2) ^ 4 / ((x.1 + x.2) ^ 4 + x.1 ^ 4))
      L₀ p := by
    simp_rw [div_eq_mul_inv]
    convert hg.mul hinv using 2 <;> dsimp [p] <;> norm_num
  have hf1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 4 / ((x.1 + x.2) ^ 4 + x.1 ^ 4))
      L₁ p := by
    simp_rw [div_eq_mul_inv]
    convert hh.mul hinv using 2 <;> dsimp [p] <;> norm_num
  have hsymm : HasFDerivAt (symmRecursion 4) (L₀.prod L₁) p := by
    have heq : symmRecursion 4 = fun x : ℝ × ℝ ↦
        ((x.1 + x.2) ^ 4 / ((x.1 + x.2) ^ 4 + x.1 ^ 4),
          x.1 ^ 4 / ((x.1 + x.2) ^ 4 + x.1 ^ 4)) := funext (symmRecursion_eq 4)
    rw [heq]
    exact hf0.prodMk hf1
  rw [hsymm.fderiv]
  ext <;>
    · simp [L₀, L₁, D', F, S]
      norm_num

/-- At `(4 / 5, 1 / 5)`, the Fréchet derivative of `symmRecursion 4` stretches `(1, -1)` by
`800000 / 776161 > 1`. -/
theorem norm_fderiv_symmRecursion_four_apply :
    ‖fderiv ℝ (symmRecursion 4) (4 / 5, 1 / 5) (1, -1)‖ =
      (800000 / 776161 : ℝ) * ‖((1 : ℝ), (-1 : ℝ))‖ := by
  rw [fderiv_symmRecursion_four_apply, norm_smul, Real.norm_eq_abs]
  norm_num

theorem norm_lt_norm_fderiv_symmRecursion_four :
    ‖((1 : ℝ), (-1 : ℝ))‖ < ‖fderiv ℝ (symmRecursion 4) (4 / 5, 1 / 5) (1, -1)‖ := by
  rw [norm_fderiv_symmRecursion_four_apply]
  have hpos : (0 : ℝ) < ‖((1 : ℝ), (-1 : ℝ))‖ := norm_pos_iff.mpr (by simp)
  nlinarith

/-- The Jacobian operator norm of `symmRecursion 4` at `(4 / 5, 1 / 5)` exceeds `1`
(`sections/obstacles.tex:10`). -/
theorem one_lt_opNorm_fderiv_symmRecursion_four :
    1 < ‖fderiv ℝ (symmRecursion 4) (4 / 5, 1 / 5)‖ := by
  have hle := ContinuousLinearMap.le_opNorm
    (fderiv ℝ (symmRecursion 4) (4 / 5, 1 / 5)) (1, -1)
  rw [norm_fderiv_symmRecursion_four_apply] at hle
  have hpos : (0 : ℝ) < ‖((1 : ℝ), (-1 : ℝ))‖ := norm_pos_iff.mpr (by simp)
  have hop : (800000 / 776161 : ℝ) ≤ ‖fderiv ℝ (symmRecursion 4) (4 / 5, 1 / 5)‖ :=
    le_of_mul_le_mul_right hle hpos
  linarith

end GradientAndJacobianObstacle

end Papers.arxiv_2312_03906
