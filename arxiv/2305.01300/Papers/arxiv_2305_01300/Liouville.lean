/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.GreenKernel
public import Papers.arxiv_2305_01300.SphericalGeometry

/-!
# The $L^1$-Liouville Property and Green Function Characterization

This module formalizes Section 3 of Adriani–Setti (`arXiv:2305.01300v1`):
the weak and strong minimum principles on finite subgraphs and connected graphs,
parabolicity implying the $L^1$-Liouville property, the characterization of the
$L^1$-Liouville property via non-integrability of the Green kernel (Theorem 3.2), and stochastic
completeness implying the $L^1$-Liouville property
(Corollary 3.3).

## Main declarations

- `Papers.arxiv_2305_01300.nonneg_on_subgraph_of_laplacian_nonneg`
- `Papers.arxiv_2305_01300.pos_on_subgraphInterior_of_exists_pos`
- `Papers.arxiv_2305_01300.pos_on_subgraphInterior_of_nonconst`
- `Papers.arxiv_2305_01300.pos_of_nonconst_superharmonic`
- `Papers.arxiv_2305_01300.forall_eq_of_nonneg_of_superharmonic_of_not_isNonParabolic`
- `Papers.arxiv_2305_01300.isL1Liouville_of_not_isNonParabolic`
- `Papers.arxiv_2305_01300.isL1Liouville_iff_meanExitTime_eq_top` (Theorem 3.2)
- `Papers.arxiv_2305_01300.isL1Liouville_iff_exists_meanExitTime_eq_top` (Theorem 3.2)
- `Papers.arxiv_2305_01300.isL1Liouville_iff_forall_meanExitTime_eq_top` (Theorem 3.2)
- `Papers.arxiv_2305_01300.isL1Liouville_iff_not_summable_greenKernel` (Theorem 3.2)
- `Papers.arxiv_2305_01300.isL1Liouville_of_isStochasticallyComplete` (Corollary 3.3)

## Source correspondence

Corresponds to Section 3, Theorem 3.2, and Corollary 3.3 of A. Adriani and A. G. Setti, *The
$L^1$-Liouville property on graphs*,
arXiv:2305.01300v1.
-/

public section

open Filter WeightedGraph
open scoped ENNReal

namespace Papers.arxiv_2305_01300

private lemma tsum_ofReal_ne_top_iff_summable {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x : X, ENNReal.ofReal (f x)) ≠ ⊤ ↔ Summable f := by
  constructor
  · intro hne
    have hsumm_toReal : Summable (fun x ↦ (ENNReal.ofReal (f x)).toReal) :=
      ENNReal.summable_toReal hne
    exact hsumm_toReal.congr fun x ↦ ENNReal.toReal_ofReal (hf x)
  · intro hsumm
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsumm]
    exact ENNReal.ofReal_ne_top

section MinimumPrinciple

variable {X : Type*} {b : X → X → ℝ}

/-- Weak minimum principle on a finite subgraph $D \subseteq X$: if $\Delta u \ge 0$ on
$\mathrm{int}\, D$, $u \ge 0$ on $\partial D$, and every interior vertex can exit
$\mathrm{int}\, D$, then $u \ge 0$ on $D$. -/
theorem nonneg_on_subgraph_of_laplacian_nonneg (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {D : Set X}
    (hDfin : (subgraphInterior b D).Finite)
    (hexit : ExitsFinset b hb hDfin.toFinset) {u : X → ℝ}
    (hlap : ∀ x ∈ subgraphInterior b D, 0 ≤ weightedFormalLaplacian b m u x)
    (hbdry : ∀ x ∈ subgraphBoundary b D, 0 ≤ u x) :
    ∀ x ∈ D, 0 ≤ u x := by
  have hge := nonneg_of_weightedFormalLaplacian_nonneg_on hb hfin hm hexit
    (fun x hx ↦ hlap x (hDfin.mem_toFinset.mp hx))
    (fun x hx z hz hbxz ↦ by
      have hxint := (mem_subgraphInterior_iff b D x).mp (hDfin.mem_toFinset.mp hx)
      have hzD : z ∈ D := by
        by_contra hzD
        exact hbxz (by rw [hb.symm]; exact hxint.2 z hzD)
      have hzb : z ∈ subgraphBoundary b D := by
        rw [subgraphBoundary_def, Set.mem_sdiff]
        exact ⟨hzD, fun h ↦ hz (hDfin.mem_toFinset.mpr h)⟩
      exact hbdry z hzb)
  intro x hxD
  by_cases hxint : x ∈ subgraphInterior b D
  · exact hge x (hDfin.mem_toFinset.mpr hxint)
  · exact hbdry x (by rw [subgraphBoundary_def, Set.mem_sdiff]; exact ⟨hxD, hxint⟩)

/-- Strong minimum principle on a subgraph $D$ with connected interior (propagating positivity
from any single interior point): if $u \ge 0$ on $D$, $\Delta u \ge 0$ on $\mathrm{int}\, D$,
and $u(x_0) > 0$ for some $x_0 \in \mathrm{int}\, D$, then $u > 0$ on all of $\mathrm{int}\, D$.
Note: this requires neither finiteness of $D$ nor an exit condition. -/
theorem pos_on_subgraphInterior_of_exists_pos (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {D : Set X}
    (hDconn : ((supportGraph b hb).induce (subgraphInterior b D)).Connected) {u : X → ℝ}
    (hu_nn : ∀ x ∈ D, 0 ≤ u x)
    (hlap : ∀ x ∈ subgraphInterior b D, 0 ≤ weightedFormalLaplacian b m u x)
    {x₀ : X} (hx₀ : x₀ ∈ subgraphInterior b D) (hpos : 0 < u x₀) :
    ∀ x ∈ subgraphInterior b D, 0 < u x := by
  classical
  have hstep : ∀ {y z : X}, y ∈ subgraphInterior b D → z ∈ subgraphInterior b D →
      (supportGraph b hb).Adj y z → 0 < u y → 0 < u z := by
    intro y z hy hz hadj huy
    have hbyz : 0 < b z y := (supportGraph_adj b hb z y).mp hadj.symm
    have hzy : b z y ≠ 0 := hbyz.ne'
    by_contra hle
    have huz : u z = 0 := le_antisymm (not_lt.mp hle) (hu_nn z (subgraphInterior_subset b D hz))
    have hfl : 0 ≤ formalLaplacian b u z := by
      rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b u (hm z)]
      exact mul_nonneg (hm z).le (hlap z hz)
    rw [formalLaplacian_eq_sum_toFinset hfin u z] at hfl
    have hterm_neg : b z y * (u z - u y) < 0 := by
      rw [huz, zero_sub, mul_neg]
      exact neg_lt_zero.mpr (mul_pos hbyz huy)
    have hsum_le : ∑ w ∈ (hfin z).toFinset, b z w * (u z - u w) ≤ b z y * (u z - u y) := by
      have hy_mem : y ∈ (hfin z).toFinset := (hfin z).mem_toFinset.mpr hzy
      rw [← Finset.add_sum_erase _ _ hy_mem]
      have hrest : ∑ w ∈ (hfin z).toFinset.erase y, b z w * (u z - u w) ≤ 0 := by
        apply Finset.sum_nonpos
        intro w hw
        have hw_mem : w ∈ (hfin z).toFinset := Finset.mem_of_mem_erase hw
        have hne : b z w ≠ 0 := (hfin z).mem_toFinset.mp hw_mem
        have hzint := (mem_subgraphInterior_iff b D z).mp hz
        have hwD : w ∈ D := by
          by_contra hwD
          exact hne (by rw [hb.symm]; exact hzint.2 w hwD)
        rw [huz, zero_sub, mul_neg]
        exact neg_nonpos.mpr (mul_nonneg (hb.nonneg z w) (hu_nn w hwD))
      linarith
    linarith
  intro x hx
  have hreach : ((supportGraph b hb).induce (subgraphInterior b D)).Reachable ⟨x₀, hx₀⟩ ⟨x, hx⟩ :=
    hDconn ⟨x₀, hx₀⟩ ⟨x, hx⟩
  obtain ⟨p⟩ := hreach
  suffices ∀ {a c : subgraphInterior b D} (q : ((supportGraph b hb).induce
      (subgraphInterior b D)).Walk a c), 0 < u a.1 → 0 < u c.1 from this p hpos
  intro a c q
  induction q with
  | nil => exact id
  | @cons v w z hadj tail ih =>
    intro hv
    exact ih (hstep v.2 w.2 hadj hv)

/-- Strong minimum principle on a finite subgraph $D$ (Section 3, `main.tex` L157–163):
if $\mathrm{int}\, D$ is finite and connected, every vertex of $\mathrm{int}\, D$ can exit
$\mathrm{int}\, D$, every boundary vertex is adjacent to $\mathrm{int}\, D$, $\Delta u \ge 0$
on $\mathrm{int}\, D$, $u \ge 0$ on $\partial D$, and $u$ is non-constant on $D$, then
$u > 0$ on $\mathrm{int}\, D$. -/
theorem pos_on_subgraphInterior_of_nonconst (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) {D : Set X}
    (hDfin : (subgraphInterior b D).Finite)
    (hDconn : ((supportGraph b hb).induce (subgraphInterior b D)).Connected)
    (hexit : ExitsFinset b hb hDfin.toFinset)
    (hbdry_adj : ∀ y ∈ subgraphBoundary b D, ∃ x ∈ subgraphInterior b D, b x y ≠ 0)
    {u : X → ℝ} (hlap : ∀ x ∈ subgraphInterior b D, 0 ≤ weightedFormalLaplacian b m u x)
    (hbdry : ∀ x ∈ subgraphBoundary b D, 0 ≤ u x)
    (hnonconst : ∃ x ∈ D, ∃ y ∈ D, u x ≠ u y) :
    ∀ x ∈ subgraphInterior b D, 0 < u x := by
  classical
  have hnn := nonneg_on_subgraph_of_laplacian_nonneg hb hfin hm hDfin hexit hlap hbdry
  have hex_pos : ∃ x₀ ∈ subgraphInterior b D, 0 < u x₀ := by
    by_contra hall
    push Not at hall
    have hzero_int : ∀ x ∈ subgraphInterior b D, u x = 0 :=
      fun x hx ↦ le_antisymm (hall x hx) (hnn x (subgraphInterior_subset b D hx))
    have hzero_bdry : ∀ y ∈ subgraphBoundary b D, u y = 0 := by
      intro y hy
      by_contra hne
      have huy : 0 < u y := lt_of_le_of_ne (hbdry y hy) (Ne.symm hne)
      obtain ⟨x, hxint, hbxy⟩ := hbdry_adj y hy
      have hfl : 0 ≤ formalLaplacian b u x := by
        rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b u (hm x)]
        exact mul_nonneg (hm x).le (hlap x hxint)
      rw [formalLaplacian_eq_sum_toFinset hfin u x] at hfl
      have hby_pos : 0 < b x y := lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hbxy)
      have hy_mem : y ∈ (hfin x).toFinset := (hfin x).mem_toFinset.mpr hbxy
      have hux : u x = 0 := hzero_int x hxint
      have hterm_neg : b x y * (u x - u y) < 0 := by
        rw [hux, zero_sub, mul_neg]
        exact neg_lt_zero.mpr (mul_pos hby_pos huy)
      have hsum_le : ∑ w ∈ (hfin x).toFinset, b x w * (u x - u w) ≤ b x y * (u x - u y) := by
        rw [← Finset.add_sum_erase _ _ hy_mem]
        have hrest : ∑ w ∈ (hfin x).toFinset.erase y, b x w * (u x - u w) ≤ 0 := by
          apply Finset.sum_nonpos
          intro w hw
          have hne' : b x w ≠ 0 := (hfin x).mem_toFinset.mp (Finset.mem_of_mem_erase hw)
          have hxint' := (mem_subgraphInterior_iff b D x).mp hxint
          have hwD : w ∈ D := by
            by_contra hwD
            exact hne' (by rw [hb.symm]; exact hxint'.2 w hwD)
          rw [hux, zero_sub, mul_neg]
          exact neg_nonpos.mpr (mul_nonneg (hb.nonneg x w) (hnn w hwD))
        linarith
      linarith
    have hzero_D : ∀ z ∈ D, u z = 0 := by
      intro z hz
      by_cases hzint : z ∈ subgraphInterior b D
      · exact hzero_int z hzint
      · exact hzero_bdry z (by rw [subgraphBoundary_def, Set.mem_sdiff]; exact ⟨hz, hzint⟩)
    obtain ⟨x, hx, y, hy, hne⟩ := hnonconst
    exact hne (by rw [hzero_D x hx, hzero_D y hy])
  obtain ⟨x₀, hx₀, hpos⟩ := hex_pos
  exact pos_on_subgraphInterior_of_exists_pos hb hfin hm hDconn hnn hlap hx₀ hpos

/-- Global strong minimum principle on a connected locally finite graph: any non-constant
nonnegative superharmonic function is strictly positive everywhere. -/
theorem pos_of_nonconst_superharmonic (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {u : X → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hlap : ∀ x, 0 ≤ weightedFormalLaplacian b m u x) (hnonconst : ∃ x y, u x ≠ u y) :
    ∀ x, 0 < u x := by
  have hex_pos : ∃ x₀, 0 < u x₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x, u x = 0 := fun x ↦ le_antisymm (hall x) (hu_nn x)
    obtain ⟨x, y, hne⟩ := hnonconst
    exact hne (by rw [hzero x, hzero y])
  obtain ⟨x₀, hpos⟩ := hex_pos
  have hsuper : ∀ x, 0 ≤ formalSchrodinger b 0 u x := by
    intro x
    rw [formalSchrodinger_zero_pot, ← mul_weightedFormalLaplacian_eq_formalLaplacian b u (hm x)]
    exact mul_nonneg (hm x).le (hlap x)
  exact fun x ↦ pos_of_superharmonic_of_connected hb hconn
    (inFormalDomain_of_locallyFinite hfin u) hu_nn ⟨x₀, hpos⟩ hsuper x

end MinimumPrinciple

section Characterization

variable {X : Type*} {b : X → X → ℝ}

/-- Key comparison lemma: if $u \ge 0$ is a non-constant superharmonic function on a connected
locally finite graph $(X, b, m)$, then there exist $z \in X$ and $\alpha > 0$ such that
$\alpha \cdot g(z, y) \le u(y)$ for all $y \in X$. -/
private theorem exists_mul_greenKernel_le_of_nonconst_superharmonic (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {u : X → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hlap : ∀ x, 0 ≤ weightedFormalLaplacian b m u x) (hnonconst : ∃ x y, u x ≠ u y) :
    ∃ (z : X) (α : ℝ), 0 < α ∧ ∀ y : X, ENNReal.ofReal α * greenKernel b m z y ≤
      ENNReal.ofReal (u y) := by
  classical
  -- First find adjacent vertices `z ~ y₀` with `u y₀ < u z`.
  have hadj_lt : ∃ z y₀ : X, b z y₀ ≠ 0 ∧ u y₀ < u z := by
    obtain ⟨x₁, x₂, hne⟩ := hnonconst
    obtain ⟨p⟩ := hconn x₁ x₂
    have hex_adj : ∀ {a d : X} (q : (supportGraph b hb).Walk a d),
        u a ≠ u d → ∃ v w : X, (supportGraph b hb).Adj v w ∧ u v ≠ u w := by
      intro a d q
      induction q with
      | nil => intro h; exact absurd rfl h
      | @cons v w d hadj tail ih =>
        intro hvd
        by_cases hvw : u v = u w
        · exact ih (hvw ▸ hvd)
        · exact ⟨v, w, hadj, hvw⟩
    obtain ⟨a, c, hadj, hac⟩ := hex_adj p hne
    have hbac_pos : 0 < b a c := (supportGraph_adj b hb a c).mp hadj
    have hbac : b a c ≠ 0 := hbac_pos.ne'
    rcases lt_or_gt_of_ne hac with hlt | hgt
    · exact ⟨c, a, by rw [hb.symm]; exact hbac, hlt⟩
    · exact ⟨a, c, hbac, hgt⟩
  obtain ⟨z, y₀, hbzy, huyz⟩ := hadj_lt
  -- Truncate `u` at `c := u z`: `w(x) = min (u x) (u z)`.
  let w : X → ℝ := fun x ↦ min (u x) (u z)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ le_min (hu_nn x) (hu_nn z)
  have hw_le_u : ∀ x, w x ≤ u x := fun x ↦ min_le_left _ _
  have hw_lap : ∀ x, 0 ≤ weightedFormalLaplacian b m w x :=
    fun x ↦ weightedFormalLaplacian_min_const_nonneg hb hfin (hm x) (hlap x)
  have hw_fl_pos : 0 < formalLaplacian b w z := by
    rw [formalLaplacian_eq_sum_toFinset hfin w z]
    have hy₀_mem : y₀ ∈ (hfin z).toFinset := (hfin z).mem_toFinset.mpr hbzy
    rw [← Finset.add_sum_erase _ _ hy₀_mem]
    have hterm_pos : 0 < b z y₀ * (w z - w y₀) := by
      have hbp : 0 < b z y₀ := lt_of_le_of_ne (hb.nonneg z y₀) (Ne.symm hbzy)
      have hwz : w z = u z := min_self (u z)
      have hwy₀ : w y₀ = u y₀ := min_eq_left huyz.le
      rw [hwz, hwy₀]
      exact mul_pos hbp (sub_pos.mpr huyz)
    have hrest_nn : 0 ≤ ∑ y ∈ (hfin z).toFinset.erase y₀, b z y * (w z - w y) := by
      apply Finset.sum_nonneg
      intro y _
      have hw_le : w y ≤ w z := by
        simp only [w, min_self]
        exact min_le_right _ _
      exact mul_nonneg (hb.nonneg z y) (sub_nonneg.mpr hw_le)
    linarith
  -- Note: `X` must be infinite, because on a finite connected graph every nonnegative
  -- superharmonic function is constant (contradicting `0 < formalLaplacian b w z`).
  have hinf : Infinite X := by
    by_contra hfinX
    have : Finite X := not_infinite_iff_finite.mp hfinX
    have : Fintype X := Fintype.ofFinite X
    have hsum_zero : ∑ x : X, formalLaplacian b w x = 0 := by
      have hexp : ∀ x : X, formalLaplacian b w x = ∑ y : X, b x y * (w x - w y) := fun x ↦ by
        rw [formalLaplacian_def]
        exact tsum_eq_sum fun y hy ↦ absurd (Finset.mem_univ y) hy
      simp_rw [hexp, mul_sub, Finset.sum_sub_distrib]
      have hswap : ∑ x : X, ∑ y : X, b x y * w y = ∑ x : X, ∑ y : X, b x y * w x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hb.symm y x]
      rw [hswap, sub_self]
    have hfl_nn : ∀ x : X, 0 ≤ formalLaplacian b w x := fun x ↦ by
      rw [← mul_weightedFormalLaplacian_eq_formalLaplacian b w (hm x)]
      exact mul_nonneg (hm x).le (hw_lap x)
    have hsum_pos : 0 < ∑ x : X, formalLaplacian b w x :=
      Finset.sum_pos' (fun x _ ↦ hfl_nn x) ⟨z, Finset.mem_univ z, hw_fl_pos⟩
    linarith
  let α : ℝ := formalLaplacian b w z
  refine ⟨z, α, hw_fl_pos, fun y ↦ ?_⟩
  -- For every finite `S : Finset X` with `z ∈ S`, `α * g_S(z, y) ≤ w y ≤ u y`.
  have hfin_le : ∀ S : Finset X, α * dirichletGreenKernelFinReal b m S z y ≤ w y := by
    intro S
    by_cases hzS : z ∈ S
    · have hexit : ExitsFinset b hb S := ExitsFinset.of_connected_of_infinite hconn S
      let v : X → ℝ := fun x ↦ w x - α * dirichletGreenKernelFinReal b m S z x
      have hv_lap : ∀ x ∈ S, 0 ≤ weightedFormalLaplacian b m v x := by
        intro x hxS
        have hv_eq : v = w - α • dirichletGreenKernelFinReal b m S z := rfl
        rw [hv_eq, weightedFormalLaplacian_sub hb m (inFormalDomain_of_locallyFinite hfin w)
          (inFormalDomain_of_locallyFinite hfin _), weightedFormalLaplacian_smul,
          weightedFormalLaplacian_dirichletGreenKernelFinReal hb hfin hm hexit hzS hxS]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte, α, weightedFormalLaplacian_apply]
          linarith
        · simp only [hzx, ↓reduceIte, mul_zero, sub_zero]
          exact hw_lap x
      have hv_out : ∀ x ∈ S, ∀ t ∉ S, b x t ≠ 0 → 0 ≤ v t := by
        intro _ _ t htS _
        simp only [v, dirichletGreenKernelFinReal_of_notMem_right b m S z htS, mul_zero, sub_zero]
        exact hw_nn t
      by_cases hyS : y ∈ S
      · have hv_nn :=
          nonneg_of_weightedFormalLaplacian_nonneg_on hb hfin hm hexit hv_lap hv_out y hyS
        simp only [v, sub_nonneg] at hv_nn
        exact hv_nn
      · rw [dirichletGreenKernelFinReal_of_notMem_right b m S z hyS, mul_zero]
        exact hw_nn y
    · rw [dirichletGreenKernelFinReal_of_notMem_left b m S hzS, mul_zero]
      exact hw_nn y
  -- Exhaust `X` by finite balls `graphBall b hb z n`.
  let S : ℕ → Finset X := fun n ↦ (finite_graphBall hb hfin hconn z n).toFinset
  have hS_mono : Monotone S := by
    intro a c hac x hx
    exact (finite_graphBall hb hfin hconn z c).mem_toFinset.mpr
      (graphBall_mono hb z hac ((finite_graphBall hb hfin hconn z a).mem_toFinset.mp hx))
  have hS_univ : (⋃ n, (S n : Set X)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (by rw [iUnion_graphBall hb z]; exact Set.mem_univ x)
    exact ⟨n, (finite_graphBall hb hfin hconn z n).mem_toFinset.mpr hn⟩
  rw [greenKernel_def, dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hS_mono hS_univ,
    ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  have hexit_n : ExitsFinset b hb (S n) := ExitsFinset.of_connected_of_infinite hconn (S n)
  have hlt_n : dirichletGreenKernelFin b m (S n) z y < ⊤ :=
    dirichletGreenKernelFin_lt_top hb hfin hm hexit_n z y
  rw [← ENNReal.ofReal_toReal hlt_n.ne, ← ENNReal.ofReal_mul hw_fl_pos.le,
    ← dirichletGreenKernelFinReal_def]
  exact ENNReal.ofReal_le_ofReal ((hfin_le (S n)).trans (hw_le_u y))

/-- Every parabolic (i.e. not non-parabolic) connected locally finite graph has no non-constant
nonnegative superharmonic functions. -/
theorem forall_eq_of_nonneg_of_superharmonic_of_not_isNonParabolic (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (hpar : ¬ IsNonParabolic b m) {u : X → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hlap : ∀ x, 0 ≤ weightedFormalLaplacian b m u x) :
    ∀ x y, u x = u y := by
  by_contra hnc
  push Not at hnc
  obtain ⟨z, α, hα, hle⟩ :=
    exists_mul_greenKernel_le_of_nonconst_superharmonic hb hfin hconn hm hu_nn hlap hnc
  have htop : greenKernel b m z z = ⊤ := by
    by_contra hne
    exact hpar (isNonParabolic_of_greenKernel_lt_top hb hfin hm hconn (lt_top_iff_ne_top.mpr hne))
  have hle_z := hle z
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne'] at hle_z
  exact absurd (top_le_iff.mp hle_z) ENNReal.ofReal_ne_top

/-- Every parabolic connected locally finite graph satisfies the $L^1$-Liouville property
(Section 3, `main.tex` L155). -/
theorem isL1Liouville_of_not_isNonParabolic (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (hpar : ¬ IsNonParabolic b m) :
    IsL1Liouville b m := by
  rw [isL1Liouville_iff]
  exact fun _ hu_nn hlap _ ↦
    forall_eq_of_nonneg_of_superharmonic_of_not_isNonParabolic hb hfin hconn hm hpar hu_nn hlap

/-- **Theorem 3.2**: A connected locally finite weighted graph $G = (V, b, m)$
is $L^1$-Liouville if and only if for a given vertex $x \in V$,
$\sum_{y \in V} g(x, y) m(y) = \infty$. -/
theorem isL1Liouville_iff_meanExitTime_eq_top (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (x : X) :
    IsL1Liouville b m ↔ meanExitTime b m x = ⊤ := by
  classical
  constructor
  · intro hliouv
    rw [isL1Liouville_iff] at hliouv
    by_contra hne
    have hlt : meanExitTime b m x < ⊤ := lt_top_iff_ne_top.mpr hne
    -- Every term in `meanExitTime b m x` is finite, so `G` is non-parabolic.
    have hnp : IsNonParabolic b m := by
      have hterm : greenKernel b m x x * ENNReal.ofReal (m x) < ⊤ := by
        refine lt_of_le_of_lt ?_ hlt
        rw [meanExitTime_def]
        exact le_tsum (fun y ↦ greenKernel b m x y * ENNReal.ofReal (m y)) x
      have hgx : greenKernel b m x x < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hm x)).ne'] at hterm
        exact lt_irrefl ⊤ hterm
      exact isNonParabolic_of_greenKernel_lt_top hb hfin hm hconn hgx
    let u : X → ℝ := fun y ↦ (greenKernel b m x y).toReal
    have hu_nn : ∀ y, 0 ≤ u y := fun _ ↦ ENNReal.toReal_nonneg
    have hu_lap : ∀ y, 0 ≤ weightedFormalLaplacian b m u y := fun y ↦ by
      rw [weightedFormalLaplacian_greenKernel_toReal hb hfin hm hconn hnp x y]
      split_ifs
      · exact inv_nonneg.mpr (hm x).le
      · exact le_rfl
    have hu_summ : Summable (fun y ↦ u y * m y) := by
      rw [← tsum_ofReal_ne_top_iff_summable (fun y ↦ mul_nonneg (hu_nn y) (hm y).le)]
      have heq : (∑' y, ENNReal.ofReal (u y * m y)) = meanExitTime b m x := by
        rw [meanExitTime_def]
        refine tsum_congr fun y ↦ ?_
        rw [ENNReal.ofReal_mul (hu_nn y),
          ENNReal.ofReal_toReal ((isNonParabolic_iff b m).mp hnp x y).ne]
      rw [heq]
      exact hne
    have hconst := hliouv u hu_nn hu_lap hu_summ
    have hlap_zero : weightedFormalLaplacian b m u x = 0 := by
      have hu_eq : u = fun _ ↦ u x := funext fun y ↦ hconst y x
      rw [hu_eq, weightedFormalLaplacian_const]
    have hlap_pos : 0 < weightedFormalLaplacian b m u x := by
      rw [weightedFormalLaplacian_greenKernel_toReal hb hfin hm hconn hnp x x]
      simp only [↓reduceIte]
      exact inv_pos.mpr (hm x)
    linarith
  · intro htop
    rw [isL1Liouville_iff]
    intro u hu_nn hlap hsumm
    by_contra hnc
    push Not at hnc
    obtain ⟨z, α, hα, hle⟩ :=
      exists_mul_greenKernel_le_of_nonconst_superharmonic hb hfin hconn hm hu_nn hlap hnc
    have htsum_u_ne : (∑' y, ENNReal.ofReal (u y * m y)) ≠ ⊤ :=
      (tsum_ofReal_ne_top_iff_summable (fun y ↦ mul_nonneg (hu_nn y) (hm y).le)).mpr hsumm
    have hmz_le : ENNReal.ofReal α * meanExitTime b m z ≤ ∑' y, ENNReal.ofReal (u y * m y) := by
      rw [meanExitTime_def, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y ↦ ?_
      rw [← mul_assoc, ENNReal.ofReal_mul (hu_nn y)]
      exact mul_le_mul_left (hle y) _
    have hmz_lt : meanExitTime b m z < ⊤ := by
      by_contra hmz_top
      rw [not_lt, top_le_iff] at hmz_top
      rw [hmz_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne'] at hmz_le
      exact htsum_u_ne (top_le_iff.mp hmz_le)
    have hmx_lt : meanExitTime b m x < ⊤ :=
      forall_meanExitTime_lt_top_of_exists hb hfin hm hconn ⟨z, hmz_lt⟩ x
    exact hmx_lt.ne htop

/-- **Theorem 3.2** (`\label{non-int}`, existential form): $G$ is $L^1$-Liouville if and only if
there exists $x \in V$ with $\sum_{y \in V} g(x, y) m(y) = \infty$. -/
theorem isL1Liouville_iff_exists_meanExitTime_eq_top (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) :
    IsL1Liouville b m ↔ ∃ x : X, meanExitTime b m x = ⊤ := by
  obtain ⟨x₀⟩ := hconn.nonempty
  constructor
  · intro h
    exact ⟨x₀, (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀).mp h⟩
  · rintro ⟨x, hx⟩
    exact (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x).mpr hx

/-- **Theorem 3.2** (`\label{non-int}`, universal form): $G$ is $L^1$-Liouville if and only if
for every $x \in V$, $\sum_{y \in V} g(x, y) m(y) = \infty$. -/
theorem isL1Liouville_iff_forall_meanExitTime_eq_top (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) :
    IsL1Liouville b m ↔ ∀ x : X, meanExitTime b m x = ⊤ := by
  obtain ⟨x₀⟩ := hconn.nonempty
  constructor
  · intro h x
    exact (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x).mp h
  · intro h
    exact (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀).mpr (h x₀)

/-- **Theorem 3.2** (`\label{non-int}`, real $L^1(V, m)$ form for non-parabolic graphs):
a non-parabolic connected locally finite graph is $L^1$-Liouville iff
$g(x, \cdot) \notin L^1(V, m)$. -/
theorem isL1Liouville_iff_not_summable_greenKernel (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (hnp : IsNonParabolic b m) (x : X) :
    IsL1Liouville b m ↔ ¬ Summable (fun y ↦ (greenKernel b m x y).toReal * m y) := by
  rw [isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x]
  have hnn : ∀ y, 0 ≤ (greenKernel b m x y).toReal * m y :=
    fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hm y).le
  rw [← tsum_ofReal_ne_top_iff_summable hnn, not_ne_iff]
  have heq : (∑' y, ENNReal.ofReal ((greenKernel b m x y).toReal * m y)) = meanExitTime b m x := by
    rw [meanExitTime_def]
    refine tsum_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((isNonParabolic_iff b m).mp hnp x y).ne]
  rw [heq]

/-- **Corollary 3.3**: Every stochastically complete connected locally
finite weighted graph satisfies the $L^1$-Liouville property. -/
theorem isL1Liouville_of_isStochasticallyComplete (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (hsc : IsStochasticallyComplete b m) :
    IsL1Liouville b m := by
  obtain ⟨x₀⟩ := hconn.nonempty
  exact (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀).mpr
    (meanExitTime_eq_top_of_isStochasticallyComplete hb hfin hm hsc x₀)

end Characterization

end Papers.arxiv_2305_01300
