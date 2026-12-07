module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v2,
   https://arxiv.org/abs/2312.13934v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.SubdigraphInheritance

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Directed Lattice Graphs and Backward Shift Boundedness Criteria

This module formalizes the four directed lattice graphs studied in `arXiv:2312.13934v2` — the rooted
finite-height strip $G_m$ on $\mathrm{Fin}\, m \times \mathbb{N}$, the unrooted finite-height strip
$\tilde{G}_m$ on $\mathrm{Fin}\, m \times \mathbb{Z}$, the rooted quarter-plane lattice $G_\infty$
on $\mathbb{N} \times \mathbb{N}$, and the half-plane lattice $\tilde{G}_\infty$ on
$\mathbb{N} \times \mathbb{Z}$ — together with the outgoing-closed subdigraph inclusion
$G_\infty \hookrightarrow \tilde{G}_\infty$ and the edgewise weight-ratio characterization of
boundedness on $\ell^p(V, \mu)$ ($1 \le p < \infty$) and $c_0(V, \mu)$.

## Main declarations

- **Directed lattice graphs**: `Papers.arxiv_2312_13934.rootedStripDigraph`,
  `Papers.arxiv_2312_13934.unrootedStripDigraph`,
  `Papers.arxiv_2312_13934.rootedQuarterDigraph`,
  `Papers.arxiv_2312_13934.unrootedHalfDigraph`, `chi_finite_*`, `backwardShiftFun_*`.
- **Subdigraph inclusion $G_\infty \hookrightarrow \tilde{G}_\infty$**: `nonnegHalfSet`,
  `rootedQuarterSubDigraph`, `rootedQuarterEquivNonneg`, `rootedQuarterSubDigraph_sub`,
  `rootedQuarterSubDigraph_out`, `chi_finite_rootedQuarterSubDigraph`,
  `backwardShiftFun_rootedQuarterSubDigraph`.
- **Boundedness criteria**: `norm_mul_le_opNorm_mul_adj_lp`,
  `norm_mul_le_opNorm_mul_adj_c0`, `exists_backwardShiftCLM_rootedStrip_{lp,c0}_iff`,
  `exists_backwardShiftCLM_unrootedStrip_{lp,c0}_iff`,
  `exists_backwardShiftCLM_rootedQuarter_{lp,c0}_iff`,
  `exists_backwardShiftCLM_unrootedHalf_{lp,c0}_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Section 2):

- `\label{rty}`: `rootedStripDigraph`, `unrootedStripDigraph`, `rootedQuarterDigraph`,
  `unrootedHalfDigraph`.
- `\eqref{bdd}`: `exists_backwardShiftCLM_rootedStrip_lp_iff`,
  `exists_backwardShiftCLM_rootedStrip_c0_iff`,
  `exists_backwardShiftCLM_unrootedStrip_lp_iff`,
  `exists_backwardShiftCLM_unrootedStrip_c0_iff`,
  `exists_backwardShiftCLM_rootedQuarter_lp_iff`,
  `exists_backwardShiftCLM_rootedQuarter_c0_iff`,
  `exists_backwardShiftCLM_unrootedHalf_lp_iff`,
  `exists_backwardShiftCLM_unrootedHalf_c0_iff`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Directed lattice graphs and subdigraph inclusion -/

section LatticeDigraphs

private noncomputable def stripChiFinset {α : Type*} [AddMonoidWithOne α] {m : ℕ}
    (i : Fin m) (j : α) : Finset (Fin m × α) := by
  classical exact if h : (i : ℕ) + 1 < m then {(i, j + 1), (⟨(i : ℕ) + 1, h⟩, j)} else {(i, j + 1)}

private lemma mem_stripChiFinset_iff {α : Type*} [AddMonoidWithOne α] {m : ℕ}
    (i : Fin m) (j : α) (w : Fin m × α) :
    w ∈ stripChiFinset i j ↔
      (w.1 = i ∧ w.2 = j + 1) ∨ (w.2 = j ∧ (w.1 : ℕ) = (i : ℕ) + 1) := by
  classical
  rcases w with ⟨a, b⟩; dsimp only [stripChiFinset]; split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; tauto
  · simp only [Finset.mem_singleton, Prod.ext_iff]
    exact ⟨fun ⟨rfl, rfl⟩ ↦ Or.inl ⟨rfl, rfl⟩,
      fun h' ↦ h'.elim id fun ⟨_, ha⟩ ↦ absurd (ha ▸ a.isLt) h⟩

private lemma sum_stripChiFinset {α : Type*} [AddMonoidWithOne α] {m : ℕ}
    (f : Fin m × α → ℂ) (i : Fin m) (j : α) :
    ∑ u ∈ stripChiFinset i j, f u =
      f (i, j + 1) + if h : (i : ℕ) + 1 < m then f (⟨(i : ℕ) + 1, h⟩, j) else 0 := by
  classical
  dsimp only [stripChiFinset]; split_ifs with h
  · exact Finset.sum_pair fun heq ↦ by
      have := congrArg (fun p : Fin m × α ↦ (p.1 : ℕ)) heq; dsimp only at this; omega
  · simp

private noncomputable def quarterChiFinset {α : Type*} [AddMonoidWithOne α]
    (i : ℕ) (j : α) : Finset (ℕ × α) := by classical exact {(i, j + 1), (i + 1, j)}

private lemma mem_quarterChiFinset_iff {α : Type*} [AddMonoidWithOne α]
    (i : ℕ) (j : α) (w : ℕ × α) :
    w ∈ quarterChiFinset i j ↔ (w.1 = i ∧ w.2 = j + 1) ∨ (w.2 = j ∧ w.1 = i + 1) := by
  classical simp only [quarterChiFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  tauto

private lemma sum_quarterChiFinset {α : Type*} [AddMonoidWithOne α]
    (f : ℕ × α → ℂ) (i : ℕ) (j : α) :
    ∑ u ∈ quarterChiFinset i j, f u = f (i, j + 1) + f (i + 1, j) := by
  classical
  exact Finset.sum_pair fun heq ↦ by have := congrArg Prod.fst heq; dsimp only at this; omega

/-- The rooted directed strip lattice graph $G_m$ on $\mathrm{Fin}\, m \times \mathbb{N}$. -/
def rootedStripDigraph (m : ℕ) : Digraph (Fin m × ℕ) where
  Adj u w := (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ (w.1 : ℕ) = (u.1 : ℕ) + 1)

lemma rootedStripDigraph_def (m : ℕ) : rootedStripDigraph m =
    ⟨fun u w ↦ (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ (w.1 : ℕ) = (u.1 : ℕ) + 1)⟩ := by
  rfl

@[simp, grind =] lemma rootedStripDigraph_adj {m : ℕ} (u w : Fin m × ℕ) :
    (rootedStripDigraph m).Adj u w ↔
      (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ (w.1 : ℕ) = (u.1 : ℕ) + 1) := by
  rfl

/-- Every vertex in `rootedStripDigraph m` has a finite set of children. -/
theorem chi_finite_rootedStrip (m : ℕ) (v : Fin m × ℕ) : (chi (rootedStripDigraph m) v).Finite :=
  (stripChiFinset v.1 v.2).finite_toSet.subset fun w hw ↦ by
    have hadj : (rootedStripDigraph m).Adj v w := mem_chi_iff.mp hw
    exact Finset.mem_coe.mpr ((mem_stripChiFinset_iff v.1 v.2 w).mpr
      ((rootedStripDigraph_adj v w).mp hadj))

/-- Explicit coordinate formula for `backwardShiftFun` on `rootedStripDigraph m`. -/
theorem backwardShiftFun_rootedStrip {m : ℕ}
    (hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite) (f : Fin m × ℕ → ℂ) (i : Fin m) (j : ℕ) :
    backwardShiftFun (rootedStripDigraph m) hfin f (i, j) =
      f (i, j + 1) + if h : (i : ℕ) + 1 < m then f (⟨(i : ℕ) + 1, h⟩, j) else 0 := by
  rw [backwardShiftFun_eq_sum_finset _ hfin f (fun u ↦ by
    rw [mem_stripChiFinset_iff, rootedStripDigraph_adj]), sum_stripChiFinset]

/-- The unrooted directed strip lattice graph $\tilde{G}_m$ on
$\mathrm{Fin}\, m \times \mathbb{Z}$. -/
def unrootedStripDigraph (m : ℕ) : Digraph (Fin m × ℤ) where
  Adj u w := (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ (w.1 : ℕ) = (u.1 : ℕ) + 1)

lemma unrootedStripDigraph_def (m : ℕ) : unrootedStripDigraph m =
    ⟨fun u w ↦ (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ (w.1 : ℕ) = (u.1 : ℕ) + 1)⟩ := by
  rfl

@[simp, grind =] lemma unrootedStripDigraph_adj {m : ℕ} (u w : Fin m × ℤ) :
    (unrootedStripDigraph m).Adj u w ↔
      (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ (w.1 : ℕ) = (u.1 : ℕ) + 1) := by
  rfl

/-- Every vertex in `unrootedStripDigraph m` has a finite set of children. -/
theorem chi_finite_unrootedStrip (m : ℕ) (v : Fin m × ℤ) :
    (chi (unrootedStripDigraph m) v).Finite :=
  (stripChiFinset v.1 v.2).finite_toSet.subset fun w hw ↦ by
    have hadj : (unrootedStripDigraph m).Adj v w := mem_chi_iff.mp hw
    exact Finset.mem_coe.mpr ((mem_stripChiFinset_iff v.1 v.2 w).mpr
      ((unrootedStripDigraph_adj v w).mp hadj))

/-- Explicit coordinate formula for `backwardShiftFun` on `unrootedStripDigraph m`. -/
theorem backwardShiftFun_unrootedStrip {m : ℕ}
    (hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite) (f : Fin m × ℤ → ℂ) (i : Fin m) (j : ℤ) :
    backwardShiftFun (unrootedStripDigraph m) hfin f (i, j) =
      f (i, j + 1) + if h : (i : ℕ) + 1 < m then f (⟨(i : ℕ) + 1, h⟩, j) else 0 := by
  rw [backwardShiftFun_eq_sum_finset _ hfin f (fun u ↦ by
    rw [mem_stripChiFinset_iff, unrootedStripDigraph_adj]), sum_stripChiFinset]

/-- The rooted quarter-plane directed lattice graph $G_\infty$ on $\mathbb{N} \times \mathbb{N}$. -/
def rootedQuarterDigraph : Digraph (ℕ × ℕ) where
  Adj u w := (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1)

lemma rootedQuarterDigraph_def : rootedQuarterDigraph =
    ⟨fun u w ↦ (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1)⟩ := by
  rfl

@[simp, grind =] lemma rootedQuarterDigraph_adj (u w : ℕ × ℕ) :
    rootedQuarterDigraph.Adj u w ↔
      (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1) := by
  rfl

/-- Every vertex in `rootedQuarterDigraph` has a finite set of children. -/
theorem chi_finite_rootedQuarter (v : ℕ × ℕ) : (chi rootedQuarterDigraph v).Finite :=
  (quarterChiFinset v.1 v.2).finite_toSet.subset fun w hw ↦ by
    have hadj : rootedQuarterDigraph.Adj v w := mem_chi_iff.mp hw
    exact Finset.mem_coe.mpr ((mem_quarterChiFinset_iff v.1 v.2 w).mpr
      ((rootedQuarterDigraph_adj v w).mp hadj))

/-- Explicit coordinate formula for `backwardShiftFun` on `rootedQuarterDigraph`. -/
theorem backwardShiftFun_rootedQuarter
    (hfin : ∀ v, (chi rootedQuarterDigraph v).Finite) (f : ℕ × ℕ → ℂ) (i j : ℕ) :
    backwardShiftFun rootedQuarterDigraph hfin f (i, j) = f (i, j + 1) + f (i + 1, j) := by
  rw [backwardShiftFun_eq_sum_finset _ hfin f (fun u ↦ by
    rw [mem_quarterChiFinset_iff, rootedQuarterDigraph_adj]), sum_quarterChiFinset]

/-- The unrooted half-plane directed lattice graph $\tilde{G}_\infty$ on
$\mathbb{N} \times \mathbb{Z}$. -/
def unrootedHalfDigraph : Digraph (ℕ × ℤ) where
  Adj u w := (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1)

lemma unrootedHalfDigraph_def : unrootedHalfDigraph =
    ⟨fun u w ↦ (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1)⟩ := by
  rfl

@[simp, grind =] lemma unrootedHalfDigraph_adj (u w : ℕ × ℤ) :
    unrootedHalfDigraph.Adj u w ↔
      (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1) := by
  rfl

/-- Every vertex in `unrootedHalfDigraph` has a finite set of children. -/
theorem chi_finite_unrootedHalf (v : ℕ × ℤ) : (chi unrootedHalfDigraph v).Finite :=
  (quarterChiFinset v.1 v.2).finite_toSet.subset fun w hw ↦ by
    have hadj : unrootedHalfDigraph.Adj v w := mem_chi_iff.mp hw
    exact Finset.mem_coe.mpr ((mem_quarterChiFinset_iff v.1 v.2 w).mpr
      ((unrootedHalfDigraph_adj v w).mp hadj))

/-- Explicit coordinate formula for `backwardShiftFun` on `unrootedHalfDigraph`. -/
theorem backwardShiftFun_unrootedHalf
    (hfin : ∀ v, (chi unrootedHalfDigraph v).Finite) (f : ℕ × ℤ → ℂ) (i : ℕ) (j : ℤ) :
    backwardShiftFun unrootedHalfDigraph hfin f (i, j) = f (i, j + 1) + f (i + 1, j) := by
  rw [backwardShiftFun_eq_sum_finset _ hfin f (fun u ↦ by
    rw [mem_quarterChiFinset_iff, unrootedHalfDigraph_adj]), sum_quarterChiFinset]

/-- The nonnegative-column quadrant $\{p \in \mathbb{N} \times \mathbb{Z} \mid 0 \le p.2\}$ inside
$\tilde{G}_\infty$. -/
def nonnegHalfSet : Set (ℕ × ℤ) := {p | 0 ≤ p.2}

lemma nonnegHalfSet_def : nonnegHalfSet = {p : ℕ × ℤ | 0 ≤ p.2} := by rfl

@[simp, grind =] lemma mem_nonnegHalfSet_iff {p : ℕ × ℤ} : p ∈ nonnegHalfSet ↔ 0 ≤ p.2 := by rfl

/-- The induced subdigraph of `unrootedHalfDigraph` on `nonnegHalfSet`, isomorphic to $G_\infty$. -/
def rootedQuarterSubDigraph : Digraph nonnegHalfSet where
  Adj v w := (w.1.1 = v.1.1 ∧ w.1.2 = v.1.2 + 1) ∨ (w.1.2 = v.1.2 ∧ w.1.1 = v.1.1 + 1)

lemma rootedQuarterSubDigraph_def : rootedQuarterSubDigraph =
    ⟨fun v w ↦ (w.1.1 = v.1.1 ∧ w.1.2 = v.1.2 + 1) ∨ (w.1.2 = v.1.2 ∧ w.1.1 = v.1.1 + 1)⟩ := by
  rfl

@[simp, grind =] lemma rootedQuarterSubDigraph_adj (v w : nonnegHalfSet) :
    rootedQuarterSubDigraph.Adj v w ↔
      (w.1.1 = v.1.1 ∧ w.1.2 = v.1.2 + 1) ∨ (w.1.2 = v.1.2 ∧ w.1.1 = v.1.1 + 1) := by
  rfl

/-- Canonical bijection between $\mathbb{N} \times \mathbb{N}$ and `nonnegHalfSet`. -/
def rootedQuarterEquivNonneg : (ℕ × ℕ) ≃ nonnegHalfSet where
  toFun p := ⟨(p.1, (p.2 : ℤ)), (mem_nonnegHalfSet_iff).mpr (Int.natCast_nonneg p.2)⟩
  invFun v := (v.1.1, v.1.2.toNat)
  left_inv p := by ext <;> simp
  right_inv v := Subtype.ext (Prod.ext rfl (Int.toNat_of_nonneg (mem_nonnegHalfSet_iff.mp v.2)))

lemma rootedQuarterEquivNonneg_def (p : ℕ × ℕ) :
    rootedQuarterEquivNonneg p =
      ⟨(p.1, (p.2 : ℤ)), (mem_nonnegHalfSet_iff).mpr (Int.natCast_nonneg p.2)⟩ := by
  rfl

@[simp, grind =] lemma rootedQuarterEquivNonneg_coe (p : ℕ × ℕ) :
    (rootedQuarterEquivNonneg p : ℕ × ℤ) = (p.1, (p.2 : ℤ)) := by
  rfl

@[simp, grind =] lemma rootedQuarterEquivNonneg_symm_apply (v : nonnegHalfSet) :
    rootedQuarterEquivNonneg.symm v = (v.1.1, v.1.2.toNat) := by
  rfl

lemma rootedQuarterSubDigraph_adj_equiv (u w : ℕ × ℕ) :
    rootedQuarterSubDigraph.Adj (rootedQuarterEquivNonneg u) (rootedQuarterEquivNonneg w) ↔
      rootedQuarterDigraph.Adj u w := by
  simp only [rootedQuarterSubDigraph_adj, rootedQuarterEquivNonneg_coe, rootedQuarterDigraph_adj]
  omega

lemma rootedQuarterDigraph_adj_equiv_symm (v w : nonnegHalfSet) :
    rootedQuarterDigraph.Adj (rootedQuarterEquivNonneg.symm v)
      (rootedQuarterEquivNonneg.symm w) ↔ rootedQuarterSubDigraph.Adj v w := by
  rw [← rootedQuarterSubDigraph_adj_equiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `rootedQuarterSubDigraph` is a subdigraph of `unrootedHalfDigraph`. -/
theorem rootedQuarterSubDigraph_sub (v w : nonnegHalfSet)
    (h : rootedQuarterSubDigraph.Adj v w) : unrootedHalfDigraph.Adj v w := by
  simpa only [rootedQuarterSubDigraph_adj, unrootedHalfDigraph_adj] using h

/-- `nonnegHalfSet` is closed under outgoing edges of `unrootedHalfDigraph`, and every outgoing
edge lies in `rootedQuarterSubDigraph`. -/
theorem rootedQuarterSubDigraph_out (v : nonnegHalfSet) (u : ℕ × ℤ)
    (h : unrootedHalfDigraph.Adj v u) :
    ∃ w : nonnegHalfSet, (w : ℕ × ℤ) = u ∧ rootedQuarterSubDigraph.Adj v w := by
  have hv : 0 ≤ v.1.2 := mem_nonnegHalfSet_iff.mp v.2
  rw [unrootedHalfDigraph_adj] at h
  have hu : 0 ≤ u.2 := by rcases h with ⟨_, h2⟩ | ⟨h2, _⟩ <;> omega
  exact ⟨⟨u, mem_nonnegHalfSet_iff.mpr hu⟩, rfl, (rootedQuarterSubDigraph_adj v _).mpr h⟩

/-- Every vertex in `rootedQuarterSubDigraph` has a finite set of children. -/
theorem chi_finite_rootedQuarterSubDigraph (v : nonnegHalfSet) :
    (chi rootedQuarterSubDigraph v).Finite :=
  subdigraph_chi_finite rootedQuarterSubDigraph_sub chi_finite_unrootedHalf v

/-- Compatibility of `backwardShiftFun` along `rootedQuarterEquivNonneg`. -/
theorem backwardShiftFun_rootedQuarterSubDigraph
    (hfin : ∀ v, (chi rootedQuarterSubDigraph v).Finite) (g : nonnegHalfSet → ℂ) (u : ℕ × ℕ) :
    backwardShiftFun rootedQuarterSubDigraph hfin g (rootedQuarterEquivNonneg u) =
      backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter
        (g ∘ rootedQuarterEquivNonneg) u := by
  classical
  let s : Finset nonnegHalfSet :=
    (quarterChiFinset u.1 u.2).map rootedQuarterEquivNonneg.toEmbedding
  have hs : ∀ w : nonnegHalfSet,
      w ∈ s ↔ rootedQuarterSubDigraph.Adj (rootedQuarterEquivNonneg u) w := fun w ↦ by
    obtain ⟨u', rfl⟩ := rootedQuarterEquivNonneg.surjective w
    rw [rootedQuarterSubDigraph_adj_equiv]; simp [s, mem_quarterChiFinset_iff]
  rw [backwardShiftFun_eq_sum_finset _ hfin g hs, Finset.sum_map,
    backwardShiftFun_eq_sum_finset _ chi_finite_rootedQuarter _
      (fun w ↦ by rw [mem_quarterChiFinset_iff, rootedQuarterDigraph_adj])]
  rfl

end LatticeDigraphs

/-! ### 2. Boundedness criteria on $\ell^p(V, \mu)$ and $c_0(V, \mu)$ -/

section BoundednessEngine

/-- **Necessity of the edge weight bound on $\ell^p(V, \mu)$**: if $B$ is a continuous linear
operator on `WeightedLp μ hμ p` (`1 ≤ p`) realizing `backwardShiftFun G`, then
`‖μ v‖ ≤ ‖B‖ * ‖μ u‖` for every directed edge `v → u` in `G`. -/
theorem norm_mul_le_opNorm_mul_adj_lp {V : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {G : Digraph V} {hfin : ∀ v, (chi G v).Finite} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v) {v u : V} (hadj : G.Adj v u) :
    ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ := by
  classical
  let eu := weightedLpBasisVec μ hμ p u
  have hval : B eu v = 1 := by
    rw [hB eu v, show (eu : V → ℂ) = fun w ↦ if w = u then 1 else 0 from
      funext (weightedLpBasisVec_apply u), backwardShiftFun_basisVec G hfin u v]; simp [hadj]
  calc ‖μ v‖ = ‖μ v * B eu v‖ := by rw [hval, mul_one]
    _ ≤ ‖B eu‖ := weightedLp_norm_mul_apply_le_norm (B eu) v
    _ ≤ ‖B‖ * ‖eu‖ := B.le_opNorm eu
    _ = ‖B‖ * ‖μ u‖ := by rw [norm_weightedLpBasisVec]

/-- **Necessity of the edge weight bound on $c_0(V, \mu)$**: if $B$ is a continuous linear operator
on `WeightedC0 μ hμ` realizing `backwardShiftFun G`, then `‖μ v‖ ≤ ‖B‖ * ‖μ u‖` for every directed
edge `v → u` in `G`. -/
theorem norm_mul_le_opNorm_mul_adj_c0 {V : Type*}
    {G : Digraph V} {hfin : ∀ v, (chi G v).Finite} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun G hfin f v) {v u : V} (hadj : G.Adj v u) :
    ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ := by
  classical
  let eu := WeightedC0.basisVec μ hμ u
  have hval : B eu v = 1 := by
    rw [hB eu v, show (eu : V → ℂ) = fun w ↦ if w = u then 1 else 0 from
      funext (WeightedC0.basisVec_apply u), backwardShiftFun_basisVec G hfin u v]; simp [hadj]
  calc ‖μ v‖ = ‖μ v * B eu v‖ := by rw [hval, mul_one]
    _ ≤ ‖B eu‖ := WeightedC0.norm_mul_apply_le_norm (B eu) v
    _ ≤ ‖B‖ * ‖eu‖ := B.le_opNorm eu
    _ = ‖B‖ * ‖μ u‖ := by rw [WeightedC0.norm_basisVec]

private def optShift {V : Type*} (φ : V → Option V) (f : V → ℂ) (v : V) : ℂ :=
  match φ v with | some u => f u | none => 0

private lemma optShift_add {V : Type*} (φ : V → Option V) (f g : V → ℂ) (v : V) :
    optShift φ (f + g) v = optShift φ f v + optShift φ g v := by
  dsimp only [optShift, Pi.add_apply]; cases φ v <;> simp

private lemma optShift_smul {V : Type*} (φ : V → Option V) (c : ℂ) (f : V → ℂ) (v : V) :
    optShift φ (c • f) v = c * optShift φ f v := by
  dsimp only [optShift, Pi.smul_apply, smul_eq_mul]; cases φ v <;> simp

private lemma norm_mul_optShift_le {V : Type*} {φ : V → Option V} {μ : V → ℂ} {C : ℝ}
    (hbdd : ∀ v u, φ v = some u → ‖μ v‖ ≤ C * ‖μ u‖) (f : V → ℂ) {v u : V} (hφ : φ v = some u) :
    ‖μ v * optShift φ f v‖ ≤ C * ‖μ u * f u‖ := by
  have hval : optShift φ f v = f u := by simp [optShift, hφ]
  rw [hval, norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbdd v u hφ) (norm_nonneg (f u))

private lemma sum_optShift_rpow_le {V : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {φ : V → Option V} (hinj : ∀ ⦃v₁ v₂ u : V⦄, φ v₁ = some u → φ v₂ = some u → v₁ = v₂)
    {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, φ v = some u → ‖μ v‖ ≤ C * ‖μ u‖) (f : WeightedLp μ hμ p) (s : Finset V) :
    ∑ v ∈ s, ‖μ v * optShift φ f v‖ ^ p.toReal ≤ (C * ‖f‖) ^ p.toReal := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let s' : Finset V := s.filter fun v ↦ (φ v).isSome
  let uOf : V → V := fun v ↦ (φ v).getD v
  have hsub : ∑ v ∈ s, ‖μ v * optShift φ f v‖ ^ p.toReal =
      ∑ v ∈ s', ‖μ v * optShift φ f v‖ ^ p.toReal := by
    refine (Finset.sum_subset (Finset.filter_subset _ s) fun v hvs hvnot ↦ ?_).symm
    cases hEq : φ v with
    | none => simp [optShift, hEq, Real.zero_rpow hp_pos.ne']
    | some u => exact absurd (Finset.mem_filter.mpr ⟨hvs, by simp [hEq]⟩) hvnot
  have hs'_some : ∀ v ∈ s', φ v = some (uOf v) := fun v hv ↦ by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2; simp [uOf, hu]
  have hinjOn : Set.InjOn uOf (s' : Set V) := fun v₁ hv₁ v₂ hv₂ heq ↦
    hinj (hs'_some v₁ hv₁) (heq ▸ hs'_some v₂ hv₂)
  rw [hsub]
  calc ∑ v ∈ s', ‖μ v * optShift φ f v‖ ^ p.toReal
      ≤ ∑ v ∈ s', (C * ‖μ (uOf v) * f (uOf v)‖) ^ p.toReal := Finset.sum_le_sum fun v hv ↦
        Real.rpow_le_rpow (norm_nonneg _) (norm_mul_optShift_le hbdd f (hs'_some v hv)) hp_pos.le
    _ = C ^ p.toReal * ∑ v ∈ s', ‖μ (uOf v) * f (uOf v)‖ ^ p.toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Real.mul_rpow hC.le (norm_nonneg _)
    _ = C ^ p.toReal * ∑ u ∈ s'.image uOf, ‖μ u * f u‖ ^ p.toReal := by
        rw [Finset.sum_image (f := fun u ↦ ‖μ u * f u‖ ^ p.toReal) hinjOn]
    _ ≤ C ^ p.toReal * ‖f‖ ^ p.toReal := by
        rw [← norm_toUnweightedLp f]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC.le _)
        simpa only [toUnweightedLp_apply] using
          lp.sum_rpow_le_norm_rpow hp_pos (toUnweightedLp f) (s'.image uOf)
    _ = (C * ‖f‖) ^ p.toReal := (Real.mul_rpow hC.le (norm_nonneg f)).symm

private noncomputable def mkOptShiftCLMLp {V : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (φ : V → Option V) (hinj : ∀ ⦃v₁ v₂ u : V⦄, φ v₁ = some u → φ v₂ = some u → v₁ = v₂)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, φ v = some u → ‖μ v‖ ≤ C * ‖μ u‖) :
    WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkWeightedLp (μ := μ) (hμ := hμ) (optShift φ f)
        (mem_of_forall_sum_le_weightedLp (sum_optShift_rpow_le hp hinj hC hbdd f))
      map_add' := fun f g ↦ SequenceSpace.WeightedLp.ext fun v ↦ by
        simp only [mkWeightedLp_apply, SequenceSpace.WeightedLp.coe_add, Pi.add_apply]
        exact optShift_add φ f g v
      map_smul' := fun c f ↦ SequenceSpace.WeightedLp.ext fun v ↦ by
        simp only [mkWeightedLp_apply, RingHom.id_apply, SequenceSpace.WeightedLp.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        exact optShift_smul φ c f v }
    C fun f ↦ norm_le_of_forall_sum_le_weightedLp
      (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp)
      (mul_nonneg hC.le (norm_nonneg f)) fun s ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, mkWeightedLp_apply] using
          sum_optShift_rpow_le hp hinj hC hbdd f s

private lemma mkOptShiftCLMLp_apply {V : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (φ : V → Option V) (hinj : ∀ ⦃v₁ v₂ u : V⦄, φ v₁ = some u → φ v₂ = some u → v₁ = v₂)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, φ v = some u → ‖μ v‖ ≤ C * ‖μ u‖)
    (f : WeightedLp μ hμ p) (v : V) :
    mkOptShiftCLMLp hp φ hinj μ hμ hC hbdd f v = optShift φ f v := by
  simp [mkOptShiftCLMLp]

private lemma tendsto_optShift_cofinite {V : Type*}
    {φ : V → Option V} (hinj : ∀ ⦃v₁ v₂ u : V⦄, φ v₁ = some u → φ v₂ = some u → v₁ = v₂)
    {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, φ v = some u → ‖μ v‖ ≤ C * ‖μ u‖) (f : WeightedC0 μ hμ) :
    Filter.Tendsto (fun v ↦ μ v * optShift φ f v) Filter.cofinite (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ Filter.eventually_cofinite.mpr ?_
  have hF : {u : V | ¬ dist (μ u * f u) 0 < ε / C}.Finite :=
    Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp f.tendsto_mul (ε / C) (div_pos hε hC))
  let uOf : V → V := fun v ↦ (φ v).getD v
  let S : Set V := {v : V | ¬ dist (μ v * optShift φ f v) 0 < ε}
  have hS_some : ∀ v ∈ S, φ v = some (uOf v) := fun v hv ↦ by
    rw [Set.mem_ofPred_eq] at hv; cases hEq : φ v with
    | none => simp only [optShift, hEq, mul_zero, dist_self] at hv; exact (hv hε).elim
    | some u => simp [uOf, hEq]
  have hmaps : Set.MapsTo uOf S {u : V | ¬ dist (μ u * f u) 0 < ε / C} := fun v hv ↦ by
    have hφ := hS_some v hv; rw [Set.mem_ofPred_eq] at hv ⊢
    intro hlt; apply hv; rw [dist_zero_right] at hlt ⊢
    exact (norm_mul_optShift_le hbdd f hφ).trans_lt ((lt_div_iff₀' hC).mp hlt)
  exact hF.of_injOn hmaps fun v₁ hv₁ v₂ hv₂ heq ↦
    hinj (hS_some v₁ hv₁) (heq ▸ hS_some v₂ hv₂)

private lemma norm_optShift_c0_le {V : Type*}
    {φ : V → Option V} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, φ v = some u → ‖μ v‖ ≤ C * ‖μ u‖) (f : WeightedC0 μ hμ) (v : V) :
    ‖μ v * optShift φ f v‖ ≤ C * ‖f‖ := by
  cases hEq : φ v with
  | none => simp only [optShift, hEq, mul_zero, norm_zero]; exact mul_nonneg hC.le (norm_nonneg f)
  | some u =>
    exact (norm_mul_optShift_le hbdd f hEq).trans
      (mul_le_mul_of_nonneg_left (WeightedC0.norm_mul_apply_le_norm f u) hC.le)

private noncomputable def mkOptShiftCLMC0 {V : Type*}
    (φ : V → Option V) (hinj : ∀ ⦃v₁ v₂ u : V⦄, φ v₁ = some u → φ v₂ = some u → v₁ = v₂)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, φ v = some u → ‖μ v‖ ≤ C * ‖μ u‖) :
    WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨optShift φ f, tendsto_optShift_cofinite hinj hC hbdd f⟩
      map_add' := fun f g ↦ WeightedC0.ext fun v ↦ optShift_add φ f g v
      map_smul' := fun c f ↦ WeightedC0.ext fun v ↦ optShift_smul φ c f v }
    C fun f ↦ WeightedC0.norm_le_of_forall_le (mul_nonneg hC.le (norm_nonneg f))
      (norm_optShift_c0_le hC hbdd f)

private theorem exists_backwardShiftCLM_lp_of_two_optShifts {V : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {G : Digraph V} (hfin : ∀ v, (chi G v).Finite)
    (φ₁ φ₂ : V → Option V)
    (hinj₁ : ∀ ⦃v₁ v₂ u : V⦄, φ₁ v₁ = some u → φ₁ v₂ = some u → v₁ = v₂)
    (hinj₂ : ∀ ⦃v₁ v₂ u : V⦄, φ₂ v₁ = some u → φ₂ v₂ = some u → v₁ = v₂)
    (hadj₁ : ∀ v u, φ₁ v = some u → G.Adj v u) (hadj₂ : ∀ v u, φ₂ v = some u → G.Adj v u)
    (hsplit : ∀ (f : V → ℂ) (v : V),
      backwardShiftFun G hfin f v = optShift φ₁ f v + optShift φ₂ f v)
    {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, G.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      (∀ f v, B f v = backwardShiftFun G hfin f v) ∧ ‖B‖ ≤ 2 * C := by
  let T₁ := mkOptShiftCLMLp hp φ₁ hinj₁ μ hμ hC fun v u h ↦ hbdd v u (hadj₁ v u h)
  let T₂ := mkOptShiftCLMLp hp φ₂ hinj₂ μ hμ hC fun v u h ↦ hbdd v u (hadj₂ v u h)
  refine ⟨T₁ + T₂, fun f v ↦ ?_, ?_⟩
  · rw [add_apply, SequenceSpace.WeightedLp.coe_add, Pi.add_apply,
      mkOptShiftCLMLp_apply, mkOptShiftCLMLp_apply, hsplit]
  · have h1 : ‖T₁‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
    have h2 : ‖T₂‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
    linarith [norm_add_le T₁ T₂]

private theorem exists_backwardShiftCLM_c0_of_two_optShifts {V : Type*}
    {G : Digraph V} (hfin : ∀ v, (chi G v).Finite) (φ₁ φ₂ : V → Option V)
    (hinj₁ : ∀ ⦃v₁ v₂ u : V⦄, φ₁ v₁ = some u → φ₁ v₂ = some u → v₁ = v₂)
    (hinj₂ : ∀ ⦃v₁ v₂ u : V⦄, φ₂ v₁ = some u → φ₂ v₂ = some u → v₁ = v₂)
    (hadj₁ : ∀ v u, φ₁ v = some u → G.Adj v u) (hadj₂ : ∀ v u, φ₂ v = some u → G.Adj v u)
    (hsplit : ∀ (f : V → ℂ) (v : V),
      backwardShiftFun G hfin f v = optShift φ₁ f v + optShift φ₂ f v)
    {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, G.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      (∀ f v, B f v = backwardShiftFun G hfin f v) ∧ ‖B‖ ≤ 2 * C := by
  let T₁ := mkOptShiftCLMC0 φ₁ hinj₁ μ hμ hC fun v u h ↦ hbdd v u (hadj₁ v u h)
  let T₂ := mkOptShiftCLMC0 φ₂ hinj₂ μ hμ hC fun v u h ↦ hbdd v u (hadj₂ v u h)
  refine ⟨T₁ + T₂, fun f v ↦ ?_, ?_⟩
  · rw [add_apply, WeightedC0.coe_add, Pi.add_apply, hsplit]; rfl
  · have h1 : ‖T₁‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
    have h2 : ‖T₂‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC.le _
    linarith [norm_add_le T₁ T₂]

private lemma exists_backwardShiftCLM_lp_iff_aux {V : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {G : Digraph V} {hfin : ∀ v, (chi G v).Finite} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (hsuff : ∀ {C : ℝ}, 0 < C → (∀ v u, G.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) →
      ∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
        (∀ f v, B f v = backwardShiftFun G hfin f v) ∧ ‖B‖ ≤ 2 * C) :
    (∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f v, B f v = backwardShiftFun G hfin f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, G.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨‖B‖ + 1, by positivity, fun _ u hadj ↦
    (norm_mul_le_opNorm_mul_adj_lp hB hadj).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (μ u)))⟩,
    fun ⟨_, hC, hbdd⟩ ↦ let ⟨B, hB, _⟩ := hsuff hC hbdd; ⟨B, hB⟩⟩

private lemma exists_backwardShiftCLM_c0_iff_aux {V : Type*}
    {G : Digraph V} {hfin : ∀ v, (chi G v).Finite} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (hsuff : ∀ {C : ℝ}, 0 < C → (∀ v u, G.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) →
      ∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
        (∀ f v, B f v = backwardShiftFun G hfin f v) ∧ ‖B‖ ≤ 2 * C) :
    (∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f v, B f v = backwardShiftFun G hfin f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, G.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨‖B‖ + 1, by positivity, fun _ u hadj ↦
    (norm_mul_le_opNorm_mul_adj_c0 hB hadj).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (μ u)))⟩,
    fun ⟨_, hC, hbdd⟩ ↦ let ⟨B, hB, _⟩ := hsuff hC hbdd; ⟨B, hB⟩⟩

private def stripRightOpt {α : Type*} [AddMonoidWithOne α] {m : ℕ}
    (v : Fin m × α) : Option (Fin m × α) := some (v.1, v.2 + 1)

private def stripUpOpt {α : Type*} {m : ℕ} (v : Fin m × α) : Option (Fin m × α) :=
  if h : (v.1 : ℕ) + 1 < m then some (⟨(v.1 : ℕ) + 1, h⟩, v.2) else none

private lemma stripRightOpt_inj {α : Type*} [AddMonoidWithOne α] [IsRightCancelAdd α] {m : ℕ}
    ⦃v₁ v₂ u : Fin m × α⦄ (h₁ : stripRightOpt v₁ = some u) (h₂ : stripRightOpt v₂ = some u) :
    v₁ = v₂ := by
  simp only [stripRightOpt, Option.some.injEq, Prod.ext_iff] at h₁ h₂
  exact Prod.ext (h₁.1.trans h₂.1.symm) (add_right_cancel (h₁.2.trans h₂.2.symm))

private lemma stripUpOpt_inj {α : Type*} {m : ℕ} ⦃v₁ v₂ u : Fin m × α⦄
    (h₁ : stripUpOpt v₁ = some u) (h₂ : stripUpOpt v₂ = some u) : v₁ = v₂ := by
  dsimp only [stripUpOpt] at h₁ h₂; split_ifs at h₁ with hv₁; split_ifs at h₂ with hv₂
  simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff] at h₁ h₂
  exact Prod.ext (Fin.ext (by omega)) (h₁.2.trans h₂.2.symm)

private def quarterRightOpt {α : Type*} [AddMonoidWithOne α] (v : ℕ × α) : Option (ℕ × α) :=
  some (v.1, v.2 + 1)

private def quarterUpOpt {α : Type*} (v : ℕ × α) : Option (ℕ × α) := some (v.1 + 1, v.2)

private lemma quarterRightOpt_inj {α : Type*} [AddMonoidWithOne α] [IsRightCancelAdd α]
    ⦃v₁ v₂ u : ℕ × α⦄ (h₁ : quarterRightOpt v₁ = some u) (h₂ : quarterRightOpt v₂ = some u) :
    v₁ = v₂ := by
  simp only [quarterRightOpt, Option.some.injEq, Prod.ext_iff] at h₁ h₂
  exact Prod.ext (h₁.1.trans h₂.1.symm) (add_right_cancel (h₁.2.trans h₂.2.symm))

private lemma quarterUpOpt_inj {α : Type*} ⦃v₁ v₂ u : ℕ × α⦄
    (h₁ : quarterUpOpt v₁ = some u) (h₂ : quarterUpOpt v₂ = some u) : v₁ = v₂ := by
  simp only [quarterUpOpt, Option.some.injEq, Prod.ext_iff] at h₁ h₂
  exact Prod.ext (by omega) (h₁.2.trans h₂.2.symm)

private lemma stripRight_adj {α : Type*} [AddMonoidWithOne α] {m : ℕ} (v u : Fin m × α)
    (h : stripRightOpt v = some u) :
    (u.1 = v.1 ∧ u.2 = v.2 + 1) ∨ (u.2 = v.2 ∧ (u.1 : ℕ) = (v.1 : ℕ) + 1) := by
  simp only [stripRightOpt, Option.some.injEq] at h; subst h; exact Or.inl ⟨rfl, rfl⟩

private lemma stripUp_adj {α : Type*} [AddMonoidWithOne α] {m : ℕ} (v u : Fin m × α)
    (h : stripUpOpt v = some u) :
    (u.1 = v.1 ∧ u.2 = v.2 + 1) ∨ (u.2 = v.2 ∧ (u.1 : ℕ) = (v.1 : ℕ) + 1) := by
  dsimp only [stripUpOpt] at h; split_ifs at h with hv
  simp only [Option.some.injEq] at h; subst h; exact Or.inr ⟨rfl, rfl⟩

private lemma quarterRight_adj {α : Type*} [AddMonoidWithOne α] (v u : ℕ × α)
    (h : quarterRightOpt v = some u) :
    (u.1 = v.1 ∧ u.2 = v.2 + 1) ∨ (u.2 = v.2 ∧ u.1 = v.1 + 1) := by
  simp only [quarterRightOpt, Option.some.injEq] at h; subst h; exact Or.inl ⟨rfl, rfl⟩

private lemma quarterUp_adj {α : Type*} [AddMonoidWithOne α] (v u : ℕ × α)
    (h : quarterUpOpt v = some u) :
    (u.1 = v.1 ∧ u.2 = v.2 + 1) ∨ (u.2 = v.2 ∧ u.1 = v.1 + 1) := by
  simp only [quarterUpOpt, Option.some.injEq] at h; subst h; exact Or.inr ⟨rfl, rfl⟩

end BoundednessEngine

section RootedStripBdd
variable {m : ℕ} {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}

/-- Edge weight bound on $\ell^p(V_m, \mu)$ for a bounded backward shift on $G_m$. -/
theorem norm_mul_le_opNorm_mul_adj_rootedStrip_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    {v u : Fin m × ℕ} (hadj : (rootedStripDigraph m).Adj v u) : ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ :=
  norm_mul_le_opNorm_mul_adj_lp hB hadj

/-- Edge weight bound on $c_0(V_m, \mu)$ for a bounded backward shift on $G_m$. -/
theorem norm_mul_le_opNorm_mul_adj_rootedStrip_c0
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v)
    {v u : Fin m × ℕ} (hadj : (rootedStripDigraph m).Adj v u) : ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ :=
  norm_mul_le_opNorm_mul_adj_c0 hB hadj

/-- Sufficiency of the edge weight bound for boundedness of $B$ on $\ell^p(V_m, \mu)$. -/
theorem exists_backwardShiftCLM_rootedStrip_lp_of_bdd {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {C : ℝ} (hC : 0 < C) (hbdd : ∀ v u, (rootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      (∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) (chi_finite_rootedStrip m) f v) ∧
        ‖B‖ ≤ 2 * C :=
  exists_backwardShiftCLM_lp_of_two_optShifts hp (chi_finite_rootedStrip m)
    stripRightOpt stripUpOpt stripRightOpt_inj stripUpOpt_inj stripRight_adj stripUp_adj
    (fun f ⟨i, j⟩ ↦ by
      rw [backwardShiftFun_rootedStrip]; dsimp only [optShift, stripRightOpt, stripUpOpt]
      split_ifs <;> rfl) hC hbdd

/-- Sufficiency of the edge weight bound for boundedness of $B$ on $c_0(V_m, \mu)$. -/
theorem exists_backwardShiftCLM_rootedStrip_c0_of_bdd {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, (rootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      (∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) (chi_finite_rootedStrip m) f v) ∧
        ‖B‖ ≤ 2 * C :=
  exists_backwardShiftCLM_c0_of_two_optShifts (chi_finite_rootedStrip m)
    stripRightOpt stripUpOpt stripRightOpt_inj stripUpOpt_inj stripRight_adj stripUp_adj
    (fun f ⟨i, j⟩ ↦ by
      rw [backwardShiftFun_rootedStrip]; dsimp only [optShift, stripRightOpt, stripUpOpt]
      split_ifs <;> rfl) hC hbdd

/-- **Boundedness criterion on $\ell^p(V_m, \mu)$ (`1 ≤ p < ∞`) for $G_m$**. -/
theorem exists_backwardShiftCLM_rootedStrip_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) (chi_finite_rootedStrip m) f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, (rootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  exists_backwardShiftCLM_lp_iff_aux (exists_backwardShiftCLM_rootedStrip_lp_of_bdd hp)

/-- **Boundedness criterion on $c_0(V_m, \mu)$ for $G_m$**. -/
theorem exists_backwardShiftCLM_rootedStrip_c0_iff :
    (∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) (chi_finite_rootedStrip m) f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, (rootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  exists_backwardShiftCLM_c0_iff_aux exists_backwardShiftCLM_rootedStrip_c0_of_bdd

end RootedStripBdd

section UnrootedStripBdd
variable {m : ℕ} {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}

/-- Edge weight bound on $\ell^p(\tilde{V}_m, \mu)$ for a bounded backward shift on
$\tilde{G}_m$. -/
theorem norm_mul_le_opNorm_mul_adj_unrootedStrip_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    {v u : Fin m × ℤ} (hadj : (unrootedStripDigraph m).Adj v u) : ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ :=
  norm_mul_le_opNorm_mul_adj_lp hB hadj

/-- Edge weight bound on $c_0(\tilde{V}_m, \mu)$ for a bounded backward shift on $\tilde{G}_m$. -/
theorem norm_mul_le_opNorm_mul_adj_unrootedStrip_c0
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v)
    {v u : Fin m × ℤ} (hadj : (unrootedStripDigraph m).Adj v u) : ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ :=
  norm_mul_le_opNorm_mul_adj_c0 hB hadj

/-- Sufficiency of the edge weight bound for boundedness of $B$ on $\ell^p(\tilde{V}_m, \mu)$. -/
theorem exists_backwardShiftCLM_unrootedStrip_lp_of_bdd {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {C : ℝ} (hC : 0 < C) (hbdd : ∀ v u, (unrootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      (∀ f v, B f v =
        backwardShiftFun (unrootedStripDigraph m) (chi_finite_unrootedStrip m) f v) ∧
        ‖B‖ ≤ 2 * C :=
  exists_backwardShiftCLM_lp_of_two_optShifts hp (chi_finite_unrootedStrip m)
    stripRightOpt stripUpOpt stripRightOpt_inj stripUpOpt_inj stripRight_adj stripUp_adj
    (fun f ⟨i, j⟩ ↦ by
      rw [backwardShiftFun_unrootedStrip]; dsimp only [optShift, stripRightOpt, stripUpOpt]
      split_ifs <;> rfl) hC hbdd

/-- Sufficiency of the edge weight bound for boundedness of $B$ on $c_0(\tilde{V}_m, \mu)$. -/
theorem exists_backwardShiftCLM_unrootedStrip_c0_of_bdd {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, (unrootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      (∀ f v, B f v =
        backwardShiftFun (unrootedStripDigraph m) (chi_finite_unrootedStrip m) f v) ∧
        ‖B‖ ≤ 2 * C :=
  exists_backwardShiftCLM_c0_of_two_optShifts (chi_finite_unrootedStrip m)
    stripRightOpt stripUpOpt stripRightOpt_inj stripUpOpt_inj stripRight_adj stripUp_adj
    (fun f ⟨i, j⟩ ↦ by
      rw [backwardShiftFun_unrootedStrip]; dsimp only [optShift, stripRightOpt, stripUpOpt]
      split_ifs <;> rfl) hC hbdd

/-- **Boundedness criterion on $\ell^p(\tilde{V}_m, \mu)$ (`1 ≤ p < ∞`) for $\tilde{G}_m$**. -/
theorem exists_backwardShiftCLM_unrootedStrip_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) (chi_finite_unrootedStrip m) f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, (unrootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  exists_backwardShiftCLM_lp_iff_aux (exists_backwardShiftCLM_unrootedStrip_lp_of_bdd hp)

/-- **Boundedness criterion on $c_0(\tilde{V}_m, \mu)$ for $\tilde{G}_m$**. -/
theorem exists_backwardShiftCLM_unrootedStrip_c0_iff :
    (∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) (chi_finite_unrootedStrip m) f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, (unrootedStripDigraph m).Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  exists_backwardShiftCLM_c0_iff_aux exists_backwardShiftCLM_unrootedStrip_c0_of_bdd

end UnrootedStripBdd

section RootedQuarterBdd
variable {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}

/-- Edge weight bound on $\ell^p(V_\infty, \mu)$ for a bounded backward shift on $G_\infty$. -/
theorem norm_mul_le_opNorm_mul_adj_rootedQuarter_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {v u : ℕ × ℕ} (hadj : rootedQuarterDigraph.Adj v u) : ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ :=
  norm_mul_le_opNorm_mul_adj_lp hB hadj

/-- Edge weight bound on $c_0(V_\infty, \mu)$ for a bounded backward shift on $G_\infty$. -/
theorem norm_mul_le_opNorm_mul_adj_rootedQuarter_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v)
    {v u : ℕ × ℕ} (hadj : rootedQuarterDigraph.Adj v u) : ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ :=
  norm_mul_le_opNorm_mul_adj_c0 hB hadj

/-- Sufficiency of the edge weight bound for boundedness of $B$ on $\ell^p(V_\infty, \mu)$. -/
theorem exists_backwardShiftCLM_rootedQuarter_lp_of_bdd {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {C : ℝ} (hC : 0 < C) (hbdd : ∀ v u, rootedQuarterDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      (∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ∧
        ‖B‖ ≤ 2 * C :=
  exists_backwardShiftCLM_lp_of_two_optShifts hp chi_finite_rootedQuarter
    quarterRightOpt quarterUpOpt quarterRightOpt_inj quarterUpOpt_inj quarterRight_adj quarterUp_adj
    (fun f ⟨i, j⟩ ↦ backwardShiftFun_rootedQuarter chi_finite_rootedQuarter f i j) hC hbdd

/-- Sufficiency of the edge weight bound for boundedness of $B$ on $c_0(V_\infty, \mu)$. -/
theorem exists_backwardShiftCLM_rootedQuarter_c0_of_bdd {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, rootedQuarterDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      (∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ∧
        ‖B‖ ≤ 2 * C :=
  exists_backwardShiftCLM_c0_of_two_optShifts chi_finite_rootedQuarter
    quarterRightOpt quarterUpOpt quarterRightOpt_inj quarterUpOpt_inj quarterRight_adj quarterUp_adj
    (fun f ⟨i, j⟩ ↦ backwardShiftFun_rootedQuarter chi_finite_rootedQuarter f i j) hC hbdd

/-- **Boundedness criterion on $\ell^p(V_\infty, \mu)$ (`1 ≤ p < ∞`) for $G_\infty$**. -/
theorem exists_backwardShiftCLM_rootedQuarter_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, rootedQuarterDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  exists_backwardShiftCLM_lp_iff_aux (exists_backwardShiftCLM_rootedQuarter_lp_of_bdd hp)

/-- **Boundedness criterion on $c_0(V_\infty, \mu)$ for $G_\infty$**. -/
theorem exists_backwardShiftCLM_rootedQuarter_c0_iff :
    (∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, rootedQuarterDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  exists_backwardShiftCLM_c0_iff_aux exists_backwardShiftCLM_rootedQuarter_c0_of_bdd

end RootedQuarterBdd

section UnrootedHalfBdd
variable {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}

/-- Edge weight bound on $\ell^p(\tilde{V}_\infty, \mu)$ for a bounded backward shift on
$\tilde{G}_\infty$. -/
theorem norm_mul_le_opNorm_mul_adj_unrootedHalf_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun unrootedHalfDigraph hfin f v)
    {v u : ℕ × ℤ} (hadj : unrootedHalfDigraph.Adj v u) : ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ :=
  norm_mul_le_opNorm_mul_adj_lp hB hadj

/-- Edge weight bound on $c_0(\tilde{V}_\infty, \mu)$ for a bounded backward shift on
$\tilde{G}_\infty$. -/
theorem norm_mul_le_opNorm_mul_adj_unrootedHalf_c0
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun unrootedHalfDigraph hfin f v)
    {v u : ℕ × ℤ} (hadj : unrootedHalfDigraph.Adj v u) : ‖μ v‖ ≤ ‖B‖ * ‖μ u‖ :=
  norm_mul_le_opNorm_mul_adj_c0 hB hadj

/-- Sufficiency of the edge weight bound for boundedness of $B$ on
$\ell^p(\tilde{V}_\infty, \mu)$. -/
theorem exists_backwardShiftCLM_unrootedHalf_lp_of_bdd {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {C : ℝ} (hC : 0 < C) (hbdd : ∀ v u, unrootedHalfDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      (∀ f v, B f v = backwardShiftFun unrootedHalfDigraph chi_finite_unrootedHalf f v) ∧
        ‖B‖ ≤ 2 * C :=
  exists_backwardShiftCLM_lp_of_two_optShifts hp chi_finite_unrootedHalf
    quarterRightOpt quarterUpOpt quarterRightOpt_inj quarterUpOpt_inj quarterRight_adj quarterUp_adj
    (fun f ⟨i, j⟩ ↦ backwardShiftFun_unrootedHalf chi_finite_unrootedHalf f i j) hC hbdd

/-- Sufficiency of the edge weight bound for boundedness of $B$ on $c_0(\tilde{V}_\infty, \mu)$. -/
theorem exists_backwardShiftCLM_unrootedHalf_c0_of_bdd {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ v u, unrootedHalfDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) :
    ∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      (∀ f v, B f v = backwardShiftFun unrootedHalfDigraph chi_finite_unrootedHalf f v) ∧
        ‖B‖ ≤ 2 * C :=
  exists_backwardShiftCLM_c0_of_two_optShifts chi_finite_unrootedHalf
    quarterRightOpt quarterUpOpt quarterRightOpt_inj quarterUpOpt_inj quarterRight_adj quarterUp_adj
    (fun f ⟨i, j⟩ ↦ backwardShiftFun_unrootedHalf chi_finite_unrootedHalf f i j) hC hbdd

/-- **Boundedness criterion on $\ell^p(\tilde{V}_\infty, \mu)$ (`1 ≤ p < ∞`) for
$\tilde{G}_\infty$**. -/
theorem exists_backwardShiftCLM_unrootedHalf_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f v, B f v = backwardShiftFun unrootedHalfDigraph chi_finite_unrootedHalf f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, unrootedHalfDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  exists_backwardShiftCLM_lp_iff_aux (exists_backwardShiftCLM_unrootedHalf_lp_of_bdd hp)

/-- **Boundedness criterion on $c_0(\tilde{V}_\infty, \mu)$ for $\tilde{G}_\infty$**. -/
theorem exists_backwardShiftCLM_unrootedHalf_c0_iff :
    (∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f v, B f v = backwardShiftFun unrootedHalfDigraph chi_finite_unrootedHalf f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ v u, unrootedHalfDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖ :=
  exists_backwardShiftCLM_c0_iff_aux exists_backwardShiftCLM_unrootedHalf_c0_of_bdd

end UnrootedHalfBdd

end Papers.arxiv_2312_13934
