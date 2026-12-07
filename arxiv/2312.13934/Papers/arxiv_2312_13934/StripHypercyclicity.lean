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

public import Papers.arxiv_2312_13934.StripEngines

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Hypercyclicity and Weak Mixing on Finite-Height Strip Lattice Graphs

This module formalizes the complete characterizations of hypercyclicity and weak mixing for
backward shifts on the rooted finite-height strip $G_m$ and the unrooted
finite-height strip $\tilde{G}_m$ over $\ell^p(V, \mu)$ ($1 \le p < \infty$)
and $c_0(V, \mu)$ (`arXiv:2312.13934v2`, Sections 2–3), together with explicit `Chi^n` and `Par^n`
neighborhood formulas on $G_m$ and concrete non-degenerate intended-domain witnesses on $G_2$ and
$\tilde{G}_2$. All results are proved under standard Lean axioms.

## Main declarations

- **Iterated neighborhoods on $G_m$ (`main.tex`, lines 528–529)**:
  `Papers.arxiv_2312_13934.mem_chiPow_rootedStrip_iff`,
  `Papers.arxiv_2312_13934.chiPow_rootedStrip_of_le`,
  `Papers.arxiv_2312_13934.mem_parPow_rootedStrip_shifted_iff`,
  `Papers.arxiv_2312_13934.parPow_rootedStrip_shifted_of_le`.
- **Rooted strip $G_m$**:
  `Papers.arxiv_2312_13934.rootedStrip_hypercyclic_tfae_lp`,
  `Papers.arxiv_2312_13934.rootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_lp`,
  `Papers.arxiv_2312_13934.rootedStrip_isHypercyclic_iff_tendsto_lp`,
  `Papers.arxiv_2312_13934.rootedStrip_isHypercyclic_iff_tendsto_col_zero_lp`,
  `Papers.arxiv_2312_13934.rootedStrip_isHypercyclic_iff_tendsto_strictMono_lp`,
  `Papers.arxiv_2312_13934.rootedStrip_hypercyclic_tfae_c0`,
  `Papers.arxiv_2312_13934.rootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_c0`,
  `Papers.arxiv_2312_13934.rootedStrip_isHypercyclic_iff_tendsto_c0`,
  `Papers.arxiv_2312_13934.rootedStrip_isHypercyclic_iff_tendsto_col_zero_c0`,
  `Papers.arxiv_2312_13934.rootedStrip_isHypercyclic_iff_tendsto_strictMono_c0`.
- **Unrooted strip $\tilde{G}_m$**:
  `Papers.arxiv_2312_13934.unrootedStrip_hypercyclic_tfae_lp`,
  `Papers.arxiv_2312_13934.unrootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_lp`,
  `Papers.arxiv_2312_13934.unrootedStrip_isHypercyclic_iff_tendsto_lp`,
  `Papers.arxiv_2312_13934.unrootedStrip_isHypercyclic_iff_tendsto_strictMono_lp`,
  `Papers.arxiv_2312_13934.unrootedStrip_hypercyclic_tfae_c0`,
  `Papers.arxiv_2312_13934.unrootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_c0`,
  `Papers.arxiv_2312_13934.unrootedStrip_isHypercyclic_iff_tendsto_c0`,
  `Papers.arxiv_2312_13934.unrootedStrip_isHypercyclic_iff_tendsto_strictMono_c0`.
- **Concrete non-degenerate witnesses on $G_2$ and $\tilde{G}_2$**:
  `exists_rootedStrip2_isTopologicallyWeaklyMixing_and_isHypercyclic_lp`,
  `exists_rootedStrip2_isTopologicallyWeaklyMixing_and_isHypercyclic_c0`,
  `exists_rootedStrip2_not_isHypercyclic_lp`,
  `exists_rootedStrip2_not_isHypercyclic_c0`,
  `exists_unrootedStrip2_isTopologicallyWeaklyMixing_and_isHypercyclic_lp`,
  `exists_unrootedStrip2_isTopologicallyWeaklyMixing_and_isHypercyclic_c0`,
  `exists_unrootedStrip2_not_isHypercyclic_lp`,
  `exists_unrootedStrip2_not_isHypercyclic_c0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Sections 2–3):

- Section 3 (`main.tex` lines 528–529, `Chi^n` and `Par^n` on $G_m$):
  `chiPow_rootedStrip_of_le`, `parPow_rootedStrip_shifted_of_le`.
- Theorem `\label{t1}` (`main.tex` lines 395–421, `\eqref{gop}` and `\eqref{gop5}`):
  `rootedStrip_hypercyclic_tfae_lp`, `rootedStrip_hypercyclic_tfae_c0`.
- Theorem `\label{un1}` (`main.tex` lines 431–450, `\eqref{ung}`):
  `unrootedStrip_hypercyclic_tfae_lp`, `unrootedStrip_hypercyclic_tfae_c0`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Iterated child and parent neighborhoods on $G_m$ -/

section RootedStripNeighborhoods

/-- Explicit characterization of the $n$-th child generation `chiPow (rootedStripDigraph m) n`
for any `n : ℕ`. -/
theorem mem_chiPow_rootedStrip_iff (m n : ℕ) (i : Fin m) (j : ℕ) (w : Fin m × ℕ) :
    w ∈ chiPow (rootedStripDigraph m) n (i, j) ↔
      ∃ l : ℕ, l ≤ n ∧ ∃ h : i.1 + l < m, w = (⟨i.1 + l, h⟩, j + (n - l)) := by
  induction n generalizing w with
  | zero =>
    simp only [chiPow_zero, Set.mem_singleton_iff, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, i.isLt, rfl⟩
    · rintro ⟨l, rfl, _, hw⟩; simpa using hw
  | succ n ih =>
    rw [mem_chiPow_succ_iff]
    constructor
    · rintro ⟨u, hu, hadj⟩
      obtain ⟨l, hln, hl_lt, rfl⟩ := (ih u).mp hu
      rw [rootedStripDigraph_adj] at hadj
      rcases hadj with ⟨hw1, hw2⟩ | ⟨hw2, hw1⟩
      · refine ⟨l, Nat.le_succ_of_le hln, hl_lt, Prod.ext hw1 ?_⟩
        rw [hw2]; dsimp only; omega
      · have hl1 : i.1 + (l + 1) < m := by dsimp only at hw1; omega
        refine ⟨l + 1, Nat.succ_le_succ hln, hl1, Prod.ext (Fin.ext ?_) ?_⟩
        · dsimp only at hw1 ⊢; omega
        · rw [hw2]; dsimp only; omega
    · rintro ⟨l, hln, hl_lt, hw⟩
      rcases eq_or_lt_of_le hln with rfl | hl_lt_n
      · have hn_lt : i.1 + n < m := by omega
        refine ⟨(⟨i.1 + n, hn_lt⟩, j), (ih _).mpr ⟨n, le_rfl, hn_lt, by simp⟩, ?_⟩
        rw [hw, rootedStripDigraph_adj]; right
        exact ⟨by simp, by dsimp only; omega⟩
      · have hln' : l ≤ n := Nat.lt_succ_iff.mp hl_lt_n
        refine ⟨(⟨i.1 + l, hl_lt⟩, j + (n - l)), (ih _).mpr ⟨l, hln', hl_lt, rfl⟩, ?_⟩
        rw [hw, rootedStripDigraph_adj]; left
        exact ⟨rfl, by dsimp only; omega⟩

/-- For `m ≤ n`, the $n$-th child generation `Chi^n(v_{i,j})` on $G_m$ equals
`{(r, j + n + i - r) | i ≤ r}`. -/
theorem chiPow_rootedStrip_of_le {m n : ℕ} (hn : m ≤ n) (i : Fin m) (j : ℕ) :
    chiPow (rootedStripDigraph m) n (i, j) =
      {w : Fin m × ℕ | i ≤ w.1 ∧ w.2 = j + n + i.1 - w.1.1} := by
  ext ⟨r, b⟩; rw [mem_chiPow_rootedStrip_iff]
  have hr_lt : r.1 < m := r.isLt
  have hi_lt : i.1 < m := i.isLt
  constructor
  · rintro ⟨l, hln, hl_lt, heq⟩
    simp only [Prod.ext_iff, Fin.ext_iff] at heq
    obtain ⟨hr, hb⟩ := heq
    refine ⟨Fin.mk_le_mk.mpr (by omega), ?_⟩
    dsimp only; omega
  · rintro ⟨hir, hb⟩
    have hir_nat : i.1 ≤ r.1 := Fin.mk_le_mk.mp hir
    dsimp only at hb
    refine ⟨r.1 - i.1, by omega, by omega, Prod.ext (Fin.ext ?_) ?_⟩
    · dsimp only; omega
    · dsimp only; omega

/-- Explicit characterization of the $t$-th parent generation `parPow (rootedStripDigraph m) t`
of `(i, j + n)` for `t ≤ n`. -/
theorem mem_parPow_rootedStrip_shifted_iff (m : ℕ) {t n : ℕ} (ht : t ≤ n)
    (i : Fin m) (j : ℕ) (u : Fin m × ℕ) :
    u ∈ parPow (rootedStripDigraph m) t (i, j + n) ↔
      ∃ l : ℕ, l ≤ t ∧ l ≤ i.1 ∧ u = (⟨i.1 - l, by omega⟩, j + (n - t) + l) := by
  induction t generalizing u with
  | zero =>
    simp only [parPow_zero, Set.mem_singleton_iff, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, Nat.zero_le _, by simp⟩
    · rintro ⟨l, rfl, _, hu⟩; simpa using hu
  | succ t ih =>
    rw [mem_parPow_succ_iff]
    constructor
    · rintro ⟨w, hw, hadj⟩
      obtain ⟨l, hlt, hli, rfl⟩ := (ih (Nat.le_of_succ_le ht) w).mp hw
      rw [rootedStripDigraph_adj] at hadj
      rcases hadj with ⟨hw1, hw2⟩ | ⟨hw2, hw1⟩
      · refine ⟨l, Nat.le_succ_of_le hlt, hli, Prod.ext hw1.symm ?_⟩
        dsimp only at hw2; omega
      · have hli1 : l + 1 ≤ i.1 := by dsimp only at hw1; omega
        refine ⟨l + 1, Nat.succ_le_succ hlt, hli1, Prod.ext (Fin.ext ?_) ?_⟩
        · dsimp only at hw1 ⊢; omega
        · dsimp only at hw2; omega
    · rintro ⟨l, hlt, hli, hu⟩
      rcases eq_or_lt_of_le hlt with rfl | hl_lt_t
      · refine ⟨(⟨i.1 - t, by omega⟩, j + (n - t) + t),
            (ih (Nat.le_of_succ_le ht) _).mpr ⟨t, le_rfl, by omega, rfl⟩, ?_⟩
        rw [hu, rootedStripDigraph_adj]; right
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · have hlt' : l ≤ t := Nat.lt_succ_iff.mp hl_lt_t
        refine ⟨(⟨i.1 - l, by omega⟩, j + (n - t) + l),
            (ih (Nat.le_of_succ_le ht) _).mpr ⟨l, hlt', hli, rfl⟩, ?_⟩
        rw [hu, rootedStripDigraph_adj]; left
        exact ⟨rfl, by dsimp only; omega⟩

/-- For `m ≤ n`, the $n$-th parent generation `Par^n(v_{i, j + n})` on $G_m$ equals
`{(r, j + i - r) | r ≤ i}`. -/
theorem parPow_rootedStrip_shifted_of_le {m n : ℕ} (hn : m ≤ n) (i : Fin m) (j : ℕ) :
    parPow (rootedStripDigraph m) n (i, j + n) =
      {u : Fin m × ℕ | u.1 ≤ i ∧ u.2 = j + i.1 - u.1.1} := by
  ext ⟨r, b⟩; rw [mem_parPow_rootedStrip_shifted_iff m le_rfl]
  have hr_lt : r.1 < m := r.isLt
  have hi_lt : i.1 < m := i.isLt
  constructor
  · rintro ⟨l, _, hli, heq⟩
    simp only [Prod.ext_iff, Fin.ext_iff] at heq
    obtain ⟨hr, hb⟩ := heq
    refine ⟨Fin.mk_le_mk.mpr (by omega), ?_⟩
    dsimp only; omega
  · rintro ⟨hri, hb⟩
    have hri_nat : r.1 ≤ i.1 := Fin.mk_le_mk.mp hri
    dsimp only at hb
    refine ⟨i.1 - r.1, by omega, by omega, Prod.ext (Fin.ext ?_) ?_⟩
    · dsimp only; omega
    · dsimp only; omega

end RootedStripNeighborhoods

/-! ### 2. Shift-invariance helper for positive strictly increasing sequences -/

section SubsequenceShift

private lemma exists_strictMono_pos_iff_exists_strictMono {P : (ℕ → ℕ) → Prop}
    (hshift : ∀ n : ℕ → ℕ, StrictMono n → P n → P (fun k ↦ n (k + 1))) :
    (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ P n) ↔
      (∃ n : ℕ → ℕ, StrictMono n ∧ P n) := by
  refine ⟨fun ⟨n, hn, _, hP⟩ ↦ ⟨n, hn, hP⟩, fun ⟨n, hn, hP⟩ ↦ ⟨fun k ↦ n (k + 1),
    fun _ _ hab ↦ hn (Nat.succ_lt_succ hab), fun k ↦ Nat.lt_of_lt_of_le (Nat.succ_pos k)
      (hn.id_le (k + 1)), hshift n hn hP⟩⟩

end SubsequenceShift

/-! ### 3. Rooted strip $G_m$ hypercyclicity and weak mixing criterion -/

section RootedStripMain

/-- **Rooted strip backward shift equivalence (`\label{t1}` on $\ell^p(V_m, \mu)$)**:
for a bounded backward shift `B` on `WeightedLp μ hμ p` (`1 ≤ p < ∞`) over the rooted strip
$G_m$, hypercyclicity, topological weak mixing, the uniform-column-shift weight decay condition
`\eqref{gop}`, and the zero-column weight decay condition `\eqref{gop5}` are pairwise
equivalent. -/
theorem rootedStrip_hypercyclic_tfae_lp {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    List.TFAE
      [Dynamics.IsHypercyclic B,
       Dynamics.IsTopologicallyWeaklyMixing ⇑B,
       ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℕ),
         Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖)
           Filter.atTop (nhds 0),
       ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ i : Fin m,
         Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, n k)‖)
           Filter.atTop (nhds 0)] := by
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  tfae_have 1 → 3 := fun hhyp ↦
    rootedStrip_lim_of_isHypercyclic hμ (fun f v ↦ f v) (weightedLpBasisVec μ hμ p)
      SequenceSpace.WeightedLp.sub_apply SequenceSpace.WeightedLp.sum_apply
      weightedLpBasisVec_self (fun hne ↦ weightedLpBasisVec_ne hne)
      weightedLp_norm_mul_apply_le_norm (rootedStrip_pow_apply_range_lp hB) hhyp
  tfae_have 3 → 4 := fun ⟨n, hn, hn_pos, hlim⟩ ↦ ⟨n, hn, hn_pos, fun i ↦ by simpa using hlim i 0⟩
  tfae_have 4 → 3 := fun ⟨n, hn, _, hlim⟩ ↦
    rootedStrip_diag_of_col_zero (C := ‖B‖ + 1) (by positivity)
      (fun _ u hadj ↦ (norm_mul_le_opNorm_mul_adj_rootedStrip_lp hB hadj).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      hn hlim
  tfae_have 3 → 2 := fun ⟨n, hn, _, hlim⟩ ↦
    (isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mp <|
      rootedStrip_prodMap_of_lim (weightedLpBasisVec μ hμ p) norm_weightedLpBasisVec
        (dense_span_weightedLpBasisVec hp) (rootedStrip_pow_basisVec_eq_zero_lp hB)
        (rootedStrip_pow_basisVec_shifted_lp hB) hn hlim
  tfae_have 2 → 1 := fun hwm ↦
    isHypercyclic_of_prodMap ((isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mpr hwm)
  tfae_finish

/-- Hypercyclicity and topological weak mixing coincide for any bounded backward shift on
$\ell^p(V_m, \mu)$ (`1 ≤ p < ∞`) over $G_m$. -/
theorem rootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_lp {m : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔ Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (rootedStrip_hypercyclic_tfae_lp hp hB).out 1 2

/-- Hypercyclicity characterization `\eqref{gop}` for a bounded backward shift on
$\ell^p(V_m, \mu)$ (`1 ≤ p < ∞`) over $G_m$. -/
theorem rootedStrip_isHypercyclic_iff_tendsto_lp {m : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℕ),
        Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖)
          Filter.atTop (nhds 0) :=
  (rootedStrip_hypercyclic_tfae_lp hp hB).out 1 3

/-- Zero-column hypercyclicity characterization `\eqref{gop5}` for a bounded backward shift on
$\ell^p(V_m, \mu)$ (`1 ≤ p < ∞`) over $G_m$. -/
theorem rootedStrip_isHypercyclic_iff_tendsto_col_zero_lp {m : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ i : Fin m,
        Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, n k)‖)
          Filter.atTop (nhds 0) :=
  (rootedStrip_hypercyclic_tfae_lp hp hB).out 1 4

/-- Equivalent form of `rootedStrip_isHypercyclic_iff_tendsto_lp` without the `0 < n k`
positivity condition. -/
theorem rootedStrip_isHypercyclic_iff_tendsto_strictMono_lp {m : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ (i : Fin m) (j : ℕ),
        Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖)
          Filter.atTop (nhds 0) :=
  (rootedStrip_isHypercyclic_iff_tendsto_lp hp hB).trans
    (exists_strictMono_pos_iff_exists_strictMono
      fun _ _ hlim i j ↦ (hlim i j).comp (Filter.tendsto_add_atTop_nat 1))

/-- **Rooted strip backward shift equivalence (`\label{t1}` on $c_0(V_m, \mu)$)**:
for a bounded backward shift `B` on `WeightedC0 μ hμ` over the rooted strip $G_m$, hypercyclicity,
topological weak mixing, the uniform-column-shift weight decay condition `\eqref{gop}`, and the
zero-column weight decay condition `\eqref{gop5}` are pairwise equivalent. -/
theorem rootedStrip_hypercyclic_tfae_c0 {m : ℕ}
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    List.TFAE
      [Dynamics.IsHypercyclic B,
       Dynamics.IsTopologicallyWeaklyMixing ⇑B,
       ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℕ),
         Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖)
           Filter.atTop (nhds 0),
       ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ i : Fin m,
         Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, n k)‖)
           Filter.atTop (nhds 0)] := by
  tfae_have 1 → 3 := fun hhyp ↦
    rootedStrip_lim_of_isHypercyclic hμ (fun f v ↦ f v) (WeightedC0.basisVec μ hμ)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by rw [WeightedC0.coe_sum, Finset.sum_apply])
      WeightedC0.basisVec_self (fun hne ↦ WeightedC0.basisVec_ne hne)
      WeightedC0.norm_mul_apply_le_norm (rootedStrip_pow_apply_range_c0 hB) hhyp
  tfae_have 3 → 4 := fun ⟨n, hn, hn_pos, hlim⟩ ↦ ⟨n, hn, hn_pos, fun i ↦ by simpa using hlim i 0⟩
  tfae_have 4 → 3 := fun ⟨n, hn, _, hlim⟩ ↦
    rootedStrip_diag_of_col_zero (C := ‖B‖ + 1) (by positivity)
      (fun _ u hadj ↦ (norm_mul_le_opNorm_mul_adj_rootedStrip_c0 hB hadj).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      hn hlim
  tfae_have 3 → 2 := fun ⟨n, hn, _, hlim⟩ ↦
    (isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mp <|
      rootedStrip_prodMap_of_lim (WeightedC0.basisVec μ hμ) WeightedC0.norm_basisVec
        WeightedC0.dense_span_basisVec (rootedStrip_pow_basisVec_eq_zero_c0 hB)
        (rootedStrip_pow_basisVec_shifted_c0 hB) hn hlim
  tfae_have 2 → 1 := fun hwm ↦
    isHypercyclic_of_prodMap ((isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mpr hwm)
  tfae_finish

/-- Hypercyclicity and topological weak mixing coincide for any bounded backward shift on
$c_0(V_m, \mu)$ over $G_m$. -/
theorem rootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_c0 {m : ℕ}
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔ Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (rootedStrip_hypercyclic_tfae_c0 hB).out 1 2

/-- Hypercyclicity characterization `\eqref{gop}` for a bounded backward shift on $c_0(V_m, \mu)$
over $G_m$. -/
theorem rootedStrip_isHypercyclic_iff_tendsto_c0 {m : ℕ}
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℕ),
        Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖)
          Filter.atTop (nhds 0) :=
  (rootedStrip_hypercyclic_tfae_c0 hB).out 1 3

/-- Zero-column hypercyclicity characterization `\eqref{gop5}` for a bounded backward shift on
$c_0(V_m, \mu)$ over $G_m$. -/
theorem rootedStrip_isHypercyclic_iff_tendsto_col_zero_c0 {m : ℕ}
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ i : Fin m,
        Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, n k)‖)
          Filter.atTop (nhds 0) :=
  (rootedStrip_hypercyclic_tfae_c0 hB).out 1 4

/-- Equivalent form of `rootedStrip_isHypercyclic_iff_tendsto_c0` without the `0 < n k`
positivity condition. -/
theorem rootedStrip_isHypercyclic_iff_tendsto_strictMono_c0 {m : ℕ}
    {hfin : ∀ v, (chi (rootedStripDigraph m) v).Finite}
    {μ : Fin m × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (rootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ (i : Fin m) (j : ℕ),
        Filter.Tendsto (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * ‖μ (i, j + n k)‖)
          Filter.atTop (nhds 0) :=
  (rootedStrip_isHypercyclic_iff_tendsto_c0 hB).trans
    (exists_strictMono_pos_iff_exists_strictMono
      fun _ _ hlim i j ↦ (hlim i j).comp (Filter.tendsto_add_atTop_nat 1))

end RootedStripMain

/-! ### 4. Unrooted strip $\tilde{G}_m$ hypercyclicity and weak mixing -/

section UnrootedStripMain

/-- **Unrooted strip backward shift equivalence (`\label{un1}` on $\ell^p(\tilde{V}_m, \mu)$)**:
for a bounded backward shift `B` on `WeightedLp μ hμ p` (`1 ≤ p < ∞`) over the unrooted strip
$\tilde{G}_m$, hypercyclicity, topological weak mixing, and the symmetric column-shift weight
decay condition `\eqref{ung}` are pairwise equivalent. -/
theorem unrootedStrip_hypercyclic_tfae_lp {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v) :
    List.TFAE
      [Dynamics.IsHypercyclic B,
       Dynamics.IsTopologicallyWeaklyMixing ⇑B,
       ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℤ),
         Filter.Tendsto
           (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖))
           Filter.atTop (nhds 0)] := by
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  tfae_have 1 → 3 := fun hhyp ↦
    unrootedStrip_lim_of_isHypercyclic hμ (fun f v ↦ f v) (weightedLpBasisVec μ hμ p)
      SequenceSpace.WeightedLp.sub_apply SequenceSpace.WeightedLp.sum_apply
      weightedLpBasisVec_self (fun hne ↦ weightedLpBasisVec_ne hne)
      weightedLp_norm_mul_apply_le_norm (unrootedStrip_pow_apply_range_lp hB) hhyp
  tfae_have 3 → 2 := fun ⟨n, hn, _, hlim⟩ ↦
    (isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mp <|
      unrootedStrip_prodMap_of_lim (weightedLpBasisVec μ hμ p) norm_weightedLpBasisVec
        (dense_span_weightedLpBasisVec hp) (unrootedStrip_pow_basisVec_lp hB)
        (unrootedStrip_pow_basisVec_shifted_lp hB) hn hlim
  tfae_have 2 → 1 := fun hwm ↦
    isHypercyclic_of_prodMap ((isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mpr hwm)
  tfae_finish

/-- Hypercyclicity and topological weak mixing coincide for any bounded backward shift on
$\ell^p(\tilde{V}_m, \mu)$ (`1 ≤ p < ∞`) over $\tilde{G}_m$. -/
theorem unrootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_lp {m : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔ Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (unrootedStrip_hypercyclic_tfae_lp hp hB).out 1 2

/-- Hypercyclicity characterization `\eqref{ung}` for a bounded backward shift on
$\ell^p(\tilde{V}_m, \mu)$ (`1 ≤ p < ∞`) over $\tilde{G}_m$. -/
theorem unrootedStrip_isHypercyclic_iff_tendsto_lp {m : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℤ),
        Filter.Tendsto
          (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖))
          Filter.atTop (nhds 0) :=
  (unrootedStrip_hypercyclic_tfae_lp hp hB).out 1 3

/-- Equivalent form of `unrootedStrip_isHypercyclic_iff_tendsto_lp` without the `0 < n k`
positivity condition. -/
theorem unrootedStrip_isHypercyclic_iff_tendsto_strictMono_lp {m : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ (i : Fin m) (j : ℤ),
        Filter.Tendsto
          (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖))
          Filter.atTop (nhds 0) :=
  (unrootedStrip_isHypercyclic_iff_tendsto_lp hp hB).trans
    (exists_strictMono_pos_iff_exists_strictMono
      fun _ _ hlim i j ↦ (hlim i j).comp (Filter.tendsto_add_atTop_nat 1))

/-- **Unrooted strip backward shift equivalence (`\label{un1}` on $c_0(\tilde{V}_m, \mu)$)**:
for a bounded backward shift `B` on `WeightedC0 μ hμ` over the unrooted strip $\tilde{G}_m$,
hypercyclicity, topological weak mixing, and the symmetric column-shift weight decay condition
`\eqref{ung}` are pairwise equivalent. -/
theorem unrootedStrip_hypercyclic_tfae_c0 {m : ℕ}
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v) :
    List.TFAE
      [Dynamics.IsHypercyclic B,
       Dynamics.IsTopologicallyWeaklyMixing ⇑B,
       ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℤ),
         Filter.Tendsto
           (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖))
           Filter.atTop (nhds 0)] := by
  tfae_have 1 → 3 := fun hhyp ↦
    unrootedStrip_lim_of_isHypercyclic hμ (fun f v ↦ f v) (WeightedC0.basisVec μ hμ)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by rw [WeightedC0.coe_sum, Finset.sum_apply])
      WeightedC0.basisVec_self (fun hne ↦ WeightedC0.basisVec_ne hne)
      WeightedC0.norm_mul_apply_le_norm (unrootedStrip_pow_apply_range_c0 hB) hhyp
  tfae_have 3 → 2 := fun ⟨n, hn, _, hlim⟩ ↦
    (isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mp <|
      unrootedStrip_prodMap_of_lim (WeightedC0.basisVec μ hμ) WeightedC0.norm_basisVec
        WeightedC0.dense_span_basisVec (unrootedStrip_pow_basisVec_c0 hB)
        (unrootedStrip_pow_basisVec_shifted_c0 hB) hn hlim
  tfae_have 2 → 1 := fun hwm ↦
    isHypercyclic_of_prodMap ((isHypercyclic_prodMap_iff_isTopologicallyWeaklyMixing B).mpr hwm)
  tfae_finish

/-- Hypercyclicity and topological weak mixing coincide for any bounded backward shift on
$c_0(\tilde{V}_m, \mu)$ over $\tilde{G}_m$. -/
theorem unrootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_c0 {m : ℕ}
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔ Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (unrootedStrip_hypercyclic_tfae_c0 hB).out 1 2

/-- Hypercyclicity characterization `\eqref{ung}` for a bounded backward shift on
$c_0(\tilde{V}_m, \mu)$ over $\tilde{G}_m$. -/
theorem unrootedStrip_isHypercyclic_iff_tendsto_c0 {m : ℕ}
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k, 0 < n k) ∧ ∀ (i : Fin m) (j : ℤ),
        Filter.Tendsto
          (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖))
          Filter.atTop (nhds 0) :=
  (unrootedStrip_hypercyclic_tfae_c0 hB).out 1 3

/-- Equivalent form of `unrootedStrip_isHypercyclic_iff_tendsto_c0` without the `0 < n k`
positivity condition. -/
theorem unrootedStrip_isHypercyclic_iff_tendsto_strictMono_c0 {m : ℕ}
    {hfin : ∀ v, (chi (unrootedStripDigraph m) v).Finite}
    {μ : Fin m × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun (unrootedStripDigraph m) hfin f v) :
    Dynamics.IsHypercyclic B ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ (i : Fin m) (j : ℤ),
        Filter.Tendsto
          (fun k ↦ (n k : ℝ) ^ (m - 1 - i.1) * (‖μ (i, j + (n k : ℤ))‖ + ‖μ (i, j - (n k : ℤ))‖))
          Filter.atTop (nhds 0) :=
  (unrootedStrip_isHypercyclic_iff_tendsto_c0 hB).trans
    (exists_strictMono_pos_iff_exists_strictMono
      fun _ _ hlim i j ↦ (hlim i j).comp (Filter.tendsto_add_atTop_nat 1))

end UnrootedStripMain

/-! ### 5. Concrete non-degenerate intended-domain witnesses on $G_2$ and $\tilde{G}_2$ -/

section StripWitnesses

/-- Exponentially decaying nowhere-zero weight `(i, j) ↦ 2^(-j)` on the 2-row rooted strip
$G_2$. -/
noncomputable def rootedStripPosWeight (v : Fin 2 × ℕ) : ℂ := ((2 : ℂ) ^ v.2)⁻¹

lemma rootedStripPosWeight_ne_zero (v : Fin 2 × ℕ) : rootedStripPosWeight v ≠ 0 :=
  inv_ne_zero (pow_ne_zero v.2 (by norm_num))

private lemma norm_rootedStripPosWeight (v : Fin 2 × ℕ) :
    ‖rootedStripPosWeight v‖ = ((2 : ℝ) ^ v.2)⁻¹ := by
  simp [rootedStripPosWeight]

private lemma rootedStripPosWeight_adj_bdd {v u : Fin 2 × ℕ}
    (hadj : (rootedStripDigraph 2).Adj v u) :
    ‖rootedStripPosWeight v‖ ≤ 2 * ‖rootedStripPosWeight u‖ := by
  rw [norm_rootedStripPosWeight, norm_rootedStripPosWeight]
  rw [rootedStripDigraph_adj] at hadj
  rcases hadj with ⟨_, hu2⟩ | ⟨hu2, _⟩
  · rw [hu2, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  · rw [hu2]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

private lemma nat_sq_le_four_mul_two_pow (t : ℕ) : (t + 1) ^ 2 ≤ 4 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rcases t with _ | t
    · norm_num
    · rcases t with _ | t
      · norm_num
      · have hsq : (t + 4) ^ 2 ≤ 2 * (t + 3) ^ 2 :=
          (Nat.le_add_right ((t + 4) ^ 2) (t ^ 2 + 4 * t + 2)).trans_eq (by ring)
        calc (t + 4) ^ 2
            ≤ 2 * (t + 3) ^ 2 := hsq
          _ ≤ 2 * (4 * 2 ^ (t + 2)) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (t + 3) := by rw [pow_succ']; ring

private lemma rootedStripPosWeight_col_zero_tendsto (i : Fin 2) :
    Filter.Tendsto
      (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (2 - 1 - i.1) * ‖rootedStripPosWeight (i, k + 1)‖)
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)).congr fun k ↦ by
      push_cast; ring).trans (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ by positivity) fun k ↦ ?_
  rw [norm_rootedStripPosWeight]
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (2 - 1 - i.1) ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 2 - 1 - i.1 ≤ 1 by omega)
  have hsq : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (2 : ℝ) ^ k := by
    exact_mod_cast nat_sq_le_four_mul_two_pow k
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h2pow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
  calc ((k + 1 : ℕ) : ℝ) ^ (2 - 1 - i.1) * ((2 : ℝ) ^ (k + 1))⁻¹
      ≤ ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := (div_eq_mul_inv _ _).symm
    _ ≤ (2 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith [hsq, h2pow]

/-- Concrete positive witness on $G_2$ in $\ell^2$: `B` is bounded, topologically weakly mixing,
and hypercyclic for `rootedStripPosWeight`. -/
theorem exists_rootedStrip2_isTopologicallyWeaklyMixing_and_isHypercyclic_lp :
    ∃ B : WeightedLp rootedStripPosWeight rootedStripPosWeight_ne_zero 2 →L[ℂ]
        WeightedLp rootedStripPosWeight rootedStripPosWeight_ne_zero 2,
      (∀ f v, B f v = backwardShiftFun (rootedStripDigraph 2) (chi_finite_rootedStrip 2) f v) ∧
        Dynamics.IsTopologicallyWeaklyMixing ⇑B ∧ Dynamics.IsHypercyclic B := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_rootedStrip_lp_of_bdd (p := 2) hp
    (μ := rootedStripPosWeight) (hμ := rootedStripPosWeight_ne_zero) zero_lt_two
    fun _ _ hadj ↦ rootedStripPosWeight_adj_bdd hadj
  have hhyp : Dynamics.IsHypercyclic B :=
    (rootedStrip_isHypercyclic_iff_tendsto_col_zero_lp hp hB).mpr
      ⟨Nat.succ, fun _ _ h ↦ Nat.succ_lt_succ h, Nat.succ_pos,
        rootedStripPosWeight_col_zero_tendsto⟩
  exact ⟨B, hB,
    (rootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_lp hp hB).mp hhyp, hhyp⟩

/-- Concrete positive witness on $G_2$ in $c_0$: `B` is bounded, topologically weakly mixing,
and hypercyclic for `rootedStripPosWeight`. -/
theorem exists_rootedStrip2_isTopologicallyWeaklyMixing_and_isHypercyclic_c0 :
    ∃ B : WeightedC0 rootedStripPosWeight rootedStripPosWeight_ne_zero →L[ℂ]
        WeightedC0 rootedStripPosWeight rootedStripPosWeight_ne_zero,
      (∀ f v, B f v = backwardShiftFun (rootedStripDigraph 2) (chi_finite_rootedStrip 2) f v) ∧
        Dynamics.IsTopologicallyWeaklyMixing ⇑B ∧ Dynamics.IsHypercyclic B := by
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_rootedStrip_c0_of_bdd
    (μ := rootedStripPosWeight) (hμ := rootedStripPosWeight_ne_zero) zero_lt_two
    fun _ _ hadj ↦ rootedStripPosWeight_adj_bdd hadj
  have hhyp : Dynamics.IsHypercyclic B :=
    (rootedStrip_isHypercyclic_iff_tendsto_col_zero_c0 hB).mpr
      ⟨Nat.succ, fun _ _ h ↦ Nat.succ_lt_succ h, Nat.succ_pos,
        rootedStripPosWeight_col_zero_tendsto⟩
  exact ⟨B, hB,
    (rootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_c0 hB).mp hhyp, hhyp⟩

/-- Constant weight `(i, j) ↦ 1` on the 2-row rooted strip $G_2$. -/
def rootedStripConstWeight (_ : Fin 2 × ℕ) : ℂ := 1

lemma rootedStripConstWeight_ne_zero (v : Fin 2 × ℕ) : rootedStripConstWeight v ≠ 0 :=
  one_ne_zero

/-- Concrete negative witness on $G_2$ in $\ell^2$: for the constant weight `1`, `B` is bounded
yet neither hypercyclic nor weakly mixing. -/
theorem exists_rootedStrip2_not_isHypercyclic_lp :
    ∃ B : WeightedLp rootedStripConstWeight rootedStripConstWeight_ne_zero 2 →L[ℂ]
        WeightedLp rootedStripConstWeight rootedStripConstWeight_ne_zero 2,
      (∀ f v, B f v = backwardShiftFun (rootedStripDigraph 2) (chi_finite_rootedStrip 2) f v) ∧
        ¬ Dynamics.IsHypercyclic B ∧ ¬ Dynamics.IsTopologicallyWeaklyMixing ⇑B := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_rootedStrip_lp_of_bdd (p := 2) hp
    (μ := rootedStripConstWeight) (hμ := rootedStripConstWeight_ne_zero) zero_lt_one
    fun _ _ _ ↦ by simp [rootedStripConstWeight]
  have hnot : ¬ Dynamics.IsHypercyclic B := by
    intro hhyp
    obtain ⟨n, _, _, hlim⟩ := (rootedStrip_isHypercyclic_iff_tendsto_col_zero_lp hp hB).mp hhyp
    have h1 := hlim ⟨1, by omega⟩
    have hconst : (fun k ↦ (n k : ℝ) ^ (2 - 1 - 1) *
        ‖rootedStripConstWeight (⟨1, by omega⟩, n k)‖) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ by simp [rootedStripConstWeight]
    rw [hconst] at h1
    exact one_ne_zero (tendsto_const_nhds_iff.mp h1)
  exact ⟨B, hB, hnot, fun hwm ↦
    hnot ((rootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_lp hp hB).mpr hwm)⟩

/-- Concrete negative witness on $G_2$ in $c_0$: for the constant weight `1`, `B` is bounded yet
neither hypercyclic nor weakly mixing. -/
theorem exists_rootedStrip2_not_isHypercyclic_c0 :
    ∃ B : WeightedC0 rootedStripConstWeight rootedStripConstWeight_ne_zero →L[ℂ]
        WeightedC0 rootedStripConstWeight rootedStripConstWeight_ne_zero,
      (∀ f v, B f v = backwardShiftFun (rootedStripDigraph 2) (chi_finite_rootedStrip 2) f v) ∧
        ¬ Dynamics.IsHypercyclic B ∧ ¬ Dynamics.IsTopologicallyWeaklyMixing ⇑B := by
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_rootedStrip_c0_of_bdd
    (μ := rootedStripConstWeight) (hμ := rootedStripConstWeight_ne_zero) zero_lt_one
    fun _ _ _ ↦ by simp [rootedStripConstWeight]
  have hnot : ¬ Dynamics.IsHypercyclic B := by
    intro hhyp
    obtain ⟨n, _, _, hlim⟩ := (rootedStrip_isHypercyclic_iff_tendsto_col_zero_c0 hB).mp hhyp
    have h1 := hlim ⟨1, by omega⟩
    have hconst : (fun k ↦ (n k : ℝ) ^ (2 - 1 - 1) *
        ‖rootedStripConstWeight (⟨1, by omega⟩, n k)‖) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ by simp [rootedStripConstWeight]
    rw [hconst] at h1
    exact one_ne_zero (tendsto_const_nhds_iff.mp h1)
  exact ⟨B, hB, hnot, fun hwm ↦
    hnot ((rootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_c0 hB).mpr hwm)⟩

/-- Polynomial bilateral weight `(i, j) ↦ (|j| + 1)⁻²` on the 2-row unrooted strip $\tilde{G}_2$.
-/
noncomputable def unrootedStripPosWeight (v : Fin 2 × ℤ) : ℂ :=
  (((v.2.natAbs + 1 : ℕ) : ℂ) ^ 2)⁻¹

lemma unrootedStripPosWeight_ne_zero (v : Fin 2 × ℤ) : unrootedStripPosWeight v ≠ 0 :=
  inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

private lemma norm_unrootedStripPosWeight (v : Fin 2 × ℤ) :
    ‖unrootedStripPosWeight v‖ = (((v.2.natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  rw [unrootedStripPosWeight, norm_inv, norm_pow]
  congr 1; norm_cast

private lemma unrootedStripPosWeight_adj_bdd {v u : Fin 2 × ℤ}
    (hadj : (unrootedStripDigraph 2).Adj v u) :
    ‖unrootedStripPosWeight v‖ ≤ 4 * ‖unrootedStripPosWeight u‖ := by
  rw [norm_unrootedStripPosWeight, norm_unrootedStripPosWeight]
  rw [unrootedStripDigraph_adj] at hadj
  rcases hadj with ⟨_, hu2⟩ | ⟨hu2, _⟩
  · have hnat : u.2.natAbs + 1 ≤ 2 * (v.2.natAbs + 1) := by rw [hu2]; omega
    have hreal : ((u.2.natAbs + 1 : ℕ) : ℝ) ≤ 2 * ((v.2.natAbs + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsq : ((u.2.natAbs + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((v.2.natAbs + 1 : ℕ) : ℝ) ^ 2 := by
      calc ((u.2.natAbs + 1 : ℕ) : ℝ) ^ 2
          ≤ (2 * ((v.2.natAbs + 1 : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hreal 2
        _ = 4 * ((v.2.natAbs + 1 : ℕ) : ℝ) ^ 2 := by ring
    calc (((v.2.natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹
        = 1 / (((v.2.natAbs + 1 : ℕ) : ℝ) ^ 2) := (one_div _).symm
      _ ≤ 4 / (((u.2.natAbs + 1 : ℕ) : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ = 4 * (((u.2.natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
  · rw [hu2]; exact le_mul_of_one_le_left (by positivity) (by norm_num)

private lemma unrootedStripPosWeight_tendsto (i : Fin 2) (j : ℤ) :
    Filter.Tendsto
      (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (2 - 1 - i.1) *
        (‖unrootedStripPosWeight (i, j + ((k + 1 : ℕ) : ℤ))‖ +
          ‖unrootedStripPosWeight (i, j - ((k + 1 : ℕ) : ℤ))‖))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (8 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 : ℝ)).congr fun k ↦ by
      push_cast; ring).trans (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_atTop.mpr ⟨2 * j.natAbs, fun k hk ↦ ?_⟩)
  rw [norm_unrootedStripPosWeight, norm_unrootedStripPosWeight]
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (2 - 1 - i.1) ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 2 - 1 - i.1 ≤ 1 by omega)
  have hnat_plus : k + 1 ≤ 2 * ((j + ((k + 1 : ℕ) : ℤ)).natAbs + 1) := by omega
  have hnat_minus : k + 1 ≤ 2 * ((j - ((k + 1 : ℕ) : ℤ)).natAbs + 1) := by omega
  have hp_r : ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      4 * (((j + ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) ^ 2 := by
    have h : ((k + 1 : ℕ) : ℝ) ≤ 2 * (((j + ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_plus
    calc ((k + 1 : ℕ) : ℝ) ^ 2
        ≤ (2 * (((j + ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h 2
      _ = 4 * (((j + ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hm_r : ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      4 * (((j - ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) ^ 2 := by
    have h : ((k + 1 : ℕ) : ℝ) ≤ 2 * (((j - ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_minus
    calc ((k + 1 : ℕ) : ℝ) ^ 2
        ≤ (2 * (((j - ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h 2
      _ = 4 * (((j - ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hinv_plus : ((((j + ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      (4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hp_r]
  have hinv_minus : ((((j - ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      (4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hm_r]
  calc ((k + 1 : ℕ) : ℝ) ^ (2 - 1 - i.1) *
        (((((j + ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹ +
          ((((j - ((k + 1 : ℕ) : ℤ)).natAbs + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      ≤ ((k + 1 : ℕ) : ℝ) *
          ((4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 + (4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul hpow_le (add_le_add hinv_plus hinv_minus) (by positivity) (by positivity)
    _ = (8 : ℝ) / ((k + 1 : ℕ) : ℝ) := by field_simp [hk_pos.ne']; norm_num

/-- Concrete positive witness on $\tilde{G}_2$ in $\ell^2$: `B` is bounded, topologically weakly
mixing, and hypercyclic for `unrootedStripPosWeight`. -/
theorem exists_unrootedStrip2_isTopologicallyWeaklyMixing_and_isHypercyclic_lp :
    ∃ B : WeightedLp unrootedStripPosWeight unrootedStripPosWeight_ne_zero 2 →L[ℂ]
        WeightedLp unrootedStripPosWeight unrootedStripPosWeight_ne_zero 2,
      (∀ f v, B f v =
          backwardShiftFun (unrootedStripDigraph 2) (chi_finite_unrootedStrip 2) f v) ∧
        Dynamics.IsTopologicallyWeaklyMixing ⇑B ∧ Dynamics.IsHypercyclic B := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_unrootedStrip_lp_of_bdd (p := 2) hp
    (μ := unrootedStripPosWeight) (hμ := unrootedStripPosWeight_ne_zero)
    (by norm_num : (0 : ℝ) < 4) fun _ _ hadj ↦ unrootedStripPosWeight_adj_bdd hadj
  have hhyp : Dynamics.IsHypercyclic B :=
    (unrootedStrip_isHypercyclic_iff_tendsto_lp hp hB).mpr
      ⟨Nat.succ, fun _ _ h ↦ Nat.succ_lt_succ h, Nat.succ_pos, unrootedStripPosWeight_tendsto⟩
  exact ⟨B, hB,
    (unrootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_lp hp hB).mp hhyp, hhyp⟩

/-- Concrete positive witness on $\tilde{G}_2$ in $c_0$: `B` is bounded, topologically weakly
mixing, and hypercyclic for `unrootedStripPosWeight`. -/
theorem exists_unrootedStrip2_isTopologicallyWeaklyMixing_and_isHypercyclic_c0 :
    ∃ B : WeightedC0 unrootedStripPosWeight unrootedStripPosWeight_ne_zero →L[ℂ]
        WeightedC0 unrootedStripPosWeight unrootedStripPosWeight_ne_zero,
      (∀ f v, B f v =
          backwardShiftFun (unrootedStripDigraph 2) (chi_finite_unrootedStrip 2) f v) ∧
        Dynamics.IsTopologicallyWeaklyMixing ⇑B ∧ Dynamics.IsHypercyclic B := by
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_unrootedStrip_c0_of_bdd
    (μ := unrootedStripPosWeight) (hμ := unrootedStripPosWeight_ne_zero)
    (by norm_num : (0 : ℝ) < 4) fun _ _ hadj ↦ unrootedStripPosWeight_adj_bdd hadj
  have hhyp : Dynamics.IsHypercyclic B :=
    (unrootedStrip_isHypercyclic_iff_tendsto_c0 hB).mpr
      ⟨Nat.succ, fun _ _ h ↦ Nat.succ_lt_succ h, Nat.succ_pos, unrootedStripPosWeight_tendsto⟩
  exact ⟨B, hB,
    (unrootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_c0 hB).mp hhyp, hhyp⟩

/-- Constant weight `(i, j) ↦ 1` on the 2-row unrooted strip $\tilde{G}_2$. -/
def unrootedStripConstWeight (_ : Fin 2 × ℤ) : ℂ := 1

lemma unrootedStripConstWeight_ne_zero (v : Fin 2 × ℤ) : unrootedStripConstWeight v ≠ 0 :=
  one_ne_zero

/-- Concrete negative witness on $\tilde{G}_2$ in $\ell^2$: for the constant weight `1`, `B` is
bounded yet neither hypercyclic nor weakly mixing. -/
theorem exists_unrootedStrip2_not_isHypercyclic_lp :
    ∃ B : WeightedLp unrootedStripConstWeight unrootedStripConstWeight_ne_zero 2 →L[ℂ]
        WeightedLp unrootedStripConstWeight unrootedStripConstWeight_ne_zero 2,
      (∀ f v, B f v =
          backwardShiftFun (unrootedStripDigraph 2) (chi_finite_unrootedStrip 2) f v) ∧
        ¬ Dynamics.IsHypercyclic B ∧ ¬ Dynamics.IsTopologicallyWeaklyMixing ⇑B := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_unrootedStrip_lp_of_bdd (p := 2) hp
    (μ := unrootedStripConstWeight) (hμ := unrootedStripConstWeight_ne_zero) zero_lt_one
    fun _ _ _ ↦ by simp [unrootedStripConstWeight]
  have hnot : ¬ Dynamics.IsHypercyclic B := by
    intro hhyp
    obtain ⟨n, _, _, hlim⟩ := (unrootedStrip_isHypercyclic_iff_tendsto_lp hp hB).mp hhyp
    have h1 := hlim ⟨1, by omega⟩ 0
    have hconst : (fun k ↦ (n k : ℝ) ^ (2 - 1 - 1) *
        (‖unrootedStripConstWeight (⟨1, by omega⟩, 0 + (n k : ℤ))‖ +
          ‖unrootedStripConstWeight (⟨1, by omega⟩, 0 - (n k : ℤ))‖)) =
        fun _ ↦ (2 : ℝ) := funext fun _ ↦ by simp [unrootedStripConstWeight]; norm_num
    rw [hconst] at h1
    exact (by norm_num : (2 : ℝ) ≠ 0) (tendsto_const_nhds_iff.mp h1)
  exact ⟨B, hB, hnot, fun hwm ↦
    hnot ((unrootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_lp hp hB).mpr hwm)⟩

/-- Concrete negative witness on $\tilde{G}_2$ in $c_0$: for the constant weight `1`, `B` is
bounded yet neither hypercyclic nor weakly mixing. -/
theorem exists_unrootedStrip2_not_isHypercyclic_c0 :
    ∃ B : WeightedC0 unrootedStripConstWeight unrootedStripConstWeight_ne_zero →L[ℂ]
        WeightedC0 unrootedStripConstWeight unrootedStripConstWeight_ne_zero,
      (∀ f v, B f v =
          backwardShiftFun (unrootedStripDigraph 2) (chi_finite_unrootedStrip 2) f v) ∧
        ¬ Dynamics.IsHypercyclic B ∧ ¬ Dynamics.IsTopologicallyWeaklyMixing ⇑B := by
  obtain ⟨B, hB, _⟩ := exists_backwardShiftCLM_unrootedStrip_c0_of_bdd
    (μ := unrootedStripConstWeight) (hμ := unrootedStripConstWeight_ne_zero) zero_lt_one
    fun _ _ _ ↦ by simp [unrootedStripConstWeight]
  have hnot : ¬ Dynamics.IsHypercyclic B := by
    intro hhyp
    obtain ⟨n, _, _, hlim⟩ := (unrootedStrip_isHypercyclic_iff_tendsto_c0 hB).mp hhyp
    have h1 := hlim ⟨1, by omega⟩ 0
    have hconst : (fun k ↦ (n k : ℝ) ^ (2 - 1 - 1) *
        (‖unrootedStripConstWeight (⟨1, by omega⟩, 0 + (n k : ℤ))‖ +
          ‖unrootedStripConstWeight (⟨1, by omega⟩, 0 - (n k : ℤ))‖)) =
        fun _ ↦ (2 : ℝ) := funext fun _ ↦ by simp [unrootedStripConstWeight]; norm_num
    rw [hconst] at h1
    exact (by norm_num : (2 : ℝ) ≠ 0) (tendsto_const_nhds_iff.mp h1)
  exact ⟨B, hB, hnot, fun hwm ↦
    hnot ((unrootedStrip_isHypercyclic_iff_isTopologicallyWeaklyMixing_c0 hB).mpr hwm)⟩

end StripWitnesses

end Papers.arxiv_2312_13934
