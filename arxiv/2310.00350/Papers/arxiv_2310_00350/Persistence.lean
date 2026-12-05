module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.Persistence.Betti
public import Papers.arxiv_2310_00350.Persistence.Diagram
public import Papers.arxiv_2310_00350.Persistence.Stability

import Mathlib.Data.Finset.Fold

/-!
# $k$-Cluster Persistent Homology, Stability, Diagrams, and Maximal $\pi$-Values

This module re-exports the 0-dimensional persistent Betti numbers (`Persistence.Betti`),
Appendix C add-one edge and vertex-boundary stability bounds (`Persistence.Stability`), and
canonical $k$-cluster persistence diagrams (`Persistence.Diagram`), and defines the maximal
multiplicative persistence `kClusterMaxPi` together with its deterministic upper and lower
bounds.

## Main declarations

- `Papers.arxiv_2310_00350.kClusterMaxPi`: maximal multiplicative persistence
  $\Pi^{(k)}_{\max}(G, W) := \max_{(b, d) \in \mathrm{Dgm}^{(k)}, \, b > 0} d / b$.
- `Papers.arxiv_2310_00350.kClusterMaxPi_nonneg`,
  `Papers.arxiv_2310_00350.div_le_kClusterMaxPi_of_mem`,
  `Papers.arxiv_2310_00350.kClusterMaxPi_le_of_forall_mem`,
  `Papers.arxiv_2310_00350.kClusterMaxPi_congr_equiv`:
  basic API and isomorphism invariance of `kClusterMaxPi`.
- `Papers.arxiv_2310_00350.kClusterMaxPi_le_div`,
  `Papers.arxiv_2310_00350.div_le_kClusterMaxPi`,
  `Papers.arxiv_2310_00350.div_le_kClusterMaxPi_of_pos_weight`:
  deterministic upper and lower bounds on $\Pi^{(k)}_{\max}$ used in Section 6.3 and Appendix B.

## Source correspondence

- `main.tex` Section 2 & 3 (`sec:prelim`, `sec:filt`, lines 84–143): re-exported from
  `Persistence.Betti` and `Persistence.Diagram`.
- `main.tex` Section 6.2 & Appendix C (lines 534–551, 764–808): re-exported from
  `Persistence.Stability` and `Persistence.Diagram`.
- `main.tex` Section 6.3 & Appendix B (lines 558–573, 662–714): `kClusterMaxPi`,
  `kClusterMaxPi_le_div`, `div_le_kClusterMaxPi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal

universe u v

section KClusterMaxPi

variable {V : Type u} [Fintype V]

/-- The maximal multiplicative persistence $\Pi^{(k)}_{\max}(G, W) := \max_{(b, d) \in \mathrm{Dgm},
\, b > 0} d / b$ (defaulting to `0` when no finite bar has $b > 0$). -/
noncomputable def kClusterMaxPi (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) : ℝ :=
  ((kClusterDiagram G W k).toFinset.filter fun p ↦ 0 < p.1).fold max (0 : ℝ)
    fun p ↦ (p.2 : ℝ) / (p.1 : ℝ)

/-- `kClusterMaxPi G W k` is always nonnegative. -/
theorem kClusterMaxPi_nonneg (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) :
    0 ≤ kClusterMaxPi G W k := by
  exact (Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl)

/-- Every finite bar `(b, d)` with `0 < b` bounds `kClusterMaxPi` from below by `d / b`. -/
theorem div_le_kClusterMaxPi_of_mem {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ}
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ kClusterDiagram G W k) (hp1 : 0 < p.1) :
    (p.2 : ℝ) / (p.1 : ℝ) ≤ kClusterMaxPi G W k := by
  refine (Finset.le_fold_max ((p.2 : ℝ) / (p.1 : ℝ))).mpr (Or.inr ⟨p, ?_, le_rfl⟩)
  exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hp, hp1⟩

/-- Upper bound on `kClusterMaxPi` from a uniform bound on all finite bars with `0 < b`. -/
theorem kClusterMaxPi_le_of_forall_mem {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ p ∈ kClusterDiagram G W k, 0 < p.1 → (p.2 : ℝ) / (p.1 : ℝ) ≤ c) :
    kClusterMaxPi G W k ≤ c := by
  refine (Finset.fold_max_le c).mpr ⟨hc, fun p hp ↦ ?_⟩
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hp
  exact h p hp.1 hp.2

/-- Graph-isomorphism invariance of `kClusterMaxPi`. -/
theorem kClusterMaxPi_congr_equiv {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {W₁ : Sym2 V₁ → ℝ≥0} {G₂ : SimpleGraph V₂} {W₂ : Sym2 V₂ → ℝ≥0}
    (e : V₁ ≃ V₂) (hG : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hW : ∀ u v, G₁.Adj u v → W₁ s(u, v) = W₂ s(e u, e v)) (k : ℕ) :
    kClusterMaxPi G₁ W₁ k = kClusterMaxPi G₂ W₂ k := by
  simp only [kClusterMaxPi, kClusterDiagram_congr_equiv e hG hW k]

/-- **Deterministic upper bound for $\Pi^{(k)}_{\max}$**: if $r > 0$, every vertex has
$N_r(v) < k$, and $\mathcal{G}^*_R$ is connected, then $\Pi^{(k)}_{\max}(G, W) \le R / r$. -/
theorem kClusterMaxPi_le_div {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ} {r R : ℝ≥0}
    (hr : 0 < r) (hsmall : ∀ v : V, clusterSize G W r v < k)
    (hconn : (standardSublevel G W R).Connected) :
    kClusterMaxPi G W k ≤ (R : ℝ) / (r : ℝ) := by
  refine kClusterMaxPi_le_of_forall_mem (div_nonneg R.coe_nonneg r.coe_nonneg) fun p hp _ ↦ ?_
  have hb : (r : ℝ) ≤ (p.1 : ℝ) :=
    NNReal.coe_le_coe.mpr (lt_fst_of_mem_kClusterDiagram hsmall hp).le
  have hd : (p.2 : ℝ) ≤ (R : ℝ) :=
    NNReal.coe_le_coe.mpr (snd_le_of_mem_kClusterDiagram_of_connected hconn hp)
  exact div_le_div₀ R.coe_nonneg hd (NNReal.coe_pos.mpr hr) hb

/-- **Deterministic lower bound for $\Pi^{(k)}_{\max}$**: if $r \le R$, `G` is connected,
every finite bar has positive birth time, and $\beta_0^{r, R}(G^{(k)}) \ge 2$, then
$R / r \le \Pi^{(k)}_{\max}(G, W)$. -/
theorem div_le_kClusterMaxPi {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ} {r R : ℝ≥0}
    (hrR : r ≤ R) (hG : G.Connected)
    (hpos : ∀ p ∈ kClusterDiagram G W k, 0 < p.1)
    (hbetti : 2 ≤ kClusterPersistentBetti G W k r R hrR) :
    (R : ℝ) / (r : ℝ) ≤ kClusterMaxPi G W k := by
  obtain ⟨p, hp, hp1, hp2⟩ := exists_mem_kClusterDiagram_of_two_le_betti hG W k hrR hbetti
  have h0 : 0 < p.1 := hpos p hp
  have hb : (p.1 : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hp1
  have hd : (R : ℝ) ≤ (p.2 : ℝ) := NNReal.coe_le_coe.mpr hp2.le
  calc
    (R : ℝ) / (r : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) :=
      div_le_div₀ p.2.coe_nonneg hd (NNReal.coe_pos.mpr h0) hb
    _ ≤ kClusterMaxPi G W k := div_le_kClusterMaxPi_of_mem hp h0

/-- Convenience lower bound for $\Pi^{(k)}_{\max}$ when $k \ge 2$ and all edge weights are
strictly positive. -/
theorem div_le_kClusterMaxPi_of_pos_weight {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {k : ℕ}
    {r R : ℝ≥0} (hk : 2 ≤ k) (hW : ∀ u v : V, G.Adj u v → 0 < W s(u, v))
    (hrR : r ≤ R) (hG : G.Connected)
    (hbetti : 2 ≤ kClusterPersistentBetti G W k r R hrR) :
    (R : ℝ) / (r : ℝ) ≤ kClusterMaxPi G W k :=
  div_le_kClusterMaxPi hrR hG
    (fun _ hp ↦ pos_fst_of_mem_kClusterDiagram hk hW hp) hbetti

end KClusterMaxPi

end Papers.arxiv_2310_00350
