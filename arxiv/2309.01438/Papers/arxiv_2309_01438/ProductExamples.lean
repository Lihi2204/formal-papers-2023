/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang-Eon Han, "Essential concepts of
   digital topology (digital k-connectivity and k-adjacencis for digital products)",
   arXiv:2309.01438 (v1), https://arxiv.org/abs/2309.01438. Dedicated to the public domain (2023)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Digital.Category
public import Papers.arxiv_2309_01438.PlanarCycles
public import Papers.arxiv_2309_01438.ProductAdjacencies
public import Papers.arxiv_2309_01438.SpatialCycles

import Mathlib.Tactic.FinCases

/-!
# Concrete Product Adjacency Realizations and Obstructions

This module formalizes Example 3.5, Remark 3.6, and the non-existence and non-uniqueness phenomena
of Remarks 3.2 and 3.4 from Section 3 of Sang-Eon Han, *"Essential concepts of digital topology
(digital $k$-connectivity and $k$-adjacencis for digital products)"* (`arXiv:2309.01438v1`).

Specifically, we prove:
1. **Example 3.5 (1)–(4)** both universally over arbitrary simple closed curve realizations
   `SimpleGraph.IsSimpleClosedCurve` and concretely on canonical representatives (`scFourCycle`,
   `scFiveCycle3D`, `scSixCycle2D`):
   - $SC_4^{2, 4} \times SC_4^{2, 4}$ has $C$-compatible $8$-adjacency ($t = 1$, $k(1, 4) = 8$) and
     no other $C$-compatible parameter;
   - $SC_{26}^{3, 5} \times SC_{26}^{3, 5}$ has $C$-compatible $k(3, 6)$-adjacency ($232$) and
     normal $k(6, 6)$-adjacency ($728$);
   - $SC_8^{2, 6} \times SC_8^{2, 6}$ and $SC_8^{2, 4} \times SC_8^{2, 6}$ each have normal
     $80$-adjacency ($t = 4$, $k(4, 4) = 80$);
   - $SC_8^{2, 4} \times SC_8^{2, 4}$ has $C$-compatible $k(t, 4)$-adjacency if and only if
     $t \in \{2, 3\}$, i.e., $k \in \{32, 64\}$.
2. **Example 3.5 (5)**: the explicit $18$-adjacent $6$-cycle `slantedHexCycle3D` /
   `slantedHexImage3D18` in $\mathbb{Z}^3$ realizes $SC_{18}^{3, 6}$, and its Cartesian square
   admits normal $k(t, 6)$-adjacency if and only if $t \in \{4, 5, 6\}$, i.e.,
   $k \in \{472, 664, 728\}$.
3. **Remark 3.6 (1)–(2)** and **Remarks 3.2 & 3.4**:
   - the explicit $18$-adjacent $6$-cycle `mixedStepHexCycle3D` / `mixedStepHexImage3D18`
     ($MSC_{18}$) in $\mathbb{Z}^3$ realizes $SC_{18}^{3, 6}$, yet $MSC_{18} \times MSC_{18}
     \subseteq \mathbb{Z}^6$ admits neither a $C$-compatible $k$-adjacency nor a normal
     $k$-adjacency;
   - $SC_4^{2, 4} \times SC_8^{2, 6}$ admits no normal $k(t, 4)$-adjacency in $\mathbb{Z}^4$ for any
     $t \in \mathbb{N}$ (in particular $k \notin \{8, 32, 64, 80\}$);
   - explicit non-existence and non-uniqueness witnesses for both $C$-compatible and normal
     product $k$-adjacencies (Remarks 3.2 and 3.4).

## Main declarations

* **Example 3.5 (1)–(4) (universal and canonical)**:
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_scFourCycle4_iff`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_scFourCycle4_self`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_scFiveCycle26_three`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_scFiveCycle26_six`,
  `Papers.«arxiv-2309.01438».isCCompatibleAndNormal_scFiveCycle3D_self`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_scSixCycle8_four`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_scFourCycle8_scSixCycle8_four`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_scSixCycle2D_self`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_scFourCycle8_scSixCycle2D_self`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_scFourCycle8_iff`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_scFourCycle8_self`.
* **Example 3.5 (5) ($SC_{18}^{3, 6}$ square with $k \in \{472, 664, 728\}$)**:
  `Papers.«arxiv-2309.01438».slantedHexCycle3D`,
  `Papers.«arxiv-2309.01438».isSimpleClosedCurve_slantedHexCycle3D`,
  `Papers.«arxiv-2309.01438».slantedHexImage3D18`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_slantedHexImage3D18_iff`.
* **Remark 3.6 (1)–(2) and Remarks 3.2 & 3.4**:
  `Papers.«arxiv-2309.01438».mixedStepHexCycle3D`,
  `Papers.«arxiv-2309.01438».isSimpleClosedCurve_mixedStepHexCycle3D`,
  `Papers.«arxiv-2309.01438».mixedStepHexImage3D18`,
  `Papers.«arxiv-2309.01438».not_exists_isCCompatibleAdjacency_mixedStepHexImage3D18`,
  `Papers.«arxiv-2309.01438».not_exists_isNormalAdjacency_mixedStepHexImage3D18`,
  `Papers.«arxiv-2309.01438».not_exists_isNormalAdjacency_scFourCycle4_scSixCycle8`,
  `Papers.«arxiv-2309.01438».not_exists_isNormalAdjacency_scFourCycle4_scSixCycle2D_self`,
  `Papers.«arxiv-2309.01438».exists_two_distinct_isCCompatibleAdjacency_scFourCycle8`,
  `Papers.«arxiv-2309.01438».exists_three_distinct_isNormalAdjacency_slantedHexImage3D18`.

## Source correspondence

Corresponds to `arXiv:2309.01438v1` (`main.tex`, Section 3):
* `\label{s3}`, Example 3.5 (1) (line 239):
  `isCCompatibleAdjacency_scFourCycle4_iff`, `isCCompatibleAdjacency_scFourCycle4_self`.
* `\label{s3}`, Example 3.5 (2) (line 240):
  `isCCompatibleAdjacency_scFiveCycle26_three`, `isNormalAdjacency_scFiveCycle26_six`,
  `isCCompatibleAndNormal_scFiveCycle3D_self`.
* `\label{s3}`, Example 3.5 (3) (line 241):
  `isNormalAdjacency_scSixCycle8_four`, `isNormalAdjacency_scFourCycle8_scSixCycle8_four`,
  `isNormalAdjacency_scSixCycle2D_self`, `isNormalAdjacency_scFourCycle8_scSixCycle2D_self`.
* `\label{s3}`, Example 3.5 (4) (line 242):
  `isCCompatibleAdjacency_scFourCycle8_iff`, `isCCompatibleAdjacency_scFourCycle8_self`.
* `\label{s3}`, Example 3.5 (5) (lines 243–245):
  `slantedHexCycle3D`, `isSimpleClosedCurve_slantedHexCycle3D`, `slantedHexImage3D18`,
  `isNormalAdjacency_slantedHexImage3D18_iff`.
* `\label{s3}`, Remark 3.6 (1)–(2) (lines 253–256) and Remarks 3.2 & 3.4 (lines 187–189, 231–233):
  `mixedStepHexCycle3D`, `isSimpleClosedCurve_mixedStepHexCycle3D`, `mixedStepHexImage3D18`,
  `not_exists_isCCompatibleAdjacency_mixedStepHexImage3D18`,
  `not_exists_isNormalAdjacency_mixedStepHexImage3D18`,
  `not_exists_isNormalAdjacency_scFourCycle4_scSixCycle8`,
  `not_exists_isNormalAdjacency_scFourCycle4_scSixCycle2D_self`,
  `exists_two_distinct_isCCompatibleAdjacency_scFourCycle8`,
  `exists_three_distinct_isNormalAdjacency_slantedHexImage3D18`.
-/

public section

namespace Papers.arxiv_2309_01438

open DigitalTopology Combinatorics.Grid

/-! ### 1. Example 3.5 (1)–(4): Universal and Canonical Product Realizations -/

section ExampleThreeFiveUniversal

private lemma ofSimpleClosedCurve_adj_zero_one {n t l : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) {s : Fin l → (Fin n → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l s) :
    (DigitalImage.ofSimpleClosedCurve hn ht1 htn s).graph.Adj
      ⟨s ⟨0, by have := (SimpleGraph.isSimpleClosedCurve_iff.mp hs).1; omega⟩,
        Set.mem_range_self _⟩
      ⟨s ⟨1, by have := (SimpleGraph.isSimpleClosedCurve_iff.mp hs).1; omega⟩,
        Set.mem_range_self _⟩ := by
  have hl4 : 4 ≤ l := (SimpleGraph.isSimpleClosedCurve_iff.mp hs).1
  rw [DigitalImage.ofSimpleClosedCurve_graph]
  refine ((SimpleGraph.isSimpleClosedCurve_iff.mp hs).2.2 ⟨0, by omega⟩ ⟨1, by omega⟩).mpr ?_
  rw [SimpleGraph.cycleGraph_adj', Fin.sub_def, Fin.sub_val_of_le (by omega : 0 ≤ 1)]
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega : l - 1 + 0 < l)]
  omega

/-- **Example 3.5 (1)** (universal form): for any two realizations `s₁, s₂ : Fin 4 → (Fin 2 → ℤ)`
of $SC_4^{2, 4}$, the Cartesian product $SC_4^{2, 4} \times SC_4^{2, 4} \subseteq \mathbb{Z}^4$
admits a $C$-compatible $k(t, 4)$-adjacency if and only if $t = 1$, i.e., $k(1, 4) = 8$. -/
theorem isCCompatibleAdjacency_scFourCycle4_iff {s₁ s₂ : Fin 4 → (Fin 2 → ℤ)}
    (hs₁ : (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 4 s₁)
    (hs₂ : (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 4 s₂) (t : ℕ) :
    IsCCompatibleAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide) s₁)
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide) s₂) t ↔
      t = 1 := by
  set X := DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide) s₁
  set Y := DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide) s₂
  constructor
  · intro hc
    have hpos : 1 ≤ t := (isCCompatibleAdjacency_iff.mp hc).1
    by_contra hne1
    have ht2 : 2 ≤ t := by omega
    have hx01 := ofSimpleClosedCurve_adj_zero_one (by decide : 1 ≤ 2) le_rfl (by decide) hs₁
    have hy01 := ofSimpleClosedCurve_adj_zero_one (by decide : 1 ≤ 2) le_rfl (by decide) hs₂
    have hxl1 : intL1Dist (s₁ 0) (s₁ 1) = 1 :=
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp
        (SimpleGraph.digitalGridGraph_one 2 ▸
          ((SimpleGraph.isSimpleClosedCurve_iff.mp hs₁).2.2 0 1).mpr (by decide))
    have hyl1 : intL1Dist (s₂ 0) (s₂ 1) = 1 :=
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp
        (SimpleGraph.digitalGridGraph_one 2 ▸
          ((SimpleGraph.isSimpleClosedCurve_iff.mp hs₂).2.2 0 1).mpr (by decide))
    have hx_bds := DigitalImage.graph_adj.mp hx01
    have hy_bds := DigitalImage.graph_adj.mp hy01
    let x₀ : X.carrier := ⟨s₁ 0, Set.mem_range_self 0⟩
    let x₁ : X.carrier := ⟨s₁ 1, Set.mem_range_self 1⟩
    let y₀ : Y.carrier := ⟨s₂ 0, Set.mem_range_self 0⟩
    let y₁ : Y.carrier := ⟨s₂ 1, Set.mem_range_self 1⟩
    have hprod : (SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
        (Fin.append x₀.1 y₀.1) (Fin.append x₁.1 y₁.1) := by
      rw [SimpleGraph.digitalGridGraph_adj, intLInfDist_append, intL1Dist_append]
      refine ⟨fun h ↦ hx01.ne (Subtype.ext (funext fun i ↦ ?_)),
        max_le hx_bds.2.1 hy_bds.2.1, ?_⟩
      · have hi := congr_fun h (Fin.castAdd Y.dim i)
        rwa [Fin.append_left, Fin.append_left] at hi
      · change intL1Dist (s₁ 0) (s₁ 1) + intL1Dist (s₂ 0) (s₂ 1) ≤ t
        omega
    rcases ((isCCompatibleAdjacency_iff.mp hc).2.2 (x₀, y₀) (x₁, y₁)
      (fun h ↦ hx01.ne (congrArg Prod.fst h))).mp hprod with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hx01.ne heq
    · exact hy01.ne heq
  · rintro rfl
    exact isCCompatibleAdjacency_one X Y rfl rfl

/-- **Example 3.5 (1)** (canonical form): the product of two canonical $4$-cycles `scFourCycle 2 1`
has $C$-compatible $8$-adjacency (`t = 1`, `digitalAdjacencyNum 1 4 = 8`). -/
theorem isCCompatibleAdjacency_scFourCycle4_self :
    IsCCompatibleAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide)
        (scFourCycle 2 1 (by decide) le_rfl (by decide)))
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide)
        (scFourCycle 2 1 (by decide) le_rfl (by decide))) 1 ∧
      SimpleGraph.digitalAdjacencyNum 1 4 = 8 :=
  ⟨(isCCompatibleAdjacency_scFourCycle4_iff
      (isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide))
      (isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide)) 1).mpr rfl,
    by decide⟩

/-- **Example 3.5 (2)** ($C$-compatible part, universal form): for any two realizations
`s₁, s₂ : Fin 5 → (Fin 3 → ℤ)` of $SC_{26}^{3, 5}$, the Cartesian product
$SC_{26}^{3, 5} \times SC_{26}^{3, 5} \subseteq \mathbb{Z}^6$ admits a $C$-compatible
$k(3, 6)$-adjacency (`t = 3`, `digitalAdjacencyNum 3 6 = 232`). -/
theorem isCCompatibleAdjacency_scFiveCycle26_three {s₁ s₂ : Fin 5 → (Fin 3 → ℤ)}
    (hs₁ : (SimpleGraph.digitalGridGraph 3 3).IsSimpleClosedCurve 5 s₁)
    (hs₂ : (SimpleGraph.digitalGridGraph 3 3).IsSimpleClosedCurve 5 s₂) :
    IsCCompatibleAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl s₁)
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl s₂) 3 := by
  refine isCCompatibleAdjacency_of_l1_bounds (m₁ := 2) (m₂ := 2) le_rfl le_rfl
    (by simp [DigitalImage.ofSimpleClosedCurve_dim]) ?_ ?_ ?_ ?_ (by decide)
  · intro x₁ x₂ hne hinf _
    rw [DigitalImage.graph_adj, DigitalImage.ofSimpleClosedCurve_adjParam]
    have hmul := intL1Dist_le_mul_intLInfDist x₁.1 x₂.1
    have hdim := DigitalImage.ofSimpleClosedCurve_dim
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl s₁
    exact ⟨hne, hinf, by omega⟩
  · intro y₁ y₂ hne hinf _
    rw [DigitalImage.graph_adj, DigitalImage.ofSimpleClosedCurve_adjParam]
    have hmul := intL1Dist_le_mul_intLInfDist y₁.1 y₂.1
    have hdim := DigitalImage.ofSimpleClosedCurve_dim
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl s₂
    exact ⟨hne, hinf, by omega⟩
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne hinf
    exact two_le_intL1Dist_of_isSimpleClosedCurve_three_three_five hs₁
      (Subtype.coe_ne_coe.mpr hne) hinf
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne hinf
    exact two_le_intL1Dist_of_isSimpleClosedCurve_three_three_five hs₂
      (Subtype.coe_ne_coe.mpr hne) hinf

/-- **Example 3.5 (2)** (normal part, universal form): for any two realizations
`s₁, s₂ : Fin 5 → (Fin 3 → ℤ)` of $SC_{26}^{3, 5}$, the Cartesian product
$SC_{26}^{3, 5} \times SC_{26}^{3, 5} \subseteq \mathbb{Z}^6$ admits a normal $k(6, 6)$-adjacency
(`t = 6`, `digitalAdjacencyNum 6 6 = 728`). -/
theorem isNormalAdjacency_scFiveCycle26_six {s₁ s₂ : Fin 5 → (Fin 3 → ℤ)}
    (_hs₁ : (SimpleGraph.digitalGridGraph 3 3).IsSimpleClosedCurve 5 s₁)
    (_hs₂ : (SimpleGraph.digitalGridGraph 3 3).IsSimpleClosedCurve 5 s₂) :
    IsNormalAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl s₁)
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl s₂) 6 :=
  isNormalAdjacency_add_dim _ _ rfl rfl

/-- **Example 3.5 (2)** (canonical form): on the canonical $3$-dimensional $26$-adjacent $5$-cycle
`scFiveCycle3D`, `scFiveCycle3D × scFiveCycle3D` has both $C$-compatible $k(3, 6)$-adjacency
(`232`) and normal $k(6, 6)$-adjacency (`728`). -/
theorem isCCompatibleAndNormal_scFiveCycle3D_self :
    IsCCompatibleAdjacency
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl
          scFiveCycle3D)
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl
          scFiveCycle3D) 3 ∧
      IsNormalAdjacency
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl
          scFiveCycle3D)
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl
          scFiveCycle3D) 6 ∧
      SimpleGraph.digitalAdjacencyNum 3 6 = 232 ∧
      SimpleGraph.digitalAdjacencyNum 6 6 = 728 :=
  ⟨isCCompatibleAdjacency_scFiveCycle26_three isSimpleClosedCurve_scFiveCycle3D
      isSimpleClosedCurve_scFiveCycle3D,
    isNormalAdjacency_scFiveCycle26_six isSimpleClosedCurve_scFiveCycle3D
      isSimpleClosedCurve_scFiveCycle3D,
    by decide, by decide⟩

/-- **Example 3.5 (3)** (first part, universal form): for any two realizations
`s₁, s₂ : Fin 6 → (Fin 2 → ℤ)` of $SC_8^{2, 6}$, $SC_8^{2, 6} \times SC_8^{2, 6} \subseteq
\mathbb{Z}^4$ admits a normal $80$-adjacency (`t = 4`, `digitalAdjacencyNum 4 4 = 80`). -/
theorem isNormalAdjacency_scSixCycle8_four {s₁ s₂ : Fin 6 → (Fin 2 → ℤ)}
    (_hs₁ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 6 s₁)
    (_hs₂ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 6 s₂) :
    IsNormalAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₁)
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₂) 4 :=
  isNormalAdjacency_add_dim _ _ rfl rfl

/-- **Example 3.5 (3)** (second part, universal form): for any realizations
`s₁ : Fin 4 → (Fin 2 → ℤ)` of $SC_8^{2, 4}$ and `s₂ : Fin 6 → (Fin 2 → ℤ)` of $SC_8^{2, 6}$,
$SC_8^{2, 4} \times SC_8^{2, 6} \subseteq \mathbb{Z}^4$ admits a normal $80$-adjacency
(`t = 4`, `digitalAdjacencyNum 4 4 = 80`). -/
theorem isNormalAdjacency_scFourCycle8_scSixCycle8_four {s₁ : Fin 4 → (Fin 2 → ℤ)}
    {s₂ : Fin 6 → (Fin 2 → ℤ)}
    (_hs₁ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 4 s₁)
    (_hs₂ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 6 s₂) :
    IsNormalAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₁)
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₂) 4 :=
  isNormalAdjacency_add_dim _ _ rfl rfl

/-- **Example 3.5 (3)** (canonical form for $SC_8^{2, 6} \times SC_8^{2, 6}$): on
`scSixCycle2D`, `scSixCycle2D × scSixCycle2D` has normal $80$-adjacency (`t = 4`,
`digitalAdjacencyNum 4 4 = 80`). -/
theorem isNormalAdjacency_scSixCycle2D_self :
    IsNormalAdjacency
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
          scSixCycle2D)
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
          scSixCycle2D) 4 ∧
      SimpleGraph.digitalAdjacencyNum 4 4 = 80 :=
  ⟨isNormalAdjacency_scSixCycle8_four isSimpleClosedCurve_scSixCycle2D
      isSimpleClosedCurve_scSixCycle2D,
    by decide⟩

/-- **Example 3.5 (3)** (canonical form for $SC_8^{2, 4} \times SC_8^{2, 6}$): on
`scFourCycle 2 2` and `scSixCycle2D`, the product has normal $80$-adjacency (`t = 4`,
`digitalAdjacencyNum 4 4 = 80`). -/
theorem isNormalAdjacency_scFourCycle8_scSixCycle2D_self :
    IsNormalAdjacency
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
          (scFourCycle 2 2 (by decide) (by decide) le_rfl))
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
          scSixCycle2D) 4 ∧
      SimpleGraph.digitalAdjacencyNum 4 4 = 80 :=
  ⟨isNormalAdjacency_scFourCycle8_scSixCycle8_four
      (isSimpleClosedCurve_scFourCycle 2 2 (by decide) (by decide) le_rfl)
      isSimpleClosedCurve_scSixCycle2D,
    by decide⟩

/-- **Example 3.5 (4)** (universal form): for any two realizations `s₁, s₂ : Fin 4 → (Fin 2 → ℤ)`
of $SC_8^{2, 4}$, the Cartesian product $SC_8^{2, 4} \times SC_8^{2, 4} \subseteq \mathbb{Z}^4$
admits a $C$-compatible $k(t, 4)$-adjacency if and only if $t \in \{2, 3\}$, i.e.,
$k \in \{32 = k(2, 4), 64 = k(3, 4)\}$. -/
theorem isCCompatibleAdjacency_scFourCycle8_iff {s₁ s₂ : Fin 4 → (Fin 2 → ℤ)}
    (hs₁ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 4 s₁)
    (hs₂ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 4 s₂) (t : ℕ) :
    IsCCompatibleAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₁)
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₂) t ↔
      t = 2 ∨ t = 3 := by
  set X := DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₁
  set Y := DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₂
  have hx01 := ofSimpleClosedCurve_adj_zero_one (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl hs₁
  have hy01 := ofSimpleClosedCurve_adj_zero_one (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl hs₂
  have hx01_bds := DigitalImage.graph_adj.mp hx01
  have hy01_bds := DigitalImage.graph_adj.mp hy01
  have hxl1 : intL1Dist (s₁ 0) (s₁ 1) = 2 :=
    intL1Dist_eq_two_of_isSimpleClosedCurve_two_two_four hs₁
      (Subtype.coe_ne_coe.mpr hx01_bds.1) hx01_bds.2.1
  have hyl1 : intL1Dist (s₂ 0) (s₂ 1) = 2 :=
    intL1Dist_eq_two_of_isSimpleClosedCurve_two_two_four hs₂
      (Subtype.coe_ne_coe.mpr hy01_bds.1) hy01_bds.2.1
  constructor
  · intro hc
    have hpos : 1 ≤ t := (isCCompatibleAdjacency_iff.mp hc).1
    have hle4 : t ≤ 4 := (isCCompatibleAdjacency_iff.mp hc).2.1
    by_cases ht1 : t = 1
    · subst ht1
      have hadj := ((isCCompatibleAdjacency_iff.mp hc).2.2
        (⟨s₁ 0, Set.mem_range_self 0⟩, ⟨s₂ 0, Set.mem_range_self 0⟩)
        (⟨s₁ 1, Set.mem_range_self 1⟩, ⟨s₂ 0, Set.mem_range_self 0⟩)
        (fun h ↦ hx01.ne (congrArg Prod.fst h))).mpr (Or.inr ⟨rfl, hx01⟩)
      rw [SimpleGraph.digitalGridGraph_adj, intL1Dist_append, intL1Dist_self, add_zero] at hadj
      have hle1 : intL1Dist (s₁ 0) (s₁ 1) ≤ 1 := hadj.2.2
      omega
    · by_cases ht4 : t = 4
      · subst ht4
        let x₀ : X.carrier := ⟨s₁ 0, Set.mem_range_self 0⟩
        let x₁ : X.carrier := ⟨s₁ 1, Set.mem_range_self 1⟩
        let y₀ : Y.carrier := ⟨s₂ 0, Set.mem_range_self 0⟩
        let y₁ : Y.carrier := ⟨s₂ 1, Set.mem_range_self 1⟩
        have hprod : (SimpleGraph.digitalGridGraph (X.dim + Y.dim) 4).Adj
            (Fin.append x₀.1 y₀.1) (Fin.append x₁.1 y₁.1) := by
          rw [SimpleGraph.digitalGridGraph_adj, intLInfDist_append, intL1Dist_append]
          refine ⟨fun h ↦ hx01.ne (Subtype.ext (funext fun i ↦ ?_)),
            max_le hx01_bds.2.1 hy01_bds.2.1, ?_⟩
          · have hi := congr_fun h (Fin.castAdd Y.dim i)
            rwa [Fin.append_left, Fin.append_left] at hi
          · change intL1Dist (s₁ 0) (s₁ 1) + intL1Dist (s₂ 0) (s₂ 1) ≤ 4
            omega
        rcases ((isCCompatibleAdjacency_iff.mp hc).2.2 (x₀, y₀) (x₁, y₁)
          (fun h ↦ hx01.ne (congrArg Prod.fst h))).mp hprod with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact False.elim (hx01.ne heq)
        · exact False.elim (hy01.ne heq)
      · omega
  · intro ht
    refine isCCompatibleAdjacency_of_l1_bounds (m₁ := 2) (m₂ := 2)
      (by simp [X, DigitalImage.ofSimpleClosedCurve_adjParam]; omega)
      (by simp [Y, DigitalImage.ofSimpleClosedCurve_adjParam]; omega)
      (by simp [X, Y, DigitalImage.ofSimpleClosedCurve_dim]; omega) ?_ ?_ ?_ ?_ (by omega)
    · intro x₁ x₂ hne hinf _
      rw [DigitalImage.graph_adj, DigitalImage.ofSimpleClosedCurve_adjParam]
      have hdim : X.dim = 2 := DigitalImage.ofSimpleClosedCurve_dim
        (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₁
      have hmul := (intL1Dist_le_mul_intLInfDist x₁.1 x₂.1).trans
        (Nat.mul_le_mul_right _ hdim.le)
      exact ⟨hne, hinf, by omega⟩
    · intro y₁ y₂ hne hinf _
      rw [DigitalImage.graph_adj, DigitalImage.ofSimpleClosedCurve_adjParam]
      have hdim : Y.dim = 2 := DigitalImage.ofSimpleClosedCurve_dim
        (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₂
      have hmul := (intL1Dist_le_mul_intLInfDist y₁.1 y₂.1).trans
        (Nat.mul_le_mul_right _ hdim.le)
      exact ⟨hne, hinf, by omega⟩
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne hinf
      exact (intL1Dist_eq_two_of_isSimpleClosedCurve_two_two_four hs₁
        (Subtype.coe_ne_coe.mpr hne) hinf).ge
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne hinf
      exact (intL1Dist_eq_two_of_isSimpleClosedCurve_two_two_four hs₂
        (Subtype.coe_ne_coe.mpr hne) hinf).ge

/-- **Example 3.5 (4)** (canonical form): on `scFourCycle 2 2`, the product has $C$-compatible
$32$-adjacency (`t = 2`) and $64$-adjacency (`t = 3`). -/
theorem isCCompatibleAdjacency_scFourCycle8_self :
    IsCCompatibleAdjacency
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
          (scFourCycle 2 2 (by decide) (by decide) le_rfl))
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
          (scFourCycle 2 2 (by decide) (by decide) le_rfl)) 2 ∧
      IsCCompatibleAdjacency
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
          (scFourCycle 2 2 (by decide) (by decide) le_rfl))
        (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
          (scFourCycle 2 2 (by decide) (by decide) le_rfl)) 3 ∧
      SimpleGraph.digitalAdjacencyNum 2 4 = 32 ∧
      SimpleGraph.digitalAdjacencyNum 3 4 = 64 := by
  have hsc := isSimpleClosedCurve_scFourCycle 2 2 (by decide) (by decide) le_rfl
  exact ⟨(isCCompatibleAdjacency_scFourCycle8_iff hsc hsc 2).mpr (Or.inl rfl),
    (isCCompatibleAdjacency_scFourCycle8_iff hsc hsc 3).mpr (Or.inr rfl),
    by decide, by decide⟩

end ExampleThreeFiveUniversal

/-! ### 2. Example 3.5 (5): The $SC_{18}^{3, 6}$ Slanted Hexagon and Normal $472/664/728$-Adjacency
-/

section SlantedHexagonExample

/-- The $6$-point sequence in $\mathbb{Z}^3$ from Example 3.5 (5):
$x_0 = (0, 0, 0)$, $x_1 = (1, 1, 0)$, $x_2 = (1, 2, 1)$, $x_3 = (0, 3, 1)$,
$x_4 = (-1, 2, 1)$, $x_5 = (-1, 1, 0)$. -/
def slantedHexCycle3D : Fin 6 → (Fin 3 → ℤ)
  | 0 => ![0, 0, 0]
  | 1 => ![1, 1, 0]
  | 2 => ![1, 2, 1]
  | 3 => ![0, 3, 1]
  | 4 => ![-1, 2, 1]
  | 5 => ![-1, 1, 0]

lemma slantedHexCycle3D_def :
    slantedHexCycle3D = fun
      | 0 => ![0, 0, 0]
      | 1 => ![1, 1, 0]
      | 2 => ![1, 2, 1]
      | 3 => ![0, 3, 1]
      | 4 => ![-1, 2, 1]
      | 5 => ![-1, 1, 0] := by
  rfl

@[simp, grind =]
lemma slantedHexCycle3D_zero : slantedHexCycle3D 0 = ![0, 0, 0] := by rfl

@[simp, grind =]
lemma slantedHexCycle3D_one : slantedHexCycle3D 1 = ![1, 1, 0] := by rfl

@[simp, grind =]
lemma slantedHexCycle3D_two : slantedHexCycle3D 2 = ![1, 2, 1] := by rfl

@[simp, grind =]
lemma slantedHexCycle3D_three : slantedHexCycle3D 3 = ![0, 3, 1] := by rfl

@[simp, grind =]
lemma slantedHexCycle3D_four : slantedHexCycle3D 4 = ![-1, 2, 1] := by rfl

@[simp, grind =]
lemma slantedHexCycle3D_five : slantedHexCycle3D 5 = ![-1, 1, 0] := by rfl

/-- `slantedHexCycle3D` is a simple closed $18$-curve $SC_{18}^{3, 6}$ in
`SimpleGraph.digitalGridGraph 3 2`. -/
theorem isSimpleClosedCurve_slantedHexCycle3D :
    (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 6 slantedHexCycle3D := by
  rw [SimpleGraph.isSimpleClosedCurve_iff]
  refine ⟨by decide, fun i j h ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [slantedHexCycle3D, funext_iff, Fin.forall_fin_succ]
  · fin_cases i <;> fin_cases j <;> decide

/-- The digital image `(X, 18)` in $\mathbb{Z}^3$ (`dim = 3`, `adjParam = 2`) spanned by
`slantedHexCycle3D`. -/
def slantedHexImage3D18 : DigitalImage :=
  DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide)
    slantedHexCycle3D

lemma slantedHexImage3D18_def :
    slantedHexImage3D18 =
      DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide)
        slantedHexCycle3D := by
  rfl

@[simp, grind =]
lemma slantedHexImage3D18_dim : slantedHexImage3D18.dim = 3 := by rfl

@[simp, grind =]
lemma slantedHexImage3D18_adjParam : slantedHexImage3D18.adjParam = 2 := by rfl

@[simp, grind =]
lemma slantedHexImage3D18_adjNum : slantedHexImage3D18.adjNum = 18 := by
  rw [DigitalImage.adjNum_def, slantedHexImage3D18_adjParam, slantedHexImage3D18_dim]
  decide

private lemma slantedHexImage3D18_adj_iff (i j : Fin 6) :
    slantedHexImage3D18.graph.Adj
        ⟨slantedHexCycle3D i, Set.mem_range_self i⟩
        ⟨slantedHexCycle3D j, Set.mem_range_self j⟩ ↔
      (SimpleGraph.digitalGridGraph 3 2).Adj (slantedHexCycle3D i) (slantedHexCycle3D j) :=
  Iff.rfl

private lemma slantedHexImage3D18_close_imp_adj (x₁ x₂ : slantedHexImage3D18.carrier)
    (hne : x₁ ≠ x₂) (hinf : intLInfDist x₁.1 x₂.1 ≤ 1) :
    slantedHexImage3D18.graph.Adj x₁ x₂ := by
  rcases x₁ with ⟨_, i, rfl⟩
  rcases x₂ with ⟨_, j, rfl⟩
  have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
  have hinf' : intLInfDist (slantedHexCycle3D i) (slantedHexCycle3D j) ≤ 1 := hinf
  rw [slantedHexImage3D18_adj_iff]
  revert hij hinf'
  fin_cases i <;> fin_cases j <;> decide

/-- **Example 3.5 (5)**: the Cartesian square $X^2 \subseteq \mathbb{Z}^6$ of
`slantedHexImage3D18` admits a normal $k(t, 6)$-adjacency if and only if $t \in \{4, 5, 6\}$, i.e.,
$k \in \{k(4, 6) = 472, k(5, 6) = 664, k(6, 6) = 728\}$. -/
theorem isNormalAdjacency_slantedHexImage3D18_iff (t : ℕ) :
    IsNormalAdjacency slantedHexImage3D18 slantedHexImage3D18 t ↔ t = 4 ∨ t = 5 ∨ t = 6 := by
  constructor
  · intro hn
    have ht6 : t ≤ 6 := by
      have h := (isNormalAdjacency_iff.mp hn).2.1
      rw [slantedHexImage3D18_dim] at h
      exact h
    let x₀ : slantedHexImage3D18.carrier := ⟨slantedHexCycle3D 0, Set.mem_range_self 0⟩
    let x₁ : slantedHexImage3D18.carrier := ⟨slantedHexCycle3D 1, Set.mem_range_self 1⟩
    have h01 : slantedHexImage3D18.graph.Adj x₀ x₁ :=
      (slantedHexImage3D18_adj_iff 0 1).mpr
        (((SimpleGraph.isSimpleClosedCurve_iff.mp
          isSimpleClosedCurve_slantedHexCycle3D).2.2 0 1).mpr (by decide))
    have hprod := ((isNormalAdjacency_iff.mp hn).2.2 (x₀, x₀) (x₁, x₁)
      (fun h ↦ h01.ne (congrArg Prod.fst h))).mpr (Or.inr (Or.inr ⟨h01, h01⟩))
    rw [SimpleGraph.digitalGridGraph_adj] at hprod
    have hl1 : intL1Dist (Fin.append (slantedHexCycle3D 0) (slantedHexCycle3D 0))
        (Fin.append (slantedHexCycle3D 1) (slantedHexCycle3D 1)) = 4 := by decide
    have hle : intL1Dist (Fin.append (slantedHexCycle3D 0) (slantedHexCycle3D 0))
        (Fin.append (slantedHexCycle3D 1) (slantedHexCycle3D 1)) ≤ t := hprod.2.2
    omega
  · intro ht
    refine isNormalAdjacency_of_close_imp_adj
      (by rw [slantedHexImage3D18_adjParam]; omega)
      (by rw [slantedHexImage3D18_dim]; omega)
      slantedHexImage3D18_close_imp_adj slantedHexImage3D18_close_imp_adj

/-- Explicit connectivity values for Example 3.5 (5): $k(4, 6) = 472$, $k(5, 6) = 664$, and
$k(6, 6) = 728$. -/
theorem slantedHexImage3D18_normal_adjNums :
    SimpleGraph.digitalAdjacencyNum 4 6 = 472 ∧
      SimpleGraph.digitalAdjacencyNum 5 6 = 664 ∧
      SimpleGraph.digitalAdjacencyNum 6 6 = 728 := by
  decide

end SlantedHexagonExample

/-! ### 3. Remark 3.6 (1)–(2) and Remarks 3.2 & 3.4: Existence and Uniqueness Failures -/

section RemarkThreeSixObstructions

/-- The $6$-point sequence $MSC_{18} = (x_i)_{i \in [0, 5]_{\mathbb{Z}}}$ in $\mathbb{Z}^3$ from
Remark 3.6 (1): $x_0 = (0, 0, 0)$, $x_1 = (1, -1, 0)$, $x_2 = (1, -1, 1)$, $x_3 = (2, 0, 1)$,
$x_4 = (1, 1, 1)$, $x_5 = (1, 1, 0)$. -/
def mixedStepHexCycle3D : Fin 6 → (Fin 3 → ℤ)
  | 0 => ![0, 0, 0]
  | 1 => ![1, -1, 0]
  | 2 => ![1, -1, 1]
  | 3 => ![2, 0, 1]
  | 4 => ![1, 1, 1]
  | 5 => ![1, 1, 0]

lemma mixedStepHexCycle3D_def :
    mixedStepHexCycle3D = fun
      | 0 => ![0, 0, 0]
      | 1 => ![1, -1, 0]
      | 2 => ![1, -1, 1]
      | 3 => ![2, 0, 1]
      | 4 => ![1, 1, 1]
      | 5 => ![1, 1, 0] := by
  rfl

@[simp, grind =]
lemma mixedStepHexCycle3D_zero : mixedStepHexCycle3D 0 = ![0, 0, 0] := by rfl

@[simp, grind =]
lemma mixedStepHexCycle3D_one : mixedStepHexCycle3D 1 = ![1, -1, 0] := by rfl

@[simp, grind =]
lemma mixedStepHexCycle3D_two : mixedStepHexCycle3D 2 = ![1, -1, 1] := by rfl

@[simp, grind =]
lemma mixedStepHexCycle3D_three : mixedStepHexCycle3D 3 = ![2, 0, 1] := by rfl

@[simp, grind =]
lemma mixedStepHexCycle3D_four : mixedStepHexCycle3D 4 = ![1, 1, 1] := by rfl

@[simp, grind =]
lemma mixedStepHexCycle3D_five : mixedStepHexCycle3D 5 = ![1, 1, 0] := by rfl

/-- `mixedStepHexCycle3D` ($MSC_{18}$) is a simple closed $18$-curve $SC_{18}^{3, 6}$ in
`SimpleGraph.digitalGridGraph 3 2`. -/
theorem isSimpleClosedCurve_mixedStepHexCycle3D :
    (SimpleGraph.digitalGridGraph 3 2).IsSimpleClosedCurve 6 mixedStepHexCycle3D := by
  rw [SimpleGraph.isSimpleClosedCurve_iff]
  refine ⟨by decide, fun i j h ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [mixedStepHexCycle3D, funext_iff, Fin.forall_fin_succ]
  · fin_cases i <;> fin_cases j <;> decide

/-- The digital image $(MSC_{18}, 18)$ in $\mathbb{Z}^3$ (`dim = 3`, `adjParam = 2`). -/
def mixedStepHexImage3D18 : DigitalImage :=
  DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide)
    mixedStepHexCycle3D

lemma mixedStepHexImage3D18_def :
    mixedStepHexImage3D18 =
      DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide)
        mixedStepHexCycle3D := by
  rfl

@[simp, grind =]
lemma mixedStepHexImage3D18_dim : mixedStepHexImage3D18.dim = 3 := by rfl

@[simp, grind =]
lemma mixedStepHexImage3D18_adjParam : mixedStepHexImage3D18.adjParam = 2 := by rfl

@[simp, grind =]
lemma mixedStepHexImage3D18_adjNum : mixedStepHexImage3D18.adjNum = 18 := by
  rw [DigitalImage.adjNum_def, mixedStepHexImage3D18_adjParam, mixedStepHexImage3D18_dim]
  decide

private lemma mixedStepHexImage3D18_adj_iff (i j : Fin 6) :
    mixedStepHexImage3D18.graph.Adj
        ⟨mixedStepHexCycle3D i, Set.mem_range_self i⟩
        ⟨mixedStepHexCycle3D j, Set.mem_range_self j⟩ ↔
      (SimpleGraph.digitalGridGraph 3 2).Adj (mixedStepHexCycle3D i) (mixedStepHexCycle3D j) :=
  Iff.rfl

/-- **Remark 3.6 (1)** ($C$-compatible non-existence): $MSC_{18} \times MSC_{18} \subseteq
\mathbb{Z}^6$ admits no $C$-compatible $k(t, 6)$-adjacency for any $t \in \mathbb{N}$ (since the
$\ell_1$-length $2$ edge $x_0 \sim x_1$ dominates the sum of the two $\ell_1$-length $1$ edges
$x_1 \sim x_2$ and $x_4 \sim x_5$). -/
theorem not_exists_isCCompatibleAdjacency_mixedStepHexImage3D18 :
    ¬ ∃ t : ℕ, IsCCompatibleAdjacency mixedStepHexImage3D18 mixedStepHexImage3D18 t := by
  rintro ⟨t, hc⟩
  let x₀ : mixedStepHexImage3D18.carrier := ⟨mixedStepHexCycle3D 0, Set.mem_range_self 0⟩
  let x₁ : mixedStepHexImage3D18.carrier := ⟨mixedStepHexCycle3D 1, Set.mem_range_self 1⟩
  let x₂ : mixedStepHexImage3D18.carrier := ⟨mixedStepHexCycle3D 2, Set.mem_range_self 2⟩
  let x₄ : mixedStepHexImage3D18.carrier := ⟨mixedStepHexCycle3D 4, Set.mem_range_self 4⟩
  let x₅ : mixedStepHexImage3D18.carrier := ⟨mixedStepHexCycle3D 5, Set.mem_range_self 5⟩
  have h01 : mixedStepHexImage3D18.graph.Adj x₀ x₁ :=
    (mixedStepHexImage3D18_adj_iff 0 1).mpr
      (((SimpleGraph.isSimpleClosedCurve_iff.mp
        isSimpleClosedCurve_mixedStepHexCycle3D).2.2 0 1).mpr (by decide))
  exact not_isCCompatibleAdjacency_of_edge_sum_le h01
    (by decide : x₁ ≠ x₂) (by decide : intLInfDist x₁.1 x₂.1 ≤ 1)
    (by decide : x₄ ≠ x₅) (by decide : intLInfDist x₄.1 x₅.1 ≤ 1)
    (by decide : intL1Dist x₁.1 x₂.1 + intL1Dist x₄.1 x₅.1 ≤ intL1Dist x₀.1 x₁.1) t hc

/-- **Remark 3.6 (1)** (normal non-existence): $MSC_{18} \times MSC_{18} \subseteq \mathbb{Z}^6$
admits no normal $k(t, 6)$-adjacency for any $t \in \mathbb{N}$ (since the non-adjacent
$\ell_\infty$-close pair $x_0, x_2$ has $\ell_1$-distance $3 \le \|x_0 - x_1\|_1 +
\|x_1 - x_2\|_1$). -/
theorem not_exists_isNormalAdjacency_mixedStepHexImage3D18 :
    ¬ ∃ t : ℕ, IsNormalAdjacency mixedStepHexImage3D18 mixedStepHexImage3D18 t := by
  rintro ⟨t, hn⟩
  let x₀ : mixedStepHexImage3D18.carrier := ⟨mixedStepHexCycle3D 0, Set.mem_range_self 0⟩
  let x₁ : mixedStepHexImage3D18.carrier := ⟨mixedStepHexCycle3D 1, Set.mem_range_self 1⟩
  let x₂ : mixedStepHexImage3D18.carrier := ⟨mixedStepHexCycle3D 2, Set.mem_range_self 2⟩
  have h01 : mixedStepHexImage3D18.graph.Adj x₀ x₁ :=
    (mixedStepHexImage3D18_adj_iff 0 1).mpr
      (((SimpleGraph.isSimpleClosedCurve_iff.mp
        isSimpleClosedCurve_mixedStepHexCycle3D).2.2 0 1).mpr (by decide))
  have h12 : mixedStepHexImage3D18.graph.Adj x₁ x₂ :=
    (mixedStepHexImage3D18_adj_iff 1 2).mpr
      (((SimpleGraph.isSimpleClosedCurve_iff.mp
        isSimpleClosedCurve_mixedStepHexCycle3D).2.2 1 2).mpr (by decide))
  have hn02 : ¬ mixedStepHexImage3D18.graph.Adj x₀ x₂ := by
    rw [mixedStepHexImage3D18_adj_iff]
    decide
  exact not_isNormalAdjacency_of_close_nonAdj
    (by decide : x₀ ≠ x₂) (by decide : intLInfDist x₀.1 x₂.1 ≤ 1) hn02 h01 h12
    (by decide : intL1Dist x₀.1 x₂.1 ≤ intL1Dist x₀.1 x₁.1 + intL1Dist x₁.1 x₂.1) t hn

/-- **Remark 3.6 (2)** (universal form): for any realizations `s₁ : Fin 4 → (Fin 2 → ℤ)` of
$SC_4^{2, 4}$ and `s₂ : Fin 6 → (Fin 2 → ℤ)` of $SC_8^{2, 6}$, the product
$SC_4^{2, 4} \times SC_8^{2, 6} \subseteq \mathbb{Z}^4$ admits no normal $k(t, 4)$-adjacency for
any $t \in \mathbb{N}$ (in particular for $k \in \{8, 32, 64, 80\}$). -/
theorem not_exists_isNormalAdjacency_scFourCycle4_scSixCycle8 {s₁ : Fin 4 → (Fin 2 → ℤ)}
    {s₂ : Fin 6 → (Fin 2 → ℤ)}
    (hs₁ : (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 4 s₁)
    (hs₂ : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 6 s₂) :
    ¬ ∃ t : ℕ, IsNormalAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide) s₁)
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl s₂) t := by
  rintro ⟨t, hn⟩
  obtain ⟨hne02, hna02, hinf02, hl102⟩ :=
    exists_close_nonAdj_of_isSimpleClosedCurve_two_one_four hs₁
  have hx01 := ofSimpleClosedCurve_adj_zero_one (by decide : 1 ≤ 2) le_rfl (by decide) hs₁
  have hy01 := ofSimpleClosedCurve_adj_zero_one (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl hs₂
  have hxl1 : intL1Dist (s₁ 0) (s₁ 1) = 1 :=
    SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp
      (SimpleGraph.digitalGridGraph_one 2 ▸
        ((SimpleGraph.isSimpleClosedCurve_iff.mp hs₁).2.2 0 1).mpr (by decide))
  have hyl1_ne0 : intL1Dist (s₂ 0) (s₂ 1) ≠ 0 :=
    mt intL1Dist_eq_zero_iff.mp (Subtype.coe_ne_coe.mpr (DigitalImage.graph_adj.mp hy01).1)
  have hna02' :
      ¬ (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide) s₁).graph.Adj
        ⟨s₁ 0, Set.mem_range_self 0⟩ ⟨s₁ 2, Set.mem_range_self 2⟩ := by
    rw [DigitalImage.ofSimpleClosedCurve_graph]
    exact hna02
  exact not_isNormalAdjacency_of_close_nonAdj
    (Subtype.coe_ne_coe.mp hne02) hinf02 hna02' hx01 hy01
    (by change intL1Dist (s₁ 0) (s₁ 2) ≤ intL1Dist (s₁ 0) (s₁ 1) + intL1Dist (s₂ 0) (s₂ 1)
        omega)
    t hn

/-- **Remark 3.6 (2)** (canonical form): on `scFourCycle 2 1` and `scSixCycle2D`, the product
admits no normal $k(t, 4)$-adjacency in $\mathbb{Z}^4$ for any $t \in \mathbb{N}$. -/
theorem not_exists_isNormalAdjacency_scFourCycle4_scSixCycle2D_self :
    ¬ ∃ t : ℕ, IsNormalAdjacency
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) le_rfl (by decide)
        (scFourCycle 2 1 (by decide) le_rfl (by decide)))
      (DigitalImage.ofSimpleClosedCurve (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl
        scSixCycle2D) t :=
  not_exists_isNormalAdjacency_scFourCycle4_scSixCycle8
    (isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide))
    isSimpleClosedCurve_scSixCycle2D

/-- **Remark 3.2** (non-uniqueness witness): there exist two digital images whose Cartesian product
admits two distinct $C$-compatible $k$-adjacencies ($k_1 = 32 \ne 64 = k_2$). -/
theorem exists_two_distinct_isCCompatibleAdjacency_scFourCycle8 :
    ∃ (X Y : DigitalImage) (t₁ t₂ : ℕ),
      IsCCompatibleAdjacency X Y t₁ ∧ IsCCompatibleAdjacency X Y t₂ ∧
        SimpleGraph.digitalAdjacencyNum t₁ (X.dim + Y.dim) ≠
          SimpleGraph.digitalAdjacencyNum t₂ (X.dim + Y.dim) :=
  ⟨_, _, 2, 3,
    isCCompatibleAdjacency_scFourCycle8_self.1,
    isCCompatibleAdjacency_scFourCycle8_self.2.1,
    by decide⟩

/-- **Remark 3.4** (non-uniqueness witness): there exist two digital images whose Cartesian product
admits three distinct normal $k$-adjacencies ($k_1 = 472$, $k_2 = 664$, $k_3 = 728$). -/
theorem exists_three_distinct_isNormalAdjacency_slantedHexImage3D18 :
    ∃ (X Y : DigitalImage) (t₁ t₂ t₃ : ℕ),
      IsNormalAdjacency X Y t₁ ∧ IsNormalAdjacency X Y t₂ ∧ IsNormalAdjacency X Y t₃ ∧
        SimpleGraph.digitalAdjacencyNum t₁ (X.dim + Y.dim) ≠
          SimpleGraph.digitalAdjacencyNum t₂ (X.dim + Y.dim) ∧
        SimpleGraph.digitalAdjacencyNum t₂ (X.dim + Y.dim) ≠
          SimpleGraph.digitalAdjacencyNum t₃ (X.dim + Y.dim) ∧
        SimpleGraph.digitalAdjacencyNum t₁ (X.dim + Y.dim) ≠
          SimpleGraph.digitalAdjacencyNum t₃ (X.dim + Y.dim) :=
  ⟨slantedHexImage3D18, slantedHexImage3D18, 4, 5, 6,
    (isNormalAdjacency_slantedHexImage3D18_iff 4).mpr (Or.inl rfl),
    (isNormalAdjacency_slantedHexImage3D18_iff 5).mpr (Or.inr (Or.inl rfl)),
    (isNormalAdjacency_slantedHexImage3D18_iff 6).mpr (Or.inr (Or.inr rfl)),
    by decide, by decide, by decide⟩

end RemarkThreeSixObstructions

end Papers.arxiv_2309_01438
