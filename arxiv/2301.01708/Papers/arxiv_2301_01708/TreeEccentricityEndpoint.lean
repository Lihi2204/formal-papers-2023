module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.TreeComplements
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric

import Mathlib.Tactic.Linter.Style
import PaperLib.Combinatorics.DistanceSpectrum.Barbell
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Tree Eccentricity Endpoint Formula and Exact $\mathcal{E}$-Spectra of $T_{n,3}^{a,b}$ and Stars

This module develops the structural and spectral prerequisites for the extremal second largest
$\mathcal{E}$-eigenvalue and $\mathcal{E}$-energy bounds on trees (Theorems 2.7 and 2.8) in
Section 2 of Iswar Mahato and M. Rajesh Kannan, *Extremal problems for the eccentricity matrices of
complements of trees* (`arXiv:2301.01708v1`), under standard Lean axioms:

1. **Tree eccentricity endpoint formula**: for every finite tree $T$ with a diametrical path
   $p = v_0 v_1 \dots v_d$ ($d = \mathrm{diam}(T)$), every vertex $x$ satisfies
   $\varepsilon(x) = \max(\mathrm{dist}(x, v_0), \mathrm{dist}(x, v_d))$; consequently
   $\varepsilon(v_0) = \varepsilon(v_d) = d$, and the endpoint rows $\mathcal{E}(T)_{v_0, z}$ and
   $\mathcal{E}(T)_{v_d, z}$ are determined explicitly by comparing $\mathrm{dist}(z, v_0)$ and
   $\mathrm{dist}(z, v_d)$.
2. **Exact $\mathcal{E}$-spectrum of $T_{n,3}^{a,b}$ (`treeT3 a b`)**: explicit block formula for
   `eccMatrix (treeT3 a b)`, equitable quotient matrix `treeT3EccQuotientMatrix`, characteristic
   polynomial, full spectrum multiset, ordered eigenvalues, $\mathcal{E}$-spectral radius, closed
   forms for $\xi_2(T_{n,3}^{a,b})$ and $\xi_2(T_{n,3}^{0, n - 4})$, and closed forms for
   $E_{\mathcal{E}}(T_{n,3}^{a,b})$ and $E_{\mathcal{E}}(T_{n,3}^{0, n - 4})$.
3. **Exact $\mathcal{E}$-spectrum and $\mathcal{E}$-energy of star graphs**: 2-block equitable
   partition of `eccMatrix (canonicalStarGraph k)` for $k \ge 2$, characteristic polynomial
   $(X + 2)^{k - 1}(X^2 - 2(k - 1)X - k)$, and exact energy $2(k - 1) + 2\sqrt{k^2 - k + 1}$.

## Main declarations

- **Endpoint formula**: `isTree_dist_le_max_endpoints`, `isTree_eccent_eq_max_edist_endpoints`,
  `isTree_eccent_eq_max_dist_endpoints`, `isTree_eccent_diam_endpoints`,
  `eccMatrix_diam_endpoint_left`, `eccMatrix_diam_endpoint_right`.
- **Exact $\mathcal{E}$-spectrum of $T_{n,3}^{a,b}$**: `treeT3EccInterBlock`,
  `eccMatrix_treeT3_apply`, `eccMatrix_treeT3_eq_ite`, `treeT3EccPosRoot1`, `treeT3EccPosRoot2`,
  `treeT3EccQuotientMatrix`, `isEquitableMatrixPartition_treeT3EccPart`,
  `charpoly_eccMatrix_treeT3`, `eccSpectrumMultiset_treeT3`, `eccEigenvalues_treeT3`,
  `eccSecondEigenvalue_treeT3`, `eccSecondEigenvalue_treeT3_zero`, `eccEnergy_treeT3`,
  `eccEnergy_treeT3_zero`.
- **Star graph $\mathcal{E}$-spectrum**: `eccMatrix_canonicalStarGraph_apply`,
  `charpoly_eccMatrix_canonicalStarGraph`, `eccEnergy_canonicalStarGraph`,
  `eccEnergy_canonicalStarGraph_sub_one`.

## Source correspondence

- Section 2, Theorems 2.7–2.8 (`24-12-22.tex`, lines 229–241):
  structural endpoint lemma and closed-form $\mathcal{E}$-spectra for $T_{n,3}^{a,b}$ and
  $K_{1, n - 1}$.

## Formalization notes

None in the scope of this module.
-/

public section

open SimpleGraph Polynomial
open scoped Matrix

namespace Papers.arxiv_2301_01708

/-! ### 1. Tree Eccentricity Endpoint Formula -/

section TreeEndpointFormula

private lemma isTree_dist_le_max_endpoints_core {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ vd : V} (hdiam : T.dist v₀ vd = T.diam) (x y : V) :
    T.dist x y ≤ max (T.dist x v₀) (T.dist x vd) := by
  have : Nonempty V := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  have h4 := hT.dist_add_dist_le_max x y v₀ vd
  have hy0 : T.dist y v₀ ≤ T.diam := dist_le_diam hed
  have hyd : T.dist y vd ≤ T.diam := dist_le_diam hed
  have hcomm0 : T.dist y v₀ = T.dist v₀ y := SimpleGraph.dist_comm
  have hcommd : T.dist y vd = T.dist vd y := SimpleGraph.dist_comm
  have hxy0 : T.dist v₀ x = T.dist x v₀ := SimpleGraph.dist_comm
  have hxyd : T.dist vd x = T.dist x vd := SimpleGraph.dist_comm
  rw [hdiam] at h4
  omega

/-- **Tree distance bound by diametrical endpoints**: in any finite tree `T`, if `v₀` and `vd`
realize `T.dist v₀ vd = T.diam`, then for all `x, y : V`,
`T.dist x y ≤ max (T.dist x v₀) (T.dist x vd)`. -/
theorem isTree_dist_le_max_endpoints {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ vd : V} (hdiam : T.dist v₀ vd = T.diam) (x y : V) :
    T.dist x y ≤ max (T.dist x v₀) (T.dist x vd) :=
  isTree_dist_le_max_endpoints_core hT hdiam x y

/-- **Tree eccentricity endpoint formula (`ℕ∞` form)**: in any finite tree `T`, if
`T.dist v₀ vd = T.diam`, then for every vertex `x : V`,
`T.eccent x = max (T.edist x v₀) (T.edist x vd)`. -/
theorem isTree_eccent_eq_max_edist_endpoints {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ vd : V} (hdiam : T.dist v₀ vd = T.diam) (x : V) :
    T.eccent x = max (T.edist x v₀) (T.edist x vd) := by
  refine le_antisymm ?_ (max_le edist_le_eccent edist_le_eccent)
  rw [eccent_le_iff]
  intro y
  rw [← (hT.connected x y).coe_dist_eq_edist, ← (hT.connected x v₀).coe_dist_eq_edist,
    ← (hT.connected x vd).coe_dist_eq_edist]
  have hle := isTree_dist_le_max_endpoints hT hdiam x y
  rcases le_total (T.dist x v₀) (T.dist x vd) with h | h
  · rw [max_eq_right h] at hle
    exact le_trans (Nat.cast_le.mpr hle) (le_max_right _ _)
  · rw [max_eq_left h] at hle
    exact le_trans (Nat.cast_le.mpr hle) (le_max_left _ _)

private lemma nat_cast_max_enat (a b : ℕ) :
    ((max a b : ℕ) : ℕ∞) = max (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
  · rw [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]

/-- **Tree eccentricity endpoint formula (`ℕ` form)**: in any finite tree `T`, if
`T.dist v₀ vd = T.diam`, then for every vertex `x : V`,
`T.eccent x = ((max (T.dist x v₀) (T.dist x vd) : ℕ) : ℕ∞)`. -/
theorem isTree_eccent_eq_max_dist_endpoints {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ vd : V} (hdiam : T.dist v₀ vd = T.diam) (x : V) :
    T.eccent x = ((max (T.dist x v₀) (T.dist x vd) : ℕ) : ℕ∞) := by
  rw [isTree_eccent_eq_max_edist_endpoints hT hdiam, ← (hT.connected x v₀).coe_dist_eq_edist,
    ← (hT.connected x vd).coe_dist_eq_edist, nat_cast_max_enat]

/-- Both endpoints `v₀, vd` of a diametrical pair in a finite tree have eccentricity equal to
`T.diam`. -/
theorem isTree_eccent_diam_endpoints {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ vd : V} (hdiam : T.dist v₀ vd = T.diam) :
    T.eccent v₀ = (T.diam : ℕ∞) ∧ T.eccent vd = (T.diam : ℕ∞) := by
  have h1 : T.dist v₀ vd = T.diam := hdiam
  have h2 : T.dist vd v₀ = T.diam := T.dist_comm.trans hdiam
  rw [isTree_eccent_eq_max_dist_endpoints hT hdiam v₀,
    isTree_eccent_eq_max_dist_endpoints hT hdiam vd, SimpleGraph.dist_self,
    SimpleGraph.dist_self, h1, h2, Nat.zero_max, Nat.max_zero]
  exact ⟨rfl, rfl⟩

/-- Along a diametrical pair `T.dist v₀ vd = T.diam` in a finite tree, if
`T.dist z vd ≤ T.dist z v₀`, then `eccMatrix T v₀ z = (T.dist z v₀ : ℝ)`. -/
theorem eccMatrix_diam_endpoint_left {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ vd : V} (hdiam : T.dist v₀ vd = T.diam) (_hd : 1 ≤ T.diam)
    {z : V} (hle : T.dist z vd ≤ T.dist z v₀) :
    eccMatrix T v₀ z = (T.dist z v₀ : ℝ) := by
  have : Nonempty V := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨hv₀, _⟩ := isTree_eccent_diam_endpoints hT hdiam
  have hz : T.eccent z = (T.dist z v₀ : ℕ∞) := by
    rw [isTree_eccent_eq_max_dist_endpoints hT hdiam z, max_eq_left hle]
  have hz_le : T.dist z v₀ ≤ T.diam := dist_le_diam hed
  have heq : T.edist v₀ z = min (T.eccent v₀) (T.eccent z) := by
    rw [← (hT.connected v₀ z).coe_dist_eq_edist, hv₀, hz, T.dist_comm]
    exact congrArg ((↑) : ℕ → ℕ∞) (min_eq_right hz_le).symm
  rw [eccMatrix_apply_of_connected hT.connected, ite_eq_left_iff.mpr (fun h ↦ (h heq).elim),
    T.dist_comm]

/-- Along a diametrical pair `T.dist v₀ vd = T.diam` in a finite tree, if
`T.dist z v₀ ≤ T.dist z vd`, then `eccMatrix T vd z = (T.dist z vd : ℝ)`. -/
theorem eccMatrix_diam_endpoint_right {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v₀ vd : V} (hdiam : T.dist v₀ vd = T.diam) (hd : 1 ≤ T.diam)
    {z : V} (hle : T.dist z v₀ ≤ T.dist z vd) :
    eccMatrix T vd z = (T.dist z vd : ℝ) :=
  eccMatrix_diam_endpoint_left hT (by rwa [T.dist_comm]) hd hle

/-- Along a shortest walk `p : T.Walk u₀ v₀` (`p.length = T.dist u₀ v₀`), distances between
indexed vertices equal `|i - j|` (natAbs of integer difference). -/
theorem dist_getVert_eq_natAbs_sub {V : Type*} {T : SimpleGraph V} {u₀ v₀ : V}
    {p : T.Walk u₀ v₀} (hp : p.length = T.dist u₀ v₀) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) = ((i : ℤ) - (j : ℤ)).natAbs := by
  rcases le_total i j with hij | hji
  · rw [dist_getVert_eq_sub_of_length_eq_dist hp hij hj]
    omega
  · rw [T.dist_comm, dist_getVert_eq_sub_of_length_eq_dist hp hji hi]
    omega

end TreeEndpointFormula

/-! ### 2. Exact $\mathcal{E}$-Spectrum of $T_{n,3}^{a,b}$ (`treeT3 a b`) -/

section TreeT3EccSpectrum

/-- Inter-block matrix of $\mathcal{E}(T_{n,3}^{a,b})$ with respect to `treeT3Part a b`. -/
@[nolint defsWithUnderscore]
def treeT3EccInterBlock : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 2, 3;
     0, 0, 0, 2;
     2, 0, 0, 0;
     3, 2, 0, 0]

private def endStarThreeProjHom (a b : ℕ) :
    endStarTree 3 a b →g pathGraph 4 where
  toFun
    | .spine i => i
    | .leftLeaf _ => ⟨0, by decide⟩
    | .rightLeaf _ => ⟨3, by decide⟩
  map_rel' {u v} h := by
    cases u <;> cases v <;>
      simp only [endStarTree_adj_spine_spine, endStarTree_adj_leftLeaf_spine,
        endStarTree_adj_spine_leftLeaf, endStarTree_adj_rightLeaf_spine,
        endStarTree_adj_spine_rightLeaf, not_endStarTree_adj_leftLeaf_leftLeaf,
        not_endStarTree_adj_leftLeaf_rightLeaf, not_endStarTree_adj_rightLeaf_leftLeaf,
        not_endStarTree_adj_rightLeaf_rightLeaf, pathGraph_adj, Fin.ext_iff] at h ⊢
    all_goals omega

private def endStarThreeSpineHom (a b : ℕ) : pathGraph 4 →g endStarTree 3 a b where
  toFun i := .spine i
  map_rel' h := h

private lemma treeT3Part_leftLeaf (a b : ℕ) (j : Fin a) :
    treeT3Part a b (.leftLeaf j) = 0 := rfl

private lemma treeT3Part_rightLeaf (a b : ℕ) (k : Fin b) :
    treeT3Part a b (.rightLeaf k) = 3 := rfl

private lemma treeT3Part_spine_zero (a b : ℕ) :
    treeT3Part a b (.spine 0) = 0 := rfl

private lemma treeT3Part_spine_one (a b : ℕ) :
    treeT3Part a b (.spine 1) = 1 := rfl

private lemma treeT3Part_spine_two (a b : ℕ) :
    treeT3Part a b (.spine 2) = 2 := rfl

private lemma treeT3Part_spine_three (a b : ℕ) :
    treeT3Part a b (.spine 3) = 3 := rfl

private lemma treeT3Part_spine_apply (a b : ℕ) (i : Fin 4) :
    treeT3Part a b (.spine i) = i := by
  fin_cases i <;> rfl

private lemma endStarTree_three_dist_eq (a b : ℕ) (u v : EndStarVertex 3 a b) :
    (endStarTree 3 a b).dist u v =
      if u = v then 0
      else
        let p := treeT3Part a b u
        let q := treeT3Part a b v
        if (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0) then 3
        else if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨
            (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨
            (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 3) then 2
        else 1 := by
  have hconn := connected_endStarTree 3 a b
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    have hsp : ∀ i₁ i₂ : Fin 4,
        (endStarTree 3 a b).dist (.spine i₁) (.spine i₂) = ((i₁ : ℤ) - (i₂ : ℤ)).natAbs := by
      intro i₁ i₂
      have hd := (endStarThreeProjHom a b).dist_le (hconn (.spine i₁) (.spine i₂))
      have hd2 := (endStarThreeSpineHom a b).dist_le (connected_pathGraph_add_one 3 i₁ i₂)
      change (pathGraph 4).dist i₁ i₂ ≤ (endStarTree 3 a b).dist (.spine i₁) (.spine i₂) at hd
      change (endStarTree 3 a b).dist (.spine i₁) (.spine i₂) ≤ (pathGraph 4).dist i₁ i₂ at hd2
      rw [le_antisymm hd2 hd, dist_pathGraph]
    have hL_dist : ∀ {c d : ℕ} (j : Fin c) (w : EndStarVertex 3 c d), w ≠ .leftLeaf j →
        (endStarTree 3 c d).dist (.leftLeaf j) w = 1 + (endStarTree 3 c d).dist (.spine 1) w := by
      intro c d j w hw
      have hLs1 : (endStarTree 3 c d).Adj (.leftLeaf j) (.spine 1) := by simp
      have hbr : (endStarTree 3 c d).IsBridge s(.spine 1, .leftLeaf j) :=
        (isTree_endStarTree 3 c d).isBridge_of_adj hLs1.symm
      have hw' : w ∈ (endStarTree 3 c d).bridgeReachSet (.spine 1) (.leftLeaf j) := by
        by_contra hnot
        have hpre := (isTree_endStarTree 3 c d).connected.preconnected
        have hswap := (hpre.mem_bridgeReachSet_swap_iff_notMem hbr w).mpr hnot
        obtain ⟨q⟩ := mem_bridgeReachSet.mp hswap
        cases q with
        | nil => exact hw rfl
        | @cons _ z _ hadj _ =>
          rw [deleteEdges_adj] at hadj
          cases z with
          | spine i => fin_cases i <;> simp_all
          | leftLeaf _ => simp at hadj
          | rightLeaf _ => simp at hadj
      have hbr' := (isTree_endStarTree 3 c d).isBridge_of_adj hLs1
      have heq := hbr'.dist_eq_add_one_add_of_adj hLs1
        ((endStarTree 3 c d).self_mem_bridgeReachSet _ _) hw'
      rw [SimpleGraph.dist_self, zero_add] at heq
      exact heq
    have hR_dist : ∀ (k : Fin b) (w : EndStarVertex 3 a b), w ≠ .rightLeaf k →
        (endStarTree 3 a b).dist (.rightLeaf k) w = 1 + (endStarTree 3 a b).dist (.spine 2) w := by
      intro k w hw
      let φ := endStarTreeSymmIso (by decide : 2 ≤ 3) a b
      rw [← φ.dist_eq, show φ (.rightLeaf k) = .leftLeaf k from rfl]
      rw [hL_dist k (φ w) fun h ↦ hw (φ.injective (h.trans rfl))]
      rw [show (EndStarVertex.spine 1 : EndStarVertex 3 b a) = φ (.spine 2) from
        congrArg EndStarVertex.spine (Fin.ext (by simp [Fin.rev])), φ.dist_eq]
    cases u with
    | spine i₁ =>
      cases v with
      | spine i₂ =>
        rw [hsp, treeT3Part_spine_apply, treeT3Part_spine_apply]
        fin_cases i₁ <;> fin_cases i₂ <;> simp at huv ⊢
      | leftLeaf j₂ =>
        rw [(endStarTree 3 a b).dist_comm, hL_dist j₂ _ (by simp), hsp,
          treeT3Part_spine_apply, treeT3Part_leftLeaf]
        fin_cases i₁ <;> simp
      | rightLeaf k₂ =>
        rw [(endStarTree 3 a b).dist_comm, hR_dist k₂ _ (by simp), hsp,
          treeT3Part_spine_apply, treeT3Part_rightLeaf]
        fin_cases i₁ <;> simp
    | leftLeaf j₁ =>
      cases v with
      | spine i₂ =>
        rw [hL_dist j₁ _ (by simp), hsp, treeT3Part_leftLeaf, treeT3Part_spine_apply]
        fin_cases i₂ <;> simp
      | leftLeaf j₂ =>
        rw [hL_dist j₁ _ (fun h ↦ huv (by simp [EndStarVertex.leftLeaf.inj h])),
          (endStarTree 3 a b).dist_comm, hL_dist j₂ _ (by simp), SimpleGraph.dist_self,
          treeT3Part_leftLeaf, treeT3Part_leftLeaf]
        simp
      | rightLeaf k₂ =>
        rw [hL_dist j₁ _ (by simp), (endStarTree 3 a b).dist_comm, hR_dist k₂ _ (by simp), hsp,
          treeT3Part_leftLeaf, treeT3Part_rightLeaf]
        simp
    | rightLeaf k₁ =>
      cases v with
      | spine i₂ =>
        rw [hR_dist k₁ _ (by simp), hsp, treeT3Part_rightLeaf, treeT3Part_spine_apply]
        fin_cases i₂ <;> simp
      | leftLeaf j₂ =>
        rw [hR_dist k₁ _ (by simp), (endStarTree 3 a b).dist_comm, hL_dist j₂ _ (by simp), hsp,
          treeT3Part_rightLeaf, treeT3Part_leftLeaf]
        simp
      | rightLeaf k₂ =>
        rw [hR_dist k₁ _ (fun h ↦ huv (by simp [EndStarVertex.rightLeaf.inj h])),
          (endStarTree 3 a b).dist_comm, hR_dist k₂ _ (by simp), SimpleGraph.dist_self,
          treeT3Part_rightLeaf, treeT3Part_rightLeaf]
        simp

private lemma endStarTree_three_eccent_eq (a b : ℕ) (u : EndStarVertex 3 a b) :
    (endStarTree 3 a b).eccent u =
      if treeT3Part a b u = 0 ∨ treeT3Part a b u = 3 then 3 else 2 := by
  have hconn := connected_endStarTree 3 a b
  have hd_le : ∀ w : EndStarVertex 3 a b, (endStarTree 3 a b).dist u w ≤
      if treeT3Part a b u = 0 ∨ treeT3Part a b u = 3 then 3 else 2 := by
    intro w
    rw [endStarTree_three_dist_eq]
    by_cases huw : u = w
    · subst huw; simp only [↓reduceIte]; split_ifs <;> omega
    · simp only [huw, ↓reduceIte]
      have hpu : ∀ p q : Fin 4,
          (if (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0) then 3
          else if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨
              (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨
              (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 3) then 2
          else 1) ≤ (if p = 0 ∨ p = 3 then 3 else 2) := by
        decide
      exact hpu (treeT3Part a b u) (treeT3Part a b w)
  refine le_antisymm ((eccent_le_iff _ _).mpr fun w ↦ ?_) ?_
  · rw [← (hconn u w).coe_dist_eq_edist]
    have hle := hd_le w
    split_ifs at hle ⊢ <;> exact_mod_cast hle
  · split_ifs with h
    · rcases h with h0 | h3
      · calc (3 : ℕ∞) = ((endStarTree 3 a b).dist u (.spine 3) : ℕ∞) := by
              rw [endStarTree_three_dist_eq]
              have hne : u ≠ .spine 3 := fun heq ↦ by
                subst heq; rw [treeT3Part_spine_three] at h0; exact absurd h0 (by decide)
              rw [treeT3Part_spine_three]
              simp [hne, h0]
          _ = (endStarTree 3 a b).edist u (.spine 3) := (hconn _ _).coe_dist_eq_edist
          _ ≤ (endStarTree 3 a b).eccent u := edist_le_eccent
      · calc (3 : ℕ∞) = ((endStarTree 3 a b).dist u (.spine 0) : ℕ∞) := by
              rw [endStarTree_three_dist_eq]
              have hne : u ≠ .spine 0 := fun heq ↦ by
                subst heq; rw [treeT3Part_spine_zero] at h3; exact absurd h3 (by decide)
              rw [treeT3Part_spine_zero]
              simp [hne, h3]
          _ = (endStarTree 3 a b).edist u (.spine 0) := (hconn _ _).coe_dist_eq_edist
          _ ≤ (endStarTree 3 a b).eccent u := edist_le_eccent
    · have h12 : treeT3Part a b u = 1 ∨ treeT3Part a b u = 2 := by
        have := (treeT3Part a b u).2; omega
      rcases h12 with h1 | h2
      · calc (2 : ℕ∞) = ((endStarTree 3 a b).dist u (.spine 3) : ℕ∞) := by
              rw [endStarTree_three_dist_eq]
              have hne : u ≠ .spine 3 := fun heq ↦ by
                subst heq; rw [treeT3Part_spine_three] at h1; exact absurd h1 (by decide)
              rw [treeT3Part_spine_three]
              simp [hne, h1]
          _ = (endStarTree 3 a b).edist u (.spine 3) := (hconn _ _).coe_dist_eq_edist
          _ ≤ (endStarTree 3 a b).eccent u := edist_le_eccent
      · calc (2 : ℕ∞) = ((endStarTree 3 a b).dist u (.spine 0) : ℕ∞) := by
              rw [endStarTree_three_dist_eq]
              have hne : u ≠ .spine 0 := fun heq ↦ by
                subst heq; rw [treeT3Part_spine_zero] at h2; exact absurd h2 (by decide)
              rw [treeT3Part_spine_zero]
              simp [hne, h2]
          _ = (endStarTree 3 a b).edist u (.spine 0) := (hconn _ _).coe_dist_eq_edist
          _ ≤ (endStarTree 3 a b).eccent u := edist_le_eccent

/-- **Exact block formula for $\mathcal{E}(T_{n,3}^{a,b})$**: for all `u, v : EndStarVertex 3 a b`,
`eccMatrix (treeT3 a b) u v = treeT3EccInterBlock (treeT3Part a b u) (treeT3Part a b v)`. -/
theorem eccMatrix_treeT3_apply (a b : ℕ) (u v : EndStarVertex 3 a b) :
    eccMatrix (treeT3 a b) u v =
      treeT3EccInterBlock (treeT3Part a b u) (treeT3Part a b v) := by
  have hconn := connected_endStarTree 3 a b
  rw [treeT3_def, eccMatrix_apply_of_connected hconn, ← (hconn u v).coe_dist_eq_edist,
    endStarTree_three_eccent_eq, endStarTree_three_eccent_eq, endStarTree_three_dist_eq]
  by_cases huv : u = v
  · subst huv
    have hdiag : ∀ p : Fin 4,
        (if (0 : ℕ∞) = min (if p = 0 ∨ p = 3 then 3 else 2) (if p = 0 ∨ p = 3 then 3 else 2) then
          ((0 : ℕ) : ℝ) else 0) = treeT3EccInterBlock p p := by
      intro p
      fin_cases p <;> simp [treeT3EccInterBlock]
    simpa using hdiag (treeT3Part a b u)
  · simp only [huv, ↓reduceIte]
    have hpair : ∀ p q : Fin 4,
        (if ((if (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0) then 3
              else if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨
                  (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 3) then 2
              else 1 : ℕ) : ℕ∞) =
            min (if p = 0 ∨ p = 3 then 3 else 2) (if q = 0 ∨ q = 3 then 3 else 2) then
          ((if (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0) then 3
            else if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨
                (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 3) then 2
            else 1 : ℕ) : ℝ)
        else 0) = treeT3EccInterBlock p q := by
      intro p q
      fin_cases p <;> fin_cases q <;> norm_num [treeT3EccInterBlock]
    exact hpair (treeT3Part a b u) (treeT3Part a b v)

/-- Explicit casewise formula for `eccMatrix (treeT3 a b) u v`. -/
theorem eccMatrix_treeT3_eq_ite (a b : ℕ) (u v : EndStarVertex 3 a b) :
    eccMatrix (treeT3 a b) u v =
      let p := treeT3Part a b u
      let q := treeT3Part a b v
      if (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0) then 3
      else if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then 2
      else 0 := by
  rw [eccMatrix_treeT3_apply]
  have hfin : ∀ p q : Fin 4,
      treeT3EccInterBlock p q =
        if (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0) then 3
        else if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) then 2
        else 0 := by
    intro p q
    fin_cases p <;> fin_cases q <;> simp [treeT3EccInterBlock]
  exact hfin (treeT3Part a b u) (treeT3Part a b v)

/-- Largest positive $\mathcal{E}$-eigenvalue of `treeT3 a b`. -/
@[nolint defsWithUnderscore]
noncomputable def treeT3EccPosRoot1 (a b : ℕ) : ℝ :=
  Real.sqrt
    (((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) +
        Real.sqrt
          ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 -
            64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2)

/-- Definitional unfolding of `treeT3EccPosRoot1`. -/
theorem treeT3EccPosRoot1_def (a b : ℕ) :
    treeT3EccPosRoot1 a b =
      Real.sqrt
        (((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) +
            Real.sqrt
              ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 -
                64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2) := by
  rfl

/-- Second largest positive $\mathcal{E}$-eigenvalue of `treeT3 a b`. -/
@[nolint defsWithUnderscore]
noncomputable def treeT3EccPosRoot2 (a b : ℕ) : ℝ :=
  Real.sqrt
    (((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) -
        Real.sqrt
          ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 -
            64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2)

/-- Definitional unfolding of `treeT3EccPosRoot2`. -/
theorem treeT3EccPosRoot2_def (a b : ℕ) :
    treeT3EccPosRoot2 a b =
      Real.sqrt
        (((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) -
            Real.sqrt
              ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 -
                64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2) := by
  rfl

private lemma treeT3Ecc_disc_pos (a b : ℕ) :
    0 < (9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 -
      64 * (a + 1 : ℝ) * (b + 1 : ℝ) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hp : (1 : ℝ) ≤ (a + 1 : ℝ) * (b + 1 : ℝ) := by nlinarith
  have hs : (2 : ℝ) ≤ (a + b + 2 : ℝ) := by linarith
  nlinarith

private lemma treeT3Ecc_sqrt_disc_lt (a b : ℕ) :
    Real.sqrt
        ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 -
          64 * (a + 1 : ℝ) * (b + 1 : ℝ)) <
      9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine (Real.sqrt_lt' (by nlinarith)).mpr ?_
  nlinarith

/-- Strict positivity `0 < treeT3EccPosRoot2 a b` for all `a, b : ℕ`. -/
theorem treeT3EccPosRoot2_pos (a b : ℕ) : 0 < treeT3EccPosRoot2 a b := by
  rw [treeT3EccPosRoot2_def]
  exact Real.sqrt_pos.mpr (by linarith [treeT3Ecc_sqrt_disc_lt a b])

/-- Strict separation `treeT3EccPosRoot2 a b < treeT3EccPosRoot1 a b` for all `a, b : ℕ`. -/
theorem treeT3EccPosRoot2_lt_treeT3EccPosRoot1 (a b : ℕ) :
    treeT3EccPosRoot2 a b < treeT3EccPosRoot1 a b := by
  rw [treeT3EccPosRoot2_def, treeT3EccPosRoot1_def]
  have hsqrt_pos := Real.sqrt_pos.mpr (treeT3Ecc_disc_pos a b)
  exact Real.sqrt_lt_sqrt (by linarith [treeT3Ecc_sqrt_disc_lt a b]) (by linarith)

/-- Strict positivity `0 < treeT3EccPosRoot1 a b` for all `a, b : ℕ`. -/
theorem treeT3EccPosRoot1_pos (a b : ℕ) : 0 < treeT3EccPosRoot1 a b :=
  (treeT3EccPosRoot2_pos a b).trans (treeT3EccPosRoot2_lt_treeT3EccPosRoot1 a b)

private lemma sq_treeT3EccPosRoot1_add_sq_treeT3EccPosRoot2 (a b : ℕ) :
    treeT3EccPosRoot1 a b ^ 2 + treeT3EccPosRoot2 a b ^ 2 =
      9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ) := by
  have hlt := treeT3Ecc_sqrt_disc_lt a b
  have hpos := Real.sqrt_nonneg
    ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [treeT3EccPosRoot1_def, treeT3EccPosRoot2_def, Real.sq_sqrt (by nlinarith),
    Real.sq_sqrt (by linarith)]
  ring

private lemma sq_treeT3EccPosRoot1_mul_sq_treeT3EccPosRoot2 (a b : ℕ) :
    treeT3EccPosRoot1 a b ^ 2 * treeT3EccPosRoot2 a b ^ 2 =
      16 * (a + 1 : ℝ) * (b + 1 : ℝ) := by
  have hdisc := (treeT3Ecc_disc_pos a b).le
  have hlt := treeT3Ecc_sqrt_disc_lt a b
  have hpos := Real.sqrt_nonneg
    ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [treeT3EccPosRoot1_def, treeT3EccPosRoot2_def, Real.sq_sqrt (by nlinarith),
    Real.sq_sqrt (by linarith)]
  set D := Real.sqrt
    ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))
  have hdiff :
      ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ) + D) / 2) *
          ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ) - D) / 2) =
        ((9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) ^ 2 - D ^ 2) / 4 := by
    ring
  rw [hdiff, Real.sq_sqrt hdisc]
  ring

private lemma treeT3EccPosRoot1_mul_treeT3EccPosRoot2 (a b : ℕ) :
    treeT3EccPosRoot1 a b * treeT3EccPosRoot2 a b = 4 * Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ)) := by
  have hprod_nn : 0 ≤ treeT3EccPosRoot1 a b * treeT3EccPosRoot2 a b :=
    mul_nonneg (treeT3EccPosRoot1_pos a b).le (treeT3EccPosRoot2_pos a b).le
  have hrhs_nn : 0 ≤ 4 * Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ)) := by positivity
  rw [← Real.sqrt_sq hprod_nn, ← Real.sqrt_sq hrhs_nn]
  congr 1
  rw [mul_pow, sq_treeT3EccPosRoot1_mul_sq_treeT3EccPosRoot2, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private def treeT3EccBlockSizes (a b : ℕ) : Fin 4 → ℕ := ![a + 1, 1, 1, b + 1]

private def treeT3EccSigmaEquiv (a b : ℕ) :
    (Σ i : Fin 4, Fin (treeT3EccBlockSizes a b i)) ≃ EndStarVertex 3 a b where
  toFun
    | ⟨⟨0, _⟩, k⟩ => if hk : k.1 < a then .leftLeaf ⟨k.1, hk⟩ else .spine 0
    | ⟨⟨1, _⟩, _⟩ => .spine 1
    | ⟨⟨2, _⟩, _⟩ => .spine 2
    | ⟨⟨3, _⟩, k⟩ => if hk : k.1 < b then .rightLeaf ⟨k.1, hk⟩ else .spine 3
  invFun
    | .leftLeaf j => ⟨0, ⟨j.1, by dsimp [treeT3EccBlockSizes]; omega⟩⟩
    | .spine ⟨0, _⟩ => ⟨0, ⟨a, by dsimp [treeT3EccBlockSizes]; omega⟩⟩
    | .spine ⟨1, _⟩ => ⟨1, ⟨0, by dsimp [treeT3EccBlockSizes]; omega⟩⟩
    | .spine ⟨2, _⟩ => ⟨2, ⟨0, by dsimp [treeT3EccBlockSizes]; omega⟩⟩
    | .spine ⟨3, _⟩ => ⟨3, ⟨b, by dsimp [treeT3EccBlockSizes]; omega⟩⟩
    | .rightLeaf k => ⟨3, ⟨k.1, by dsimp [treeT3EccBlockSizes]; omega⟩⟩
  left_inv
    | ⟨⟨0, _⟩, k⟩ => by
      by_cases hk : k.1 < a
      · simp [hk]
      · have hka : k.1 = a := by have := k.2; dsimp [treeT3EccBlockSizes] at this; omega
        simp only [hk, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hka.symm))
    | ⟨⟨1, _⟩, k⟩ => by
      have hk0 : k.1 = 0 := by have := k.2; dsimp [treeT3EccBlockSizes] at this; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk0.symm))
    | ⟨⟨2, _⟩, k⟩ => by
      have hk0 : k.1 = 0 := by have := k.2; dsimp [treeT3EccBlockSizes] at this; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk0.symm))
    | ⟨⟨3, _⟩, k⟩ => by
      by_cases hk : k.1 < b
      · simp [hk]
      · have hkb : k.1 = b := by have := k.2; dsimp [treeT3EccBlockSizes] at this; omega
        simp only [hk, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hkb.symm))
  right_inv
    | .leftLeaf j => by simp [j.2]
    | .spine ⟨0, _⟩ => by simp
    | .spine ⟨1, _⟩ => rfl
    | .spine ⟨2, _⟩ => rfl
    | .spine ⟨3, _⟩ => by simp
    | .rightLeaf k => by simp [k.2]

private lemma treeT3Part_treeT3EccSigmaEquiv (a b : ℕ)
    (s : Σ i : Fin 4, Fin (treeT3EccBlockSizes a b i)) :
    treeT3Part a b (treeT3EccSigmaEquiv a b s) = s.1 := by
  rcases s with ⟨i, k⟩
  fin_cases i
  · dsimp [treeT3EccSigmaEquiv]; split_ifs <;> rfl
  · rfl
  · rfl
  · dsimp [treeT3EccSigmaEquiv]; split_ifs <;> rfl

private lemma reindex_shiftedBlock_treeT3Ecc (a b : ℕ) :
    Matrix.reindex (treeT3EccSigmaEquiv a b) (treeT3EccSigmaEquiv a b)
        (Matrix.shiftedBlockEquitableMatrix (treeT3EccBlockSizes a b) 0 0 treeT3EccInterBlock) =
      eccMatrix (treeT3 a b) := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply,
    eccMatrix_treeT3_apply]
  have hu : ((treeT3EccSigmaEquiv a b).symm u).1 = treeT3Part a b u := by
    conv_rhs => rw [← (treeT3EccSigmaEquiv a b).apply_symm_apply u, treeT3Part_treeT3EccSigmaEquiv]
  have hv : ((treeT3EccSigmaEquiv a b).symm v).1 = treeT3Part a b v := by
    conv_rhs => rw [← (treeT3EccSigmaEquiv a b).apply_symm_apply v, treeT3Part_treeT3EccSigmaEquiv]
  rw [hu, hv]
  have hdiag : ∀ i : Fin 4, treeT3EccInterBlock i i = 0 := fun i ↦ by
    fin_cases i <;> simp [treeT3EccInterBlock]
  by_cases huv : (treeT3EccSigmaEquiv a b).symm u = (treeT3EccSigmaEquiv a b).symm v
  · have huv' : u = v := (treeT3EccSigmaEquiv a b).symm.injective huv
    subst huv'
    simp [hdiag]
  · by_cases hpart : treeT3Part a b u = treeT3Part a b v
    · simp [huv, hpart, hdiag]
    · simp [huv, hpart]

/-- The $4 \times 4$ equitable quotient matrix of $\mathcal{E}(T_{n,3}^{a,b})$ associated with
`treeT3Part a b`. -/
@[nolint defsWithUnderscore]
def treeT3EccQuotientMatrix (a b : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 2, 3 * (b + 1 : ℝ);
     0, 0, 0, 2 * (b + 1 : ℝ);
     2 * (a + 1 : ℝ), 0, 0, 0;
     3 * (a + 1 : ℝ), 2, 0, 0]

private lemma shiftedBlockEquitableQuotient_treeT3Ecc_eq (a b : ℕ) :
    Matrix.shiftedBlockEquitableQuotient (treeT3EccBlockSizes a b) 0 0 treeT3EccInterBlock =
      treeT3EccQuotientMatrix a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.shiftedBlockEquitableQuotient_apply, treeT3EccBlockSizes, treeT3EccInterBlock,
      treeT3EccQuotientMatrix] <;> ring

/-- `treeT3Part a b` is an equitable matrix partition of `eccMatrix (treeT3 a b)` with quotient
matrix `treeT3EccQuotientMatrix a b`. -/
theorem isEquitableMatrixPartition_treeT3EccPart (a b : ℕ) :
    IsEquitableMatrixPartition (treeT3Part a b) (eccMatrix (treeT3 a b)) ∧
      quotientMatrix (treeT3Part a b) (eccMatrix (treeT3 a b)) =
        treeT3EccQuotientMatrix a b := by
  have hsurj : Function.Surjective (treeT3Part a b) := by
    intro i
    fin_cases i
    · exact ⟨.spine 0, rfl⟩
    · exact ⟨.spine 1, rfl⟩
    · exact ⟨.spine 2, rfl⟩
    · exact ⟨.spine 3, rfl⟩
  refine isEquitableMatrixPartition_of_rowSum hsurj ?_
  intro u j
  have heq := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix
    (treeT3EccBlockSizes a b) 0 0 treeT3EccInterBlock ((treeT3EccSigmaEquiv a b).symm u) j
  rw [shiftedBlockEquitableQuotient_treeT3Ecc_eq] at heq
  have hu : ((treeT3EccSigmaEquiv a b).symm u).1 = treeT3Part a b u := by
    conv_rhs => rw [← (treeT3EccSigmaEquiv a b).apply_symm_apply u, treeT3Part_treeT3EccSigmaEquiv]
  rw [← hu, ← heq, ← reindex_shiftedBlock_treeT3Ecc a b]
  refine Finset.sum_equiv (treeT3EccSigmaEquiv a b).symm ?_ ?_
  · intro v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_lhs => rw [← (treeT3EccSigmaEquiv a b).apply_symm_apply v, treeT3Part_treeT3EccSigmaEquiv]
  · intro v _
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma charpoly_treeT3EccQuotientMatrix (a b : ℕ) :
    (treeT3EccQuotientMatrix a b).charpoly =
      (X - C (treeT3EccPosRoot1 a b)) * (X + C (treeT3EccPosRoot1 a b)) *
        (X - C (treeT3EccPosRoot2 a b)) * (X + C (treeT3EccPosRoot2 a b)) := by
  have hdet :
      (treeT3EccQuotientMatrix a b).charpoly =
        X ^ 4 - C (9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ)) * X ^ 2 +
          C (16 * (a + 1 : ℝ) * (b + 1 : ℝ)) := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
      Fin.val_two, Fin.succAbove_zero]
    have h00 : (treeT3EccQuotientMatrix a b).charmatrix 0 0 = X := by
      simp [Matrix.charmatrix_apply_eq, treeT3EccQuotientMatrix]
    have h01 : (treeT3EccQuotientMatrix a b).charmatrix 0 1 = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [treeT3EccQuotientMatrix]
    have h02 : (treeT3EccQuotientMatrix a b).charmatrix 0 2 = -C 2 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [treeT3EccQuotientMatrix]
    have h03 : (treeT3EccQuotientMatrix a b).charmatrix 0 3 = -C (3 * (b + 1 : ℝ)) := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [treeT3EccQuotientMatrix]
    rw [h00, h01, h02, h03]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.isValue,
      Fin.castSucc_lt_iff_succ_le]
    norm_num [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, treeT3EccQuotientMatrix]
    simp only [Polynomial.C_ofNat]
    ring
  have hrhs :
      (X - C (treeT3EccPosRoot1 a b)) * (X + C (treeT3EccPosRoot1 a b)) *
          (X - C (treeT3EccPosRoot2 a b)) * (X + C (treeT3EccPosRoot2 a b)) =
        X ^ 4 - C (treeT3EccPosRoot1 a b ^ 2 + treeT3EccPosRoot2 a b ^ 2) * X ^ 2 +
          C (treeT3EccPosRoot1 a b ^ 2 * treeT3EccPosRoot2 a b ^ 2) := by
    simp only [map_add, map_mul, map_pow]
    ring
  rw [hdet, hrhs, sq_treeT3EccPosRoot1_add_sq_treeT3EccPosRoot2,
    sq_treeT3EccPosRoot1_mul_sq_treeT3EccPosRoot2]

/-- **Characteristic polynomial of $\mathcal{E}(T_{n,3}^{a,b})$**:
`(eccMatrix (treeT3 a b)).charpoly = X ^ (a + b) * (X - C r₁) * (X + C r₁) *
  (X - C r₂) * (X + C r₂)`. -/
theorem charpoly_eccMatrix_treeT3 (a b : ℕ) :
    (eccMatrix (treeT3 a b)).charpoly =
      X ^ (a + b) * (X - C (treeT3EccPosRoot1 a b)) * (X + C (treeT3EccPosRoot1 a b)) *
        (X - C (treeT3EccPosRoot2 a b)) * (X + C (treeT3EccPosRoot2 a b)) := by
  have hp : ∀ i : Fin 4, 1 ≤ treeT3EccBlockSizes a b i := fun i ↦ by
    fin_cases i <;> simp [treeT3EccBlockSizes]
  rw [← reindex_shiftedBlock_treeT3Ecc a b, Matrix.charpoly_reindex,
    Matrix.charpoly_shiftedBlockEquitableMatrix (treeT3EccBlockSizes a b) hp 0 0
      treeT3EccInterBlock,
    shiftedBlockEquitableQuotient_treeT3Ecc_eq, charpoly_treeT3EccQuotientMatrix,
    Fin.prod_univ_four]
  have hs0 : treeT3EccBlockSizes a b 0 = a + 1 := rfl
  have hs1 : treeT3EccBlockSizes a b 1 = 1 := rfl
  have hs2 : treeT3EccBlockSizes a b 2 = 1 := rfl
  have hs3 : treeT3EccBlockSizes a b 3 = b + 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  simp only [Pi.zero_apply, sub_zero, Polynomial.C_0, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    mul_one, pow_add]
  ring

/-- **$\mathcal{E}$-spectrum of $T_{n,3}^{a,b}$**: `eccSpectrumMultiset (treeT3 a b)` consists of
`±treeT3EccPosRoot1 a b` and `±treeT3EccPosRoot2 a b` each with multiplicity `1`, and `0` with
multiplicity `a + b`. -/
theorem eccSpectrumMultiset_treeT3 (a b : ℕ) :
    eccSpectrumMultiset (treeT3 a b) =
      {treeT3EccPosRoot1 a b, -treeT3EccPosRoot1 a b,
        treeT3EccPosRoot2 a b, -treeT3EccPosRoot2 a b} + Multiset.replicate (a + b) 0 := by
  rw [eccSpectrumMultiset_def, charpoly_eccMatrix_treeT3]
  have h1 : (X - C (treeT3EccPosRoot1 a b) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (X + C (treeT3EccPosRoot1 a b) : ℝ[X]) ≠ 0 := by
    rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
  have h3 : (X - C (treeT3EccPosRoot2 a b) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h4 : (X + C (treeT3EccPosRoot2 a b) : ℝ[X]) ≠ 0 := by
    rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
  have hx : (X ^ (a + b) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx h1) h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hx h1) h2) h3),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hx h1) h2),
    Polynomial.roots_mul (mul_ne_zero hx h1)]
  have hplus1 : (X + C (treeT3EccPosRoot1 a b) : ℝ[X]).roots = {-treeT3EccPosRoot1 a b} := by
    rw [← sub_neg_eq_add, ← map_neg, Polynomial.roots_X_sub_C]
  have hplus2 : (X + C (treeT3EccPosRoot2 a b) : ℝ[X]).roots = {-treeT3EccPosRoot2 a b} := by
    rw [← sub_neg_eq_add, ← map_neg, Polynomial.roots_X_sub_C]
  rw [Polynomial.roots_pow, Polynomial.roots_X, Polynomial.roots_X_sub_C, hplus1,
    Polynomial.roots_X_sub_C, hplus2, Multiset.nsmul_singleton]
  abel

private noncomputable def treeT3EccSortedEigenvalue (a b : ℕ)
    (i : Fin (Fintype.card (EndStarVertex 3 a b))) : ℝ :=
  if i.1 = 0 then treeT3EccPosRoot1 a b
  else if i.1 = 1 then treeT3EccPosRoot2 a b
  else if i.1 + 2 < Fintype.card (EndStarVertex 3 a b) then 0
  else if i.1 + 1 < Fintype.card (EndStarVertex 3 a b) then -treeT3EccPosRoot2 a b
  else -treeT3EccPosRoot1 a b

private lemma treeT3EccSortedEigenvalue_antitone (a b : ℕ) :
    Antitone (treeT3EccSortedEigenvalue a b) := by
  intro i j hij
  have hcard : Fintype.card (EndStarVertex 3 a b) = 4 + a + b := by rw [card_endStarVertex]
  have hi := i.2; have hj := j.2
  have hr2 := treeT3EccPosRoot2_pos a b
  have hr12 := treeT3EccPosRoot2_lt_treeT3EccPosRoot1 a b
  have hij_val : i.1 ≤ j.1 := hij
  dsimp only [treeT3EccSortedEigenvalue]
  split_ifs <;> first | linarith | omega

private lemma multiset_map_treeT3EccSortedEigenvalue (a b : ℕ) :
    Finset.univ.val.map (treeT3EccSortedEigenvalue a b) =
      {treeT3EccPosRoot1 a b, -treeT3EccPosRoot1 a b,
        treeT3EccPosRoot2 a b, -treeT3EccPosRoot2 a b} + Multiset.replicate (a + b) 0 := by
  have hcard : Fintype.card (EndStarVertex 3 a b) = a + b + 4 := by
    rw [card_endStarVertex]; omega
  let f : Fin (a + b + 4) → ℝ := fun i ↦
    if i.1 = 0 then treeT3EccPosRoot1 a b
    else if i.1 = 1 then treeT3EccPosRoot2 a b
    else if i.1 + 2 < a + b + 4 then 0
    else if i.1 + 1 < a + b + 4 then -treeT3EccPosRoot2 a b
    else -treeT3EccPosRoot1 a b
  have hcast :
      Finset.univ.val.map (treeT3EccSortedEigenvalue a b) =
        (Finset.univ : Finset (Fin (a + b + 4))).val.map f := by
    rw [Fin.univ_val_map, Fin.univ_val_map]
    congr 1
    refine List.ext_getElem (by simp [hcard]) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_ofFn, treeT3EccSortedEigenvalue, f]
    simp_rw [hcard]
  rw [hcast]
  let i0 : Fin (a + b + 4) := ⟨0, by omega⟩
  let i1 : Fin (a + b + 4) := ⟨1, by omega⟩
  let il2 : Fin (a + b + 4) := ⟨a + b + 2, by omega⟩
  let il1 : Fin (a + b + 4) := ⟨a + b + 3, by omega⟩
  let mid : Finset (Fin (a + b + 4)) :=
    Finset.univ.filter fun i ↦ 2 ≤ i.1 ∧ i.1 < a + b + 2
  have huniv :
      (Finset.univ : Finset (Fin (a + b + 4))) =
        insert i0 (insert i1 (insert il2 (insert il1 mid))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, i0, i1, il2, il1, mid]
    have := i.2
    omega
  have hm0 : i0 ∉ insert i1 (insert il2 (insert il1 mid)) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      i0, i1, il2, il1, mid]; omega
  have hm1 : i1 ∉ insert il2 (insert il1 mid) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      i1, il2, il1, mid]; omega
  have hml2 : il2 ∉ insert il1 mid := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      il2, il1, mid]; omega
  have hml1 : il1 ∉ mid := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, il1, mid]; omega
  rw [huniv, Finset.insert_val_of_notMem hm0, Finset.insert_val_of_notMem hm1,
    Finset.insert_val_of_notMem hml2, Finset.insert_val_of_notMem hml1]
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons]
  have hf0 : f i0 = treeT3EccPosRoot1 a b := by simp [f, i0]
  have hf1 : f i1 = treeT3EccPosRoot2 a b := by simp [f, i1]
  have hfl2 : f il2 = -treeT3EccPosRoot2 a b := by simp [f, il2]
  have hfl1 : f il1 = -treeT3EccPosRoot1 a b := by simp [f, il1]
  have hmid_card : mid.card = a + b := by
    have heq : mid = Finset.image (fun k : Fin (a + b) ↦ (⟨k.1 + 2, by omega⟩ : Fin (a + b + 4)))
        Finset.univ := by
      ext i
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      refine ⟨fun ⟨h2, hlt⟩ ↦ ⟨⟨i.1 - 2, by omega⟩, by dsimp; omega⟩, ?_⟩
      rintro ⟨k, hk⟩; have := k.2; omega
    rw [heq, Finset.card_image_of_injective _
      (fun x y h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega)), Finset.card_fin]
  have hmid_map : mid.val.map f = Multiset.replicate (a + b) 0 := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, ← Finset.card_def, hmid_card], fun x hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    have himem : i ∈ mid := Finset.mem_def.mpr hi
    have hi' : 2 ≤ i.1 ∧ i.1 < a + b + 2 := (Finset.mem_filter.mp himem).2
    have h0 : i.1 ≠ 0 := by omega
    have h1 : i.1 ≠ 1 := by omega
    have h2 : i.1 + 2 < a + b + 4 := by omega
    dsimp only [f]
    simp only [h0, h1, h2, ↓reduceIte]
  rw [hf0, hf1, hfl2, hfl1, hmid_map]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

/-- Exact decreasingly sorted $\mathcal{E}$-eigenvalue tuple of `treeT3 a b`. -/
theorem eccEigenvalues_treeT3 (a b : ℕ) :
    eccEigenvalues (treeT3 a b) =
      fun i ↦
        if i.1 = 0 then treeT3EccPosRoot1 a b
        else if i.1 = 1 then treeT3EccPosRoot2 a b
        else if i.1 + 2 < Fintype.card (EndStarVertex 3 a b) then 0
        else if i.1 + 1 < Fintype.card (EndStarVertex 3 a b) then -treeT3EccPosRoot2 a b
        else -treeT3EccPosRoot1 a b := by
  change eccEigenvalues (treeT3 a b) = treeT3EccSortedEigenvalue a b
  refine eccEigenvalues_eq_of_antitone_of_roots_eq (treeT3EccSortedEigenvalue_antitone a b) ?_
  rw [← eccSpectrumMultiset_def, eccSpectrumMultiset_treeT3, multiset_map_treeT3EccSortedEigenvalue]

/-- Exact second largest $\mathcal{E}$-eigenvalue of `treeT3 a b`:
`eccSecondEigenvalue (treeT3 a b) = treeT3EccPosRoot2 a b`. -/
theorem eccSecondEigenvalue_treeT3 (a b : ℕ) :
    eccSecondEigenvalue (treeT3 a b) = treeT3EccPosRoot2 a b := by
  rw [eccSecondEigenvalue_def, eccEigenvalues_treeT3]
  simp

/-- Closed-form second largest $\mathcal{E}$-eigenvalue of $T_{n,3}^{0, n - 4}$ for `4 ≤ n`:
`eccSecondEigenvalue (treeT3 0 (n - 4)) = √((13n - 35 - √(169n^2 - 974n + 1417)) / 2)`. -/
theorem eccSecondEigenvalue_treeT3_zero {n : ℕ} (hn : 4 ≤ n) :
    eccSecondEigenvalue (treeT3 0 (n - 4)) =
      Real.sqrt
        ((13 * (n : ℝ) - 35 - Real.sqrt (169 * (n : ℝ) ^ 2 - 974 * (n : ℝ) + 1417)) / 2) := by
  rw [eccSecondEigenvalue_treeT3, treeT3EccPosRoot2_def]
  have hnb : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub hn
  simp only [Nat.cast_zero, zero_add, hnb]
  congr 1; congr 1
  · ring_nf

/-- Closed-form $\mathcal{E}$-energy of `treeT3 a b`:
`eccEnergy (treeT3 a b) = 2 * √(9(a + 1)(b + 1) + 4(a + b + 2) + 8√((a + 1)(b + 1)))`. -/
theorem eccEnergy_treeT3 (a b : ℕ) :
    eccEnergy (treeT3 a b) =
      2 * Real.sqrt
        (9 * (a + 1 : ℝ) * (b + 1 : ℝ) + 4 * (a + b + 2 : ℝ) +
          8 * Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ))) := by
  rw [eccEnergy_eq_sum_abs_eccSpectrumMultiset, eccSpectrumMultiset_treeT3]
  have hr1 := (treeT3EccPosRoot1_pos a b).le
  have hr2 := (treeT3EccPosRoot2_pos a b).le
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_replicate,
    abs_zero, Multiset.sum_replicate, smul_zero, add_zero, abs_neg, abs_of_nonneg hr1,
    abs_of_nonneg hr2]
  have hsum_eq :
      treeT3EccPosRoot1 a b +
          (treeT3EccPosRoot1 a b + (treeT3EccPosRoot2 a b + treeT3EccPosRoot2 a b)) =
        2 * (treeT3EccPosRoot1 a b + treeT3EccPosRoot2 a b) := by
    ring
  rw [hsum_eq]
  congr 1
  rw [← Real.sqrt_sq (add_nonneg hr1 hr2)]
  congr 1
  have hsq :
      (treeT3EccPosRoot1 a b + treeT3EccPosRoot2 a b) ^ 2 =
        (treeT3EccPosRoot1 a b ^ 2 + treeT3EccPosRoot2 a b ^ 2) +
          2 * (treeT3EccPosRoot1 a b * treeT3EccPosRoot2 a b) := by
    ring
  rw [hsq, sq_treeT3EccPosRoot1_add_sq_treeT3EccPosRoot2, treeT3EccPosRoot1_mul_treeT3EccPosRoot2]
  ring

/-- Closed-form $\mathcal{E}$-energy of $T_{n,3}^{0, n - 4}$ for `4 ≤ n`:
`eccEnergy (treeT3 0 (n - 4)) = 2 * √(13n - 35 + 8√(n - 3))`. -/
theorem eccEnergy_treeT3_zero {n : ℕ} (hn : 4 ≤ n) :
    eccEnergy (treeT3 0 (n - 4)) =
      2 * Real.sqrt (13 * (n : ℝ) - 35 + 8 * Real.sqrt ((n : ℝ) - 3)) := by
  rw [eccEnergy_treeT3]
  have hnb : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub hn
  simp only [Nat.cast_zero, zero_add, hnb]
  congr 1; congr 1
  · ring_nf

end TreeT3EccSpectrum

/-! ### 3. Exact $\mathcal{E}$-Spectrum and $\mathcal{E}$-Energy of Star Graphs $K_{1, k}$ -/

section StarEccSpectrum

private lemma dist_canonicalStarGraph (k : ℕ) (u v : Option (Fin k)) :
    (canonicalStarGraph k).dist u v =
      if u = v then 0
      else if u = none ∨ v = none then 1
      else 2 := by
  have hconn : (canonicalStarGraph k).Connected := by
    rw [canonicalStarGraph_def]
    exact connected_starGraph none
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    rcases u with _ | i <;> rcases v with _ | j
    · exact absurd rfl huv
    · simp [dist_eq_one_iff_adj, canonicalStarGraph_def, starGraph_adj]
    · simp [dist_eq_one_iff_adj, canonicalStarGraph_def, starGraph_adj]
    · have hne1 : (canonicalStarGraph k).dist (some i) (some j) ≠ 1 := by
        intro h1
        have hadj := dist_eq_one_iff_adj.mp h1
        simp [canonicalStarGraph_def, starGraph_adj] at hadj
      have hpos : 0 < (canonicalStarGraph k).dist (some i) (some j) :=
        hconn.pos_dist_of_ne huv
      have hc1 : (canonicalStarGraph k).Adj (some i) none := by
        simp [canonicalStarGraph_def, starGraph_adj]
      have hc2 : (canonicalStarGraph k).Adj none (some j) := by
        simp [canonicalStarGraph_def, starGraph_adj]
      have hle2 : (canonicalStarGraph k).dist (some i) (some j) ≤ 2 :=
        SimpleGraph.dist_le (Walk.cons hc1 (Walk.cons hc2 Walk.nil))
      have hnone : ¬ (some i = (none : Option (Fin k)) ∨ some j = (none : Option (Fin k))) := by
        simp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnone]
      omega

private lemma eccent_canonicalStarGraph {k : ℕ} (hk : 2 ≤ k) (u : Option (Fin k)) :
    (canonicalStarGraph k).eccent u = if u = none then 1 else 2 := by
  have hconn : (canonicalStarGraph k).Connected := by
    rw [canonicalStarGraph_def]; exact connected_starGraph none
  rcases u with _ | i
  · simp only [↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [eccent_le_iff]; intro v
      rw [← (hconn none v).coe_dist_eq_edist, dist_canonicalStarGraph]
      by_cases hv : none = v <;> simp [hv]
    · let v0 : Option (Fin k) := some ⟨0, by omega⟩
      calc (1 : ℕ∞) = ((canonicalStarGraph k).dist none v0 : ℕ∞) := by
            rw [dist_canonicalStarGraph]; simp [v0]
        _ = (canonicalStarGraph k).edist none v0 := (hconn _ _).coe_dist_eq_edist
        _ ≤ (canonicalStarGraph k).eccent none := edist_le_eccent
  · simp only [reduceCtorEq, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [eccent_le_iff]; intro v
      rw [← (hconn (some i) v).coe_dist_eq_edist, dist_canonicalStarGraph]
      split_ifs <;> norm_num
    · have hex : ∃ j : Fin k, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
      obtain ⟨j, hij⟩ := hex
      calc (2 : ℕ∞) = ((canonicalStarGraph k).dist (some i) (some j) : ℕ∞) := by
            rw [dist_canonicalStarGraph]; simp [hij.symm]
        _ = (canonicalStarGraph k).edist (some i) (some j) := (hconn _ _).coe_dist_eq_edist
        _ ≤ (canonicalStarGraph k).eccent (some i) := edist_le_eccent

/-- Exact entrywise formula for `eccMatrix (canonicalStarGraph k)` whenever `2 ≤ k`:
`0` on the diagonal, `1` between center and leaves, and `2` between distinct leaves. -/
theorem eccMatrix_canonicalStarGraph_apply {k : ℕ} (hk : 2 ≤ k) (u v : Option (Fin k)) :
    eccMatrix (canonicalStarGraph k) u v =
      if u = v then 0
      else if u = none ∨ v = none then 1
      else 2 := by
  have hconn : (canonicalStarGraph k).Connected := by
    rw [canonicalStarGraph_def]; exact connected_starGraph none
  rw [eccMatrix_apply_of_connected hconn, ← (hconn u v).coe_dist_eq_edist,
    eccent_canonicalStarGraph hk, eccent_canonicalStarGraph hk, dist_canonicalStarGraph]
  rcases u with _ | i <;> rcases v with _ | j
  · simp
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

private def starEccBlockSizes (k : ℕ) : Fin 2 → ℕ := ![1, k]

private def starEccSigmaEquiv (k : ℕ) :
    (Σ i : Fin 2, Fin (starEccBlockSizes k i)) ≃ Option (Fin k) where
  toFun
    | ⟨⟨0, _⟩, _⟩ => none
    | ⟨⟨1, _⟩, j⟩ => some j
  invFun
    | none => ⟨0, ⟨0, by simp [starEccBlockSizes]⟩⟩
    | some j => ⟨1, j⟩
  left_inv
    | ⟨⟨0, _⟩, a⟩ => by
      have ha : a.1 = 0 := by have := a.2; dsimp [starEccBlockSizes] at this; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext ha.symm))
    | ⟨⟨1, _⟩, _⟩ => rfl
  right_inv
    | none => rfl
    | some _ => rfl

private lemma reindex_shiftedBlock_starEcc {k : ℕ} (hk : 2 ≤ k) :
    Matrix.reindex (starEccSigmaEquiv k) (starEccSigmaEquiv k)
        (Matrix.shiftedBlockEquitableMatrix (starEccBlockSizes k) ![0, 0] ![0, 2]
          !![0, 1; 1, 0]) =
      eccMatrix (canonicalStarGraph k) := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply,
    eccMatrix_canonicalStarGraph_apply hk]
  rcases u with _ | i <;> rcases v with _ | j
  · simp [starEccSigmaEquiv]
  · simp [starEccSigmaEquiv, Sigma.ext_iff]
  · simp [starEccSigmaEquiv, Sigma.ext_iff]
  · by_cases hij : i = j
    · subst hij; simp [starEccSigmaEquiv]
    · simp only [starEccSigmaEquiv]
      have hne : (⟨1, i⟩ : Σ t : Fin 2, Fin (starEccBlockSizes k t)) ≠ ⟨1, j⟩ := fun h ↦
        hij (eq_of_heq (Sigma.ext_iff.mp h).2)
      simp [hne, hij]

/-- Characteristic polynomial of `eccMatrix (canonicalStarGraph k)` for `2 ≤ k`:
`(X + C 2) ^ (k - 1) * (X ^ 2 - C (2 * (k - 1)) * X - C k)`. -/
theorem charpoly_eccMatrix_canonicalStarGraph {k : ℕ} (hk : 2 ≤ k) :
    (eccMatrix (canonicalStarGraph k)).charpoly =
      (X + C 2) ^ (k - 1) * (X ^ 2 - C (2 * ((k : ℝ) - 1)) * X - C (k : ℝ)) := by
  have hp : ∀ i : Fin 2, 1 ≤ starEccBlockSizes k i := fun i ↦ by
    fin_cases i <;> simp [starEccBlockSizes]; omega
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, (k : ℝ); 1, 2 * ((k : ℝ) - 1)]
  have hQ : Matrix.shiftedBlockEquitableQuotient (starEccBlockSizes k) ![0, 0] ![0, 2]
      !![0, 1; 1, 0] = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.shiftedBlockEquitableQuotient_apply, starEccBlockSizes, Q, Nat.cast_sub
        (by omega : 1 ≤ k)]
    · ring
  have hQchar : Q.charpoly = X ^ 2 - C (2 * ((k : ℝ) - 1)) * X - C (k : ℝ) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Q, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [C_0, C_1, C_mul, C_sub, C_ofNat]
    ring
  rw [← reindex_shiftedBlock_starEcc hk, Matrix.charpoly_reindex,
    Matrix.charpoly_shiftedBlockEquitableMatrix (starEccBlockSizes k) hp ![0, 0] ![0, 2]
      !![0, 1; 1, 0],
    hQ, hQchar, Fin.prod_univ_two]
  have hs0 : starEccBlockSizes k 0 = 1 := rfl
  have hs1 : starEccBlockSizes k 1 = k := rfl
  rw [hs0, hs1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_self, pow_zero, one_mul,
    zero_sub, map_neg, map_ofNat, sub_neg_eq_add]
  ring

/-- **Exact $\mathcal{E}$-energy of the star graph `canonicalStarGraph k`** (`2 ≤ k`):
`eccEnergy (canonicalStarGraph k) = 2 * (k - 1) + 2 * √((k - 1)^2 + k)`. -/
theorem eccEnergy_canonicalStarGraph {k : ℕ} (hk : 2 ≤ k) :
    eccEnergy (canonicalStarGraph k) =
      2 * ((k : ℝ) - 1) + 2 * Real.sqrt (((k : ℝ) - 1) ^ 2 + (k : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let D : ℝ := Real.sqrt (((k : ℝ) - 1) ^ 2 + (k : ℝ))
  let r₁ : ℝ := (k : ℝ) - 1 + D
  let r₂ : ℝ := (k : ℝ) - 1 - D
  have hD_sq : D ^ 2 = ((k : ℝ) - 1) ^ 2 + (k : ℝ) := Real.sq_sqrt (by nlinarith)
  have hD_gt : (k : ℝ) - 1 < D := by
    have : ((k : ℝ) - 1) ^ 2 < ((k : ℝ) - 1) ^ 2 + (k : ℝ) := by linarith
    exact (Real.lt_sqrt (by linarith)).mpr this
  have hr₁_nonneg : 0 ≤ r₁ := by dsimp [r₁]; linarith
  have hr₂_nonpos : r₂ ≤ 0 := by dsimp [r₂]; linarith
  have hfac : X ^ 2 - C (2 * ((k : ℝ) - 1)) * X - C (k : ℝ) = (X - C r₁) * (X - C r₂) := by
    have hsum : r₁ + r₂ = 2 * ((k : ℝ) - 1) := by dsimp [r₁, r₂]; ring
    have hmul : r₁ * r₂ = -(k : ℝ) := by dsimp [r₁, r₂]; nlinarith [hD_sq]
    have hc1 : C (2 * ((k : ℝ) - 1)) = C r₁ + C r₂ := by rw [← C_add, hsum]
    have hc2 : C (k : ℝ) = -C (r₁ * r₂) := by rw [← C_neg, hmul, neg_neg]
    rw [hc1, hc2, C_mul]
    ring
  have hroots :
      (eccMatrix (canonicalStarGraph k)).charpoly.roots =
        {r₁, r₂} + Multiset.replicate (k - 1) (-2 : ℝ) := by
    rw [charpoly_eccMatrix_canonicalStarGraph hk, hfac]
    have hp1 : ((X + C 2 : ℝ[X]) ^ (k - 1)) ≠ 0 := by
      refine pow_ne_zero _ ?_
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
    have h1 : (X - C r₁ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : (X - C r₂ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero hp1 (mul_ne_zero h1 h2)),
      Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_pow,
      show (X + C 2 : ℝ[X]) = X - C (-2 : ℝ) by simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]
    abel
  rw [eccEnergy_eq_sum_abs_eccSpectrumMultiset, eccSpectrumMultiset_def, hroots]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, abs_of_nonneg hr₁_nonneg, abs_of_nonpos hr₂_nonpos]
  have habs2 : |(-2 : ℝ)| = 2 := by norm_num
  have hsub_nat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [habs2, hsub_nat]
  dsimp [r₁, r₂]
  ring

/-- Order-`n` form of `eccEnergy_canonicalStarGraph` for `3 ≤ n`:
`eccEnergy (canonicalStarGraph (n - 1)) = 2 * (n - 2) + 2 * √(n^2 - 3n + 3)`. -/
theorem eccEnergy_canonicalStarGraph_sub_one {n : ℕ} (hn : 3 ≤ n) :
    eccEnergy (canonicalStarGraph (n - 1)) =
      2 * ((n : ℝ) - 2) + 2 * Real.sqrt ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) := by
  rw [eccEnergy_canonicalStarGraph (by omega : 2 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
  congr 2
  · ring
  · congr 1; ring

end StarEccSpectrum

end Papers.arxiv_2301_01708
