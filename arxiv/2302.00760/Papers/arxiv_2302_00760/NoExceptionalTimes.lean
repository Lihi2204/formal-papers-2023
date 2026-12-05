module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.LazyWalk
public import Papers.arxiv_2302_00760.SRWCoupling

import PaperLib.Probability.TreeHeatKernel.Boundary
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.BorelCantelli

/-!
# No Exceptional Slow-Down Times on $\mathbb{T}_d$ ($d > 2$) for Automorphisms

Formalizes Section 1.3 and Section 5.2 (`\label{thm:lazy-bad22}` and
the proof of `thm:lazy-bad2`, lines 273–289, 742–763, 814–818) of Angel–Richey–Spinka–Yehudayoff
(`arXiv:2302.00760`): for every $d > 2$ and every sequence $(\pi_t)$ of graph automorphisms of
$\mathbb{T}_d$:

* `Papers.arxiv_2302_00760.thm_lazy_bad22`: coupling $(X_t, Y_t)$ with
  $|Y_t| \ge |X_t| - 2 \log t$ eventually almost surely.
* `Papers.arxiv_2302_00760.thm_lazy_bad2`: coupling $(X_t, Y_t)$ with
  $|Y_t| - |X_t| \ge \sqrt{t} / (\log t)^C$ eventually almost surely for some $C > 0$, and hence
  $|Y_t| - |X_t| \ge t^{1/2 - o(1)}$ as $t \to \infty$ almost surely.

## Source correspondence

* `permuted-RW-20.tex`:
  * `\label{thm:lazy-bad2}` (lines 278–288, proof lines 814–818): `thm_lazy_bad2`.
  * `\label{thm:lazy-bad22}` (lines 746–763): `thm_lazy_bad22`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section AutomorphismPrefixAndRadialLaw

private def stepAut {V : Type*} {T : SimpleGraph V} (π : ℕ → Equiv.Perm V)
    (hAut : ∀ t : ℕ, 1 ≤ t → ∀ u v : V, T.Adj (π t u) (π t v) ↔ T.Adj u v)
    (t : ℕ) (ht : 1 ≤ t) : T ≃g T where
  toEquiv := π t
  map_rel_iff' {u v} := hAut t ht u v

private def autPrefix {V : Type*} {T : SimpleGraph V} (π : ℕ → Equiv.Perm V)
    (hAut : ∀ t : ℕ, 1 ≤ t → ∀ u v : V, T.Adj (π t u) (π t v) ↔ T.Adj u v) :
    ℕ → (T ≃g T)
  | 0 => SimpleGraph.Iso.refl
  | t + 1 => (autPrefix π hAut t).trans (stepAut π hAut (t + 1) (Nat.le_add_left 1 t))

private lemma autPrefix_zero {V : Type*} {T : SimpleGraph V} (π : ℕ → Equiv.Perm V)
    (hAut : ∀ t : ℕ, 1 ≤ t → ∀ u v : V, T.Adj (π t u) (π t v) ↔ T.Adj u v) (v : V) :
    autPrefix π hAut 0 v = v := rfl

private lemma autPrefix_succ {V : Type*} {T : SimpleGraph V} (π : ℕ → Equiv.Perm V)
    (hAut : ∀ t : ℕ, 1 ≤ t → ∀ u v : V, T.Adj (π t u) (π t v) ↔ T.Adj u v) (t : ℕ) (v : V) :
    autPrefix π hAut (t + 1) v = π (t + 1) (autPrefix π hAut t v) := rfl

private lemma lazyStep_map_iso {V : Type*} [DecidableEq V] (T : SimpleGraph V) [T.LocallyFinite]
    (ψ : T ≃g T) (v : V) : (lazyStep T v).map ψ = lazyStep T (ψ v) := by
  classical
  have him : (closedNhd T v).image ψ = closedNhd T (ψ v) := by
    ext w
    simp only [Finset.mem_image, mem_closedNhd_iff]
    constructor
    · rintro ⟨u, hu | hu, rfl⟩
      · exact Or.inl (by rw [hu])
      · exact Or.inr (ψ.map_rel_iff.mpr hu)
    · intro hw
      refine ⟨ψ.symm w, ?_, ψ.apply_symm_apply w⟩
      rcases hw with rfl | hw
      · exact Or.inl (ψ.symm_apply_apply v)
      · rw [← ψ.symm_apply_apply v]
        exact Or.inr (ψ.symm.map_rel_iff.mpr hw)
  have hcard : (closedNhd T (ψ v)).card = (closedNhd T v).card := by
    rw [← him, Finset.card_image_of_injective _ ψ.injective]
  have hmem : ∀ w : V, ψ.symm w ∈ closedNhd T v ↔ w ∈ closedNhd T (ψ v) := fun w ↦ by
    rw [← him, Finset.mem_image]
    exact ⟨fun h ↦ ⟨ψ.symm w, h, ψ.apply_symm_apply w⟩,
      fun ⟨u, hu, heq⟩ ↦ (ψ.symm_apply_eq.mpr heq.symm) ▸ hu⟩
  ext w
  rw [PMF.map_apply, tsum_eq_single (ψ.symm w) (fun u hu ↦ by
    split_ifs with h
    · exact absurd (ψ.symm_apply_eq.mpr h).symm hu
    · rfl)]
  split_ifs with h
  · simp only [lazyStep_apply, hcard, hmem]
  · exact absurd (ψ.apply_symm_apply w).symm h

private lemma permutePMF_eq_map' {V : Type*} (σ : Equiv.Perm V) (p : PMF V) :
    permutePMF σ p = p.map σ := by
  ext w
  rw [permutePMF_apply, PMF.map_apply, tsum_eq_single (σ.symm w) (fun u hu ↦ by
    simp [show w ≠ σ u from fun h ↦ hu (σ.symm_apply_eq.mpr h).symm])]
  simp

private lemma map_lazyWalkMeasure_autPrefix {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite] (v₀ : V)
    (π : ℕ → Equiv.Perm V)
    (hAut : ∀ t : ℕ, 1 ≤ t → ∀ u v : V, T.Adj (π t u) (π t v) ↔ T.Adj u v) :
    (lazyWalkMeasure T v₀).map (fun x t ↦ autPrefix π hAut t (x t)) =
      permutedLazyWalkMeasure T π v₀ := by
  rw [lazyWalkMeasure_def, permutedLazyWalkMeasure_def]
  refine map_inhomogWalkMeasure_timewise (fun t v ↦ autPrefix π hAut t v)
    (autPrefix_zero π hAut v₀) fun t v ↦ ?_
  have hcomp : (fun u ↦ autPrefix π hAut (t + 1) u) =
      (π (t + 1) : V → V) ∘ (fun u ↦ autPrefix π hAut t u) := funext (autPrefix_succ π hAut t)
  rw [hcomp, ← PMF.map_comp, lazyStep_map_iso T (autPrefix π hAut t) v, ← permutePMF_eq_map']

private lemma card_childrenFinset_root' {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    (hTree.childrenFinset v₀ v₀).card = d := by
  have hch : hTree.childrenFinset v₀ v₀ = T.neighborFinset v₀ := by
    ext w; simp [hTree.mem_childrenFinset_iff, hTree.isChild_def]
  rw [hch, T.card_neighborFinset_eq_degree, hReg v₀]

private lemma card_childrenFinset_ne' {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) {v₀ v : V} (hv : v ≠ v₀) :
    (hTree.childrenFinset v₀ v).card = d - 1 := by
  classical
  have hdeg := (T.card_neighborFinset_eq_degree v).trans (hReg v)
  have hpar : hTree.treeParent v₀ v ∉ hTree.childrenFinset v₀ v := fun hc ↦ by
    have h1 := (hTree.isChild_treeParent hv).vertexLength_eq
    have h2 := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq
    omega
  have hu : T.neighborFinset v = insert (hTree.treeParent v₀ v) (hTree.childrenFinset v₀ v) := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
    exact ⟨fun ha ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp ha).elim Or.inr
      fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hv).symm) IsTree.IsChild.adj⟩
  rw [hu, Finset.card_insert_of_notMem hpar] at hdeg; omega

private lemma permutePMF_refl'' {V : Type*} (p : PMF V) : permutePMF (Equiv.refl V) p = p := by
  ext v; rw [permutePMF_apply]; rfl

private lemma permutedDist_lazyStep_radial {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (v₀ : V)
    (t : ℕ) :
    ∃ f : ℕ → ℝ≥0∞, ∀ v : V,
      permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t v = f (T.dist v₀ v) := by
  classical
  induction t with
  | zero =>
    refine ⟨fun n ↦ if n = 0 then 1 else 0, fun v ↦ ?_⟩
    rw [permutedDist_zero, PMF.pure_apply]
    by_cases hv : v = v₀
    · subst hv; simp
    · have hne : T.dist v₀ v ≠ 0 := (hTree.connected.pos_dist_of_ne (Ne.symm hv)).ne'
      simp [hv, hne]
  | succ t ih =>
    obtain ⟨f, hf⟩ := ih
    let f' : ℕ → ℝ≥0∞ := fun n ↦
      match n with
      | 0 => ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ * (f 0 + (d : ℝ≥0∞) * f 1)
      | m + 1 => ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (f (m + 1) + f m + ((d - 1 : ℕ) : ℝ≥0∞) * f (m + 2))
    refine ⟨f', fun w ↦ ?_⟩
    rw [permutedDist_succ, permutePMF_refl'', stepDist_apply]
    have hsum : ∑' u : V, permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t u *
          lazyStep T u w =
        ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ u ∈ closedNhd T w, f (T.dist v₀ u) := by
      have hsub : ∑' u : V, permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t u *
            lazyStep T u w =
          ∑ u ∈ closedNhd T w, ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ * f (T.dist v₀ u) := by
        refine (tsum_eq_sum (s := closedNhd T w) fun u hu ↦ ?_).trans
          (Finset.sum_congr rfl fun u hu ↦ ?_)
        · have hnw : w ∉ closedNhd T u := fun h ↦ hu ((mem_closedNhd_symm T).mp h)
          rw [lazyStep_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnw, mul_zero]
        · have hw_in : w ∈ closedNhd T u := (mem_closedNhd_symm T).mpr hu
          rw [hf u, lazyStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd hw_in h,
            card_closedNhd_of_regular T hReg u, mul_comm]
      rw [hsub, ← Finset.mul_sum]
    rw [hsum]
    by_cases hw : w = v₀
    · rw [hw, T.dist_self]
      have hch_eq : hTree.childrenFinset v₀ v₀ = T.neighborFinset v₀ := by
        ext u; simp [hTree.mem_childrenFinset_iff, hTree.isChild_def]
      rw [closedNhd_def, Finset.sum_insert (T.notMem_neighborFinset_self v₀), ← hch_eq,
        Finset.sum_congr rfl fun u hu ↦ by
          have hc := hTree.mem_childrenFinset_iff.mp hu
          rw [(hTree.isChild_iff_adj_and_dist_eq.mp hc).2, T.dist_self],
        Finset.sum_const, card_childrenFinset_root' hTree hReg v₀, nsmul_eq_mul, T.dist_self]
    · have hpos : 0 < T.dist v₀ w := hTree.connected.pos_dist_of_ne (Ne.symm hw)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm]
      let p := hTree.treeParent v₀ w
      have hp_child : hTree.IsChild v₀ p w := hTree.isChild_treeParent hw
      have hp_dist : T.dist v₀ p = m := by
        have h1 := hTree.vertexLength_treeParent_add_one hw
        dsimp only [p]; rw [vertexLength_def, vertexLength_def] at h1; omega
      have hnb_eq : T.neighborFinset w = insert p (hTree.childrenFinset v₀ w) := by
        ext u; simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
        exact ⟨fun ha ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp ha).elim Or.inr
          fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
          fun h ↦ h.elim (fun h' ↦ h' ▸ hp_child.adj.symm) IsTree.IsChild.adj⟩
      have hp_not_ch : p ∉ hTree.childrenFinset v₀ w := fun hc ↦ by
        have h1 := hp_child.vertexLength_eq
        have h2 := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq; omega
      rw [closedNhd_def, Finset.sum_insert (T.notMem_neighborFinset_self w), hnb_eq,
        Finset.sum_insert hp_not_ch, hm, hp_dist,
        Finset.sum_congr rfl fun u hu ↦ by
          have hc := hTree.mem_childrenFinset_iff.mp hu
          rw [(hTree.isChild_iff_adj_and_dist_eq.mp hc).2, hm],
        Finset.sum_const, card_childrenFinset_ne' hTree hReg hw, nsmul_eq_mul]
      change ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ * (f (m + 1) + (f m + ((d - 1 : ℕ) : ℝ≥0∞) * f (m + 2))) = _
      rw [← add_assoc]

end AutomorphismPrefixAndRadialLaw

section SubtreeCountingAndConfluent

private lemma tsum_eq_tsum_levelFinset {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) (v₀ : V) (g : V → ℝ≥0∞) :
    ∑' v : V, g v = ∑' m : ℕ, ∑ v ∈ hTree.levelFinset v₀ m, g v := by
  classical
  have h1 : ∑' v : V, g v = ∑' q : (Σ m : ℕ, {v : V // T.dist v₀ v = m}), g q.2.1 :=
    ((Equiv.sigmaFiberEquiv (T.dist v₀)).tsum_eq g).symm
  rw [h1, Summable.tsum_sigma' (fun _ ↦ CompleteLattice.summable) CompleteLattice.summable]
  refine tsum_congr fun m ↦ ?_
  let e : {v : V // T.dist v₀ v = m} ≃ hTree.levelFinset v₀ m :=
    Equiv.subtypeEquivRight fun _ ↦ hTree.mem_levelFinset_iff.symm
  refine (e.tsum_eq fun b : hTree.levelFinset v₀ m ↦ g b.1).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (hTree.levelFinset v₀ m) g

private lemma tsum_nat_shift_of_lt_eq_zero (k : ℕ) (g : ℕ → ℝ≥0∞)
    (hg : ∀ m < k, g m = 0) : ∑' m : ℕ, g m = ∑' n : ℕ, g (k + n) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [tsum_eq_zero_add' CompleteLattice.summable, hg 0 (Nat.zero_lt_succ k), zero_add,
      ih (fun m ↦ g (m + 1)) (fun m hm ↦ hg (m + 1) (by omega))]
    refine tsum_congr fun n ↦ ?_; rw [show k + n + 1 = k + 1 + n by omega]

private lemma tsum_nat_shift_le (k : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, g (k + n) ≤ ∑' m : ℕ, g m :=
  tsum_comp_le_tsum_of_injective (fun a b (h : k + a = k + b) ↦ by omega) g

private noncomputable def subLevelFinset {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) (v₀ a : V) (m : ℕ) : Finset V := by
  classical
  exact (hTree.levelFinset v₀ m).filter (fun v ↦ hTree.IsAncestor v₀ a v)

private lemma mem_subLevelFinset_iff {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {v₀ a v : V} {m : ℕ} :
    v ∈ subLevelFinset T hTree v₀ a m ↔ T.dist v₀ v = m ∧ hTree.IsAncestor v₀ a v := by
  classical
  simp only [subLevelFinset, Finset.mem_filter, hTree.mem_levelFinset_iff]

private lemma card_subLevelFinset {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (v₀ a : V)
    {k : ℕ} (hk : 1 ≤ k) (ha : T.dist v₀ a = k) (n : ℕ) :
    (subLevelFinset T hTree v₀ a (k + n)).card = (d - 1) ^ n := by
  classical
  induction n with
  | zero =>
    rw [add_zero, pow_zero]
    have heq : subLevelFinset T hTree v₀ a k = {a} := by
      ext v
      simp only [mem_subLevelFinset_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hv, hav⟩ ↦ hTree.eq_of_isAncestor_of_dist_eq
        (hTree.isAncestor_refl v₀ v) hav (hv.trans ha.symm), ?_⟩
      intro h; rw [h]
      exact ⟨ha, hTree.isAncestor_refl v₀ a⟩
    rw [heq, Finset.card_singleton]
  | succ n ih =>
    have hbi : subLevelFinset T hTree v₀ a (k + (n + 1)) =
        (subLevelFinset T hTree v₀ a (k + n)).biUnion (hTree.childrenFinset v₀) := by
      ext v
      simp only [mem_subLevelFinset_iff, Finset.mem_biUnion, hTree.mem_childrenFinset_iff]
      constructor
      · rintro ⟨hv, hav⟩
        have hv0 : v ≠ v₀ := fun h ↦ by rw [h, T.dist_self] at hv; omega
        have hav_ne : a ≠ v := fun h ↦ by rw [← h, ha] at hv; omega
        have hp_dist : T.dist v₀ (hTree.treeParent v₀ v) = k + n := by
          have h1 := hTree.vertexLength_treeParent_add_one hv0
          rw [vertexLength_def, vertexLength_def] at h1; omega
        have hap : hTree.IsAncestor v₀ a (hTree.treeParent v₀ v) :=
          ((hTree.isAncestor_iff_eq_or_isAncestor_treeParent hv0).mp hav).resolve_left hav_ne
        exact ⟨hTree.treeParent v₀ v, ⟨hp_dist, hap⟩, hTree.isChild_treeParent hv0⟩
      · rintro ⟨p, ⟨hp_dist, hap⟩, hch⟩
        exact ⟨by rw [(hTree.isChild_iff_adj_and_dist_eq.mp hch).2, hp_dist, add_assoc],
          hTree.isAncestor_trans hap hch.isAncestor⟩
    rw [hbi, Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((hTree.mem_childrenFinset_iff.mp h1).unique_parent
        (hTree.mem_childrenFinset_iff.mp h2)))]
    rw [Finset.sum_congr rfl (fun p hp ↦ card_childrenFinset_ne' hTree hReg fun hp0 ↦ by
        have hpd := (mem_subLevelFinset_iff T hTree).mp hp |>.1
        rw [hp0, T.dist_self] at hpd; omega),
      Finset.sum_const, smul_eq_mul, ih, pow_succ]

private lemma lazyWalkMeasure_isAncestor_le {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ a : V)
    {k : ℕ} (hk : 1 ≤ k) (ha : T.dist v₀ a = k) (t : ℕ) :
    (lazyWalkMeasure T v₀) {x : ℕ → V | hTree.IsAncestor v₀ a (x t)} ≤
      ((d * (d - 1) ^ (k - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let p_t := permutedDist (lazyStep T) (fun _ ↦ Equiv.refl V) v₀ t
  obtain ⟨f, hf⟩ := permutedDist_lazyStep_radial T hTree hReg v₀ t
  have hmeas : (lazyWalkMeasure T v₀) {x : ℕ → V | hTree.IsAncestor v₀ a (x t)} =
      p_t.toMeasure {v : V | hTree.IsAncestor v₀ a v} := by
    rw [show {x : ℕ → V | hTree.IsAncestor v₀ a (x t)} =
        (fun x : ℕ → V ↦ x t) ⁻¹' {v : V | hTree.IsAncestor v₀ a v} from rfl,
      ← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete,
      map_eval_lazyWalkMeasure]
  rw [hmeas, PMF.toMeasure_apply _ MeasurableSet.of_discrete,
    tsum_eq_tsum_levelFinset T hTree v₀]
  have hterm : ∀ m : ℕ, ∑ v ∈ hTree.levelFinset v₀ m,
        Set.indicator {v : V | hTree.IsAncestor v₀ a v} (p_t : V → ℝ≥0∞) v =
      ((subLevelFinset T hTree v₀ a m).card : ℝ≥0∞) * f m := fun m ↦ by
    have hsplit : ∑ v ∈ hTree.levelFinset v₀ m,
          Set.indicator {v : V | hTree.IsAncestor v₀ a v} (p_t : V → ℝ≥0∞) v =
        ∑ v ∈ hTree.levelFinset v₀ m, if hTree.IsAncestor v₀ a v then f m else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      split_ifs with h
      · exact (hf v).trans (congrArg f (hTree.mem_levelFinset_iff.mp hv))
      · rfl
    rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  simp_rw [hterm]
  rw [tsum_nat_shift_of_lt_eq_zero k _ fun m hm ↦ by
    have hem : subLevelFinset T hTree v₀ a m = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by
      obtain ⟨hvm, hav⟩ := (mem_subLevelFinset_iff T hTree).mp hv
      have hadd := hTree.isAncestor_iff_dist_add_dist_eq.mp hav
      omega
    rw [hem, Finset.card_empty, Nat.cast_zero, zero_mul]]
  let M : ℕ := d * (d - 1) ^ (k - 1)
  have hM_pos : 0 < M := mul_pos (by omega) (pow_pos (by omega) _)
  have hM_mul_le : (M : ℝ≥0∞) *
      ∑' n : ℕ, ((subLevelFinset T hTree v₀ a (k + n)).card : ℝ≥0∞) * f (k + n) ≤ 1 := by
    rw [← ENNReal.tsum_mul_left]
    have hterm_n : ∀ n : ℕ,
        (M : ℝ≥0∞) * (((subLevelFinset T hTree v₀ a (k + n)).card : ℝ≥0∞) * f (k + n)) =
          ∑ v ∈ hTree.levelFinset v₀ (k + n), p_t v := fun n ↦ by
      rw [card_subLevelFinset T hTree hReg v₀ a hk ha n]
      obtain ⟨q, hqd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hsphere := SimpleGraph.card_treeSphere T hTree (hqd ▸ hReg) v₀ (k + n)
      have hkn0 : k + n ≠ 0 := by omega
      simp only [hkn0, ↓reduceIte] at hsphere
      have hcard_eq : (hTree.levelFinset v₀ (k + n)).card = M * (d - 1) ^ n := by
        rw [hsphere]
        have hq1 : q = d - 1 := by omega
        have hq_succ : q + 1 = d := by omega
        have hkn : k + n - 1 = (k - 1) + n := by omega
        rw [hq_succ, hq1, hkn, pow_add, mul_assoc]
      have hsum_v : ∑ v ∈ hTree.levelFinset v₀ (k + n), p_t v =
          ((hTree.levelFinset v₀ (k + n)).card : ℝ≥0∞) * f (k + n) := by
        rw [Finset.sum_congr rfl fun v hv ↦
          (hf v).trans (congrArg f (hTree.mem_levelFinset_iff.mp hv)), Finset.sum_const,
          nsmul_eq_mul]
      rw [hsum_v, hcard_eq]; dsimp only [M]; push_cast; ring
    simp_rw [hterm_n]
    refine (tsum_nat_shift_le k (fun m ↦ ∑ v ∈ hTree.levelFinset v₀ m, p_t v)).trans ?_
    rw [← tsum_eq_tsum_levelFinset T hTree v₀ (p_t : V → ℝ≥0∞), p_t.tsum_coe]
  calc ∑' n : ℕ, ((subLevelFinset T hTree v₀ a (k + n)).card : ℝ≥0∞) * f (k + n)
      = (M : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞) *
          ∑' n : ℕ, ((subLevelFinset T hTree v₀ a (k + n)).card : ℝ≥0∞) * f (k + n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM_pos.ne')
          (ENNReal.natCast_ne_top M), one_mul]
    _ ≤ (M : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hM_mul_le zero_le
    _ = (M : ℝ≥0∞)⁻¹ := mul_one _

private def walkPrefix' {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (k : ℕ), G.Walk u (p.getVert k)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h q, k + 1 => .cons h (walkPrefix' q k)

private lemma walkPrefix'_length_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (k : ℕ) : (walkPrefix' p k).length ≤ k := by
  induction p generalizing k with
  | nil => simp [walkPrefix']
  | cons _ _ ih => cases k with
    | zero => dsimp [walkPrefix']; exact le_rfl
    | succ k => exact Nat.add_le_add_right (ih k) 1

private lemma dist_uniquePath_getVert' {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (u v : V) {k : ℕ} (hk : k ≤ G.dist u v) :
    G.dist u ((hG.uniquePath u v).getVert k) = k := by
  let p := hG.uniquePath u v
  have hlen : p.length = G.dist u v := hG.uniquePath_length_eq_dist u v
  have h1 : G.dist u (p.getVert k) ≤ k :=
    (G.dist_le (walkPrefix' p k)).trans (walkPrefix'_length_le p k)
  have h2 : G.dist (p.getVert k) v ≤ p.length - k := by
    have hrev := (G.dist_le (walkPrefix' p.reverse (p.length - k))).trans
      (walkPrefix'_length_le p.reverse (p.length - k))
    rwa [Walk.getVert_reverse, Nat.sub_sub_self (hlen.symm ▸ hk), G.dist_comm] at hrev
  have hadd := hG.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support k)
  change G.dist u (p.getVert k) = k; omega

private lemma isAncestor_uniquePath_getVert_of_sub_gt {V : Type*} {T : SimpleGraph V}
    (hTree : T.IsTree) (v₀ : V) (ψ : T ≃g T) (k : ℕ) (x : V)
    (hgt : (k : ℤ) < (T.dist v₀ x : ℤ) - (T.dist v₀ (ψ x) : ℤ)) :
    k < T.dist v₀ (ψ.symm v₀) ∧
      T.dist v₀ ((hTree.uniquePath v₀ (ψ.symm v₀)).getVert k) = k ∧
      hTree.IsAncestor v₀ ((hTree.uniquePath v₀ (ψ.symm v₀)).getVert k) x := by
  let w := ψ.symm v₀
  let c := hTree.confluent v₀ w x
  have hψ : T.dist v₀ (ψ x) = T.dist w x := by
    calc T.dist v₀ (ψ x) = T.dist (ψ w) (ψ x) := by simp [w]
      _ = T.dist w x := ψ.dist_eq w x
  have hdw : T.dist v₀ w = T.dist v₀ c + T.dist c w :=
    (hTree.isAncestor_iff_dist_add_dist_eq.mp (hTree.confluent_isAncestor_left v₀ w x)).symm
  have hdx : T.dist v₀ x = T.dist v₀ c + T.dist c x :=
    (hTree.isAncestor_iff_dist_add_dist_eq.mp (hTree.confluent_isAncestor_right v₀ w x)).symm
  have hwx : T.dist w x = T.dist c w + T.dist c x := by
    rw [hTree.dist_eq_dist_confluent_add v₀ w x, T.dist_comm (u := w) (v := c)]
  have hkc : k < T.dist v₀ c := by rw [hψ, hdx, hwx] at hgt; omega
  have hkw : k < T.dist v₀ w := by omega
  let a := (hTree.uniquePath v₀ w).getVert k
  have had : T.dist v₀ a = k := dist_uniquePath_getVert' hTree v₀ w hkw.le
  have haw : hTree.IsAncestor v₀ a w := (hTree.uniquePath v₀ w).getVert_mem_support k
  have hac : hTree.IsAncestor v₀ a c :=
    hTree.isAncestor_of_isAncestor_of_dist_le haw (hTree.confluent_isAncestor_left v₀ w x)
      (had ▸ hkc.le)
  exact ⟨hkw, had, hTree.isAncestor_trans hac (hTree.confluent_isAncestor_right v₀ w x)⟩

end SubtreeCountingAndConfluent

section NoExceptionalTimesTheorems

private lemma inv_sphere_le_rpow {d t : ℕ} (hd : 3 ≤ d) (ht : 3 ≤ t) :
    let k := Nat.floor (2 * Real.log (t : ℝ))
    1 ≤ k ∧
      ((d * (d - 1) ^ (k - 1) : ℕ) : ℝ)⁻¹ ≤ (4 / 3 : ℝ) * ((t : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
  intro k
  have ht2 : (2 : ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have hlog_ge : Real.log 2 < Real.log (t : ℝ) := Real.log_lt_log (by norm_num) ht2
  have h2log_gt : 1 < 2 * Real.log (t : ℝ) := by linarith [Real.log_two_gt_d9]
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff _).mpr h2log_gt.le
  refine ⟨hk1, ?_⟩
  have hfloor_lt : 2 * Real.log (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrpow_t_le : (t : ℝ) ^ (5 / 4 : ℝ) ≤ (t : ℝ) ^ (2 * Real.log 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ t))
      (by linarith [Real.log_two_gt_d9])
  have ht_pos : (0 : ℝ) < t := by positivity
  have h2pow_eq : (2 : ℝ) ^ (2 * Real.log (t : ℝ)) = (t : ℝ) ^ (2 * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos ht_pos]; congr 1; ring
  have h2pow_le : (2 : ℝ) ^ (2 * Real.log (t : ℝ)) ≤ 2 * (2 : ℝ) ^ k := by
    calc (2 : ℝ) ^ (2 * Real.log (t : ℝ))
        ≤ (2 : ℝ) ^ ((k : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hfloor_lt.le
      _ = (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add two_pos _ _
      _ = 2 * (2 : ℝ) ^ k := by rw [Real.rpow_one, Real.rpow_natCast, mul_comm]
  have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ']
  have hd_ge : (3 / 4 : ℝ) * (t : ℝ) ^ (5 / 4 : ℝ) ≤ ((d * (d - 1) ^ (k - 1) : ℕ) : ℝ) := by
    have h1 : (3 / 4 : ℝ) * (t : ℝ) ^ (5 / 4 : ℝ) ≤ 3 * (2 : ℝ) ^ (k - 1) := by linarith
    have hd_r : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hd1_r : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 1)
    have h2 : 3 * (2 : ℝ) ^ (k - 1) ≤ (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (k - 1) :=
      mul_le_mul hd_r (pow_le_pow_left₀ (by norm_num) hd1_r _) (by positivity) (by positivity)
    exact h1.trans (by push_cast; exact h2)
  have hinv := inv_anti₀ (by positivity : 0 < (3 / 4 : ℝ) * (t : ℝ) ^ (5 / 4 : ℝ)) hd_ge
  refine hinv.trans_eq ?_
  rw [mul_inv]; norm_num

private lemma ae_dist_autPrefix_ge_sub_two_log {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ : V)
    (π : ℕ → Equiv.Perm V)
    (hAut : ∀ t : ℕ, 1 ≤ t → ∀ u v : V, T.Adj (π t u) (π t v) ↔ T.Adj u v) :
    ∀ᵐ x ∂lazyWalkMeasure T v₀, ∀ᶠ t : ℕ in atTop,
      (T.dist v₀ (x t) : ℝ) - 2 * Real.log (t : ℝ) ≤
        (T.dist v₀ (autPrefix π hAut t (x t)) : ℝ) := by
  let P : Measure (ℕ → V) := lazyWalkMeasure T v₀
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; rw [lazyWalkMeasure_def]; infer_instance
  let E : ℕ → Set (ℕ → V) := fun t ↦ {x : ℕ → V |
    (T.dist v₀ (autPrefix π hAut t (x t)) : ℝ) < (T.dist v₀ (x t) : ℝ) - 2 * Real.log (t : ℝ)}
  have hsum : ∑' t : ℕ, P (E t) ≠ ∞ := by
    have hle : ∀ t : ℕ, P (E t) ≤
        (if t < 3 then (1 : ℝ≥0∞) else 0) +
          ENNReal.ofReal ((4 / 3 : ℝ) * ((t : ℝ) ^ (5 / 4 : ℝ))⁻¹) := fun t ↦ by
      by_cases ht3 : t < 3
      · exact (prob_le_one).trans (by simp [ht3])
      · have ht_ge : 3 ≤ t := by omega
        simp only [ht3, ↓reduceIte, zero_add]
        let ψ := autPrefix π hAut t
        let w := ψ.symm v₀
        let k := Nat.floor (2 * Real.log (t : ℝ))
        obtain ⟨hk1, hinv_le⟩ := inv_sphere_le_rpow hd ht_ge
        by_cases hkw : k < T.dist v₀ w
        · let a := (hTree.uniquePath v₀ w).getVert k
          have had : T.dist v₀ a = k := dist_uniquePath_getVert' hTree v₀ w hkw.le
          have hsub : E t ⊆ {x : ℕ → V | hTree.IsAncestor v₀ a (x t)} := fun x hx ↦ by
            have hlt : 2 * Real.log (t : ℝ) <
                ((T.dist v₀ (x t) : ℤ) - (T.dist v₀ (ψ (x t)) : ℤ) : ℤ) := by
              change (T.dist v₀ (ψ (x t)) : ℝ) <
                (T.dist v₀ (x t) : ℝ) - 2 * Real.log (t : ℝ) at hx
              push_cast; linarith
            have hk_lt : (k : ℤ) < (T.dist v₀ (x t) : ℤ) - (T.dist v₀ (ψ (x t)) : ℤ) := by
              exact_mod_cast (Nat.floor_le (by
                have : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
                linarith [Real.log_nonneg this])).trans_lt hlt
            exact (isAncestor_uniquePath_getVert_of_sub_gt hTree v₀ ψ k (x t) hk_lt).2.2
          refine (measure_mono hsub).trans
            ((lazyWalkMeasure_isAncestor_le T hTree hd hReg v₀ a hk1 had t).trans ?_)
          have hMpos : 0 < d * (d - 1) ^ (k - 1) :=
            Nat.mul_pos (by omega) (Nat.pow_pos (Nat.sub_pos_of_lt (by omega : 1 < d)))
          rw [← ENNReal.ofReal_natCast (d * (d - 1) ^ (k - 1)),
            ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hMpos)]
          exact ENNReal.ofReal_le_ofReal hinv_le
        · have hem : E t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            have hlt : 2 * Real.log (t : ℝ) <
                ((T.dist v₀ (x t) : ℤ) - (T.dist v₀ (ψ (x t)) : ℤ) : ℤ) := by
              change (T.dist v₀ (ψ (x t)) : ℝ) <
                (T.dist v₀ (x t) : ℝ) - 2 * Real.log (t : ℝ) at hx
              push_cast; linarith
            have hk_lt : (k : ℤ) < (T.dist v₀ (x t) : ℤ) - (T.dist v₀ (ψ (x t)) : ℤ) := by
              exact_mod_cast (Nat.floor_le (by
                have : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
                linarith [Real.log_nonneg this])).trans_lt hlt
            exact hkw (isAncestor_uniquePath_getVert_of_sub_gt hTree v₀ ψ k (x t) hk_lt).1
          rw [hem, measure_empty]; exact zero_le
    have htop : (3 : ℝ≥0∞) +
        ENNReal.ofReal (∑' t : ℕ, (4 / 3 : ℝ) * ((t : ℝ) ^ (5 / 4 : ℝ))⁻¹) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.ofReal_ne_top⟩
    refine ne_top_of_le_ne_top htop ((tsum_le_tsum hle).trans ?_)
    rw [tsum_add]
    refine add_le_add ?_ ?_
    · rw [tsum_eq_sum (s := Finset.range 3) fun t ht ↦ by simp [Finset.mem_range.not.mp ht]]
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast (by decide : ({x ∈ Finset.range 3 | x < 3}).card ≤ 3)
    · rw [tsum_eq_iSup_sum]
      exact iSup_le fun s ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        exact ENNReal.ofReal_le_ofReal
          (((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left
            (4 / 3 : ℝ)).sum_le_tsum s fun _ _ ↦ by positivity)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  exact hx.mono fun t ht ↦ not_lt.mp ht

/-- **Lemma 5.1** (`thm:lazy-bad22`, Section 5.2, lines 746–763): for every $d > 2$ and every
sequence $(\pi_t)$ of graph automorphisms of $T$, there exists a process coupling $(X_t, Y_t)$ of
the lazy random walk and the permuted lazy random walk such that almost surely
$|Y_t| \ge |X_t| - 2 \log t$ for all sufficiently large $t$. -/
theorem thm_lazy_bad22.{u} {V : Type u} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ : V)
    (π : ℕ → Equiv.Perm V)
    (hAut : ∀ t : ℕ, 1 ≤ t → ∀ u v : V, T.Adj (π t u) (π t v) ↔ T.Adj u v) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℕ → V),
      IsProcessCoupling P (lazyWalkMeasure T v₀) (permutedLazyWalkMeasure T π v₀) X Y ∧
      ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
        (T.dist v₀ (X ω t) : ℝ) - 2 * Real.log (t : ℝ) ≤ (T.dist v₀ (Y ω t) : ℝ) := by
  let P : Measure (ℕ → V) := lazyWalkMeasure T v₀
  let X : (ℕ → V) → ℕ → V := id
  let Y : (ℕ → V) → ℕ → V := fun x t ↦ autPrefix π hAut t (x t)
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun t ↦ (Measurable.of_discrete).comp (measurable_pi_apply t)
  have hcp : IsProcessCoupling P (lazyWalkMeasure T v₀) (permutedLazyWalkMeasure T π v₀) X Y :=
    (isProcessCoupling_iff P _ _ X Y).mpr
      ⟨by dsimp [P]; rw [lazyWalkMeasure_def]; infer_instance, measurable_id, hY_meas,
        Measure.map_id, map_lazyWalkMeasure_autPrefix T v₀ π hAut⟩
  exact ⟨ℕ → V, inferInstance, P, X, Y, hcp,
    ae_dist_autPrefix_ge_sub_two_log T hTree hd hReg v₀ π hAut⟩

/-- **Theorem 1.8** (`thm:lazy-bad2`, Section 1.3 lines 278–288, Section 5.2 lines 814–818):
for every $d > 2$ and every sequence $(\pi_t)$ of graph automorphisms of $T$, there exists a process
coupling $(X_t, Y_t)$ of the lazy random walk and the permuted lazy random walk and a constant
$C > 0$ such that almost surely:
1. $|Y_t| - |X_t| \ge \sqrt{t} / (\log t)^C$ for all sufficiently large $t$;
2. $|Y_t| - |X_t| \ge t^{1/2 - o(1)}$ as $t \to \infty$ (for every $\varepsilon > 0$,
   $|Y_t| - |X_t| \ge t^{1/2 - \varepsilon}$ eventually). -/
theorem thm_lazy_bad2.{u} {V : Type u} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ : V)
    (π : ℕ → Equiv.Perm V)
    (hAut : ∀ t : ℕ, 1 ≤ t → ∀ u v : V, T.Adj (π t u) (π t v) ↔ T.Adj u v) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℕ → V) (C : ℝ),
      0 < C ∧
      IsProcessCoupling P (lazyWalkMeasure T v₀) (permutedLazyWalkMeasure T π v₀) X Y ∧
      (∀ᵐ ω ∂P,
        (∀ᶠ t : ℕ in atTop,
          Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C ≤
            (T.dist v₀ (Y ω t) : ℝ) - (T.dist v₀ (X ω t) : ℝ)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
          (t : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤
            (T.dist v₀ (Y ω t) : ℝ) - (T.dist v₀ (X ω t) : ℝ))) := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  let γ : ℝ := 1 / ((d : ℝ) + 1)
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ < 1 := div_lt_one (by positivity) |>.mpr (by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  have hp_neg_pos : 0 < (1 - γ) / d := div_pos (sub_pos.mpr hγ1) (by positivity)
  have hp_pos_pos : 0 < (1 - γ) * ((d : ℝ) - 1) / d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (mul_pos (sub_pos.mpr hγ1) (by linarith)) (by positivity)
  have hpr := radialStep_probs_nonneg_and_sum (by omega : 2 ≤ d) hγ0 hγ1.le
  obtain ⟨Ω₀, _, P₀, W, W', C₀, hC0_pos, hcp₀, hae_srw⟩ :=
    lem_srw_coupling.{u} ((1 - γ) / d) γ ((1 - γ) * (d - 1) / d)
      hp_neg_pos hγ0 hp_pos_pos hpr.2.2.2 0
  obtain ⟨Ω₁, _, P₁, proj, X₁, X'₁, hproj, hcp₁, hae_lift⟩ :=
    lift_nnWalk_coupling_to_tree.{u, u} T hTree (by omega) hReg γ hγ0 hγ1.le v₀ hcp₀
  have hlazy_eq : gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀ = lazyWalkMeasure T v₀ :=
    gammaLazyWalkMeasure_inv_succ_eq_lazyWalkMeasure T (by omega) hReg v₀
  rw [hlazy_eq] at hcp₁
  obtain ⟨hP₁, hX₁_m, hX'₁_m, hX₁_law, hX'₁_law⟩ := (isProcessCoupling_iff P₁ _ _ X₁ X'₁).mp hcp₁
  let Φ_aut : (ℕ → V) → (ℕ → V) := fun x t ↦ autPrefix π hAut t (x t)
  have hΦ_m : Measurable Φ_aut :=
    Measurable.of_eval fun t ↦ (Measurable.of_discrete).comp (measurable_pi_apply t)
  let Y₁ : Ω₁ → ℕ → V := fun ω₁ t ↦ Φ_aut (X'₁ ω₁) t
  have hY₁_m : Measurable Y₁ := hΦ_m.comp hX'₁_m
  have hY₁_law : P₁.map Y₁ = permutedLazyWalkMeasure T π v₀ := by
    change P₁.map (Φ_aut ∘ X'₁) = _
    rw [← Measure.map_map hΦ_m hX'₁_m, hX'₁_law]
    exact map_lazyWalkMeasure_autPrefix T v₀ π hAut
  have hae_X₁_pos : ∀ᵐ ω₁ ∂P₁, ∀ᶠ t : ℕ in atTop, 0 < T.dist v₀ (X₁ ω₁ t) := by
    have hm : MeasurableSet {x : ℕ → V | ∀ᶠ t : ℕ in atTop, 0 < T.dist v₀ (x t)} := by
      rw [show {x : ℕ → V | ∀ᶠ t : ℕ in atTop, 0 < T.dist v₀ (x t)} =
          ⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : N ≤ t),
            (fun x : ℕ → V ↦ T.dist v₀ (x t)) ⁻¹' {n : ℕ | 0 < n} from by
        ext x; simp [Filter.eventually_atTop]]
      exact .iUnion fun _ ↦ .iInter fun t ↦ .iInter fun _ ↦
        MeasurableSet.of_discrete.preimage
          ((Measurable.of_discrete (f := fun v : V ↦ T.dist v₀ v)).comp (measurable_pi_apply t))
    rw [← ae_map_iff hX₁_m.aemeasurable hm, hX₁_law, ← hlazy_eq]
    exact gammaLazyWalkMeasure_ae_eventually_dist_pos T hTree hd hReg hγ0 hγ1 v₀
  have hae_Y₁_bad22 : ∀ᵐ ω₁ ∂P₁, ∀ᶠ t : ℕ in atTop,
      (T.dist v₀ (X'₁ ω₁ t) : ℝ) - 2 * Real.log (t : ℝ) ≤ (T.dist v₀ (Y₁ ω₁ t) : ℝ) := by
    have hm_aut : MeasurableSet {x : ℕ → V | ∀ᶠ t : ℕ in atTop,
        (T.dist v₀ (x t) : ℝ) - 2 * Real.log (t : ℝ) ≤ (T.dist v₀ (Φ_aut x t) : ℝ)} := by
      rw [show {x : ℕ → V | ∀ᶠ t : ℕ in atTop,
            (T.dist v₀ (x t) : ℝ) - 2 * Real.log (t : ℝ) ≤ (T.dist v₀ (Φ_aut x t) : ℝ)} =
          ⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : N ≤ t),
            (fun x : ℕ → V ↦ (T.dist v₀ (Φ_aut x t) : ℝ) -
              ((T.dist v₀ (x t) : ℝ) - 2 * Real.log (t : ℝ))) ⁻¹' Set.Ici (0 : ℝ) from by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
          Set.mem_Ici, sub_nonneg, Filter.eventually_atTop]]
      exact .iUnion fun _ ↦ .iInter fun t ↦ .iInter fun _ ↦
        measurableSet_Ici.preimage <|
          ((Measurable.of_discrete (f := fun v : V ↦
              (T.dist v₀ (autPrefix π hAut t v) : ℝ))).comp (measurable_pi_apply t)).sub
            (((Measurable.of_discrete (f := fun v : V ↦ (T.dist v₀ v : ℝ))).comp
              (measurable_pi_apply t)).sub measurable_const)
    exact (ae_map_iff hX'₁_m.aemeasurable hm_aut).mp
      (hX'₁_law ▸ ae_dist_autPrefix_ge_sub_two_log T hTree hd hReg v₀ π hAut)
  have hae_P₁ : ∀ᵐ ω₁ ∂P₁,
      (∀ᶠ t : ℕ in atTop,
        Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ (2 * C₀) ≤
          (T.dist v₀ (Y₁ ω₁ t) : ℝ) - (T.dist v₀ (X₁ ω₁ t) : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
        (t : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤
          (T.dist v₀ (Y₁ ω₁ t) : ℝ) - (T.dist v₀ (X₁ ω₁ t) : ℝ)) := by
    have hae_srw' := hproj.quasiMeasurePreserving.ae hae_srw
    filter_upwards [hae_lift, hae_X₁_pos, hae_srw', hae_Y₁_bad22] with
        ω₁ hlift hpos hsrw hbad22
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hpos
    let ξ : ℕ → ℤ := fun k ↦ W (proj ω₁) (k + 1) - W (proj ω₁) k
    have hconst : ∀ t, T₀ ≤ t →
        (T.dist v₀ (X₁ ω₁ t) : ℤ) - W (proj ω₁) t =
          (T.dist v₀ (X₁ ω₁ T₀) : ℤ) - W (proj ω₁) T₀ := fun t ht ↦ by
      rw [(hlift t).1, (hlift t).2.2.1, (hlift T₀).1, (hlift T₀).2.2.1]
      exact reflectDepth_sub_sum_eq_const_of_pos (fun k ↦ (hlift k).2.2.2.2.1)
        (fun s hs ↦ by rw [← (hlift s).1]; exact hT₀ s hs) t ht
    let c₀ : ℤ := (T.dist v₀ (X₁ ω₁ T₀) : ℤ) - W (proj ω₁) T₀
    have hX'₁_ge : ∀ t : ℕ, W' (proj ω₁) t ≤ (T.dist v₀ (X'₁ ω₁ t) : ℤ) := fun t ↦ by
      rw [(hlift t).2.1, (hlift t).2.2.2.1]
      exact sum_le_reflectDepth _ t
    have hrate_pow : ∀ᶠ t : ℕ in atTop,
        Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ (2 * C₀) ≤
          (1 / 2 : ℝ) * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C₀) := by
      have htend : Tendsto (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ (-C₀)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hC0_pos).comp (Real.tendsto_log_atTop.comp
          tendsto_natCast_atTop_atTop)
      refine ((htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (eventually_ge_atTop 3)).mono fun t ⟨hle, ht3⟩ ↦ ?_
      have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
      have hC0_pos_p : 0 < (Real.log (t : ℝ)) ^ C₀ := Real.rpow_pos_of_pos hlog_pos _
      have h2C0_pos_p : 0 < (Real.log (t : ℝ)) ^ (2 * C₀) := Real.rpow_pos_of_pos hlog_pos _
      have hdiv_eq : (Real.log (t : ℝ)) ^ C₀ / (Real.log (t : ℝ)) ^ (2 * C₀) =
          (Real.log (t : ℝ)) ^ (-C₀) := by
        rw [← Real.rpow_sub hlog_pos]; ring_nf
      rw [← hdiv_eq, div_le_iff₀ h2C0_pos_p] at hle
      calc Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ (2 * C₀)
          = ((Real.log (t : ℝ)) ^ C₀ / (Real.log (t : ℝ)) ^ (2 * C₀)) *
              (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C₀) := by
            field_simp [hC0_pos_p.ne', h2C0_pos_p.ne']
        _ ≤ (1 / 2 : ℝ) * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C₀) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.sqrt_nonneg _) hC0_pos_p.le)
            exact (div_le_iff₀ h2C0_pos_p).mpr hle
    have hrate_err : ∀ᶠ t : ℕ in atTop,
        (c₀ : ℝ) + 2 * Real.log (t : ℝ) ≤
          (1 / 2 : ℝ) * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C₀) := by
      have hinv : Tendsto (fun t : ℕ ↦
          (Real.log (t : ℝ)) ^ (C₀ + 1) / (t : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_rpow_atTop (C₀ + 1) (by norm_num)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      have hM_pos : (0 : ℝ) < |(c₀ : ℝ)| + 2 := by positivity
      refine ((hinv.eventually (Iic_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2)
        hM_pos))).and (eventually_ge_atTop 3)).mono fun t ⟨hle, ht3⟩ ↦ ?_
      have hlog3 : 1 < Real.log (t : ℝ) := by
        have hlt : (3 : ℝ) ≤ t := by exact_mod_cast ht3
        linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num) hlt]
      have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans hlog3
      have hc0_le : (c₀ : ℝ) ≤ |(c₀ : ℝ)| * Real.log (t : ℝ) :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog3.le)
      have hsq_pos : 0 < Real.sqrt (t : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < t))
      have hC0_pos_p : 0 < (Real.log (t : ℝ)) ^ C₀ := Real.rpow_pos_of_pos hlog_pos _
      rw [← Real.sqrt_eq_rpow, div_le_div_iff₀ hsq_pos hM_pos] at hle
      have hpow_add : (Real.log (t : ℝ)) ^ (C₀ + 1) =
          (Real.log (t : ℝ)) ^ C₀ * Real.log (t : ℝ) := by
        rw [Real.rpow_add hlog_pos, Real.rpow_one]
      rw [hpow_add] at hle
      have hbound : (|(c₀ : ℝ)| + 2) * Real.log (t : ℝ) ≤
          (1 / 2 : ℝ) * (Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ C₀) := by
        rw [← mul_div_assoc, le_div_iff₀ hC0_pos_p]
        nlinarith
      linarith
    have hmain : ∀ᶠ t : ℕ in atTop,
        Real.sqrt (t : ℝ) / (Real.log (t : ℝ)) ^ (2 * C₀) ≤
          (T.dist v₀ (Y₁ ω₁ t) : ℝ) - (T.dist v₀ (X₁ ω₁ t) : ℝ) := by
      filter_upwards [eventually_ge_atTop T₀, hsrw, hbad22, hrate_pow, hrate_err] with
          t htT hsrwt hbadt hpowt herrt
      have hdiff_z : W' (proj ω₁) t - W (proj ω₁) t - c₀ ≤
          (T.dist v₀ (X'₁ ω₁ t) : ℤ) - (T.dist v₀ (X₁ ω₁ t) : ℤ) := by
        linarith [hconst t htT, hX'₁_ge t]
      have hdiff_r : ((W' (proj ω₁) t - W (proj ω₁) t : ℤ) : ℝ) - (c₀ : ℝ) ≤
          (T.dist v₀ (X'₁ ω₁ t) : ℝ) - (T.dist v₀ (X₁ ω₁ t) : ℝ) := by
        exact_mod_cast hdiff_z
      linarith
    refine ⟨hmain, fun ε hε ↦ ?_⟩
    have htend : Tendsto (fun t : ℕ ↦
        (Real.log (t : ℝ)) ^ (2 * C₀) / (t : ℝ) ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (2 * C₀) hε).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    filter_upwards [hmain, htend.eventually (Iic_mem_nhds (zero_lt_one)),
      eventually_ge_atTop 3] with t hmt hle ht3
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hpow_pos : 0 < (Real.log (t : ℝ)) ^ (2 * C₀) := Real.rpow_pos_of_pos hlog_pos _
    have hte_pos : 0 < (t : ℝ) ^ ε := Real.rpow_pos_of_pos ht_pos _
    have hlog_le_te : (Real.log (t : ℝ)) ^ (2 * C₀) ≤ (t : ℝ) ^ ε := (div_le_one hte_pos).mp hle
    have hsub_eq : (t : ℝ) ^ ((1 / 2 : ℝ) - ε) = Real.sqrt (t : ℝ) / (t : ℝ) ^ ε := by
      rw [Real.rpow_sub ht_pos, Real.sqrt_eq_rpow]
    rw [hsub_eq]
    exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpow_pos hlog_le_te).trans hmt
  have hcp₁' : IsProcessCoupling P₁ (lazyWalkMeasure T v₀) (permutedLazyWalkMeasure T π v₀)
      X₁ Y₁ :=
    (isProcessCoupling_iff P₁ (lazyWalkMeasure T v₀) (permutedLazyWalkMeasure T π v₀)
      X₁ Y₁).mpr ⟨hP₁, hX₁_m, hY₁_m, hX₁_law, hY₁_law⟩
  exact ⟨Ω₁, inferInstance, P₁, X₁, Y₁, 2 * C₀, by positivity, hcp₁', hae_P₁⟩

end NoExceptionalTimesTheorems

end Papers.arxiv_2302_00760
