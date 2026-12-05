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

public import Papers.arxiv_2310_00350.TorusGeometry.MeasurableEnum

/-!
# Isolated Connected Subclusters on the Flat Torus

Definitions, component identifications, measurability, and pairwise separation for isolated
connected $k$-subclusters $\hat{N}_k(r, R)$ and connected $k$-subsets $N_k(r)$ on
`Dynamics.FlatTorus d`, used in Section 6 and Appendix B of Bobrowski–Skraba
(`arXiv:2310.00350v1`).

## Main declarations

- `Papers.arxiv_2310_00350.IsIsolatedSubcluster`,
  `Papers.arxiv_2310_00350.isIsolatedSubcluster_iff`: predicate that a $k$-subset `S ⊆ ω.pts`
  is connected at radius `r` and isolated from `ω.pts \ S` at radius `R`.
- `Papers.arxiv_2310_00350.torusNumIsolatedSubclusters`,
  `Papers.arxiv_2310_00350.torusNumIsolatedSubclusters_def`: count $\hat{N}_k(r, R)$ of isolated
  connected $k$-subclusters.
- `Papers.arxiv_2310_00350.torusNumConnectedSubsets`,
  `Papers.arxiv_2310_00350.torusNumConnectedSubsets_def`: count $N_k(r)$ of connected $k$-subsets.
- `Papers.arxiv_2310_00350.torusNumIsolatedSubclusters_self`,
  `Papers.arxiv_2310_00350.torusNumIsolatedSubclusters_neg_one`: identifications with
  `torusNumComponents` (`R = r`) and `torusNumConnectedSubsets` (`R = -1`).
- `Papers.arxiv_2310_00350.measurable_torusNumIsolatedSubclusters`,
  `Papers.arxiv_2310_00350.measurable_torusNumConnectedSubsets`: measurability of the counts.
- `Papers.arxiv_2310_00350.disjoint_and_dist_gt_of_ne_isIsolatedSubcluster`: distinct isolated
  `(r, R)`-subclusters with `r ≤ R` are disjoint and separated by distance strictly exceeding `R`.

## Source correspondence

- `main.tex` Appendix B (lines 667–713): $N_k(r)$ and $\hat{N}_k(r, R)$ counts and separation of
  distinct isolated components.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Function MeasureTheory Metric ProbabilityTheory Set

section IsolatedSubclusters

/-- Predicate asserting that `S` is a `k`-element subset of `ω.pts` whose induced geometric graph
at radius `r` is connected and which has no point of `ω.pts \ S` within distance `R` of `S`. -/
def IsIsolatedSubcluster {d : ℕ} (r R : ℝ) (k : ℕ) (ω : PointConfig (FlatTorus d))
    (S : Set (FlatTorus d)) : Prop :=
  S ⊆ ω.pts ∧ S.ncard = k ∧
    (SimpleGraph.geometricGraph (Subtype.val : S → FlatTorus d) r).Connected ∧
    (ω.pts \ S) ∩ (⋃ x ∈ S, Metric.closedBall x R) = ∅

/-- Unfolding characterization of `IsIsolatedSubcluster`. -/
theorem isIsolatedSubcluster_iff {d : ℕ} (r R : ℝ) (k : ℕ) (ω : PointConfig (FlatTorus d))
    (S : Set (FlatTorus d)) :
    IsIsolatedSubcluster r R k ω S ↔
      S ⊆ ω.pts ∧ S.ncard = k ∧
        (SimpleGraph.geometricGraph (Subtype.val : S → FlatTorus d) r).Connected ∧
        (ω.pts \ S) ∩ (⋃ x ∈ S, Metric.closedBall x R) = ∅ := by
  rfl

/-- Number $\hat{N}_k(r, R)$ of `k`-element subsets `S ⊆ ω.pts` that are connected in the radius-`r`
geometric graph and isolated from `ω.pts \ S` at radius `R` (Appendix B, `main.tex:689`). -/
noncomputable def torusNumIsolatedSubclusters {d : ℕ} (r R : ℝ) (k : ℕ)
    (ω : PointConfig (FlatTorus d)) : ℕ :=
  {S : Set (FlatTorus d) | IsIsolatedSubcluster r R k ω S}.ncard

/-- Defining equation for `torusNumIsolatedSubclusters`. -/
theorem torusNumIsolatedSubclusters_def {d : ℕ} (r R : ℝ) (k : ℕ)
    (ω : PointConfig (FlatTorus d)) :
    torusNumIsolatedSubclusters r R k ω =
      {S : Set (FlatTorus d) | IsIsolatedSubcluster r R k ω S}.ncard := by
  rfl

/-- Number of `k`-element subsets `S ⊆ ω.pts` whose induced geometric graph at radius `r` is
connected (Appendix B, `main.tex:667`). -/
noncomputable def torusNumConnectedSubsets {d : ℕ} (r : ℝ) (k : ℕ)
    (ω : PointConfig (FlatTorus d)) : ℕ :=
  {S : Set (FlatTorus d) | S ⊆ ω.pts ∧ S.ncard = k ∧
    (SimpleGraph.geometricGraph (Subtype.val : S → FlatTorus d) r).Connected}.ncard

/-- Defining equation for `torusNumConnectedSubsets`. -/
theorem torusNumConnectedSubsets_def {d : ℕ} (r : ℝ) (k : ℕ) (ω : PointConfig (FlatTorus d)) :
    torusNumConnectedSubsets r k ω =
      {S : Set (FlatTorus d) | S ⊆ ω.pts ∧ S.ncard = k ∧
        (SimpleGraph.geometricGraph (Subtype.val : S → FlatTorus d) r).Connected}.ncard := by
  rfl

/-- Setting `R = -1` disables the isolation condition, so `torusNumIsolatedSubclusters r (-1) k ω`
equals `torusNumConnectedSubsets r k ω`. -/
theorem torusNumIsolatedSubclusters_neg_one {d : ℕ} (r : ℝ) (k : ℕ)
    (ω : PointConfig (FlatTorus d)) :
    torusNumIsolatedSubclusters r (-1) k ω = torusNumConnectedSubsets r k ω := by
  simp only [torusNumIsolatedSubclusters_def, torusNumConnectedSubsets_def,
    IsIsolatedSubcluster]
  congr 1
  ext S
  simp

private lemma walk_in_component_lift {d : ℕ} {r : ℝ} {ω : PointConfig (FlatTorus d)}
    (C : (gilbertConfigGraph r ω).ConnectedComponent)
    {a b : ω.pts} (w : (gilbertConfigGraph r ω).Walk a b) (ha : a ∈ C.supp) :
    (SimpleGraph.geometricGraph (Subtype.val : (Subtype.val '' C.supp) → FlatTorus d) r).Reachable
      ⟨a.1, a, ha, rfl⟩ ⟨b.1, b, by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
        exact (SimpleGraph.ConnectedComponent.eq.mpr w.reachable.symm).trans ha, rfl⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z huv w' ih =>
    have hv : v ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable).trans ha
    have hadj : (SimpleGraph.geometricGraph
        (Subtype.val : (Subtype.val '' C.supp) → FlatTorus d) r).Adj
        ⟨u.1, u, ha, rfl⟩ ⟨v.1, v, hv, rfl⟩ := by
      rw [SimpleGraph.geometricGraph_adj]
      have h' := (gilbertConfigGraph_adj_iff r ω u v).mp huv
      exact ⟨fun h ↦ h'.1 (Subtype.ext (Subtype.mk.inj h)), h'.2⟩
    exact hadj.reachable.trans (ih hv)

private lemma walk_stays_in_isolated {d : ℕ} {r : ℝ} {ω : PointConfig (FlatTorus d)}
    {S : Set (FlatTorus d)}
    (hisol : (ω.pts \ S) ∩ (⋃ x ∈ S, Metric.closedBall x r) = ∅)
    {a b : ω.pts} (w : (gilbertConfigGraph r ω).Walk a b) (ha : a.1 ∈ S) :
    b.1 ∈ S := by
  induction w with
  | nil => exact ha
  | @cons u v z huv w' ih =>
    have hv : v.1 ∈ S := by
      by_contra hvnot
      have hdist : dist v.1 u.1 ≤ r := by
        rw [dist_comm]
        exact ((gilbertConfigGraph_adj_iff r ω u v).mp huv).2
      have hmem : v.1 ∈ (ω.pts \ S) ∩ (⋃ x ∈ S, Metric.closedBall x r) :=
        ⟨⟨v.2, hvnot⟩, mem_iUnion₂.mpr ⟨u.1, ha, Metric.mem_closedBall.mpr hdist⟩⟩
      rw [hisol] at hmem
      exact hmem
    exact ih hv

private lemma walk_from_subcluster {d : ℕ} {r : ℝ} {ω : PointConfig (FlatTorus d)}
    {S : Set (FlatTorus d)} (hS : S ⊆ ω.pts)
    {a b : S} (w : (SimpleGraph.geometricGraph (Subtype.val : S → FlatTorus d) r).Walk a b) :
    (gilbertConfigGraph r ω).Reachable ⟨a.1, hS a.2⟩ ⟨b.1, hS b.2⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z huv w' ih =>
    have hadj : (gilbertConfigGraph r ω).Adj ⟨u.1, hS u.2⟩ ⟨v.1, hS v.2⟩ := by
      rw [gilbertConfigGraph_adj_iff]
      rw [SimpleGraph.geometricGraph_adj] at huv
      exact ⟨fun h ↦ huv.1 (Subtype.ext (Subtype.mk.inj h)), huv.2⟩
    exact hadj.reachable.trans ih

/-- When `R = r`, isolated connected `k`-subclusters coincide with connected components of size `k`
of `gilbertConfigGraph r ω`. -/
theorem torusNumIsolatedSubclusters_self {d : ℕ} (r : ℝ) (k : ℕ)
    (ω : PointConfig (FlatTorus d)) :
    torusNumIsolatedSubclusters r r k ω = torusNumComponents r k ω := by
  rw [torusNumIsolatedSubclusters_def, torusNumComponents_def]
  let f : (gilbertConfigGraph r ω).ConnectedComponent → Set (FlatTorus d) :=
    fun C ↦ Subtype.val '' C.supp
  have hf_inj : Injective f := by
    intro C₁ C₂ h
    have hsupp : C₁.supp = C₂.supp := Subtype.val_injective.image_injective h
    obtain ⟨v, hv⟩ := C₁.nonempty_supp
    have hv₂ : v ∈ C₂.supp := hsupp ▸ hv
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv hv₂
    exact hv.symm.trans hv₂
  have himg : f '' {C : (gilbertConfigGraph r ω).ConnectedComponent | C.supp.ncard = k} =
      {S : Set (FlatTorus d) | IsIsolatedSubcluster r r k ω S} := by
    ext S
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨C, hCcard, rfl⟩
      refine ⟨fun x hx ↦ by rcases hx with ⟨v, _, rfl⟩; exact v.2, ?_, ?_, ?_⟩
      · rw [Set.ncard_image_of_injective _ Subtype.val_injective, hCcard]
      · obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
        have : Nonempty (f C) := ⟨⟨v₀.1, v₀, hv₀, rfl⟩⟩
        refine ⟨fun a b ↦ ?_⟩
        rcases a with ⟨xa, u, hu, rfl⟩
        rcases b with ⟨xb, v, hv, rfl⟩
        have hreach : (gilbertConfigGraph r ω).Reachable u v := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
          exact SimpleGraph.ConnectedComponent.eq.mp (hu.trans hv.symm)
        obtain ⟨w⟩ := hreach
        exact walk_in_component_lift C w hu
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro y ⟨⟨hyω, hynot⟩, hyU⟩
        rcases mem_iUnion₂.mp hyU with ⟨x, ⟨u, hu, rfl⟩, hyx⟩
        have hne : u ≠ ⟨y, hyω⟩ := fun heq ↦ hynot ⟨u, hu, congrArg Subtype.val heq⟩
        have hadj : (gilbertConfigGraph r ω).Adj u ⟨y, hyω⟩ := by
          rw [gilbertConfigGraph_adj_iff]
          exact ⟨hne, by rw [dist_comm]; exact Metric.mem_closedBall.mp hyx⟩
        have hv : (⟨y, hyω⟩ : ω.pts) ∈ C.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hu
        exact hynot ⟨⟨y, hyω⟩, hv, rfl⟩
    · rintro ⟨hS, hcard, hconn, hisol⟩
      obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
      let C := (gilbertConfigGraph r ω).connectedComponentMk ⟨x₀, hS hx₀⟩
      have hCS : f C = S := by
        ext y
        simp only [f, mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff]
        constructor
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp hv.symm
          exact walk_stays_in_isolated hisol w hx₀
        · intro hy
          obtain ⟨w⟩ := hconn.preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
          refine ⟨⟨y, hS hy⟩, ?_, rfl⟩
          exact SimpleGraph.ConnectedComponent.eq.mpr (walk_from_subcluster hS w).symm
      refine ⟨C, ?_, hCS⟩
      rw [← Set.ncard_image_of_injective C.supp Subtype.val_injective,
        show Subtype.val '' C.supp = S from hCS, hcard]
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

/-- Measurability of `torusNumIsolatedSubclusters r R k` on `PointConfig (FlatTorus d)`. -/
theorem measurable_torusNumIsolatedSubclusters (d : ℕ) (r R : ℝ) (k : ℕ) :
    Measurable (torusNumIsolatedSubclusters (d := d) r R k) := by
  refine measurable_of_finGraphInvariant_torus fun m ↦ ?_
  let pred (I : Finset (Fin m)) (x : Fin m → FlatTorus d) : Prop :=
    I.card = k ∧
      (SimpleGraph.geometricGraph (fun a : I ↦ x a.1) r).Connected ∧
      ∀ i ∈ I, ∀ j ∉ I, R < dist (x i) (x j)
  let f : (Fin m → FlatTorus d) → ℕ := fun x ↦
    ∑ I : Finset (Fin m), {x : Fin m → FlatTorus d | pred I x}.indicator (fun _ ↦ (1 : ℕ)) x
  have hpred_meas (I : Finset (Fin m)) :
      MeasurableSet {x : Fin m → FlatTorus d | pred I x} := by
    let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    have hconn : MeasurableSet {x : Fin m → FlatTorus d |
        (SimpleGraph.geometricGraph (fun a : I ↦ x a.1) r).Connected} := by
      have hproj : Measurable fun x : Fin m → FlatTorus d ↦ fun t : Fin I.card ↦ x (eI t).1 :=
        Measurable.of_eval fun t ↦ measurable_pi_apply (eI t).1
      have hset : {x : Fin m → FlatTorus d |
          (SimpleGraph.geometricGraph (fun a : I ↦ x a.1) r).Connected} =
          (fun x : Fin m → FlatTorus d ↦ fun t : Fin I.card ↦ x (eI t).1) ⁻¹'
            {y : Fin I.card → FlatTorus d | (SimpleGraph.geometricGraph y r).Connected} := by
        ext x
        simp only [mem_ofPred_eq, mem_preimage]
        let iso : SimpleGraph.geometricGraph (fun t : Fin I.card ↦ x (eI t).1) r ≃g
            SimpleGraph.geometricGraph (fun a : I ↦ x a.1) r :=
          { toEquiv := eI
            map_rel_iff' := by
              intro a b
              rw [SimpleGraph.geometricGraph_adj, SimpleGraph.geometricGraph_adj]
              exact and_congr eI.injective.ne_iff Iff.rfl }
        exact iso.connected_iff.symm
      rw [hset]
      exact hproj (measurableSet_geometricGraph_invariant I.card r SimpleGraph.Connected)
    have hsep : MeasurableSet {x : Fin m → FlatTorus d |
        ∀ i ∈ I, ∀ j ∉ I, R < dist (x i) (x j)} := by
      have heq : {x : Fin m → FlatTorus d | ∀ i ∈ I, ∀ j ∉ I, R < dist (x i) (x j)} =
          ⋂ i : Fin m, ⋂ _ : i ∈ I, ⋂ j : Fin m, ⋂ _ : j ∉ I,
            {x : Fin m → FlatTorus d | R < dist (x i) (x j)} := by
        ext x; simp
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_lt measurable_const
        ((continuous_apply i).dist (continuous_apply j)).measurable
    have hcard : MeasurableSet {x : Fin m → FlatTorus d | I.card = k} :=
      MeasurableSet.const (I.card = k)
    exact hcard.inter (hconn.inter hsep)
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun I _ ↦ measurable_const.indicator (hpred_meas I)
  refine ⟨f, hf_meas, fun ω x _ hinj hrange ↦ ?_⟩
  classical
  have hsum_card : f x =
      (Finset.univ.filter fun I : Finset (Fin m) ↦ pred I x).card := by
    simp [f, Finset.sum_indicator_eq_sum_filter]
  rw [hsum_card, torusNumIsolatedSubclusters_def]
  let φ : Finset (Fin m) → Set (FlatTorus d) := fun I ↦ x '' (I : Set (Fin m))
  have hφ_inj : Injective φ := fun _ _ h ↦ Finset.coe_injective (hinj.image_injective h)
  have himg : φ '' ((Finset.univ.filter fun I : Finset (Fin m) ↦ pred I x) :
      Set (Finset (Fin m))) = {S : Set (FlatTorus d) | IsIsolatedSubcluster r R k ω S} := by
    ext S
    simp only [mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_ofPred_eq]
    constructor
    · rintro ⟨I, ⟨hIcard, hIconn, hIsep⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y ⟨i, _, hy⟩; rw [← hy, ← hrange]; exact mem_range_self i
      · rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hIcard]
      · let e : I ≃ φ I := Equiv.ofBijective (fun a ↦ ⟨x a.1, a.1, a.2, rfl⟩)
          ⟨fun a b h ↦ Subtype.ext (hinj (Subtype.ext_iff.mp h)),
           fun ⟨_, i, hi, hy⟩ ↦ ⟨⟨i, hi⟩, Subtype.ext hy⟩⟩
        let iso : SimpleGraph.geometricGraph (fun a : I ↦ x a.1) r ≃g
            SimpleGraph.geometricGraph (Subtype.val : φ I → FlatTorus d) r :=
          { toEquiv := e
            map_rel_iff' := by
              intro a b
              rw [SimpleGraph.geometricGraph_adj, SimpleGraph.geometricGraph_adj]
              exact and_congr e.injective.ne_iff Iff.rfl }
        exact iso.connected_iff.mp hIconn
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro y ⟨⟨hyω, hynot⟩, hyU⟩
        rcases mem_iUnion₂.mp hyU with ⟨z, ⟨i, hiI, rfl⟩, hyz⟩
        have hyr : y ∈ range x := hrange.symm ▸ hyω
        rcases hyr with ⟨j, rfl⟩
        have hjnot : j ∉ I := fun hjI ↦ hynot ⟨j, hjI, rfl⟩
        have hlt := hIsep i hiI j hjnot
        have hle : dist (x i) (x j) ≤ R := by
          rw [dist_comm]; exact Metric.mem_closedBall.mp hyz
        exact hlt.not_ge hle
    · rintro ⟨hSsub, hScard, hSconn, hSisol⟩
      let I : Finset (Fin m) := Finset.univ.filter fun i ↦ x i ∈ S
      have hφI : φ I = S := by
        ext y
        simp only [φ, mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I]
        exact ⟨fun ⟨i, hi, hy⟩ ↦ hy ▸ hi, fun hy ↦ by
          rcases hrange.symm ▸ hSsub hy with ⟨i, rfl⟩
          exact ⟨i, hy, rfl⟩⟩
      refine ⟨I, ⟨?_, ?_, ?_⟩, hφI⟩
      · rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective (I : Set (Fin m)) hinj,
          show x '' (I : Set (Fin m)) = S from hφI, hScard]
      · let e : I ≃ S := Equiv.ofBijective (fun a ↦ ⟨x a.1, (Finset.mem_filter.mp a.2).2⟩)
          ⟨fun a b h ↦ Subtype.ext (hinj (Subtype.ext_iff.mp h)),
           fun ⟨y, hy⟩ ↦ by
             rcases hrange.symm ▸ hSsub hy with ⟨i, rfl⟩
             exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩⟩, rfl⟩⟩
        let iso : SimpleGraph.geometricGraph (fun a : I ↦ x a.1) r ≃g
            SimpleGraph.geometricGraph (Subtype.val : S → FlatTorus d) r :=
          { toEquiv := e
            map_rel_iff' := by
              intro a b
              rw [SimpleGraph.geometricGraph_adj, SimpleGraph.geometricGraph_adj]
              exact and_congr e.injective.ne_iff Iff.rfl }
        exact iso.connected_iff.mpr hSconn
      · intro i hiI j hjnot
        have hiS : x i ∈ S := (Finset.mem_filter.mp hiI).2
        have hjS : x j ∉ S := fun h ↦ hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        by_contra hle
        push Not at hle
        have hmem : x j ∈ (ω.pts \ S) ∩ (⋃ z ∈ S, Metric.closedBall z R) :=
          ⟨⟨hrange ▸ mem_range_self j, hjS⟩,
            mem_iUnion₂.mpr ⟨x i, hiS, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hle)⟩⟩
        rw [hSisol] at hmem
        exact hmem
  rw [← himg, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_coe_finset]

/-- Measurability of `torusNumConnectedSubsets r k` on `PointConfig (FlatTorus d)`. -/
theorem measurable_torusNumConnectedSubsets (d : ℕ) (r : ℝ) (k : ℕ) :
    Measurable (torusNumConnectedSubsets (d := d) r k) := by
  have heq :
      torusNumConnectedSubsets (d := d) r k = torusNumIsolatedSubclusters (d := d) r (-1) k :=
    funext fun ω ↦ (torusNumIsolatedSubclusters_neg_one r k ω).symm
  rw [heq]
  exact measurable_torusNumIsolatedSubclusters d r (-1) k

private lemma exists_boundary_edge_of_walk {d : ℕ} {r : ℝ} {S₁ S₂ : Set (FlatTorus d)}
    {a b : S₂} (w : (SimpleGraph.geometricGraph (Subtype.val : S₂ → FlatTorus d) r).Walk a b)
    (ha : a.1 ∈ S₁) (hb : b.1 ∉ S₁) :
    ∃ u ∈ S₁, ∃ v ∈ S₂, v ∉ S₁ ∧ dist u v ≤ r := by
  induction w with
  | nil => exact False.elim (hb ha)
  | @cons u v z huv w' ih =>
    by_cases hv : v.1 ∈ S₁
    · exact ih hv hb
    · rw [SimpleGraph.geometricGraph_adj] at huv
      exact ⟨u.1, ha, v.1, v.2, hv, huv.2⟩

/-- Two distinct isolated `(r, R)`-subclusters with `r ≤ R` are disjoint and separated by distance
strictly greater than `R`. -/
theorem disjoint_and_dist_gt_of_ne_isIsolatedSubcluster {d : ℕ} {r R : ℝ} (hrR : r ≤ R)
    {k : ℕ} {ω : PointConfig (FlatTorus d)} {S₁ S₂ : Set (FlatTorus d)}
    (hS₁ : IsIsolatedSubcluster r R k ω S₁) (hS₂ : IsIsolatedSubcluster r R k ω S₂)
    (hne : S₁ ≠ S₂) :
    Disjoint S₁ S₂ ∧ ∀ x ∈ S₁, ∀ y ∈ S₂, R < dist x y := by
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hdiff : (∃ w ∈ S₂, w ∉ S₁) ∨ (∃ w ∈ S₁, w ∉ S₂) := by
      by_contra h
      push Not at h
      exact hne (Set.Subset.antisymm (fun x hx ↦ h.2 x hx) (fun x hx ↦ h.1 x hx))
    rcases hdiff with ⟨w, hw₂, hw₁⟩ | ⟨w, hw₁, hw₂⟩
    · obtain ⟨p⟩ := hS₂.2.2.1.preconnected ⟨z, hz₂⟩ ⟨w, hw₂⟩
      obtain ⟨u, hu₁, v, hv₂, hv₁, huv⟩ := exists_boundary_edge_of_walk p hz₁ hw₁
      have hmem : v ∈ (ω.pts \ S₁) ∩ (⋃ x ∈ S₁, Metric.closedBall x R) :=
        ⟨⟨hS₂.1 hv₂, hv₁⟩, mem_iUnion₂.mpr
          ⟨u, hu₁, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact huv.trans hrR)⟩⟩
      rw [hS₁.2.2.2] at hmem
      exact hmem
    · obtain ⟨p⟩ := hS₁.2.2.1.preconnected ⟨z, hz₁⟩ ⟨w, hw₁⟩
      obtain ⟨u, hu₂, v, hv₁, hv₂, huv⟩ := exists_boundary_edge_of_walk p hz₂ hw₂
      have hmem : v ∈ (ω.pts \ S₂) ∩ (⋃ x ∈ S₂, Metric.closedBall x R) :=
        ⟨⟨hS₁.1 hv₁, hv₂⟩, mem_iUnion₂.mpr
          ⟨u, hu₂, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact huv.trans hrR)⟩⟩
      rw [hS₂.2.2.2] at hmem
      exact hmem
  refine ⟨hdisj, fun x hx y hy ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hynot : y ∉ S₁ := fun hy₁ ↦ Set.disjoint_left.mp hdisj hy₁ hy
  have hmem : y ∈ (ω.pts \ S₁) ∩ (⋃ a ∈ S₁, Metric.closedBall a R) :=
    ⟨⟨hS₂.1 hy, hynot⟩,
      mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hle)⟩⟩
  rw [hS₁.2.2.2] at hmem
  exact hmem

end IsolatedSubclusters

end Papers.arxiv_2310_00350
