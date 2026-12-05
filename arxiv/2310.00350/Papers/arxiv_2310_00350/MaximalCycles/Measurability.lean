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

public import Papers.arxiv_2310_00350.Persistence
public import Papers.arxiv_2310_00350.TorusGeometry

/-!
# Maximal $\pi$-Value on the Flat Torus: Canonical Definition and Measurability

Defines the maximal multiplicative persistence `torusKClusterMaxPi` ($\Pi^{(k)}_{\max}$) for the
complete flat-torus distance-weighted graph on a finite point configuration
`ω : PointConfig (FlatTorus d)`, establishes its nonnegativity, vanishing for $k \le 1$, tuple-
and window-Finset equivalences, and proves full Borel measurability `measurable_torusKClusterMaxPi`
for all $d, k \in \mathbb{N}$ via a rational-grid characterization in terms of
`kClusterPersistentBetti` (`main.tex` Section 6.3, line 568).

## Main declarations

- `Papers.arxiv_2310_00350.torusTupleDistWeight`,
  `Papers.arxiv_2310_00350.torusTupleDistWeight_mk`: pairwise flat-torus distance weights on
  any finite indexed vertex set.
- `Papers.arxiv_2310_00350.torusKClusterMaxPi`,
  `Papers.arxiv_2310_00350.torusKClusterMaxPi_def`,
  `Papers.arxiv_2310_00350.torusKClusterMaxPi_nonneg`,
  `Papers.arxiv_2310_00350.kClusterMaxPi_eq_zero_of_le_one`,
  `Papers.arxiv_2310_00350.torusKClusterMaxPi_eq_zero_of_le_one`,
  `Papers.arxiv_2310_00350.torusKClusterMaxPi_eq_tuple`,
  `Papers.arxiv_2310_00350.torusKClusterMaxPi_eq_windowFinset`:
  canonical definition and basic invariance properties of $\Pi^{(k)}_{\max}$.
- `Papers.arxiv_2310_00350.measurable_torusKClusterMaxPi`:
  Borel measurability of `torusKClusterMaxPi d k` on `PointConfig (FlatTorus d)`.

## Source correspondence

- `main.tex` Section 6.3 (lines 558–573): definition and measurability of $\Pi^{(k)}_{\max}$
  on $\mathbb{T}^d$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Function MeasureTheory Metric ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

section TorusKClusterMaxPi

/-- Pairwise flat-torus distance weight on any index type `V` mapped into `FlatTorus d`. -/
noncomputable def torusTupleDistWeight {d : ℕ} {V : Type*} (f : V → FlatTorus d) :
    Sym2 V → ℝ≥0 :=
  Sym2.lift ⟨fun u v ↦ ⟨dist (f u) (f v), dist_nonneg⟩,
    fun u v ↦ Subtype.ext (dist_comm (f u) (f v))⟩

/-- Evaluation of `torusTupleDistWeight` on `s(u, v)`. -/
@[simp]
theorem torusTupleDistWeight_mk {d : ℕ} {V : Type*} (f : V → FlatTorus d) (u v : V) :
    (torusTupleDistWeight f s(u, v) : ℝ) = dist (f u) (f v) := by
  rfl

/-- Maximal multiplicative persistence $\Pi^{(k)}_{\max}$ in the $k$-cluster persistence diagram
of the complete flat-torus distance-weighted graph on `ω : PointConfig (FlatTorus d)`
(`main.tex:568`). -/
noncomputable def torusKClusterMaxPi (d k : ℕ) (ω : PointConfig (FlatTorus d)) : ℝ :=
  @kClusterMaxPi ω.pts (torusConfig_pts_finite ω).fintype ⊤ (torusDistWeight ω) k

/-- Definitional equality for `torusKClusterMaxPi`. -/
theorem torusKClusterMaxPi_def (d k : ℕ) (ω : PointConfig (FlatTorus d)) :
    torusKClusterMaxPi d k ω =
      @kClusterMaxPi ω.pts (torusConfig_pts_finite ω).fintype ⊤ (torusDistWeight ω) k := by
  rfl

/-- `torusKClusterMaxPi` is always nonnegative. -/
theorem torusKClusterMaxPi_nonneg (d k : ℕ) (ω : PointConfig (FlatTorus d)) :
    0 ≤ torusKClusterMaxPi d k ω := by
  let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
  exact kClusterMaxPi_nonneg (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k

/-- For `k ≤ 1`, every bar in `kClusterDiagram G W k` has birth time `0`, so
`kClusterMaxPi G W k = 0`. -/
theorem kClusterMaxPi_eq_zero_of_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (W : Sym2 V → ℝ≥0) {k : ℕ} (hk : k ≤ 1) : kClusterMaxPi G W k = 0 := by
  refine le_antisymm ?_ (kClusterMaxPi_nonneg G W k)
  refine kClusterMaxPi_le_of_forall_mem le_rfl fun p hp hp1 ↦ ?_
  exfalso
  have hact (r s : ℝ≥0) : kClusterActiveComponents G W k r s = Set.univ := by
    ext C
    simp only [mem_kClusterActiveComponents_iff, Set.mem_univ, iff_true]
    exact C.ind fun v ↦ ⟨v, rfl, hk.trans (one_le_clusterSize G W r v)⟩
  have hbetti_indep (r s : ℝ≥0) (hrs : r ≤ s) :
      kClusterPersistentBetti G W k r s hrs =
        (Set.univ : Set (standardSublevel G W s).ConnectedComponent).ncard := by
    rw [kClusterPersistentBetti_eq_ncard_activeComponents, hact]
  have hp_lt : p.1 < p.2 := lt_of_mem_kClusterDiagram hp
  have h0 : (0 : ℝ≥0) ≤ p.1 := zero_le
  have hcnt := card_kClusterDiagram_Ioc_Ioc G W k h0 le_rfl hp_lt.le
  rw [hbetti_indep p.1 p.1 le_rfl, hbetti_indep 0 p.1 h0,
    hbetti_indep p.1 p.2 hp_lt.le, hbetti_indep 0 p.2 (h0.trans hp_lt.le),
    Nat.sub_self, Nat.sub_self, Nat.sub_self] at hcnt
  have hpos : 0 < (kClusterDiagram G W k).countP
      (fun q ↦ (0 : ℝ≥0) < q.1 ∧ q.1 ≤ p.1 ∧ p.1 < q.2 ∧ q.2 ≤ p.2) :=
    Multiset.countP_pos.mpr ⟨p, hp, hp1, le_rfl, hp_lt, le_rfl⟩
  omega

/-- For `k ≤ 1`, `torusKClusterMaxPi d k ω = 0`. -/
theorem torusKClusterMaxPi_eq_zero_of_le_one (d : ℕ) {k : ℕ} (hk : k ≤ 1)
    (ω : PointConfig (FlatTorus d)) : torusKClusterMaxPi d k ω = 0 := by
  let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
  exact kClusterMaxPi_eq_zero_of_le_one (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) hk

/-- Tuple-level invariance: any bijective enumeration `x : Fin m → FlatTorus d` of `ω.pts`
computes `torusKClusterMaxPi d k ω`. -/
theorem torusKClusterMaxPi_eq_tuple {d m k : ℕ} {ω : PointConfig (FlatTorus d)}
    {x : Fin m → FlatTorus d} (hinj : Injective x) (hrange : Set.range x = ω.pts) :
    torusKClusterMaxPi d k ω =
      kClusterMaxPi (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k := by
  let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
  have hinv_ex (u : ω.pts) : ∃ i : Fin m, x i = u.1 := mem_range.mp (hrange.symm ▸ u.2)
  let e : ω.pts ≃ Fin m :=
    { toFun := fun u ↦ (hinv_ex u).choose
      invFun := fun i ↦ ⟨x i, hrange ▸ mem_range_self i⟩
      left_inv := fun u ↦ Subtype.ext (hinv_ex u).choose_spec
      right_inv := fun i ↦ hinj (hinv_ex ⟨x i, hrange ▸ mem_range_self i⟩).choose_spec }
  refine kClusterMaxPi_congr_equiv e
    (fun u v ↦ by simp only [SimpleGraph.top_adj]; exact e.injective.ne_iff.symm)
    (fun u v _ ↦ ?_) k
  apply NNReal.coe_injective
  rw [torusDistWeight_mk, torusTupleDistWeight_mk]
  change dist u.1 v.1 = dist (x (hinv_ex u).choose) (x (hinv_ex v).choose)
  rw [(hinv_ex u).choose_spec, (hinv_ex v).choose_spec]

/-- Equivalence with the `windowFinset` representation over `Set.univ`. -/
theorem torusKClusterMaxPi_eq_windowFinset (d k : ℕ) (ω : PointConfig (FlatTorus d)) :
    torusKClusterMaxPi d k ω =
      kClusterMaxPi (⊤ : SimpleGraph (ω.windowFinset isCompact_univ.isBounded))
        (torusTupleDistWeight (Subtype.val : ω.windowFinset isCompact_univ.isBounded → FlatTorus d))
        k := by
  let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
  let e : ω.pts ≃ ω.windowFinset isCompact_univ.isBounded :=
    { toFun := fun u ↦ ⟨u.1, (PointConfig.mem_windowFinset _ _).mpr ⟨u.2, mem_univ u.1⟩⟩
      invFun := fun u ↦ ⟨u.1, ((PointConfig.mem_windowFinset _ _).mp u.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine kClusterMaxPi_congr_equiv e
    (fun u v ↦ by simp only [SimpleGraph.top_adj]; exact e.injective.ne_iff.symm)
    (fun u v _ ↦ by
      apply NNReal.coe_injective
      rw [torusDistWeight_mk, torusTupleDistWeight_mk]
      rfl) k

private lemma measurable_torusTupleBetti {d : ℕ} (m k : ℕ) (r s : ℝ≥0) (hrs : r ≤ s) :
    Measurable fun x : Fin m → FlatTorus d ↦
      kClusterPersistentBetti (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k r s hrs := by
  classical
  have hbetti (x : Fin m → FlatTorus d) :
      kClusterPersistentBetti (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k r s hrs =
        ({C : (SimpleGraph.geometricGraph x (s : ℝ)).ConnectedComponent |
          ∃ v : Fin m, (SimpleGraph.geometricGraph x (s : ℝ)).connectedComponentMk v = C ∧
            k ≤ ((SimpleGraph.geometricGraph x (r : ℝ)).connectedComponentMk v).supp.ncard}).ncard
        := by
    rw [kClusterPersistentBetti_eq_ncard_activeComponents, kClusterActiveComponents_def]
    have hstd (t : ℝ≥0) : standardSublevel (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) t =
        SimpleGraph.geometricGraph x (t : ℝ) := by
      ext i j
      simp only [standardSublevel_adj, SimpleGraph.top_adj, SimpleGraph.geometricGraph_adj]
      exact and_congr_right fun _ ↦ NNReal.coe_le_coe.symm
    have hsz (v : Fin m) :
        clusterSize (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) r v =
          ((SimpleGraph.geometricGraph x (r : ℝ)).connectedComponentMk v).supp.ncard := by
      rw [clusterSize_eq_ncard_supp, hstd r]
    exact ncard_activeComponents_congr_graph (hstd s) fun v ↦ by rw [hsz v]
  let Φ (G₁ G₂ : SimpleGraph (Fin m)) : ℕ :=
    ({C : G₂.ConnectedComponent |
      ∃ v : Fin m, G₂.connectedComponentMk v = C ∧
        k ≤ (G₁.connectedComponentMk v).supp.ncard}).ncard
  have hpair_meas (G₁ G₂ : SimpleGraph (Fin m)) :
      MeasurableSet {x : Fin m → FlatTorus d |
        SimpleGraph.geometricGraph x (r : ℝ) = G₁ ∧
        SimpleGraph.geometricGraph x (s : ℝ) = G₂} :=
    (measurableSet_geometricGraph_invariant (S := FlatTorus d) m (r : ℝ) (· = G₁)).inter
      (measurableSet_geometricGraph_invariant (S := FlatTorus d) m (s : ℝ) (· = G₂))
  intro A _
  have hpre : (fun x : Fin m → FlatTorus d ↦
      kClusterPersistentBetti (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k r s hrs) ⁻¹' A =
      ⋃ G₁ : SimpleGraph (Fin m), ⋃ G₂ : SimpleGraph (Fin m),
        if Φ G₁ G₂ ∈ A then
          {x : Fin m → FlatTorus d |
            SimpleGraph.geometricGraph x (r : ℝ) = G₁ ∧
            SimpleGraph.geometricGraph x (s : ℝ) = G₂}
        else ∅ := by
    ext x
    simp only [mem_preimage, mem_iUnion, hbetti x]
    constructor
    · intro hx
      exact ⟨SimpleGraph.geometricGraph x (r : ℝ), SimpleGraph.geometricGraph x (s : ℝ), by
        simpa [Φ] using hx⟩
    · rintro ⟨G₁, G₂, hG⟩
      by_cases hA : Φ G₁ G₂ ∈ A
      · simp only [hA, ↓reduceIte, mem_ofPred_eq] at hG
        rcases hG with ⟨rfl, rfl⟩
        exact hA
      · simp [hA] at hG
  rw [hpre]
  refine MeasurableSet.iUnion fun G₁ ↦ MeasurableSet.iUnion fun G₂ ↦ ?_
  split_ifs
  · exact hpair_meas G₁ G₂
  · exact MeasurableSet.empty

private lemma c_lt_kClusterMaxPi_iff_rat {d m k : ℕ} (hk : 2 ≤ k) {x : Fin m → FlatTorus d}
    (hinj : Injective x) {c : ℝ} (hc : 0 ≤ c) :
    c < kClusterMaxPi (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k ↔
      ∃ q₁ q₂ : ℚ, ∃ (h₁ : (0 : ℚ) < q₁) (h₁₂ : q₁ ≤ q₂),
        c < (q₂ : ℝ) / (q₁ : ℝ) ∧
        2 ≤ kClusterPersistentBetti (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k
              ⟨(q₁ : ℝ), by exact_mod_cast h₁.le⟩
              ⟨(q₂ : ℝ), by exact_mod_cast (h₁.le.trans h₁₂)⟩
              (Subtype.mk_le_mk.mpr (by exact_mod_cast h₁₂)) := by
  have hW : ∀ u v : Fin m, (⊤ : SimpleGraph (Fin m)).Adj u v →
      0 < torusTupleDistWeight x s(u, v) := by
    intro u v huv
    rw [← NNReal.coe_lt_coe, NNReal.coe_zero, torusTupleDistWeight_mk]
    exact dist_pos.mpr fun h ↦ (by simpa using huv : u ≠ v) (hinj h)
  constructor
  · intro hlt
    have hex : ∃ p ∈ kClusterDiagram (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k,
        0 < p.1 ∧ c < (p.2 : ℝ) / (p.1 : ℝ) := by
      by_contra h
      push Not at h
      exact hlt.not_ge (kClusterMaxPi_le_of_forall_mem hc h)
    obtain ⟨p, hp, hp1, hcp⟩ := hex
    have hp_lt : p.1 < p.2 := lt_of_mem_kClusterDiagram hp
    set a : ℝ := (p.1 : ℝ)
    set b : ℝ := (p.2 : ℝ)
    have ha_pos : 0 < a := NNReal.coe_pos.mpr hp1
    have hab : a < b := NNReal.coe_lt_coe.mpr hp_lt
    have hca_lt_b : c * a < b := (lt_div_iff₀ ha_pos).mp hcp
    set η : ℝ := min ((b - a) / 3) ((b - c * a) / (2 * (c + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hη_le1 : η ≤ (b - a) / 3 := min_le_left _ _
    have hη_le2 : η ≤ (b - c * a) / (2 * (c + 1)) := min_le_right _ _
    have hη_mul : (c + 1) * η ≤ (b - c * a) / 2 := by
      have h1 : η * (2 * (c + 1)) ≤ b - c * a :=
        (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (c + 1))).mp hη_le2
      linarith
    have hη_le_half : η ≤ (b - c * a) / 2 := by nlinarith
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show a < a + η by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show b - η < b by linarith)
    have hq₁_pos : (0 : ℚ) < q₁ := by exact_mod_cast ha_pos.trans hq₁_lo
    have hq₁_lt_q₂ : (q₁ : ℝ) < (q₂ : ℝ) := by linarith
    have hq₁₂ : q₁ ≤ q₂ := by exact_mod_cast hq₁_lt_q₂.le
    let r₁ : ℝ≥0 := ⟨(q₁ : ℝ), by exact_mod_cast hq₁_pos.le⟩
    let r₂ : ℝ≥0 := ⟨(q₂ : ℝ), by exact_mod_cast (hq₁_pos.le.trans hq₁₂)⟩
    have hr₁₂ : r₁ ≤ r₂ := Subtype.mk_le_mk.mpr (by exact_mod_cast hq₁₂)
    have hcq : c < (q₂ : ℝ) / (q₁ : ℝ) := by
      rw [lt_div_iff₀ (show (0 : ℝ) < (q₁ : ℝ) by exact_mod_cast hq₁_pos)]
      nlinarith
    have hp1_le : p.1 ≤ r₁ := NNReal.coe_le_coe.mp hq₁_lo.le
    have hr2_lt : r₂ < p.2 := NNReal.coe_lt_coe.mp hq₂_hi
    have hcnt_pos :
        1 ≤ (kClusterDiagram (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k).countP
          (fun q ↦ q.1 ≤ r₁ ∧ r₂ < q.2) :=
      Nat.succ_le_of_lt (Multiset.countP_pos.mpr ⟨p, hp, hp1_le, hr2_lt⟩)
    have hinf_pos : 1 ≤ kClusterInfiniteBars (⊤ : SimpleGraph (Fin m))
        (torusTupleDistWeight x) k r₁ := by
      have hexv : ∃ v : Fin m, k ≤ clusterSize (⊤ : SimpleGraph (Fin m))
          (torusTupleDistWeight x) r₁ v := by
        by_contra hno
        push Not at hno
        exact (lt_fst_of_mem_kClusterDiagram hno hp).not_ge hp1_le
      obtain ⟨v, hv⟩ := hexv
      rw [kClusterInfiniteBars_def]
      exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
        ⟨(⊤ : SimpleGraph (Fin m)).connectedComponentMk v, v, rfl, hv⟩)
    have hbet := card_kClusterDiagram_Iic_Ioi_add_infiniteBars (⊤ : SimpleGraph (Fin m))
      (torusTupleDistWeight x) k hr₁₂
    refine ⟨q₁, q₂, hq₁_pos, hq₁₂, hcq, ?_⟩
    change 2 ≤ kClusterPersistentBetti (⊤ : SimpleGraph (Fin m))
      (torusTupleDistWeight x) k r₁ r₂ hr₁₂
    omega
  · rintro ⟨q₁, q₂, h₁, h₁₂, hcq, hbet⟩
    let r₁ : ℝ≥0 := ⟨(q₁ : ℝ), by exact_mod_cast h₁.le⟩
    let r₂ : ℝ≥0 := ⟨(q₂ : ℝ), by exact_mod_cast (h₁.le.trans h₁₂)⟩
    have hr₁₂ : r₁ ≤ r₂ := Subtype.mk_le_mk.mpr (by exact_mod_cast h₁₂)
    have hbet' : 2 ≤ kClusterPersistentBetti (⊤ : SimpleGraph (Fin m))
        (torusTupleDistWeight x) k r₁ r₂ hr₁₂ := hbet
    have hm_pos : 0 < m := by
      have hcard := kClusterPersistentBetti_le_card (⊤ : SimpleGraph (Fin m))
        (torusTupleDistWeight x) k hr₁₂
      rw [Fintype.card_fin] at hcard
      omega
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    have hdiv := div_le_kClusterMaxPi_of_pos_weight hk hW hr₁₂ SimpleGraph.connected_top hbet'
    exact hcq.trans_le hdiv

/-- Borel measurability of `torusKClusterMaxPi d k` on `PointConfig (FlatTorus d)` for all
`d, k : ℕ`. -/
theorem measurable_torusKClusterMaxPi (d k : ℕ) :
    Measurable (torusKClusterMaxPi d k) := by
  by_cases hk : k ≤ 1
  · have heq : torusKClusterMaxPi d k = fun _ ↦ (0 : ℝ) :=
      funext fun ω ↦ torusKClusterMaxPi_eq_zero_of_le_one d hk ω
    rw [heq]
    exact measurable_const
  · have hk2 : 2 ≤ k := by omega
    refine measurable_of_finGraphInvariant_torus fun m ↦ ?_
    let S_inj : Set (Fin m → FlatTorus d) := {x | Injective x}
    have hS_inj : MeasurableSet S_inj := by
      have heq : S_inj = ⋂ i : Fin m, ⋂ j : Fin m,
          {x : Fin m → FlatTorus d | i ≠ j → x i ≠ x j} := by
        ext x
        simp only [S_inj, mem_ofPred_eq, mem_iInter, Injective]
        exact ⟨fun h i j hij hxy ↦ hij (h hxy), fun h i j hxy ↦ by_contra fun hij ↦ h i j hij hxy⟩
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      refine MeasurableSet.imp (MeasurableSet.const (i ≠ j)) ?_
      have hne : {x : Fin m → FlatTorus d | x i ≠ x j} =
          {x : Fin m → FlatTorus d | 0 < dist (x i) (x j)} := by
        ext x; simp [dist_pos]
      rw [hne]
      exact measurableSet_lt measurable_const
        ((continuous_apply i).dist (continuous_apply j)).measurable
    let f : (Fin m → FlatTorus d) → ℝ :=
      S_inj.indicator (fun x ↦ kClusterMaxPi (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k)
    have hf_nonneg (x : Fin m → FlatTorus d) : 0 ≤ f x := by
      dsimp only [f]
      by_cases hx : x ∈ S_inj
      · rw [indicator_of_mem hx]; exact kClusterMaxPi_nonneg _ _ _
      · rw [indicator_of_notMem hx]
    have hf_meas : Measurable f := by
      refine measurable_of_Ioi fun c ↦ ?_
      by_cases hc : c < 0
      · have heq : f ⁻¹' Set.Ioi c = Set.univ := by
          ext x
          simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
          exact hc.trans_le (hf_nonneg x)
        rw [heq]
        exact MeasurableSet.univ
      · push Not at hc
        have heq : f ⁻¹' Set.Ioi c = S_inj ∩
            ⋃ q₁ : ℚ, ⋃ q₂ : ℚ, ⋃ h₁ : (0 : ℚ) < q₁, ⋃ h₁₂ : q₁ ≤ q₂,
              if c < (q₂ : ℝ) / (q₁ : ℝ) then
                {x : Fin m → FlatTorus d |
                  2 ≤ kClusterPersistentBetti (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k
                    ⟨(q₁ : ℝ), by exact_mod_cast h₁.le⟩
                    ⟨(q₂ : ℝ), by exact_mod_cast (h₁.le.trans h₁₂)⟩
                    (Subtype.mk_le_mk.mpr (by exact_mod_cast h₁₂))}
              else ∅ := by
          ext x
          simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_iUnion]
          constructor
          · intro hfx
            dsimp only [f] at hfx
            have hx : x ∈ S_inj := by
              by_contra hnot
              rw [indicator_of_notMem hnot] at hfx
              linarith
            rw [indicator_of_mem hx] at hfx
            obtain ⟨q₁, q₂, h₁, h₁₂, hcq, hbet⟩ := (c_lt_kClusterMaxPi_iff_rat hk2 hx hc).mp hfx
            exact ⟨hx, q₁, q₂, h₁, h₁₂, by simpa [hcq] using hbet⟩
          · rintro ⟨hx, q₁, q₂, h₁, h₁₂, hmem⟩
            dsimp only [f]
            rw [indicator_of_mem hx]
            by_cases hcq : c < (q₂ : ℝ) / (q₁ : ℝ)
            · simp only [hcq, ↓reduceIte, mem_ofPred_eq] at hmem
              exact (c_lt_kClusterMaxPi_iff_rat hk2 hx hc).mpr ⟨q₁, q₂, h₁, h₁₂, hcq, hmem⟩
            · simp [hcq] at hmem
        rw [heq]
        refine hS_inj.inter (MeasurableSet.iUnion fun q₁ ↦ MeasurableSet.iUnion fun q₂ ↦
          MeasurableSet.iUnion fun h₁ ↦ MeasurableSet.iUnion fun h₁₂ ↦ ?_)
        split_ifs
        · exact measurableSet_le measurable_const
            (measurable_torusTupleBetti m k ⟨(q₁ : ℝ), by exact_mod_cast h₁.le⟩
              ⟨(q₂ : ℝ), by exact_mod_cast (h₁.le.trans h₁₂)⟩
              (Subtype.mk_le_mk.mpr (by exact_mod_cast h₁₂)))
        · exact MeasurableSet.empty
    refine ⟨f, hf_meas, fun ω x _ hinj hrange ↦ ?_⟩
    rw [show f x = kClusterMaxPi (⊤ : SimpleGraph (Fin m)) (torusTupleDistWeight x) k from
      indicator_of_mem hinj _, torusKClusterMaxPi_eq_tuple hinj hrange]

end TorusKClusterMaxPi

end Papers.arxiv_2310_00350
