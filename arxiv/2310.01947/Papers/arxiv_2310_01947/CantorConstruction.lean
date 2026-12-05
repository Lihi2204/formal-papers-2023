module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_01947.MassDistribution
public import Papers.arxiv_2310_01947.TGILemma

/-!
# Inductive Cantor Set $\mathcal{D}(B)$ and Mass Distribution $\mu$

Formalization of Subsections 5.1 and 5.2 of `arXiv:2310.01947v1`
(`compiler.tex`): the inductive Cantor tree $(E_n)$, child families
$T_{G_n, I(k)}$, nested surviving cubes $I(k) \subseteq B_k(\tau)$, strictly increasing thresholds
$G_n$ satisfying $w(k) / \lambda_d(B_k(\tau)) \le r(B_j(\tau))^{-\varepsilon}$,
the limit set $\mathcal{D}(B) \subseteq D_d(\psi_\tau, c_N \psi_\tau) \cap B$, and the
probability Borel measure $\mu$ supported on $\mathcal{D}(B)$ via Falconer's Proposition 1.7.

## Main declarations

- `cantorLayerIds`, `cantorLayerWt`, `cantorLayerChildIds`, `cantorLayerThreshold`,
  `cantorSetD`, `cantorMeasureD`: the Cantor tree $(E_n)$, limit set $\mathcal{D}(B)$, and
  Borel mass distribution $\mu$.
- `cantorSetD_eq_iInter`, `isCompact_cantorSetD`, `nonempty_cantorSetD`,
  `cantorSetD_subset_initCube`, `cantorSetD_subset_ball`,
  `exists_closedBall_superset_cantorSetD`, `cantorSetD_subset_prunedCantorSet`,
  `cantorSetD_subset_wellApproxCubeOf`, `cantorSetD_subset_diffApproxCube`: structural and
  Diophantine inclusions for $\mathcal{D}(B)$.
- `cantorMeasureD_cantorSetD_eq_one`, `cantorMeasureD_compl_eq_zero`,
  `cantorMeasureD_ball_root_eq_one`, `cantorMeasureD_ball_eq`,
  `cantorMeasureD_le_sum_of_subset`, `cantorMeasureD_eq_zero_of_disjoint`: measure API for $\mu$.
- `cantorLayerIds_zero`, `cantorLayerIds_one`, `cantorLayerWt_zero`, `cantorLayerIds_nonempty`,
  `cantorLayerWt_pos`, `cantorLayerIds_den_ge`, `cantorLayerIds_leadTauRadius_le`,
  `cantorLayerIds_disj`, `cantorLayerChildIds_nonempty`, `cantorLayerChildIds_subset_succ`,
  `cantorLayerIds_succ_exists_unique_parent`, `cantorLayerChildIds_subset_parent_ball`,
  `cantorLayerChildIds_disj`, `cantorLayerChildIds_four_tau`, `cantorLayerWt_succ_eq`,
  `cantorLayer_sum_vol_zero_ge`, `cantorLayer_sum_vol_succ_ge`, `cantorLayer_nesting_vol_le`,
  `cantorLayer_nestedCube_vol_pos`, `cantorLayer_eps_bound`, `cantorLayerThreshold_strictMono`:
  layer-recursion and growth API for Lemma 8.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`), Section `\label{cD(B)}`
(lines 939–1051):
- Subsection 5.1 (lines 939–1025): `cantorLayerIds`, `cantorLayerChildIds`,
  `cantorLayerThreshold`, `cantorSetD`, `cantorSetD_eq_iInter`, `cantorSetD_subset_prunedCantorSet`,
  `cantorSetD_subset_wellApproxCubeOf`, `cantorSetD_subset_diffApproxCube`.
- Subsection 5.2 (lines 1029–1051): `cantorLayerWt`, `cantorMeasureD`,
  `cantorMeasureD_cantorSetD_eq_one`, `cantorMeasureD_ball_eq`,
  `cantorMeasureD_le_sum_of_subset`.

-/

public section

namespace Papers.arxiv_2310_01947

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Inductive Construction of the Cantor Tree $(E_n)$, Limit Set $\mathcal{D}(B)$, and
Borel Measure $\mu$ -/

section CantorTreeConstruction

private lemma two_le_pow_of_two_le' {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) : 2 ≤ M ^ d := by
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ M ^ 1 := Nat.pow_le_pow_left hM 1
    _ ≤ M ^ d := Nat.pow_le_pow_right (by omega) hd

private def CantorTreeHyp (d t M u : ℕ) (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ C_dens ε : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) : Prop :=
  1 ≤ d ∧ 0 < t ∧ d.factorial < t ^ d ∧ 2 ≤ M ∧ 3 < u ∧ (d : ℝ)⁻¹ < τ ∧
    0 < C_dens ∧ 0 < ε ∧ idx₀ ∈ survivingCubes d t M u τ 1 ∧
    gridCube t M (pruningLayer d u τ 1) idx₀ ⊆ Metric.ball x₀ r₀ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ idx ∈ survivingCubes d t M u τ n,
      ENNReal.ofReal C_dens * volume (gridCube t M (pruningLayer d u τ n) idx) ≤
        volume (gridCube t M (pruningLayer d u τ n) idx ∩ prunedCantorSet d t M u τ)

private noncomputable def treeOpen {d : ℕ} (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ : ℝ)
    (e : ℕ → (Fin d → ℤ) × ℕ) : ℕ × ℕ → Set (Fin d → ℝ)
  | (0, _) => Metric.ball x₀ r₀
  | (_ + 1, i) => leadTauBall τ e i

private noncomputable def treeCompact {d : ℕ} (t M u : ℕ) (τ : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1)))
    (e : ℕ → (Fin d → ℤ) × ℕ) : ℕ × ℕ → Set (Fin d → ℝ)
  | (0, _) => gridCube t M (pruningLayer d u τ 1) idx₀
  | (_ + 1, i) => leadNestedCube d t M u τ e i

private structure CantorLayer (d t M u : ℕ) (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ C_dens ε : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) (n : ℕ) where
  ids : Finset ℕ
  wt : ℕ → ℝ
  G : ℕ
  childIds : ℕ → Finset ℕ
  ids_nonempty : ids.Nonempty
  ids_den_ge : ∀ k ∈ ids, n = 0 ∨ (M ^ d) ^ (n + 1) ≤ (leadEnum d t M u τ k).2
  wt_pos : ∀ k ∈ ids, 0 < wt k
  disj : (ids : Set ℕ).PairwiseDisjoint (fun k ↦ treeOpen τ x₀ r₀ (leadEnum d t M u τ) (n, k))
  childIds_nonempty : ∀ k ∈ ids, (childIds k).Nonempty
  childIds_ge : ∀ k ∈ ids, ∀ j ∈ childIds k, G ≤ j
  childIds_disj : ∀ k ∈ ids,
    (childIds k : Set ℕ).PairwiseDisjoint (leadBigBall (leadEnum d t M u τ))
  childIds_sub : ∀ k ∈ ids, ∀ j ∈ childIds k,
    leadBigBall (leadEnum d t M u τ) j ⊆ treeCompact t M u τ idx₀ (leadEnum d t M u τ) (n, k)
  childIds_tgi : ∀ k ∈ ids,
    ENNReal.ofReal (tgiConst d C_dens) *
        volume (treeCompact t M u τ idx₀ (leadEnum d t M u τ) (n, k)) ≤
      volume (⋃ j ∈ childIds k, leadBigBall (leadEnum d t M u τ) j)
  G_four_tau : ∀ j ≥ G,
    4 * leadTauRadius τ (leadEnum d t M u τ) j ≤ leadBigRadius d (leadEnum d t M u τ) j
  G_den_ge : ∀ j ≥ G, (M ^ d) ^ (n + 2) ≤ (leadEnum d t M u τ j).2
  G_eps_bound : ∀ k ∈ ids, ∀ j ≥ G,
    n = 0 ∨ wt k / (2 * leadTauRadius τ (leadEnum d t M u τ) k) ^ d ≤
      (leadTauRadius τ (leadEnum d t M u τ) j) ^ (-ε)

section LayerRecursion

variable {d t M u : ℕ} {τ : ℝ} {x₀ : Fin d → ℝ} {r₀ C_dens ε : ℝ}
  {idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))}

private lemma cantorTreeHyp_prunedCantorSet_nonempty
    (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    (prunedCantorSet d t M u τ).Nonempty := by
  have ⟨_, ht, _, hM, _, _, hC, _, hidx₀, _, hdens⟩ := h
  have hpos : 0 < volume (gridCube t M (pruningLayer d u τ 1) idx₀ ∩
      prunedCantorSet d t M u τ) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hC).ne'
      (volume_gridCube_pos ht (by omega) _ idx₀).ne') (hdens 1 le_rfl idx₀ hidx₀)
  have hne : (gridCube t M (pruningLayer d u τ 1) idx₀ ∩ prunedCantorSet d t M u τ).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun hempty ↦ by simp [hempty] at hpos
  exact hne.mono Set.inter_subset_right

private lemma cantorTreeHyp_r₀_pos (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) : 0 < r₀ := by
  obtain ⟨y, hy⟩ := nonempty_gridCube t M (pruningLayer d u τ 1) idx₀
  exact dist_nonneg.trans_lt (Metric.mem_ball.1 (h.2.2.2.2.2.2.2.2.2.1 hy))

private lemma leadTauBall_subset_leadBigBall_of_four_le {e : ℕ → (Fin d → ℤ) × ℕ} {i : ℕ}
    (hq : 0 < (e i).2) (h4 : 4 * leadTauRadius τ e i ≤ leadBigRadius d e i) :
    leadTauBall τ e i ⊆ leadBigBall e i := by
  have hr := leadTauRadius_pos τ hq
  rw [leadTauBall_def, leadBigBall_def]
  exact Metric.ball_subset_ball (by linarith)

private lemma exists_tgi_cube_nonempty (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀)
    {m : ℕ} (hm : 1 ≤ m) {idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ m))}
    (hidx : idx ∈ survivingCubes d t M u τ m) (G : ℕ) :
    ∃ T : Finset ℕ, T.Nonempty ∧ (∀ j ∈ T, G ≤ j) ∧
      (T : Set ℕ).PairwiseDisjoint (leadBigBall (leadEnum d t M u τ)) ∧
      (∀ j ∈ T, leadBigBall (leadEnum d t M u τ) j ⊆ gridCube t M (pruningLayer d u τ m) idx) ∧
      ENNReal.ofReal (tgiConst d C_dens) * volume (gridCube t M (pruningLayer d u τ m) idx) ≤
        volume (⋃ j ∈ T, leadBigBall (leadEnum d t M u τ) j) := by
  have ⟨hd, ht, ht_fac, hM, hu, hτ, hC, _, _, _, hdens⟩ := h
  have hne := cantorTreeHyp_prunedCantorSet_nonempty h
  have he_inj := leadEnum_injective hd ht ht_fac hM hu hτ hne
  have he_range := range_leadEnum hd ht ht_fac hM hu hτ hne
  have hr_tend := tendsto_leadBigRadius_zero ht (by omega) he_inj he_range
  have hbig_eq : leadBigBall (leadEnum d t M u τ) = fun i ↦
      Metric.ball (leadCenter (leadEnum d t M u τ) i) (leadBigRadius d (leadEnum d t M u τ) i) :=
    funext fun i ↦ leadBigBall_def _ i
  have hmeas : ∀ k : ℕ, 1 ≤ k → ∀ idx' ∈ survivingCubes d t M u τ k,
      ENNReal.ofReal C_dens * volume (gridCube t M (pruningLayer d u τ k) idx') ≤
        volume (gridCube t M (pruningLayer d u τ k) idx' ∩
          limsup (fun i ↦ Metric.ball (leadCenter (leadEnum d t M u τ) i)
            (leadBigRadius d (leadEnum d t M u τ) i)) atTop) :=
    fun k hk idx' hidx' ↦ by
      rw [← hbig_eq]
      exact limsup_leadBigBall_density hd ht ht_fac hM hu hτ he_range (hdens k hk idx' hidx')
  obtain ⟨T, hT_ge, hT_disj, hT_open, hT_vol⟩ := tgi_lemma ht (by omega)
    (leadCenter (leadEnum d t M u τ)) (leadBigRadius d (leadEnum d t M u τ)) hr_tend hC hmeas
    hm hidx G
  have hT_ne : T.Nonempty := by
    by_contra hT_empty
    rw [Finset.not_nonempty_iff_eq_empty.1 hT_empty] at hT_vol
    have hpos : 0 < ENNReal.ofReal (tgiConst d C_dens) *
        volume (gridCube t M (pruningLayer d u τ m) idx) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.2 (tgiConst_pos d hC)).ne'
        (volume_gridCube_pos ht (by omega) _ idx).ne'
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measure_empty,
      nonpos_iff_eq_zero] at hT_vol
    exact hpos.ne' hT_vol
  rw [hbig_eq]
  exact ⟨T, hT_ne, fun j hj ↦ (hT_ge j hj).1, hT_disj,
    fun j hj ↦ (hT_open j hj).trans (gridOpenCube_subset_gridCube _ _ _ _), hT_vol⟩

private noncomputable def cantorLayerZero (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    { L : CantorLayer d t M u τ x₀ r₀ C_dens ε idx₀ 0 // L.ids = {0} ∧ L.wt 0 = 1 } := by
  have hne := cantorTreeHyp_prunedCantorSet_nonempty h
  have ⟨hd, ht, ht_fac, hM, hu, hτ, _, _, hidx₀, _, _⟩ := h
  have he_inj := leadEnum_injective hd ht ht_fac hM hu hτ hne
  have he_range := range_leadEnum hd ht ht_fac hM hu hτ hne
  have hG_ev : ∀ᶠ j in atTop,
      4 * leadTauRadius τ (leadEnum d t M u τ) j ≤ leadBigRadius d (leadEnum d t M u τ) j ∧
      (M ^ d) ^ 2 ≤ (leadEnum d t M u τ j).2 :=
    (eventually_four_mul_leadTauRadius_le ht (by omega) hτ he_inj he_range).and
      ((tendsto_leadDen_atTop ht (by omega) he_inj he_range).eventually
        (Filter.eventually_ge_atTop ((M ^ d) ^ 2)))
  let G₀ : ℕ := Classical.choose (Filter.eventually_atTop.1 hG_ev)
  have hG₀ := Classical.choose_spec (Filter.eventually_atTop.1 hG_ev)
  have hT_ex := exists_tgi_cube_nonempty h le_rfl hidx₀ G₀
  let T₀ : Finset ℕ := Classical.choose hT_ex
  have hT₀ := Classical.choose_spec hT_ex
  exact ⟨{
    ids := {0}, wt := fun _ ↦ 1, G := G₀, childIds := fun _ ↦ T₀,
    ids_nonempty := Finset.singleton_nonempty 0, ids_den_ge := fun _ _ ↦ Or.inl rfl,
    wt_pos := fun _ _ ↦ zero_lt_one, disj := by simp,
    childIds_nonempty := fun _ _ ↦ hT₀.1, childIds_ge := fun _ _ ↦ hT₀.2.1,
    childIds_disj := fun _ _ ↦ hT₀.2.2.1, childIds_sub := fun _ _ ↦ hT₀.2.2.2.1,
    childIds_tgi := fun _ _ ↦ hT₀.2.2.2.2, G_four_tau := fun j hj ↦ (hG₀ j hj).1,
    G_den_ge := fun j hj ↦ (hG₀ j hj).2, G_eps_bound := fun _ _ _ _ ↦ Or.inl rfl }, rfl, rfl⟩

private lemma treeCompact_subset_treeOpen (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀)
    {n : ℕ} (L : CantorLayer d t M u τ x₀ r₀ C_dens ε idx₀ n) {k : ℕ} (hk : k ∈ L.ids) :
    treeCompact t M u τ idx₀ (leadEnum d t M u τ) (n, k) ⊆
      treeOpen τ x₀ r₀ (leadEnum d t M u τ) (n, k) := by
  have ⟨hd, ht, ht_fac, hM, hu, hτ, _, _, _, hidx₀_sub, _⟩ := h
  cases n with
  | zero => exact hidx₀_sub
  | succ m =>
    have hq_ge : (M ^ d) ^ (m + 2) ≤ (leadEnum d t M u τ k).2 :=
      (L.ids_den_ge k hk).resolve_left (Nat.succ_ne_zero m)
    have hq_ge1 : M ^ d ≤ (leadEnum d t M u τ k).2 :=
      (le_self_pow₀ (one_le_pow₀ (by omega)) (by omega : m + 2 ≠ 0)).trans hq_ge
    have hne := cantorTreeHyp_prunedCantorSet_nonempty h
    have hspec := leadNestedCube_spec hd (two_le_of_factorial_lt_pow ht_fac) hM hu hτ
      (leadEnum_mem hd ht ht_fac hM hu hτ hne k) hq_ge1
    exact (Classical.choose_spec hspec).2.2.1

private lemma unique_parent_in_layer (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀)
    {n : ℕ} (L : CantorLayer d t M u τ x₀ r₀ C_dens ε idx₀ n) {k₁ k₂ j : ℕ}
    (hk₁ : k₁ ∈ L.ids) (hk₂ : k₂ ∈ L.ids) (hj₁ : j ∈ L.childIds k₁) (hj₂ : j ∈ L.childIds k₂) :
    k₁ = k₂ := by
  have ⟨hd, ht, ht_fac, hM, hu, hτ, _, _, _, _, _⟩ := h
  have hne := cantorTreeHyp_prunedCantorSet_nonempty h
  have hq_pos : 0 < (leadEnum d t M u τ j).2 :=
    pos_of_mem_leadingRationals (by omega) (leadEnum_mem hd ht ht_fac hM hu hτ hne j)
  have hmem : leadCenter (leadEnum d t M u τ) j ∈ leadBigBall (leadEnum d t M u τ) j := by
    rw [leadBigBall_def]
    exact Metric.mem_ball_self (leadBigRadius_pos hq_pos)
  have h1 : leadCenter (leadEnum d t M u τ) j ∈
      treeOpen τ x₀ r₀ (leadEnum d t M u τ) (n, k₁) :=
    treeCompact_subset_treeOpen h L hk₁ (L.childIds_sub k₁ hk₁ j hj₁ hmem)
  have h2 : leadCenter (leadEnum d t M u τ) j ∈
      treeOpen τ x₀ r₀ (leadEnum d t M u τ) (n, k₂) :=
    treeCompact_subset_treeOpen h L hk₂ (L.childIds_sub k₂ hk₂ j hj₂ hmem)
  by_contra hne_k
  exact Set.disjoint_left.1 (L.disj (Finset.mem_coe.2 hk₁) (Finset.mem_coe.2 hk₂) hne_k) h1 h2

private noncomputable def cantorLayerSuccSpec (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀)
    {n : ℕ} (L : CantorLayer d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    { L' : CantorLayer d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) //
      L.G < L'.G ∧ L'.ids = L.ids.biUnion L.childIds ∧
      ∀ k ∈ L.ids, ∀ j ∈ L.childIds k,
        L'.wt j = (volume (leadBigBall (leadEnum d t M u τ) j)).toReal /
          (∑ m ∈ L.childIds k, (volume (leadBigBall (leadEnum d t M u τ) m)).toReal) *
          L.wt k } := by
  classical
  have hne := cantorTreeHyp_prunedCantorSet_nonempty h
  have ⟨hd, ht, ht_fac, hM, hu, hτ, _, hε, _, _, _⟩ := h
  have ht2 : 2 ≤ t := two_le_of_factorial_lt_pow ht_fac
  have hN2 : 2 ≤ M ^ d := two_le_pow_of_two_le' hd hM
  have h1τ : 0 < 1 + τ := by linarith [lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ]
  have he_inj := leadEnum_injective hd ht ht_fac hM hu hτ hne
  have he_range := range_leadEnum hd ht ht_fac hM hu hτ hne
  let e := leadEnum d t M u τ
  let ids' : Finset ℕ := L.ids.biUnion L.childIds
  have hids'_ne : ids'.Nonempty := by
    obtain ⟨k, hk⟩ := L.ids_nonempty
    obtain ⟨j, hj⟩ := L.childIds_nonempty k hk
    exact ⟨j, Finset.mem_biUnion.2 ⟨k, hk, hj⟩⟩
  have hids'_ge_G : ∀ j ∈ ids', L.G ≤ j := fun j hj ↦ by
    obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.1 hj
    exact L.childIds_ge k hk j hjk
  let wt' : ℕ → ℝ := fun j ↦
    if hp : ∃ k ∈ L.ids, j ∈ L.childIds k then
      let k := Classical.choose hp
      (volume (leadBigBall e j)).toReal /
        (∑ m ∈ L.childIds k, (volume (leadBigBall e m)).toReal) * L.wt k
    else 0
  have hwt'_eq : ∀ k ∈ L.ids, ∀ j ∈ L.childIds k,
      wt' j = (volume (leadBigBall e j)).toReal /
        (∑ m ∈ L.childIds k, (volume (leadBigBall e m)).toReal) * L.wt k := by
    intro k hk j hj
    have hp : ∃ k' ∈ L.ids, j ∈ L.childIds k' := ⟨k, hk, hj⟩
    simp only [wt', hp, ↓reduceDIte]
    have hspec := Classical.choose_spec hp
    rw [unique_parent_in_layer h L hspec.1 hk hspec.2 hj]
  have hvol_pos : ∀ m : ℕ, 0 < (volume (leadBigBall e m)).toReal := fun m ↦ by
    have hqm : 0 < (e m).2 := pos_of_mem_leadingRationals (by omega)
      (leadEnum_mem hd ht ht_fac hM hu hτ hne m)
    rw [leadBigBall_def, volume_ball_pi _ (leadBigRadius_pos hqm),
      ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two (leadBigRadius_pos hqm).le) d)]
    exact pow_pos (mul_pos zero_lt_two (leadBigRadius_pos hqm)) d
  have hwt'_pos : ∀ j ∈ ids', 0 < wt' j := fun j hj ↦ by
    obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.1 hj
    rw [hwt'_eq k hk j hjk]
    exact mul_pos (div_pos (hvol_pos j)
      (Finset.sum_pos (fun m _ ↦ hvol_pos m) (L.childIds_nonempty k hk))) (L.wt_pos k hk)
  have hdisj' : (ids' : Set ℕ).PairwiseDisjoint (fun j ↦ treeOpen τ x₀ r₀ e (n + 1, j)) := by
    intro j₁ hj₁ j₂ hj₂ hne_j
    obtain ⟨k₁, hk₁, hjk₁⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hj₁)
    obtain ⟨k₂, hk₂, hjk₂⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hj₂)
    have hq₁ : 0 < (e j₁).2 := pos_of_mem_leadingRationals (by omega)
      (leadEnum_mem hd ht ht_fac hM hu hτ hne j₁)
    have hq₂ : 0 < (e j₂).2 := pos_of_mem_leadingRationals (by omega)
      (leadEnum_mem hd ht ht_fac hM hu hτ hne j₂)
    have hsub₁ := leadTauBall_subset_leadBigBall_of_four_le hq₁
      (L.G_four_tau j₁ (L.childIds_ge k₁ hk₁ j₁ hjk₁))
    have hsub₂ := leadTauBall_subset_leadBigBall_of_four_le hq₂
      (L.G_four_tau j₂ (L.childIds_ge k₂ hk₂ j₂ hjk₂))
    by_cases hk_eq : k₁ = k₂
    · subst hk_eq
      exact (L.childIds_disj k₁ hk₁ (Finset.mem_coe.2 hjk₁) (Finset.mem_coe.2 hjk₂) hne_j).mono
        hsub₁ hsub₂
    · exact (L.disj (Finset.mem_coe.2 hk₁) (Finset.mem_coe.2 hk₂) hk_eq).mono
        (hsub₁.trans ((L.childIds_sub k₁ hk₁ j₁ hjk₁).trans (treeCompact_subset_treeOpen h L hk₁)))
        (hsub₂.trans ((L.childIds_sub k₂ hk₂ j₂ hjk₂).trans (treeCompact_subset_treeOpen h L hk₂)))
  let M_eps : ℝ := ids'.sup' hids'_ne (fun k ↦ wt' k / (2 * leadTauRadius τ e k) ^ d)
  have hG'_ev : ∀ᶠ j in atTop,
      L.G < j ∧ 4 * leadTauRadius τ e j ≤ leadBigRadius d e j ∧
      (M ^ d) ^ (n + 3) ≤ (e j).2 ∧ M_eps ≤ (leadTauRadius τ e j) ^ (-ε) :=
    (Filter.eventually_gt_atTop L.G).and <|
      (eventually_four_mul_leadTauRadius_le ht (by omega) hτ he_inj he_range).and <|
        ((tendsto_leadDen_atTop ht (by omega) he_inj he_range).eventually
          (Filter.eventually_ge_atTop ((M ^ d) ^ (n + 3)))).and <|
          (tendsto_leadTauRadius_rpow_neg_atTop ht (by omega) h1τ hε he_inj he_range).eventually
            (Filter.eventually_ge_atTop M_eps)
  let G' : ℕ := Classical.choose (Filter.eventually_atTop.1 hG'_ev)
  have hG' := Classical.choose_spec (Filter.eventually_atTop.1 hG'_ev)
  have hchild_ex : ∀ k ∈ ids',
      ∃ T : Finset ℕ, T.Nonempty ∧ (∀ j ∈ T, G' ≤ j) ∧
        (T : Set ℕ).PairwiseDisjoint (leadBigBall e) ∧
        (∀ j ∈ T, leadBigBall e j ⊆ leadNestedCube d t M u τ e k) ∧
        ENNReal.ofReal (tgiConst d C_dens) * volume (leadNestedCube d t M u τ e k) ≤
          volume (⋃ j ∈ T, leadBigBall e j) := by
    intro k hk
    have hq_ge : (M ^ d) ^ (n + 2) ≤ (e k).2 := L.G_den_ge k (hids'_ge_G k hk)
    have hq_ge1 : M ^ d ≤ (e k).2 :=
      (le_self_pow₀ (one_le_pow₀ (by omega)) (by omega : n + 2 ≠ 0)).trans hq_ge
    obtain ⟨idx, hsurv, hcube_eq, _, _⟩ := leadNestedCube_spec hd ht2 hM hu hτ
      (leadEnum_mem hd ht ht_fac hM hu hτ hne k) hq_ge1
    have hst_ge : 1 ≤ leadNestedStage d M e k := by
      rw [leadNestedStage_def]
      exact (show 1 ≤ n + 2 by omega).trans (Nat.le_log_of_pow_le hN2 hq_ge)
    rw [hcube_eq]
    exact exists_tgi_cube_nonempty h hst_ge hsurv G'
  let childIds' : ℕ → Finset ℕ := fun k ↦
    if hk : k ∈ ids' then Classical.choose (hchild_ex k hk) else ∅
  exact ⟨{
    ids := ids', wt := wt', G := G', childIds := childIds',
    ids_nonempty := hids'_ne, ids_den_ge := fun k hk ↦ Or.inr (L.G_den_ge k (hids'_ge_G k hk)),
    wt_pos := hwt'_pos, disj := hdisj',
    childIds_nonempty := fun k hk ↦ by
      simp only [childIds', hk, ↓reduceDIte]; exact (Classical.choose_spec (hchild_ex k hk)).1,
    childIds_ge := fun k hk ↦ by
      simp only [childIds', hk, ↓reduceDIte]; exact (Classical.choose_spec (hchild_ex k hk)).2.1,
    childIds_disj := fun k hk ↦ by
      simp only [childIds', hk, ↓reduceDIte]; exact (Classical.choose_spec (hchild_ex k hk)).2.2.1,
    childIds_sub := fun k hk ↦ by
      simp only [childIds', hk, ↓reduceDIte, treeCompact]
      exact (Classical.choose_spec (hchild_ex k hk)).2.2.2.1,
    childIds_tgi := fun k hk ↦ by
      simp only [childIds', hk, ↓reduceDIte, treeCompact]
      exact (Classical.choose_spec (hchild_ex k hk)).2.2.2.2,
    G_four_tau := fun j hj ↦ (hG' j hj).2.1, G_den_ge := fun j hj ↦ (hG' j hj).2.2.1,
    G_eps_bound := fun k hk j hj ↦ Or.inr <|
      (Finset.le_sup' (f := fun m ↦ wt' m / (2 * leadTauRadius τ e m) ^ d) hk).trans
        (hG' j hj).2.2.2 }, (hG' G' le_rfl).1, rfl, hwt'_eq⟩

private noncomputable def cantorLayerRec (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    (n : ℕ) → CantorLayer d t M u τ x₀ r₀ C_dens ε idx₀ n
  | 0 => (cantorLayerZero h).1
  | n + 1 => (cantorLayerSuccSpec h (cantorLayerRec h n)).1

private noncomputable def treeNodes (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) (n : ℕ) :
    Finset (ℕ × ℕ) :=
  (cantorLayerRec h n).ids.image (fun i ↦ (n, i))

private noncomputable def treeWeight (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀)
    (v : ℕ × ℕ) : ℝ :=
  (cantorLayerRec h v.1).wt v.2

private noncomputable def treeChildren (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀)
    (n : ℕ) (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if v.1 = n then ((cantorLayerRec h n).childIds v.2).image (fun j ↦ (n + 1, j)) else ∅

private lemma tree_hopen (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    ∀ n, ∀ v ∈ treeNodes h n, IsOpen (treeOpen τ x₀ r₀ (leadEnum d t M u τ) v) := by
  intro n v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
  cases n with
  | zero => exact Metric.isOpen_ball
  | succ _ =>
    rw [treeOpen, leadTauBall_def]
    exact Metric.isOpen_ball

private lemma tree_hcomp (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    ∀ n, ∀ v ∈ treeNodes h n,
      IsCompact (treeCompact t M u τ idx₀ (leadEnum d t M u τ) v) ∧
      (treeCompact t M u τ idx₀ (leadEnum d t M u τ) v).Nonempty ∧
      treeCompact t M u τ idx₀ (leadEnum d t M u τ) v ⊆
        treeOpen τ x₀ r₀ (leadEnum d t M u τ) v := by
  intro n v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
  have hsub := treeCompact_subset_treeOpen h (cantorLayerRec h n) hi
  cases n with
  | zero => exact ⟨isCompact_gridCube _ _ _ idx₀, nonempty_gridCube _ _ _ idx₀, hsub⟩
  | succ m =>
    have ⟨hd, ht, ht_fac, hM, hu, hτ, _, _, _, _, _⟩ := h
    have hq_ge : (M ^ d) ^ (m + 2) ≤ (leadEnum d t M u τ i).2 :=
      ((cantorLayerRec h (m + 1)).ids_den_ge i hi).resolve_left (Nat.succ_ne_zero m)
    have hq_ge1 : M ^ d ≤ (leadEnum d t M u τ i).2 :=
      (le_self_pow₀ (one_le_pow₀ (by omega)) (by omega : m + 2 ≠ 0)).trans hq_ge
    obtain ⟨idx, _, hcube_eq, _, _⟩ := leadNestedCube_spec hd (two_le_of_factorial_lt_pow ht_fac)
      hM hu hτ (leadEnum_mem hd ht ht_fac hM hu hτ (cantorTreeHyp_prunedCantorSet_nonempty h) i)
      hq_ge1
    refine ⟨?_, ?_, hsub⟩
    · simp only [treeCompact, hcube_eq]; exact isCompact_gridCube _ _ _ idx
    · simp only [treeCompact, hcube_eq]; exact nonempty_gridCube _ _ _ idx

private lemma tree_hdisj (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    ∀ n, (treeNodes h n : Set (ℕ × ℕ)).PairwiseDisjoint
      (treeOpen τ x₀ r₀ (leadEnum d t M u τ)) := by
  intro n v₁ hv₁ v₂ hv₂ hne
  obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv₁)
  obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv₂)
  exact (cantorLayerRec h n).disj (Finset.mem_coe.2 hi₁) (Finset.mem_coe.2 hi₂)
    fun heq ↦ hne (congrArg (Prod.mk n) heq)

private lemma tree_hweight_pos (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    ∀ n, ∀ v ∈ treeNodes h n, 0 < treeWeight h v := by
  intro n v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
  exact (cantorLayerRec h n).wt_pos i hi

private lemma tree_hchildren_sub (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    ∀ n, ∀ v ∈ treeNodes h n,
      (treeChildren h n v).Nonempty ∧
      ∀ w ∈ treeChildren h n v, w ∈ treeNodes h (n + 1) ∧
        treeOpen τ x₀ r₀ (leadEnum d t M u τ) w ⊆
          treeCompact t M u τ idx₀ (leadEnum d t M u τ) v := by
  intro n v hv
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
  simp only [treeChildren, ↓reduceIte]
  refine ⟨((cantorLayerRec h n).childIds_nonempty k hk).image _, fun w hw ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  refine ⟨Finset.mem_image.2 ⟨j, ?_, rfl⟩, ?_⟩
  · change j ∈ (cantorLayerSuccSpec h (cantorLayerRec h n)).1.ids
    rw [(cantorLayerSuccSpec h (cantorLayerRec h n)).2.2.1]
    exact Finset.mem_biUnion.2 ⟨k, hk, hj⟩
  · have ⟨hd, ht, ht_fac, hM, hu, hτ, _, _, _, _, _⟩ := h
    have hq_pos : 0 < (leadEnum d t M u τ j).2 := pos_of_mem_leadingRationals (by omega)
      (leadEnum_mem hd ht ht_fac hM hu hτ (cantorTreeHyp_prunedCantorSet_nonempty h) j)
    have h4 := (cantorLayerRec h n).G_four_tau j ((cantorLayerRec h n).childIds_ge k hk j hj)
    exact (leadTauBall_subset_leadBigBall_of_four_le hq_pos h4).trans
      ((cantorLayerRec h n).childIds_sub k hk j hj)

private lemma tree_hnodes_succ (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    ∀ n, ∀ w ∈ treeNodes h (n + 1), ∃ v ∈ treeNodes h n, w ∈ treeChildren h n v := by
  intro n w hw
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  change j ∈ (cantorLayerSuccSpec h (cantorLayerRec h n)).1.ids at hj
  rw [(cantorLayerSuccSpec h (cantorLayerRec h n)).2.2.1] at hj
  obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.1 hj
  exact ⟨(n, k), Finset.mem_image.2 ⟨k, hk, rfl⟩, by
    simp only [treeChildren, ↓reduceIte]; exact Finset.mem_image.2 ⟨j, hjk, rfl⟩⟩

private lemma tree_hweight_sum (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    ∀ n, ∀ v ∈ treeNodes h n, ∑ w ∈ treeChildren h n v, treeWeight h w = treeWeight h v := by
  intro n v hv
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
  simp only [treeChildren, ↓reduceIte]
  rw [Finset.sum_image (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)]
  set L := cantorLayerRec h n
  set e := leadEnum d t M u τ
  have hcongr : ∑ j ∈ L.childIds k, treeWeight h (n + 1, j) =
      ∑ j ∈ L.childIds k,
        (volume (leadBigBall e j)).toReal /
          (∑ m ∈ L.childIds k, (volume (leadBigBall e m)).toReal) * L.wt k :=
    Finset.sum_congr rfl fun j hj ↦ (cantorLayerSuccSpec h L).2.2.2 k hk j hj
  rw [hcongr, ← Finset.sum_mul, ← Finset.sum_div]
  have ⟨hd, ht, ht_fac, hM, hu, hτ, _, _, _, _, _⟩ := h
  have hsum_pos : 0 < ∑ m ∈ L.childIds k, (volume (leadBigBall e m)).toReal := by
    refine Finset.sum_pos (fun m _ ↦ ?_) (L.childIds_nonempty k hk)
    have hqm : 0 < (e m).2 := pos_of_mem_leadingRationals (by omega)
      (leadEnum_mem hd ht ht_fac hM hu hτ (cantorTreeHyp_prunedCantorSet_nonempty h) m)
    rw [leadBigBall_def, volume_ball_pi _ (leadBigRadius_pos hqm),
      ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two (leadBigRadius_pos hqm).le) d)]
    exact pow_pos (mul_pos zero_lt_two (leadBigRadius_pos hqm)) d
  rw [div_self hsum_pos.ne', one_mul]
  rfl

private lemma layer_leadTauRadius_le_half_pow (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀)
    {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i ∈ (cantorLayerRec h n).ids) :
    leadTauRadius τ (leadEnum d t M u τ) i ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have ⟨hd, _, _, hM, _, hτ, _, _, _, _, _⟩ := h
  have hN2 : 2 ≤ M ^ d := two_le_pow_of_two_le' hd hM
  have hq_ge : (M ^ d) ^ (n + 1) ≤ (leadEnum d t M u τ i).2 :=
    ((cantorLayerRec h n).ids_den_ge i hi).resolve_left (by omega)
  have h2_le : 2 ^ (n + 1) ≤ (leadEnum d t M u τ i).2 :=
    (Nat.pow_le_pow_left hN2 (n + 1)).trans hq_ge
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have h1τ : (1 : ℝ) ≤ 1 + τ := by
    linarith [lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ]
  have hq1 : (1 : ℝ) ≤ ((leadEnum d t M u τ i).2 : ℝ) := by
    exact_mod_cast (Nat.one_le_two_pow.trans h2_le)
  rw [leadTauRadius_def]
  calc ((leadEnum d t M u τ i).2 : ℝ) ^ (-(1 + τ))
      ≤ ((leadEnum d t M u τ i).2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    _ = ((leadEnum d t M u τ i).2 : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := inv_anti₀ h2R_pos (by exact_mod_cast h2_le)
    _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [one_div, inv_pow]

private lemma tree_hdiam_tend (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ treeNodes h n,
      Bornology.IsBounded (treeOpen τ x₀ r₀ (leadEnum d t M u τ) v) ∧
      Metric.diam (treeOpen τ x₀ r₀ (leadEnum d t M u τ) v) < δ := by
  intro δ hδ
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max N₀ 1, fun n hn v hv ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [treeOpen, leadTauBall_def]
  refine ⟨Metric.isBounded_ball, ?_⟩
  have ⟨hd, ht, ht_fac, hM, hu, hτ, _, _, _, _, _⟩ := h
  have hq_pos : 0 < (leadEnum d t M u τ i).2 := pos_of_mem_leadingRationals (by omega)
    (leadEnum_mem hd ht ht_fac hM hu hτ (cantorTreeHyp_prunedCantorSet_nonempty h) i)
  have hrad_le := layer_leadTauRadius_le_half_pow h hn1 hi
  calc Metric.diam (Metric.ball (leadCenter (leadEnum d t M u τ) i)
        (leadTauRadius τ (leadEnum d t M u τ) i))
      ≤ 2 * leadTauRadius τ (leadEnum d t M u τ) i :=
        Metric.diam_ball (leadTauRadius_pos τ hq_pos).le
    _ ≤ 2 * (1 / 2 : ℝ) ^ (m + 1 + 1) := mul_le_mul_of_nonneg_left hrad_le zero_le_two
    _ = (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
    _ < δ := hN₀ (m + 1) ((le_max_left N₀ 1).trans hn)

private lemma sum_vol_ge_of_layer (h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀)
    {n k : ℕ} (hk : k ∈ (cantorLayerRec h n).ids) :
    tgiConst d C_dens *
        (volume (treeCompact t M u τ idx₀ (leadEnum d t M u τ) (n, k))).toReal ≤
      ∑ m ∈ (cantorLayerRec h n).childIds k,
        (volume (leadBigBall (leadEnum d t M u τ) m)).toReal := by
  have ⟨hd, ht, ht_fac, hM, hu, hτ, hC, _, _, _, _⟩ := h
  set L := cantorLayerRec h n
  set e := leadEnum d t M u τ
  have htgi := L.childIds_tgi k hk
  rw [measure_biUnion_finset (L.childIds_disj k hk)
    (fun _ _ ↦ by rw [leadBigBall_def]; exact measurableSet_ball)] at htgi
  have hfin : ∀ m ∈ L.childIds k, volume (leadBigBall e m) ≠ ⊤ := fun m _ ↦ by
    have hqm : 0 < (e m).2 := pos_of_mem_leadingRationals (by omega)
      (leadEnum_mem hd ht ht_fac hM hu hτ (cantorTreeHyp_prunedCantorSet_nonempty h) m)
    rw [leadBigBall_def, volume_ball_pi _ (leadBigRadius_pos hqm)]
    exact ENNReal.ofReal_ne_top
  have hmono := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) htgi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (tgiConst_pos d hC).le,
    ENNReal.toReal_sum hfin] at hmono
  exact hmono

end LayerRecursion

/-- Finite set of ball indices forming the $n$-th layer $E_n$ of the Cantor tree
(`{0}` for the root layer $n = 0$, and indices in `leadEnum d t M u τ` for $n \ge 1$). -/
noncomputable def cantorLayerIds (d t M u : ℕ) (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ C_dens ε : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) (n : ℕ) : Finset ℕ := by
  classical
  exact if h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀ then (cantorLayerRec h n).ids else ∅

/-- Mass distribution weight $w_n(i) = \mu(B_i(\tau))$ at layer $n$ of the Cantor tree. -/
noncomputable def cantorLayerWt (d t M u : ℕ) (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ C_dens ε : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) (n i : ℕ) : ℝ := by
  classical
  exact if h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀ then (cantorLayerRec h n).wt i else 0

/-- Finite set of child ball indices $T_{G_n, I(k)}$ assigned to node $k$ at layer $n$. -/
noncomputable def cantorLayerChildIds (d t M u : ℕ) (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ C_dens ε : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) (n k : ℕ) : Finset ℕ := by
  classical
  exact if h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀ then
    (cantorLayerRec h n).childIds k else ∅

/-- Index lower bound $G_n$ chosen at layer $n$ of the Cantor construction. -/
noncomputable def cantorLayerThreshold (d t M u : ℕ) (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ C_dens ε : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) (n : ℕ) : ℕ := by
  classical
  exact if h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀ then (cantorLayerRec h n).G else 0

/-- The Cantor subset $\mathcal{D}(B) = \bigcap_{n \ge 1} \bigcup_{i \in E_n} B_i(\tau)$ of
$D_d(\psi_\tau, c_N \psi_\tau) \cap B(x_0, r_0)$. -/
noncomputable def cantorSetD (d t M u : ℕ) (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ C_dens ε : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) : Set (Fin d → ℝ) := by
  classical
  exact if h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀ then
    cantorLimitSet (treeNodes h) (treeOpen τ x₀ r₀ (leadEnum d t M u τ))
  else
    ∅

/-- The Borel probability mass distribution $\mu$ supported on $\mathcal{D}(B)$ extending the
layer weights `cantorLayerWt`. -/
noncomputable def cantorMeasureD (d t M u : ℕ) (τ : ℝ) (x₀ : Fin d → ℝ) (r₀ C_dens ε : ℝ)
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) : Measure (Fin d → ℝ) := by
  classical
  exact if h : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀ then
    cantorMeasure (treeNodes h) (treeOpen τ x₀ r₀ (leadEnum d t M u τ))
      (treeCompact t M u τ idx₀ (leadEnum d t M u τ)) (treeWeight h) (treeChildren h)
      (tree_hcomp h) (tree_hdisj h) (tree_hweight_pos h) (tree_hchildren_sub h)
      (tree_hnodes_succ h) (tree_hweight_sum h) (tree_hdiam_tend h)
  else
    0

end CantorTreeConstruction

/-! ### 2. Public API: Inclusions, Measure Properties, and Tree Recursion -/

section CantorTreeAPI

variable {d t M u : ℕ} {τ : ℝ} {x₀ : Fin d → ℝ} {r₀ C_dens ε : ℝ}
  {idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))}
  (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
  (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (hC_dens : 0 < C_dens) (hε : 0 < ε)
  (hidx₀_surv : idx₀ ∈ survivingCubes d t M u τ 1)
  (hidx₀_sub : gridCube t M (pruningLayer d u τ 1) idx₀ ⊆ Metric.ball x₀ r₀)
  (hdens : ∀ n : ℕ, 1 ≤ n → ∀ idx ∈ survivingCubes d t M u τ n,
    ENNReal.ofReal C_dens * volume (gridCube t M (pruningLayer d u τ n) idx) ≤
      volume (gridCube t M (pruningLayer d u τ n) idx ∩ prunedCantorSet d t M u τ))

include hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens

private lemma mk_hyp : CantorTreeHyp d t M u τ x₀ r₀ C_dens ε idx₀ :=
  ⟨hd, ht, ht_fac, hM, hu, hτ, hC_dens, hε, hidx₀_surv, hidx₀_sub, hdens⟩

/-- Exact intersection formula
$\mathcal{D}(B) = \bigcap_{n \ge 1} \bigcup_{i \in E_n} B_i(\tau)$. -/
theorem cantorSetD_eq_iInter :
    cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀ =
      ⋂ n : ℕ, ⋃ i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1),
        leadTauBall τ (leadEnum d t M u τ) i := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorSetD, cantorLayerIds, h, ↓reduceDIte]
  ext x
  simp only [mem_cantorLimitSet_iff, Set.mem_iInter, Set.mem_iUnion, exists_prop]
  constructor
  · intro hx n
    obtain ⟨v, hv, hxv⟩ := hx (n + 1)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨i, hi, hxv⟩
  · intro hx n
    cases n with
    | zero =>
      obtain ⟨i, hi, hxi⟩ := hx 0
      obtain ⟨v, hv, hw⟩ := tree_hnodes_succ h 0 (1, i) (Finset.mem_image.2 ⟨i, hi, rfl⟩)
      exact ⟨v, hv, (tree_hcomp h 0 v hv).2.2 (((tree_hchildren_sub h 0 v hv).2 (1, i) hw).2 hxi)⟩
    | succ m =>
      obtain ⟨i, hi, hxi⟩ := hx m
      exact ⟨(m + 1, i), Finset.mem_image.2 ⟨i, hi, rfl⟩, hxi⟩

/-- Compactness of $\mathcal{D}(B)$. -/
theorem isCompact_cantorSetD : IsCompact (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorSetD, h, ↓reduceDIte]
  exact isCompact_cantorLimitSet (treeNodes h) (treeOpen τ x₀ r₀ (leadEnum d t M u τ))
    (treeCompact t M u τ idx₀ (leadEnum d t M u τ)) (treeChildren h)
    (tree_hcomp h) (tree_hchildren_sub h) (tree_hnodes_succ h)

/-- Nonemptiness of $\mathcal{D}(B)$. -/
theorem nonempty_cantorSetD : (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀).Nonempty := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorSetD, h, ↓reduceDIte]
  exact nonempty_cantorLimitSet (treeNodes h) (treeOpen τ x₀ r₀ (leadEnum d t M u τ))
    (treeCompact t M u τ idx₀ (leadEnum d t M u τ)) (treeChildren h)
    ((cantorLayerRec h 0).ids_nonempty.image _)
    (tree_hcomp h) (tree_hchildren_sub h) (tree_hnodes_succ h)

/-- Containment $\mathcal{D}(B) \subseteq I_0$. -/
theorem cantorSetD_subset_initCube :
    cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀ ⊆ gridCube t M (pruningLayer d u τ 1) idx₀ := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorSetD, h, ↓reduceDIte]
  rw [cantorLimitSet_eq_iInter_compact _ _ _ (treeChildren h) (tree_hcomp h)
    (tree_hchildren_sub h) (tree_hnodes_succ h)]
  intro x hx
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hx 0)
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hv
  exact hxv

/-- Containment $\mathcal{D}(B) \subseteq B(x_0, r_0)$. -/
theorem cantorSetD_subset_ball :
    cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀ ⊆ Metric.ball x₀ r₀ :=
  (cantorSetD_subset_initCube hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens).trans
    hidx₀_sub

/-- Strict closed-ball confinement of $\mathcal{D}(B)$ inside $B(x_0, r_0)$: there exists
`0 < ρ < r₀` with `cantorSetD ... ⊆ Metric.closedBall x₀ ρ`. -/
theorem exists_closedBall_superset_cantorSetD :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r₀ ∧
      cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀ ⊆ Metric.closedBall x₀ ρ := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  have hr₀ := cantorTreeHyp_r₀_pos h
  have hcont : ContinuousOn (fun z : Fin d → ℝ ↦ dist z x₀)
      (gridCube t M (pruningLayer d u τ 1) idx₀) :=
    (continuous_id.dist (continuous_const (y := x₀))).continuousOn
  obtain ⟨y, hy_mem, hy_max⟩ := (isCompact_gridCube t M (pruningLayer d u τ 1) idx₀).exists_isMaxOn
    (nonempty_gridCube t M (pruningLayer d u τ 1) idx₀) hcont
  have hy_lt : dist y x₀ < r₀ := Metric.mem_ball.1 (hidx₀_sub hy_mem)
  refine ⟨(dist y x₀ + r₀) / 2, by linarith [dist_nonneg (x := y) (y := x₀)], by linarith, ?_⟩
  refine (cantorSetD_subset_initCube hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
    hdens).trans fun z hz ↦ ?_
  rw [Metric.mem_closedBall]
  have hzy : dist z x₀ ≤ dist y x₀ := hy_max hz
  linarith

/-- Containment $\mathcal{D}(B) \subseteq \mathcal{C}^\tau(N)$. -/
theorem cantorSetD_subset_prunedCantorSet :
    cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀ ⊆ prunedCantorSet d t M u τ := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  have hne := cantorTreeHyp_prunedCantorSet_nonempty h
  have ht2 : 2 ≤ t := two_le_of_factorial_lt_pow ht_fac
  have hN2 : 2 ≤ M ^ d := two_le_pow_of_two_le' hd hM
  simp only [cantorSetD, h, ↓reduceDIte]
  rw [cantorLimitSet_eq_iInter_compact _ _ _ (treeChildren h) (tree_hcomp h)
    (tree_hchildren_sub h) (tree_hnodes_succ h)]
  intro x hx
  rw [mem_prunedCantorSet_iff]
  intro m
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hx (m + 1))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
  have hq_ge : (M ^ d) ^ (m + 2) ≤ (leadEnum d t M u τ i).2 :=
    ((cantorLayerRec h (m + 1)).ids_den_ge i hi).resolve_left (Nat.succ_ne_zero m)
  have hq_ge1 : M ^ d ≤ (leadEnum d t M u τ i).2 :=
    (le_self_pow₀ (one_le_pow₀ (by omega)) (by omega : m + 2 ≠ 0)).trans hq_ge
  obtain ⟨idx, hsurv, hcube_eq, _, _⟩ := leadNestedCube_spec hd ht2 hM hu hτ
    (leadEnum_mem hd ht ht_fac hM hu hτ hne i) hq_ge1
  simp only [treeCompact, hcube_eq] at hxv
  have hst_ge : m + 1 ≤ leadNestedStage d M (leadEnum d t M u τ) i := by
    rw [leadNestedStage_def]
    exact (Nat.le_succ (m + 1)).trans (Nat.le_log_of_pow_le hN2 hq_ge)
  obtain ⟨idx', hidx'_surv, hx'⟩ := Set.mem_iUnion₂.1 (iUnion_survivingCubes_antitone hd ht
    (by omega) hu hτ hst_ge (Set.mem_iUnion₂.2 ⟨idx, hsurv, hxv⟩))
  exact ⟨idx', hidx'_surv, hx'⟩

/-- Containment $\mathcal{D}(B) \subseteq \mathcal{W}_d(Q(N, \tau), \psi_\tau)$. -/
theorem cantorSetD_subset_wellApproxCubeOf :
    cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀ ⊆
      wellApproxCubeOf d (leadingRationals d t M u τ) (psiPower τ) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  have hne := cantorTreeHyp_prunedCantorSet_nonempty h
  have hN2 : 2 ≤ M ^ d := two_le_pow_of_two_le' hd hM
  intro x hxD
  rw [mem_wellApproxCubeOf_iff_ball (fun q hq ↦ psiPower_pos τ hq)]
  refine ⟨gridCube_subset_unitCube ht (by omega) idx₀
    (cantorSetD_subset_initCube hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hxD),
    ?_⟩
  simp only [cantorSetD, h, ↓reduceDIte, mem_cantorLimitSet_iff] at hxD
  set S : Set ((Fin d → ℤ) × ℕ) :=
    {pq ∈ leadingRationals d t M u τ |
      0 < pq.2 ∧ x ∈ Metric.ball (ratPoint pq.1 pq.2) (psiPower τ pq.2 / (pq.2 : ℝ))}
  have hS_snd : (Prod.snd '' S).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
    obtain ⟨v, hv, hxv⟩ := hxD (B + 1)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    have hmem_lead := leadEnum_mem hd ht ht_fac hM hu hτ hne i
    have hq_pos : 0 < (leadEnum d t M u τ i).2 := pos_of_mem_leadingRationals (by omega) hmem_lead
    have hq_ge : (M ^ d) ^ (B + 2) ≤ (leadEnum d t M u τ i).2 :=
      ((cantorLayerRec h (B + 1)).ids_den_ge i hi).resolve_left (Nat.succ_ne_zero B)
    have hB_lt : B < (leadEnum d t M u τ i).2 :=
      calc B < 2 ^ B := Nat.lt_two_pow_self
        _ ≤ 2 ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (M ^ d) ^ (B + 2) := Nat.pow_le_pow_left hN2 (B + 2)
        _ ≤ (leadEnum d t M u τ i).2 := hq_ge
    refine ⟨(leadEnum d t M u τ i).2, ⟨leadEnum d t M u τ i, ⟨hmem_lead, hq_pos, ?_⟩, rfl⟩, hB_lt⟩
    rw [psiPower_div_eq τ hq_pos]
    simpa only [treeOpen, leadTauBall_def, leadCenter_def, leadTauRadius_def] using hxv
  exact hS_snd.of_image Prod.snd

/-- Main Diophantine inclusion: $\mathcal{D}(B) \subseteq D_d(\psi_\tau, c_N \psi_\tau) \cap B$. -/
theorem cantorSetD_subset_diffApproxCube :
    cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀ ⊆
      diffApproxCube d (psiPower τ) (fun q ↦ dangerConst t (M ^ d) u τ * psiPower τ q) ∩
        Metric.ball x₀ r₀ := by
  intro x hxD
  have hxC := cantorSetD_subset_prunedCantorSet hd ht ht_fac hM hu hτ hC_dens hε
    hidx₀_surv hidx₀_sub hdens hxD
  have hxW := wellApproxCubeOf_subset_wellApproxCube d _ _
    (cantorSetD_subset_wellApproxCubeOf hd ht ht_fac hM hu hτ hC_dens hε
      hidx₀_surv hidx₀_sub hdens hxD)
  have hxB := cantorSetD_subset_ball hd ht ht_fac hM hu hτ hC_dens hε
    hidx₀_surv hidx₀_sub hdens hxD
  refine ⟨⟨hxW, fun hxDanger ↦ ?_⟩, hxB⟩
  have hmem : x ∈ prunedCantorSet d t M u τ ∩
      wellApproxCube d (fun q ↦ dangerConst t (M ^ d) u τ * psiPower τ q) := ⟨hxC, hxDanger⟩
  rwa [prunedCantorSet_disjoint_wellApproxCube hd ht hM hu hτ] at hmem

/-- Total mass $\mu(\mathcal{D}(B)) = 1$. -/
theorem cantorMeasureD_cantorSetD_eq_one :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀
      (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀) = 1 := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorMeasureD, cantorSetD, h, ↓reduceDIte]
  rw [cantorMeasure_limitSet_eq (tree_hopen h) (tree_hcomp h) (tree_hdisj h) (tree_hweight_pos h)
    (tree_hchildren_sub h) (tree_hnodes_succ h) (tree_hweight_sum h) (tree_hdiam_tend h)]
  have hnodes0 : treeNodes h 0 = {(0, 0)} := by
    simp [treeNodes, cantorLayerRec, (cantorLayerZero h).2.1]
  rw [hnodes0, Finset.sum_singleton]
  change ENNReal.ofReal ((cantorLayerZero h).1.wt 0) = 1
  rw [(cantorLayerZero h).2.2, ENNReal.ofReal_one]

/-- The measure $\mu$ vanishes outside $\mathcal{D}(B)$. -/
theorem cantorMeasureD_compl_eq_zero :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀
      (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀)ᶜ = 0 := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorMeasureD, cantorSetD, h, ↓reduceDIte]
  exact cantorMeasure_compl_limitSet_eq_zero

/-- The ambient ball $B(x_0, r_0)$ has measure $\mu(B(x_0, r_0)) = 1$. -/
theorem cantorMeasureD_ball_root_eq_one :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball x₀ r₀) = 1 := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorMeasureD, h, ↓reduceDIte]
  have h0 : (0, 0) ∈ treeNodes h 0 := by
    simp [treeNodes, cantorLayerRec, (cantorLayerZero h).2.1]
  have heq := cantorMeasure_openSet_eq (tree_hopen h) (tree_hcomp h) (tree_hdisj h)
    (tree_hweight_pos h) (tree_hchildren_sub h) (tree_hnodes_succ h) (tree_hweight_sum h)
    (tree_hdiam_tend h) h0
  simpa [treeOpen, treeWeight, cantorLayerRec, (cantorLayerZero h).2.2] using heq

/-- Exact measure of every shrunken ball in layer $E_n$ ($n \ge 1$):
$\mu(B_i(\tau)) = w_n(i)$. -/
theorem cantorMeasureD_ball_eq {n : ℕ} (hn : 1 ≤ n) {i : ℕ}
    (hi : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (leadTauBall τ (leadEnum d t M u τ) i) =
      ENNReal.ofReal (cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n i) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorMeasureD, cantorLayerWt, h, ↓reduceDIte]
  simp only [cantorLayerIds, h, ↓reduceDIte] at hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact cantorMeasure_openSet_eq (tree_hopen h) (tree_hcomp h) (tree_hdisj h) (tree_hweight_pos h)
    (tree_hchildren_sub h) (tree_hnodes_succ h) (tree_hweight_sum h) (tree_hdiam_tend h)
    (Finset.mem_image.2 ⟨i, hi, rfl⟩)

/-- Covering upper bound on $\mu(F)$ by any subset `S ⊆ E_n` containing every ball of layer
$n \ge 1$ intersecting `F`. -/
theorem cantorMeasureD_le_sum_of_subset (F : Set (Fin d → ℝ)) {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n)
    (hcov : ∀ i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n,
      (leadTauBall τ (leadEnum d t M u τ) i ∩ F).Nonempty → i ∈ S) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ F ≤
      ENNReal.ofReal (∑ i ∈ S, cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n i) := by
  classical
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [cantorMeasureD, cantorLayerWt, h, ↓reduceDIte]
  simp only [cantorLayerIds, h, ↓reduceDIte] at hS hcov
  have hle := cantorMeasure_le_sum_filter (tree_hopen h) (tree_hcomp h) (tree_hdisj h)
    (tree_hweight_pos h) (tree_hchildren_sub h) (tree_hnodes_succ h) (tree_hweight_sum h)
    (tree_hdiam_tend h) F (m + 1)
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsub_img : (treeNodes h (m + 1)).filter
      (fun v ↦ (treeOpen τ x₀ r₀ (leadEnum d t M u τ) v ∩ F).Nonempty) ⊆
      S.image (fun i ↦ (m + 1, i)) := by
    intro v hv
    obtain ⟨hv_node, hv_hit⟩ := Finset.mem_filter.1 hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv_node
    exact Finset.mem_image.2 ⟨i, hcov i hi hv_hit, rfl⟩
  calc ∑ v ∈ (treeNodes h (m + 1)).filter
          (fun v ↦ (treeOpen τ x₀ r₀ (leadEnum d t M u τ) v ∩ F).Nonempty), treeWeight h v
      ≤ ∑ v ∈ S.image (fun i ↦ (m + 1, i)), treeWeight h v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun v hv _ ↦ by
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hv
          exact ((cantorLayerRec h (m + 1)).wt_pos i (hS hiS)).le
    _ = ∑ i ∈ S, (cantorLayerRec h (m + 1)).wt i :=
        Finset.sum_image (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)

/-- Any set disjoint from $\mathcal{D}(B)$ has $\mu$-measure zero. -/
theorem cantorMeasureD_eq_zero_of_disjoint {F : Set (Fin d → ℝ)}
    (hdisj : Disjoint F (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀)) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ F = 0 :=
  le_antisymm
    ((measure_mono hdisj.subset_compl_right).trans
      (le_of_eq (cantorMeasureD_compl_eq_zero hd ht ht_fac hM hu hτ hC_dens hε
        hidx₀_surv hidx₀_sub hdens)))
    bot_le

/-- Layer `0` consists solely of the root id `0`. -/
theorem cantorLayerIds_zero :
    cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 = {0} := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte]
  exact (cantorLayerZero h).2.1

/-- Layer `1` equals the child family $T_{G_0, I_0}$ of the root. -/
theorem cantorLayerIds_one :
    cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 1 =
      cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 0 := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, cantorLayerChildIds, h, ↓reduceDIte]
  change (cantorLayerSuccSpec h (cantorLayerRec h 0)).1.ids = (cantorLayerRec h 0).childIds 0
  rw [(cantorLayerSuccSpec h (cantorLayerRec h 0)).2.2.1]
  simp [cantorLayerRec, (cantorLayerZero h).2.1]

/-- Root weight equals `1`. -/
theorem cantorLayerWt_zero :
    cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ 0 0 = 1 := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerWt, h, ↓reduceDIte]
  exact (cantorLayerZero h).2.2

/-- Every layer $E_n$ is nonempty. -/
theorem cantorLayerIds_nonempty (n : ℕ) :
    (cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n).Nonempty := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte]
  exact (cantorLayerRec h n).ids_nonempty

/-- Positivity of weights at every layer. -/
theorem cantorLayerWt_pos {n i : ℕ}
    (hi : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    0 < cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n i := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hi
  simp only [cantorLayerWt, h, ↓reduceDIte]
  exact (cantorLayerRec h n).wt_pos i hi

/-- Denominator lower bound `(M ^ d) ^ (n + 1) ≤ (leadEnum d t M u τ i).2` for `i ∈ E_n`
(`n ≥ 1`). -/
theorem cantorLayerIds_den_ge {n : ℕ} (hn : 1 ≤ n) {i : ℕ}
    (hi : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    (M ^ d) ^ (n + 1) ≤ (leadEnum d t M u τ i).2 := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hi
  exact ((cantorLayerRec h n).ids_den_ge i hi).resolve_left (by omega)

/-- Exponential radius decay `leadTauRadius τ (leadEnum d t M u τ) i ≤ (1 / 2) ^ (n + 1)` for
`i ∈ E_n` (`n ≥ 1`). -/
theorem cantorLayerIds_leadTauRadius_le {n : ℕ} (hn : 1 ≤ n) {i : ℕ}
    (hi : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    leadTauRadius τ (leadEnum d t M u τ) i ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hi
  exact layer_leadTauRadius_le_half_pow h hn hi

/-- Pairwise disjointness of the shrunken balls `leadTauBall τ (leadEnum d t M u τ) i` within
each layer $n \ge 1$. -/
theorem cantorLayerIds_disj {n : ℕ} (hn : 1 ≤ n) :
    (cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n : Set ℕ).PairwiseDisjoint
      (leadTauBall τ (leadEnum d t M u τ)) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [cantorLayerIds, h, ↓reduceDIte]
  exact (cantorLayerRec h (m + 1)).disj

/-- Every node at layer $n$ has a nonempty child family. -/
theorem cantorLayerChildIds_nonempty {n k : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    (cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k).Nonempty := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hk
  simp only [cantorLayerChildIds, h, ↓reduceDIte]
  exact (cantorLayerRec h n).childIds_nonempty k hk

/-- Every child family of a layer-$n$ node is a subset of layer $n + 1$. -/
theorem cantorLayerChildIds_subset_succ {n k : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k ⊆
      cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hk
  simp only [cantorLayerChildIds, cantorLayerIds, h, ↓reduceDIte]
  intro j hj
  change j ∈ (cantorLayerSuccSpec h (cantorLayerRec h n)).1.ids
  rw [(cantorLayerSuccSpec h (cantorLayerRec h n)).2.2.1]
  exact Finset.mem_biUnion.2 ⟨k, hk, hj⟩

/-- Every ball in layer $n + 1$ has a unique parent in layer $n$. -/
theorem cantorLayerIds_succ_exists_unique_parent {n j : ℕ}
    (hj : j ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1)) :
    ∃! k : ℕ, k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n ∧
      j ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, cantorLayerChildIds, h, ↓reduceDIte] at hj ⊢
  change j ∈ (cantorLayerSuccSpec h (cantorLayerRec h n)).1.ids at hj
  rw [(cantorLayerSuccSpec h (cantorLayerRec h n)).2.2.1] at hj
  obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.1 hj
  exact ⟨k, ⟨hk, hjk⟩, fun k' ⟨hk', hjk'⟩ ↦
    unique_parent_in_layer h (cantorLayerRec h n) hk' hk hjk' hjk⟩

/-- For `n ≥ 1`, every child ball $B_j(\tau)$ is contained in its parent ball $B_k(\tau)$. -/
theorem cantorLayerChildIds_subset_parent_ball {n : ℕ} (hn : 1 ≤ n) {k j : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n)
    (hj : j ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k) :
    leadTauBall τ (leadEnum d t M u τ) j ⊆ leadTauBall τ (leadEnum d t M u τ) k := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [cantorLayerIds, h, ↓reduceDIte] at hk
  simp only [cantorLayerChildIds, h, ↓reduceDIte] at hj
  have hq_pos : 0 < (leadEnum d t M u τ j).2 := pos_of_mem_leadingRationals (by omega)
    (leadEnum_mem hd ht ht_fac hM hu hτ (cantorTreeHyp_prunedCantorSet_nonempty h) j)
  have h4 := (cantorLayerRec h (m + 1)).G_four_tau j
    ((cantorLayerRec h (m + 1)).childIds_ge k hk j hj)
  exact (leadTauBall_subset_leadBigBall_of_four_le hq_pos h4).trans
    (((cantorLayerRec h (m + 1)).childIds_sub k hk j hj).trans
      (treeCompact_subset_treeOpen h (cantorLayerRec h (m + 1)) hk))

/-- Pairwise disjointness of the large balls `leadBigBall (leadEnum d t M u τ) j` in each child
family $T_{G_n, I(k)}$. -/
theorem cantorLayerChildIds_disj {n k : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    (cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k : Set ℕ).PairwiseDisjoint
      (leadBigBall (leadEnum d t M u τ)) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hk
  simp only [cantorLayerChildIds, h, ↓reduceDIte]
  exact (cantorLayerRec h n).childIds_disj k hk

/-- Quarter-radius separation `4 * leadTauRadius τ e j ≤ leadBigRadius d e j` for every child
ball `j ∈ T_{G_n, I(k)}`. -/
theorem cantorLayerChildIds_four_tau {n k j : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n)
    (hj : j ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k) :
    4 * leadTauRadius τ (leadEnum d t M u τ) j ≤ leadBigRadius d (leadEnum d t M u τ) j := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hk
  simp only [cantorLayerChildIds, h, ↓reduceDIte] at hj
  exact (cantorLayerRec h n).G_four_tau j ((cantorLayerRec h n).childIds_ge k hk j hj)

/-- Exact mass-distribution recursion formula for weights at layer $n + 1$. -/
theorem cantorLayerWt_succ_eq {n k j : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n)
    (hj : j ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k) :
    cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) j =
      (volume (leadBigBall (leadEnum d t M u τ) j)).toReal /
        (∑ m ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k,
          (volume (leadBigBall (leadEnum d t M u τ) m)).toReal) *
        cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hk
  simp only [cantorLayerChildIds, h, ↓reduceDIte] at hj ⊢
  simp only [cantorLayerWt, h, ↓reduceDIte]
  exact (cantorLayerSuccSpec h (cantorLayerRec h n)).2.2.2 k hk j hj

/-- Real-volume $T_{G_0, I_0}$ lower bound at the root layer `n = 0`. -/
theorem cantorLayer_sum_vol_zero_ge :
    tgiConst d C_dens * (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal ≤
      ∑ m ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 0,
        (volume (leadBigBall (leadEnum d t M u τ) m)).toReal := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerChildIds, h, ↓reduceDIte]
  have h0 : 0 ∈ (cantorLayerRec h 0).ids := by
    change 0 ∈ (cantorLayerZero h).1.ids
    rw [(cantorLayerZero h).2.1]
    exact Finset.mem_singleton_self 0
  exact sum_vol_ge_of_layer h h0

/-- Real-volume $T_{G_n, I(k)}$ lower bound at layer $n \ge 1$. -/
theorem cantorLayer_sum_vol_succ_ge {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    tgiConst d C_dens * (volume (leadNestedCube d t M u τ (leadEnum d t M u τ) k)).toReal ≤
      ∑ m ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k,
        (volume (leadBigBall (leadEnum d t M u τ) m)).toReal := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [cantorLayerIds, h, ↓reduceDIte] at hk
  simp only [cantorLayerChildIds, h, ↓reduceDIte]
  exact sum_vol_ge_of_layer h hk

/-- Real-volume nesting bound from ball nesting for every layer-$n$ node ($n \ge 1$). -/
theorem cantorLayer_nesting_vol_le {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    (volume (leadTauBall τ (leadEnum d t M u τ) k)).toReal ≤
      nestingConst d t M u τ *
        (volume (leadNestedCube d t M u τ (leadEnum d t M u τ) k)).toReal := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  have hne := cantorTreeHyp_prunedCantorSet_nonempty h
  have hq_ge : (M ^ d) ^ (n + 1) ≤ (leadEnum d t M u τ k).2 :=
    cantorLayerIds_den_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn hk
  have hq_ge1 : M ^ d ≤ (leadEnum d t M u τ k).2 :=
    (le_self_pow₀ (one_le_pow₀ (by omega)) (by omega : n + 1 ≠ 0)).trans hq_ge
  obtain ⟨idx, _, hcube_eq, _, hvol⟩ := leadNestedCube_spec hd (two_le_of_factorial_lt_pow ht_fac)
    hM hu hτ (leadEnum_mem hd ht ht_fac hM hu hτ hne k) hq_ge1
  have hrhs_ne_top : ENNReal.ofReal (nestingConst d t M u τ) *
      volume (leadNestedCube d t M u τ (leadEnum d t M u τ) k) ≠ ⊤ := by
    rw [hcube_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_gridCube_ne_top _ _ _ idx)
  have hmono := ENNReal.toReal_mono hrhs_ne_top hvol
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (nestingConst_pos ht (by omega) u τ).le] at hmono

/-- Positivity of `(volume (leadNestedCube ... k)).toReal` for every `k ∈ E_n` (`n ≥ 1`). -/
theorem cantorLayer_nestedCube_vol_pos {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    0 < (volume (leadNestedCube d t M u τ (leadEnum d t M u τ) k)).toReal := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  have hne := cantorTreeHyp_prunedCantorSet_nonempty h
  have hq_ge : (M ^ d) ^ (n + 1) ≤ (leadEnum d t M u τ k).2 :=
    cantorLayerIds_den_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn hk
  have hq_ge1 : M ^ d ≤ (leadEnum d t M u τ k).2 :=
    (le_self_pow₀ (one_le_pow₀ (by omega)) (by omega : n + 1 ≠ 0)).trans hq_ge
  obtain ⟨idx, _, hcube_eq, _, _⟩ := leadNestedCube_spec hd (two_le_of_factorial_lt_pow ht_fac)
    hM hu hτ (leadEnum_mem hd ht ht_fac hM hu hτ hne k) hq_ge1
  rw [hcube_eq]
  exact ENNReal.toReal_pos (volume_gridCube_pos ht (by omega) _ idx).ne'
    (volume_gridCube_ne_top _ _ _ idx)

/-- Mass-density growth inequality: for `n ≥ 1`, `k ∈ E_n`, and `j ∈ T_{G_n, I(k)}`,
`w_n(k) / (2 * r(B_k(τ))) ^ d ≤ r(B_j(τ)) ^ (-ε)`. -/
theorem cantorLayer_eps_bound {n : ℕ} (hn : 1 ≤ n) {k j : ℕ}
    (hk : k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n)
    (hj : j ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k) :
    cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k /
        (2 * leadTauRadius τ (leadEnum d t M u τ) k) ^ d ≤
      (leadTauRadius τ (leadEnum d t M u τ) j) ^ (-ε) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  simp only [cantorLayerIds, h, ↓reduceDIte] at hk
  simp only [cantorLayerChildIds, h, ↓reduceDIte] at hj
  simp only [cantorLayerWt, h, ↓reduceDIte]
  exact ((cantorLayerRec h n).G_eps_bound k hk j
    ((cantorLayerRec h n).childIds_ge k hk j hj)).resolve_left (by omega)

/-- Strict monotonicity of the sequence of thresholds `G_n = cantorLayerThreshold ... n`. -/
theorem cantorLayerThreshold_strictMono :
    StrictMono (cantorLayerThreshold d t M u τ x₀ r₀ C_dens ε idx₀) := by
  have h := mk_hyp hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  simp only [cantorLayerThreshold, h, ↓reduceDIte]
  exact (cantorLayerSuccSpec h (cantorLayerRec h n)).2.1

end CantorTreeAPI

end Papers.arxiv_2310_01947
