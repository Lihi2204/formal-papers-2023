module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16890.Defs
public import Papers.arxiv_2305_16890.WeightedPMF
public import Papers.arxiv_2305_16890.KMeansPP
public import Papers.arxiv_2305_16890.CenterList
public import Papers.arxiv_2305_16890.EuclideanSampling
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map

/-!
# Dimension-Independent Euclidean Center List (`[bgjk20]`) and Sharp `1/ε` Lower Bound

This module proves the Euclidean `(1 + ε)`-approximate center-list construction cited after
Theorem 2 (`main.tex:399`, citing `[bgjk20]`) in any real inner product space `E` for both
`k`-median (`z = 1`) and `k`-means (`z = 2`), together with a sharp `2^{Ω(1 / ε)}` lower bound
(`euclidean_kmeans_uwc_size_lower_bound`) on `|J|` for `k = 2` Euclidean `k`-means clarifying
the fixed-`ε` convention of Theorem 7 (`main.tex:462`).
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal RealInnerProductSpace

universe u

/-! ## Section 1: Euclidean Center-List Algorithm (`[bgjk20]`) -/

/-- Mixture sampling distribution `q = (1/2) · Unif(B) + (1/2) · qDz` on `X`. -/
noncomputable def euclidMixPMF {𝒳 : Type*}
    (B : Finset 𝒳) (hBne : B.Nonempty) (qDz : PMF 𝒳) : PMF 𝒳 :=
  have hwB : 0 < ∑ _x ∈ B, (1 : ℝ≥0) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr hBne.card_pos
  (coinPMF (1 / 2 : ℝ≥0) (by norm_num)).bind fun b ↦
    if b then weightedPMF B (fun _ ↦ 1) hwB else qDz

theorem mem_of_mem_support_euclidMixPMF {𝒳 : Type*}
    {X B : Finset 𝒳} (hBX : B ⊆ X) (hBne : B.Nonempty) {qDz : PMF 𝒳}
    (hqDz : ∀ x ∈ qDz.support, x ∈ X) {x : 𝒳}
    (hx : x ∈ (euclidMixPMF B hBne qDz).support) :
    x ∈ X := by
  unfold euclidMixPMF at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨b, _, hxb⟩ := hx
  cases b
  · exact hqDz x hxb
  · exact hBX (mem_of_mem_support_weightedPMF hxb)

/-- Tuple size `N` for Euclidean centroid/1-median sampling (`[bgjk20]`). -/
noncomputable def euclidTupleSize (z : ℕ) (ε : ℝ) : ℕ :=
  if z = 1 then Nat.ceil (36 / (ε / 16) ^ 2) + 1 else Nat.ceil (2 / (ε / 16)) + 1

/-- Minimum mixture-mass lower bound `α_min` for far-cluster Euclidean superset sampling. -/
noncomputable def euclidAlphaMin (z k : ℕ) (ε : ℝ) : ℝ :=
  let τ : ℝ := ε / 64
  let η_add : ℝ := if z = 1 then ε / 2 else ε ^ 2 / 32
  let α_snap : ℝ := τ ^ z * η_add / (64 * (k : ℝ) * ((k : ℝ) + 1))
  if z = 1 then ((ε / 16) / 16) * α_snap else α_snap

/-- Per-block superset sample count `L` for Euclidean center-list construction. -/
noncomputable def euclidBlockWidth (z k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((1 / euclidAlphaMin z k ε) * Real.log (4 * (euclidTupleSize z ε : ℝ))) + 1

/-- Number of independent candidate-pool repetitions `R` to boost failure probability to `δ / 2`. -/
noncomputable def euclidPoolReps (k : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (4 * Real.log (2 * (k : ℝ) / δ)) + 1

/-- Explicit size bound `|M| ≤ k + R * (N * L)^N` of the Euclidean center list. -/
noncomputable def euclidSizeBound (z k : ℕ) (ε δ : ℝ) : ℕ :=
  let N := euclidTupleSize z ε
  let L := euclidBlockWidth z k ε
  let R := euclidPoolReps k δ
  k + R * (N * L) ^ N

theorem euclidAlphaMin_pos {z k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) :
    0 < euclidAlphaMin z k ε := by
  unfold euclidAlphaMin
  dsimp only
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  split_ifs <;> positivity

theorem euclidAlphaMin_le_one {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    euclidAlphaMin z k ε ≤ 1 := by
  unfold euclidAlphaMin
  dsimp only
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases hz with rfl | rfl
  · simp only [↓reduceIte, pow_one]
    have hnum : ε / 16 / 16 * (ε / 64 * (ε / 2)) ≤ 1 := by nlinarith
    have hden : 1 ≤ 64 * (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hrew : ε / 16 / 16 * (ε / 64 * (ε / 2) / (64 * (k : ℝ) * ((k : ℝ) + 1))) =
        (ε / 16 / 16 * (ε / 64 * (ε / 2))) / (64 * (k : ℝ) * ((k : ℝ) + 1)) := by ring
    rw [hrew, div_le_one (by positivity)]
    linarith
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hnum : (ε / 64) ^ 2 * (ε ^ 2 / 32) ≤ 1 := by
      have h1 : (ε / 64) ^ 2 ≤ 1 := by nlinarith
      have h2 : ε ^ 2 / 32 ≤ 1 := by linarith
      nlinarith
    have hden : 1 ≤ 64 * (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    rw [div_le_one (by positivity)]
    linarith

/-- Build the finite candidate set of `N`-tuple centroids from `R` pools of size `N * L`. -/
noncomputable def poolCentroids {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {R N L : ℕ} (v : Fin (R * (N * L)) → E) : Finset E :=
  (Finset.univ : Finset (Fin R × (Fin N → Fin (N * L)))).image fun p ↦
    tupleCentroid fun i ↦ v (finProdFinEquiv (p.1, p.2 i))

theorem poolCentroids_card_le {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {R N L : ℕ} (v : Fin (R * (N * L)) → E) :
    (poolCentroids v).card ≤ R * (N * L) ^ N := by
  unfold poolCentroids
  calc
    _ ≤ (Finset.univ : Finset (Fin R × (Fin N → Fin (N * L)))).card := Finset.card_image_le
    _ = R * (N * L) ^ N := by simp [Fintype.card_prod]

/-- **Euclidean `(1 + ε)` Center-List `MetricProg` (`[bgjk20]`, `main.tex:399`)**:
1. Run boosted `k`-means++ (`gjkKMeansReps δ + 1` trials) to get `(B, cur)`.
2. Draw `R * N * L` IID samples from the mixture `q = (1/2) Unif(B) + (1/2) D^z(X, B)`.
3. Return `B ∪ poolCentroids(samples)` (computing centroids in `E` uses zero metric queries). -/
noncomputable def euclidCenterListProg {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) (z k : ℕ) (ε δ : ℝ) : MetricProg E (Finset E) :=
  if hw : 0 < ∑ x ∈ X, w x then
    let r := gjkKMeansReps δ
    let N := euclidTupleSize z ε
    let L := euclidBlockWidth z k ε
    let R := euclidPoolReps k δ
    (boostedKMeansPPProg X w hw z k r).bind fun p ↦
      if hB : p.1 ⊆ X ∧ p.1.Nonempty then
        (MetricProg.sampleIID X
          (euclidMixPMF p.1 hB.2 (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z))
          (fun _ hx ↦ mem_of_mem_support_euclidMixPMF hB.1 hB.2
            (fun _ h ↦ mem_of_mem_support_dzSamplePMFOfTable h) hx) (R * (N * L))).map
          fun v ↦ p.1 ∪ poolCentroids v
      else
        .ret {0}
  else
    .ret {0}

/-- Worst-case oracle complexity `O(|X| · |M_bound|)` of `euclidCenterListProg`. -/
theorem euclidCenterListProg_cost_le {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) {z k : ℕ} (hk : 0 < k) (ε δ : ℝ) :
    (euclidCenterListProg X w z k ε δ).cost ≤
      (2 * (gjkKMeansReps δ + 1) + 1) * X.card * euclidSizeBound z k ε δ := by
  unfold euclidCenterListProg euclidSizeBound
  by_cases hw : 0 < ∑ x ∈ X, w x
  · simp only [hw, ↓reduceDIte]
    set r := gjkKMeansReps δ
    set N := euclidTupleSize z ε
    set L := euclidBlockWidth z k ε
    set R := euclidPoolReps k δ
    have hN_ge1 : 1 ≤ N := by unfold N euclidTupleSize; split_ifs <;> omega
    have hNL_le_pow : N * L ≤ (N * L) ^ N := by
      cases N with
      | zero => omega
      | succ m =>
        have hbase : 1 ≤ (m + 1) * L := by
          have hL : 1 ≤ L := by unfold L euclidBlockWidth; omega
          exact Nat.mul_pos (Nat.succ_pos m) hL
        calc (m + 1) * L = ((m + 1) * L) ^ 1 := (pow_one _).symm
          _ ≤ ((m + 1) * L) ^ (m + 1) :=
            Nat.pow_le_pow_right hbase (Nat.succ_le_succ (Nat.zero_le m))
    have hcont : ∀ p : Finset E × (E → ℝ),
        (if hB : p.1 ⊆ X ∧ p.1.Nonempty then
          (MetricProg.sampleIID X
            (euclidMixPMF p.1 hB.2 (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z))
            (fun _ hx ↦ mem_of_mem_support_euclidMixPMF hB.1 hB.2
              (fun _ h ↦ mem_of_mem_support_dzSamplePMFOfTable h) hx) (R * (N * L))).map
            fun v ↦ p.1 ∪ poolCentroids v
        else MetricProg.ret {0}).cost ≤ R * (N * L) * X.card := by
      intro p
      by_cases hB : p.1 ⊆ X ∧ p.1.Nonempty
      · simp only [hB, and_self, ↓reduceDIte, MetricProg.cost_map_eq, MetricProg.sampleIID_cost]
      · simp only [hB, ↓reduceDIte, MetricProg.cost_ret]
        exact Nat.zero_le _
    have hbind := MetricProg.cost_bind_le (B := R * (N * L) * X.card)
      (boostedKMeansPPProg X w hw z k r) _ hcont
    have hkm := boostedKMeansPPProg_cost_le X w hw z k hk r
    have hRNL : R * (N * L) ≤ k + R * (N * L) ^ N :=
      (Nat.mul_le_mul_left R hNL_le_pow).trans (Nat.le_add_left _ k)
    have h1 : 2 * (r + 1) * k * X.card ≤ 2 * (r + 1) * X.card * (k + R * (N * L) ^ N) := by
      have hk_le : k ≤ k + R * (N * L) ^ N := Nat.le_add_right k _
      calc
        2 * (r + 1) * k * X.card = 2 * (r + 1) * X.card * k := by ring
        _ ≤ 2 * (r + 1) * X.card * (k + R * (N * L) ^ N) := Nat.mul_le_mul_left _ hk_le
    have h2 : R * (N * L) * X.card ≤ 1 * X.card * (k + R * (N * L) ^ N) := by
      calc
        R * (N * L) * X.card = X.card * (R * (N * L)) := by ring
        _ ≤ X.card * (k + R * (N * L) ^ N) := Nat.mul_le_mul_left _ hRNL
        _ = 1 * X.card * (k + R * (N * L) ^ N) := by ring
    calc
      _ ≤ 2 * (r + 1) * k * X.card + R * (N * L) * X.card :=
        hbind.trans (Nat.add_le_add_right hkm _)
      _ ≤ 2 * (r + 1) * X.card * (k + R * (N * L) ^ N) +
            1 * X.card * (k + R * (N * L) ^ N) := Nat.add_le_add h1 h2
      _ = (2 * (r + 1) + 1) * X.card * (k + R * (N * L) ^ N) := by ring
  · simp only [hw, ↓reduceDIte, MetricProg.cost_ret]
    exact Nat.zero_le _

/-- Support invariants of `euclidCenterListProg`: `M.Nonempty` and `M.card ≤ euclidSizeBound`. -/
theorem euclidCenterListProg_support {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) {z k : ℕ} (hk : 0 < k) (ε δ : ℝ)
    {M : Finset E} (hM : M ∈ (euclidCenterListProg X w z k ε δ).eval.support) :
    M.Nonempty ∧ M.card ≤ euclidSizeBound z k ε δ := by
  unfold euclidCenterListProg at hM
  unfold euclidSizeBound
  by_cases hw : 0 < ∑ x ∈ X, w x
  · simp only [hw, ↓reduceDIte, MetricProg.eval_bind, PMF.mem_support_bind_iff] at hM
    obtain ⟨p, hp, hM'⟩ := hM
    have hp_inv := boostedKMeansPPProg_support X w hw z k hk (gjkKMeansReps δ) hp
    have hB : p.1 ⊆ X ∧ p.1.Nonempty := ⟨hp_inv.1, hp_inv.2.1⟩
    simp only [hB, and_self, ↓reduceDIte, MetricProg.eval_map, PMF.mem_support_map_iff] at hM'
    obtain ⟨v, _, rfl⟩ := hM'
    refine ⟨hp_inv.2.1.mono Finset.subset_union_left, ?_⟩
    exact (Finset.card_union_le ..).trans (Nat.add_le_add hp_inv.2.2.1 (poolCentroids_card_le v))
  · simp only [hw, ↓reduceDIte, MetricProg.eval_ret, PMF.mem_support_pure_iff] at hM
    subst hM
    refine ⟨Finset.singleton_nonempty 0, ?_⟩
    simp only [Finset.card_singleton]
    omega

/-- Snapping distortion bound for a Case-B (far-from-`B`) cluster `i` in a real inner product space:
snapping points with `D(x, B) ≤ τ · d_i` to `B` yields a distribution dominated by `(1/α) · q`
whose `N`-sample centroid achieves cost `≤ (1 + ε/2) · OPT_i` with probability `≥ 1/2`. -/
private theorem euclid_snap_cluster_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {X B : Finset E} (hBX : B ⊆ X) (hBne : B.Nonempty) (hBcard : B.card ≤ k)
    {w : E → ℝ≥0} (hw : 0 < ∑ x ∈ X, w x)
    {σi : E → ℝ≥0} (hσw : ∀ x ∈ X, σi x ≤ w x) (cstar : E)
    {OPT_total : ℝ} (hOPT_nn : 0 ≤ OPT_total)
    (hΦ_le : unconstrainedCostSet X w z B ≤ 32 * ((k : ℝ) + 1) * OPT_total)
    (hWpos : 0 < ∑ x ∈ X, (σi x : ℝ))
    (hfar : let W := ∑ x ∈ X, (σi x : ℝ)
      let OPTi := ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z
      let η_0 := if z = 1 then ε / 2 else ε / 16
      let η_add := if z = 1 then ε / 2 else ε ^ 2 / 32
      let r_i := if z = 1 then OPTi / W else Real.sqrt (OPTi / W)
      let r_add := if z = 1 then (η_add / (k : ℝ)) * (OPT_total / W)
        else Real.sqrt ((η_add / (k : ℝ)) * (OPT_total / W))
      ∀ b ∈ B, η_0 * r_i + r_add < dist cstar b) :
    let q := euclidMixPMF B hBne (dzSamplePMF X w hw z B)
    ∃ (ν : PMF E),
      (∀ x ∈ ν.support, x ∈ X) ∧
      (∀ x, euclidAlphaMin z k ε * (ν x).toReal ≤ (q x).toReal) ∧
      (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.iid ν (euclidTupleSize z ε)).toOuterMeasure
        { u : Fin (euclidTupleSize z ε) → E |
          ∑ x ∈ X, (σi x : ℝ) * dist x (tupleCentroid u) ^ z ≤
            (1 + ε / 2) * ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z }).toReal := by
  intro q
  classical
  set W : ℝ := ∑ x ∈ X, (σi x : ℝ)
  set OPTi : ℝ := ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z
  set τ : ℝ := ε / 64
  set η_add : ℝ := if z = 1 then ε / 2 else ε ^ 2 / 32
  set α_snap : ℝ := τ ^ z * η_add / (64 * (k : ℝ) * ((k : ℝ) + 1))
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hOPTi_nn : 0 ≤ OPTi := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hτpos : 0 < τ := by positivity
  have hτle : τ ≤ 1 / 64 := by dsimp only [τ]; linarith
  obtain ⟨b_c, hb_cB, hb_c_min⟩ := Finset.exists_min_image B (fun b ↦ dist cstar b) hBne
  set d_i : ℝ := dist cstar b_c
  have hdi_gt : (if z = 1 then (η_add / (k : ℝ)) * (OPT_total / W)
      else Real.sqrt ((η_add / (k : ℝ)) * (OPT_total / W))) < d_i := by
    have hfb := hfar b_c hb_cB
    have hnn1 : 0 ≤ (if z = 1 then ε / 2 else ε / 16) *
        (if z = 1 then OPTi / W else Real.sqrt (OPTi / W)) := by
      apply mul_nonneg (by split_ifs <;> positivity)
      split_ifs
      · exact div_nonneg hOPTi_nn hWpos.le
      · exact Real.sqrt_nonneg _
    linarith
  have hdi_pow_ge : (η_add / (k : ℝ)) * (OPT_total / W) ≤ d_i ^ z := by
    rcases hz with rfl | rfl
    · simp only [↓reduceIte, pow_one] at hdi_gt ⊢; linarith
    · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hdi_gt ⊢
      have hnn : 0 ≤ (η_add / (k : ℝ)) * (OPT_total / W) := by
        dsimp only [η_add]; split_ifs <;> positivity
      have hsq : Real.sqrt ((η_add / (k : ℝ)) * (OPT_total / W)) ^ 2 ≤ d_i ^ 2 := by
        nlinarith [Real.sqrt_nonneg ((η_add / (k : ℝ)) * (OPT_total / W))]
      rwa [Real.sq_sqrt hnn] at hsq
  have hnear : ∀ x : E, ∃ b ∈ B, dist x b ^ z = pointDistPow z x B := fun x ↦
    exists_mem_pointDistPow_eq z x hBne
  choose nearB hnearB_mem hnearB_eq using hnear
  let snap : E → E := fun x ↦ if dist x (nearB x) ≤ τ * d_i then nearB x else x
  have hsnap_mem : ∀ x ∈ X, snap x ∈ X := fun x hx ↦ by
    dsimp only [snap]
    split_ifs
    · exact hBX (hnearB_mem x)
    · exact hx
  have hsnap_move : ∀ x : E, dist x (snap x) ≤ 2 * τ * dist x cstar := by
    intro x
    dsimp only [snap]
    split_ifs with hle
    · have h1 : d_i ≤ dist cstar (nearB x) := hb_c_min (nearB x) (hnearB_mem x)
      have h2 : dist cstar (nearB x) ≤ dist x cstar + dist x (nearB x) := by
        have := dist_triangle cstar x (nearB x); rw [dist_comm cstar x] at this; exact this
      have h3 : (1 - τ) * d_i ≤ dist x cstar := by linarith
      have h4 : τ / (1 - τ) ≤ 2 * τ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc
        dist x (nearB x) ≤ τ * d_i := hle
        _ = (τ / (1 - τ)) * ((1 - τ) * d_i) := by field_simp [show (1 : ℝ) - τ ≠ 0 by linarith]
        _ ≤ (2 * τ) * dist x cstar :=
          mul_le_mul h4 h3 (by nlinarith [dist_nonneg (x := cstar) (y := b_c)]) (by positivity)
    · rw [dist_self]; positivity
  have hwσ : 0 < ∑ x ∈ X, σi x := by
    rw [← NNReal.coe_pos, NNReal.coe_sum]; exact hWpos
  let π_i : PMF E := weightedPMF X σi hwσ
  let πSnap : PMF E := π_i.map snap
  have hπSnap_supp : ∀ p ∈ πSnap.support, p ∈ X := by
    intro p hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact hsnap_mem x (mem_of_mem_support_weightedPMF hx)
  have hq_dom_πSnap : ∀ p : E, α_snap * (πSnap p).toReal ≤ (q p).toReal := by
    intro p
    have hq_eval : (q p).toReal =
        (1 / 2 : ℝ) * (if p ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) +
        (1 / 2 : ℝ) * ((dzSamplePMF X w hw z B) p).toReal := by
      have hwB : 0 < ∑ _x ∈ B, (1 : ℝ≥0) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact Nat.cast_pos.mpr hBne.card_pos
      have hq_unfold : q p = (1 / 2 : ℝ≥0) * (weightedPMF B (fun _ ↦ 1) hwB) p +
          ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * (dzSamplePMF X w hw z B) p := by
        unfold q euclidMixPMF
        simp only [PMF.bind_apply, tsum_bool, coinPMF_apply, ↓reduceIte, Bool.false_eq_true]
        exact add_comm _ _
      rw [hq_unfold]
      have hne1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (weightedPMF B (fun _ ↦ 1) hwB) p ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ p)
      have hne2 : ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * (dzSamplePMF X w hw z B) p ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ p)
      rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.coe_toReal]
      have hhalf1 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      have hhalf2 : ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf1, hhalf2, weightedPMF_apply_toReal]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hq_eval]
    by_cases hpB : p ∈ B
    · simp only [hpB, ↓reduceIte]
      have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
      have hBle : (B.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hBcard
      have h1 : α_snap ≤ 1 / (2 * (k : ℝ)) := by
        dsimp only [α_snap]
        have hnum : τ ^ z * η_add ≤ 1 := by
          rcases hz with rfl | rfl
          · dsimp only [τ, η_add]; simp only [↓reduceIte, pow_one]; nlinarith
          · dsimp only [τ, η_add]; simp only [OfNat.ofNat_ne_one, ↓reduceIte]
            have h1' : (ε / 64) ^ 2 ≤ 1 := by nlinarith
            have h2' : ε ^ 2 / 32 ≤ 1 := by nlinarith
            nlinarith
        have hden : 2 * (k : ℝ) ≤ 64 * (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
        calc
          τ ^ z * η_add / (64 * (k : ℝ) * ((k : ℝ) + 1))
              ≤ 1 / (64 * (k : ℝ) * ((k : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ 1 / (2 * (k : ℝ)) := one_div_le_one_div_of_le (by positivity) hden
      have h2 : 1 / (2 * (k : ℝ)) ≤ (1 / 2 : ℝ) * (1 / (B.card : ℝ)) := by
        have : (1 / 2 : ℝ) * (1 / (B.card : ℝ)) = 1 / (2 * (B.card : ℝ)) := by ring
        rw [this]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hπSnap_le1 : (πSnap p).toReal ≤ 1 := by
        have := PMF.coe_le_one πSnap p
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
      have hα_nn : 0 ≤ α_snap := by dsimp only [α_snap, η_add]; split_ifs <;> positivity
      have h3 : α_snap * (πSnap p).toReal ≤ (1 / 2 : ℝ) * (1 / (B.card : ℝ)) :=
        (mul_le_of_le_one_right hα_nn hπSnap_le1).trans (h1.trans h2)
      linarith [ENNReal.toReal_nonneg (a := (dzSamplePMF X w hw z B) p)]
    · simp only [hpB, ↓reduceIte, mul_zero, zero_add]
      by_cases hmem : p ∈ πSnap.support
      · have hpX : p ∈ X := hπSnap_supp p hmem
        have hpre : ∀ x, snap x = p → x = p ∧ τ * d_i < dist p (nearB p) := by
          intro x hxp
          dsimp only [snap] at hxp
          split_ifs at hxp with hle
          · exfalso; exact hpB (hxp ▸ hnearB_mem x)
          · subst hxp; exact ⟨rfl, lt_of_not_ge hle⟩
        have hπSnap_eq : (πSnap p).toReal = (σi p : ℝ) / W := by
          have hp_map : πSnap p = π_i p := by
            dsimp only [πSnap]
            rw [PMF.map_apply, tsum_eq_single p]
            · obtain ⟨x, _, hxp⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
              have := (hpre x hxp).1
              subst this
              simp [hxp]
            · intro x hx
              have hne : p ≠ snap x := fun h ↦ hx (hpre x h.symm).1
              simp [hne]
          rw [hp_map, weightedPMF_apply_toReal]
          simp only [hpX, ↓reduceIte, W]
        have hgt_p : τ * d_i < dist p (nearB p) := by
          obtain ⟨x, _, hxp⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          exact (hpre x hxp).2
        have hdp_ge : τ ^ z * ((η_add / (k : ℝ)) * (OPT_total / W)) ≤ pointDistPow z p B := by
          rw [← hnearB_eq p]
          have h1 : (τ * d_i) ^ z ≤ dist p (nearB p) ^ z :=
            pow_le_pow_left₀ (mul_nonneg hτpos.le dist_nonneg) hgt_p.le z
          rw [mul_pow] at h1
          exact (mul_le_mul_of_nonneg_left hdi_pow_ge (by positivity)).trans h1
        have hσp_pos : 0 < (σi p : ℝ) := by
          by_contra h0
          push Not at h0
          have h0' : (σi p : ℝ) = 0 := le_antisymm h0 (NNReal.coe_nonneg _)
          have hp0 : (πSnap p).toReal = 0 := by rw [hπSnap_eq, h0', zero_div]
          have hne0 := (PMF.mem_support_iff πSnap p).mp hmem
          exact hne0 ((ENNReal.toReal_eq_zero_iff (πSnap p)).mp hp0 |>.resolve_right
            (PMF.apply_ne_top πSnap p))
        have hwp_pos : 0 < (w p : ℝ) := lt_of_lt_of_le hσp_pos (NNReal.coe_le_coe.mpr (hσw p hpX))
        have hdp_pos : 0 < pointDistPow z p B := by
          rw [← hnearB_eq p]
          exact pow_pos (lt_of_le_of_lt (mul_nonneg hτpos.le dist_nonneg) hgt_p) z
        have hΦ_pos : 0 < unconstrainedCostSet X w z B := by
          rw [unconstrainedCostSet_eq_sum]
          exact lt_of_lt_of_le (mul_pos hwp_pos hdp_pos)
            (Finset.single_le_sum (fun x _ ↦ mul_nonneg (NNReal.coe_nonneg _)
              (pointDistPow_nonneg z x B)) hpX)
        have hOPT_pos : 0 < OPT_total := by
          by_contra h0
          push Not at h0
          have h0' : OPT_total = 0 := le_antisymm h0 hOPT_nn
          rw [h0', mul_zero] at hΦ_le
          linarith
        rw [dzSamplePMF_apply_toReal hΦ_pos hpX, hπSnap_eq]
        have hwp_ge : (σi p : ℝ) ≤ (w p : ℝ) := NNReal.coe_le_coe.mpr (hσw p hpX)
        have hnum_le : τ ^ z * (η_add / (k : ℝ)) * OPT_total * ((σi p : ℝ) / W) ≤
            (w p : ℝ) * pointDistPow z p B := by
          calc
            τ ^ z * (η_add / (k : ℝ)) * OPT_total * ((σi p : ℝ) / W)
                = (σi p : ℝ) * (τ ^ z * ((η_add / (k : ℝ)) * (OPT_total / W))) := by ring
            _ ≤ (w p : ℝ) * pointDistPow z p B :=
              mul_le_mul hwp_ge hdp_ge (by dsimp only [η_add]; split_ifs <;> positivity)
                (NNReal.coe_nonneg _)
        calc
          α_snap * ((σi p : ℝ) / W)
              = (1 / 2 : ℝ) * ((τ ^ z * (η_add / (k : ℝ)) * OPT_total * ((σi p : ℝ) / W)) /
                  (32 * ((k : ℝ) + 1) * OPT_total)) := by
            dsimp only [α_snap]
            field_simp [hkpos.ne', hOPT_pos.ne', show (k : ℝ) + 1 ≠ 0 by positivity]
            ring
          _ ≤ (1 / 2 : ℝ) * (((w p : ℝ) * pointDistPow z p B) /
                (32 * ((k : ℝ) + 1) * OPT_total)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hnum_le (by positivity)) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * (((w p : ℝ) * pointDistPow z p B) /
                unconstrainedCostSet X w z B) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) hΦ_pos hΦ_le) (by norm_num)
      · rw [PMF.mem_support_iff, not_not] at hmem
        rw [hmem, ENNReal.toReal_zero, mul_zero]
        exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hπSnap_expect : ∀ g : E → ℝ,
      ∑ p ∈ X, (πSnap p).toReal * g p = (∑ x ∈ X, (σi x : ℝ) * g (snap x)) / W := by
    intro g
    have hmap := finset_expect_map (s := X) (t := X) (p := π_i) (f := snap)
      (fun _ hx ↦ mem_of_mem_support_weightedPMF hx) (fun x hx ↦ hsnap_mem x hx) g
    rw [hmap, weightedPMF_expect]
  rcases hz with rfl | rfl
  · have hN_ge : 36 / (ε / 16) ^ 2 ≤ (euclidTupleSize 1 ε : ℝ) := by
      unfold euclidTupleSize
      simp only [↓reduceIte]
      have := Nat.le_ceil (36 / (ε / 16) ^ 2)
      push_cast; linarith
    obtain ⟨cSnap, ν, hcSnap_min, hν_supp, hν_dom, hν_prob⟩ :=
      euclid_1median_reweight_sample X πSnap hπSnap_supp (by positivity : 0 < ε / 16)
        (by linarith) hN_ge
    refine ⟨ν, hν_supp, fun x ↦ ?_, ?_⟩
    · have hα_eq : euclidAlphaMin 1 k ε = ((ε / 16) / 16) * α_snap := by
        unfold euclidAlphaMin; rfl
      rw [hα_eq]
      calc
        ((ε / 16) / 16) * α_snap * (ν x).toReal
            = α_snap * (((ε / 16) / 16) * (ν x).toReal) := by ring
        _ ≤ α_snap * (πSnap x).toReal :=
          mul_le_mul_of_nonneg_left (hν_dom x) (by dsimp only [α_snap, η_add]; positivity)
        _ ≤ (q x).toReal := hq_dom_πSnap x
    · refine hν_prob.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ fun u hu ↦ ?_))
      simp only [Set.mem_ofPred_eq, pow_one] at hu ⊢
      have hcSnap_le : ∑ p ∈ X, (πSnap p).toReal * ‖p - cSnap‖ ≤
          ∑ p ∈ X, (πSnap p).toReal * ‖p - cstar‖ := hcSnap_min cstar
      have h1 : ∑ p ∈ X, (πSnap p).toReal * ‖p - tupleCentroid u‖ ≤
          (1 + ε / 16) * ∑ p ∈ X, (πSnap p).toReal * ‖p - cstar‖ :=
        hu.trans (mul_le_mul_of_nonneg_left hcSnap_le (by positivity))
      rw [hπSnap_expect, hπSnap_expect] at h1
      have h1' : ∑ x ∈ X, (σi x : ℝ) * ‖snap x - tupleCentroid u‖ ≤
          (1 + ε / 16) * ∑ x ∈ X, (σi x : ℝ) * ‖snap x - cstar‖ := by
        rw [div_le_iff₀ hWpos] at h1
        have hrew : (1 + ε / 16) * ((∑ x ∈ X, (σi x : ℝ) * ‖snap x - cstar‖) / W) * W =
            (1 + ε / 16) * ∑ x ∈ X, (σi x : ℝ) * ‖snap x - cstar‖ := by
          field_simp [hWpos.ne']
        linarith
      have hsnap_c : ∑ x ∈ X, (σi x : ℝ) * ‖snap x - cstar‖ ≤ (1 + 2 * τ) * OPTi := by
        calc
          _ ≤ ∑ x ∈ X, (σi x : ℝ) * ((1 + 2 * τ) * dist x cstar) := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
            have htri := dist_triangle (snap x) x cstar
            rw [dist_comm (snap x) x] at htri
            rw [← dist_eq_norm]
            linarith [hsnap_move x]
          _ = (1 + 2 * τ) * OPTi := by
            dsimp only [OPTi]; simp only [pow_one]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
      have hback : ∑ x ∈ X, (σi x : ℝ) * dist x (tupleCentroid u) ≤
          (∑ x ∈ X, (σi x : ℝ) * ‖snap x - tupleCentroid u‖) + 2 * τ * OPTi := by
        calc
          _ ≤ ∑ x ∈ X, (σi x : ℝ) * (‖snap x - tupleCentroid u‖ + 2 * τ * dist x cstar) := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
            have htri := dist_triangle x (snap x) (tupleCentroid u)
            rw [dist_eq_norm (snap x)] at htri
            linarith [hsnap_move x]
          _ = (∑ x ∈ X, (σi x : ℝ) * ‖snap x - tupleCentroid u‖) + 2 * τ * OPTi := by
            simp_rw [mul_add]; rw [Finset.sum_add_distrib]
            congr 1
            dsimp only [OPTi]; simp only [pow_one]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
      have hcoef : (1 + ε / 16) * (1 + 2 * τ) + 2 * τ ≤ 1 + ε / 2 := by
        have hε_eq : ε = 64 * τ := by dsimp only [τ]; ring
        have hτ2 : τ ^ 2 ≤ τ / 64 := by
          have : τ * τ ≤ τ * (1 / 64) := mul_le_mul_of_nonneg_left hτle hτpos.le
          linarith only [this, sq τ]
        rw [hε_eq]
        have hexp : (1 + 64 * τ / 16) * (1 + 2 * τ) + 2 * τ = 1 + 8 * τ + 8 * τ ^ 2 := by ring
        linarith only [hexp, hτ2, hτpos]
      have hcomb : ∑ x ∈ X, (σi x : ℝ) * dist x (tupleCentroid u) ≤
          ((1 + ε / 16) * (1 + 2 * τ) + 2 * τ) * OPTi := by
        have h12 : ∑ x ∈ X, (σi x : ℝ) * ‖snap x - tupleCentroid u‖ ≤
            (1 + ε / 16) * ((1 + 2 * τ) * OPTi) :=
          h1'.trans (mul_le_mul_of_nonneg_left hsnap_c (by positivity))
        linarith only [hback, h12]
      exact hcomb.trans (mul_le_mul_of_nonneg_right hcoef hOPTi_nn)
  · have hN_ge : 2 / (ε / 16) ≤ (euclidTupleSize 2 ε : ℝ) := by
      unfold euclidTupleSize
      simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      have := Nat.le_ceil (2 / (ε / 16))
      push_cast; linarith
    have hInaba := inaba_centroid_prob_good X πSnap hπSnap_supp (η := ε / 16) (by positivity) hN_ge
    dsimp only at hInaba
    have hα_eq : euclidAlphaMin 2 k ε = α_snap := by
      unfold euclidAlphaMin; simp [α_snap, τ, η_add]
    refine ⟨πSnap, hπSnap_supp, fun x ↦ by rw [hα_eq]; exact hq_dom_πSnap x, ?_⟩
    refine hInaba.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ fun u hu ↦ ?_))
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hbv := bias_variance_identity X πSnap hπSnap_supp cstar
    dsimp only at hbv
    have hvar_le : ∑ p ∈ X, (πSnap p).toReal * ‖p - ∑ y ∈ X, (πSnap y).toReal • y‖ ^ 2 ≤
        ∑ p ∈ X, (πSnap p).toReal * ‖p - cstar‖ ^ 2 := by
      linarith [sq_nonneg ‖(∑ y ∈ X, (πSnap y).toReal • y) - cstar‖]
    have h1 : ∑ p ∈ X, (πSnap p).toReal * ‖p - tupleCentroid u‖ ^ 2 ≤
        (1 + ε / 16) * ∑ p ∈ X, (πSnap p).toReal * ‖p - cstar‖ ^ 2 :=
      hu.trans (mul_le_mul_of_nonneg_left hvar_le (by positivity))
    rw [hπSnap_expect, hπSnap_expect] at h1
    have h1' : ∑ x ∈ X, (σi x : ℝ) * ‖snap x - tupleCentroid u‖ ^ 2 ≤
        (1 + ε / 16) * ∑ x ∈ X, (σi x : ℝ) * ‖snap x - cstar‖ ^ 2 := by
      rw [div_le_iff₀ hWpos] at h1
      have hrew : (1 + ε / 16) * ((∑ x ∈ X, (σi x : ℝ) * ‖snap x - cstar‖ ^ 2) / W) * W =
          (1 + ε / 16) * ∑ x ∈ X, (σi x : ℝ) * ‖snap x - cstar‖ ^ 2 := by
        field_simp [hWpos.ne']
      linarith
    have hsnap_c : ∑ x ∈ X, (σi x : ℝ) * ‖snap x - cstar‖ ^ 2 ≤ (1 + 2 * τ) ^ 2 * OPTi := by
      calc
        _ ≤ ∑ x ∈ X, (σi x : ℝ) * ((1 + 2 * τ) * dist x cstar) ^ 2 := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
          have htri := dist_triangle (snap x) x cstar
          rw [dist_comm (snap x) x] at htri
          rw [← dist_eq_norm]
          have hle : dist (snap x) cstar ≤ (1 + 2 * τ) * dist x cstar := by
            linarith only [htri, hsnap_move x]
          exact pow_le_pow_left₀ dist_nonneg hle 2
        _ = (1 + 2 * τ) ^ 2 * OPTi := by
          dsimp only [OPTi]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hback : ∑ x ∈ X, (σi x : ℝ) * dist x (tupleCentroid u) ^ 2 ≤
        (1 + 2 * τ) * (∑ x ∈ X, (σi x : ℝ) * ‖snap x - tupleCentroid u‖ ^ 2) +
          (4 * τ ^ 2 + 2 * τ) * OPTi := by
      have hpt : ∀ x ∈ X, dist x (tupleCentroid u) ^ 2 ≤
          (1 + 2 * τ) * ‖snap x - tupleCentroid u‖ ^ 2 +
            (4 * τ ^ 2 + 2 * τ) * dist x cstar ^ 2 := by
        intro x _
        have htri := dist_triangle x (snap x) (tupleCentroid u)
        rw [dist_eq_norm (snap x)] at htri
        have hle : dist x (tupleCentroid u) ≤
          ‖snap x - tupleCentroid u‖ + 2 * τ * dist x cstar := by
          linarith only [htri, hsnap_move x]
        have hsq1 : dist x (tupleCentroid u) ^ 2 ≤
            (‖snap x - tupleCentroid u‖ + 2 * τ * dist x cstar) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hle 2
        have halg : (1 + 2 * τ) * ‖snap x - tupleCentroid u‖ ^ 2 +
            (4 * τ ^ 2 + 2 * τ) * dist x cstar ^ 2 -
            (‖snap x - tupleCentroid u‖ + 2 * τ * dist x cstar) ^ 2 =
            2 * τ * (‖snap x - tupleCentroid u‖ - dist x cstar) ^ 2 := by ring
        have hnn : 0 ≤ 2 * τ * (‖snap x - tupleCentroid u‖ - dist x cstar) ^ 2 := by positivity
        linarith only [hsq1, halg, hnn]
      calc
        _ ≤ ∑ x ∈ X, (σi x : ℝ) * ((1 + 2 * τ) * ‖snap x - tupleCentroid u‖ ^ 2 +
              (4 * τ ^ 2 + 2 * τ) * dist x cstar ^ 2) :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hpt x hx) (NNReal.coe_nonneg _)
        _ = (1 + 2 * τ) * (∑ x ∈ X, (σi x : ℝ) * ‖snap x - tupleCentroid u‖ ^ 2) +
              (4 * τ ^ 2 + 2 * τ) * OPTi := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ by ring
          · refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hcoef : (1 + 2 * τ) * (1 + ε / 16) * (1 + 2 * τ) ^ 2 + (4 * τ ^ 2 + 2 * τ) ≤
        1 + ε / 2 := by
      have hτ2 : τ ^ 2 ≤ τ / 64 := by
        have : τ * τ ≤ τ * (1 / 64) := mul_le_mul_of_nonneg_left hτle hτpos.le
        linarith only [this, sq τ]
      have hτ3 : τ ^ 3 ≤ τ / 64 := by
        have h1 : τ * τ ^ 2 ≤ (1 / 64) * (τ / 64) :=
          mul_le_mul hτle hτ2 (sq_nonneg τ) (by norm_num)
        have h2 : τ ^ 3 = τ * τ ^ 2 := by ring
        linarith only [h1, h2, hτpos]
      have hτ4 : τ ^ 4 ≤ τ / 64 := by
        have h1 : τ * τ ^ 3 ≤ (1 / 64) * (τ / 64) :=
          mul_le_mul hτle hτ3 (by positivity) (by norm_num)
        have h2 : τ ^ 4 = τ * τ ^ 3 := by ring
        linarith only [h1, h2, hτpos]
      have hε_eq : ε = 64 * τ := by dsimp only [τ]; ring
      rw [hε_eq]
      have hexp : (1 + 2 * τ) * (1 + 64 * τ / 16) * (1 + 2 * τ) ^ 2 + (4 * τ ^ 2 + 2 * τ) =
          1 + 12 * τ + 40 * τ ^ 2 + 56 * τ ^ 3 + 32 * τ ^ 4 := by ring
      linarith only [hexp, hτ2, hτ3, hτ4, hτpos]
    have hcomb : ∑ x ∈ X, (σi x : ℝ) * dist x (tupleCentroid u) ^ 2 ≤
        ((1 + 2 * τ) * (1 + ε / 16) * (1 + 2 * τ) ^ 2 + (4 * τ ^ 2 + 2 * τ)) * OPTi := by
      have h12 : (1 + 2 * τ) * (∑ x ∈ X, (σi x : ℝ) * ‖snap x - tupleCentroid u‖ ^ 2) ≤
          (1 + 2 * τ) * ((1 + ε / 16) * ((1 + 2 * τ) ^ 2 * OPTi)) :=
        mul_le_mul_of_nonneg_left
          (h1'.trans (mul_le_mul_of_nonneg_left hsnap_c (by positivity))) (by positivity)
      have halg : (1 + 2 * τ) * ((1 + ε / 16) * ((1 + 2 * τ) ^ 2 * OPTi)) +
          (4 * τ ^ 2 + 2 * τ) * OPTi =
          ((1 + 2 * τ) * (1 + ε / 16) * (1 + 2 * τ) ^ 2 + (4 * τ ^ 2 + 2 * τ)) * OPTi := by ring
      linarith only [hback, h12, halg]
    exact hcomb.trans (mul_le_mul_of_nonneg_right hcoef hOPTi_nn)

/-- Case-A (close-to-`B`) single-cluster bound for Euclidean clustering. -/
private theorem euclid_close_cluster_bound {E : Type*} [NormedAddCommGroup E]
    {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (X : Finset E) (σi : E → ℝ≥0) (cstar b : E)
    {OPT_total : ℝ} (hOPT_nn : 0 ≤ OPT_total) (hWpos : 0 < ∑ x ∈ X, (σi x : ℝ))
    (hd : let W := ∑ x ∈ X, (σi x : ℝ)
      let OPTi := ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z
      let η_0 := if z = 1 then ε / 2 else ε / 16
      let η_add := if z = 1 then ε / 2 else ε ^ 2 / 32
      let r_i := if z = 1 then OPTi / W else Real.sqrt (OPTi / W)
      let r_add := if z = 1 then (η_add / (k : ℝ)) * (OPT_total / W)
        else Real.sqrt ((η_add / (k : ℝ)) * (OPT_total / W))
      dist cstar b ≤ η_0 * r_i + r_add) :
    ∑ x ∈ X, (σi x : ℝ) * dist x b ^ z ≤
      (1 + ε / 2) * (∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z) +
        (ε / (2 * (k : ℝ))) * OPT_total := by
  set W : ℝ := ∑ x ∈ X, (σi x : ℝ)
  set OPTi : ℝ := ∑ x ∈ X, (σi x : ℝ) * dist x cstar ^ z
  have hOPTi_nn : 0 ≤ OPTi := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcl := cluster_cost_le_of_dist hz X σi cstar b hd
  rcases hz with rfl | rfl
  · simp only [↓reduceIte, pow_one] at hcl hd ⊢
    have hmul : W * (ε / 2 * (OPTi / W) + ε / 2 / (k : ℝ) * (OPT_total / W)) =
        (ε / 2) * OPTi + (ε / (2 * (k : ℝ))) * OPT_total := by
      field_simp [hWpos.ne', hkpos.ne']
    have hOPTi_eq : ∑ x ∈ X, (σi x : ℝ) * dist x cstar = OPTi := by simp [OPTi]
    rw [hmul, hOPTi_eq] at hcl
    linarith
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hcl hd ⊢
    have hW1 : Real.sqrt W * Real.sqrt (OPTi / W) = Real.sqrt OPTi := by
      rw [← Real.sqrt_mul hWpos.le, mul_div_cancel₀ _ hWpos.ne']
    have hW2 : Real.sqrt W * Real.sqrt (ε ^ 2 / 32 / (k : ℝ) * (OPT_total / W)) =
        Real.sqrt (ε ^ 2 / 32 / (k : ℝ) * OPT_total) := by
      rw [← Real.sqrt_mul hWpos.le]; congr 1; field_simp [hWpos.ne']
    have hlin : Real.sqrt OPTi + Real.sqrt W *
        (ε / 16 * Real.sqrt (OPTi / W) +
          Real.sqrt (ε ^ 2 / 32 / (k : ℝ) * (OPT_total / W))) =
        (1 + ε / 16) * Real.sqrt OPTi +
          Real.sqrt (ε ^ 2 / 32 / (k : ℝ) * OPT_total) := by
      have : Real.sqrt W * (ε / 16 * Real.sqrt (OPTi / W) +
          Real.sqrt (ε ^ 2 / 32 / (k : ℝ) * (OPT_total / W))) =
          ε / 16 * (Real.sqrt W * Real.sqrt (OPTi / W)) +
          Real.sqrt W * Real.sqrt (ε ^ 2 / 32 / (k : ℝ) * (OPT_total / W)) := by ring
      rw [this, hW1, hW2]; ring
    rw [hlin] at hcl
    set A : ℝ := (1 + ε / 16) * Real.sqrt OPTi
    set B : ℝ := Real.sqrt (ε ^ 2 / 32 / (k : ℝ) * OPT_total)
    have hAB : (A + B) ^ 2 ≤ (1 + ε / 8) * A ^ 2 + (1 + 8 / ε) * B ^ 2 := by
      have hsq : 0 ≤ ((ε / 8) * A - B) ^ 2 / (ε / 8) := div_nonneg (sq_nonneg _) (by positivity)
      have hexp : (1 + ε / 8) * A ^ 2 + (1 + 8 / ε) * B ^ 2 - (A + B) ^ 2 =
          ((ε / 8) * A - B) ^ 2 / (ε / 8) := by
        field_simp [hε0.ne']; ring
      linarith
    have hA2 : A ^ 2 = (1 + ε / 16) ^ 2 * OPTi := by
      dsimp only [A]; rw [mul_pow, Real.sq_sqrt hOPTi_nn]
    have hB2 : B ^ 2 = ε ^ 2 / 32 / (k : ℝ) * OPT_total := Real.sq_sqrt (by positivity)
    have hc1 : (1 + ε / 8) * (1 + ε / 16) ^ 2 ≤ 1 + ε / 2 := by
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      have hε3 : ε ^ 3 ≤ ε := by
        have : ε ^ 3 = ε * ε ^ 2 := by ring
        nlinarith [sq_nonneg ε]
      have hexp : (1 + ε / 8) * (1 + ε / 16) ^ 2 =
          1 + (1 / 4 : ℝ) * ε + (5 / 256 : ℝ) * ε ^ 2 + (1 / 2048 : ℝ) * ε ^ 3 := by ring
      linarith
    have hc2 : (1 + 8 / ε) * (ε ^ 2 / 32 / (k : ℝ)) ≤ ε / (2 * (k : ℝ)) := by
      have hnum : (1 + 8 / ε) * (ε ^ 2 / 32) ≤ ε / 2 := by
        have : (1 + 8 / ε) * (ε ^ 2 / 32) = (ε + 8) * ε / 32 := by field_simp [hε0.ne']
        nlinarith
      calc
        (1 + 8 / ε) * (ε ^ 2 / 32 / (k : ℝ)) = ((1 + 8 / ε) * (ε ^ 2 / 32)) / (k : ℝ) := by ring
        _ ≤ (ε / 2) / (k : ℝ) := div_le_div_of_nonneg_right hnum hkpos.le
        _ = ε / (2 * (k : ℝ)) := by ring
    calc
      ∑ x ∈ X, (σi x : ℝ) * dist x b ^ 2 ≤ (A + B) ^ 2 := hcl
      _ ≤ (1 + ε / 8) * A ^ 2 + (1 + 8 / ε) * B ^ 2 := hAB
      _ = (1 + ε / 8) * (1 + ε / 16) ^ 2 * OPTi +
            ((1 + 8 / ε) * (ε ^ 2 / 32 / (k : ℝ))) * OPT_total := by rw [hA2, hB2]; ring
      _ ≤ (1 + ε / 2) * OPTi + (ε / (2 * (k : ℝ))) * OPT_total :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hOPTi_nn)
          (mul_le_mul_of_nonneg_right hc2 hOPT_nn)

/-- Core success probability theorem for `euclidCenterListProg`: for any fractional assignment `σ`,
the returned set `M` satisfies `SatisfiesCenterApprox` with factor `1 + ε` with prob `≥ 1 - δ`. -/
theorem euclidCenterListProg_prob_success {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E]
    (X : Finset E) (w : E → ℝ≥0) {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    {σ : E → Fin k → ℝ≥0} (hσ : IsAssignment X w σ) :
    let inst : ClusteringInstance E := ⟨X, Set.univ, w, k⟩
    1 - δ ≤ ((euclidCenterListProg X w z k ε δ).eval.toOuterMeasure
      { M | SatisfiesCenterApprox inst z 1 ε σ M }).toReal := by
  intro inst
  by_cases hw : 0 < ∑ x ∈ X, w x
  · have hex_cstar : ∀ i : Fin k, ∃ c : E, ∀ y : E,
        ∑ x ∈ X, (σ x i : ℝ) * dist x c ^ z ≤ ∑ x ∈ X, (σ x i : ℝ) * dist x y ^ z := by
      intro i
      by_cases hWi : 0 < ∑ x ∈ X, σ x i
      · let πi : PMF E := weightedPMF X (fun x ↦ σ x i) hWi
        have hπi_supp : ∀ x ∈ πi.support, x ∈ X := fun _ hx ↦ mem_of_mem_support_weightedPMF hx
        have hWpos : (0 : ℝ) < ∑ x ∈ X, (σ x i : ℝ) := by
          rw [← NNReal.coe_sum]; exact NNReal.coe_pos.mpr hWi
        rcases hz with rfl | rfl
        · obtain ⟨c, hc⟩ := exists_euclid_1median X πi hπi_supp
          refine ⟨c, fun y ↦ ?_⟩
          have h1 := hc y
          dsimp only [πi] at h1
          simp_rw [← dist_eq_norm, weightedPMF_expect] at h1
          have h2 := (div_le_div_iff_of_pos_right hWpos).mp h1
          simpa only [pow_one] using h2
        · refine ⟨∑ x ∈ X, (πi x).toReal • x, fun y ↦ ?_⟩
          have hbv := bias_variance_identity X πi hπi_supp y
          dsimp only at hbv
          have hle : ∑ x ∈ X, (πi x).toReal * ‖x - ∑ t ∈ X, (πi t).toReal • t‖ ^ 2 ≤
              ∑ x ∈ X, (πi x).toReal * ‖x - y‖ ^ 2 := by
            linarith [sq_nonneg ‖(∑ t ∈ X, (πi t).toReal • t) - y‖]
          dsimp only [πi] at hle
          simp_rw [← dist_eq_norm, weightedPMF_expect] at hle
          exact (div_le_div_iff_of_pos_right hWpos).mp hle
      · push Not at hWi
        have h0 : ∑ x ∈ X, σ x i = 0 := le_antisymm hWi bot_le
        have hall : ∀ x ∈ X, σ x i = 0 := Finset.sum_eq_zero_iff.mp h0
        have hzero : ∀ y : E, ∑ x ∈ X, (σ x i : ℝ) * dist x y ^ z = 0 := fun y ↦
          Finset.sum_eq_zero fun x hx ↦ by simp [hall x hx]
        exact ⟨0, fun y ↦ by rw [hzero 0, hzero y]⟩
    choose cstar hcstar_min using hex_cstar
    set OPT : ℝ := assignCost X z cstar σ
    have hOPT_nn : 0 ≤ OPT := assignCost_nonneg X z cstar σ
    have hopt_le_OPT : unconstrainedOpt inst z ≤ OPT :=
      unconstrainedOpt_le_assignCost inst hk z (fun _ ↦ Set.mem_univ _) hσ
    suffices hfail : ((euclidCenterListProg X w z k ε δ).eval.toOuterMeasure
        { M | SatisfiesCenterApprox inst z 1 ε σ M }ᶜ).toReal ≤ δ by
      have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (euclidCenterListProg X w z k ε δ).eval { M | SatisfiesCenterApprox inst z 1 ε σ M }
      linarith
    unfold euclidCenterListProg
    simp only [hw, ↓reduceDIte, MetricProg.eval_bind]
    set r := gjkKMeansReps δ
    set N := euclidTupleSize z ε
    set L := euclidBlockWidth z k ε
    set R := euclidPoolReps k δ
    let GoodB : Set (Finset E × (E → ℝ)) :=
      { p | unconstrainedCostSet X w z p.1 ≤ kmeansPPFactor z k * unconstrainedOpt inst z }
    have hpre_fail : ((boostedKMeansPPProg X w hw z k r).eval.toOuterMeasure GoodBᶜ).toReal ≤
        δ / 2 := by
      have hcompl : GoodBᶜ = { p | kmeansPPFactor z k * unconstrainedOpt inst z <
          unconstrainedCostSet X w z p.1 } := by ext p; simp [GoodB]
      rw [hcompl]
      exact (boostedKMeansPPProg_prob_bad_le inst hz hk ⟨0, Set.mem_univ 0⟩ hw r).trans
        (half_pow_gjkKMeansReps_le hδ0)
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (boostedKMeansPPProg X w hw z k r).eval _ GoodB _ (error := δ / 2)
      (by positivity) ?_).trans (by linarith)
    intro p hp_supp hp_good
    have hp_inv := boostedKMeansPPProg_support X w hw z k hk r hp_supp
    have hB : p.1 ⊆ X ∧ p.1.Nonempty := ⟨hp_inv.1, hp_inv.2.1⟩
    simp only [hB, and_self, ↓reduceDIte, MetricProg.eval_map, MetricProg.sampleIID_eval]
    have hΦ_le_OPT : unconstrainedCostSet X w z p.1 ≤ 32 * ((k : ℝ) + 1) * OPT :=
      hp_good.trans (mul_le_mul (kmeansPPFactor_le z k hz) hopt_le_OPT
        (unconstrainedOpt_nonneg inst z) (by positivity))
    have hmix_eq : euclidMixPMF p.1 hB.2 (dzSamplePMFOfTable X w hw fun x ↦ p.2 x ^ z) =
        euclidMixPMF p.1 hB.2 (dzSamplePMF X w hw z p.1) := by
      congr 1
      exact dzSamplePMFOfTable_eq_dzSamplePMF fun x hx ↦ (hp_inv.2.2.2 x hx).2
    rw [hmix_eq]
    set q : PMF E := euclidMixPMF p.1 hB.2 (dzSamplePMF X w hw z p.1)
    have hq_supp : ∀ x ∈ q.support, x ∈ X := fun _ hx ↦
      mem_of_mem_support_euclidMixPMF hB.1 hB.2 (fun _ h ↦ mem_of_mem_support_dzSamplePMF h) hx
    have hαpos : 0 < euclidAlphaMin z k ε := euclidAlphaMin_pos hk hε0
    have hαle1 : euclidAlphaMin z k ε ≤ 1 := euclidAlphaMin_le_one hz hk hε0 hε1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      unfold N euclidTupleSize; split_ifs <;> positivity
    have hNL : (N : ℝ) * Real.exp (-euclidAlphaMin z k ε * (L : ℝ)) ≤ 1 / 4 := by
      have hceil : (1 / euclidAlphaMin z k ε) * Real.log (4 * (N : ℝ)) ≤ (L : ℝ) := by
        unfold L euclidBlockWidth
        have := Nat.le_ceil ((1 / euclidAlphaMin z k ε) * Real.log (4 * (N : ℝ)))
        push_cast; linarith
      have hprod : Real.log (4 * (N : ℝ)) ≤ euclidAlphaMin z k ε * (L : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hceil hαpos.le
        have h2 : euclidAlphaMin z k ε * ((1 / euclidAlphaMin z k ε) * Real.log (4 * (N : ℝ))) =
            Real.log (4 * (N : ℝ)) := by field_simp [hαpos.ne']
        linarith
      calc
        (N : ℝ) * Real.exp (-euclidAlphaMin z k ε * (L : ℝ))
            = (N : ℝ) * Real.exp (-(euclidAlphaMin z k ε * (L : ℝ))) := by ring_nf
        _ ≤ (N : ℝ) * Real.exp (-Real.log (4 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hN_pos.le
        _ = (N : ℝ) * (4 * (N : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = 1 / 4 := by field_simp [hN_pos.ne']
    have hR_bound : Real.exp (-(1 / 4 : ℝ) * (R : ℝ)) ≤ δ / (2 * (k : ℝ)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hceil : 4 * Real.log (2 * (k : ℝ) / δ) ≤ (R : ℝ) := by
        unfold R euclidPoolReps
        have := Nat.le_ceil (4 * Real.log (2 * (k : ℝ) / δ))
        push_cast; linarith
      calc
        Real.exp (-(1 / 4 : ℝ) * (R : ℝ))
            ≤ Real.exp (-Real.log (2 * (k : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (2 * (k : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (2 * (k : ℝ)) := by field_simp [hδ0.ne', hkpos.ne']
    let IsHard : Fin k → Prop := fun i ↦
      let W := ∑ x ∈ X, (σ x i : ℝ)
      let OPTi := ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z
      let η_0 := if z = 1 then ε / 2 else ε / 16
      let η_add := if z = 1 then ε / 2 else ε ^ 2 / 32
      let r_i := if z = 1 then OPTi / W else Real.sqrt (OPTi / W)
      let r_add := if z = 1 then (η_add / (k : ℝ)) * (OPT / W)
        else Real.sqrt ((η_add / (k : ℝ)) * (OPT / W))
      0 < W ∧ ∀ b ∈ p.1, η_0 * r_i + r_add < dist (cstar i) b
    let Gi : Fin k → Set (Fin N → E) := fun i ↦
      { u : Fin N → E | ∑ x ∈ X, (σ x i : ℝ) * dist x (tupleCentroid u) ^ z ≤
        (1 + ε / 2) * ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z }
    let BadV : Set (Fin (R * (N * L)) → E) :=
      ⋃ i : Fin k, { v | IsHard i ∧ ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
        (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i }
    rw [PMF.toOuterMeasure_map_apply]
    have hpre_sub : (fun v ↦ p.1 ∪ poolCentroids v) ⁻¹'
        { M | SatisfiesCenterApprox inst z 1 ε σ M }ᶜ ⊆ BadV := by
      intro v hv
      by_contra hnot
      apply hv
      have hex_c : ∀ i : Fin k, ∃ y ∈ p.1 ∪ poolCentroids v,
          ∑ x ∈ X, (σ x i : ℝ) * dist x y ^ z ≤
            (1 + ε / 2) * (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) +
              (ε / (2 * (k : ℝ))) * OPT := by
        intro i
        by_cases hWi : 0 < ∑ x ∈ X, (σ x i : ℝ)
        · by_cases hhi : IsHard i
          · have hex_hit : ∃ (rep : Fin R) (idx : Fin N → Fin (N * L)),
                (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∈ Gi i := by
              by_contra hnone
              push Not at hnone
              exact hnot (Set.mem_iUnion.mpr ⟨i, ⟨hhi, hnone⟩⟩)
            obtain ⟨rep, idx, hhit⟩ := hex_hit
            refine ⟨tupleCentroid fun j ↦ v (finProdFinEquiv (rep, idx j)),
              Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨(rep, idx), Finset.mem_univ _, rfl⟩), ?_⟩
            have hle : ∑ x ∈ X, (σ x i : ℝ) * dist x (tupleCentroid fun j ↦
                v (finProdFinEquiv (rep, idx j))) ^ z ≤
                (1 + ε / 2) * ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z := hhit
            have hnn : 0 ≤ (ε / (2 * (k : ℝ))) * OPT := by positivity
            linarith
          · have hex_b : ∃ b ∈ p.1,
                let W := ∑ x ∈ X, (σ x i : ℝ)
                let OPTi := ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z
                let η_0 := if z = 1 then ε / 2 else ε / 16
                let η_add := if z = 1 then ε / 2 else ε ^ 2 / 32
                let r_i := if z = 1 then OPTi / W else Real.sqrt (OPTi / W)
                let r_add := if z = 1 then (η_add / (k : ℝ)) * (OPT / W)
                  else Real.sqrt ((η_add / (k : ℝ)) * (OPT / W))
                dist (cstar i) b ≤ η_0 * r_i + r_add := by
              by_contra hnone
              push Not at hnone
              exact hhi ⟨hWi, fun b hb ↦ lt_of_not_ge (hnone b hb)⟩
            obtain ⟨b, hbB, hdb⟩ := hex_b
            exact ⟨b, Finset.mem_union_left _ hbB,
              euclid_close_cluster_bound hz hk hε0 hε1 X (fun x ↦ σ x i) (cstar i) b
                hOPT_nn hWi hdb⟩
        · push Not at hWi
          have hW0 : ∑ x ∈ X, (σ x i : ℝ) = 0 :=
            le_antisymm hWi (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
          have hσ0 : ∀ x ∈ X, (σ x i : ℝ) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ NNReal.coe_nonneg _).mp hW0
          obtain ⟨b₀, hb₀⟩ := hp_inv.2.1
          refine ⟨b₀, Finset.mem_union_left _ hb₀, ?_⟩
          rw [Finset.sum_eq_zero fun x hx ↦ by simp [hσ0 x hx]]
          have h1 : 0 ≤ (1 + ε / 2) * ∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          have h2 : 0 ≤ ε / (2 * (k : ℝ)) * OPT := by positivity
          linarith
      choose C hCM hCcost using hex_c
      change SatisfiesCenterApprox inst z 1 ε σ (p.1 ∪ poolCentroids v)
      rw [satisfiesCenterApprox_iff]
      refine ⟨C, hCM, fun S _ ↦ ?_⟩
      have hS_le : OPT ≤ assignCost X z S σ := by
        dsimp only [OPT]
        rw [assignCost_eq_sum, assignCost_eq_sum]
        exact Finset.sum_le_sum fun i _ ↦ hcstar_min i (S i)
      have hsum_cost : assignCost X z C σ ≤ (1 + ε) * OPT := by
        rw [assignCost_eq_sum]
        calc
          ∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * dist x (C i) ^ z
              ≤ ∑ i : Fin k, ((1 + ε / 2) * (∑ x ∈ X, (σ x i : ℝ) * dist x (cstar i) ^ z) +
                  (ε / (2 * (k : ℝ))) * OPT) := Finset.sum_le_sum fun i _ ↦ hCcost i
          _ = (1 + ε / 2) * OPT + (k : ℝ) * ((ε / (2 * (k : ℝ))) * OPT) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← assignCost_eq_sum]
          _ = (1 + ε) * OPT := by
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
            field_simp [hk_ne]; ring
      exact hsum_cost.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hpre_sub)).trans ?_
    have hunion : (Cslib.Probability.PMF.iid q (R * (N * L))).toOuterMeasure BadV ≤
        ∑ i : Fin k, (Cslib.Probability.PMF.iid q (R * (N * L))).toOuterMeasure
          { v | IsHard i ∧ ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
            (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i } := by
      calc
        _ ≤ ∑' i : Fin k, (Cslib.Probability.PMF.iid q (R * (N * L))).toOuterMeasure
              { v | IsHard i ∧ ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
                (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i } :=
          MeasureTheory.measure_iUnion_le _
        _ = _ := tsum_fintype _
    have hterm : ∀ i : Fin k,
        ((Cslib.Probability.PMF.iid q (R * (N * L))).toOuterMeasure
          { v | IsHard i ∧ ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
            (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i }).toReal ≤
        δ / (2 * (k : ℝ)) := by
      intro i
      by_cases hhi : IsHard i
      · have hσw : ∀ x ∈ X, σ x i ≤ w x := fun x hx ↦ by
          rw [← isAssignment_iff.mp hσ x hx]
          exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)
        obtain ⟨ν, hν_supp, hν_dom, hν_prob⟩ := euclid_snap_cluster_approx hz hk hε0 hε1
          hB.1 hB.2 hp_inv.2.2.1 hw hσw (cstar i) hOPT_nn hΦ_le_OPT hhi.1 hhi.2
        have hsub : { v : Fin (R * (N * L)) → E | IsHard i ∧
            ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
              (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i } ⊆
            { v : Fin (R * (N * L)) → E |
              ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
                (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i } := fun _ h ↦ h.2
        exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub)).trans
          ((superset_reps_miss_prob_le X q ν hq_supp hν_supp hαpos hαle1 hν_dom hNL
            (Gi i) hν_prob).trans hR_bound)
      · have hemp : { v : Fin (R * (N * L)) → E | IsHard i ∧
            ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
              (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i } = ∅ := by
          ext v; simp [hhi]
        rw [hemp, PMF.toOuterMeasure_apply]
        simp only [Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
        positivity
    have htoR : ((Cslib.Probability.PMF.iid q (R * (N * L))).toOuterMeasure BadV).toReal ≤
        ∑ i : Fin k, ((Cslib.Probability.PMF.iid q (R * (N * L))).toOuterMeasure
          { v | IsHard i ∧ ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
            (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i }).toReal := by
      calc
        _ ≤ (∑ i : Fin k, (Cslib.Probability.PMF.iid q (R * (N * L))).toOuterMeasure
              { v | IsHard i ∧ ∀ rep : Fin R, ∀ idx : Fin N → Fin (N * L),
                (fun j ↦ v (finProdFinEquiv (rep, idx j))) ∉ Gi i }).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦
            Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hunion
        _ = _ := ENNReal.toReal_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    calc
      _ ≤ ∑ _i : Fin k, δ / (2 * (k : ℝ)) :=
        htoR.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
      _ = (k : ℝ) * (δ / (2 * (k : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = δ / 2 := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        field_simp [hk_ne]
  · push Not at hw
    have hw0 : ∑ x ∈ X, w x = 0 := le_antisymm hw bot_le
    have hall : ∀ x ∈ X, w x = 0 := Finset.sum_eq_zero_iff.mp hw0
    have hsat : SatisfiesCenterApprox inst z 1 ε σ {0} := by
      rw [satisfiesCenterApprox_iff]
      refine ⟨fun _ ↦ 0, fun _ ↦ Finset.mem_singleton_self 0, fun S _ ↦ ?_⟩
      have hσ0 : ∀ x ∈ X, ∀ i : Fin k, σ x i = 0 := fun x hx i ↦ by
        have hsum := isAssignment_iff.mp hσ x hx
        rw [hall x hx] at hsum
        exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      have hcost0 : assignCost X z (fun _ ↦ 0) σ = 0 := by
        rw [assignCost_eq_sum]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun x hx ↦ by simp [hσ0 x hx i]
      rw [hcost0]
      exact mul_nonneg (by positivity) (assignCost_nonneg ..)
    unfold euclidCenterListProg
    have hnot : ¬ 0 < ∑ x ∈ X, w x := by rw [hw0]; exact lt_irrefl 0
    have hmem : ({0} : Finset E) ∈ { M | SatisfiesCenterApprox inst z 1 ε σ M } := hsat
    simp only [hnot, ↓reduceDIte, MetricProg.eval_ret, PMF.toOuterMeasure_pure_apply, hmem,
      ↓reduceIte, ENNReal.toReal_one]
    linarith

/-- **Euclidean `(1 + ε)` Center-List Theorem (`[bgjk20]`, `main.tex:399`)**: In any real inner
product space `E`, for `z ∈ {1, 2}`, `k > 0`, and `0 < ε ≤ 1`, `euclidCenterListProg` outputs a
nonempty finite set `M ⊆ E` of size `≤ euclidSizeBound z k ε (1/100)` (`(k/ε)^{O(1/ε)}` for `z = 2`
and `(k/ε)^{O(1/ε²)}` for `z = 1`) in time `O(|X| · |M|)` such that for every valid fractional
assignment `σ`, `M` contains a `(1 + ε)`-approximate `k`-tuple with probability `≥ 99/100`. -/
theorem euclidean_center_list {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (X : Finset E) (w : E → ℝ≥0) {z k : ℕ} (hz : z = 1 ∨ z = 2) (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let inst : ClusteringInstance E := ⟨X, Set.univ, w, k⟩
    let prog := euclidCenterListProg X w z k ε (1 / 100)
    (∀ M ∈ prog.eval.support, M.Nonempty ∧ M.card ≤ euclidSizeBound z k ε (1 / 100)) ∧
    prog.cost ≤ (2 * (gjkKMeansReps (1 / 100) + 1) + 1) * X.card *
      euclidSizeBound z k ε (1 / 100) ∧
    ∀ σ : E → Fin k → ℝ≥0, IsAssignment X w σ →
      (99 / 100 : ℝ) ≤ (prog.eval.toOuterMeasure
        { M | SatisfiesCenterApprox inst z 1 ε σ M }).toReal := by
  refine ⟨fun M hM ↦ euclidCenterListProg_support X w hk ε (1 / 100) hM,
    euclidCenterListProg_cost_le X w hk ε (1 / 100), fun σ hσ ↦ ?_⟩
  have h := euclidCenterListProg_prob_success X w hz hk hε0 hε1
    (by norm_num : (0 : ℝ) < 1 / 100) hσ
  dsimp only at h
  linarith

/-! ## Section 2: Sharp `2^{Ω(1/ε)}` Lower Bound for Theorem 7 (`main.tex:462`) -/

/-- **Exponential-in-`1/ε` Lower Bound for Euclidean `k`-means Center Lists (`k = 2`)**:
On the `8q` standard basis vectors `{e_0, ..., e_{8q-1}} ⊂ ℝ^{8q}` with unit weights and `k = 2`,
for `0 < ε ≤ 1 / (64 q)`, ANY finite center set `J ⊂ ℝ^{8q}` that satisfies the `1`-universal weak
coreset center-approximation property (`SatisfiesCenterApprox inst 2 1 ε σ J`) for every balanced
2-partition `σ` MUST have size `|J| ≥ 2^q / (8 q + 1) = 2^{Ω(1/ε)}`. -/
theorem euclidean_kmeans_uwc_size_lower_bound (q : ℕ) (hq : 1 ≤ q) {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (64 * (q : ℝ))) :
    let m : ℕ := 4 * q
    let E := EuclideanSpace ℝ (Fin (2 * m))
    let e : Fin (2 * m) → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let X : Finset E := Finset.univ.image e
    let inst : ClusteringInstance E := ⟨X, Set.univ, fun _ ↦ 1, 2⟩
    ∀ J : Finset E,
      (∀ σ : E → Fin 2 → ℝ≥0, IsAssignment X (fun _ ↦ 1) σ →
        SatisfiesCenterApprox inst 2 1 ε σ J) →
      ((2 : ℝ) ^ q) / (8 * (q : ℝ) + 1) ≤ (J.card : ℝ) := by
  classical
  intro m E e X inst J hJ
  have hm_pos : 0 < m := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have he_inj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have h1 := congrArg (fun v : E ↦ v i) hij
    simp [e, hne] at h1
  let μ : Finset (Fin (2 * m)) → E := fun A ↦ ((m : ℝ)⁻¹) • ∑ i ∈ A, e i
  have hμ_coord : ∀ (A : Finset (Fin (2 * m))) (j : Fin (2 * m)),
      (μ A) j = if j ∈ A then (m : ℝ)⁻¹ else 0 := by
    intro A j
    dsimp only [μ]
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    have hsingle : ∑ i ∈ A, (e i) j = if j ∈ A then 1 else 0 := by
      simp [e, PiLp.single_apply]
    rw [hsingle]
    split_ifs <;> ring
  have hsub_apply : ∀ (u v : E) (j : Fin (2 * m)), (u - v) j = u j - v j := by
    intro u v j
    dsimp only [E] at u v
    rw [WithLp.ofLp_sub]
    rfl
  have hμ_dist_sq : ∀ A B : Finset (Fin (2 * m)), A.card = m → B.card = m →
      ‖μ A - μ B‖ ^ 2 = (2 * ((A \ B).card : ℝ)) / (m : ℝ) ^ 2 := by
    intro A B hA hB
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ j : Fin (2 * m), ‖(μ A - μ B) j‖ ^ 2 =
        if j ∈ A \ B ∨ j ∈ B \ A then ((m : ℝ) ^ 2)⁻¹ else 0 := by
      intro j
      simp only [hsub_apply, hμ_coord, Real.norm_eq_abs, sq_abs]
      by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;>
        simp [hjA, hjB, Finset.mem_sdiff, inv_pow]
    simp_rw [hpt]
    have hcard_eq : (A \ B).card = (B \ A).card := by
      have h1 := Finset.card_sdiff_add_card_inter A B
      have h2 := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at h2
      omega
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hfilt : (Finset.univ.filter fun j : Fin (2 * m) ↦ j ∈ A \ B ∨ j ∈ B \ A) =
        (A \ B) ∪ (B \ A) := by ext j; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_union_of_disjoint hdisj,
      ← hcard_eq, nsmul_eq_mul]
    push_cast
    field_simp [hm_real.ne']
    ring
  let Balanced : Finset (Finset (Fin (2 * m))) := Finset.univ.filter fun A ↦ A.card = m
  have hcover : ∀ A ∈ Balanced, ∃ c ∈ J, ‖c - μ A‖ ^ 2 < 2 * ε := by
    intro A hA
    have hAcard : A.card = m := (Finset.mem_filter.mp hA).2
    let σA : E → Fin 2 → ℝ≥0 := fun x r ↦
      if h : ∃ i, e i = x then
        if (r = 0 ∧ h.choose ∈ A) ∨ (r = 1 ∧ h.choose ∉ A) then 1 else 0
      else 0
    have hσA_eval : ∀ i : Fin (2 * m),
        σA (e i) 0 = (if i ∈ A then 1 else 0) ∧ σA (e i) 1 = (if i ∉ A then 1 else 0) := by
      intro i
      have hex : ∃ j, e j = e i := ⟨i, rfl⟩
      have hch : hex.choose = i := he_inj hex.choose_spec
      constructor <;> simp [σA, hex, hch]
    have hσA_ass : IsAssignment X (fun _ ↦ 1) σA := by
      rw [isAssignment_iff]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Fin.sum_univ_two, (hσA_eval i).1, (hσA_eval i).2]
      by_cases hi : i ∈ A <;> simp [hi]
    obtain ⟨C, hCJ, hCopt⟩ := satisfiesCenterApprox_iff.mp (hJ σA hσA_ass)
    have hbound := hCopt (fun r ↦ if r = 0 then μ A else μ Aᶜ) (fun _ ↦ Set.mem_univ _)
    have hcost_form : ∀ S : Fin 2 → E,
        assignCost X 2 S σA =
          (∑ i ∈ A, ‖e i - S 0‖ ^ 2) + (∑ i ∈ Aᶜ, ‖e i - S 1‖ ^ 2) := by
      intro S
      rw [assignCost_eq_sum, Fin.sum_univ_two]
      have hX_sum : ∀ f : E → ℝ, ∑ x ∈ X, f x = ∑ i : Fin (2 * m), f (e i) := fun f ↦
        Finset.sum_image fun i _ j _ hij ↦ he_inj hij
      rw [hX_sum, hX_sum]
      congr 1
      · simp_rw [(hσA_eval _).1, dist_eq_norm]
        have hite : ∀ i : Fin (2 * m),
            ((if i ∈ A then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) * ‖e i - S 0‖ ^ 2 =
              if i ∈ A then ‖e i - S 0‖ ^ 2 else 0 := fun i ↦ by split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      · simp_rw [(hσA_eval _).2, dist_eq_norm]
        have hite : ∀ i : Fin (2 * m),
            ((if i ∉ A then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) * ‖e i - S 1‖ ^ 2 =
              if i ∉ A then ‖e i - S 1‖ ^ 2 else 0 := fun i ↦ by split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    have hcluster_bv : ∀ (B : Finset (Fin (2 * m))) (hB : B.card = m) (c : E),
        ∑ i ∈ B, ‖e i - c‖ ^ 2 = ((m : ℝ) - 1) + (m : ℝ) * ‖c - μ B‖ ^ 2 := by
      intro B hB c
      have hcross : ∑ i ∈ B, ⟪e i - μ B, μ B - c⟫ = 0 := by
        rw [← sum_inner]
        have hzero : ∑ i ∈ B, (e i - μ B) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hB, ← Nat.cast_smul_eq_nsmul ℝ m (μ B)]
          dsimp only [μ]
          rw [smul_smul, mul_inv_cancel₀ hm_real.ne', one_smul, sub_self]
        rw [hzero, inner_zero_left]
      have hvar : ∑ i ∈ B, ‖e i - μ B‖ ^ 2 = (m : ℝ) - 1 := by
        have hpt : ∀ i ∈ B, ‖e i - μ B‖ ^ 2 = 1 - (m : ℝ)⁻¹ := by
          intro i hi
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ j : Fin (2 * m), ‖(e i - μ B) j‖ ^ 2 =
              if j = i then (1 - (m : ℝ)⁻¹) ^ 2
              else if j ∈ B then ((m : ℝ)⁻¹) ^ 2 else 0 := by
            intro j
            simp only [hsub_apply, hμ_coord, e, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
            by_cases hji : j = i
            · subst hji; simp [hi]
            · by_cases hjB : j ∈ B <;> simp [hji, hjB]
          simp_rw [hterm]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : ∑ j ∈ Finset.univ.erase i,
              (if j = i then (1 - (m : ℝ)⁻¹) ^ 2 else if j ∈ B then ((m : ℝ)⁻¹) ^ 2 else 0) =
              ((m : ℝ) - 1) * ((m : ℝ)⁻¹) ^ 2 := by
            have heq : ∑ j ∈ Finset.univ.erase i,
                (if j = i then (1 - (m : ℝ)⁻¹) ^ 2 else if j ∈ B then ((m : ℝ)⁻¹) ^ 2 else 0) =
                ∑ j ∈ B.erase i, ((m : ℝ)⁻¹) ^ 2 := by
              calc
                _ = ∑ j ∈ Finset.univ.erase i, (if j ∈ B then ((m : ℝ)⁻¹) ^ 2 else 0) :=
                  Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
                _ = ∑ j ∈ (Finset.univ.erase i).filter (· ∈ B), ((m : ℝ)⁻¹) ^ 2 :=
                  (Finset.sum_filter _ _).symm
                _ = ∑ j ∈ B.erase i, ((m : ℝ)⁻¹) ^ 2 :=
                  Finset.sum_congr (by ext j; simp [Finset.mem_erase]) fun _ _ ↦ rfl
            rw [heq, Finset.sum_const, Finset.card_erase_of_mem hi, hB, nsmul_eq_mul]
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hrest]
          field_simp [hm_real.ne']
          ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, hB, nsmul_eq_mul]
        field_simp [hm_real.ne']
      have hexp : ∑ i ∈ B, ‖e i - c‖ ^ 2 =
          (∑ i ∈ B, ‖e i - μ B‖ ^ 2) + 2 * (∑ i ∈ B, ⟪e i - μ B, μ B - c⟫) +
          (m : ℝ) * ‖μ B - c‖ ^ 2 := by
        have hpt : ∀ i : Fin (2 * m), ‖e i - c‖ ^ 2 =
            ‖e i - μ B‖ ^ 2 + 2 * ⟪e i - μ B, μ B - c⟫ + ‖μ B - c‖ ^ 2 := fun i ↦ by
          have : e i - c = (e i - μ B) + (μ B - c) := by abel
          rw [this, norm_add_sq_real]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          hB, nsmul_eq_mul]
      rw [hexp, hvar, hcross, mul_zero, add_zero, norm_sub_rev]
    have hAc_card : Aᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]; omega
    rw [hcost_form, hcost_form, hcluster_bv A hAcard (C 0), hcluster_bv Aᶜ hAc_card (C 1),
      hcluster_bv A hAcard, hcluster_bv Aᶜ hAc_card] at hbound
    simp only [↓reduceIte, one_ne_zero, sub_self, norm_zero, sq, mul_zero, add_zero] at hbound
    refine ⟨C 0, hCJ 0, ?_⟩
    have hnn1 : 0 ≤ (m : ℝ) * ‖C 1 - μ Aᶜ‖ ^ 2 := by positivity
    have hm_lt : (m : ℝ) * ‖C 0 - μ A‖ ^ 2 ≤ ε * (2 * ((m : ℝ) - 1)) := by linarith
    have hstrict : ε * (2 * ((m : ℝ) - 1)) < (m : ℝ) * (2 * ε) := by linarith
    nlinarith
  choose rep hrepJ hrepDist using hcover
  have hfiber_le : ∀ c ∈ J, (Balanced.filter fun A ↦ ‖c - μ A‖ ^ 2 < 2 * ε).card ≤
      (∑ r ∈ Finset.range (q + 1), m.choose r) ^ 2 := by
    intro c _
    by_cases hne : (Balanced.filter fun A ↦ ‖c - μ A‖ ^ 2 < 2 * ε).Nonempty
    · obtain ⟨A₀, hA₀⟩ := hne
      have hA₀_card : A₀.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₀).1).2
      have hA₀_dist : ‖c - μ A₀‖ ^ 2 < 2 * ε := (Finset.mem_filter.mp hA₀).2
      have hA₀c_card : A₀ᶜ.card = m := by
        rw [Finset.card_compl, Fintype.card_fin, hA₀_card]; omega
      let S_out := A₀.powerset.filter fun D ↦ D.card ≤ q
      let S_in := A₀ᶜ.powerset.filter fun D ↦ D.card ≤ q
      have hinj : (Balanced.filter fun B ↦ ‖c - μ B‖ ^ 2 < 2 * ε).card ≤ (S_out ×ˢ S_in).card := by
        refine Finset.card_le_card_of_injOn (fun B ↦ (A₀ \ B, B \ A₀)) ?_ ?_
        · intro B hB
          have hBcard : B.card = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
          have hBdist : ‖c - μ B‖ ^ 2 < 2 * ε := (Finset.mem_filter.mp hB).2
          have hμ_le : ‖μ A₀ - μ B‖ ^ 2 < 8 * ε := by
            have htri : ‖μ A₀ - μ B‖ ≤ ‖c - μ A₀‖ + ‖c - μ B‖ := by
              have : μ A₀ - μ B = (c - μ B) - (c - μ A₀) := by abel
              rw [this]; exact (norm_sub_le _ _).trans (by linarith)
            have hsq : ‖μ A₀ - μ B‖ ^ 2 ≤ 2 * ‖c - μ A₀‖ ^ 2 + 2 * ‖c - μ B‖ ^ 2 := by
              nlinarith [sq_nonneg (‖c - μ A₀‖ - ‖c - μ B‖), norm_nonneg (μ A₀ - μ B)]
            linarith
          rw [hμ_dist_sq A₀ B hA₀_card hBcard] at hμ_le
          have hdiff_lt : ((A₀ \ B).card : ℝ) < (q : ℝ) + 1 := by
            have h1 : 2 * ((A₀ \ B).card : ℝ) < 8 * ε * (m : ℝ) ^ 2 := by
              exact (div_lt_iff₀ (sq_pos_of_pos hm_real)).mp hμ_le
            have hm_q : (m : ℝ) = 4 * (q : ℝ) := by dsimp only [m]; push_cast; ring
            have hεq : 64 * (q : ℝ) * ε ≤ 1 := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (q : ℝ))).mp hε_le
              linarith
            have h2 : 8 * ε * (m : ℝ) ^ 2 ≤ 2 * (q : ℝ) := by
              rw [hm_q]
              have : 8 * ε * (4 * (q : ℝ)) ^ 2 = 2 * (q : ℝ) * (64 * (q : ℝ) * ε) := by ring
              rw [this]
              exact mul_le_of_le_one_right (by positivity) hεq
            linarith
          have hdiff_le : (A₀ \ B).card ≤ q := by
            have : (A₀ \ B).card < q + 1 := by exact_mod_cast hdiff_lt
            omega
          have hsym_card : (B \ A₀).card = (A₀ \ B).card := by
            have h1 := Finset.card_sdiff_add_card_inter A₀ B
            have h2 := Finset.card_sdiff_add_card_inter B A₀
            rw [Finset.inter_comm] at h2
            omega
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
            S_out, S_in]
          refine ⟨⟨Finset.sdiff_subset, hdiff_le⟩, ⟨?_, hsym_card ▸ hdiff_le⟩⟩
          intro x hx
          exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        · intro B₁ _ B₂ _ heq
          have h1 : A₀ \ B₁ = A₀ \ B₂ := congrArg Prod.fst heq
          have h2 : B₁ \ A₀ = B₂ \ A₀ := congrArg Prod.snd heq
          ext x
          by_cases hx : x ∈ A₀
          · constructor <;> intro hB
            · by_contra hnot
              have : x ∈ A₀ \ B₂ := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
              rw [← h1] at this
              exact (Finset.mem_sdiff.mp this).2 hB
            · by_contra hnot
              have : x ∈ A₀ \ B₁ := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
              rw [h1] at this
              exact (Finset.mem_sdiff.mp this).2 hB
          · constructor <;> intro hB
            · have : x ∈ B₁ \ A₀ := Finset.mem_sdiff.mpr ⟨hB, hx⟩
              rw [h2] at this
              exact (Finset.mem_sdiff.mp this).1
            · have : x ∈ B₂ \ A₀ := Finset.mem_sdiff.mpr ⟨hB, hx⟩
              rw [← h2] at this
              exact (Finset.mem_sdiff.mp this).1
      have hcount : ∀ T : Finset (Fin (2 * m)), T.card = m →
          (T.powerset.filter fun D ↦ D.card ≤ q).card = ∑ r ∈ Finset.range (q + 1), m.choose r := by
        intro T hT
        have hbi : (Finset.range (q + 1)).biUnion (fun r ↦ T.powersetCard r) =
            T.powerset.filter fun D ↦ D.card ≤ q := by
          ext D
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
            Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨r, hr, hDT, rfl⟩; exact ⟨hDT, by omega⟩
          · rintro ⟨hDT, hcard⟩; exact ⟨D.card, by omega, hDT, rfl⟩
        rw [← hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.card_powersetCard, hT]
        · intro r₁ _ r₂ _ hne
          exact Finset.disjoint_left.mpr fun D h1 h2 ↦
            hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [Finset.card_product, hcount A₀ hA₀_card, hcount A₀ᶜ hA₀c_card, ← sq] at hinj
      exact hinj
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hbal_card : Balanced.card = (2 * m).choose m := by
    have : Balanced = (Finset.univ : Finset (Fin (2 * m))).powersetCard m := by
      ext A; simp [Balanced, Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have htotal_le : (2 * m).choose m ≤ J.card * (∑ r ∈ Finset.range (q + 1), m.choose r) ^ 2 := by
    rw [← hbal_card]
    have hsub : Balanced ⊆ J.biUnion fun c ↦ Balanced.filter fun A ↦ ‖c - μ A‖ ^ 2 < 2 * ε := by
      intro A hA
      exact Finset.mem_biUnion.mpr ⟨rep A hA, hrepJ A hA, Finset.mem_filter.mpr ⟨hA, hrepDist A hA⟩⟩
    calc
      Balanced.card ≤ (J.biUnion fun c ↦ Balanced.filter fun A ↦ ‖c - μ A‖ ^ 2 < 2 * ε).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ c ∈ J, (Balanced.filter fun A ↦ ‖c - μ A‖ ^ 2 < 2 * ε).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ J, (∑ r ∈ Finset.range (q + 1), m.choose r) ^ 2 := Finset.sum_le_sum hfiber_le
      _ = J.card * (∑ r ∈ Finset.range (q + 1), m.choose r) ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul]
  have htail : ((∑ r ∈ Finset.range (q + 1), m.choose r : ℕ) : ℝ) ≤ (256 / 27 : ℝ) ^ q := by
    have hbinom : ∑ r ∈ Finset.range (m + 1), ((m.choose r : ℕ) : ℝ) * (1 / 3 : ℝ) ^ r =
        (4 / 3 : ℝ) ^ m := by
      have h := add_pow (1 / 3 : ℝ) (1 : ℝ) m
      rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] at h
      rw [h]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one, mul_comm]
    have h1 : (1 / 3 : ℝ) ^ q * ((∑ r ∈ Finset.range (q + 1), m.choose r : ℕ) : ℝ) ≤
        (4 / 3 : ℝ) ^ m := by
      rw [Nat.cast_sum, Finset.mul_sum, ← hbinom]
      have hsub : Finset.range (q + 1) ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
      calc
        ∑ r ∈ Finset.range (q + 1), (1 / 3 : ℝ) ^ q * (m.choose r : ℝ)
            ≤ ∑ r ∈ Finset.range (q + 1), (m.choose r : ℝ) * (1 / 3 : ℝ) ^ r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrq : r ≤ q := by have := Finset.mem_range.mp hr; omega
          have hpow : (1 / 3 : ℝ) ^ q ≤ (1 / 3 : ℝ) ^ r :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hrq
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ ≤ ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * (1 / 3 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hpow_eq : (4 / 3 : ℝ) ^ m / (1 / 3 : ℝ) ^ q = (256 / 27 : ℝ) ^ q := by
      dsimp only [m]
      rw [pow_mul]
      have : ((4 / 3 : ℝ) ^ 4) / (1 / 3 : ℝ) = 256 / 27 := by norm_num
      rw [← div_pow, this]
    rw [← hpow_eq, le_div_iff₀ (by positivity)]
    linarith
  have hcentral : (16 : ℝ) ^ (2 * q) / (8 * (q : ℝ) + 1) ≤ ((2 * m).choose m : ℝ) := by
    have hsum_all : ∑ r ∈ Finset.range (2 * m + 1), (2 * m).choose r = 2 ^ (2 * m) :=
      Nat.sum_range_choose (2 * m)
    have hmax : ∀ r ∈ Finset.range (2 * m + 1), (2 * m).choose r ≤ (2 * m).choose m :=
      fun r _ ↦ by simpa using Nat.choose_le_middle r (2 * m)
    have hnat : 2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m).choose m := by
      calc
        2 ^ (2 * m) = ∑ r ∈ Finset.range (2 * m + 1), (2 * m).choose r := hsum_all.symm
        _ ≤ ∑ _r ∈ Finset.range (2 * m + 1), (2 * m).choose m := Finset.sum_le_sum hmax
        _ = (2 * m + 1) * (2 * m).choose m := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hreal : (2 : ℝ) ^ (2 * m) ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast hnat
    have hm_eq : 2 * (m : ℝ) + 1 = 8 * (q : ℝ) + 1 := by dsimp only [m]; push_cast; ring
    have hpow_eq : (2 : ℝ) ^ (2 * m) = (16 : ℝ) ^ (2 * q) := by
      have : 2 * m = 4 * (2 * q) := by dsimp only [m]; omega
      rw [this, pow_mul]; norm_num
    rw [hm_eq, hpow_eq] at hreal
    exact (div_le_iff₀' (by positivity)).mpr hreal
  have hcast : ((2 * m).choose m : ℝ) ≤
      (J.card : ℝ) * (((∑ r ∈ Finset.range (q + 1), m.choose r : ℕ) : ℝ) ^ 2) := by
    exact_mod_cast htotal_le
  have hJ_mul : (16 : ℝ) ^ (2 * q) / (8 * (q : ℝ) + 1) ≤
    (J.card : ℝ) * (256 / 27 : ℝ) ^ (2 * q) := by
    have hsq : (((∑ r ∈ Finset.range (q + 1), m.choose r : ℕ) : ℝ) ^ 2) ≤
      (256 / 27 : ℝ) ^ (2 * q) := by
      calc
        _ ≤ ((256 / 27 : ℝ) ^ q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htail 2
        _ = (256 / 27 : ℝ) ^ (2 * q) := by rw [← pow_mul, mul_comm q 2]
    exact hcentral.trans (hcast.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)))
  have hbase_ge : (2 : ℝ) ^ q ≤ ((16 : ℝ) / (256 / 27 : ℝ)) ^ (2 * q) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) q
  calc
    (2 : ℝ) ^ q / (8 * (q : ℝ) + 1)
        ≤ ((16 : ℝ) / (256 / 27 : ℝ)) ^ (2 * q) / (8 * (q : ℝ) + 1) :=
      div_le_div_of_nonneg_right hbase_ge (by positivity)
    _ = ((16 : ℝ) ^ (2 * q) / (8 * (q : ℝ) + 1)) / (256 / 27 : ℝ) ^ (2 * q) := by
      rw [div_pow, div_div, div_div, mul_comm ((256 / 27 : ℝ) ^ (2 * q))]
    _ ≤ (J.card : ℝ) := (div_le_iff₀ (by positivity)).mpr hJ_mul

end Papers.arxiv_2305_16890
