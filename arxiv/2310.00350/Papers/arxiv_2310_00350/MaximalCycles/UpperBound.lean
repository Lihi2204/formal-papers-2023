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

public import Papers.arxiv_2310_00350.MaximalCycles.Measurability
public import Papers.arxiv_2310_00350.MaximalCycles.GridConnectivity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Maximal $\pi$-Value on the Flat Torus: Birth Lower Bound and Upper Scaling Bound

Proves the birth-radius lower bound via the first moment of connected $k$-subsets $N_k(r_n)$,
combines it with the uniform logarithmic connectivity bound from `MaximalCycles.GridConnectivity`
via `kClusterMaxPi_le_div`, and establishes the upper-bound half of **Theorem 6.6** (`main.tex`
Section 6.3 and Appendix B, lines 667–686):
$\mathbb{P}(\Pi^{(k)}_{\max} \le n^{1/(d(k-1)) + \varepsilon}) \to 1$ for all $d \ge 1$,
$k \ge 2$, and $\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2310_00350.clusterSize_lt_of_torusNumConnectedSubsets_eq_zero`:
  deterministic implication from $N_k(r) = 0$ to $N_r(v) < k$ for every vertex $v$.
- `Papers.arxiv_2310_00350.lintegral_torusNumConnectedSubsets_le`:
  first-moment upper bound on $\mathbb{E}[N_k(r)]$ on `FlatTorus d`.
- `Papers.arxiv_2310_00350.tendsto_prob_torusNumConnectedSubsets_eq_zero`:
  birth-radius bound $\mathbb{P}(N_k(r_n) = 0) \to 1$ at $\lambda_n = n^{-1/(k-1) - \delta}$.
- `Papers.arxiv_2310_00350.tendsto_torusKClusterMaxPi_upper`:
  upper-bound half of Theorem 6.6.

## Source correspondence

- `main.tex` Section 6.3 (lines 567–573) and Appendix B (lines 667–686): upper bound on
  $\Pi^{(k)}_{\max}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Birth Lower Bound via Connected $k$-Subsets $N_k(r_n)$ -/

section BirthLowerBound

/-- Every connected finite simple graph on at least `k ≥ 1` vertices contains a connected induced
subgraph on `k` vertices. -/
private lemma exists_connected_subset_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
      ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).Connected := by
  intro k hk hle
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · obtain ⟨v₀⟩ := hG.nonempty
      refine ⟨{v₀}, Finset.card_singleton v₀, ?_⟩
      have : Nonempty (({v₀} : Finset V) : Set V) :=
        ⟨⟨v₀, Finset.mem_coe.mpr (Finset.mem_singleton_self v₀)⟩⟩
      exact ⟨fun a b ↦ by
        have ha : a.1 = v₀ := by simpa using a.2
        have hb : b.1 = v₀ := by simpa using b.2
        rw [Subtype.ext (ha.trans hb.symm)]⟩
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨S, hScard, hSconn⟩ := ih hm1 (by omega)
      have hS_lt : S.card < Fintype.card V := by omega
      have hex_out : ∃ w : V, w ∉ S := by
        by_contra hall
        push Not at hall
        have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ] at hS_lt
        exact lt_irrefl _ hS_lt
      obtain ⟨w, hw⟩ := hex_out
      obtain ⟨⟨u₀, hu₀⟩⟩ := hSconn.nonempty
      obtain ⟨p⟩ := hG.preconnected u₀ w
      have hex_edge : ∀ {x y : V} (q : G.Walk x y), x ∈ S → y ∉ S →
          ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
        intro x y q
        induction q with
        | nil => intro hx hy; exact absurd hx hy
        | @cons x₁ x₂ x₃ h₁₂ q' ihq =>
          intro hx₁ hx₃
          by_cases hx₂ : x₂ ∈ S
          · exact ihq hx₂ hx₃
          · exact ⟨x₁, hx₁, x₂, hx₂, h₁₂⟩
      obtain ⟨a, haS, b, hbS, hab⟩ := hex_edge p (Finset.mem_coe.mp hu₀) hw
      classical
      let S' : Finset V := insert b S
      have hsub : (S : Set V) ⊆ (S' : Set V) := Finset.coe_subset.mpr (Finset.subset_insert b S)
      refine ⟨S', by rw [Finset.card_insert_of_notMem hbS, hScard], ?_⟩
      have : Nonempty (S' : Set V) := ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_insert_self b S)⟩⟩
      have hreach_a (v : (S' : Set V)) :
          (G.induce (S' : Set V)).Reachable v ⟨a, hsub (Finset.mem_coe.mpr haS)⟩ := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp v.2) with hvb | hvS
        · have hadj : (G.induce (S' : Set V)).Adj v ⟨a, hsub (Finset.mem_coe.mpr haS)⟩ := by
            change G.Adj v.1 a
            rw [hvb]
            exact hab.symm
          exact hadj.reachable
        · obtain ⟨q⟩ := hSconn.preconnected ⟨v.1, Finset.mem_coe.mpr hvS⟩
            ⟨a, Finset.mem_coe.mpr haS⟩
          let φ : G.induce (S : Set V) →g G.induce (S' : Set V) :=
            { toFun := fun z ↦ ⟨z.1, hsub z.2⟩
              map_rel' := fun h ↦ h }
          exact (q.map φ).reachable
      exact ⟨fun x y ↦ (hreach_a x).trans (hreach_a y).symm⟩

/-- Deterministic birth lower bound: if `torusNumConnectedSubsets r k ω = 0` (`1 ≤ k`), then
every vertex of `ω.pts` has `clusterSize < k` at threshold `r`. -/
theorem clusterSize_lt_of_torusNumConnectedSubsets_eq_zero {d k : ℕ} (hk : 1 ≤ k) {r : ℝ≥0}
    {ω : PointConfig (FlatTorus d)} (h0 : torusNumConnectedSubsets (r : ℝ) k ω = 0) :
    ∀ v : ω.pts,
      @clusterSize ω.pts (torusConfig_pts_finite ω).fintype ⊤ (torusDistWeight ω) r v < k := by
  let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
  intro v
  by_contra hge
  push Not at hge
  have hstd : standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) r =
      gilbertConfigGraph (r : ℝ) ω := by
    ext a b
    simp only [standardSublevel_adj, SimpleGraph.top_adj, gilbertConfigGraph_adj_iff]
    exact and_congr_right fun _ ↦ by rw [← NNReal.coe_le_coe, torusDistWeight_mk]
  rw [clusterSize_eq_ncard_supp, hstd] at hge
  let C := (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk v
  have hC_fin : C.supp.Finite := Set.toFinite C.supp
  let _instC : Fintype C.supp := hC_fin.fintype
  have hC_card : k ≤ Fintype.card C.supp := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hge
  have hC_conn : ((gilbertConfigGraph (r : ℝ) ω).induce C.supp).Connected := by
    have : Nonempty C.supp := ⟨⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha_eq : (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk a.1 = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp a.2
    have hb_eq : (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk b.1 = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp b.2
    have hreach : (gilbertConfigGraph (r : ℝ) ω).Reachable a.1 b.1 :=
      SimpleGraph.ConnectedComponent.eq.mp (ha_eq.trans hb_eq.symm)
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {x y : ω.pts} (q : (gilbertConfigGraph (r : ℝ) ω).Walk x y)
        (hx : x ∈ C.supp) (hy : y ∈ C.supp),
        ((gilbertConfigGraph (r : ℝ) ω).induce C.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y q
      induction q with
      | nil => intro hx _; exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ h₁₂ q' ih =>
        intro hx₁ hx₃
        have hx₂ : x₂ ∈ C.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr h₁₂.symm.reachable).trans hx₁
        have hadj' : ((gilbertConfigGraph (r : ℝ) ω).induce C.supp).Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := h₁₂
        exact hadj'.reachable.trans (ih hx₂ hx₃)
    exact hwalk w a.2 b.2
  obtain ⟨S, hScard, hSconn⟩ := exists_connected_subset_card_eq hC_conn k hk hC_card
  let T : Set (FlatTorus d) := (fun u : C.supp ↦ u.1.1) '' (S : Set C.supp)
  have hinj : Injective (fun u : C.supp ↦ u.1.1) := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hT_sub : T ⊆ ω.pts := by rintro _ ⟨u, _, rfl⟩; exact u.1.2
  have hT_card : T.ncard = k := by
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hScard]
  have hT_conn :
      (SimpleGraph.geometricGraph (Subtype.val : T → FlatTorus d) (r : ℝ)).Connected := by
    let e : (S : Set C.supp) ≃ T :=
      Equiv.ofBijective (fun u ↦ ⟨u.1.1.1, u.1, u.2, rfl⟩)
        ⟨fun a b h ↦ Subtype.ext (hinj (Subtype.mk.inj h)),
         fun ⟨_, u, hu, h⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext h⟩⟩
    let iso : ((gilbertConfigGraph (r : ℝ) ω).induce C.supp).induce (S : Set C.supp) ≃g
        SimpleGraph.geometricGraph (Subtype.val : T → FlatTorus d) (r : ℝ) :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          rw [SimpleGraph.geometricGraph_adj]
          change _ ↔ (gilbertConfigGraph (r : ℝ) ω).Adj a.1.1 b.1.1
          rw [gilbertConfigGraph_adj_iff]
          exact and_congr_left' (by
            constructor
            · intro hne h; exact hne (congrArg e (Subtype.ext (Subtype.ext h)))
            · intro hne h; exact hne (Subtype.mk.inj (Subtype.mk.inj (e.injective h)))) }
    exact iso.connected_iff.mp hSconn
  have hpos : 0 < torusNumConnectedSubsets (r : ℝ) k ω := by
    rw [torusNumConnectedSubsets_def]
    have hfin : {A : Set (FlatTorus d) | A ⊆ ω.pts ∧ A.ncard = k ∧
        (SimpleGraph.geometricGraph (Subtype.val : A → FlatTorus d) (r : ℝ)).Connected}.Finite :=
      (torusConfig_pts_finite ω).powerset.subset fun _ h ↦ h.1
    exact (Set.ncard_pos hfin).mpr ⟨T, hT_sub, hT_card, hT_conn⟩
  omega

/-- First-moment upper bound for connected `k`-subsets $N_k(r)$ on `FlatTorus d` (`main.tex:670`):
valid for all `1 ≤ d`, `1 ≤ k`, `0 ≤ r`, and `n : ℝ≥0`. -/
theorem lintegral_torusNumConnectedSubsets_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {r : ℝ}
    (hr : 0 ≤ r) (n : ℝ≥0) :
    ∫⁻ ω, (torusNumConnectedSubsets r k ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) ≤
      ENNReal.ofReal (((n : ℝ) ^ k / (Nat.factorial k : ℝ)) *
        (((((k - 1 : ℕ) : ℝ) * r) ^ d * unitBallVolume d) ^ (k - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [lintegral_torusNumConnectedSubsets hd r (m + 1) n]
  let E : Set (Fin (m + 1) → FlatTorus d) := {x | (SimpleGraph.geometricGraph x r).Connected}
  let R₀ : ℝ := (m : ℝ) * r
  have hR₀ : 0 ≤ R₀ := by positivity
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ FlatTorus d) 0
  have hmp_split : MeasurePreserving e.symm
      ((flatTorusHaarMeasure d).prod (Measure.pi fun _ : Fin m ↦ flatTorusHaarMeasure d))
      (Measure.pi fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) 0).symm e
  have hE_meas : MeasurableSet E :=
    measurableSet_geometricGraph_invariant (m + 1) r SimpleGraph.Connected
  have hpt (x₀ : FlatTorus d) (x' : Fin m → FlatTorus d) :
      E.indicator (1 : (Fin (m + 1) → FlatTorus d) → ℝ≥0∞) (Fin.cons x₀ x') ≤
        (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R₀).indicator 1 x' := by
    by_cases hconn : Fin.cons x₀ x' ∈ E
    · rw [indicator_of_mem hconn]
      have hx' : x' ∈ Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R₀ := fun j _ ↦ by
        have hdist := dist_le_pred_mul_of_geometricGraph_connected hr hconn j.succ 0
        simpa [R₀, Metric.mem_closedBall] using hdist
      rw [indicator_of_mem hx', Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem hconn]
      exact zero_le
  have hint_le : ∫⁻ x : Fin (m + 1) → FlatTorus d, E.indicator 1 x
      ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) ≤
      ENNReal.ofReal ((R₀ ^ d * unitBallVolume d) ^ m) := by
    rw [← hmp_split.lintegral_comp_emb e.symm.measurableEmbedding,
      MeasureTheory.lintegral_prod (fun p ↦ E.indicator 1 (e.symm p))
        ((measurable_one.indicator hE_meas).comp e.symm.measurable).aemeasurable]
    calc ∫⁻ x₀ : FlatTorus d,
            ∫⁻ x' : Fin m → FlatTorus d, E.indicator 1 (e.symm (x₀, x'))
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
            ∂flatTorusHaarMeasure d
        = ∫⁻ x₀ : FlatTorus d,
            ∫⁻ x' : Fin m → FlatTorus d, E.indicator 1 (Fin.cons x₀ x')
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
            ∂flatTorusHaarMeasure d := by
          refine lintegral_congr fun x₀ ↦ lintegral_congr fun x' ↦ ?_
          change E.indicator 1 (Fin.insertNth 0 x₀ x') = E.indicator 1 (Fin.cons x₀ x')
          simp only [Fin.insertNth_zero]
          rfl
      _ ≤ ∫⁻ x₀ : FlatTorus d,
            ∫⁻ x' : Fin m → FlatTorus d,
              (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R₀).indicator 1 x'
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
            ∂flatTorusHaarMeasure d :=
          lintegral_mono fun x₀ ↦ lintegral_mono fun x' ↦ hpt x₀ x'
      _ = ∫⁻ x₀ : FlatTorus d,
            (flatTorusHaarMeasure d (Metric.closedBall x₀ R₀)) ^ m
            ∂flatTorusHaarMeasure d := by
          refine lintegral_congr fun x₀ ↦ ?_
          rw [lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall),
            Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∫⁻ _x₀ : FlatTorus d,
            (ENNReal.ofReal (R₀ ^ d * unitBallVolume d)) ^ m
            ∂flatTorusHaarMeasure d :=
          lintegral_mono fun x₀ ↦
            pow_le_pow_left' (flatTorusHaarMeasure_closedBall_le x₀ hR₀) m
      _ = ENNReal.ofReal ((R₀ ^ d * unitBallVolume d) ^ m) := by
          rw [lintegral_const, measure_univ, mul_one,
            ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg hR₀ d) (unitBallVolume_nonneg d))]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by positivity
  have hpref : ((n : ℝ≥0∞) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ≥0∞)) =
      ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hfac_pos,
      ENNReal.ofReal_pow (NNReal.coe_nonneg n), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast]
  calc ((n : ℝ≥0∞) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ≥0∞)) *
          ∫⁻ x : Fin (m + 1) → FlatTorus d, E.indicator 1 x
            ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d)
      ≤ ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          ENNReal.ofReal ((R₀ ^ d * unitBallVolume d) ^ m) := by
        rw [hpref]
        exact mul_le_mul_right hint_le _
    _ = ENNReal.ofReal (((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          ((R₀ ^ d * unitBallVolume d) ^ m)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          (((((m + 1 - 1 : ℕ) : ℝ) * r) ^ d * unitBallVolume d) ^ (m + 1 - 1))) := by
        simp [R₀]

/-- **Birth lower bound** (`main.tex:676`): for `1 ≤ d`, `2 ≤ k`, and `0 < δ`, with
$\lambda_n = n^{-1/(k-1) - \delta}$ and $r_n = (\lambda_n / n)^{1/d}$, we have
$\mathbb{P}(N_k(r_n) = 0) \to 1$. -/
theorem tendsto_prob_torusNumConnectedSubsets_eq_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    let r : ℕ → ℝ := fun n ↦
      (((n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) - δ)) / (n : ℝ)) ^ (1 / (d : ℝ))
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusNumConnectedSubsets (r n) k ω = 0}) atTop (𝓝 1) := by
  intro r
  have hk1 : 1 ≤ k := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hω_nonneg : 0 ≤ unitBallVolume d := unitBallVolume_nonneg d
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set C : ℝ := (((((k - 1 : ℕ) : ℝ) ^ d * unitBallVolume d) ^ (k - 1)) /
    (Nat.factorial k : ℝ))
  have hC_nonneg : 0 ≤ C := by positivity
  have htail_zero : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(((k : ℝ) - 1) * δ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(((k : ℝ) - 1) * δ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (mul_pos hkm1_pos hδ)).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using hpow.const_mul C
  have hcompl_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusNumConnectedSubsets (r n) k ω ≠ 0}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htail_zero
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr_nonneg : 0 ≤ r n := Real.rpow_nonneg (by positivity) _
    have hmarkov :
        (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d))
          {ω | torusNumConnectedSubsets (r n) k ω ≠ 0} ≤
        ∫⁻ ω, (torusNumConnectedSubsets (r n) k ω : ℝ≥0∞)
          ∂poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d) := by
      have hmeas : MeasurableSet {ω : PointConfig (FlatTorus d) |
          torusNumConnectedSubsets (r n) k ω ≠ 0} :=
        ((measurable_torusNumConnectedSubsets d (r n) k) (measurableSet_singleton 0)).compl
      rw [← lintegral_indicator_one hmeas]
      refine lintegral_mono fun ω ↦ ?_
      by_cases hne : torusNumConnectedSubsets (r n) k ω ≠ 0
      · rw [indicator_of_mem hne, Pi.one_apply]
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
      · rw [indicator_of_notMem hne]
        exact zero_le
    have hbd := hmarkov.trans (lintegral_torusNumConnectedSubsets_le hd hk1 hr_nonneg (n : ℝ≥0))
    have hrd : (r n) ^ d = (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) - δ) / (n : ℝ) := by
      rw [show (r n) ^ d = (r n) ^ ((d : ℝ)) from (Real.rpow_natCast _ d).symm]
      dsimp only [r]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have h_alg : (((n : ℝ) ^ k / (Nat.factorial k : ℝ)) *
        (((((k - 1 : ℕ) : ℝ) * r n) ^ d * unitBallVolume d) ^ (k - 1))) =
        C * (n : ℝ) ^ (-(((k : ℝ) - 1) * δ)) := by
      have h1 : ((((k - 1 : ℕ) : ℝ) * r n) ^ d * unitBallVolume d) ^ (k - 1) =
          ((((k - 1 : ℕ) : ℝ) ^ d * unitBallVolume d) ^ (k - 1)) *
            ((r n) ^ d) ^ (k - 1) := by
        simp only [mul_pow]; ring
      have h2 : (n : ℝ) ^ k * ((r n) ^ d) ^ (k - 1) =
          (n : ℝ) * ((n : ℝ) * (r n) ^ d) ^ (k - 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
      have h3 : (n : ℝ) * (r n) ^ d = (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) - δ) := by
        rw [hrd, mul_div_cancel₀ _ hn_pos.ne']
      have h4 : (n : ℝ) * ((n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) - δ)) ^ (k - 1) =
          (n : ℝ) ^ (-(((k : ℝ) - 1) * δ)) := by
        calc (n : ℝ) * ((n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) - δ)) ^ (k - 1)
            = (n : ℝ) ^ (1 : ℝ) *
                (n : ℝ) ^ ((-(1 / ((k : ℝ) - 1)) - δ) * ((k - 1 : ℕ) : ℝ)) := by
              rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          _ = (n : ℝ) ^ (1 + (-(1 / ((k : ℝ) - 1)) - δ) * ((k - 1 : ℕ) : ℝ)) :=
              (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(((k : ℝ) - 1) * δ)) := by
              congr 1
              rw [Nat.cast_sub hk1]
              field_simp [hkm1_pos.ne']
              ring
      rw [h1, show ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) *
            (((((k - 1 : ℕ) : ℝ) ^ d * unitBallVolume d) ^ (k - 1)) * ((r n) ^ d) ^ (k - 1)) =
            C * ((n : ℝ) ^ k * ((r n) ^ d) ^ (k - 1)) by dsimp only [C]; ring,
        h2, h3, h4]
    rw [NNReal.coe_natCast, h_alg] at hbd
    rw [Measure.real, ← ENNReal.toReal_ofReal (mul_nonneg hC_nonneg (Real.rpow_nonneg hn_pos.le _))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
  have h1 : Tendsto (fun n : ℕ ↦ 1 -
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusNumConnectedSubsets (r n) k ω ≠ 0}) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hcompl_zero
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hmeas : MeasurableSet {ω : PointConfig (FlatTorus d) |
      torusNumConnectedSubsets (r n) k ω = 0} :=
    (measurable_torusNumConnectedSubsets d (r n) k) (measurableSet_singleton 0)
  have hcompl_eq : {ω : PointConfig (FlatTorus d) | torusNumConnectedSubsets (r n) k ω ≠ 0} =
      {ω : PointConfig (FlatTorus d) | torusNumConnectedSubsets (r n) k ω = 0}ᶜ := rfl
  rw [hcompl_eq, probReal_compl_eq_one_sub hmeas]
  ring

end BirthLowerBound

/-! ### 2. Upper-Bound Half of Theorem 6.6 -/

section UpperBoundScaling

/-- **Upper-bound half of Theorem 6.6** (`main.tex:685`): for all `1 ≤ d`, `2 ≤ k`, and `0 < ε`,
$\lim_{n \to \infty} \mathbb{P}(\Pi^{(k)}_{\max} \le n^{1/(d(k-1)) + \varepsilon}) = 1$. -/
theorem tendsto_torusKClusterMaxPi_upper {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusKClusterMaxPi d k ω ≤
          (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε)}) atTop (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set δ : ℝ := (d : ℝ) * ε / 2
  have hδ : 0 < δ := by positivity
  let r : ℕ → ℝ := fun n ↦
    (((n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) - δ)) / (n : ℝ)) ^ (1 / (d : ℝ))
  let C_d : ℝ := 2 * (4 * Real.sqrt (d : ℝ)) ^ d
  let R : ℕ → ℝ := fun n ↦ (C_d * Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (d : ℝ))
  have hbirth := tendsto_prob_torusNumConnectedSubsets_eq_zero hd hk hδ
  have hdeath := tendsto_prob_torusGraph_connected_log hd
  have hlog_rpow : Tendsto (fun n : ℕ ↦ C_d * Real.log (n : ℝ) * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_mul_rpow_neg_geom 1 hδ).const_mul C_d
    rw [mul_zero] at h
    exact h.congr fun n ↦ by dsimp only [C_d]; ring
  have hcomb : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusNumConnectedSubsets (r n) k ω = 0} +
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (gilbertConfigGraph (R n) ω).Connected} - 1) atTop (𝓝 1) := by
    dsimp only at hbirth hdeath
    have h := (hbirth.add hdeath).sub_const 1
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomb tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d))))
  filter_upwards [eventually_ge_atTop 3,
    hlog_rpow.eventually (eventually_le_nhds (zero_lt_one (α := ℝ)))] with n hn3 hlog_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hCd_pos : 0 < C_d := by positivity
  have hr_pos : 0 < r n := Real.rpow_pos_of_pos (by positivity) _
  have hR_pos : 0 < R n := Real.rpow_pos_of_pos (by positivity) _
  have hratio_le : R n / r n ≤ (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε) := by
    have hr_pow : (r n) ^ d = (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) - δ) / (n : ℝ) := by
      rw [show (r n) ^ d = (r n) ^ (d : ℝ) from (Real.rpow_natCast _ d).symm]
      dsimp only [r]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hR_pow : (R n) ^ d = C_d * Real.log (n : ℝ) / (n : ℝ) := by
      rw [show (R n) ^ d = (R n) ^ (d : ℝ) from (Real.rpow_natCast _ d).symm]
      dsimp only [R]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hpow_le : (R n / r n) ^ d ≤
        ((n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε)) ^ d := by
      rw [div_pow, hR_pow, hr_pow, div_div_div_cancel_right₀ hn_pos.ne',
        ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      have hexp1 : (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε) * (d : ℝ) =
          1 / ((k : ℝ) - 1) + 2 * δ := by
        dsimp only [δ]; field_simp [hd_pos.ne', hkm1_pos.ne']
      rw [hexp1, show 1 / ((k : ℝ) - 1) + 2 * δ = δ + (1 / ((k : ℝ) - 1) + δ) by ring,
        Real.rpow_add hn_pos, show -(-(1 / ((k : ℝ) - 1)) - δ) = 1 / ((k : ℝ) - 1) + δ by ring]
      have h1 : C_d * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
        have := mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hn_pos.le δ)
        rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one,
          one_mul] at this
        exact this
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
    by_contra hgt
    push Not at hgt
    exact (pow_lt_pow_left₀ hgt (Real.rpow_nonneg hn_pos.le _) (by omega : d ≠ 0)).not_ge hpow_le
  let A : Set (PointConfig (FlatTorus d)) := {ω | torusNumConnectedSubsets (r n) k ω = 0}
  let B : Set (PointConfig (FlatTorus d)) := {ω | (gilbertConfigGraph (R n) ω).Connected}
  let C_ev : Set (PointConfig (FlatTorus d)) :=
    {ω | torusKClusterMaxPi d k ω ≤ (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε)}
  have hAm : MeasurableSet A :=
    (measurable_torusNumConnectedSubsets d (r n) k) (measurableSet_singleton 0)
  have hBm : MeasurableSet B := measurable_torusGraph_connected d (R n)
  have hAB_sub : A ∩ B ⊆ C_ev := by
    rintro ω ⟨hA, hB⟩
    let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
    let r_nn : ℝ≥0 := ⟨r n, hr_pos.le⟩
    let R_nn : ℝ≥0 := ⟨R n, hR_pos.le⟩
    have hsmall : ∀ v : ω.pts, clusterSize (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) r_nn v < k :=
      clusterSize_lt_of_torusNumConnectedSubsets_eq_zero (by omega) hA
    have hstdR : standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) R_nn =
        gilbertConfigGraph (R n) ω := by
      ext a b
      simp only [standardSublevel_adj, SimpleGraph.top_adj, gilbertConfigGraph_adj_iff]
      exact and_congr_right fun _ ↦ by rw [← NNReal.coe_le_coe, torusDistWeight_mk]; rfl
    have hconnR :
        (standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) R_nn).Connected := by
      rwa [hstdR]
    have hpi := kClusterMaxPi_le_div (show (0 : ℝ≥0) < r_nn from NNReal.coe_lt_coe.mp hr_pos)
      hsmall hconnR
    change torusKClusterMaxPi d k ω ≤ (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) + ε)
    rw [torusKClusterMaxPi_def]
    exact hpi.trans hratio_le
  let μ := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)
  have hunion : μ.real (A ∩ B)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ := by
    rw [compl_inter]
    exact measureReal_union_le Aᶜ Bᶜ
  rw [probReal_compl_eq_one_sub (hAm.inter hBm), probReal_compl_eq_one_sub hAm,
    probReal_compl_eq_one_sub hBm] at hunion
  have hmono : μ.real (A ∩ B) ≤ μ.real C_ev := measureReal_mono hAB_sub
  linarith

end UpperBoundScaling

end Papers.arxiv_2310_00350
