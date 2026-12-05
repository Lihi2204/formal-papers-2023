module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Filippi, Gianfranco Guastaroba,
   Lorenzo Peirano, and M. Grazia Speranza, "Incorporating time-dependent demand patterns in the
   optimal location of capacitated charging stations", arXiv:2301.05077 (v1),
   https://arxiv.org/abs/2301.05077v1. Original paper copyright (c) 2023 Carlo Filippi,
   Gianfranco Guastaroba, Lorenzo Peirano, and M. Grazia Speranza, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_05077.MultiPeriod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Aggregation Relaxation and Uniform-Demand Equivalence

This module establishes the structural relationship between the multi-period (`MP-CFL`) and
single-period (`SP-CFL`) charging location models: demand-weighted time aggregation under horizon
divisibility `R_k ∣ T`, the global lower-bound inequality on optimal objective values, sharpness of
horizon divisibility, and exact equivalence under temporally uniform demand `d_i^t = d_i / T`.

## Main declarations

- `Papers.arxiv_2301_05077.timeAggAssignment`,
  `Papers.arxiv_2301_05077.spObjective_timeAggAssignment`,
  `Papers.arxiv_2301_05077.IsMPFeasible.isSPFeasible_timeAggAssignment`,
  `Papers.arxiv_2301_05077.spObjective_le_mpObjective_of_isSPOptimal`: Demand-weighted time
  aggregation from `MP-CFL` to `SP-CFL` under `R_k ∣ T` and global lower bound on optimal values.
- `Papers.arxiv_2301_05077.exists_isMPFeasible_not_isSPFeasible_of_not_dvd`: Sharpness
  counterexample showing horizon boundary truncation when `R_k ∤ T`.
- `Papers.arxiv_2301_05077.IsSPFeasible.isMPFeasible_const_of_uniform`,
  `Papers.arxiv_2301_05077.mpObjective_const_of_uniform`,
  `Papers.arxiv_2301_05077.isSPOptimal_iff_isMPOptimal_const_of_uniform`: Exact lifting and
  optimality equivalence between `SP-CFL` and `MP-CFL` under temporally uniform demand.

## Source correspondence

- Implicit uniform-demand assumption of `SP-CFL` and comparison with `MP-CFL`: Section 1
  (lines 148–149, 191–192), `\label{sec:MP-CFLP}` (Section 3.2, lines 418–431), and
  `\label{sec:WCAnalysis}` (Section 4, lines 498–500) of `arXiv:2301.05077v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

variable {I J K L : Type*}

/-- Demand-weighted time-aggregated single-period assignment associated with a multi-period
assignment `x`, falling back to the uniform time average at nodes with zero aggregate demand. -/
noncomputable def timeAggAssignment {T : ℕ}
    (d : Fin T → I → ℝ) (x : Fin T → I → J → K → ℝ) (i : I) (j : J) (k : K) : ℝ :=
  if aggNodeDemand d i = 0 then
    (∑ t : Fin T, x t i j k) / (T : ℝ)
  else
    (∑ t : Fin T, d t i * x t i j k) / aggNodeDemand d i

theorem timeAggAssignment_def {T : ℕ}
    (d : Fin T → I → ℝ) (x : Fin T → I → J → K → ℝ) (i : I) (j : J) (k : K) :
    timeAggAssignment d x i j k =
      if aggNodeDemand d i = 0 then
        (∑ t : Fin T, x t i j k) / (T : ℝ)
      else
        (∑ t : Fin T, d t i * x t i j k) / aggNodeDemand d i := by
  rfl

/-- Time-aggregating a time-constant assignment `fun _ ↦ x` over a positive horizon `0 < T`
recovers `x`. -/
@[simp]
theorem timeAggAssignment_const {T : ℕ} (hT : 0 < T)
    (d : Fin T → I → ℝ) (x : I → J → K → ℝ) :
    timeAggAssignment d (fun _ ↦ x) = x := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  ext i j k
  rw [timeAggAssignment_def]
  split_ifs with h0
  · simp [mul_div_cancel_left₀ _ hT_ne]
  · have hsum : (∑ t : Fin T, d t i * x i j k) = aggNodeDemand d i * x i j k := by
      rw [aggNodeDemand_def, Finset.sum_mul]
    rw [hsum, mul_div_cancel_left₀ _ h0]

/-- Under nonnegative period demands, multiplying aggregate node demand by `timeAggAssignment`
recovers the horizon sum of assigned period demands `∑_t d_i^t x_{ijk}^t`. -/
theorem aggNodeDemand_mul_timeAggAssignment {T : ℕ}
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (x : Fin T → I → J → K → ℝ) (i : I) (j : J) (k : K) :
    aggNodeDemand d i * timeAggAssignment d x i j k =
      ∑ t : Fin T, d t i * x t i j k := by
  unfold timeAggAssignment
  split_ifs with h0
  · have hsum0 : ∑ t : Fin T, d t i = 0 := (aggNodeDemand_def d i).symm.trans h0
    have hdt0 : ∀ t : Fin T, d t i = 0 := fun t ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ hd s i)).mp hsum0 t (Finset.mem_univ t)
    simp [h0, hdt0]
  · exact mul_div_cancel₀ _ h0

/-- Time aggregation preserves the travel-distance and infrastructure objective values between
`MP-CFL` and `SP-CFL`. -/
theorem spObjective_timeAggAssignment [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (lam : ℝ) (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) :
    spObjective net (aggNodeDemand d) lam z y (timeAggAssignment d x) =
      mpObjective net d lam z y x := by
  suffices hdist : spAvgDist net (aggNodeDemand d) (timeAggAssignment d x) = mpAvgDist net d x by
    rw [spObjective_def, mpObjective_def, hdist]
  rw [spAvgDist_def, mpAvgDist_def, totalSPDemand_aggNodeDemand]
  congr 1
  calc
    (∑ i : I, aggNodeDemand d i *
        ∑ j : J, net.travelDist i j * ∑ k : K, timeAggAssignment d x i j k)
        = ∑ i : I, ∑ t : Fin T,
            d t i * ∑ j : J, net.travelDist i j * ∑ k : K, x t i j k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 :
              aggNodeDemand d i *
                (∑ j : J, net.travelDist i j * ∑ k : K, timeAggAssignment d x i j k) =
              ∑ j : J, ∑ t : Fin T,
                net.travelDist i j * ∑ k : K, d t i * x t i j k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hk :
                aggNodeDemand d i * ∑ k : K, timeAggAssignment d x i j k =
                  ∑ t : Fin T, ∑ k : K, d t i * x t i j k := by
              rw [Finset.mul_sum, ← Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦
                aggNodeDemand_mul_timeAggAssignment hd x i j k
            calc
              aggNodeDemand d i *
                  (net.travelDist i j * ∑ k : K, timeAggAssignment d x i j k)
                  = net.travelDist i j *
                      (aggNodeDemand d i * ∑ k : K, timeAggAssignment d x i j k) := by ring
              _ = net.travelDist i j * ∑ t : Fin T, ∑ k : K, d t i * x t i j k := by rw [hk]
              _ = ∑ t : Fin T, net.travelDist i j * ∑ k : K, d t i * x t i j k :=
                    Finset.mul_sum _ _ _
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          ring
    _ = ∑ t : Fin T, ∑ i : I, d t i * ∑ j : J, net.travelDist i j * ∑ k : K, x t i j k :=
          Finset.sum_comm

private lemma sum_period_load_le_of_dvd [Fintype I] [Fintype J] [Fintype K]
    {T : ℕ} {net : ChargingNetwork I J K L} {R : K → ℕ}
    {d : Fin T → I → ℝ} {z : J → ℕ} {y : J → K → ℕ} {x : Fin T → I → J → K → ℝ}
    (h : IsMPFeasible net R d z y x) (j : J) {k : K}
    (hRk : 0 < R k) (hdvd : R k ∣ T) :
    (∑ i : I, ∑ t : Fin T, d t i * x t i j k) ≤ spThroughput T R k * (y j k : ℝ) := by
  let r : ℕ := R k
  let m : ℕ := T / r
  have hm_mul : m * r = T := Nat.div_mul_cancel hdvd
  let endP : Fin m → Fin T := fun b ↦
    ⟨(b.val + 1) * r - 1, by
      have hpos : 0 < (b.val + 1) * r := Nat.mul_pos (Nat.succ_pos _) hRk
      have hle : (b.val + 1) * r ≤ T := hm_mul ▸ Nat.mul_le_mul_right r b.isLt
      omega⟩
  have hdisj : (Set.univ : Set (Fin m)).PairwiseDisjoint
      (fun b ↦ activeWindow r (endP b)) := by
    intro b₁ h1 b₂ h2 hne
    clear h1 h2
    change Disjoint (activeWindow r (endP b₁)) (activeWindow r (endP b₂))
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [mem_activeWindow_iff] at hs₁ hs₂
    have hval_ne : b₁.val ≠ b₂.val := fun hv ↦ hne (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : (b₁.val + 1) * r ≤ b₂.val * r := Nat.mul_le_mul_right r hlt
      have hpos : 0 < (b₁.val + 1) * r := Nat.mul_pos (Nat.succ_pos _) hRk
      have hsucc : (b₂.val + 1) * r = b₂.val * r + r := Nat.succ_mul b₂.val r
      dsimp [endP] at hs₁ hs₂
      omega
    · have hle : (b₂.val + 1) * r ≤ b₁.val * r := Nat.mul_le_mul_right r hgt
      have hpos : 0 < (b₂.val + 1) * r := Nat.mul_pos (Nat.succ_pos _) hRk
      have hsucc : (b₁.val + 1) * r = b₁.val * r + r := Nat.succ_mul b₁.val r
      dsimp [endP] at hs₁ hs₂
      omega
  have hcov : (Finset.univ : Finset (Fin m)).biUnion
      (fun b ↦ activeWindow r (endP b)) = Finset.univ := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_activeWindow_iff]
    have hs_lt : s.val < r * m := by
      calc s.val < T := s.isLt
        _ = m * r := hm_mul.symm
        _ = r * m := Nat.mul_comm m r
    let b : Fin m := ⟨s.val / r, Nat.div_lt_of_lt_mul hs_lt⟩
    refine ⟨b, ?_⟩
    have hdiv : r * b.val + s.val % r = s.val := Nat.div_add_mod s.val r
    have hmod : s.val % r < r := Nat.mod_lt s.val hRk
    have hsucc : (b.val + 1) * r = r * b.val + r := by ring
    dsimp [endP]
    omega
  have hpart : ∀ i : I,
      (∑ t : Fin T, d t i * x t i j k) =
        ∑ b : Fin m, ∑ s ∈ activeWindow r (endP b), d s i * x s i j k := by
    intro i
    conv_lhs => rw [← hcov]
    rw [Finset.sum_biUnion]
    intro b₁ _ b₂ _ hne
    exact hdisj (Set.mem_univ b₁) (Set.mem_univ b₂) hne
  have hsum_le :
      (∑ i : I, ∑ t : Fin T, d t i * x t i j k) ≤ (m : ℝ) * (y j k : ℝ) := by
    calc
      (∑ i : I, ∑ t : Fin T, d t i * x t i j k)
          = ∑ i : I, ∑ b : Fin m, ∑ s ∈ activeWindow r (endP b), d s i * x s i j k :=
            Finset.sum_congr rfl fun i _ ↦ hpart i
      _ = ∑ b : Fin m, activeChargerLoad R d x (endP b) j k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ ↦ (activeChargerLoad_def R d x (endP b) j k).symm
      _ ≤ ∑ b : Fin m, (fun _ : Fin m ↦ (y j k : ℝ)) b :=
            Finset.sum_le_sum fun b _ ↦ h.activeChargerLoad_le (endP b) j k
      _ = (m : ℝ) * (y j k : ℝ) := by simp
  have hm_eq : (m : ℝ) = spThroughput T R k := by
    rw [spThroughput_def]
    have hr_ne : (R k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hRk)
    have hcast : (m : ℝ) * (R k : ℝ) = (T : ℝ) := by exact_mod_cast hm_mul
    exact eq_div_of_mul_eq hr_ne hcast
  simpa [hm_eq] using hsum_le

/-- When every charger recharge duration `R k` divides the horizon length `T`, time-aggregating
any feasible `MP-CFL` solution yields a feasible `SP-CFL` solution with the same deployment
decisions `(z, y)`. -/
theorem IsMPFeasible.isSPFeasible_timeAggAssignment
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ}
    (hR : ∀ k, 0 < R k) (hdvd : ∀ k, R k ∣ T)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {z : J → ℕ} {y : J → K → ℕ} {x : Fin T → I → J → K → ℝ}
    (h : IsMPFeasible net R d z y x) :
    IsSPFeasible net (aggNodeDemand d) (spThroughput T R) z y (timeAggAssignment d x) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  rw [isMPFeasible_iff] at h
  rw [isSPFeasible_iff]
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · intro i j k
    unfold timeAggAssignment
    split_ifs with h0
    · constructor
      · exact div_nonneg (Finset.sum_nonneg fun t _ ↦ (h.2.1 t i j k).1) (le_of_lt hT_pos)
      · rw [div_le_one hT_pos]
        calc
          (∑ t : Fin T, x t i j k) ≤ ∑ t : Fin T, (fun _ : Fin T ↦ (1 : ℝ)) t :=
            Finset.sum_le_sum fun t _ ↦ (h.2.1 t i j k).2
          _ = (T : ℝ) := by simp
    · have hpos : 0 < aggNodeDemand d i :=
        lt_of_le_of_ne (aggNodeDemand_nonneg (fun t ↦ hd t i)) (Ne.symm h0)
      constructor
      · exact div_nonneg
          (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hd t i) (h.2.1 t i j k).1)
          (le_of_lt hpos)
      · rw [div_le_one hpos]
        calc
          (∑ t : Fin T, d t i * x t i j k) ≤ ∑ t : Fin T, d t i * 1 :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (h.2.1 t i j k).2 (hd t i)
          _ = aggNodeDemand d i := by simp [aggNodeDemand_def]
  · intro i
    unfold timeAggAssignment
    split_ifs with h0
    · calc
        (∑ j : J, ∑ k : K, (∑ t : Fin T, x t i j k) / (T : ℝ))
            = (∑ j : J, ∑ k : K, ∑ t : Fin T, x t i j k) / (T : ℝ) := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
        _ = (∑ t : Fin T, ∑ j : J, ∑ k : K, x t i j k) / (T : ℝ) := by
              congr 1
              calc
                (∑ j : J, ∑ k : K, ∑ t : Fin T, x t i j k)
                    = ∑ j : J, ∑ t : Fin T, ∑ k : K, x t i j k :=
                      Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
                _ = ∑ t : Fin T, ∑ j : J, ∑ k : K, x t i j k := Finset.sum_comm
        _ = (T : ℝ) / (T : ℝ) := by simp [h.2.2.1]
        _ = 1 := div_self hT_ne
    · calc
        (∑ j : J, ∑ k : K, (∑ t : Fin T, d t i * x t i j k) / aggNodeDemand d i)
            = (∑ j : J, ∑ k : K, ∑ t : Fin T, d t i * x t i j k) / aggNodeDemand d i := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
        _ = (∑ t : Fin T, d t i * ∑ j : J, ∑ k : K, x t i j k) / aggNodeDemand d i := by
              congr 1
              calc
                (∑ j : J, ∑ k : K, ∑ t : Fin T, d t i * x t i j k)
                    = ∑ j : J, ∑ t : Fin T, ∑ k : K, d t i * x t i j k :=
                      Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
                _ = ∑ t : Fin T, ∑ j : J, ∑ k : K, d t i * x t i j k := Finset.sum_comm
                _ = ∑ t : Fin T, d t i * ∑ j : J, ∑ k : K, x t i j k := by
                      refine Finset.sum_congr rfl fun t _ ↦ ?_
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = aggNodeDemand d i / aggNodeDemand d i := by simp [aggNodeDemand_def, h.2.2.1]
        _ = 1 := div_self h0
  · intro j k
    have hrew :
        (∑ i : I, aggNodeDemand d i * timeAggAssignment d x i j k) =
          ∑ i : I, ∑ t : Fin T, d t i * x t i j k :=
      Finset.sum_congr rfl fun i _ ↦ aggNodeDemand_mul_timeAggAssignment hd x i j k
    rw [hrew]
    exact sum_period_load_le_of_dvd ((isMPFeasible_iff _ _ _ _ _ _).mpr h) j (hR k) (hdvd k)
  · intro i j k
    unfold timeAggAssignment
    split_ifs with h0
    · rw [div_le_iff₀ hT_pos]
      calc
        (∑ t : Fin T, x t i j k) ≤ ∑ t : Fin T, (fun _ : Fin T ↦ (y j k : ℝ)) t :=
          Finset.sum_le_sum fun t _ ↦ h.2.2.2.1 t i j k
        _ = (y j k : ℝ) * (T : ℝ) := by simp [mul_comm]
    · have hpos : 0 < aggNodeDemand d i :=
        lt_of_le_of_ne (aggNodeDemand_nonneg (fun t ↦ hd t i)) (Ne.symm h0)
      rw [div_le_iff₀ hpos]
      calc
        (∑ t : Fin T, d t i * x t i j k) ≤ ∑ t : Fin T, d t i * (y j k : ℝ) :=
          Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (h.2.2.2.1 t i j k) (hd t i)
        _ = (y j k : ℝ) * aggNodeDemand d i := by
              rw [← Finset.sum_mul, mul_comm, aggNodeDemand_def]

/-- Every optimal `SP-CFL` solution achieves an objective value less than or equal to every
feasible `MP-CFL` solution whenever recharge durations divide the horizon length `T`. -/
theorem spObjective_le_mpObjective_of_isSPOptimal
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ}
    (hR : ∀ k, 0 < R k) (hdvd : ∀ k, R k ∣ T)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i) {lam : ℝ}
    {zSP : J → ℕ} {ySP : J → K → ℕ} {xSP : I → J → K → ℝ}
    (hSP : IsSPOptimal net (aggNodeDemand d) (spThroughput T R) lam zSP ySP xSP)
    {zMP : J → ℕ} {yMP : J → K → ℕ} {xMP : Fin T → I → J → K → ℝ}
    (hMP : IsMPFeasible net R d zMP yMP xMP) :
    spObjective net (aggNodeDemand d) lam zSP ySP xSP ≤
      mpObjective net d lam zMP yMP xMP := by
  rw [isSPOptimal_iff] at hSP
  calc
    spObjective net (aggNodeDemand d) lam zSP ySP xSP
        ≤ spObjective net (aggNodeDemand d) lam zMP yMP (timeAggAssignment d xMP) :=
          hSP.2 zMP yMP (timeAggAssignment d xMP)
            (hMP.isSPFeasible_timeAggAssignment hT hR hdvd hd)
    _ = mpObjective net d lam zMP yMP xMP :=
          spObjective_timeAggAssignment net hd lam zMP yMP xMP

private def singleStationNet : ChargingNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  travelDist := fun _ _ ↦ 0
  openCost := fun _ ↦ 1
  installCost := fun _ _ ↦ 1
  maxTypeChargers := fun _ _ ↦ 1
  maxTotalChargers := fun _ ↦ 1
  stationZone := fun _ ↦ 0
  demandZone := fun _ ↦ 0
  minZoneShare := fun _ _ ↦ 0

/-- Without the divisibility hypothesis `R k ∣ T`, boundary horizon truncation allows an
`MP-CFL`-feasible deployment `(z, y)` to serve strictly more total demand than `spThroughput T R`
permits in `SP-CFL`. -/
theorem exists_isMPFeasible_not_isSPFeasible_of_not_dvd :
    ∃ (net : ChargingNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (R : Fin 1 → ℕ) (d : Fin 3 → Fin 1 → ℝ)
      (z : Fin 1 → ℕ) (y : Fin 1 → Fin 1 → ℕ) (x : Fin 3 → Fin 1 → Fin 1 → Fin 1 → ℝ),
      (∀ k, 0 < R k) ∧ ¬ (R 0 ∣ 3) ∧ (∀ t i, 0 ≤ d t i) ∧
      IsMPFeasible net R d z y x ∧
      ¬ ∃ xSP, IsSPFeasible net (aggNodeDemand d) (spThroughput 3 R) z y xSP := by
  let net := singleStationNet
  let R : Fin 1 → ℕ := fun _ ↦ 2
  let d : Fin 3 → Fin 1 → ℝ := fun t _ ↦ if t.val = 1 then 0 else 1
  let z : Fin 1 → ℕ := fun _ ↦ 1
  let y : Fin 1 → Fin 1 → ℕ := fun _ _ ↦ 1
  let x : Fin 3 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ 1
  refine ⟨net, R, d, z, y, x, fun _ ↦ by norm_num [R], by decide, fun t _ ↦ ?_, ?_, ?_⟩
  · fin_cases t <;> simp [d]
  · rw [isMPFeasible_iff_activeChargerLoad, isDeploymentFeasible_iff]
    refine ⟨⟨fun j ↦ ?_, fun j k ↦ ?_, fun j ↦ ?_, fun ℓ k ↦ ?_⟩,
      fun t i j k ↦ ?_, fun t i ↦ ?_, fun t i j k ↦ ?_, fun t j k ↦ ?_⟩
    · fin_cases j; simp [z]
    · fin_cases j; fin_cases k; simp [net, singleStationNet, z, y]
    · fin_cases j; simp [net, singleStationNet, z, y]
    · fin_cases ℓ; fin_cases k; simp [net, singleStationNet, y]
    · fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [x]
    · fin_cases t <;> fin_cases i <;> simp [x]
    · fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [x, y]
    · have hw0 : activeWindow 2 (0 : Fin 3) = {0} := by
        ext s; fin_cases s <;> simp [mem_activeWindow_iff]
      have hw1 : activeWindow 2 (1 : Fin 3) = {0, 1} := by
        ext s; fin_cases s <;> simp [mem_activeWindow_iff]
      have hw2 : activeWindow 2 (2 : Fin 3) = {1, 2} := by
        ext s; fin_cases s <;> simp [mem_activeWindow_iff]
      fin_cases t <;> fin_cases j <;> fin_cases k
      · norm_num [activeChargerLoad_def, R, hw0, d, x, y]
      · norm_num [activeChargerLoad_def, R, hw1, d, x, y]
      · norm_num [activeChargerLoad_def, R, hw2, d, x, y]
  · rintro ⟨xSP, hxSP⟩
    have hcap := hxSP.totalSPDemand_le_sum_capacity
    have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have htot : totalSPDemand (aggNodeDemand d) = 2 := by
      rw [totalSPDemand_aggNodeDemand, totalMPDemand_def]
      simp only [huniv3, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      norm_num [d]
    have hrhs : (∑ j : Fin 1, ∑ k : Fin 1, spThroughput 3 R k * (y j k : ℝ)) = 3 / 2 := by
      simp [spThroughput_def, R, y]
    rw [htot, hrhs] at hcap
    norm_num at hcap

/-- Under temporally uniform demand `d t i = dSP i / T` with `0 < T`, aggregate node demand
recovers `dSP`. -/
theorem aggNodeDemand_eq_of_uniform {T : ℕ} (hT : 0 < T)
    {dSP : I → ℝ} {d : Fin T → I → ℝ} (huni : ∀ t i, d t i = dSP i / (T : ℝ)) :
    aggNodeDemand d = dSP := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  ext i
  simp [aggNodeDemand_def, huni, mul_div_cancel₀ _ hT_ne]

/-- Under temporally uniform demand `d t i = dSP i / T`, every feasible `SP-CFL` solution lifts via
the time-constant assignment `fun _ ↦ x` to a feasible `MP-CFL` solution. -/
theorem IsSPFeasible.isMPFeasible_const_of_uniform
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {dSP : I → ℝ} (hdSP : ∀ i, 0 ≤ dSP i)
    {d : Fin T → I → ℝ} (huni : ∀ t i, d t i = dSP i / (T : ℝ))
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net dSP (spThroughput T R) z y x) :
    IsMPFeasible net R d z y (fun _ ↦ x) := by
  rw [isSPFeasible_iff] at h
  rw [isMPFeasible_iff_activeChargerLoad]
  refine ⟨h.1, fun _ ↦ h.2.1, fun _ ↦ h.2.2.1, fun _ ↦ h.2.2.2.2, fun t j k ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hR_ne : (R k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hR k))
  have hcard : ((activeWindow (R k) t).card : ℝ) ≤ (R k : ℝ) := by
    exact_mod_cast card_activeWindow_le (R k) t
  have hload_nonneg : 0 ≤ ∑ i : I, dSP i * x i j k :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hdSP i) (h.2.1 i j k).1
  calc
    activeChargerLoad R d (fun _ ↦ x) t j k
        = ∑ i : I, ∑ s ∈ activeWindow (R k) t,
            (fun _ : Fin T ↦ (dSP i / (T : ℝ)) * x i j k) s := by
          simp [activeChargerLoad_def, huni]
    _ = (((activeWindow (R k) t).card : ℝ) / (T : ℝ)) * ∑ i : I, dSP i * x i j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ ((R k : ℝ) / (T : ℝ)) * ∑ i : I, dSP i * x i j k :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hcard (le_of_lt hT_pos)) hload_nonneg
    _ ≤ ((R k : ℝ) / (T : ℝ)) * (spThroughput T R k * (y j k : ℝ)) :=
          mul_le_mul_of_nonneg_left (h.2.2.2.1 j k)
            (div_nonneg (Nat.cast_nonneg _) (le_of_lt hT_pos))
    _ = (y j k : ℝ) := by
          rw [spThroughput_def]
          field_simp

/-- Under temporally uniform demand `d t i = dSP i / T`, the `MP-CFL` objective of the
time-constant assignment `fun _ ↦ x` equals the `SP-CFL` objective of `x`. -/
theorem mpObjective_const_of_uniform
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    (net : ChargingNetwork I J K L) {dSP : I → ℝ}
    {d : Fin T → I → ℝ} (huni : ∀ t i, d t i = dSP i / (T : ℝ))
    (lam : ℝ) (z : J → ℕ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    mpObjective net d lam z y (fun _ ↦ x) = spObjective net dSP lam z y x := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  suffices hdist : mpAvgDist net d (fun _ ↦ x) = spAvgDist net dSP x by
    rw [mpObjective_def, spObjective_def, hdist]
  rw [mpAvgDist_def, spAvgDist_def]
  have htot : totalMPDemand d = totalSPDemand dSP := by
    rw [← totalSPDemand_aggNodeDemand, aggNodeDemand_eq_of_uniform hT huni]
  rw [htot]
  congr 1
  simp only [huni]
  calc
    (∑ t : Fin T, (fun _ : Fin T ↦ ∑ i : I,
        (dSP i / (T : ℝ)) * ∑ j : J, net.travelDist i j * ∑ k : K, x i j k) t)
        = (T : ℝ) * ∑ i : I,
            (dSP i / (T : ℝ)) * ∑ j : J, net.travelDist i j * ∑ k : K, x i j k := by
          simp
    _ = ∑ i : I, dSP i * ∑ j : J, net.travelDist i j * ∑ k : K, x i j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc
            (T : ℝ) * ((dSP i / (T : ℝ)) *
                ∑ j : J, net.travelDist i j * ∑ k : K, x i j k)
                = ((T : ℝ) * (dSP i / (T : ℝ))) *
                    ∑ j : J, net.travelDist i j * ∑ k : K, x i j k := by ring
            _ = dSP i * ∑ j : J, net.travelDist i j * ∑ k : K, x i j k := by
                  rw [mul_div_cancel₀ _ hT_ne]

/-- Under temporally uniform demand `d t i = dSP i / T` and horizon divisibility `R k ∣ T`,
`(z, y, x)` is `SP-CFL` optimal if and only if `(z, y, fun _ ↦ x)` is `MP-CFL` optimal. -/
theorem isSPOptimal_iff_isMPOptimal_const_of_uniform
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ}
    (hR : ∀ k, 0 < R k) (hdvd : ∀ k, R k ∣ T)
    {dSP : I → ℝ} (hdSP : ∀ i, 0 ≤ dSP i)
    {d : Fin T → I → ℝ} (huni : ∀ t i, d t i = dSP i / (T : ℝ))
    {lam : ℝ} {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ} :
    IsSPOptimal net dSP (spThroughput T R) lam z y x ↔
      IsMPOptimal net R d lam z y (fun _ ↦ x) := by
  have hagg : aggNodeDemand d = dSP := aggNodeDemand_eq_of_uniform hT huni
  have hd : ∀ t i, 0 ≤ d t i := fun t i ↦ by
    rw [huni t i]
    exact div_nonneg (hdSP i) (Nat.cast_nonneg T)
  constructor
  · intro hSP
    have hSP' : IsSPOptimal net (aggNodeDemand d) (spThroughput T R) lam z y x :=
      hagg.symm ▸ hSP
    rw [isMPOptimal_iff]
    refine ⟨((isSPOptimal_iff _ _ _ _ _ _ _).mp hSP).1.isMPFeasible_const_of_uniform
      hT hR hdSP huni, fun z' y' x' hMP ↦ ?_⟩
    rw [mpObjective_const_of_uniform hT net huni, ← hagg]
    exact spObjective_le_mpObjective_of_isSPOptimal hT hR hdvd hd hSP' hMP
  · intro hMP
    rw [isMPOptimal_iff] at hMP
    have hfeasSP : IsSPFeasible net dSP (spThroughput T R) z y x := by
      have h1 := hMP.1.isSPFeasible_timeAggAssignment hT hR hdvd hd
      simpa [hagg, timeAggAssignment_const hT] using h1
    rw [isSPOptimal_iff]
    refine ⟨hfeasSP, fun z' y' x' hSP' ↦ ?_⟩
    have hMP' := hSP'.isMPFeasible_const_of_uniform hT hR hdSP huni
    have hle := hMP.2 z' y' (fun _ ↦ x') hMP'
    simpa [mpObjective_const_of_uniform hT net huni] using hle

end Papers.arxiv_2301_05077
