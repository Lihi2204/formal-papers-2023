module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v6), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_04163.DepApproximation

/-!
# Parallel UAV Blocklength Optimization (Section IV.B.2-b)

This module formalizes Section IV.B.2-b (Eqs. (41)–(42), lines 1056–1110) of
*Energy-Efficient URLLC Service Provision via a Near-Space Information Network*
(`arXiv:2304.04163v6`) inside `namespace Papers.arxiv_2304_04163`:

1. Abstract max-min parallel decomposition `uavBlocklength_parallel_max_min_eq`.
2. Concrete Eq. (41) per-robot throughput objective `uavBlocklengthRobotObj`, finite feasible
   blocklength domain `uavFeasibleBlocklengths`, equivalence with `sysEnergyEfficiency`
   (`sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj`), and parallel optimality theorem
   `uavBlocklength_parallel_eq41`.
3. Strict antitonicity of the high-SNR expected DEP with respect to blocklength
   (`strictAntiOn_highSnrExpectedDep_blocklength`), Section V.A benchmark bound
   `benchmark_highSnrDep_lt`, and joint benchmark non-vacuity
   `exists_uavBlocklength_parallel_benchmark`.

## Source correspondence

* Section IV.B.2-b, Eqs. (41)–(42),
  lines 1056–1110: `Papers.arxiv_2304_04163.uavBlocklength_parallel_max_min_eq`,
  `Papers.arxiv_2304_04163.uavBlocklengthRobotObj`,
  `Papers.arxiv_2304_04163.uavBlocklengthRobotObj_def`,
  `Papers.arxiv_2304_04163.uavFeasibleBlocklengths`,
  `Papers.arxiv_2304_04163.mem_uavFeasibleBlocklengths_iff`,
  `Papers.arxiv_2304_04163.sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj`,
  `Papers.arxiv_2304_04163.uavBlocklength_parallel_eq41`,
  `Papers.arxiv_2304_04163.strictAntiOn_highSnrExpectedDep_blocklength`,
  `Papers.arxiv_2304_04163.benchmark_highSnrDep_lt`,
  `Papers.arxiv_2304_04163.exists_uavBlocklength_parallel_benchmark`.
-/

public section

namespace Papers.arxiv_2304_04163

/-! ### Section IV.B.2-b: Parallel Decomposition of UAV Blocklength Optimization -/

/-- Exact parallel decomposition of the max-min UAV blocklength optimization problem: when each
robot $k \in \mathcal{K}$ has an independent nonempty finite feasible blocklength set `Feas k` and
throughput objective `fk k : ℕ → ℝ`, optimizing each robot independently in parallel produces a
jointly feasible blocklength profile `bStar` that maximizes the worst-case throughput
$\min_{k \in \mathcal{K}} f_k(b_k)$ and achieves
$\min_{k \in \mathcal{K}} \max_{b_k \in \mathrm{Feas}_k} f_k(b_k)$. -/
theorem uavBlocklength_parallel_max_min_eq {K : Type*} [Fintype K] [Nonempty K]
    (Feas : K → Finset ℕ) (hFeas : ∀ k, (Feas k).Nonempty) (fk : K → ℕ → ℝ) :
    ∃ bStar : K → ℕ,
      (∀ k, bStar k ∈ Feas k) ∧
      (∀ b : K → ℕ, (∀ k, b k ∈ Feas k) →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ fk k (b k)) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ fk k (bStar k))) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ fk k (bStar k)) =
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (Feas k).sup' (hFeas k) (fk k)) := by
  have hex : ∀ k : K, ∃ b ∈ Feas k, (Feas k).sup' (hFeas k) (fk k) = fk k b :=
    fun k ↦ Finset.exists_mem_eq_sup' (hFeas k) (fk k)
  refine ⟨fun k ↦ (hex k).choose, fun k ↦ (hex k).choose_spec.1, ?_, ?_⟩
  · intro b hb
    refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
    refine le_trans (Finset.inf'_le _ hk) ?_
    rw [← (hex k).choose_spec.2]
    exact Finset.le_sup' (fk k) (hb k)
  · congr 1
    ext k
    exact (hex k).choose_spec.2.symm

/-- Per-robot throughput objective $R_k(1 - \epsilon_k)$ in the UAV blocklength optimization
subproblem Eq. (41a) and Algorithm 3 Eq. (42). -/
@[nolint defsWithUnderscore]
noncomputable def uavBlocklengthRobotObj (Fk σkSq gkLSq Pu εkTh : ℝ) (bk : ℕ) : ℝ :=
  let Rk := codingRate Fk bk
  let γk := shannonThreshold Rk
  Rk * (1 - normDep (highSnrExpectedDep γk (Pu * gkLSq / σkSq)) εkTh)

/-- Definitional unfolding of `uavBlocklengthRobotObj`. -/
theorem uavBlocklengthRobotObj_def (Fk σkSq gkLSq Pu εkTh : ℝ) (bk : ℕ) :
    uavBlocklengthRobotObj Fk σkSq gkLSq Pu εkTh bk =
      codingRate Fk bk *
        (1 - normDep (highSnrExpectedDep (shannonThreshold (codingRate Fk bk))
          (Pu * gkLSq / σkSq)) εkTh) := by
  rfl

/-- Finite feasible UAV blocklength search set for robot `k` in Eq. (41b) / Eq. (42):
$\{b_k \in [B^{\min}, B^{\max}] \cap \mathbb{Z}^+ \mid 2\gamma_k / \overline{\mathrm{SNR}}_k
\le \varepsilon_k^{\mathrm{th}}\}$. -/
@[nolint defsWithUnderscore]
noncomputable def uavFeasibleBlocklengths (Bmin Bmax : ℕ) (Fk σkSq gkLSq Pu εkTh : ℝ) :
    Finset ℕ :=
  @Finset.filter ℕ
    (fun b ↦ highSnrExpectedDep (shannonThreshold (codingRate Fk b)) (Pu * gkLSq / σkSq) ≤ εkTh)
    (Classical.decPred _)
    (Finset.Icc (max 1 Bmin) Bmax)

/-- Membership characterization for `uavFeasibleBlocklengths`. -/
theorem mem_uavFeasibleBlocklengths_iff {Bmin Bmax : ℕ} {Fk σkSq gkLSq Pu εkTh : ℝ}
    {b : ℕ} :
    b ∈ uavFeasibleBlocklengths Bmin Bmax Fk σkSq gkLSq Pu εkTh ↔
      IsFeasibleBlocklength Bmin Bmax b ∧
        highSnrExpectedDep (shannonThreshold (codingRate Fk b))
          (Pu * gkLSq / σkSq) ≤ εkTh := by
  simp only [uavFeasibleBlocklengths, Finset.mem_filter, Finset.mem_Icc,
    isFeasibleBlocklength_iff, max_le_iff]
  exact and_congr_left fun _ ↦
    ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by omega, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩⟩

/-- Connection between `sysEnergyEfficiency` and `uavBlocklengthRobotObj`: for fixed BS-layer
variables `(Ru, εu, Pb)` and UAV transmit power `Pu` with positive total normalized power,
`sysEnergyEfficiency` reduces to a positive affine transformation of
$\min_{k \in \mathcal{K}} \mathrm{uavBlocklengthRobotObj}_k(b_k)$. -/
theorem sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB Pu PU : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ) (bk : K → ℕ)
    (hden : 0 < normPower Pb PB + normPower Pu PU) :
    sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bk k)) εu εuTh
        (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bk k)))
          (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU =
      (Ru * (1 - normDep εu εuTh) + Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) Pu (εkTh k) (bk k))) /
        (normPower Pb PB + normPower Pu PU) := by
  rw [sysEnergyEfficiency_def]
  simp_rw [robotEnergyEfficiency_def, ← uavBlocklengthRobotObj_def]
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hden, add_comm (Ru * (1 - normDep εu εuTh)), ← sub_le_iff_le_add]
    refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
    have hle := (le_div_iff₀ hden).mp (Finset.inf'_le
      (fun j ↦ (Ru * (1 - normDep εu εuTh) +
        uavBlocklengthRobotObj (Fk j) (σkSq j) (gkLSq j) Pu (εkTh j) (bk j)) /
        (normPower Pb PB + normPower Pu PU)) hk)
    linarith
  · refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
    refine div_le_div_of_nonneg_right ?_ hden.le
    exact add_le_add le_rfl (Finset.inf'_le _ hk)

/-- Concrete parallel decomposition theorem for Eq. (41) and Eq. (42): instantiating
`uavBlocklength_parallel_max_min_eq` on
`uavFeasibleBlocklengths` and `uavBlocklengthRobotObj`, optimizing each robot independently yields
a jointly feasible profile `bStar` maximizing both Eq. (41a) worst-case throughput and
`sysEnergyEfficiency`. -/
theorem uavBlocklength_parallel_eq41 {K : Type*} [Fintype K] [Nonempty K]
    (Bmin Bmax : ℕ) (Ru εu εuTh Pb PB Pu PU : ℝ) (Fk σkSq gkLSq εkTh : K → ℝ)
    (hFeas : ∀ k,
      (uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) Pu (εkTh k)).Nonempty)
    (hden : 0 < normPower Pb PB + normPower Pu PU) :
    let obj : K → ℕ → ℝ :=
      fun k ↦ uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) Pu (εkTh k)
    let Feas : K → Finset ℕ :=
      fun k ↦ uavFeasibleBlocklengths Bmin Bmax (Fk k) (σkSq k) (gkLSq k) Pu (εkTh k)
    ∃ bStar : K → ℕ,
      (∀ k, IsFeasibleBlocklength Bmin Bmax (bStar k) ∧
        highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bStar k)))
          (Pu * gkLSq k / σkSq k) ≤ εkTh k) ∧
      (∀ b : K → ℕ,
        (∀ k, IsFeasibleBlocklength Bmin Bmax (b k) ∧
          highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (b k)))
            (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ obj k (b k)) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ obj k (bStar k)) ∧
        sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (b k)) εu εuTh
            (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (b k)))
              (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU ≤
          sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bStar k)) εu εuTh
            (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bStar k)))
              (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ obj k (bStar k)) =
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (Feas k).sup' (hFeas k) (obj k)) := by
  intro obj Feas
  rcases uavBlocklength_parallel_max_min_eq Feas hFeas obj with ⟨bStar, hbStar, hmax, heq⟩
  refine ⟨bStar, fun k ↦ mem_uavFeasibleBlocklengths_iff.mp (hbStar k), ?_, heq⟩
  intro b hb
  have hmem : ∀ k, b k ∈ Feas k := fun k ↦ mem_uavFeasibleBlocklengths_iff.mpr (hb k)
  have hinf := hmax b hmem
  refine ⟨hinf, ?_⟩
  rw [sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden,
    sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl hinf) hden.le

/-- For positive packet size $F_k > 0$ and positive average SNR $\overline{\mathrm{SNR}}_k > 0$,
the high-SNR expected robot decoding error probability
$b_k \mapsto 2(2^{F_k / b_k} - 1) / \overline{\mathrm{SNR}}_k$ is strictly decreasing
(`StrictAntiOn`) in the blocklength $b_k$ on $(0, \infty)$. -/
theorem strictAntiOn_highSnrExpectedDep_blocklength {Fk snrBar : ℝ}
    (hFk : 0 < Fk) (hsnr : 0 < snrBar) :
    StrictAntiOn
      (fun b : ℝ ↦ highSnrExpectedDep (shannonThreshold (codingRate Fk b)) snrBar)
      (Set.Ioi 0) := by
  intro b1 hb1 b2 _hb2 h12
  rw [Set.mem_Ioi] at hb1
  have hrate : codingRate Fk b2 < codingRate Fk b1 := by
    rw [codingRate_def, codingRate_def]
    exact div_lt_div_of_pos_left hFk hb1 h12
  have hγ : shannonThreshold (codingRate Fk b2) < shannonThreshold (codingRate Fk b1) :=
    strictMono_shannonThreshold hrate
  dsimp only
  rw [highSnrExpectedDep_def, highSnrExpectedDep_def]
  exact div_lt_div_of_pos_right (by linarith) hsnr

/-- Benchmark high-SNR expected robot DEP bound at $b_k = 100$ and $P_u = 0.5$. -/
theorem benchmark_highSnrDep_lt :
    highSnrExpectedDep (shannonThreshold (codingRate 80 100))
        ((1 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 2 / (10 : ℝ) ^ (-(173 / 10 : ℝ))) <
      (1 / 125 : ℝ) * (5 / 100000) := by
  have hRk : codingRate 80 100 = 4 / 5 := by rw [codingRate_def]; norm_num
  have hγ : shannonThreshold (4 / 5) < 1 := by
    rw [shannonThreshold_def]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (4 / 5 : ℝ) < 1)
    rw [Real.rpow_one] at hlt
    linarith
  have hσ_pos : 0 < (10 : ℝ) ^ (-(173 / 10 : ℝ)) := by positivity
  have hσ_le : (10 : ℝ) ^ (-(173 / 10 : ℝ)) ≤ (10 : ℝ) ^ (-17 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [hRk, highSnrExpectedDep_def]
  have hden_pos : 0 < (1 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 2 := by positivity
  have h_eq : 2 * shannonThreshold (4 / 5) /
        ((1 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 2 / (10 : ℝ) ^ (-(173 / 10 : ℝ))) =
      2 * shannonThreshold (4 / 5) * (10 : ℝ) ^ (-(173 / 10 : ℝ)) /
        ((1 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 2) := by
    field_simp [hden_pos.ne', hσ_pos.ne']
  rw [h_eq]
  have hnum : 2 * shannonThreshold (4 / 5) * (10 : ℝ) ^ (-(173 / 10 : ℝ)) <
      2 * 1 * (10 : ℝ) ^ (-17 : ℝ) := by
    have h1 : 2 * shannonThreshold (4 / 5) * (10 : ℝ) ^ (-(173 / 10 : ℝ)) <
        2 * 1 * (10 : ℝ) ^ (-(173 / 10 : ℝ)) := by nlinarith
    have h2 : 2 * 1 * (10 : ℝ) ^ (-(173 / 10 : ℝ)) ≤ 2 * 1 * (10 : ℝ) ^ (-17 : ℝ) := by
      nlinarith
    linarith
  have hdiv : 2 * shannonThreshold (4 / 5) * (10 : ℝ) ^ (-(173 / 10 : ℝ)) /
        ((1 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 2) <
      2 * 1 * (10 : ℝ) ^ (-17 : ℝ) / ((1 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 2) :=
    div_lt_div_of_pos_right hnum hden_pos
  have hval : 2 * 1 * (10 : ℝ) ^ (-17 : ℝ) / ((1 / 2 : ℝ) * (1 / 100000 : ℝ) ^ 2) =
      (1 / 125 : ℝ) * (5 / 100000) := by
    rw [show (10 : ℝ) ^ (-17 : ℝ) = (10 : ℝ) ^ (-17 : ℤ) by norm_cast]
    norm_num
  linarith

/-- Non-vacuity and strict positivity of parallel UAV blocklength optimization Eq. (41) on Section
V.A benchmark parameters (`K = Fin 10`, $B^{\min} = 100$, $B^{\max} = 1000$, $F_B = F_k = 80$,
$P_b = P_B = 120$, $P_u = P_U = 0.5$, $|g_k^L|^2 = 10^{-10}$, $\sigma_k^2 = 10^{-17.3}$,
$\varepsilon_k^{\mathrm{th}} = 5 \times 10^{-5}$): verifies `100 ∈ uavFeasibleBlocklengths`,
instantiates `uavBlocklength_parallel_eq41`, and proves strictly positive optimal robot throughput
and `sysEnergyEfficiency`. -/
theorem exists_uavBlocklength_parallel_benchmark :
    let Ru : ℝ := 4 / 5
    let εu : ℝ := 0
    let εuTh : ℝ := 5 / 100000
    let Pb : ℝ := 120
    let PB : ℝ := 120
    let Pu : ℝ := 1 / 2
    let PU : ℝ := 1 / 2
    let Fk : Fin 10 → ℝ := fun _ ↦ 80
    let σkSq : Fin 10 → ℝ := fun _ ↦ (10 : ℝ) ^ (-(173 / 10 : ℝ))
    let gkLSq : Fin 10 → ℝ := fun _ ↦ (1 / 100000 : ℝ) ^ 2
    let εkTh : Fin 10 → ℝ := fun _ ↦ 5 / 100000
    let obj : Fin 10 → ℕ → ℝ :=
      fun k ↦ uavBlocklengthRobotObj (Fk k) (σkSq k) (gkLSq k) Pu (εkTh k)
    ∃ bStar : Fin 10 → ℕ,
      (∀ k, IsFeasibleBlocklength 100 1000 (bStar k) ∧
        highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bStar k)))
          (Pu * gkLSq k / σkSq k) ≤ εkTh k) ∧
      (∀ b : Fin 10 → ℕ,
        (∀ k, IsFeasibleBlocklength 100 1000 (b k) ∧
          highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (b k)))
            (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ obj k (b k)) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ obj k (bStar k)) ∧
        sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (b k)) εu εuTh
            (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (b k)))
              (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU ≤
          sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bStar k)) εu εuTh
            (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bStar k)))
              (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU) ∧
      0 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ obj k (bStar k)) ∧
      0 < sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bStar k)) εu εuTh
        (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bStar k)))
          (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU := by
  intro Ru εu εuTh Pb PB Pu PU Fk σkSq gkLSq εkTh obj
  have h100_feas : IsFeasibleBlocklength 100 1000 100 := by
    rw [isFeasibleBlocklength_iff]; decide
  have h100_dep : ∀ k : Fin 10,
      highSnrExpectedDep (shannonThreshold (codingRate (Fk k) 100))
        (Pu * gkLSq k / σkSq k) ≤ εkTh k := by
    intro k
    have hlt := benchmark_highSnrDep_lt
    simpa only [Fk, Pu, gkLSq, σkSq, εkTh, Nat.cast_ofNat] using hlt.le.trans (by norm_num)
  have hFeas : ∀ k : Fin 10,
      (uavFeasibleBlocklengths 100 1000 (Fk k) (σkSq k) (gkLSq k) Pu (εkTh k)).Nonempty :=
    fun k ↦ ⟨100, mem_uavFeasibleBlocklengths_iff.mpr ⟨h100_feas, h100_dep k⟩⟩
  have hden : 0 < normPower Pb PB + normPower Pu PU := by
    rw [normPower_def, normPower_def]
    dsimp only [Pb, PB, Pu, PU]
    norm_num
  rcases uavBlocklength_parallel_eq41 100 1000 Ru εu εuTh Pb PB Pu PU Fk σkSq gkLSq εkTh
      hFeas hden with ⟨bStar, hbStar, hmax, _⟩
  have h100_pos : ∀ k : Fin 10, 0 < obj k 100 := by
    intro k
    dsimp only [obj]
    rw [uavBlocklengthRobotObj_def, normDep_def]
    have hR : codingRate (Fk k) ((100 : ℕ) : ℝ) = 4 / 5 := by
      dsimp only [Fk]
      rw [codingRate_def]
      norm_num
    have hnd : highSnrExpectedDep (shannonThreshold (codingRate (Fk k) ((100 : ℕ) : ℝ)))
        (Pu * gkLSq k / σkSq k) / εkTh k < 1 / 125 := by
      rw [div_lt_iff₀ (by dsimp only [εkTh]; norm_num)]
      simpa only [Fk, Pu, gkLSq, σkSq, εkTh, Nat.cast_ofNat] using benchmark_highSnrDep_lt
    rw [hR]
    rw [hR] at hnd
    nlinarith
  have hcomp := hmax (fun _ ↦ 100) (fun k ↦ ⟨h100_feas, h100_dep k⟩)
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ obj k (bStar k)) := by
    obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ obj k 100)
    have h100_inf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ obj k 100) := by
      rw [hk0]
      exact h100_pos k0
    exact lt_of_lt_of_le h100_inf_pos hcomp.1
  have hee_pos : 0 < sysEnergyEfficiency Ru (fun k ↦ codingRate (Fk k) (bStar k)) εu εuTh
      (fun k ↦ highSnrExpectedDep (shannonThreshold (codingRate (Fk k) (bStar k)))
        (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU := by
    rw [sysEnergyEfficiency_eq_add_inf_uavBlocklengthRobotObj _ _ _ _ _ _ _ _ _ _ _ _ hden]
    have hru : 0 ≤ Ru * (1 - normDep εu εuTh) := by
      rw [normDep_def]; dsimp only [Ru, εu, εuTh]; norm_num
    exact div_pos (add_pos_of_nonneg_of_pos hru hinf_pos) hden
  exact ⟨bStar, hbStar, hmax, hinf_pos, hee_pos⟩

end Papers.arxiv_2304_04163
end
