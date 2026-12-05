module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2310_19369.NodalNetwork

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nodal Network Economic Dispatch Duality and Strong LP Duality

Hourly decoupling, weak LP duality, complementary slackness, and strong LP duality for the nodal
network-constrained economic dispatch linear program `(3a)–(3f)` from Section III-A of
Cardona-Vasquez, Klatzer, and Wogrin
(`arXiv:2310.19369v1`), reduced to `PaperLib.Optimization.LinearProgramming.StrongDuality`.

## Main declarations

- `Papers.arxiv_2310_19369.isNwFullOptimal_iff_forall_isNwHourlyOptimal`.
- `Papers.arxiv_2310_19369.exists_isNwHourlyDualFeasible`,
  `Papers.arxiv_2310_19369.nwHourly_duality_gap_eq`,
  `Papers.arxiv_2310_19369.nwHourly_weak_duality`,
  `Papers.arxiv_2310_19369.nwHourly_complementary_slackness_iff`,
  `Papers.arxiv_2310_19369.isNwHourlyOptimal_of_complementary_slackness`,
  `Papers.arxiv_2310_19369.isNwHourlyDualOptimal_of_complementary_slackness`.
- `Papers.arxiv_2310_19369.exists_nwHourlyDualOptimal_of_isNwHourlyOptimal`.

## Source correspondence

- `bare_jrnl.tex`, Section III-A (`\label{ssec:basisNetwork}`,
  lines 749–765): Equations `(3a)–(3f)`, hourly decoupling in the absence
  of inter-temporal links, and LP strong duality.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

open scoped Matrix

/-! ### 1. Hourly decoupling and dual feasibility -/

section DecouplingAndDualFeas

variable {K Node W Th : Type*}

/-- **Hourly decoupling**: without inter-temporal constraints, full-horizon optimality of a network
dispatch schedule is equivalent to hourly optimality at every hour `k`. -/
theorem isNwFullOptimal_iff_forall_isNwHourlyOptimal [Fintype K] [Fintype Node] [Fintype W]
    [Fintype Th] (net : NodalNetwork Node W Th) (cf : K → ℝ) (demand : K → Node → ℝ)
    (x : K → NwHourlyDispatch Node W Th) :
    IsNwFullOptimal net cf demand x ↔ ∀ k, IsNwHourlyOptimal net (cf k) (demand k) (x k) := by
  classical
  refine ⟨fun hx k ↦ ⟨hx.1 k, fun x' hx' ↦ ?_⟩, fun hx ↦ ⟨fun k ↦ (hx k).1, fun x' hx' ↦ ?_⟩⟩
  · let y : K → NwHourlyDispatch Node W Th := fun k' ↦ if k' = k then x' else x k'
    have hy : IsNwFullFeasible net cf demand y := fun k' ↦ by
      by_cases hk : k' = k
      · subst hk; simpa [y] using hx'
      · simpa [y, hk] using hx.1 k'
    have hle := hx.2 y hy
    rw [nwFullObj_eq_sum_nwHourlyObj, nwFullObj_eq_sum_nwHourlyObj] at hle
    have hr : ∑ k' ∈ Finset.univ.erase k, nwHourlyObj net (y k') =
        ∑ k' ∈ Finset.univ.erase k, nwHourlyObj net (x k') :=
      Finset.sum_congr rfl fun k' hk' ↦ by simp [y, Finset.ne_of_mem_erase hk']
    linarith [hle, Finset.add_sum_erase Finset.univ (fun k' ↦ nwHourlyObj net (x k'))
        (Finset.mem_univ k),
      Finset.add_sum_erase Finset.univ (fun k' ↦ nwHourlyObj net (y k')) (Finset.mem_univ k), hr,
      (by simp [y] : nwHourlyObj net (y k) = nwHourlyObj net x')]
  · rw [nwFullObj_eq_sum_nwHourlyObj, nwFullObj_eq_sum_nwHourlyObj]
    exact Finset.sum_le_sum fun k _ ↦ (hx k).2 (x' k) (hx' k)

/-- Every nodal network admits at least one dual-feasible multiplier vector. -/
theorem exists_isNwHourlyDualFeasible (net : NodalNetwork Node W Th) :
    ∃ d : NwHourlyDual Node W Th, IsNwHourlyDualFeasible net d := by
  refine ⟨⟨fun _ ↦ net.cNsp, fun w ↦ max 0 (net.cNsp - net.cW w),
    fun t ↦ max 0 (net.cNsp - net.cT t), fun _ ↦ 0, fun _ ↦ 0,
    fun _ _ ↦ max 0 (-net.cN)⟩, fun w ↦ le_max_left _ _, fun t ↦ le_max_left _ _,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_max_left _ _,
    fun w ↦ by linarith [le_max_right (0 : ℝ) (net.cNsp - net.cW w)],
    fun t ↦ by linarith [le_max_right (0 : ℝ) (net.cNsp - net.cT t)],
    fun _ ↦ le_rfl, fun _ _ ↦ by linarith [le_max_right (0 : ℝ) (-net.cN)]⟩

end DecouplingAndDualFeas

/-! ### 2. Weak duality, complementary slackness, and strong LP duality -/

private lemma sum_nonneg_univ {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ ∑ a, f a := Finset.sum_nonneg fun a _ ↦ hf a

section NetworkDualityCore
variable {Node W Th : Type*} [Fintype Node] [Fintype W] [Fintype Th]

private lemma sum_ite_bus_mul {ι : Type*} [Fintype ι] (bus : ι → Node) (a : Node → ℝ)
    (b : ι → ℝ) :
    let _ := Classical.decEq Node
    (∑ i, a i * ∑ g, if bus g = i then b g else 0) = ∑ g, a (bus g) * b g := by
  classical
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact (Finset.sum_eq_single (bus g) (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)).trans
    (by simp)

private lemma sum_lam_busGen_eq (net : NodalNetwork Node W Th)
    (x : NwHourlyDispatch Node W Th) (lam : Node → ℝ) :
    ∑ i, lam i * nwBusGen net x i =
      (∑ w, lam (net.windBus w) * x.pW w) + ∑ t, lam (net.thermBus t) * x.pT t := by
  classical
  simp_rw [nwBusGen_def, mul_add, Finset.sum_add_distrib]
  change (∑ i, lam i * ∑ w, if net.windBus w = i then x.pW w else 0) +
      (∑ i, lam i * ∑ t, if net.thermBus t = i then x.pT t else 0) = _
  rw [sum_ite_bus_mul net.windBus lam x.pW, sum_ite_bus_mul net.thermBus lam x.pT]

/-- Exact single-hour LP duality gap identity for any nodal-balance-satisfying dispatch `x` and
any dual multiplier `d`. -/
theorem nwHourly_duality_gap_eq (net : NodalNetwork Node W Th) (cf : ℝ)
    (demand : Node → ℝ) (x : NwHourlyDispatch Node W Th) (d : NwHourlyDual Node W Th)
    (hbal : ∀ i, (∑ j, x.f j i) - (∑ j, x.f i j) + x.nsp i + nwBusGen net x i = demand i) :
    nwHourlyObj net x - nwHourlyDualObj net cf demand d =
      (∑ w, (net.cW w - d.lam (net.windBus w) + d.muW w) * (x.pW w - net.pWMin w)) +
      (∑ w, d.muW w * (cf * net.pWMax w - x.pW w)) +
      (∑ t, (net.cT t - d.lam (net.thermBus t) + d.muT t) * (x.pT t - net.pTMin t)) +
      (∑ t, d.muT t * (net.pTMax t - x.pT t)) +
      (∑ i, (net.cNsp - d.lam i) * x.nsp i) +
      (∑ i, ∑ j, (net.cN - (d.lam j - d.lam i - d.nuOut i - d.nuIn j - d.muLine i j)) *
        x.f i j) +
      (∑ i, d.nuOut i * (net.outCap i - ∑ j, x.f i j)) +
      (∑ j, d.nuIn j * (net.inCap j - ∑ i, x.f i j)) +
      (∑ i, ∑ j, d.muLine i j * (net.lineCap i j - x.f i j)) := by
  have hdemand : ∑ i, d.lam i * demand i = (∑ i, ∑ j, (d.lam j - d.lam i) * x.f i j) +
      (∑ i, d.lam i * x.nsp i) + (∑ w, d.lam (net.windBus w) * x.pW w) +
      (∑ t, d.lam (net.thermBus t) * x.pT t) := by
    calc ∑ i, d.lam i * demand i = ∑ i, d.lam i * ((∑ j, x.f j i) - (∑ j, x.f i j) +
          x.nsp i + nwBusGen net x i) := Finset.sum_congr rfl fun i _ ↦ by rw [hbal i]
      _ = (∑ i, d.lam i * ∑ j, x.f j i) - (∑ i, d.lam i * ∑ j, x.f i j) +
          (∑ i, d.lam i * x.nsp i) + (∑ i, d.lam i * nwBusGen net x i) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = _ := by
          have hf1 : ∑ i, d.lam i * ∑ j, x.f j i = ∑ i, ∑ j, d.lam j * x.f i j := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          have hf2 : ∑ i, d.lam i * ∑ j, x.f i j = ∑ i, ∑ j, d.lam i * x.f i j := by
            simp_rw [Finset.mul_sum]
          rw [hf1, hf2, sum_lam_busGen_eq]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  have hf_cost : ∑ i, ∑ j, net.cN * x.f j i = ∑ i, ∑ j, net.cN * x.f i j := Finset.sum_comm
  have hflow : (∑ i, ∑ j,
        (net.cN - (d.lam j - d.lam i - d.nuOut i - d.nuIn j - d.muLine i j)) * x.f i j) +
      (∑ i, d.nuOut i * (net.outCap i - ∑ j, x.f i j)) + (∑ j, d.nuIn j *
        (net.inCap j - ∑ i, x.f i j)) + (∑ i, ∑ j, d.muLine i j * (net.lineCap i j - x.f i j)) =
      (∑ i, ∑ j, net.cN * x.f i j) - (∑ i, ∑ j, (d.lam j - d.lam i) * x.f i j) +
      (∑ i, d.nuOut i * net.outCap i) + (∑ j, d.nuIn j * net.inCap j) +
      (∑ i, ∑ j, d.muLine i j * net.lineCap i j) := by
    rw [show ∑ i, d.nuOut i * (net.outCap i - ∑ j, x.f i j) = (∑ i, d.nuOut i * net.outCap i) -
        ∑ i, ∑ j, d.nuOut i * x.f i j by simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib],
      show ∑ j, d.nuIn j * (net.inCap j - ∑ i, x.f i j) = (∑ j, d.nuIn j * net.inCap j) -
        ∑ i, ∑ j, d.nuIn j * x.f i j by
        simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]; rw [Finset.sum_comm],
      show ∑ i, ∑ j, d.muLine i j * (net.lineCap i j - x.f i j) =
        (∑ i, ∑ j, d.muLine i j * net.lineCap i j) - ∑ i, ∑ j, d.muLine i j * x.f i j by
        simp_rw [mul_sub, Finset.sum_sub_distrib],
      show ∑ i, ∑ j, (net.cN - (d.lam j - d.lam i - d.nuOut i - d.nuIn j - d.muLine i j)) *
        x.f i j = (∑ i, ∑ j, net.cN * x.f i j) - (∑ i, ∑ j, (d.lam j - d.lam i) * x.f i j) +
        (∑ i, ∑ j, d.nuOut i * x.f i j) + (∑ i, ∑ j, d.nuIn j * x.f i j) +
        (∑ i, ∑ j, d.muLine i j * x.f i j) by
        simp_rw [show ∀ i j, (net.cN - (d.lam j - d.lam i - d.nuOut i - d.nuIn j -
            d.muLine i j)) * x.f i j = net.cN * x.f i j - (d.lam j - d.lam i) * x.f i j +
            d.nuOut i * x.f i j + d.nuIn j * x.f i j + d.muLine i j * x.f i j from
          fun i j ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]]
    ring
  have hw_exp : (∑ w, (net.cW w - d.lam (net.windBus w) + d.muW w) * (x.pW w - net.pWMin w)) +
      (∑ w, d.muW w * (cf * net.pWMax w - x.pW w)) = (∑ w, net.cW w * x.pW w) -
      (∑ w, d.lam (net.windBus w) * x.pW w) - ∑ w, ((net.cW w - d.lam (net.windBus w) +
        d.muW w) * net.pWMin w - d.muW w * (cf * net.pWMax w)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have ht_exp : (∑ t, (net.cT t - d.lam (net.thermBus t) + d.muT t) * (x.pT t - net.pTMin t)) +
      (∑ t, d.muT t * (net.pTMax t - x.pT t)) = (∑ t, net.cT t * x.pT t) -
      (∑ t, d.lam (net.thermBus t) * x.pT t) - ∑ t, ((net.cT t - d.lam (net.thermBus t) +
        d.muT t) * net.pTMin t - d.muT t * net.pTMax t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hnsp_exp : ∑ i, (net.cNsp - d.lam i) * x.nsp i = (∑ i, net.cNsp * x.nsp i) -
      ∑ i, d.lam i * x.nsp i := by simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [nwHourlyObj_def, nwHourlyDualObj_def, hdemand, hf_cost]
  linarith [hw_exp, ht_exp, hnsp_exp, hflow]

/-- **Weak LP duality** for a single hour of the network-constrained economic dispatch LP. -/
theorem nwHourly_weak_duality {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ}
    {x : NwHourlyDispatch Node W Th} {d : NwHourlyDual Node W Th}
    (hx : IsNwHourlyFeasible net cf demand x) (hd : IsNwHourlyDualFeasible net d) :
    nwHourlyDualObj net cf demand d ≤ nwHourlyObj net x := by
  rw [← sub_nonneg, nwHourly_duality_gap_eq net cf demand x d hx.2.2.1]
  repeat refine add_nonneg ?_ ?_
  all_goals refine sum_nonneg_univ fun a ↦ ?_
  · exact mul_nonneg (by linarith [hd.2.2.2.2.2.1 a]) (sub_nonneg.mpr (hx.1 a).1)
  · exact mul_nonneg (hd.1 a) (sub_nonneg.mpr (hx.1 a).2)
  · exact mul_nonneg (by linarith [hd.2.2.2.2.2.2.1 a]) (sub_nonneg.mpr (hx.2.1 a).1)
  · exact mul_nonneg (hd.2.1 a) (sub_nonneg.mpr (hx.2.1 a).2)
  · exact mul_nonneg (sub_nonneg.mpr (hd.2.2.2.2.2.2.2.1 a)) (hx.2.2.2.2.2.1 a)
  · exact sum_nonneg_univ fun b ↦
      mul_nonneg (sub_nonneg.mpr (hd.2.2.2.2.2.2.2.2 a b)) (hx.2.2.2.2.2.2 a b).1
  · exact mul_nonneg (hd.2.2.1 a) (sub_nonneg.mpr (hx.2.2.2.1 a))
  · exact mul_nonneg (hd.2.2.2.1 a) (sub_nonneg.mpr (hx.2.2.2.2.1 a))
  · exact sum_nonneg_univ fun b ↦
      mul_nonneg (hd.2.2.2.2.1 a b) (sub_nonneg.mpr (hx.2.2.2.2.2.2 a b).2)

/-- **Complementary slackness characterization** for a single-hour network ED primal–dual pair. -/
theorem nwHourly_complementary_slackness_iff {net : NodalNetwork Node W Th} {cf : ℝ}
    {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th} {d : NwHourlyDual Node W Th}
    (hx : IsNwHourlyFeasible net cf demand x) (hd : IsNwHourlyDualFeasible net d) :
    nwHourlyObj net x = nwHourlyDualObj net cf demand d ↔
      (∀ w, (net.cW w - d.lam (net.windBus w) + d.muW w) * (x.pW w - net.pWMin w) = 0) ∧
      (∀ w, d.muW w * (cf * net.pWMax w - x.pW w) = 0) ∧
      (∀ t, (net.cT t - d.lam (net.thermBus t) + d.muT t) * (x.pT t - net.pTMin t) = 0) ∧
      (∀ t, d.muT t * (net.pTMax t - x.pT t) = 0) ∧
      (∀ i, (net.cNsp - d.lam i) * x.nsp i = 0) ∧
      (∀ i j, (net.cN - (d.lam j - d.lam i - d.nuOut i - d.nuIn j - d.muLine i j)) *
        x.f i j = 0) ∧
      (∀ i, d.nuOut i * (net.outCap i - ∑ j, x.f i j) = 0) ∧
      (∀ j, d.nuIn j * (net.inCap j - ∑ i, x.f i j) = 0) ∧
      (∀ i j, d.muLine i j * (net.lineCap i j - x.f i j) = 0) := by
  have ht1 : ∀ w, 0 ≤ (net.cW w - d.lam (net.windBus w) + d.muW w) * (x.pW w - net.pWMin w) :=
    fun w ↦ mul_nonneg (by linarith [hd.2.2.2.2.2.1 w]) (sub_nonneg.mpr (hx.1 w).1)
  have ht2 : ∀ w, 0 ≤ d.muW w * (cf * net.pWMax w - x.pW w) :=
    fun w ↦ mul_nonneg (hd.1 w) (sub_nonneg.mpr (hx.1 w).2)
  have ht3 : ∀ t, 0 ≤ (net.cT t - d.lam (net.thermBus t) + d.muT t) * (x.pT t - net.pTMin t) :=
    fun t ↦ mul_nonneg (by linarith [hd.2.2.2.2.2.2.1 t]) (sub_nonneg.mpr (hx.2.1 t).1)
  have ht4 : ∀ t, 0 ≤ d.muT t * (net.pTMax t - x.pT t) :=
    fun t ↦ mul_nonneg (hd.2.1 t) (sub_nonneg.mpr (hx.2.1 t).2)
  have ht5 : ∀ i, 0 ≤ (net.cNsp - d.lam i) * x.nsp i :=
    fun i ↦ mul_nonneg (sub_nonneg.mpr (hd.2.2.2.2.2.2.2.1 i)) (hx.2.2.2.2.2.1 i)
  have ht6 : ∀ i j,
      0 ≤ (net.cN - (d.lam j - d.lam i - d.nuOut i - d.nuIn j - d.muLine i j)) * x.f i j :=
    fun i j ↦ mul_nonneg (sub_nonneg.mpr (hd.2.2.2.2.2.2.2.2 i j)) (hx.2.2.2.2.2.2 i j).1
  have ht7 : ∀ i, 0 ≤ d.nuOut i * (net.outCap i - ∑ j, x.f i j) :=
    fun i ↦ mul_nonneg (hd.2.2.1 i) (sub_nonneg.mpr (hx.2.2.2.1 i))
  have ht8 : ∀ j, 0 ≤ d.nuIn j * (net.inCap j - ∑ i, x.f i j) :=
    fun j ↦ mul_nonneg (hd.2.2.2.1 j) (sub_nonneg.mpr (hx.2.2.2.2.1 j))
  have ht9 : ∀ i j, 0 ≤ d.muLine i j * (net.lineCap i j - x.f i j) :=
    fun i j ↦ mul_nonneg (hd.2.2.2.2.1 i j) (sub_nonneg.mpr (hx.2.2.2.2.2.2 i j).2)
  have s1 := sum_nonneg_univ ht1; have s2 := sum_nonneg_univ ht2; have s3 := sum_nonneg_univ ht3
  have s4 := sum_nonneg_univ ht4; have s5 := sum_nonneg_univ ht5
  have s6i := fun i ↦ sum_nonneg_univ (ht6 i); have s6 := sum_nonneg_univ s6i
  have s7 := sum_nonneg_univ ht7; have s8 := sum_nonneg_univ ht8
  have s9i := fun i ↦ sum_nonneg_univ (ht9 i); have s9 := sum_nonneg_univ s9i
  have p12 := add_nonneg s1 s2; have p13 := add_nonneg p12 s3; have p14 := add_nonneg p13 s4
  have p15 := add_nonneg p14 s5; have p16 := add_nonneg p15 s6; have p17 := add_nonneg p16 s7
  have p18 := add_nonneg p17 s8
  rw [← sub_eq_zero, nwHourly_duality_gap_eq net cf demand x d hx.2.2.1,
    add_eq_zero_iff_of_nonneg p18 s9, add_eq_zero_iff_of_nonneg p17 s8,
    add_eq_zero_iff_of_nonneg p16 s7, add_eq_zero_iff_of_nonneg p15 s6,
    add_eq_zero_iff_of_nonneg p14 s5, add_eq_zero_iff_of_nonneg p13 s4,
    add_eq_zero_iff_of_nonneg p12 s3, add_eq_zero_iff_of_nonneg s1 s2]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ ht1 w),
    Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ ht2 w), Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦
      ht3 t), Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ ht4 t), Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ ht5 i), Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ s6i i),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ht6 _ j), Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ ht7 i), Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ht8 j),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ s9i i), Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ ht9 _ j), Finset.mem_univ, forall_true_left, and_assoc]

/-- Zero duality gap certifies single-hour primal optimality. -/
theorem isNwHourlyOptimal_of_complementary_slackness {net : NodalNetwork Node W Th}
    {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th} {d : NwHourlyDual Node W Th}
    (hx : IsNwHourlyFeasible net cf demand x) (hd : IsNwHourlyDualFeasible net d)
    (heq : nwHourlyObj net x = nwHourlyDualObj net cf demand d) :
    IsNwHourlyOptimal net cf demand x :=
  ⟨hx, fun _ hx' ↦ heq.trans_le (nwHourly_weak_duality hx' hd)⟩

/-- Zero duality gap certifies single-hour dual optimality. -/
theorem isNwHourlyDualOptimal_of_complementary_slackness {net : NodalNetwork Node W Th}
    {cf : ℝ} {demand : Node → ℝ} {x : NwHourlyDispatch Node W Th} {d : NwHourlyDual Node W Th}
    (hx : IsNwHourlyFeasible net cf demand x) (hd : IsNwHourlyDualFeasible net d)
    (heq : nwHourlyObj net x = nwHourlyDualObj net cf demand d) :
    IsNwHourlyDualOptimal net cf demand d :=
  ⟨hd, fun _ hd' ↦ (nwHourly_weak_duality hx hd').trans_eq heq⟩

private abbrev NwStdRow (Node W Th : Type*) := Node ⊕ W ⊕ Th ⊕ Node ⊕ Node ⊕ (Node × Node)

private abbrev NwStdCol (Node W Th : Type*) :=
  (W ⊕ Th ⊕ Node ⊕ (Node × Node)) ⊕ (W ⊕ Th ⊕ Node ⊕ Node ⊕ (Node × Node))

private noncomputable def nwStdMatrix (net : NodalNetwork Node W Th) :
    Matrix (NwStdRow Node W Th) (NwStdCol Node W Th) ℝ :=
  let _ := Classical.decEq Node; let _ := Classical.decEq W; let _ := Classical.decEq Th
  Matrix.of fun r col ↦ match r, col with
    | .inl i, .inl (.inl w) => if net.windBus w = i then 1 else 0
    | .inl i, .inl (.inr (.inl t)) => if net.thermBus t = i then 1 else 0
    | .inl i, .inl (.inr (.inr (.inl i'))) => if i' = i then 1 else 0
    | .inl i, .inl (.inr (.inr (.inr (a, b)))) =>
        (if b = i then (1 : ℝ) else 0) - (if a = i then 1 else 0)
    | .inr (.inl w), .inl (.inl w') | .inr (.inl w), .inr (.inl w') => if w' = w then 1 else 0
    | .inr (.inr (.inl t)), .inl (.inr (.inl t'))
    | .inr (.inr (.inl t)), .inr (.inr (.inl t')) => if t' = t then 1 else 0
    | .inr (.inr (.inr (.inl i))), .inl (.inr (.inr (.inr (a, _)))) => if a = i then 1 else 0
    | .inr (.inr (.inr (.inl i))), .inr (.inr (.inr (.inl i'))) => if i' = i then 1 else 0
    | .inr (.inr (.inr (.inr (.inl i)))), .inl (.inr (.inr (.inr (_, b)))) =>
        if b = i then 1 else 0
    | .inr (.inr (.inr (.inr (.inl i)))), .inr (.inr (.inr (.inr (.inl i')))) =>
        if i' = i then 1 else 0
    | .inr (.inr (.inr (.inr (.inr (i, j))))), .inl (.inr (.inr (.inr (a, b))))
    | .inr (.inr (.inr (.inr (.inr (i, j))))), .inr (.inr (.inr (.inr (.inr (a, b))))) =>
        if a = i ∧ b = j then 1 else 0
    | _, _ => 0

private noncomputable def nwStdRhs (net : NodalNetwork Node W Th) (cf : ℝ)
    (demand : Node → ℝ) : NwStdRow Node W Th → ℝ
  | .inl i => let _ := Classical.decEq Node
      demand i - (∑ w, if net.windBus w = i then net.pWMin w else 0) -
        (∑ t, if net.thermBus t = i then net.pTMin t else 0)
  | .inr (.inl w) => cf * net.pWMax w - net.pWMin w
  | .inr (.inr (.inl t)) => net.pTMax t - net.pTMin t
  | .inr (.inr (.inr (.inl i))) => net.outCap i
  | .inr (.inr (.inr (.inr (.inl i)))) => net.inCap i
  | .inr (.inr (.inr (.inr (.inr (i, j))))) => net.lineCap i j

private def nwStdCost (net : NodalNetwork Node W Th) : NwStdCol Node W Th → ℝ
  | .inl (.inl w) => net.cW w | .inl (.inr (.inl t)) => net.cT t
  | .inl (.inr (.inr (.inl _))) => net.cNsp | .inl (.inr (.inr (.inr _))) => net.cN | .inr _ => 0

private def nwStdZOf (net : NodalNetwork Node W Th) (cf : ℝ)
    (x' : NwHourlyDispatch Node W Th) : NwStdCol Node W Th → ℝ
  | .inl (.inl w) => x'.pW w - net.pWMin w | .inl (.inr (.inl t)) => x'.pT t - net.pTMin t
  | .inl (.inr (.inr (.inl i))) => x'.nsp i | .inl (.inr (.inr (.inr (i, j)))) => x'.f i j
  | .inr (.inl w) => cf * net.pWMax w - x'.pW w | .inr (.inr (.inl t)) => net.pTMax t - x'.pT t
  | .inr (.inr (.inr (.inl i))) => net.outCap i - ∑ j, x'.f i j
  | .inr (.inr (.inr (.inr (.inl i)))) => net.inCap i - ∑ j, x'.f j i
  | .inr (.inr (.inr (.inr (.inr (i, j))))) => net.lineCap i j - x'.f i j

private def nwStdDispOf (net : NodalNetwork Node W Th) (z : NwStdCol Node W Th → ℝ) :
    NwHourlyDispatch Node W Th where
  pW := fun w ↦ z (.inl (.inl w)) + net.pWMin w
  pT := fun t ↦ z (.inl (.inr (.inl t))) + net.pTMin t
  nsp := fun i ↦ z (.inl (.inr (.inr (.inl i))))
  f := fun i j ↦ z (.inl (.inr (.inr (.inr (i, j)))))

omit [Fintype W] [Fintype Th] in
private lemma nwStdDispOf_zOf (net : NodalNetwork Node W Th) (cf : ℝ)
    (x' : NwHourlyDispatch Node W Th) : nwStdDispOf net (nwStdZOf net cf x') = x' := by
  ext <;> simp [nwStdDispOf, nwStdZOf]

private lemma sum_nwStdCol (f : NwStdCol Node W Th → ℝ) :
    (∑ col, f col) = (∑ w, f (.inl (.inl w))) + (∑ t, f (.inl (.inr (.inl t)))) +
      (∑ i, f (.inl (.inr (.inr (.inl i))))) + (∑ i, ∑ j, f (.inl (.inr (.inr (.inr (i, j)))))) +
      (∑ w, f (.inr (.inl w))) + (∑ t, f (.inr (.inr (.inl t)))) +
      (∑ i, f (.inr (.inr (.inr (.inl i))))) + (∑ i, f (.inr (.inr (.inr (.inr (.inl i)))))) +
      (∑ i, ∑ j, f (.inr (.inr (.inr (.inr (.inr (i, j))))))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]; ring

private lemma sum_nwStdRow (f : NwStdRow Node W Th → ℝ) :
    (∑ r, f r) = (∑ i, f (.inl i)) + (∑ w, f (.inr (.inl w))) +
      (∑ t, f (.inr (.inr (.inl t)))) + (∑ i, f (.inr (.inr (.inr (.inl i))))) +
      (∑ i, f (.inr (.inr (.inr (.inr (.inl i)))))) +
      (∑ i, ∑ j, f (.inr (.inr (.inr (.inr (.inr (i, j))))))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]; ring

private lemma nwStd_cost_dot (net : NodalNetwork Node W Th) (z : NwStdCol Node W Th → ℝ) :
    nwStdCost net ⬝ᵥ z + ((∑ w, net.cW w * net.pWMin w) + (∑ t, net.cT t * net.pTMin t)) =
      nwHourlyObj net (nwStdDispOf net z) := by
  rw [dotProduct, sum_nwStdCol]
  simp only [nwStdCost, zero_mul, Finset.sum_const_zero, add_zero, nwHourlyObj_def, nwStdDispOf]
  have hw : (∑ w, net.cW w * z (.inl (.inl w))) + (∑ w, net.cW w * net.pWMin w) =
      ∑ w, net.cW w * (z (.inl (.inl w)) + net.pWMin w) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by ring
  have ht : (∑ t, net.cT t * z (.inl (.inr (.inl t)))) + (∑ t, net.cT t * net.pTMin t) =
      ∑ t, net.cT t * (z (.inl (.inr (.inl t))) + net.pTMin t) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hf : ∑ i, ∑ j, net.cN * z (.inl (.inr (.inr (.inr (i, j))))) =
      ∑ i, ∑ j, net.cN * z (.inl (.inr (.inr (.inr (j, i))))) := Finset.sum_comm
  linarith [hw, ht, hf]

private lemma sum_prod_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (g : ι → ι → ℝ) :
    (∑ a, ∑ b, (if a = i ∧ b = j then (1 : ℝ) else 0) * g a b) = g i j := by
  rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (by simp),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; simp

private lemma nwStdMatrix_mulVec (net : NodalNetwork Node W Th)
    (z : NwStdCol Node W Th → ℝ) :
    (∀ i : Node, Matrix.mulVec (nwStdMatrix net) z (.inl i) =
      let _ := Classical.decEq Node
      (∑ a, z (.inl (.inr (.inr (.inr (a, i)))))) -
        (∑ b, z (.inl (.inr (.inr (.inr (i, b)))))) + z (.inl (.inr (.inr (.inl i)))) +
        (∑ w, if net.windBus w = i then z (.inl (.inl w)) else 0) +
        (∑ t, if net.thermBus t = i then z (.inl (.inr (.inl t))) else 0)) ∧
    (∀ w : W, Matrix.mulVec (nwStdMatrix net) z (.inr (.inl w)) =
      z (.inl (.inl w)) + z (.inr (.inl w))) ∧
    (∀ t : Th, Matrix.mulVec (nwStdMatrix net) z (.inr (.inr (.inl t))) =
      z (.inl (.inr (.inl t))) + z (.inr (.inr (.inl t)))) ∧
    (∀ i : Node, Matrix.mulVec (nwStdMatrix net) z (.inr (.inr (.inr (.inl i)))) =
      (∑ j, z (.inl (.inr (.inr (.inr (i, j)))))) + z (.inr (.inr (.inr (.inl i))))) ∧
    (∀ i : Node, Matrix.mulVec (nwStdMatrix net) z (.inr (.inr (.inr (.inr (.inl i))))) =
      (∑ j, z (.inl (.inr (.inr (.inr (j, i)))))) + z (.inr (.inr (.inr (.inr (.inl i)))))) ∧
    (∀ i j : Node, Matrix.mulVec (nwStdMatrix net) z (.inr (.inr (.inr (.inr (.inr (i, j)))))) =
      z (.inl (.inr (.inr (.inr (i, j))))) + z (.inr (.inr (.inr (.inr (.inr (i, j))))))) := by
  classical
  refine ⟨fun i ↦ ?_, fun w ↦ ?_, fun t ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [Matrix.mulVec, dotProduct, sum_nwStdCol]
    simp only [nwStdMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hf : ∑ a, ∑ b, ((if b = i then (1 : ℝ) else 0) - if a = i then 1 else 0) *
        z (.inl (.inr (.inr (.inr (a, b))))) = (∑ a, z (.inl (.inr (.inr (.inr (a, i)))))) -
          ∑ b, z (.inl (.inr (.inr (.inr (i, b))))) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [show (∑ a, ∑ b, (if b = i then z (.inl (.inr (.inr (.inr (a, b))))) else 0)) =
          ∑ a, z (.inl (.inr (.inr (.inr (a, i))))) by simp,
        show (∑ a, ∑ b, (if a = i then z (.inl (.inr (.inr (.inr (a, b))))) else 0)) =
          ∑ b, z (.inl (.inr (.inr (.inr (i, b))))) by rw [Finset.sum_comm]; simp]
    rw [hf]; ring
  · rw [Matrix.mulVec, dotProduct, sum_nwStdCol]; simp [nwStdMatrix]
  · rw [Matrix.mulVec, dotProduct, sum_nwStdCol]; simp [nwStdMatrix]
  · rw [Matrix.mulVec, dotProduct, sum_nwStdCol]; simp [nwStdMatrix]
  · rw [Matrix.mulVec, dotProduct, sum_nwStdCol]
    simp only [nwStdMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [Matrix.mulVec, dotProduct, sum_nwStdCol]
    simp only [nwStdMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_prod_eq_self i j (fun a b ↦ z (.inl (.inr (.inr (.inr (a, b)))))),
      sum_prod_eq_self i j (fun a b ↦ z (.inr (.inr (.inr (.inr (.inr (a, b)))))))]

private lemma nwStdMatrix_transpose_mulVec (net : NodalNetwork Node W Th)
    (y : NwStdRow Node W Th → ℝ) (col : NwStdCol Node W Th) :
    Matrix.mulVec (nwStdMatrix net).transpose y col = match col with
      | .inl (.inl w) => y (.inl (net.windBus w)) + y (.inr (.inl w))
      | .inl (.inr (.inl t)) => y (.inl (net.thermBus t)) + y (.inr (.inr (.inl t)))
      | .inl (.inr (.inr (.inl i))) => y (.inl i)
      | .inl (.inr (.inr (.inr (i, j)))) => (y (.inl j) - y (.inl i)) +
          y (.inr (.inr (.inr (.inl i)))) + y (.inr (.inr (.inr (.inr (.inl j))))) +
          y (.inr (.inr (.inr (.inr (.inr (i, j))))))
      | .inr (.inl w) => y (.inr (.inl w)) | .inr (.inr (.inl t)) => y (.inr (.inr (.inl t)))
      | .inr (.inr (.inr (.inl i))) => y (.inr (.inr (.inr (.inl i))))
      | .inr (.inr (.inr (.inr (.inl i)))) => y (.inr (.inr (.inr (.inr (.inl i)))))
      | .inr (.inr (.inr (.inr (.inr (i, j))))) => y (.inr (.inr (.inr (.inr (.inr (i, j)))))) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_nwStdRow]
  rcases col with (w | t | i | ⟨i, j⟩) | (w | t | i | i | ⟨i, j⟩)
  all_goals try (simp [nwStdMatrix]; done)
  · simp only [nwStdMatrix, Matrix.transpose_apply, Matrix.of_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [show (∑ x_1, ((if j = x_1 then (1 : ℝ) else 0) - if i = x_1 then 1 else 0) *
          y (.inl x_1)) = y (.inl j) - y (.inl i) by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]; simp,
      show (∑ x_1, (if i = x_1 then (1 : ℝ) else 0) * y (.inr (.inr (.inr (.inl x_1))))) =
        y (.inr (.inr (.inr (.inl i)))) by simp,
      show (∑ x_1, (if j = x_1 then (1 : ℝ) else 0) * y (.inr (.inr (.inr (.inr (.inl x_1)))))) =
        y (.inr (.inr (.inr (.inr (.inl j))))) by simp,
      show (∑ a, ∑ b, (if i = a ∧ j = b then (1 : ℝ) else 0) *
          y (.inr (.inr (.inr (.inr (.inr (a, b))))))) =
        y (.inr (.inr (.inr (.inr (.inr (i, j)))))) by
        simp_rw [eq_comm (a := i), eq_comm (a := j)]
        exact sum_prod_eq_self i j (fun a b ↦ y (.inr (.inr (.inr (.inr (.inr (a, b)))))))]
  · simp only [nwStdMatrix, Matrix.transpose_apply, Matrix.of_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    simp_rw [eq_comm (a := i), eq_comm (a := j)]
    exact sum_prod_eq_self i j (fun a b ↦ y (.inr (.inr (.inr (.inr (.inr (a, b)))))))

omit [Fintype Node] in
private lemma sum_ite_bus_sub {ι : Type*} [Fintype ι] (bus : ι → Node) (i : Node) (a b : ι → ℝ) :
    let _ := Classical.decEq Node
    (∑ g, if bus g = i then a g - b g else 0) =
      (∑ g, if bus g = i then a g else 0) - ∑ g, if bus g = i then b g else 0 := by
  classical
  intro _; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> ring

omit [Fintype Node] in
private lemma sum_ite_bus_add {ι : Type*} [Fintype ι] (bus : ι → Node) (i : Node) (a b : ι → ℝ) :
    let _ := Classical.decEq Node
    (∑ g, if bus g = i then a g + b g else 0) =
      (∑ g, if bus g = i then a g else 0) + ∑ g, if bus g = i then b g else 0 := by
  classical
  intro _; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> ring

private lemma nwStd_primalFeasible_zOf (net : NodalNetwork Node W Th) (cf : ℝ)
    (demand : Node → ℝ) {x' : NwHourlyDispatch Node W Th}
    (hx' : IsNwHourlyFeasible net cf demand x') :
    LinearProgramming.IsPrimalFeasible (nwStdMatrix net) (nwStdRhs net cf demand)
      (nwStdZOf net cf x') := by
  classical
  rw [LinearProgramming.isPrimalFeasible_iff]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := nwStdMatrix_mulVec net (nwStdZOf net cf x')
  refine ⟨funext fun r ↦ ?_, fun col ↦ ?_⟩
  · rcases r with i | w | t | i | i | ⟨i, j⟩
    · rw [r1 i]; have hw := sum_ite_bus_sub net.windBus i x'.pW net.pWMin
      have ht := sum_ite_bus_sub net.thermBus i x'.pT net.pTMin
      have hbal := hx'.2.2.1 i; rw [nwBusGen_def] at hbal
      simp only [nwStdRhs, nwStdZOf] at hw ht ⊢; linarith [hw, ht, hbal]
    all_goals first | (rw [r2 w]; simp [nwStdRhs, nwStdZOf]) |
      (rw [r3 t]; simp [nwStdRhs, nwStdZOf]) | (rw [r4 i]; simp [nwStdRhs, nwStdZOf]) |
      (rw [r5 i]; simp [nwStdRhs, nwStdZOf]) | (rw [r6 i j]; simp [nwStdRhs, nwStdZOf])
  · rcases col with (w | t | i | ⟨i, j⟩) | (w | t | i | i | ⟨i, j⟩)
    exacts [sub_nonneg.mpr (hx'.1 w).1, sub_nonneg.mpr (hx'.2.1 t).1, hx'.2.2.2.2.2.1 i,
      (hx'.2.2.2.2.2.2 i j).1, sub_nonneg.mpr (hx'.1 w).2, sub_nonneg.mpr (hx'.2.1 t).2,
      sub_nonneg.mpr (hx'.2.2.2.1 i), sub_nonneg.mpr (hx'.2.2.2.2.1 i),
      sub_nonneg.mpr (hx'.2.2.2.2.2.2 i j).2]

private lemma nwStd_dispOf_feasible (net : NodalNetwork Node W Th) (cf : ℝ)
    (demand : Node → ℝ) {z : NwStdCol Node W Th → ℝ}
    (hz : LinearProgramming.IsPrimalFeasible (nwStdMatrix net) (nwStdRhs net cf demand) z) :
    IsNwHourlyFeasible net cf demand (nwStdDispOf net z) := by
  classical
  rw [LinearProgramming.isPrimalFeasible_iff] at hz; rcases hz with ⟨hAz, hz0⟩
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := nwStdMatrix_mulVec net z
  refine ⟨fun w ↦ ⟨by have := hz0 (.inl (.inl w)); simp [nwStdDispOf]; linarith,
      by have hr := congrFun hAz (.inr (.inl w)); have := hz0 (.inr (.inl w))
         rw [r2 w] at hr; simp only [nwStdRhs, nwStdDispOf] at hr ⊢; linarith⟩,
    fun t ↦ ⟨by have := hz0 (.inl (.inr (.inl t))); simp [nwStdDispOf]; linarith,
      by have hr := congrFun hAz (.inr (.inr (.inl t))); have := hz0 (.inr (.inr (.inl t)))
         rw [r3 t] at hr; simp only [nwStdRhs, nwStdDispOf] at hr ⊢; linarith⟩,
    fun i ↦ by
      have hr := congrFun hAz (.inl i); rw [r1 i] at hr; rw [nwBusGen_def]
      have hw := sum_ite_bus_add net.windBus i (fun w ↦ z (.inl (.inl w))) net.pWMin
      have ht := sum_ite_bus_add net.thermBus i (fun t ↦ z (.inl (.inr (.inl t)))) net.pTMin
      simp only [nwStdRhs, nwStdDispOf] at hr hw ht ⊢; linarith [hw, ht, hr],
    fun i ↦ by have hr := congrFun hAz (.inr (.inr (.inr (.inl i))))
               have := hz0 (.inr (.inr (.inr (.inl i))))
               rw [r4 i] at hr; simp only [nwStdRhs, nwStdDispOf] at hr ⊢; linarith,
    fun i ↦ by have hr := congrFun hAz (.inr (.inr (.inr (.inr (.inl i)))))
               have := hz0 (.inr (.inr (.inr (.inr (.inl i)))))
               rw [r5 i] at hr; simp only [nwStdRhs, nwStdDispOf] at hr ⊢; linarith,
    fun i ↦ hz0 (.inl (.inr (.inr (.inl i)))),
    fun i j ↦ ⟨hz0 (.inl (.inr (.inr (.inr (i, j))))),
      by have hr := congrFun hAz (.inr (.inr (.inr (.inr (.inr (i, j))))))
         have := hz0 (.inr (.inr (.inr (.inr (.inr (i, j))))))
         rw [r6 i j] at hr; simp only [nwStdRhs, nwStdDispOf] at hr ⊢; linarith⟩⟩

private def nwHourlyDualOfStd (y : NwStdRow Node W Th → ℝ) : NwHourlyDual Node W Th where
  lam := fun i ↦ y (.inl i); muW := fun w ↦ -y (.inr (.inl w))
  muT := fun t ↦ -y (.inr (.inr (.inl t)))
  nuOut := fun i ↦ -y (.inr (.inr (.inr (.inl i))))
  nuIn := fun i ↦ -y (.inr (.inr (.inr (.inr (.inl i)))))
  muLine := fun i j ↦ -y (.inr (.inr (.inr (.inr (.inr (i, j))))))

private lemma nwStd_dualObj_eq (net : NodalNetwork Node W Th) (cf : ℝ)
    (demand : Node → ℝ) (y : NwStdRow Node W Th → ℝ) :
    nwHourlyDualObj net cf demand (nwHourlyDualOfStd y) = nwStdRhs net cf demand ⬝ᵥ y +
      ((∑ w, net.cW w * net.pWMin w) + (∑ t, net.cT t * net.pTMin t)) := by
  classical
  rw [nwHourlyDualObj_def, dotProduct, sum_nwStdRow]
  have sw : (∑ i, (∑ w, if net.windBus w = i then net.pWMin w else 0) * y (.inl i)) =
      ∑ w, y (.inl (net.windBus w)) * net.pWMin w := by
    simp_rw [mul_comm _ (y _)]; exact sum_ite_bus_mul net.windBus (fun x ↦ y (.inl x)) net.pWMin
  have st : (∑ i, (∑ t, if net.thermBus t = i then net.pTMin t else 0) * y (.inl i)) =
      ∑ t, y (.inl (net.thermBus t)) * net.pTMin t := by
    simp_rw [mul_comm _ (y _)]; exact sum_ite_bus_mul net.thermBus (fun x ↦ y (.inl x)) net.pTMin
  have hw1 : ∑ x_1, nwStdRhs net cf demand (.inl x_1) * y (.inl x_1) = (∑ i, y (.inl i) *
      demand i) - (∑ w, y (.inl (net.windBus w)) * net.pWMin w) -
      ∑ t, y (.inl (net.thermBus t)) * net.pTMin t := by
    simp only [nwStdRhs]; simp_rw [sub_mul, Finset.sum_sub_distrib, sw, st]
    exact congrArg (· - _ - _) (Finset.sum_congr rfl fun i _ ↦ mul_comm (demand i) (y (.inl i)))
  have hw2 : ∑ w, ((net.cW w - (nwHourlyDualOfStd y).lam (net.windBus w) +
        (nwHourlyDualOfStd y).muW w) * net.pWMin w - (nwHourlyDualOfStd y).muW w *
      (cf * net.pWMax w)) = (∑ w, nwStdRhs net cf demand (.inr (.inl w)) * y (.inr (.inl w))) +
      (∑ w, net.cW w * net.pWMin w) - ∑ w, y (.inl (net.windBus w)) * net.pWMin w := by
    simp only [nwStdRhs, nwHourlyDualOfStd]; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have ht2 : ∑ t, ((net.cT t - (nwHourlyDualOfStd y).lam (net.thermBus t) +
        (nwHourlyDualOfStd y).muT t) * net.pTMin t - (nwHourlyDualOfStd y).muT t * net.pTMax t) =
      (∑ t, nwStdRhs net cf demand (.inr (.inr (.inl t))) * y (.inr (.inr (.inl t)))) +
        (∑ t, net.cT t * net.pTMin t) - ∑ t, y (.inl (net.thermBus t)) * net.pTMin t := by
    simp only [nwStdRhs, nwHourlyDualOfStd]; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have ho : ∑ i, (nwHourlyDualOfStd y).nuOut i * net.outCap i = - ∑ i, nwStdRhs net cf demand
      (.inr (.inr (.inr (.inl i)))) * y (.inr (.inr (.inr (.inl i)))) := by
    simp only [nwStdRhs, nwHourlyDualOfStd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hi : ∑ i, (nwHourlyDualOfStd y).nuIn i * net.inCap i = - ∑ i, nwStdRhs net cf demand
      (.inr (.inr (.inr (.inr (.inl i))))) * y (.inr (.inr (.inr (.inr (.inl i))))) := by
    simp only [nwStdRhs, nwHourlyDualOfStd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hl : ∑ i, ∑ j, (nwHourlyDualOfStd y).muLine i j * net.lineCap i j = - ∑ i, ∑ j,
      nwStdRhs net cf demand (.inr (.inr (.inr (.inr (.inr (i, j)))))) *
        y (.inr (.inr (.inr (.inr (.inr (i, j)))))) := by
    simp only [nwStdRhs, nwHourlyDualOfStd]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlam : ∑ i, (nwHourlyDualOfStd y).lam i * demand i = ∑ i, y (.inl i) * demand i := rfl
  linarith [hw1, hw2, ht2, ho, hi, hl, hlam]

/-- **Strong LP duality** for the single-hour network-constrained economic dispatch LP, proved via
unconditional standard-form LP strong duality
(`LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal`). -/
theorem exists_nwHourlyDualOptimal_of_isNwHourlyOptimal
    {net : NodalNetwork Node W Th} {cf : ℝ} {demand : Node → ℝ}
    {x : NwHourlyDispatch Node W Th} (hx : IsNwHourlyOptimal net cf demand x) :
    ∃ d : NwHourlyDual Node W Th, IsNwHourlyDualOptimal net cf demand d ∧
      nwHourlyDualObj net cf demand d = nwHourlyObj net x := by
  have hcz : nwStdCost net ⬝ᵥ nwStdZOf net cf x +
      ((∑ w, net.cW w * net.pWMin w) + (∑ t, net.cT t * net.pTMin t)) = nwHourlyObj net x := by
    simpa [nwStdDispOf_zOf] using nwStd_cost_dot net (nwStdZOf net cf x)
  have hx_lp : LinearProgramming.IsPrimalOptimal
      (nwStdMatrix net) (nwStdRhs net cf demand) (nwStdCost net) (nwStdZOf net cf x) := by
    rw [LinearProgramming.isPrimalOptimal_iff]
    refine ⟨nwStd_primalFeasible_zOf net cf demand hx.1, fun z hz ↦ ?_⟩
    have hopt := hx.2 (nwStdDispOf net z) (nwStd_dispOf_feasible net cf demand hz)
    linarith [hcz, nwStd_cost_dot net z]
  obtain ⟨y, hy, hyEq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hx_lp
  have hdy := hy.isDualFeasible; rw [LinearProgramming.isDualFeasible_iff] at hdy
  have hd_feas : IsNwHourlyDualFeasible net (nwHourlyDualOfStd y) := by
    have hc (c : NwStdCol Node W Th) :
        Matrix.mulVec (nwStdMatrix net).transpose y c ≤ nwStdCost net c := hdy c
    simp only [nwStdMatrix_transpose_mulVec] at hc
    refine ⟨fun w ↦ by simpa [nwStdCost, nwHourlyDualOfStd] using hc (.inr (.inl w)),
      fun t ↦ by simpa [nwStdCost, nwHourlyDualOfStd] using hc (.inr (.inr (.inl t))),
      fun i ↦ by simpa [nwStdCost, nwHourlyDualOfStd] using hc (.inr (.inr (.inr (.inl i)))),
      fun i ↦ by
        simpa [nwStdCost, nwHourlyDualOfStd] using hc (.inr (.inr (.inr (.inr (.inl i))))),
      fun i j ↦ by
        simpa [nwStdCost, nwHourlyDualOfStd] using hc (.inr (.inr (.inr (.inr (.inr (i, j)))))),
      fun w ↦ by have h := hc (.inl (.inl w)); simp only [nwStdCost] at h
                 simp only [nwHourlyDualOfStd]; linarith,
      fun t ↦ by have h := hc (.inl (.inr (.inl t))); simp only [nwStdCost] at h
                 simp only [nwHourlyDualOfStd]; linarith,
      fun i ↦ by simpa [nwStdCost, nwHourlyDualOfStd] using hc (.inl (.inr (.inr (.inl i)))),
      fun i j ↦ by have h := hc (.inl (.inr (.inr (.inr (i, j))))); simp only [nwStdCost] at h
                   simp only [nwHourlyDualOfStd]; linarith⟩
  have hEq : nwHourlyDualObj net cf demand (nwHourlyDualOfStd y) = nwHourlyObj net x := by
    rw [nwStd_dualObj_eq, hyEq, hcz]
  exact ⟨nwHourlyDualOfStd y,
    isNwHourlyDualOptimal_of_complementary_slackness hx.1 hd_feas hEq.symm, hEq⟩

end NetworkDualityCore

end Papers.arxiv_2310_19369
