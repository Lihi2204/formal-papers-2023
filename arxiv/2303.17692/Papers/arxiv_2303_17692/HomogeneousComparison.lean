module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.Monotonicity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Homogeneous Concentration Monotonicity Comparison Theorems (Section 5.1)

Formalization of Proposition 1 and Corollary 1 from Section 5.1 (`arXiv:2303.17692`,
, `main.tex:427-454`):

1. **Proposition 1** (`prop1_monotone_pressure_and_density`): for an all-injection gas network
   with no edges entering slack nodes, positive mass matrix diagonal, constant nodal mass fractions
   (`cSq`), positive pressures and flows, refinement bound `ε ≤ 1`, and ordered initial states,
   slack pressures, and injections `q₁ ≤ q₂`, solutions of `IsIsolatedPressureODE` preserve
   componentwise ordering of total pressure and total density on `[0, T]`.
2. **Corollary 1** (`cor1_monotone_partial_densities`): under constant nonnegative mass fractions
   `η`, solutions of `IsPartialDensityODE` preserve componentwise ordering of partial densities
   $\bm{\rho}_1^{(m)}(t) \le \bm{\rho}_2^{(m)}(t)$ on `[0, T]`.

## Main declarations

- `prop1_monotone_pressure_and_density`
- `cor1_monotone_partial_densities`

## Source correspondence

- `main.tex` (,
  lines 427–454).

## Formalization Notes

- `main.tex` lines 428 and 461 state the injection ordering hypothesis as $\bm{q}_1(t) \ge
  \bm{q}_2(t)$ while Eq. `(24)` and the Jacobian calculation on line 448 have $+\bm{b}_j^2 \bm{q}_j$
  with $\partial \dot{\bm{p}}_j / \partial \bm{q}_i = (\bm{b}_j^2 / \bm{r}_j)\delta_{i,j} \ge 0$;
  `prop1_monotone_pressure_and_density` and `cor1_monotone_partial_densities` use the corrected
  ordering `q₁ ≤ q₂`, and `MonotonicityWitness.lean` proves `prop1_reverse_inj_counterexample`.
-/

@[expose] public section

open Set MeasureTheory PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix NNReal

namespace Papers.arxiv_2303_17692

section HomogeneousComparison

private lemma dite_tgt_nonSlack_eq {G : GasNetwork} {k : Fin G.edgeCount}
    {m : Fin G.nonSlackCount} (hm : G.tgt k = G.nonSlackNode m) (f : Fin G.nonSlackCount → ℝ) :
    (if h : ∃ m', G.tgt k = G.nonSlackNode m' then f h.choose else 0) = f m := by
  split_ifs with h
  · rw [G.nonSlackNode.injective (h.choose_spec.symm.trans hm)]
  · exact (h ⟨m, hm⟩).elim

private lemma sqrt_abs_sub_le {δ A B : ℝ} (hδ : 0 < δ) (hA : δ ^ 2 ≤ A) (hB : δ ^ 2 ≤ B) :
    |Real.sqrt A - Real.sqrt B| ≤ |A - B| / (2 * δ) := by
  have hsA : δ ≤ Real.sqrt A := Real.le_sqrt_of_sq_le hA
  have hsB : δ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hB
  have hsum_pos : 2 * δ ≤ Real.sqrt A + Real.sqrt B := by linarith
  have hmul : |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) = |A - B| := by
    have hnn : 0 ≤ Real.sqrt A + Real.sqrt B := by linarith
    calc |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B)
      _ = |Real.sqrt A - Real.sqrt B| * |Real.sqrt A + Real.sqrt B| := by rw [abs_of_nonneg hnn]
      _ = |(Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B)| := (abs_mul _ _).symm
      _ = |Real.sqrt A ^ 2 - Real.sqrt B ^ 2| := by ring_nf
      _ = |A - B| := by
          rw [Real.sq_sqrt (by nlinarith [sq_nonneg δ]),
            Real.sq_sqrt (by nlinarith [sq_nonneg δ])]
  rw [le_div_iff₀ (mul_pos two_pos hδ)]
  calc |Real.sqrt A - Real.sqrt B| * (2 * δ)
    _ ≤ |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) :=
        mul_le_mul_of_nonneg_left hsum_pos (abs_nonneg _)
    _ = |A - B| := hmul

private lemma linearDiff_sup_ge' {a c : ℝ} (ha : 0 ≤ a) (x₁ x₂ y₁ y₂ : ℝ) :
    min (a * x₁ - c * y₁) (a * x₂ - c * y₂) ≤ a * max x₁ x₂ - c * max y₁ y₂ := by
  rcases le_total y₁ y₂ with hle | hge
  · rw [max_eq_right hle]; exact (min_le_right _ _).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) _)
  · rw [max_eq_left hge]; exact (min_le_left _ _).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) _)

private lemma continuousOn_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ a ∈ s, ContinuousOn (f a) S) : ContinuousOn (fun t ↦ ∑ a ∈ s, f a t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfn : (fun t ↦ ∑ x ∈ insert a s, f x t) = fun t ↦ f a t + ∑ x ∈ s, f x t :=
      funext fun t ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_exists_min_pos {α : Type*} {T : ℝ} (hT : 0 < T)
    (s : Finset α) (hs : s.Nonempty) {f : α → ℝ → ℝ}
    (hf_cont : ∀ a ∈ s, ContinuousOn (f a) (Icc 0 T))
    (hf_pos : ∀ a ∈ s, ∀ t ∈ Icc 0 T, 0 < f a t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, ∀ t ∈ Icc 0 T, δ ≤ f a t := by
  classical
  have hex : ∀ a : α, ∃ δ_a : ℝ, a ∈ s → 0 < δ_a ∧ ∀ t ∈ Icc 0 T, δ_a ≤ f a t := fun a ↦ by
    by_cases ha : a ∈ s
    · obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩
        (hf_cont a ha)
      exact ⟨f a t₀, fun _ ↦ ⟨hf_pos a ha t₀ ht₀, fun t ht ↦ hmin ht⟩⟩
    · exact ⟨1, fun h ↦ (ha h).elim⟩
  choose δ hδ using hex
  let S := s.image δ
  have hS : S.Nonempty := hs.image δ
  have hmin_pos : 0 < S.min' hS := by
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    rw [← ha_eq]; exact (hδ a ha).1
  exact ⟨S.min' hS, hmin_pos, fun a ha t ht ↦
    (Finset.min'_le S (δ a) (Finset.mem_image_of_mem _ ha)).trans ((hδ a ha).2 t ht)⟩

private lemma continuousOn_exists_max_bound {α : Type*} {T : ℝ}
    (s : Finset α) {f : α → ℝ → ℝ} (hf_cont : ∀ a ∈ s, ContinuousOn (f a) (Icc 0 T)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a ∈ s, ∀ t ∈ Icc 0 T, |f a t| ≤ M := by
  classical
  have hex : ∀ a : α, ∃ M_a : ℝ, 0 ≤ M_a ∧ (a ∈ s → ∀ t ∈ Icc 0 T, |f a t| ≤ M_a) := fun a ↦ by
    by_cases ha : a ∈ s
    · obtain ⟨M_a, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont a ha)
      exact ⟨max M_a 0, le_max_right _ _, fun _ t ht ↦ (hMa t ht).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h ↦ (ha h).elim⟩
  choose M hM_nn hM_le using hex
  refine ⟨1 + ∑ a ∈ s, M a, by linarith [Finset.sum_nonneg (s := s) fun a _ ↦ hM_nn a],
    fun a ha t ht ↦ ?_⟩
  exact (hM_le a ha t ht).trans (by linarith [Finset.single_le_sum (fun b _ ↦ hM_nn b) ha])

/-- **Repaired Proposition 1** (, `main.tex:427-450`):
for an all-injection gas network with no incoming edges to slack nodes, positive nodal inflows
`MassMatrix > 0`, constant mass fraction (`cSq`), positive pressures and positive flow, refinement
bound `ε ≤ 1`, and ordered initial pressures, slack pressures, and **ordered injections `q₁ ≤ q₂`**,
solutions of `IsIsolatedPressureODE` satisfy `p₁ t ≤ p₂ t` and `ρ₁ t ≤ ρ₂ t` on `[0, T]`. -/
theorem prop1_monotone_pressure_and_density {G : GasNetwork} {T ε : ℝ}
    (hNoSlack : G.NoIncomingToSlack)
    (hIn : ∀ j : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode j)).Nonempty)
    (hW : G.withdrawCount = 0) (hε : ε ≤ 1)
    {ctrl : ℝ → NetworkControls G.edgeCount}
    (hctrl_cont : ∀ k, ContinuousOn (fun t ↦ (ctrl t).muUnder k) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ (ctrl t).muOver k) (Icc 0 T))
    {pSlack₁ pSlack₂ aSq : ℝ → Fin G.slackCount → ℝ} {bSq : ℝ → Fin G.injCount → ℝ}
    (hpS_cont : ∀ i, ContinuousOn (fun t ↦ pSlack₁ t i) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ pSlack₂ t i) (Icc 0 T))
    (ha_cont : ∀ i, ContinuousOn (fun t ↦ aSq t i) (Icc 0 T))
    (ha_nonneg : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ aSq t i)
    (hb_nonneg : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ bSq t i)
    {cSq : Fin G.nonSlackCount → ℝ} {q₁ q₂ : ℝ → Fin G.injCount → ℝ}
    {p₁ p₂ : ℝ → Fin G.nonSlackCount → ℝ}
    (hode₁ : IsIsolatedPressureODE G T ctrl pSlack₁ aSq bSq cSq
      (fun t ↦ netDemandVec G (q₁ t) (fun w ↦ (hW ▸ w).elim0)) p₁)
    (hode₂ : IsIsolatedPressureODE G T ctrl pSlack₂ aSq bSq cSq
      (fun t ↦ netDemandVec G (q₂ t) (fun w ↦ (hW ▸ w).elim0)) p₂)
    (hPos₁ : ∀ t ∈ Icc 0 T, (∀ i, 0 < pSlack₁ t i) ∧ (∀ j, 0 < p₁ t j))
    (hPos₂ : ∀ t ∈ Icc 0 T, (∀ i, 0 < pSlack₂ t i) ∧ (∀ j, 0 < p₂ t j))
    (hFlow₁ : ∀ t ∈ Icc 0 T, ∀ k,
      edgeOverPressure G (ctrl t) (p₁ t) k < edgeUnderPressure G (ctrl t) (pSlack₁ t) (p₁ t) k)
    (hFlow₂ : ∀ t ∈ Icc 0 T, ∀ k,
      edgeOverPressure G (ctrl t) (p₂ t) k < edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) k)
    (hRef : ∀ t ∈ Icc 0 T, ∀ k,
      IsEdgeRefined ε (edgeUnderPressure G (ctrl t) (pSlack₁ t) (p₁ t) k)
        (edgeOverPressure G (ctrl t) (p₁ t) k) ∧
      IsEdgeRefined ε (edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) k)
        (edgeOverPressure G (ctrl t) (p₂ t) k))
    (hinit : ∀ j, p₁ 0 j ≤ p₂ 0 j)
    (hpS_le : ∀ t ∈ Icc 0 T, ∀ i, pSlack₁ t i ≤ pSlack₂ t i)
    (hq_le : ∀ t ∈ Icc 0 T, ∀ i, q₁ t i ≤ q₂ t i) :
    (∀ t ∈ Icc 0 T, ∀ j, p₁ t j ≤ p₂ t j) ∧
      (∀ t ∈ Icc 0 T, ∀ j, p₁ t j / cSq j ≤ p₂ t j / cSq j) := by
  classical
  have hT : 0 < T := hode₁.1
  have hc : ∀ j, 0 < cSq j := hode₁.2.1
  by_cases hN : G.nonSlackCount = 0
  · refine ⟨fun _ _ j ↦ (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt hN)).elim,
      fun _ _ j ↦ (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt hN)).elim⟩
  have hj0_pos : 0 < G.nonSlackCount := Nat.pos_of_ne_zero hN
  let j0 : Fin G.nonSlackCount := ⟨0, hj0_pos⟩
  have hN_ne : (Finset.univ : Finset (Fin G.nonSlackCount)).Nonempty := ⟨j0, Finset.mem_univ j0⟩
  have hp₁_cont : ∀ j, ContinuousOn (fun t ↦ p₁ t j) (Icc 0 T) := fun j t ht ↦
    (isolatedPressureODE_hasDerivAt hode₁ hIn ht j).continuousAt.continuousWithinAt
  have hp₂_cont : ∀ j, ContinuousOn (fun t ↦ p₂ t j) (Icc 0 T) := fun j t ht ↦
    (isolatedPressureODE_hasDerivAt hode₂ hIn ht j).continuousAt.continuousWithinAt
  have hpEdge_cont : ∀ (pS : ℝ → Fin G.slackCount → ℝ) (p : ℝ → Fin G.nonSlackCount → ℝ),
      (∀ i, ContinuousOn (fun t ↦ pS t i) (Icc 0 T)) →
      (∀ j, ContinuousOn (fun t ↦ p t j) (Icc 0 T)) →
      ∀ k, ContinuousOn (fun t ↦ edgeUnderPressure G (ctrl t) (pS t) (p t) k -
        edgeOverPressure G (ctrl t) (p t) k) (Icc 0 T) := fun pS p hpS hp k ↦ by
    obtain ⟨j, hj⟩ := edge_tgt_nonSlack hNoSlack k
    have hO : ContinuousOn (fun t ↦ edgeOverPressure G (ctrl t) (p t) k) (Icc 0 T) := by
      have hfn : (fun t ↦ edgeOverPressure G (ctrl t) (p t) k) =
          fun t ↦ (ctrl t).muOver k * p t j :=
        funext fun t ↦ edgeOverPressure_apply_nonSlack G (ctrl t) (p t) hj
      rw [hfn]; exact (hctrl_cont k).2.fun_mul (hp j)
    have hU : ContinuousOn (fun t ↦ edgeUnderPressure G (ctrl t) (pS t) (p t) k) (Icc 0 T) := by
      rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hfn : (fun t ↦ edgeUnderPressure G (ctrl t) (pS t) (p t) k) =
            fun t ↦ (ctrl t).muUnder k * pS t i :=
          funext fun t ↦ edgeUnderPressure_apply_slack G (ctrl t) (pS t) (p t) hi.symm
        rw [hfn]; exact (hctrl_cont k).1.fun_mul (hpS i)
      · have hfn : (fun t ↦ edgeUnderPressure G (ctrl t) (pS t) (p t) k) =
            fun t ↦ (ctrl t).muUnder k * p t i :=
          funext fun t ↦ edgeUnderPressure_apply_nonSlack G (ctrl t) (pS t) (p t) hi.symm
        rw [hfn]; exact (hctrl_cont k).1.fun_mul (hp i)
    exact hU.fun_sub hO
  obtain ⟨δ_p, hδp_pos, hδp_le_s⟩ := continuousOn_exists_min_pos hT Finset.univ hN_ne
    (fun j _ ↦ hp₂_cont j) fun j _ t ht ↦ (hPos₂ t ht).2 j
  have hδp_le : ∀ j, ∀ t ∈ Icc 0 T, δ_p ≤ p₂ t j := fun j ↦ hδp_le_s j (Finset.mem_univ j)
  obtain ⟨M_ctrl, hMc_ge, hMc_le_s⟩ := continuousOn_exists_max_bound Finset.univ
    (f := fun k t ↦ (ctrl t).muOver k) fun k _ ↦ (hctrl_cont k).2
  have hMc_le : ∀ k, ∀ t ∈ Icc 0 T, |(ctrl t).muOver k| ≤ M_ctrl :=
    fun k ↦ hMc_le_s k (Finset.mem_univ k)
  obtain ⟨M_u, hMu_ge, hMu_le_s⟩ := continuousOn_exists_max_bound Finset.univ
    (f := fun k t ↦ (ctrl t).muUnder k) fun k _ ↦ (hctrl_cont k).1
  have hMu_le : ∀ k, ∀ t ∈ Icc 0 T, |(ctrl t).muUnder k| ≤ M_u :=
    fun k ↦ hMu_le_s k (Finset.mem_univ k)
  let pPairFn : Bool × Fin G.nonSlackCount → ℝ → ℝ := fun b t ↦
    if b.1 then p₁ t b.2 else p₂ t b.2
  obtain ⟨M_p, hMp_ge, hMp_le_s⟩ := continuousOn_exists_max_bound Finset.univ
    (f := pPairFn) fun b _ ↦ by
      by_cases hb1 : b.1
      · have hfn : pPairFn b = fun t ↦ p₁ t b.2 := funext fun t ↦ by simp [pPairFn, hb1]
        rw [hfn]; exact hp₁_cont b.2
      · have hfn : pPairFn b = fun t ↦ p₂ t b.2 := funext fun t ↦ by simp [pPairFn, hb1]
        rw [hfn]; exact hp₂_cont b.2
  have hMp_le : ∀ b, ∀ t ∈ Icc 0 T, |pPairFn b t| ≤ M_p :=
    fun b ↦ hMp_le_s b (Finset.mem_univ b)
  obtain ⟨M_s, hMs_ge, hMs_le_s⟩ := continuousOn_exists_max_bound Finset.univ
    fun i _ ↦ (hpS_cont i).2
  have hMs_le : ∀ i, ∀ t ∈ Icc 0 T, |pSlack₂ t i| ≤ M_s :=
    fun i ↦ hMs_le_s i (Finset.mem_univ i)
  obtain ⟨M_a, hMa_ge, hMa_le_s⟩ := continuousOn_exists_max_bound Finset.univ
    fun i _ ↦ ha_cont i
  have hMa_le : ∀ i, ∀ t ∈ Icc 0 T, |aSq t i| ≤ M_a :=
    fun i ↦ hMa_le_s i (Finset.mem_univ i)
  let edgeGapFn : Bool × Fin G.edgeCount → ℝ → ℝ := fun b t ↦
    if b.1 then
      edgeUnderPressure G (ctrl t) (pSlack₁ t) (p₁ t) b.2 -
        edgeOverPressure G (ctrl t) (p₁ t) b.2
    else
      edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) b.2 -
        edgeOverPressure G (ctrl t) (p₂ t) b.2
  have hM_edge : ∃ δ_f : ℝ, 0 < δ_f ∧ ∀ k : Fin G.edgeCount, ∀ t ∈ Icc 0 T,
      δ_f ≤ edgeUnderPressure G (ctrl t) (pSlack₁ t) (p₁ t) k -
          edgeOverPressure G (ctrl t) (p₁ t) k ∧
        δ_f ≤ edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) k -
          edgeOverPressure G (ctrl t) (p₂ t) k := by
    by_cases hE : (Finset.univ : Finset (Fin G.edgeCount)).Nonempty
    · obtain ⟨k0, _⟩ := hE
      have hBE : (Finset.univ : Finset (Bool × Fin G.edgeCount)).Nonempty :=
        ⟨(true, k0), Finset.mem_univ _⟩
      obtain ⟨δf, hδf_pos, hδf_le⟩ := continuousOn_exists_min_pos hT Finset.univ hBE
        (f := edgeGapFn)
        (fun b _ ↦ by
          by_cases hb1 : b.1
          · have hfn : edgeGapFn b = fun t ↦
                edgeUnderPressure G (ctrl t) (pSlack₁ t) (p₁ t) b.2 -
                  edgeOverPressure G (ctrl t) (p₁ t) b.2 :=
              funext fun t ↦ by simp [edgeGapFn, hb1]
            rw [hfn]; exact hpEdge_cont pSlack₁ p₁ (fun i ↦ (hpS_cont i).1) hp₁_cont b.2
          · have hfn : edgeGapFn b = fun t ↦
                edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) b.2 -
                  edgeOverPressure G (ctrl t) (p₂ t) b.2 :=
              funext fun t ↦ by simp [edgeGapFn, hb1]
            rw [hfn]; exact hpEdge_cont pSlack₂ p₂ (fun i ↦ (hpS_cont i).2) hp₂_cont b.2)
        (fun b _ t ht ↦ by
          dsimp only [edgeGapFn]
          split_ifs
          · exact sub_pos.mpr (hFlow₁ t ht b.2)
          · exact sub_pos.mpr (hFlow₂ t ht b.2))
      exact ⟨δf, hδf_pos, fun k t ht ↦
        ⟨hδf_le (true, k) (Finset.mem_univ _) t ht,
         hδf_le (false, k) (Finset.mem_univ _) t ht⟩⟩
    · refine ⟨1, zero_lt_one, fun k ↦ (hE ⟨k, Finset.mem_univ k⟩).elim⟩
  obtain ⟨δ_f, hδf_pos, hδf_le⟩ := hM_edge
  obtain ⟨r_min, hrmin_pos, hrmin_le_s⟩ := continuousOn_exists_min_pos hT Finset.univ hN_ne
    (fun j _ ↦ by
      have hr : (fun t ↦ massMatrix G (ctrl t) j j) = fun t ↦
          ∑ k ∈ G.inEdges (G.nonSlackNode j),
            (G.pipe k).crossSectionArea * (G.pipe k).length * (ctrl t).muOver k :=
        funext fun t ↦ massMatrix_diag_eq G (ctrl t) j
      rw [hr]
      exact continuousOn_sum_real _ _ _ fun k _ ↦
        (continuousOn_const.mul continuousOn_const).fun_mul (hctrl_cont k).2)
    fun j _ t _ ↦ massMatrix_diag_pos G (ctrl t) (hIn j)
  have hrmin_le : ∀ j, ∀ t ∈ Icc 0 T, r_min ≤ massMatrix G (ctrl t) j j :=
    fun j ↦ hrmin_le_s j (Finset.mem_univ j)
  let c_min : ℝ := Finset.univ.inf' hN_ne cSq
  have hcmin_pos : 0 < c_min := (Finset.lt_inf'_iff hN_ne).mpr fun j _ ↦ hc j
  let c_max : ℝ := Finset.univ.sup' hN_ne cSq
  have hcmax_ge : ∀ m, cSq m ≤ c_max := fun m ↦ Finset.le_sup' cSq (Finset.mem_univ m)
  let M_σc : ℝ := M_a + c_max
  have hMσc_pos : 0 < M_σc := by
    have hs : 0 < c_max := (hc j0).trans_le (hcmax_ge j0)
    linarith [hMa_ge]
  let δ_sq : ℝ := Real.sqrt (δ_p * δ_f)
  have hδsq_pos : 0 < δ_sq := Real.sqrt_pos.mpr (mul_pos hδp_pos hδf_pos)
  let K_poly : ℝ := M_ctrl * (M_u * max M_p M_s + 2 * M_ctrl * M_p) + M_ctrl * M_p * M_u
  have hKpoly_nn : 0 ≤ K_poly := by positivity
  let K_edge : Fin G.edgeCount → ℝ := fun k ↦
    M_σc * ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt c_min) *
      (K_poly / (2 * δ_sq))
  let K_lip : ℝ := (∑ k : Fin G.edgeCount, K_edge k) / r_min
  let L : ℝ := Real.sqrt (G.nonSlackCount : ℝ) * K_lip
  let E_x := EuclideanSpace ℝ (Fin G.nonSlackCount)
  let X₁ : ℝ → E_x := fun t ↦ WithLp.toLp 2 (p₁ t)
  let X₂ : ℝ → E_x := fun t ↦ WithLp.toLp 2 (p₂ t)
  let v₁ : ℝ → E_x := fun t ↦ WithLp.toLp 2 (fun j ↦
    isolatedPressureRhs G (ctrl t) (pSlack₁ t) (aSq t) (bSq t) cSq
      (netDemandVec G (q₁ t) (fun w ↦ (hW ▸ w).elim0)) (p₁ t) j)
  let v₂ : ℝ → E_x := fun t ↦ WithLp.toLp 2 (fun j ↦
    isolatedPressureRhs G (ctrl t) (pSlack₂ t) (aSq t) (bSq t) cSq
      (netDemandVec G (q₂ t) (fun w ↦ (hW ▸ w).elim0)) (p₂ t) j)
  have hX₁_c : ContinuousOn X₁ (Icc 0 T) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin G.nonSlackCount ↦ ℝ)).continuousOn.comp
      (continuousOn_pi.mpr hp₁_cont) (mapsTo_univ _ _)
  have hX₂_c : ContinuousOn X₂ (Icc 0 T) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin G.nonSlackCount ↦ ℝ)).continuousOn.comp
      (continuousOn_pi.mpr hp₂_cont) (mapsTo_univ _ _)
  have hX₁_d : ∀ t ∈ Ioo 0 T, HasDerivAt X₁ (v₁ t) t := fun t ht ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin G.nonSlackCount ↦ ℝ)).symm.hasFDerivAt
      |>.comp_hasDerivAt t (by
        rw [hasDerivAt_pi]; intro j
        exact isolatedPressureODE_hasDerivAt hode₁ hIn (Ioo_subset_Icc_self ht) j)
  have hX₂_d : ∀ t ∈ Ioo 0 T, HasDerivAt X₂ (v₂ t) t := fun t ht ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin G.nonSlackCount ↦ ℝ)).symm.hasFDerivAt
      |>.comp_hasDerivAt t (by
        rw [hasDerivAt_pi]; intro j
        exact isolatedPressureODE_hasDerivAt hode₂ hIn (Ioo_subset_Icc_self ht) j)
  have hle_eucl : ∀ t ∈ Icc 0 T, X₁ t ≤ X₂ t :=
    ODE.le_on_Icc_of_posPart_ineq L hX₁_c hX₂_c hX₁_d hX₂_d (fun t ht_o ↦ ?_)
      (fun j ↦ hinit j)
  · refine ⟨fun t ht j ↦ hle_eucl t ht j,
      fun t ht j ↦ div_le_div_of_nonneg_right (hle_eucl t ht j) (hc j).le⟩
  · have ht := Ioo_subset_Icc_self ht_o
    let z : Fin G.nonSlackCount → ℝ := fun m ↦ max (p₁ t m) (p₂ t m)
    have hz_pos : ∀ m, 0 < z m := fun m ↦ lt_max_iff.mpr (Or.inl ((hPos₁ t ht).2 m))
    have hz_fl_δ : ∀ k, δ_f ≤ edgeUnderPressure G (ctrl t) (pSlack₂ t) z k -
        edgeOverPressure G (ctrl t) z k := fun k ↦ by
      obtain ⟨m, hm⟩ := edge_tgt_nonSlack hNoSlack k
      rw [edgeOverPressure_apply_nonSlack G (ctrl t) z hm]
      rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨i, hi⟩
      · rw [edgeUnderPressure_apply_slack G (ctrl t) (pSlack₂ t) z hs.symm]
        have h1 := (hδf_le k t ht).1
        rw [edgeOverPressure_apply_nonSlack G (ctrl t) (p₁ t) hm,
          edgeUnderPressure_apply_slack G (ctrl t) (pSlack₁ t) (p₁ t) hs.symm] at h1
        have h2 := (hδf_le k t ht).2
        rw [edgeOverPressure_apply_nonSlack G (ctrl t) (p₂ t) hm,
          edgeUnderPressure_apply_slack G (ctrl t) (pSlack₂ t) (p₂ t) hs.symm] at h2
        have h1' : δ_f ≤ (ctrl t).muUnder k * pSlack₂ t s - (ctrl t).muOver k * p₁ t m :=
          h1.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (hpS_le t ht s)
            (by linarith [(ctrl t).one_le_muUnder k])) _)
        rcases le_total (p₁ t m) (p₂ t m) with h | h
        · rw [show z m = p₂ t m from max_eq_right h]; exact h2
        · rw [show z m = p₁ t m from max_eq_left h]; exact h1'
      · rw [edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₂ t) z hi.symm]
        have h1 := (hδf_le k t ht).1
        rw [edgeOverPressure_apply_nonSlack G (ctrl t) (p₁ t) hm,
          edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₁ t) (p₁ t) hi.symm] at h1
        have h2 := (hδf_le k t ht).2
        rw [edgeOverPressure_apply_nonSlack G (ctrl t) (p₂ t) hm,
          edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₂ t) (p₂ t) hi.symm] at h2
        exact (le_min h1 h2).trans (linearDiff_sup_ge'
          (by linarith [(ctrl t).one_le_muUnder k]) (p₁ t i) (p₂ t i) (p₁ t m) (p₂ t m))
    have hz_fl : ∀ k, edgeOverPressure G (ctrl t) z k <
        edgeUnderPressure G (ctrl t) (pSlack₂ t) z k := fun k ↦
      sub_pos.mp (hδf_pos.trans_le (hz_fl_δ k))
    have hstep1 : ∀ j, p₁ t j > p₂ t j →
        v₁ t j ≤ isolatedPressureRhs G (ctrl t) (pSlack₂ t) (aSq t) (bSq t) cSq
          (netDemandVec G (q₂ t) (fun w ↦ (hW ▸ w).elim0)) z j := fun j hj_gt ↦ by
      change isolatedPressureRhs G (ctrl t) (pSlack₁ t) (aSq t) (bSq t) cSq _ (p₁ t) j ≤ _
      rw [isolatedPressureRhs_posFlow_eq hNoSlack hW (ctrl t) (pSlack₁ t) (aSq t) (bSq t) cSq
          (q₁ t) (p₁ t) hc (hPos₁ t ht).2 (hFlow₁ t ht) j,
        isolatedPressureRhs_posFlow_eq hNoSlack hW (ctrl t) (pSlack₂ t) (aSq t) (bSq t) cSq
          (q₂ t) z hc hz_pos hz_fl j]
      refine div_le_div_of_nonneg_right (add_le_add (sub_le_sub ?_ ?_) ?_)
        (massMatrix_diag_pos G (ctrl t) (hIn j)).le
      · refine Finset.sum_le_sum fun k _ ↦ ?_
        have hzj : z j = p₁ t j := max_eq_left hj_gt.le
        have hcoe : 0 ≤ (absMat (signedSlackNeg G) *ᵥ aSq t +
            absMat (signedNonSlackNeg G) *ᵥ cSq) k *
            (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j) := by
          refine div_nonneg (mul_nonneg (mul_nonneg ?_ (G.pipe k).crossSectionArea_pos.le)
            (G.pipe k).hydraulicFactor_pos.le) (Real.sqrt_nonneg _)
          rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨i, hi⟩
          · rw [inletVec_apply_slack G _ _ hs.symm]; exact ha_nonneg t ht s
          · rw [inletVec_apply_nonSlack G _ _ hi.symm]; exact (hc i).le
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hcoe
        rw [hzj]
        refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
          (mul_nonneg (by linarith [(ctrl t).one_le_muOver k]) ((hPos₁ t ht).2 j).le)
        rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨i, hi⟩
        · rw [edgeUnderPressure_apply_slack G (ctrl t) (pSlack₁ t) (p₁ t) hs.symm,
            edgeUnderPressure_apply_slack G (ctrl t) (pSlack₂ t) z hs.symm]
          exact mul_le_mul_of_nonneg_left (hpS_le t ht s)
            (by linarith [(ctrl t).one_le_muUnder k])
        · rw [edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₁ t) (p₁ t) hi.symm,
            edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₂ t) z hi.symm]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _)
            (by linarith [(ctrl t).one_le_muUnder k])
      · refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨i, hi⟩ := edge_tgt_nonSlack hNoSlack k
        rw [dite_tgt_nonSlack_eq hi (fun m ↦
            (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
              Real.sqrt (cSq m)) *
              Real.sqrt ((ctrl t).muOver k * z m *
                ((ctrl t).muUnder k * z j - (ctrl t).muOver k * z m))),
          dite_tgt_nonSlack_eq hi (fun m ↦
            (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
              Real.sqrt (cSq m)) *
              Real.sqrt ((ctrl t).muOver k * p₁ t m *
                ((ctrl t).muUnder k * p₁ t j - (ctrl t).muOver k * p₁ t m)))]
        have hK_nn : 0 ≤ cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
            Real.sqrt (cSq i) :=
          div_nonneg (mul_nonneg (mul_nonneg (hc j).le (G.pipe k).crossSectionArea_pos.le)
            (G.pipe k).hydraulicFactor_pos.le) (Real.sqrt_nonneg _)
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK_nn
        have hzj : z j = p₁ t j := max_eq_left hj_gt.le
        rw [hzj]
        rcases le_or_gt (p₂ t i) (p₁ t i) with hle | hgt
        · rw [show z i = p₁ t i from max_eq_left hle]
        · rw [show z i = p₂ t i from max_eq_right hgt.le]
          have hμu : 0 < (ctrl t).muUnder k := by linarith [(ctrl t).one_le_muUnder k]
          have hμo : 0 < (ctrl t).muOver k := by linarith [(ctrl t).one_le_muOver k]
          have hRef1 := (hRef t ht k).1
          rw [edgeOverPressure_apply_nonSlack G (ctrl t) (p₁ t) hi,
            edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₁ t) (p₁ t) (G.mem_outEdges.mp hk)]
            at hRef1
          have hfl1 := hFlow₁ t ht k
          rw [edgeOverPressure_apply_nonSlack G (ctrl t) (p₁ t) hi,
            edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₁ t) (p₁ t) (G.mem_outEdges.mp hk)]
            at hfl1
          have htwo := isPressureRefined_two_mul_sub_pos
            ⟨mul_pos hμu ((hPos₁ t ht).2 j), mul_pos hμo ((hPos₁ t ht).2 i), hRef1⟩ hfl1 hε
          have hdiff := mul_lt_mul_of_pos_left hgt hμo
          have hprod : 0 ≤ ((ctrl t).muOver k * p₂ t i - (ctrl t).muOver k * p₁ t i) *
              ((2 * ((ctrl t).muOver k * p₁ t i) - (ctrl t).muUnder k * p₁ t j) +
                ((ctrl t).muOver k * p₂ t i - (ctrl t).muOver k * p₁ t i)) :=
            mul_nonneg (sub_pos.mpr hdiff).le (add_nonneg htwo.le (sub_pos.mpr hdiff).le)
          linarith
      · exact mul_le_mul_of_nonneg_left (hq_le t ht _) (hb_nonneg t ht _)
    set u : Fin G.nonSlackCount → ℝ := fun m ↦ max (p₁ t m - p₂ t m) 0
    have hu_eq : ∀ m, z m - p₂ t m = u m := fun m ↦ by
      dsimp only [z, u]
      rcases le_total (p₁ t m) (p₂ t m) with h | h
      · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
      · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    set dz : ℝ := Finset.univ.sup' hN_ne u
    have hdz_nn : 0 ≤ dz :=
      (le_max_right _ _).trans (Finset.le_sup' u (Finset.mem_univ j0))
    have hdz : ∀ m, |z m - p₂ t m| ≤ dz := fun m ↦ by
      rw [hu_eq m, abs_of_nonneg (le_max_right _ _)]
      exact Finset.le_sup' u (Finset.mem_univ m)
    have hz_bound : ∀ m, δ_p ≤ z m ∧ |z m| ≤ M_p ∧ δ_p ≤ p₂ t m ∧ |p₂ t m| ≤ M_p := fun m ↦ by
      have hp2 := hδp_le m t ht
      have hp1M := hMp_le (true, m) t ht
      have hp2M := hMp_le (false, m) t ht
      dsimp only [pPairFn] at hp1M hp2M
      simp only [ite_true, Bool.false_eq_true, ite_false] at hp1M hp2M
      refine ⟨hp2.trans (le_max_right _ _), abs_le.mpr ⟨?_, ?_⟩, hp2, abs_le.mpr ?_⟩
      · linarith [hp2, hp2.trans (le_max_right (p₁ t m) (p₂ t m))]
      · exact max_le (abs_le.mp hp1M).2 (abs_le.mp hp2M).2
      · exact abs_le.mp hp2M
    have hsqrt_edge_diff : ∀ k : Fin G.edgeCount, ∀ m : Fin G.nonSlackCount,
        G.tgt k = G.nonSlackNode m →
        |Real.sqrt ((ctrl t).muOver k * z m *
            (edgeUnderPressure G (ctrl t) (pSlack₂ t) z k - (ctrl t).muOver k * z m)) -
          Real.sqrt ((ctrl t).muOver k * p₂ t m *
            (edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) k - (ctrl t).muOver k * p₂ t m))| ≤
          (K_poly / (2 * δ_sq)) * dz := fun k m hm ↦ by
      have hμo1 : 1 ≤ (ctrl t).muOver k := (ctrl t).one_le_muOver k
      have hμoM : (ctrl t).muOver k ≤ M_ctrl := (abs_le.mp (hMc_le k t ht)).2
      have hμuM : (ctrl t).muUnder k ≤ M_u := (abs_le.mp (hMu_le k t ht)).2
      have hμu_nn : 0 ≤ (ctrl t).muUnder k := by linarith [(ctrl t).one_le_muUnder k]
      have hAz_ge : δ_sq ^ 2 ≤ (ctrl t).muOver k * z m *
          (edgeUnderPressure G (ctrl t) (pSlack₂ t) z k - (ctrl t).muOver k * z m) := by
        rw [show δ_sq ^ 2 = δ_p * δ_f from Real.sq_sqrt (mul_pos hδp_pos hδf_pos).le]
        have hfl := hz_fl_δ k
        rw [edgeOverPressure_apply_nonSlack G (ctrl t) z hm] at hfl
        have hzm := mul_le_mul hμo1 (hz_bound m).1 hδp_pos.le (by linarith)
        rw [one_mul] at hzm
        exact mul_le_mul hzm hfl hδf_pos.le (by linarith)
      have hAp_ge : δ_sq ^ 2 ≤ (ctrl t).muOver k * p₂ t m *
          (edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) k - (ctrl t).muOver k * p₂ t m) := by
        rw [show δ_sq ^ 2 = δ_p * δ_f from Real.sq_sqrt (mul_pos hδp_pos hδf_pos).le]
        have hfl := (hδf_le k t ht).2
        rw [edgeOverPressure_apply_nonSlack G (ctrl t) (p₂ t) hm] at hfl
        have hpm := mul_le_mul hμo1 (hz_bound m).2.2.1 hδp_pos.le (by linarith)
        rw [one_mul] at hpm
        exact mul_le_mul hpm hfl hδf_pos.le (by linarith)
      refine (sqrt_abs_sub_le hδsq_pos hAz_ge hAp_ge).trans
        ((div_le_div_of_nonneg_right ?_ (mul_pos two_pos hδsq_pos).le).trans_eq
          (mul_div_right_comm K_poly dz (2 * δ_sq)))
      set u₁ := edgeUnderPressure G (ctrl t) (pSlack₂ t) z k
      set u₂ := edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) k
      set v₁' := (ctrl t).muOver k * z m
      set v₂' := (ctrl t).muOver k * p₂ t m
      have hid :
          v₁' * (u₁ - v₁') - v₂' * (u₂ - v₂') =
            (v₁' - v₂') * (u₁ - v₁' - v₂') + v₂' * (u₁ - u₂) := by
        ring
      have hv12 : |v₁' - v₂'| ≤ M_ctrl * dz := by
        rw [show v₁' - v₂' = (ctrl t).muOver k * (z m - p₂ t m) by dsimp [v₁', v₂']; ring,
          abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul hμoM (hdz m) (abs_nonneg _) (by linarith [hMc_ge])
      have hv2M : |v₂'| ≤ M_ctrl * M_p := by
        rw [show |v₂'| = (ctrl t).muOver k * |p₂ t m| by
          dsimp [v₂']; rw [abs_mul, abs_of_pos (by linarith)]]
        exact mul_le_mul hμoM (hz_bound m).2.2.2 (abs_nonneg _) (by linarith [hMc_ge])
      have hv1M : |v₁'| ≤ M_ctrl * M_p := by
        rw [show |v₁'| = (ctrl t).muOver k * |z m| by
          dsimp [v₁']; rw [abs_mul, abs_of_pos (by linarith)]]
        exact mul_le_mul hμoM (hz_bound m).2.1 (abs_nonneg _) (by linarith [hMc_ge])
      have hu1M : |u₁| ≤ M_u * max M_p M_s := by
        rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨i, hi⟩
        · rw [show u₁ = (ctrl t).muUnder k * pSlack₂ t s from
              edgeUnderPressure_apply_slack G (ctrl t) (pSlack₂ t) z hs.symm,
            abs_mul, abs_of_nonneg hμu_nn]
          exact mul_le_mul hμuM ((hMs_le s t ht).trans (le_max_right _ _)) (abs_nonneg _)
            (by linarith [hMu_ge])
        · rw [show u₁ = (ctrl t).muUnder k * z i from
              edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₂ t) z hi.symm,
            abs_mul, abs_of_nonneg hμu_nn]
          exact mul_le_mul hμuM ((hz_bound i).2.1.trans (le_max_left _ _)) (abs_nonneg _)
            (by linarith [hMu_ge])
      have hu12 : |u₁ - u₂| ≤ M_u * dz := by
        rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨i, hi⟩
        · have hu1 : u₁ = (ctrl t).muUnder k * pSlack₂ t s :=
            edgeUnderPressure_apply_slack G (ctrl t) (pSlack₂ t) z hs.symm
          have hu2 : u₂ = (ctrl t).muUnder k * pSlack₂ t s :=
            edgeUnderPressure_apply_slack G (ctrl t) (pSlack₂ t) (p₂ t) hs.symm
          rw [hu1, hu2, sub_self, abs_zero]
          exact mul_nonneg (by linarith [hMu_ge]) hdz_nn
        · have hu1 : u₁ = (ctrl t).muUnder k * z i :=
            edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₂ t) z hi.symm
          have hu2 : u₂ = (ctrl t).muUnder k * p₂ t i :=
            edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₂ t) (p₂ t) hi.symm
          rw [hu1, hu2, ← mul_sub, abs_mul, abs_of_nonneg hμu_nn]
          exact mul_le_mul hμuM (hdz i) (abs_nonneg _) (by linarith [hMu_ge])
      have hu1v : |u₁ - v₁' - v₂'| ≤ M_u * max M_p M_s + 2 * M_ctrl * M_p := by
        have h1 : |u₁ - v₁' - v₂'| ≤ |u₁| + |v₁'| + |v₂'| := by
          calc |u₁ - v₁' - v₂'|
            _ = |u₁ + (-v₁') + (-v₂')| := by ring_nf
            _ ≤ |u₁ + (-v₁')| + |-v₂'| := abs_add_le _ _
            _ ≤ (|u₁| + |-v₁'|) + |-v₂'| := by gcongr; exact abs_add_le _ _
            _ = |u₁| + |v₁'| + |v₂'| := by rw [abs_neg, abs_neg]
        linarith [hu1M, hv1M, hv2M]
      rw [hid]
      calc |((v₁' - v₂') * (u₁ - v₁' - v₂') + v₂' * (u₁ - u₂))|
        _ ≤ |v₁' - v₂'| * |u₁ - v₁' - v₂'| + |v₂'| * |u₁ - u₂| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (M_ctrl * dz) * (M_u * max M_p M_s + 2 * M_ctrl * M_p) +
              (M_ctrl * M_p) * (M_u * dz) :=
            add_le_add
              (mul_le_mul hv12 hu1v (abs_nonneg _) (mul_nonneg (by linarith [hMc_ge]) hdz_nn))
              (mul_le_mul hv2M hu12 (abs_nonneg _)
                (mul_nonneg (by linarith [hMc_ge]) (by linarith [hMp_ge])))
        _ = K_poly * dz := by dsimp only [K_poly]; ring
    have hstep2 : ∀ j,
        |isolatedPressureRhs G (ctrl t) (pSlack₂ t) (aSq t) (bSq t) cSq
            (netDemandVec G (q₂ t) (fun w ↦ (hW ▸ w).elim0)) z j - v₂ t j| ≤
          K_lip * dz := fun j ↦ by
      change |isolatedPressureRhs G (ctrl t) (pSlack₂ t) (aSq t) (bSq t) cSq _ z j -
        isolatedPressureRhs G (ctrl t) (pSlack₂ t) (aSq t) (bSq t) cSq _ (p₂ t) j| ≤ _
      rw [isolatedPressureRhs_posFlow_eq hNoSlack hW (ctrl t) (pSlack₂ t) (aSq t) (bSq t) cSq
          (q₂ t) z hc hz_pos hz_fl j,
        isolatedPressureRhs_posFlow_eq hNoSlack hW (ctrl t) (pSlack₂ t) (aSq t) (bSq t) cSq
          (q₂ t) (p₂ t) hc (hPos₂ t ht).2 (hFlow₂ t ht) j]
      have hr_pos := massMatrix_diag_pos G (ctrl t) (hIn j)
      have hr_ge : r_min ≤ massMatrix G (ctrl t) j j := hrmin_le j t ht
      rw [← sub_div, abs_div, abs_of_pos hr_pos]
      set inZ := ∑ k ∈ G.inEdges (G.nonSlackNode j),
        ((absMat (signedSlackNeg G) *ᵥ aSq t + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
          (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        Real.sqrt ((ctrl t).muOver k * z j *
          (edgeUnderPressure G (ctrl t) (pSlack₂ t) z k - (ctrl t).muOver k * z j))
      set inP := ∑ k ∈ G.inEdges (G.nonSlackNode j),
        ((absMat (signedSlackNeg G) *ᵥ aSq t + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
          (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        Real.sqrt ((ctrl t).muOver k * p₂ t j *
          (edgeUnderPressure G (ctrl t) (pSlack₂ t) (p₂ t) k - (ctrl t).muOver k * p₂ t j))
      set outZ := ∑ k ∈ G.outEdges (G.nonSlackNode j),
        (if h : ∃ i, G.tgt k = G.nonSlackNode i then
          let i := h.choose
          (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq i)) *
            Real.sqrt ((ctrl t).muOver k * z i *
              ((ctrl t).muUnder k * z j - (ctrl t).muOver k * z i))
        else 0)
      set outP := ∑ k ∈ G.outEdges (G.nonSlackNode j),
        (if h : ∃ i, G.tgt k = G.nonSlackNode i then
          let i := h.choose
          (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq i)) *
            Real.sqrt ((ctrl t).muOver k * p₂ t i *
              ((ctrl t).muUnder k * p₂ t j - (ctrl t).muOver k * p₂ t i))
        else 0)
      set i_q : Fin G.injCount :=
        ⟨j.val, by have hj : j.val < G.injCount + G.withdrawCount := j.isLt; omega⟩
      set bTerm := bSq t i_q * q₂ t i_q
      rw [show (inZ - outZ + bTerm) - (inP - outP + bTerm) = (inZ - inP) - (outZ - outP) by ring]
      have htri : |(inZ - inP) - (outZ - outP)| ≤
          ∑ k ∈ G.inEdges (G.nonSlackNode j), K_edge k * dz +
            ∑ k ∈ G.outEdges (G.nonSlackNode j), K_edge k * dz := by
        have hsub_tri : |(inZ - inP) - (outZ - outP)| ≤ |inZ - inP| + |outZ - outP| := by
          rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
        refine hsub_tri.trans (add_le_add ?_ ?_)
        · dsimp only [inZ, inP]; rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [← mul_sub, abs_mul]
          have hcoe : |(absMat (signedSlackNeg G) *ᵥ aSq t +
              absMat (signedNonSlackNeg G) *ᵥ cSq) k *
              (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)| ≤
              M_σc * ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
                Real.sqrt c_min) := by
            have hσ_le : |(absMat (signedSlackNeg G) *ᵥ aSq t +
                absMat (signedNonSlackNeg G) *ᵥ cSq) k| ≤ M_σc := by
              rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨i, hi⟩
              · rw [inletVec_apply_slack G _ _ hs.symm]
                exact (hMa_le s t ht).trans (by linarith [(hc j0).trans_le (hcmax_ge j0)])
              · rw [inletVec_apply_nonSlack G _ _ hi.symm, abs_of_pos (hc i)]
                exact (hcmax_ge i).trans (by linarith [hMa_ge])
            have hsqrt_le : 1 / Real.sqrt (cSq j) ≤ 1 / Real.sqrt c_min :=
              div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hcmin_pos)
                (Real.sqrt_le_sqrt (Finset.inf'_le cSq (Finset.mem_univ j)))
            calc |(absMat (signedSlackNeg G) *ᵥ aSq t +
                  absMat (signedNonSlackNeg G) *ᵥ cSq) k *
                  (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)|
              _ = |(absMat (signedSlackNeg G) *ᵥ aSq t +
                    absMat (signedNonSlackNeg G) *ᵥ cSq) k| *
                  ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
                    (1 / Real.sqrt (cSq j))) := by
                  rw [abs_div, abs_mul, abs_mul, abs_of_pos (G.pipe k).crossSectionArea_pos,
                    abs_of_pos (G.pipe k).hydraulicFactor_pos,
                    abs_of_pos (Real.sqrt_pos.mpr (hc j))]
                  ring
              _ ≤ M_σc * ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
                    (1 / Real.sqrt c_min)) := by
                  have hA : 0 ≤ (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor :=
                    mul_nonneg (G.pipe k).crossSectionArea_pos.le (G.pipe k).hydraulicFactor_pos.le
                  exact mul_le_mul hσ_le (mul_le_mul_of_nonneg_left hsqrt_le hA)
                    (by positivity) hMσc_pos.le
              _ = M_σc * ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
                    Real.sqrt c_min) := by ring
          have hsq := hsqrt_edge_diff k j (G.mem_inEdges.mp hk)
          have h_edge_nn : 0 ≤ M_σc * ((G.pipe k).crossSectionArea *
              (G.pipe k).hydraulicFactor / Real.sqrt c_min) :=
            mul_nonneg hMσc_pos.le (div_nonneg (mul_nonneg (G.pipe k).crossSectionArea_pos.le
              (G.pipe k).hydraulicFactor_pos.le) (Real.sqrt_nonneg _))
          simpa [K_edge, mul_assoc] using mul_le_mul hcoe hsq (abs_nonneg _) h_edge_nn
        · dsimp only [outZ, outP]; rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          obtain ⟨i, hi⟩ := edge_tgt_nonSlack hNoSlack k
          rw [dite_tgt_nonSlack_eq hi (fun m ↦
              (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
                Real.sqrt (cSq m)) *
                Real.sqrt ((ctrl t).muOver k * z m *
                  ((ctrl t).muUnder k * z j - (ctrl t).muOver k * z m))),
            dite_tgt_nonSlack_eq hi (fun m ↦
              (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
                Real.sqrt (cSq m)) *
                Real.sqrt ((ctrl t).muOver k * p₂ t m *
                  ((ctrl t).muUnder k * p₂ t j - (ctrl t).muOver k * p₂ t m))),
            ← mul_sub, abs_mul,
            (edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₂ t) z
              (G.mem_outEdges.mp hk)).symm,
            (edgeUnderPressure_apply_nonSlack G (ctrl t) (pSlack₂ t) (p₂ t)
              (G.mem_outEdges.mp hk)).symm]
          have hcoe : |cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
              Real.sqrt (cSq i)| ≤
              M_σc * ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
                Real.sqrt c_min) := by
            have hc_le : cSq j ≤ M_σc := (hcmax_ge j).trans (by linarith [hMa_ge])
            have hsqrt_le : 1 / Real.sqrt (cSq i) ≤ 1 / Real.sqrt c_min :=
              div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hcmin_pos)
                (Real.sqrt_le_sqrt (Finset.inf'_le cSq (Finset.mem_univ i)))
            calc |cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
                  Real.sqrt (cSq i)|
              _ = cSq j * ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
                    (1 / Real.sqrt (cSq i))) := by
                  rw [abs_div, abs_mul, abs_mul, abs_of_pos (hc j),
                    abs_of_pos (G.pipe k).crossSectionArea_pos,
                    abs_of_pos (G.pipe k).hydraulicFactor_pos,
                    abs_of_pos (Real.sqrt_pos.mpr (hc i))]
                  ring
              _ ≤ M_σc * ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
                    (1 / Real.sqrt c_min)) := by
                  have hA : 0 ≤ (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor :=
                    mul_nonneg (G.pipe k).crossSectionArea_pos.le (G.pipe k).hydraulicFactor_pos.le
                  exact mul_le_mul hc_le (mul_le_mul_of_nonneg_left hsqrt_le hA)
                    (by positivity) hMσc_pos.le
              _ = M_σc * ((G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
                    Real.sqrt c_min) := by ring
          have hsq := hsqrt_edge_diff k i hi
          have h_edge_nn : 0 ≤ M_σc * ((G.pipe k).crossSectionArea *
              (G.pipe k).hydraulicFactor / Real.sqrt c_min) :=
            mul_nonneg hMσc_pos.le (div_nonneg (mul_nonneg (G.pipe k).crossSectionArea_pos.le
              (G.pipe k).hydraulicFactor_pos.le) (Real.sqrt_nonneg _))
          simpa [K_edge, mul_assoc] using mul_le_mul hcoe hsq (abs_nonneg _) h_edge_nn
      have hdisj : ∑ k ∈ G.inEdges (G.nonSlackNode j), K_edge k * dz +
          ∑ k ∈ G.outEdges (G.nonSlackNode j), K_edge k * dz ≤
          ∑ k : Fin G.edgeCount, K_edge k * dz := by
        rw [← Finset.sum_union (G.disjoint_inEdges_outEdges (G.nonSlackNode j))]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ ?_
        have h_edge_nn : 0 ≤ K_edge k :=
          mul_nonneg (mul_nonneg hMσc_pos.le (div_nonneg (mul_nonneg
            (G.pipe k).crossSectionArea_pos.le (G.pipe k).hydraulicFactor_pos.le)
            (Real.sqrt_nonneg _))) (div_nonneg hKpoly_nn (mul_pos two_pos hδsq_pos).le)
        exact mul_nonneg h_edge_nn hdz_nn
      calc |(inZ - inP) - (outZ - outP)| / massMatrix G (ctrl t) j j
        _ ≤ |(inZ - inP) - (outZ - outP)| / r_min :=
            div_le_div_of_nonneg_left (abs_nonneg _) hrmin_pos hr_ge
        _ ≤ (∑ k ∈ G.inEdges (G.nonSlackNode j), K_edge k * dz +
              ∑ k ∈ G.outEdges (G.nonSlackNode j), K_edge k * dz) / r_min :=
            div_le_div_of_nonneg_right htri hrmin_pos.le
        _ ≤ (∑ k : Fin G.edgeCount, K_edge k * dz) / r_min :=
            div_le_div_of_nonneg_right hdisj hrmin_pos.le
        _ = K_lip * dz := by rw [← Finset.sum_mul, mul_div_right_comm]
    have hKlip_nn : 0 ≤ K_lip :=
      div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hMσc_pos.le
        (div_nonneg (mul_nonneg (G.pipe k).crossSectionArea_pos.le
          (G.pipe k).hydraulicFactor_pos.le) (Real.sqrt_nonneg _)))
        (div_nonneg hKpoly_nn (mul_pos two_pos hδsq_pos).le)) hrmin_pos.le
    have hsum_ineq : ∑ j : Fin G.nonSlackCount, u j * (v₁ t j - v₂ t j) ≤
        ∑ j : Fin G.nonSlackCount, u j * (K_lip * dz) :=
      Finset.sum_le_sum fun j _ ↦ by
        rcases le_or_gt (p₁ t j) (p₂ t j) with hle | hgt
        · rw [show u j = 0 from max_eq_right (sub_nonpos.mpr hle), zero_mul, zero_mul]
        · have hu_nn : 0 ≤ u j := le_max_right _ _
          refine mul_le_mul_of_nonneg_left ?_ hu_nn
          have h1 := hstep1 j hgt
          have h2 := (abs_le.mp (hstep2 j)).2
          linarith
    have hdz_sq : dz ≤ Real.sqrt (∑ m : Fin G.nonSlackCount, (u m) ^ 2) := by
      refine Finset.sup'_le hN_ne _ fun m _ ↦ ?_
      have hsq : (u m) ^ 2 ≤ ∑ n : Fin G.nonSlackCount, (u n) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
      exact Real.le_sqrt_of_sq_le hsq
    have hcs : ∑ j : Fin G.nonSlackCount, u j ≤
        Real.sqrt (G.nonSlackCount : ℝ) * Real.sqrt (∑ m : Fin G.nonSlackCount, (u m) ^ 2) := by
      have hsq : (∑ j : Fin G.nonSlackCount, u j) ^ 2 ≤
          (G.nonSlackCount : ℝ) * ∑ j : Fin G.nonSlackCount, (u j) ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin G.nonSlackCount))) (f := u)
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _),
        Real.sqrt_mul (Nat.cast_nonneg _)] at hrt
      exact hrt
    have hprod_bound : (∑ j : Fin G.nonSlackCount, u j) * (K_lip * dz) ≤
        L * ∑ j : Fin G.nonSlackCount, (u j) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ j : Fin G.nonSlackCount, u j :=
        Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      calc (∑ j : Fin G.nonSlackCount, u j) * (K_lip * dz)
        _ ≤ (Real.sqrt (G.nonSlackCount : ℝ) * Real.sqrt (∑ m, (u m) ^ 2)) *
              (K_lip * Real.sqrt (∑ m, (u m) ^ 2)) :=
            mul_le_mul hcs (mul_le_mul_of_nonneg_left hdz_sq hKlip_nn)
              (mul_nonneg hKlip_nn hdz_nn) (by positivity)
        _ = L * (Real.sqrt (∑ m, (u m) ^ 2) * Real.sqrt (∑ m, (u m) ^ 2)) := by
            dsimp only [L]; ring
        _ = L * ∑ m, (u m) ^ 2 := by
            rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ j : Fin G.nonSlackCount, max (X₁ t j - X₂ t j) 0 * (v₁ t j - v₂ t j)
      _ = ∑ j : Fin G.nonSlackCount, u j * (v₁ t j - v₂ t j) := rfl
      _ ≤ ∑ j : Fin G.nonSlackCount, u j * (K_lip * dz) := hsum_ineq
      _ = (∑ j : Fin G.nonSlackCount, u j) * (K_lip * dz) := (Finset.sum_mul _ _ _).symm
      _ ≤ L * ∑ j : Fin G.nonSlackCount, (max (X₁ t j - X₂ t j) 0) ^ 2 := hprod_bound

/-- **Corollary 1** (, `main.tex:451-454`):
under the conditions of Proposition 1 (`pSlack₁ ≤ pSlack₂`, `q₁ ≤ q₂`), constant nonnegative nodal
mass fractions `η` preserve componentwise ordering of partial densities
$\bm{\rho}_1^{(m)}(t) \le \bm{\rho}_2^{(m)}(t)$ on $[0, T]$. -/
theorem cor1_monotone_partial_densities {G : GasNetwork} {T ε : ℝ}
    (hNoSlack : G.NoIncomingToSlack)
    (hIn : ∀ j : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode j)).Nonempty)
    (hW : G.withdrawCount = 0) (hε : ε ≤ 1)
    {ctrl : ℝ → NetworkControls G.edgeCount}
    (hctrl_cont : ∀ k, ContinuousOn (fun t ↦ (ctrl t).muUnder k) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ (ctrl t).muOver k) (Icc 0 T))
    {s₁ s₂ : ℝ → Fin 2 → Fin G.slackCount → ℝ} {β : ℝ → Fin 2 → Fin G.injCount → ℝ}
    (hs_cont : ∀ m i, ContinuousOn (fun t ↦ s₁ t m i) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ s₂ t m i) (Icc 0 T))
    (hs_nn : ∀ t ∈ Icc 0 T, ∀ m i, 0 ≤ s₁ t m i ∧ 0 ≤ s₂ t m i)
    (ha_eq : ∀ t ∈ Icc 0 T, ∀ i,
      slackWaveSpeedSq G (vecMassFraction (s₁ t) 0) (vecMassFraction (s₁ t) 1) i =
        slackWaveSpeedSq G (vecMassFraction (s₂ t) 0) (vecMassFraction (s₂ t) 1) i)
    {q₁ q₂ : ℝ → Fin G.injCount → ℝ} {ρNode₁ ρNode₂ : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ}
    {η : Fin 2 → Fin G.nonSlackCount → ℝ}
    (hη_nn : ∀ m j, 0 ≤ η m j) (hη_sum : ∀ j, η 0 j + η 1 j = 1)
    (hconst₁ : ∀ t ∈ Icc 0 T, ∀ m j, ρNode₁ t m j = η m j * (ρNode₁ t 0 j + ρNode₁ t 1 j))
    (hconst₂ : ∀ t ∈ Icc 0 T, ∀ m j, ρNode₂ t m j = η m j * (ρNode₂ t 0 j + ρNode₂ t 1 j))
    (hode₁ : IsPartialDensityODE G T ctrl s₁ β
      (fun t ↦ netDemandVec G (q₁ t) (fun w ↦ (hW ▸ w).elim0)) ρNode₁)
    (hode₂ : IsPartialDensityODE G T ctrl s₂ β
      (fun t ↦ netDemandVec G (q₂ t) (fun w ↦ (hW ▸ w).elim0)) ρNode₂)
    (hβ_nn : ∀ t ∈ Icc 0 T, ∀ m i, 0 ≤ β t m i)
    (hFlow₁ : ∀ t ∈ Icc 0 T, ∀ k,
      edgeOverPressure G (ctrl t) (totalPressureVec G.waves (ρNode₁ t 0) (ρNode₁ t 1)) k <
        edgeUnderPressure G (ctrl t) (totalPressureVec G.waves (s₁ t 0) (s₁ t 1))
          (totalPressureVec G.waves (ρNode₁ t 0) (ρNode₁ t 1)) k)
    (hFlow₂ : ∀ t ∈ Icc 0 T, ∀ k,
      edgeOverPressure G (ctrl t) (totalPressureVec G.waves (ρNode₂ t 0) (ρNode₂ t 1)) k <
        edgeUnderPressure G (ctrl t) (totalPressureVec G.waves (s₂ t 0) (s₂ t 1))
          (totalPressureVec G.waves (ρNode₂ t 0) (ρNode₂ t 1)) k)
    (hRef : ∀ t ∈ Icc 0 T, ∀ k,
      IsEdgeRefined ε
        (edgeUnderPressure G (ctrl t) (totalPressureVec G.waves (s₁ t 0) (s₁ t 1))
          (totalPressureVec G.waves (ρNode₁ t 0) (ρNode₁ t 1)) k)
        (edgeOverPressure G (ctrl t) (totalPressureVec G.waves (ρNode₁ t 0) (ρNode₁ t 1)) k) ∧
      IsEdgeRefined ε
        (edgeUnderPressure G (ctrl t) (totalPressureVec G.waves (s₂ t 0) (s₂ t 1))
          (totalPressureVec G.waves (ρNode₂ t 0) (ρNode₂ t 1)) k)
        (edgeOverPressure G (ctrl t) (totalPressureVec G.waves (ρNode₂ t 0) (ρNode₂ t 1)) k))
    (hinit : ∀ j, totalPressureVec G.waves (ρNode₁ 0 0) (ρNode₁ 0 1) j ≤
      totalPressureVec G.waves (ρNode₂ 0 0) (ρNode₂ 0 1) j)
    (hpSlack_le : ∀ t ∈ Icc 0 T, ∀ i,
      totalPressureVec G.waves (s₁ t 0) (s₁ t 1) i ≤
        totalPressureVec G.waves (s₂ t 0) (s₂ t 1) i)
    (hq_le : ∀ t ∈ Icc 0 T, ∀ i, q₁ t i ≤ q₂ t i) :
    ∀ t ∈ Icc 0 T, ∀ m j, ρNode₁ t m j ≤ ρNode₂ t m j := by
  have hcPos : ∀ j, 0 < G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j := fun j ↦ by
    have h1 := G.waves.sigma1_pos; have h2 := G.waves.sigma2_pos
    have hη1 : η 0 j = 1 - η 1 j := by linarith [hη_sum j]
    have hη0_le : η 1 j ≤ 1 := by linarith [hη_nn 0 j, hη_sum j]
    rw [hη1]; exact mixtureWaveSpeedSq_pos h1 h2 (hη_nn 1 j) hη0_le
  have hiso₁ := isIsolatedPressureODE_of_isPartialDensityODE hode₁ hconst₁ hcPos
  have hiso₂_raw := isIsolatedPressureODE_of_isPartialDensityODE hode₂ hconst₂ hcPos
  have hiso₂ : IsIsolatedPressureODE G T ctrl
      (fun t ↦ totalPressureVec G.waves (s₂ t 0) (s₂ t 1))
      (fun t ↦ slackWaveSpeedSq G (vecMassFraction (s₁ t) 0) (vecMassFraction (s₁ t) 1))
      (fun t ↦ injWaveSpeedSq G (β t 0) (β t 1))
      (fun j ↦ G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j)
      (fun t ↦ netDemandVec G (q₂ t) (fun w ↦ (hW ▸ w).elim0))
      (fun t ↦ totalPressureVec G.waves (ρNode₂ t 0) (ρNode₂ t 1)) := by
    refine ⟨hiso₂_raw.1, hiso₂_raw.2.1, fun t ht ↦ ?_⟩
    have ha_t : slackWaveSpeedSq G (vecMassFraction (s₁ t) 0) (vecMassFraction (s₁ t) 1) =
        slackWaveSpeedSq G (vecMassFraction (s₂ t) 0) (vecMassFraction (s₂ t) 1) :=
      funext (ha_eq t ht)
    dsimp only; rw [ha_t]; exact hiso₂_raw.2.2 t ht
  have hpS_cont₁ :
      ∀ i, ContinuousOn (fun t ↦ totalPressureVec G.waves (s₁ t 0) (s₁ t 1) i) (Icc 0 T) :=
    fun i ↦ by
      have hfn : (fun t ↦ totalPressureVec G.waves (s₁ t 0) (s₁ t 1) i) =
          fun t ↦ G.waves.sigma1 ^ 2 * s₁ t 0 i + G.waves.sigma2 ^ 2 * s₁ t 1 i :=
        funext fun t ↦ by rw [totalPressureVec_apply, daltonPressure_def]
      rw [hfn]
      exact (continuousOn_const.mul (hs_cont 0 i).1).fun_add
        (continuousOn_const.mul (hs_cont 1 i).1)
  have hpS_cont₂ :
      ∀ i, ContinuousOn (fun t ↦ totalPressureVec G.waves (s₂ t 0) (s₂ t 1) i) (Icc 0 T) :=
    fun i ↦ by
      have hfn : (fun t ↦ totalPressureVec G.waves (s₂ t 0) (s₂ t 1) i) =
          fun t ↦ G.waves.sigma1 ^ 2 * s₂ t 0 i + G.waves.sigma2 ^ 2 * s₂ t 1 i :=
        funext fun t ↦ by rw [totalPressureVec_apply, daltonPressure_def]
      rw [hfn]
      exact (continuousOn_const.mul (hs_cont 0 i).2).fun_add
        (continuousOn_const.mul (hs_cont 1 i).2)
  have ha_cont : ∀ i, ContinuousOn (fun t ↦ slackWaveSpeedSq G
      (vecMassFraction (s₁ t) 0) (vecMassFraction (s₁ t) 1) i) (Icc 0 T) := fun i ↦ by
    have hfn :
        (fun t ↦ slackWaveSpeedSq G (vecMassFraction (s₁ t) 0) (vecMassFraction (s₁ t) 1) i) =
        fun t ↦ G.waves.sigma1 ^ 2 * (s₁ t 0 i / (s₁ t 0 i + s₁ t 1 i)) +
          G.waves.sigma2 ^ 2 * (s₁ t 1 i / (s₁ t 0 i + s₁ t 1 i)) := funext fun t ↦ by
      simp only [slackWaveSpeedSq_apply, vecMassFraction_apply, mixtureWaveSpeedSq_def,
        massFraction_zero, massFraction_one]
    rw [hfn]
    have hden : ContinuousOn (fun t ↦ s₁ t 0 i + s₁ t 1 i) (Icc 0 T) :=
      (hs_cont 0 i).1.fun_add (hs_cont 1 i).1
    exact (continuousOn_const.mul
      ((hs_cont 0 i).1.div hden fun t ht ↦ (hode₁.2.1 t ht i).ne')).fun_add
      (continuousOn_const.mul ((hs_cont 1 i).1.div hden fun t ht ↦ (hode₁.2.1 t ht i).ne'))
  have ha_nn : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ slackWaveSpeedSq G
      (vecMassFraction (s₁ t) 0) (vecMassFraction (s₁ t) 1) i := fun t ht i ↦ by
    rw [slackWaveSpeedSq_apply, mixtureWaveSpeedSq_def]
    exact add_nonneg
      (mul_nonneg (sq_nonneg _)
        (massFraction_nonneg (hs_nn t ht 0 i).1 (hs_nn t ht 1 i).1 0))
      (mul_nonneg (sq_nonneg _)
        (massFraction_nonneg (hs_nn t ht 0 i).1 (hs_nn t ht 1 i).1 1))
  have hb_nn : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ injWaveSpeedSq G (β t 0) (β t 1) i := fun t ht i ↦ by
    rw [injWaveSpeedSq_apply, mixtureWaveSpeedSq_def]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hβ_nn t ht 0 i))
      (mul_nonneg (sq_nonneg _) (hβ_nn t ht 1 i))
  have hpS_pos₁ : ∀ t ∈ Icc 0 T, ∀ i, 0 < totalPressureVec G.waves (s₁ t 0) (s₁ t 1) i :=
    fun t ht i ↦ daltonPressure_pos G.waves.sigma1_pos G.waves.sigma2_pos
      (hs_nn t ht 0 i).1 (hs_nn t ht 1 i).1 (hode₁.2.1 t ht i)
  have hpS_pos₂ : ∀ t ∈ Icc 0 T, ∀ i, 0 < totalPressureVec G.waves (s₂ t 0) (s₂ t 1) i :=
    fun t ht i ↦ daltonPressure_pos G.waves.sigma1_pos G.waves.sigma2_pos
      (hs_nn t ht 0 i).2 (hs_nn t ht 1 i).2 (hode₂.2.1 t ht i)
  have hfactor : ∀ {ρ : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ}
      (_ : ∀ t ∈ Icc 0 T, ∀ m j, ρ t m j = η m j * (ρ t 0 j + ρ t 1 j))
      {t : ℝ} (_ : t ∈ Icc 0 T) (j : Fin G.nonSlackCount),
      totalPressureVec G.waves (ρ t 0) (ρ t 1) j =
        (G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j) * (ρ t 0 j + ρ t 1 j) :=
    fun {ρ} hconst {t} ht j ↦ by
      have h0 := hconst t ht 0 j
      have h1 := hconst t ht 1 j
      calc totalPressureVec G.waves (ρ t 0) (ρ t 1) j
        _ = G.waves.sigma1 ^ 2 * (η 0 j * (ρ t 0 j + ρ t 1 j)) +
            G.waves.sigma2 ^ 2 * (η 1 j * (ρ t 0 j + ρ t 1 j)) := by
            rw [totalPressureVec_apply, daltonPressure_def, ← h0, ← h1]
        _ = (G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j) *
            (ρ t 0 j + ρ t 1 j) := by ring
  have hp_pos₁ : ∀ t ∈ Icc 0 T, ∀ j,
      0 < totalPressureVec G.waves (ρNode₁ t 0) (ρNode₁ t 1) j := fun t ht j ↦ by
    rw [hfactor hconst₁ ht j]; exact mul_pos (hcPos j) (hode₁.2.2.1 t ht j)
  have hp_pos₂ : ∀ t ∈ Icc 0 T, ∀ j,
      0 < totalPressureVec G.waves (ρNode₂ t 0) (ρNode₂ t 1) j := fun t ht j ↦ by
    rw [hfactor hconst₂ ht j]; exact mul_pos (hcPos j) (hode₂.2.2.1 t ht j)
  have hmono := (prop1_monotone_pressure_and_density hNoSlack hIn hW hε hctrl_cont
    (fun i ↦ ⟨hpS_cont₁ i, hpS_cont₂ i⟩) ha_cont ha_nn hb_nn hiso₁ hiso₂
    (fun t ht ↦ ⟨hpS_pos₁ t ht, hp_pos₁ t ht⟩) (fun t ht ↦ ⟨hpS_pos₂ t ht, hp_pos₂ t ht⟩)
    hFlow₁ hFlow₂ hRef hinit hpSlack_le hq_le).2
  intro t ht m j
  have hrel₁ : totalPressureVec G.waves (ρNode₁ t 0) (ρNode₁ t 1) j /
      (G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j) = ρNode₁ t 0 j + ρNode₁ t 1 j := by
    rw [hfactor hconst₁ ht j, mul_div_cancel_left₀ _ (hcPos j).ne']
  have hrel₂ : totalPressureVec G.waves (ρNode₂ t 0) (ρNode₂ t 1) j /
      (G.waves.sigma1 ^ 2 * η 0 j + G.waves.sigma2 ^ 2 * η 1 j) = ρNode₂ t 0 j + ρNode₂ t 1 j := by
    rw [hfactor hconst₂ ht j, mul_div_cancel_left₀ _ (hcPos j).ne']
  have htot := hmono t ht j
  rw [hrel₁, hrel₂] at htot
  rw [hconst₁ t ht m j, hconst₂ t ht m j]
  exact mul_le_mul_of_nonneg_left htot (hη_nn m j)

end HomogeneousComparison

end Papers.arxiv_2303_17692
