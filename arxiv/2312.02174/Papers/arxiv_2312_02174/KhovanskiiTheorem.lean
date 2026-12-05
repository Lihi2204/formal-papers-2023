module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v1),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02174.ZeroAvoidance
import Mathlib.Analysis.Complex.Convex

/-!
# Khovanskii Topological Galois Perturbation and Fixation Theorem

This module proves Khovanskii's topological Galois iterated-commutator fixation theorem for
multivalued elementary analytic germs (`arXiv:2312.02174v1`, Section 1) under standard Lean axioms:

1. **Inductive Monotonicity of Iterated Commutators**:
   `continuesTo_subIterCommWord_of_le`: if `g` is fixed by every depth-`d` substituted iterated
   commutator loop `subIterCommWord d f`, then `g` is fixed by `subIterCommWord k f` for all
   `k ≥ d`.
2. **Khovanskii Perturbation & Fixation Theorem**:
   `ElementaryGermAt.exists_perturbation_continuesTo_self`: for any open `U ⊆ ℂ`, `a₀ ∈ U` with
   `Metric.ball a₀ r ⊆ U`, `ε > 0`, elementary germ `he : ElementaryGermAt e a₀ g`, loops
   `α : Fin N → Path a₀ a₀` in `U`, and word length bound `L`, an arbitrarily small
   basepoint-changing perturbation `(a₀', α')` in `U` (conjugating `α` by a path `p` in `↥U`)
   continues `g` along all words of length `≤ L` and fixes `g` under every `subIterCommWord k f`
   with `e.logDepth ≤ k` and `4 ^ k ≤ L`.
3. **Iterated-Commutator Fixation Corollaries**:
   `ElementaryGermAt.exists_perturbation_fixes_subIterCommWord` and
   `ElementaryGermAt.exists_perturbation_fixes_iterCommWord`: specializations to
   `L = 4 ^ e.logDepth` and the canonical word `iterCommWord e.logDepth`.
-/

public section

namespace Papers.arxiv_2312_02174

open Complex Filter Metric Set Topology
open scoped unitInterval

/-- If `ContinuesTo g g (evalLoopWord α (subIterCommWord d f))` holds for every generator
substitution `f : Fin (2 ^ d) → Fin N`, then it holds for all `k ≥ d` and all
`f : Fin (2 ^ k) → Fin N`. -/
theorem continuesTo_subIterCommWord_of_le {a₀ : ℂ} {N : ℕ} (α : Fin N → Path a₀ a₀)
    {g : ℂ → ℂ} {d k : ℕ} (hdk : d ≤ k)
    (hd : ∀ f : Fin (2 ^ d) → Fin N,
      ContinuesTo g g (evalLoopWord α (subIterCommWord d f)))
    (f : Fin (2 ^ k) → Fin N) :
    ContinuesTo g g (evalLoopWord α (subIterCommWord k f)) := by
  induction k, hdk using Nat.le_induction with
  | base => exact hd f
  | succ m _ ih =>
      rw [subIterCommWord_succ]
      exact ContinuesTo.commLoopWord α (ih _) (ih _)

private def PerturbAt (e : ElementaryExpr) (a₀ : ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ {r ε : ℝ}, 0 < r → 0 < ε → ∀ {N : ℕ} (α : Fin N → Path a₀ a₀) (L : ℕ),
    ∃ a₀' ∈ Metric.ball a₀ r, ∃ α' : Fin N → Path a₀' a₀',
      (∀ i t, dist (α' i t) (α i t) < ε) ∧
      ElementaryGermAt e a₀' g ∧
      (∀ w : LoopWord N, w.length ≤ L → TauCeti.ContinuesAlong g (evalLoopWord α' w)) ∧
      (∀ k : ℕ, e.logDepth ≤ k → 4 ^ k ≤ L →
        ∀ f : Fin (2 ^ k) → Fin N, ContinuesTo g g (evalLoopWord α' (subIterCommWord k f)))

private theorem perturbAt_const (c : ℂ) {a₀ : ℂ} {g : ℂ → ℂ}
    (he : ElementaryGermAt (.const c) a₀ g) : PerturbAt (.const c) a₀ g := by
  intro r ε hr hε N α L
  cases he with
  | const _ _ heq =>
      refine ⟨a₀, Metric.mem_ball_self hr, α,
        fun _ _ => by simpa only [Path.refl_apply, dist_self] using hε,
        .const c a₀ heq, fun w _ => ?_, fun k _ _ f => ?_⟩
      · refine TauCeti.continuesAlong_iff_exists.mpr ⟨fun _ _ => c,
          TauCeti.IsAnalyticContinuationAlong.const
            (evalLoopWord α w).continuous.continuousOn (fun _ _ => analyticAt_const), ?_⟩
        rw [(evalLoopWord α w).source]
        exact heq.symm
      · exact (continuesTo_iff g g (evalLoopWord α (subIterCommWord k f))).mpr
          ⟨fun _ _ => c, TauCeti.IsAnalyticContinuationAlong.const
            (evalLoopWord α (subIterCommWord k f)).continuous.continuousOn
            (fun _ _ => analyticAt_const), heq.symm, heq.symm⟩

private theorem perturbAt_var {a₀ : ℂ} {g : ℂ → ℂ}
    (he : ElementaryGermAt .var a₀ g) : PerturbAt .var a₀ g := by
  intro r ε hr hε N α L
  cases he with
  | var _ heq =>
      refine ⟨a₀, Metric.mem_ball_self hr, α,
        fun _ _ => by simpa only [Path.refl_apply, dist_self] using hε,
        .var a₀ heq, fun w _ => ?_, fun k _ _ f => ?_⟩
      · refine TauCeti.continuesAlong_iff_exists.mpr ⟨fun _ => id,
          TauCeti.IsAnalyticContinuationAlong.const
            (evalLoopWord α w).continuous.continuousOn (fun _ _ => analyticAt_id), ?_⟩
        rw [(evalLoopWord α w).source]
        exact heq.symm
      · exact (continuesTo_iff g g (evalLoopWord α (subIterCommWord k f))).mpr
          ⟨fun _ => id, TauCeti.IsAnalyticContinuationAlong.const
            (evalLoopWord α (subIterCommWord k f)).continuous.continuousOn
            (fun _ _ => analyticAt_id), heq.symm, heq.symm⟩

private theorem exists_complex_perturbation_pair
    {e₁ e₂ : ElementaryExpr} {a₀ : ℂ} {g₁ g₂ : ℂ → ℂ}
    (h₁ : ElementaryGermAt e₁ a₀ g₁) (h₂ : ElementaryGermAt e₂ a₀ g₂)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) {N : ℕ} (α : Fin N → Path a₀ a₀) (L : ℕ)
    (ih₁ : ∀ {a₀ : ℂ} {g₁ : ℂ → ℂ}, ElementaryGermAt e₁ a₀ g₁ → PerturbAt e₁ a₀ g₁)
    (ih₂ : ∀ {a₀ : ℂ} {g₂ : ℂ → ℂ}, ElementaryGermAt e₂ a₀ g₂ → PerturbAt e₂ a₀ g₂) :
    ∃ a₂ ∈ Metric.ball a₀ r, ∃ α₂ : Fin N → Path a₂ a₂,
      (∀ i t, dist (α₂ i t) (α i t) < ε) ∧
      ElementaryGermAt e₁ a₂ g₁ ∧ ElementaryGermAt e₂ a₂ g₂ ∧
      (∀ w : LoopWord N, w.length ≤ L →
        TauCeti.ContinuesAlong g₁ (evalLoopWord α₂ w) ∧
        TauCeti.ContinuesAlong g₂ (evalLoopWord α₂ w)) ∧
      (∀ k : ℕ, max e₁.logDepth e₂.logDepth ≤ k → 4 ^ k ≤ L →
        ∀ f : Fin (2 ^ k) → Fin N,
          ContinuesTo g₁ g₁ (evalLoopWord α₂ (subIterCommWord k f)) ∧
          ContinuesTo g₂ g₂ (evalLoopWord α₂ (subIterCommWord k f))) := by
  obtain ⟨r_s2, hr_s2, hs2_on⟩ := Metric.eventually_nhds_iff.mp h₂.eventually_shift
  let r₁ := min (r / 2) r_s2
  have hr₁ : 0 < r₁ := lt_min (half_pos hr) hr_s2
  obtain ⟨a₁, ha₁_ball, α₁, hα₁_dist, ha₁_germ₁, ha₁_cont₁, ha₁_fix₁⟩ :=
    ih₁ h₁ hr₁ (half_pos hε) α L
  have ha₁_germ₂ : ElementaryGermAt e₂ a₁ g₂ :=
    hs2_on (lt_of_lt_of_le (Metric.mem_ball.mp ha₁_ball) (min_le_right (r / 2) r_s2))
  obtain ⟨δ₁, hδ₁, hpersist₁⟩ := exists_delta_persist α₁ g₁ L
  obtain ⟨r_s1, hr_s1, hs1_on⟩ := Metric.eventually_nhds_iff.mp ha₁_germ₁.eventually_shift
  let r₂ := min (r / 2) (min δ₁ r_s1)
  have hr₂ : 0 < r₂ := lt_min (half_pos hr) (lt_min hδ₁ hr_s1)
  have hr₂_r : r₂ ≤ r / 2 := min_le_left (r / 2) (min δ₁ r_s1)
  have hr₂_23 : r₂ ≤ min δ₁ r_s1 := min_le_right (r / 2) (min δ₁ r_s1)
  have hr₂_δ : r₂ ≤ δ₁ := le_trans hr₂_23 (min_le_left δ₁ r_s1)
  have hr₂_s1 : r₂ ≤ r_s1 := le_trans hr₂_23 (min_le_right δ₁ r_s1)
  let ε₂ := min (ε / 2) δ₁
  have hε₂ : 0 < ε₂ := lt_min (half_pos hε) hδ₁
  obtain ⟨a₂, ha₂_ball, α₂, hα₂_dist, ha₂_germ₂, ha₂_cont₂, ha₂_fix₂⟩ :=
    ih₂ ha₁_germ₂ hr₂ hε₂ α₁ L
  have ha₂_r : a₂ ∈ Metric.ball a₀ r := by
    rw [Metric.mem_ball]
    have d1 : dist a₂ a₁ < r / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hr₂_r
    have d2 : dist a₁ a₀ < r / 2 :=
      lt_of_lt_of_le (Metric.mem_ball.mp ha₁_ball) (min_le_left (r / 2) r_s2)
    linarith [dist_triangle a₂ a₁ a₀]
  have hper := hpersist₁ a₂ (Metric.ball_subset_ball hr₂_δ ha₂_ball) α₂
    (fun i t => lt_of_lt_of_le (hα₂_dist i t) (min_le_right (ε / 2) δ₁))
  refine ⟨a₂, ha₂_r, α₂, fun i t => ?_, ?_, ha₂_germ₂, fun w hwL => ?_, fun k hk hkL f => ?_⟩
  · have d1 : dist (α₂ i t) (α₁ i t) < ε / 2 :=
      lt_of_lt_of_le (hα₂_dist i t) (min_le_left (ε / 2) δ₁)
    linarith [dist_triangle (α₂ i t) (α₁ i t) (α i t), hα₁_dist i t]
  · exact hs1_on (lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hr₂_s1)
  · exact ⟨hper.1 w hwL (ha₁_cont₁ w hwL), ha₂_cont₂ w hwL⟩
  · exact ⟨hper.2 (subIterCommWord k f) ((subIterCommWord_length k f).symm ▸ hkL)
      (ha₁_fix₁ k (le_of_max_le_left hk) hkL f),
      ha₂_fix₂ k (le_of_max_le_right hk) hkL f⟩

private theorem perturbAt_binop
    {e₁ e₂ e : ElementaryExpr}
    (op : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ))
    (hop_cont : ∀ {a : ℂ} {γ : Path a a} {u v : ℂ → ℂ},
      TauCeti.ContinuesAlong u γ → TauCeti.ContinuesAlong v γ →
      TauCeti.ContinuesAlong (op u v) γ)
    (hop_fix : ∀ {a : ℂ} {γ : Path a a} {u v : ℂ → ℂ},
      ContinuesTo u u γ → ContinuesTo v v γ →
      ContinuesTo (op u v) (op u v) γ)
    (hdepth : e.logDepth = max e₁.logDepth e₂.logDepth)
    (hg_germ : ∀ z g₁ g₂ g, ElementaryGermAt e₁ z g₁ → ElementaryGermAt e₂ z g₂ →
      g =ᶠ[𝓝 z] op g₁ g₂ → ElementaryGermAt e z g)
    (ih₁ : ∀ {a₀ : ℂ} {g₁ : ℂ → ℂ}, ElementaryGermAt e₁ a₀ g₁ → PerturbAt e₁ a₀ g₁)
    (ih₂ : ∀ {a₀ : ℂ} {g₂ : ℂ → ℂ}, ElementaryGermAt e₂ a₀ g₂ → PerturbAt e₂ a₀ g₂)
    {a₀ : ℂ} {g₁ g₂ g : ℂ → ℂ}
    (h₁ : ElementaryGermAt e₁ a₀ g₁) (h₂ : ElementaryGermAt e₂ a₀ g₂)
    (heq : g =ᶠ[𝓝 a₀] op g₁ g₂) : PerturbAt e a₀ g := by
  intro r ε hr hε N α L
  obtain ⟨r_eq, hr_eq, heq_on⟩ := Metric.eventually_nhds_iff.mp heq
  obtain ⟨a₂, ha₂_ball, α₂, hα₂_dist, ha₂_g1, ha₂_g2, hcont2, hfix2⟩ :=
    exists_complex_perturbation_pair h₁ h₂ (lt_min hr hr_eq) hε α L ih₁ ih₂
  have heq_a₂ : g =ᶠ[𝓝 a₂] op g₁ g₂ :=
    eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (min_le_right r r_eq) ha₂_ball))
      heq_on
  refine ⟨a₂, Metric.ball_subset_ball (min_le_left r r_eq) ha₂_ball, α₂, hα₂_dist,
    hg_germ a₂ g₁ g₂ g ha₂_g1 ha₂_g2 heq_a₂, fun w hwL => ?_, fun k hk hkL f => ?_⟩
  · have hsum := hop_cont (hcont2 w hwL).1 (hcont2 w hwL).2
    have h0 : evalLoopWord α₂ w 0 = a₂ := (evalLoopWord α₂ w).source
    exact hsum.congr (by rw [h0]; exact heq_a₂.symm)
  · rw [hdepth] at hk
    have hfix := hop_fix (hfix2 k hk hkL f).1 (hfix2 k hk hkL f).2
    exact (hfix.congr_left heq_a₂.symm).congr_right heq_a₂.symm

private theorem perturbAt_div
    {e₁ e₂ : ElementaryExpr}
    (ih₁ : ∀ {a₀ : ℂ} {g₁ : ℂ → ℂ}, ElementaryGermAt e₁ a₀ g₁ → PerturbAt e₁ a₀ g₁)
    (ih₂ : ∀ {a₀ : ℂ} {g₂ : ℂ → ℂ}, ElementaryGermAt e₂ a₀ g₂ → PerturbAt e₂ a₀ g₂)
    {a₀ : ℂ} {g : ℂ → ℂ} (he : ElementaryGermAt (.div e₁ e₂) a₀ g) :
    PerturbAt (.div e₁ e₂) a₀ g := by
  intro r ε hr hε N α L
  cases he with
  | @div _ _ _ g₁ g₂ _ h₁ h₂ hne heq =>
      obtain ⟨r_eq, hr_eq, heq_on⟩ := Metric.eventually_nhds_iff.mp heq
      obtain ⟨r_ne, hr_ne, hne_on⟩ :=
        Metric.eventually_nhds_iff.mp (h₂.analyticAt.continuousAt.eventually_ne hne)
      let r₁ := min (r / 2) (min (r_eq / 2) (r_ne / 2))
      have hr₁ : 0 < r₁ := lt_min (half_pos hr) (lt_min (half_pos hr_eq) (half_pos hr_ne))
      have hr₁_r : r₁ ≤ r / 2 := min_le_left _ _
      have hr₁_23 : r₁ ≤ min (r_eq / 2) (r_ne / 2) := min_le_right _ _
      have hr₁_eq : r₁ ≤ r_eq / 2 := le_trans hr₁_23 (min_le_left _ _)
      have hr₁_ne : r₁ ≤ r_ne / 2 := le_trans hr₁_23 (min_le_right _ _)
      obtain ⟨a₂, ha₂_ball, α₂, hα₂_dist, ha₂_g1, ha₂_g2, hcont2, hfix2⟩ :=
        exists_complex_perturbation_pair h₁ h₂ hr₁ (half_pos hε) α L ih₁ ih₂
      obtain ⟨δ₂₁, hδ₂₁, hpersist₂₁⟩ := exists_delta_persist α₂ g₁ L
      obtain ⟨δ₂₂, hδ₂₂, hpersist₂₂⟩ := exists_delta_persist α₂ g₂ L
      obtain ⟨r_s1, hr_s1, hs1_on⟩ := Metric.eventually_nhds_iff.mp ha₂_g1.eventually_shift
      obtain ⟨r_s2, hr_s2, hs2_on⟩ := Metric.eventually_nhds_iff.mp ha₂_g2.eventually_shift
      have ha₂_ne : g₂ a₂ ≠ 0 :=
        hne_on (lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball)
          (le_trans hr₁_ne (half_le_self (le_of_lt hr_ne))))
      let m₁ := min (r_eq / 2) (r_ne / 2)
      let m₂ := min r_s1 (min r_s2 m₁)
      let m₃ := min δ₂₁ (min δ₂₂ m₂)
      let η := min (r / 2) (min (ε / 2) m₃)
      have hm₁ : 0 < m₁ := lt_min (half_pos hr_eq) (half_pos hr_ne)
      have hm₂ : 0 < m₂ := lt_min hr_s1 (lt_min hr_s2 hm₁)
      have hm₃ : 0 < m₃ := lt_min hδ₂₁ (lt_min hδ₂₂ hm₂)
      have hη : 0 < η := lt_min (half_pos hr) (lt_min (half_pos hε) hm₃)
      have hη_r : η ≤ r / 2 := min_le_left _ _
      have hη_23 : η ≤ min (ε / 2) m₃ := min_le_right _ _
      have hη_ε : η ≤ ε / 2 := le_trans hη_23 (min_le_left _ _)
      have hη_m3 : η ≤ m₃ := le_trans hη_23 (min_le_right _ _)
      have hη_δ1 : η ≤ δ₂₁ := le_trans hη_m3 (min_le_left _ _)
      have hη_22m2 : η ≤ min δ₂₂ m₂ := le_trans hη_m3 (min_le_right _ _)
      have hη_δ2 : η ≤ δ₂₂ := le_trans hη_22m2 (min_le_left _ _)
      have hη_m2 : η ≤ m₂ := le_trans hη_22m2 (min_le_right _ _)
      have hη_s1 : η ≤ r_s1 := le_trans hη_m2 (min_le_left _ _)
      have hη_s2m1 : η ≤ min r_s2 m₁ := le_trans hη_m2 (min_le_right _ _)
      have hη_s2 : η ≤ r_s2 := le_trans hη_s2m1 (min_le_left _ _)
      have hη_m1 : η ≤ m₁ := le_trans hη_s2m1 (min_le_right _ _)
      have hη_eq : η ≤ r_eq / 2 := le_trans hη_m1 (min_le_left _ _)
      have hη_ne : η ≤ r_ne / 2 := le_trans hη_m1 (min_le_right _ _)
      obtain ⟨a₃, ha₃_ball, α₃, hα₃_dist, hF₂_nonvanish⟩ :=
        exists_perturbation_avoiding_zeros_of_continuesAlong hη α₂ ha₂_ne L
          (fun w hwL => (hcont2 w hwL).2)
      have ha₃_r : a₃ ∈ Metric.ball a₀ r := by
        rw [Metric.mem_ball]
        have d3 : dist a₃ a₂ < r / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₃_ball) hη_r
        have d2 : dist a₂ a₀ < r / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hr₁_r
        linarith [dist_triangle a₃ a₂ a₀]
      have ha₃_eq_ball : a₃ ∈ Metric.ball a₀ r_eq := by
        rw [Metric.mem_ball]
        have d3 : dist a₃ a₂ < r_eq / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₃_ball) hη_eq
        have d2 : dist a₂ a₀ < r_eq / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hr₁_eq
        linarith [dist_triangle a₃ a₂ a₀]
      have ha₃_ne : g₂ a₃ ≠ 0 := by
        apply hne_on
        have d3 : dist a₃ a₂ < r_ne / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₃_ball) hη_ne
        have d2 : dist a₂ a₀ < r_ne / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hr₁_ne
        linarith [dist_triangle a₃ a₂ a₀]
      have heq_a₃ : g =ᶠ[𝓝 a₃] fun z => g₁ z / g₂ z :=
        eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ha₃_eq_ball) heq_on
      have hper₁ := hpersist₂₁ a₃ (Metric.ball_subset_ball hη_δ1 ha₃_ball) α₃
        (fun i t => lt_of_lt_of_le (hα₃_dist i t) hη_δ1)
      have hper₂ := hpersist₂₂ a₃ (Metric.ball_subset_ball hη_δ2 ha₃_ball) α₃
        (fun i t => lt_of_lt_of_le (hα₃_dist i t) hη_δ2)
      have hcont_div : ∀ w : LoopWord N, w.length ≤ L →
          TauCeti.ContinuesAlong (fun z => g₁ z / g₂ z) (evalLoopWord α₃ w) := by
        intro w hwL
        obtain ⟨F₁, hF₁, hF₁0⟩ := TauCeti.continuesAlong_iff_exists.mp
          (hper₁.1 w hwL (hcont2 w hwL).1)
        obtain ⟨F₂, hF₂, hF₂0, hF₂ne⟩ := hF₂_nonvanish w hwL
        refine TauCeti.continuesAlong_iff_exists.mpr
          ⟨fun t z => F₁ t z / F₂ t z, IsAnalyticContinuationAlong.div hF₁ hF₂
            (fun t _ => hF₂ne t), ?_⟩
        rw [(evalLoopWord α₃ w).source] at hF₁0 ⊢
        exact hF₁0.div hF₂0
      refine ⟨a₃, ha₃_r, α₃, fun i t => ?_, ?_, fun w hwL => ?_, fun k hk hkL f => ?_⟩
      · have d3 : dist (α₃ i t) (α₂ i t) < ε / 2 := lt_of_lt_of_le (hα₃_dist i t) hη_ε
        linarith [dist_triangle (α₃ i t) (α₂ i t) (α i t), hα₂_dist i t]
      · refine .div ?_ ?_ ha₃_ne heq_a₃
        · exact hs1_on (lt_of_lt_of_le (Metric.mem_ball.mp ha₃_ball) hη_s1)
        · exact hs2_on (lt_of_lt_of_le (Metric.mem_ball.mp ha₃_ball) hη_s2)
      · have h0 : evalLoopWord α₃ w 0 = a₃ := (evalLoopWord α₃ w).source
        exact (hcont_div w hwL).congr (by rw [h0]; exact heq_a₃.symm)
      · rw [ElementaryExpr.logDepth_div] at hk
        have hg₁_fix := hper₁.2 (subIterCommWord k f)
          ((subIterCommWord_length k f).symm ▸ hkL) (hfix2 k hk hkL f).1
        have hg₂_fix := hper₂.2 (subIterCommWord k f)
          ((subIterCommWord_length k f).symm ▸ hkL) (hfix2 k hk hkL f).2
        have hdiv_fix := ContinuesTo.div_self_of_continuesAlong hg₁_fix hg₂_fix ha₃_ne
          (hcont_div (subIterCommWord k f) ((subIterCommWord_length k f).symm ▸ hkL))
        exact (hdiv_fix.congr_left heq_a₃.symm).congr_right heq_a₃.symm

private theorem perturbAt_exp
    {e₁ : ElementaryExpr}
    (ih₁ : ∀ {a₀ : ℂ} {g₁ : ℂ → ℂ}, ElementaryGermAt e₁ a₀ g₁ → PerturbAt e₁ a₀ g₁)
    {a₀ : ℂ} {g : ℂ → ℂ} (he : ElementaryGermAt (.exp e₁) a₀ g) :
    PerturbAt (.exp e₁) a₀ g := by
  intro r ε hr hε N α L
  cases he with
  | @exp _ _ g₁ _ h₁ heq =>
      obtain ⟨r_eq, hr_eq, heq_on⟩ := Metric.eventually_nhds_iff.mp heq
      obtain ⟨a₀', ha₀'_ball, α', hα'_dist, he₁', hcont₁, hfix₁⟩ :=
        ih₁ h₁ (lt_min hr hr_eq) hε α L
      have heq_a₀' : g =ᶠ[𝓝 a₀'] fun z => Complex.exp (g₁ z) :=
        eventuallyEq_of_mem
          (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball (min_le_right r r_eq) ha₀'_ball))
          heq_on
      refine ⟨a₀', Metric.ball_subset_ball (min_le_left r r_eq) ha₀'_ball, α', hα'_dist,
        .exp he₁' heq_a₀', fun w hwL => ?_, fun k hk hkL f => ?_⟩
      · obtain ⟨F, hF, hF0⟩ := TauCeti.continuesAlong_iff_exists.mp (hcont₁ w hwL)
        have hexp_cont : TauCeti.ContinuesAlong (fun z => Complex.exp (g₁ z))
            (evalLoopWord α' w) :=
          TauCeti.continuesAlong_iff_exists.mpr
            ⟨fun t z => Complex.exp (F t z), IsAnalyticContinuationAlong.exp hF,
              hF0.fun_comp Complex.exp⟩
        have h0 : evalLoopWord α' w 0 = a₀' := (evalLoopWord α' w).source
        exact hexp_cont.congr (by rw [h0]; exact heq_a₀'.symm)
      · rw [ElementaryExpr.logDepth_exp] at hk
        exact ((hfix₁ k hk hkL f).exp.congr_left heq_a₀'.symm).congr_right heq_a₀'.symm

private theorem perturbAt_log
    {e₁ : ElementaryExpr}
    (ih₁ : ∀ {a₀ : ℂ} {g₁ : ℂ → ℂ}, ElementaryGermAt e₁ a₀ g₁ → PerturbAt e₁ a₀ g₁)
    {a₀ : ℂ} {g : ℂ → ℂ} (he : ElementaryGermAt (.log e₁) a₀ g) :
    PerturbAt (.log e₁) a₀ g := by
  intro r ε hr hε N α L
  cases he with
  | @log _ _ g₁ _ h₁ hg hexp =>
      have hg₁_ne : g₁ a₀ ≠ 0 := by
        rw [← hexp.eq_of_nhds]
        exact Complex.exp_ne_zero _
      obtain ⟨r_ana, hr_ana, hana_on⟩ :=
        Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
      obtain ⟨r_exp, hr_exp, hexp_on⟩ := Metric.eventually_nhds_iff.mp hexp
      obtain ⟨r_ne, hr_ne, hne_on⟩ :=
        Metric.eventually_nhds_iff.mp (h₁.analyticAt.continuousAt.eventually_ne hg₁_ne)
      let r₁ := min (r / 2) (min (r_ana / 2) (min (r_exp / 2) r_ne))
      have hr₁ : 0 < r₁ :=
        lt_min (half_pos hr) (lt_min (half_pos hr_ana) (lt_min (half_pos hr_exp) hr_ne))
      have hr₁_r : r₁ ≤ r / 2 := min_le_left _ _
      have hr₁_23 : r₁ ≤ min (r_ana / 2) (min (r_exp / 2) r_ne) := min_le_right _ _
      have hr₁_ana : r₁ ≤ r_ana / 2 := le_trans hr₁_23 (min_le_left _ _)
      have hr₁_34 : r₁ ≤ min (r_exp / 2) r_ne := le_trans hr₁_23 (min_le_right _ _)
      have hr₁_exp : r₁ ≤ r_exp / 2 := le_trans hr₁_34 (min_le_left _ _)
      have hr₁_ne : r₁ ≤ r_ne := le_trans hr₁_34 (min_le_right _ _)
      obtain ⟨a₁, ha₁_ball, α₁, hα₁_dist, ha₁_germ₁, ha₁_cont₁, ha₁_fix₁⟩ :=
        ih₁ h₁ hr₁ (half_pos hε) α L
      obtain ⟨δ₁, hδ₁, hpersist₁⟩ := exists_delta_persist α₁ g₁ L
      obtain ⟨r_s1, hr_s1, hs1_on⟩ := Metric.eventually_nhds_iff.mp ha₁_germ₁.eventually_shift
      have ha₁_ne : g₁ a₁ ≠ 0 :=
        hne_on (lt_of_lt_of_le (Metric.mem_ball.mp ha₁_ball) hr₁_ne)
      let m₁ := min (r_ana / 2) (r_exp / 2)
      let m₂ := min δ₁ (min r_s1 m₁)
      let η := min (r / 2) (min (ε / 2) m₂)
      have hm₁ : 0 < m₁ := lt_min (half_pos hr_ana) (half_pos hr_exp)
      have hm₂ : 0 < m₂ := lt_min hδ₁ (lt_min hr_s1 hm₁)
      have hη : 0 < η := lt_min (half_pos hr) (lt_min (half_pos hε) hm₂)
      have hη_r : η ≤ r / 2 := min_le_left _ _
      have hη_23 : η ≤ min (ε / 2) m₂ := min_le_right _ _
      have hη_ε : η ≤ ε / 2 := le_trans hη_23 (min_le_left _ _)
      have hη_m2 : η ≤ m₂ := le_trans hη_23 (min_le_right _ _)
      have hη_δ : η ≤ δ₁ := le_trans hη_m2 (min_le_left _ _)
      have hη_sm1 : η ≤ min r_s1 m₁ := le_trans hη_m2 (min_le_right _ _)
      have hη_s : η ≤ r_s1 := le_trans hη_sm1 (min_le_left _ _)
      have hη_m1 : η ≤ m₁ := le_trans hη_sm1 (min_le_right _ _)
      have hη_ana : η ≤ r_ana / 2 := le_trans hη_m1 (min_le_left _ _)
      have hη_exp : η ≤ r_exp / 2 := le_trans hη_m1 (min_le_right _ _)
      obtain ⟨a₂, ha₂_ball, α₂, hα₂_dist, hF₁_nonvanish⟩ :=
        exists_perturbation_avoiding_zeros_of_continuesAlong hη α₁ ha₁_ne L ha₁_cont₁
      have ha₂_r : a₂ ∈ Metric.ball a₀ r := by
        rw [Metric.mem_ball]
        have d2 : dist a₂ a₁ < r / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hη_r
        have d1 : dist a₁ a₀ < r / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₁_ball) hr₁_r
        linarith [dist_triangle a₂ a₁ a₀]
      have ha₂_ana : AnalyticAt ℂ g a₂ := by
        apply hana_on
        have d2 : dist a₂ a₁ < r_ana / 2 := lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hη_ana
        have d1 : dist a₁ a₀ < r_ana / 2 :=
          lt_of_lt_of_le (Metric.mem_ball.mp ha₁_ball) hr₁_ana
        linarith [dist_triangle a₂ a₁ a₀]
      have ha₂_exp : (fun z => Complex.exp (g z)) =ᶠ[𝓝 a₂] g₁ := by
        have ha₂_exp_ball : a₂ ∈ Metric.ball a₀ r_exp := by
          rw [Metric.mem_ball]
          have d2 : dist a₂ a₁ < r_exp / 2 :=
            lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hη_exp
          have d1 : dist a₁ a₀ < r_exp / 2 :=
            lt_of_lt_of_le (Metric.mem_ball.mp ha₁_ball) hr₁_exp
          linarith [dist_triangle a₂ a₁ a₀]
        exact eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ha₂_exp_ball) hexp_on
      have hper := hpersist₁ a₂ (Metric.ball_subset_ball hη_δ ha₂_ball) α₂
        (fun i t => lt_of_lt_of_le (hα₂_dist i t) hη_δ)
      have hcont_g : ∀ w : LoopWord N, w.length ≤ L →
          TauCeti.ContinuesAlong g (evalLoopWord α₂ w) := by
        intro w hwL
        obtain ⟨F₁, hF₁, hF₁0, hF₁ne⟩ := hF₁_nonvanish w hwL
        have hexp_w : (fun z => Complex.exp (g z)) =ᶠ[𝓝 (evalLoopWord α₂ w 0)] F₁ 0 := by
          rw [(evalLoopWord α₂ w).source]
          exact ha₂_exp.trans hF₁0.symm
        obtain ⟨ℓ, hℓ_alg, hℓ0, _⟩ := exists_log_continuation_along hF₁ hF₁ne
          (by rw [(evalLoopWord α₂ w).source]; exact ha₂_ana) hexp_w
        exact TauCeti.continuesAlong_iff_exists.mpr ⟨ℓ, hℓ_alg, hℓ0⟩
      refine ⟨a₂, ha₂_r, α₂, fun i t => ?_, ?_, hcont_g, fun k hk hkL f => ?_⟩
      · have d2 : dist (α₂ i t) (α₁ i t) < ε / 2 :=
          lt_of_lt_of_le (hα₂_dist i t) hη_ε
        linarith [dist_triangle (α₂ i t) (α₁ i t) (α i t), hα₁_dist i t]
      · exact .log (hs1_on (lt_of_lt_of_le (Metric.mem_ball.mp ha₂_ball) hη_s))
          ha₂_ana ha₂_exp
      · rw [ElementaryExpr.logDepth_log] at hk
        have hk_ne : k ≠ 0 := by omega
        rcases Nat.exists_eq_succ_of_ne_zero hk_ne with ⟨m, hk_eq⟩
        subst hk_eq
        have hm_le : 4 ^ m ≤ L :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)) hkL
        rw [subIterCommWord_succ]
        refine log_commutator_invariant α₂ ha₂_ana ha₂_exp ?_ ?_ ?_ ?_
        · exact hper.2 (subIterCommWord m (f ∘ leftShift))
            ((subIterCommWord_length m (f ∘ leftShift)).symm ▸ hm_le)
            (ha₁_fix₁ m (by omega) hm_le (f ∘ leftShift))
        · exact hper.2 (subIterCommWord m (f ∘ rightShift))
            ((subIterCommWord_length m (f ∘ rightShift)).symm ▸ hm_le)
            (ha₁_fix₁ m (by omega) hm_le (f ∘ rightShift))
        · exact hcont_g _ ((subIterCommWord_length m (f ∘ leftShift)).symm ▸ hm_le)
        · exact hcont_g _ ((subIterCommWord_length m (f ∘ rightShift)).symm ▸ hm_le)

private theorem exists_complex_perturbation_continuesTo_self (e : ElementaryExpr) :
    ∀ {a₀ : ℂ} {g : ℂ → ℂ}, ElementaryGermAt e a₀ g → PerturbAt e a₀ g := by
  induction e with
  | const c => exact fun he => perturbAt_const c he
  | var => exact fun he => perturbAt_var he
  | add e₁ e₂ ih₁ ih₂ =>
      intro a₀ g he
      cases he with
      | @add _ _ _ g₁ g₂ _ h₁ h₂ heq =>
          exact perturbAt_binop (fun u v z => u z + v z) (fun hu hv => hu.add hv)
            (fun hu hv => hu.add hv) (ElementaryExpr.logDepth_add e₁ e₂)
            (fun _ _ _ _ hz1 hz2 hzeq => .add hz1 hz2 hzeq) ih₁ ih₂ h₁ h₂ heq
  | sub e₁ e₂ ih₁ ih₂ =>
      intro a₀ g he
      cases he with
      | @sub _ _ _ g₁ g₂ _ h₁ h₂ heq =>
          exact perturbAt_binop (fun u v z => u z - v z) (fun hu hv => hu.sub hv)
            (fun hu hv => hu.sub hv) (ElementaryExpr.logDepth_sub e₁ e₂)
            (fun _ _ _ _ hz1 hz2 hzeq => .sub hz1 hz2 hzeq) ih₁ ih₂ h₁ h₂ heq
  | mul e₁ e₂ ih₁ ih₂ =>
      intro a₀ g he
      cases he with
      | @mul _ _ _ g₁ g₂ _ h₁ h₂ heq =>
          exact perturbAt_binop (fun u v z => u z * v z) (fun hu hv => hu.mul hv)
            (fun hu hv => hu.mul hv) (ElementaryExpr.logDepth_mul e₁ e₂)
            (fun _ _ _ _ hz1 hz2 hzeq => .mul hz1 hz2 hzeq) ih₁ ih₂ h₁ h₂ heq
  | div _ _ ih₁ ih₂ => exact fun he => perturbAt_div ih₁ ih₂ he
  | exp _ ih₁ => exact fun he => perturbAt_exp ih₁ he
  | log _ ih₁ => exact fun he => perturbAt_log ih₁ he

private theorem exists_uniform_ball_subset_of_loops
    {U : Set ℂ} (hU : IsOpen U) {a₀ : ℂ} (_ha₀ : a₀ ∈ U) {r : ℝ} (hr : 0 < r)
    (_hball : Metric.ball a₀ r ⊆ U) {N : ℕ} (α : Fin N → Path a₀ a₀) (hα : ∀ i t, α i t ∈ U) :
    ∃ ε_U > 0, ε_U ≤ r ∧ ∀ (i : Fin N) (t : unitInterval), Metric.ball (α i t) ε_U ⊆ U := by
  have hloop : ∀ i : Fin N, ∃ εi > 0, ∀ t : unitInterval, Metric.ball (α i t) εi ⊆ U := by
    intro i
    have hcov : ∀ t : unitInterval, ∃ δt > 0, Metric.ball (α i t) (2 * δt) ⊆ U := by
      intro t
      obtain ⟨δt, hδt, hsub⟩ := Metric.isOpen_iff.mp hU (α i t) (hα i t)
      exact ⟨δt / 2, half_pos hδt,
        by simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsub⟩
    choose δt hδt hδt_sub using hcov
    obtain ⟨T, _, hTcov⟩ := isCompact_univ.elim_nhds_subcover
      (fun t : unitInterval => (α i) ⁻¹' Metric.ball (α i t) (δt t))
      (fun t _ => (Metric.isOpen_ball.preimage (α i).continuous).mem_nhds
        (Metric.mem_ball_self (hδt t)))
    have hTne : T.Nonempty := by
      obtain ⟨t, htT, _⟩ := Set.mem_iUnion₂.mp (hTcov (Set.mem_univ (0 : unitInterval)))
      exact ⟨t, htT⟩
    refine ⟨T.inf' hTne δt, (Finset.lt_inf'_iff hTne).mpr fun t _ => hδt t, fun s z hz => ?_⟩
    obtain ⟨t, htT, hs⟩ := Set.mem_iUnion₂.mp (hTcov (Set.mem_univ s))
    have hs' : dist (α i s) (α i t) < δt t := Metric.mem_ball.mp (Set.mem_preimage.mp hs)
    apply hδt_sub t
    rw [Metric.mem_ball] at hz ⊢
    have hle : T.inf' hTne δt ≤ δt t := Finset.inf'_le δt htT
    linarith [dist_triangle z (α i s) (α i t)]
  choose εi hεi hεi_sub using hloop
  by_cases hN : N = 0
  · subst hN
    exact ⟨r, hr, le_rfl, fun i => Fin.elim0 i⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let i₀ : Fin N := ⟨0, hNpos⟩
    refine ⟨min r (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ εi),
      lt_min hr ((Finset.lt_inf'_iff ⟨i₀, Finset.mem_univ i₀⟩).mpr fun i _ => hεi i),
      min_le_left _ _, fun i t => ?_⟩
    exact (Metric.ball_subset_ball
      (le_trans (min_le_right _ _) (Finset.inf'_le εi (Finset.mem_univ i)))).trans (hεi_sub i t)

/-- **Khovanskii Topological Galois Perturbation & Fixation Theorem**:
Given an open set `U ⊆ ℂ`, `a₀ ∈ U` with `Metric.ball a₀ r ⊆ U`, `ε > 0`, an elementary germ
`he : ElementaryGermAt e a₀ g`, a tuple of loops `α : Fin N → Path a₀ a₀` in `U`, and a word
length bound `L`, there exist a perturbed basepoint `a₀' ∈ Metric.ball a₀ r` (hence `a₀' ∈ U`),
a path `p` in `↥U` from `a₀` to `a₀'`, and perturbed loops `α' : Fin N → Path a₀' a₀'` in `U` such
that:
1. `∀ i t, dist (α' i t) (α i t) < ε`;
2. in `↥U`, each `α' i` is path-homotopic to `p.symm.trans ((α i).trans p)`;
3. `ElementaryGermAt e a₀' g`;
4. `g` continues analytically along `evalLoopWord α' w` for every word `w` of length `≤ L`;
5. `g` is fixed by `evalLoopWord α' (subIterCommWord k f)` for every `k ≥ e.logDepth` with
   `4 ^ k ≤ L` and every substitution `f : Fin (2 ^ k) → Fin N`. -/
theorem ElementaryGermAt.exists_perturbation_continuesTo_self
    {U : Set ℂ} (hU : IsOpen U) {a₀ : ℂ} (ha₀ : a₀ ∈ U)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball a₀ r ⊆ U)
    {ε : ℝ} (hε : 0 < ε)
    {e : ElementaryExpr} {g : ℂ → ℂ} (he : ElementaryGermAt e a₀ g)
    {N : ℕ} (α : Fin N → Path a₀ a₀) (hα : ∀ i t, α i t ∈ U)
    (L : ℕ) :
    ∃ a₀' ∈ Metric.ball a₀ r, ∃ ha₀' : a₀' ∈ U,
      ∃ p : Path (⟨a₀, ha₀⟩ : ↥U) ⟨a₀', ha₀'⟩,
      ∃ α' : Fin N → Path a₀' a₀', ∃ hα' : ∀ i t, α' i t ∈ U,
        (∀ i t, dist (α' i t) (α i t) < ε) ∧
        (∀ i, Path.Homotopic ((α' i).codRestrict (hα' i))
          (p.symm.trans (((α i).codRestrict (hα i)).trans p))) ∧
        ElementaryGermAt e a₀' g ∧
        (∀ w : LoopWord N, w.length ≤ L →
          TauCeti.ContinuesAlong g (evalLoopWord α' w)) ∧
        (∀ k : ℕ, e.logDepth ≤ k → 4 ^ k ≤ L →
          ∀ f : Fin (2 ^ k) → Fin N,
            ContinuesTo g g (evalLoopWord α' (subIterCommWord k f))) := by
  obtain ⟨ε_U, hε_U, hε_Ur, hball_U⟩ :=
    exists_uniform_ball_subset_of_loops hU ha₀ hr hball α hα
  obtain ⟨a₀', ha₀'_ball, α', hα'_dist, he', hcont, hfix⟩ :=
    exists_complex_perturbation_continuesTo_self e he hε_U (lt_min hε hε_U) α L
  have ha₀'_r : a₀' ∈ Metric.ball a₀ r := Metric.ball_subset_ball hε_Ur ha₀'_ball
  have ha₀'_U : a₀' ∈ U := hball ha₀'_r
  have hα'_U : ∀ i t, α' i t ∈ U := fun i t =>
    hball_U i t (lt_of_lt_of_le (hα'_dist i t) (min_le_right _ _))
  have hp_mem : ∀ s : unitInterval, segPath a₀ a₀' s ∈ U := fun s => by
    apply hball
    have hconv := convex_ball a₀ r (Metric.mem_ball_self hr) ha₀'_r
      (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
    simpa only [segPath_apply, Complex.real_smul] using hconv
  let p : Path (⟨a₀, ha₀⟩ : ↥U) ⟨a₀', ha₀'_U⟩ := (segPath a₀ a₀').codRestrict hp_mem
  refine ⟨a₀', ha₀'_r, ha₀'_U, p, α', hα'_U,
    fun i t => lt_of_lt_of_le (hα'_dist i t) (min_le_left _ _), fun i => ?_, he', hcont, hfix⟩
  exact homotopic_codRestrict_of_dist_lt (α i) (α' i) (hα i) (hα'_U i)
    (fun t => lt_of_lt_of_le (hα'_dist i t) (min_le_right _ _)) (hball_U i)

/-- **Khovanskii Iterated-Commutator Fixation Corollary (General Substitution)**:
For any open `U ⊆ ℂ`, `a₀ ∈ U`, elementary germ `he : ElementaryGermAt e a₀ g`, and loops
`α : Fin N → Path a₀ a₀` in `U`, there exist a perturbed basepoint `a₀' ∈ U`, a path `p` in `↥U`
from `a₀` to `a₀'`, and perturbed loops `α' : Fin N → Path a₀' a₀'` in `U` conjugate to `α` via `p`
such that `g` is fixed by `evalLoopWord α' (subIterCommWord e.logDepth f)` for every substitution
`f : Fin (2 ^ e.logDepth) → Fin N`. -/
theorem ElementaryGermAt.exists_perturbation_fixes_subIterCommWord
    {U : Set ℂ} (hU : IsOpen U) {a₀ : ℂ} (ha₀ : a₀ ∈ U)
    {e : ElementaryExpr} {g : ℂ → ℂ} (he : ElementaryGermAt e a₀ g)
    {N : ℕ} (α : Fin N → Path a₀ a₀) (hα : ∀ i t, α i t ∈ U) :
    ∃ a₀' : ℂ, ∃ ha₀' : a₀' ∈ U,
      ∃ p : Path (⟨a₀, ha₀⟩ : ↥U) ⟨a₀', ha₀'⟩,
      ∃ α' : Fin N → Path a₀' a₀', ∃ hα' : ∀ i t, α' i t ∈ U,
        (∀ i, Path.Homotopic ((α' i).codRestrict (hα' i))
          (p.symm.trans (((α i).codRestrict (hα i)).trans p))) ∧
        ElementaryGermAt e a₀' g ∧
        ∀ f : Fin (2 ^ e.logDepth) → Fin N,
          ContinuesTo g g (evalLoopWord α' (subIterCommWord e.logDepth f)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a₀ ha₀
  obtain ⟨_, _, ha₀'_U, p, α', hα'_U, _, hhom, he', _, hfix⟩ :=
    he.exists_perturbation_continuesTo_self hU ha₀ hr hball one_pos α hα (4 ^ e.logDepth)
  exact ⟨_, ha₀'_U, p, α', hα'_U, hhom, he', fun f => hfix e.logDepth le_rfl le_rfl f⟩

/-- **Khovanskii Iterated-Commutator Fixation Corollary (Canonical Word)**:
Specialized to `N = 2 ^ e.logDepth` and `f = id`: an arbitrarily small basepoint-changing
perturbation `(a₀', α')` in `U` (conjugating `α` by a path `p` in `↥U`) fixes `g` along
`evalLoopWord α' (iterCommWord e.logDepth)`. -/
theorem ElementaryGermAt.exists_perturbation_fixes_iterCommWord
    {U : Set ℂ} (hU : IsOpen U) {a₀ : ℂ} (ha₀ : a₀ ∈ U)
    {e : ElementaryExpr} {g : ℂ → ℂ} (he : ElementaryGermAt e a₀ g)
    (α : Fin (2 ^ e.logDepth) → Path a₀ a₀) (hα : ∀ i t, α i t ∈ U) :
    ∃ a₀' : ℂ, ∃ ha₀' : a₀' ∈ U,
      ∃ p : Path (⟨a₀, ha₀⟩ : ↥U) ⟨a₀', ha₀'⟩,
      ∃ α' : Fin (2 ^ e.logDepth) → Path a₀' a₀', ∃ hα' : ∀ i t, α' i t ∈ U,
        (∀ i, Path.Homotopic ((α' i).codRestrict (hα' i))
          (p.symm.trans (((α i).codRestrict (hα i)).trans p))) ∧
        ElementaryGermAt e a₀' g ∧
        ContinuesTo g g (evalLoopWord α' (iterCommWord e.logDepth)) := by
  obtain ⟨a₀', ha₀'_U, p, α', hα'_U, hhom, he', hfix⟩ :=
    he.exists_perturbation_fixes_subIterCommWord hU ha₀ α hα
  exact ⟨a₀', ha₀'_U, p, α', hα'_U, hhom, he',
    by simpa only [subIterCommWord_id] using hfix id⟩

/-- Variant of `ElementaryGermAt.exists_perturbation_continuesTo_self` that additionally records
that the conjugating basepoint path `p` remains inside `Metric.ball a₀ r`. -/
theorem ElementaryGermAt.exists_perturbation_continuesTo_self_ball
    {U : Set ℂ} (hU : IsOpen U) {a₀ : ℂ} (ha₀ : a₀ ∈ U)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball a₀ r ⊆ U)
    {ε : ℝ} (hε : 0 < ε)
    {e : ElementaryExpr} {g : ℂ → ℂ} (he : ElementaryGermAt e a₀ g)
    {N : ℕ} (α : Fin N → Path a₀ a₀) (hα : ∀ i t, α i t ∈ U)
    (L : ℕ) :
    ∃ a₀' ∈ Metric.ball a₀ r, ∃ ha₀' : a₀' ∈ U,
      ∃ p : Path (⟨a₀, ha₀⟩ : ↥U) ⟨a₀', ha₀'⟩,
      ∃ α' : Fin N → Path a₀' a₀', ∃ hα' : ∀ i t, α' i t ∈ U,
        (∀ s : unitInterval, (p s : ℂ) ∈ Metric.ball a₀ r) ∧
        (∀ i t, dist (α' i t) (α i t) < ε) ∧
        (∀ i, Path.Homotopic ((α' i).codRestrict (hα' i))
          (p.symm.trans (((α i).codRestrict (hα i)).trans p))) ∧
        ElementaryGermAt e a₀' g ∧
        (∀ w : LoopWord N, w.length ≤ L →
          TauCeti.ContinuesAlong g (evalLoopWord α' w)) ∧
        (∀ k : ℕ, e.logDepth ≤ k → 4 ^ k ≤ L →
          ∀ f : Fin (2 ^ k) → Fin N,
            ContinuesTo g g (evalLoopWord α' (subIterCommWord k f))) := by
  obtain ⟨ε_U, hε_U, hε_Ur, hball_U⟩ :=
    exists_uniform_ball_subset_of_loops hU ha₀ hr hball α hα
  obtain ⟨a₀', ha₀'_ball, α', hα'_dist, he', hcont, hfix⟩ :=
    exists_complex_perturbation_continuesTo_self e he hε_U (lt_min hε hε_U) α L
  have ha₀'_r : a₀' ∈ Metric.ball a₀ r := Metric.ball_subset_ball hε_Ur ha₀'_ball
  have ha₀'_U : a₀' ∈ U := hball ha₀'_r
  have hα'_U : ∀ i t, α' i t ∈ U := fun i t =>
    hball_U i t (lt_of_lt_of_le (hα'_dist i t) (min_le_right _ _))
  have hp_ball : ∀ s : unitInterval, segPath a₀ a₀' s ∈ Metric.ball a₀ r := fun s => by
    have hconv := convex_ball a₀ r (Metric.mem_ball_self hr) ha₀'_r
      (sub_nonneg.mpr s.2.2) s.2.1 (by ring)
    simpa only [segPath_apply, Complex.real_smul] using hconv
  have hp_mem : ∀ s : unitInterval, segPath a₀ a₀' s ∈ U := fun s => hball (hp_ball s)
  let p : Path (⟨a₀, ha₀⟩ : ↥U) ⟨a₀', ha₀'_U⟩ := (segPath a₀ a₀').codRestrict hp_mem
  refine ⟨a₀', ha₀'_r, ha₀'_U, p, α', hα'_U,
    fun s => by simpa only [p, Path.codRestrict_coe] using hp_ball s,
    fun i t => lt_of_lt_of_le (hα'_dist i t) (min_le_left _ _), fun i => ?_, he', hcont, hfix⟩
  exact homotopic_codRestrict_of_dist_lt (α i) (α' i) (hα i) (hα'_U i)
    (fun t => lt_of_lt_of_le (hα'_dist i t) (min_le_right _ _)) (hball_U i)

end Papers.arxiv_2312_02174

end
