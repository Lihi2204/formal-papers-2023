module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvador Pineda, Juan Miguel Morales,
   Álvaro Porras, Concepción Domínguez, "Tight Big-Ms for Optimal Transmission Switching",
   arXiv:2306.02784, https://arxiv.org/abs/2306.02784v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02784.Algorithm

/-!
# Iterative Monotonicity and Method Dominance for Bound Tightening

This module establishes iterative tightening monotonicity (Sections III-A, III-C, and IV) and the
method dominance lattice comparing `SP-OC`, `SP-RC`, `BT-OC`, and `BT-RC` from Pineda, Morales,
Porras, and Domínguez (`arXiv:2306.02784v2`) under standard Lean axioms:
1. Stationarity of `SP-OC` (`spOC_iter_eq`), antitonicity of Algorithm 1 (`algStep_le_self`,
   `algIter_antitone`), and sequential Gauss–Seidel sweep tightening (`seqBLSweep_le_self`,
   `seqBMSweep_le_self`).
2. Pointwise dominance `btRC ≤ spRC ≤ spOC` and `btRC ≤ btOC ≤ spOC` (`btRC_le_spRC`,
   `btRC_le_btOC`, `btOC_le_spOC`, `spRC_le_spOC`) and average relative range inequalities.

## Main declarations

- `spOC_iter_eq`, `algStep_le_self`, `algIter_antitone`, `relaxedSet_mono_switchable`.
- `btRC_le_spRC`, `btRC_le_btOC`, `btOC_le_spOC`, `spRC_le_spOC`.
- `btRC_avgRelBigMRange_le_spRC`, `btRC_avgRelBigMRange_le_btOC`,
  `btRC_avgRelCapRange_le_spRC`, `btRC_avgRelCapRange_le_btOC`.
- `blUpdateEdge_le_self_of_nonempty`, `bmUpdateEdge_le_self_of_nonempty`,
  `seqBLSweep_le_self`, `seqBMSweep_le_self`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2306.02784v2`):
- Section III-A & III-C (`SP-OC`, `SP-RC`, `BT-OC`, `BT-RC`, Tables I–II): `spOC_iter_eq`,
  `algStep_le_self`, `algIter_antitone`, `btRC_le_spRC`, `btRC_le_btOC`, `btOC_le_spOC`,
  `spRC_le_spOC`, `btRC_avgRelBigMRange_le_spRC`, `btRC_avgRelBigMRange_le_btOC`,
  `btRC_avgRelCapRange_le_spRC`, `btRC_avgRelCapRange_le_btOC`.
- Section IV (sequential sweeps): `blUpdateEdge_le_self_of_nonempty`,
  `bmUpdateEdge_le_self_of_nonempty`, `seqBLSweep_le_self`, `seqBMSweep_le_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02784

open scoped BigOperators

section MonotonicityAndDominance

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private lemma bmUpdate_eq_zero_of_not_switchable {G : PowerGrid V E} (F M : DirectionalCap E)
    (cBar : ℝ) {e : E} (he : e ∉ G.switchable) :
    (bmUpdate G F M cBar).fwd e = 0 ∧ (bmUpdate G F M cBar).bwd e = 0 := by
  have hemp : relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar = ∅ := by
    ext pt
    simp only [Set.mem_inter_iff, mem_relaxedSet_iff, mem_switchOffSet_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨hrel, hx0⟩ _
    have hx1 := ((isRelaxedSwitch_def G pt.x).mp hrel.2.2).2 e he
    linarith
  simp [bmUpdate_fwd, bmUpdate_bwd, hemp]

/-- `SP-OC` is stationary across all iterations: `(F^K, M^K) = (G.cap, 𝒮𝒫(G.cap))`. -/
theorem spOC_iter_eq (G : PowerGrid V E) (cBar : ℝ) (K : ℕ) :
    algIter G cBar .spOC K = algInit G := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [algIter_succ, ih]
      simp only [algStep_spOC, Prod.ext_iff, algInit_fst, algInit_snd, and_self]

/-- If a point `pt ∈ relaxedSet G F M ∩ costSet G cBar` exists, then `spBounds` is monotone on
`blUpdate G F M cBar ≤ F'` because non-switchable lines satisfy the tightened flow bounds at `pt`
and setting `x_e = 0` on switchable lines yields a core-feasible witness on the non-switchable
subgraph. -/
private lemma spBounds_blUpdate_mono {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M F' : DirectionalCap E} {cBar : ℝ}
    {pt : SwitchingDispatch V E} (hrel : pt ∈ relaxedSet G F M) (hcost : pt ∈ costSet G cBar)
    (hF : blUpdate G F M cBar ≤ F') :
    spBounds G (blUpdate G F M cBar) ≤ spBounds G F' := by
  have hc := (satisfiesCoreConstraints_def G F pt).mp ((mem_relaxedSet_iff G F M pt).mp hrel).1
  have hb := fun e ↦ le_of_lt (G.susceptance_pos e)
  let x₀ : E → ℝ := fun e ↦ @ite _ (e ∈ G.switchable) (Classical.propDecidable _) 0 1
  let f₀ : E → ℝ := fun e ↦ @ite _ (e ∈ G.switchable) (Classical.propDecidable _) 0 (pt.f e)
  let p₀ : V → ℝ := fun n ↦
    G.load n + ((∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = n), f₀ e) -
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = n), f₀ e))
  let G' : PowerGrid V E :=
    { G with
      pMin := fun n ↦ min (G.pMin n) (p₀ n)
      pMax := fun n ↦ max (G.pMax n) (p₀ n)
      pMin_le_pMax := fun n ↦ (min_le_left _ _).trans
        ((G.pMin_le_pMax n).trans (le_max_left _ _)) }
  have hgraph : G'.nonSwitchableGraph = G.nonSwitchableGraph := by
    ext u v
    simp [nonSwitchableGraph_adj, G']
  have hconn' : G'.nonSwitchableGraph.Connected := hgraph ▸ hconn
  let pt₀ : SwitchingDispatch V E :=
    { p := p₀, theta := pt.theta, f := f₀, x := x₀ }
  have hcore₀ : SatisfiesCoreConstraints G' (blUpdate G F M cBar) pt₀ := by
    refine (satisfiesCoreConstraints_def G' (blUpdate G F M cBar) pt₀).mpr
      ⟨fun e he ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, hc.2.2.2.2.2⟩
    · have hf0 : pt₀.f e = pt.f e := by
        dsimp only [pt₀, f₀]
        exact ite_eq_right he
      rw [hf0]
      exact hc.1 e he
    · dsimp only [G', pt₀, p₀]
      ring
    · dsimp only [G', pt₀]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    · have hx0 : pt₀.x e = 0 := by
        dsimp only [pt₀, x₀]
        exact ite_eq_left he
      have hf0 : pt₀.f e = 0 := by
        dsimp only [pt₀, f₀]
        exact ite_eq_left he
      rw [hx0, hf0]
      simp
    · have hf0 : pt₀.f e = pt.f e := by
        dsimp only [pt₀, f₀]
        exact ite_eq_right he
      rw [hf0]
      have hmem : pt ∈ relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar :=
        ⟨⟨hrel, (mem_switchOnSet_iff G e pt).mpr fun h ↦ False.elim (he h)⟩, hcost⟩
      have hf_eq := hc.1 e he
      have h1 : G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) ≤
          (blUpdate G F M cBar).fwd e := by
        rw [blUpdate_fwd]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_blUpdate_fwd hconn F M e cBar) ⟨pt, hmem, rfl⟩) (hb e)
      have h2 : G.susceptance e * (pt.theta (G.dst e) - pt.theta (G.src e)) ≤
          (blUpdate G F M cBar).bwd e := by
        rw [blUpdate_bwd]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_blUpdate_bwd hconn F M e cBar) ⟨pt, hmem, rfl⟩) (hb e)
      exact ⟨by linarith [hf_eq, h2], by linarith [hf_eq, h1]⟩
  have hsp_eq : ∀ H : DirectionalCap E, spBounds G' H = spBounds G H := by
    intro H
    have hwalk : ∀ {u v : V} (w : DirectedLineWalk G u v),
        ∃ w' : DirectedLineWalk G' u v, walkCost G' H w' = walkCost G H w := by
      intro u v w
      induction w with
      | nil u => exact ⟨.nil u, by simp⟩
      | consFwd e he hs hd rest ih =>
          obtain ⟨w', hw'⟩ := ih
          exact ⟨.consFwd e he hs hd w', by simp [G', hw']⟩
      | consBwd e he hd hs rest ih =>
          obtain ⟨w', hw'⟩ := ih
          exact ⟨.consBwd e he hd hs w', by simp [G', hw']⟩
    have hwalk' : ∀ {u v : V} (w : DirectedLineWalk G' u v),
        ∃ w' : DirectedLineWalk G u v, walkCost G H w' = walkCost G' H w := by
      intro u v w
      induction w with
      | nil u => exact ⟨.nil u, by simp⟩
      | consFwd e he hs hd rest ih =>
          obtain ⟨w', hw'⟩ := ih
          exact ⟨.consFwd e he hs hd w', by simp [G', hw']⟩
      | consBwd e he hd hs rest ih =>
          obtain ⟨w', hw'⟩ := ih
          exact ⟨.consBwd e he hd hs w', by simp [G', hw']⟩
    have hset : ∀ u v : V,
        Set.range (walkCost G' H (u := u) (v := v)) =
          Set.range (walkCost G H (u := u) (v := v)) := by
      intro u v
      ext r
      simp only [Set.mem_range]
      exact ⟨fun ⟨w, hw⟩ ↦ let ⟨w', hw'⟩ := hwalk' w; ⟨w', hw'.trans hw⟩,
             fun ⟨w, hw⟩ ↦ let ⟨w', hw'⟩ := hwalk w; ⟨w', hw'.trans hw⟩⟩
    ext e <;> simp [spBounds_fwd, spBounds_bwd, shortestPathDist_def, G', hset]
  rw [← hsp_eq, ← hsp_eq F']
  exact spBounds_mono_of_core hconn' hcore₀ hF

/-- One-step contraction of `algStep` for all four variants when `(F, M)` dominates its successor
and slice nonemptiness holds at the tightened state. -/
theorem algStep_le_self {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ) (v : TighteningVariant)
    {F M : DirectionalCap E}
    (hoff : ∀ e ∈ G.switchable,
      (relaxedSet G (algStep G cBar v (F, M)).1 (algStep G cBar v (F, M)).2 ∩
        switchOffSet G e ∩ costSet G cBar).Nonempty)
    (hon : ∀ e : E,
      (relaxedSet G (algStep G cBar v (F, M)).1 (algStep G cBar v (F, M)).2 ∩
        switchOnSet G e ∩ costSet G cBar).Nonempty)
    (hstep : algStep G cBar v (F, M) ≤ (F, M)) :
    algStep G cBar v (algStep G cBar v (F, M)) ≤ algStep G cBar v (F, M) := by
  cases v with
  | spOC =>
      simp only [algStep_spOC] at hstep ⊢
      exact ⟨le_rfl, le_rfl⟩
  | btOC =>
      simp only [algStep_btOC] at hoff hstep ⊢
      refine ⟨le_rfl, ⟨fun e ↦ ?_, fun e ↦ ?_⟩⟩
      · by_cases he : e ∈ G.switchable
        · exact (bmUpdate_mono_at hconn le_rfl hstep.2 le_rfl e (hoff e he)).1
        · rw [(bmUpdate_eq_zero_of_not_switchable _ _ _ he).1,
            (bmUpdate_eq_zero_of_not_switchable _ _ _ he).1]
      · by_cases he : e ∈ G.switchable
        · exact (bmUpdate_mono_at hconn le_rfl hstep.2 le_rfl e (hoff e he)).2
        · rw [(bmUpdate_eq_zero_of_not_switchable _ _ _ he).2,
            (bmUpdate_eq_zero_of_not_switchable _ _ _ he).2]
  | spRC =>
      simp only [algStep_spRC] at hon hstep ⊢
      have hF2 : blUpdate G (blUpdate G F M cBar) (spBounds G (blUpdate G F M cBar)) cBar ≤
          blUpdate G F M cBar :=
        ⟨fun e ↦ (blUpdate_mono_at hconn hstep.1 hstep.2 le_rfl e (hon e)).1,
         fun e ↦ (blUpdate_mono_at hconn hstep.1 hstep.2 le_rfl e (hon e)).2⟩
      by_cases hE : Nonempty E
      · rcases hE with ⟨e₀⟩
        rcases hon e₀ with ⟨pt, hpt⟩
        exact ⟨hF2, spBounds_blUpdate_mono hconn hpt.1.1 hpt.2 hF2⟩
      · exact ⟨hF2, ⟨fun e ↦ False.elim (hE ⟨e⟩), fun e ↦ False.elim (hE ⟨e⟩)⟩⟩
  | btRC =>
      simp only [algStep_btRC] at hoff hon hstep ⊢
      refine ⟨⟨fun e ↦ (blUpdate_mono_at hconn hstep.1 hstep.2 le_rfl e (hon e)).1,
               fun e ↦ (blUpdate_mono_at hconn hstep.1 hstep.2 le_rfl e (hon e)).2⟩,
              ⟨fun e ↦ ?_, fun e ↦ ?_⟩⟩
      · by_cases he : e ∈ G.switchable
        · exact (bmUpdate_mono_at hconn hstep.1 hstep.2 le_rfl e (hoff e he)).1
        · rw [(bmUpdate_eq_zero_of_not_switchable _ _ _ he).1,
            (bmUpdate_eq_zero_of_not_switchable _ _ _ he).1]
      · by_cases he : e ∈ G.switchable
        · exact (bmUpdate_mono_at hconn hstep.1 hstep.2 le_rfl e (hoff e he)).2
        · rw [(bmUpdate_eq_zero_of_not_switchable _ _ _ he).2,
            (bmUpdate_eq_zero_of_not_switchable _ _ _ he).2]

/-- Iterative monotonicity (Section III-A & III-C): when every iteration's off-state and
on-state cost slices are nonempty, increasing the iteration count `k₁ ≤ k₂` monotonically
tightens both line capacities `F^k` and big-M constants `M^k` for all four variants. -/
theorem algIter_antitone {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ) (v : TighteningVariant)
    (hoff : ∀ k : ℕ, ∀ e ∈ G.switchable,
      (relaxedSet G (algIter G cBar v k).1 (algIter G cBar v k).2 ∩
        switchOffSet G e ∩ costSet G cBar).Nonempty)
    (hon : ∀ k : ℕ, ∀ e : E,
      (relaxedSet G (algIter G cBar v k).1 (algIter G cBar v k).2 ∩
        switchOnSet G e ∩ costSet G cBar).Nonempty)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    algIter G cBar v k₂ ≤ algIter G cBar v k₁ := by
  have hstep1 : ∀ k : ℕ, algIter G cBar v (k + 1) ≤ algIter G cBar v k := by
    intro k
    induction k with
    | zero =>
        rw [algIter_succ, algIter_zero]
        cases v with
        | spOC =>
            simp only [algStep_spOC]
            exact ⟨le_rfl, by simp only [algInit_fst, algInit_snd, le_rfl]⟩
        | btOC =>
            simp only [algStep_btOC]
            refine ⟨by rw [algInit_fst], ?_⟩
            rw [algInit_fst, algInit_snd]
            exact bmUpdate_le_spBounds_of_nonneg hconn G.cap_nonneg (spBounds G G.cap) cBar
        | spRC =>
            simp only [algStep_spRC]
            have hF1 := blUpdate_le_of_le (G := G) (le_rfl : G.cap ≤ G.cap) G.cap_nonneg
              (spBounds G G.cap) cBar
            refine ⟨by rw [algInit_fst, algInit_snd]; exact hF1, ?_⟩
            rw [algInit_fst, algInit_snd]
            by_cases hE : Nonempty E
            · rcases hE with ⟨e₀⟩
              have hon0 := hon 0 e₀
              rw [algIter_zero, algInit_fst, algInit_snd] at hon0
              rcases hon0 with ⟨pt, hpt⟩
              exact spBounds_blUpdate_mono hconn hpt.1.1 hpt.2 hF1
            · exact ⟨fun e ↦ False.elim (hE ⟨e⟩), fun e ↦ False.elim (hE ⟨e⟩)⟩
        | btRC =>
            simp only [algStep_btRC]
            refine ⟨by rw [algInit_fst, algInit_snd]
                       exact blUpdate_le_of_le (G := G) (le_rfl : G.cap ≤ G.cap) G.cap_nonneg
                         (spBounds G G.cap) cBar,
                    by rw [algInit_fst, algInit_snd]
                       exact bmUpdate_le_spBounds_of_nonneg hconn G.cap_nonneg
                         (spBounds G G.cap) cBar⟩
    | succ k ih =>
        have hoff' : ∀ e ∈ G.switchable,
            (relaxedSet G (algStep G cBar v (algIter G cBar v k)).1
              (algStep G cBar v (algIter G cBar v k)).2 ∩
              switchOffSet G e ∩ costSet G cBar).Nonempty := by
          simpa only [← algIter_succ] using hoff (k + 1)
        have hon' : ∀ e : E,
            (relaxedSet G (algStep G cBar v (algIter G cBar v k)).1
              (algStep G cBar v (algIter G cBar v k)).2 ∩
              switchOnSet G e ∩ costSet G cBar).Nonempty := by
          simpa only [← algIter_succ] using hon (k + 1)
        have ih' : algStep G cBar v (algIter G cBar v k) ≤ algIter G cBar v k := by
          simpa only [algIter_succ] using ih
        have hpair : algIter G cBar v k = ((algIter G cBar v k).1, (algIter G cBar v k).2) := rfl
        rw [algIter_succ, algIter_succ, hpair]
        exact algStep_le_self hconn cBar v hoff' hon' ih'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc]
      exact le_trans (hstep1 (k₁ + d)) ih

/-- `relaxedSet G F M` depends on `M` solely on `G.switchable`, so monotonicity holds whenever
`F₁ ≤ F₂` everywhere and `M₁ ≤ M₂` on `G.switchable`. -/
lemma relaxedSet_mono_switchable {G : PowerGrid V E} {F₁ F₂ M₁ M₂ : DirectionalCap E}
    (hF : F₁ ≤ F₂)
    (hM : ∀ e ∈ G.switchable, M₁.fwd e ≤ M₂.fwd e ∧ M₁.bwd e ≤ M₂.bwd e) :
    relaxedSet G F₁ M₁ ⊆ relaxedSet G F₂ M₂ := by
  let M₂' : DirectionalCap E :=
    { fwd := fun e ↦ @ite _ (e ∈ G.switchable) (Classical.propDecidable _) (M₂.fwd e) (M₁.fwd e)
      bwd := fun e ↦ @ite _ (e ∈ G.switchable) (Classical.propDecidable _) (M₂.bwd e) (M₁.bwd e) }
  have hM' : M₁ ≤ M₂' := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · dsimp only [M₂']
      by_cases he : e ∈ G.switchable
      · simp only [he, ↓reduceIte]
        exact (hM e he).1
      · simp only [he, ↓reduceIte]
        exact le_rfl
    · dsimp only [M₂']
      by_cases he : e ∈ G.switchable
      · simp only [he, ↓reduceIte]
        exact (hM e he).2
      · simp only [he, ↓reduceIte]
        exact le_rfl
  intro pt hpt
  have hpt' := relaxedSet_mono hF hM' hpt
  rw [mem_relaxedSet_iff] at hpt' ⊢
  rcases hpt' with ⟨hcore, hbm, hrx⟩
  refine ⟨hcore, (satisfiesBigM_def G M₂ pt).mpr fun e he ↦ ?_, hrx⟩
  have hbme := ((satisfiesBigM_def G M₂' pt).mp hbm) e he
  dsimp only [M₂'] at hbme
  simpa only [he, ↓reduceIte] using hbme

/-- Method dominance (`BT-RC ≤ SP-RC`, Section III-C): at every iteration `K`, `BT-RC(K)` yields
tighter line capacities across all lines `e : E` and tighter big-M bounds across all switchable
lines `e ∈ G.switchable` than `SP-RC(K)`. -/
theorem btRC_le_spRC {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ)
    (hoff : ∀ k : ℕ, ∀ e ∈ G.switchable,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOffSet G e ∩ costSet G cBar).Nonempty)
    (hon : ∀ k : ℕ, ∀ e : E,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOnSet G e ∩ costSet G cBar).Nonempty)
    (K : ℕ) :
    (algIter G cBar .btRC K).1 ≤ (algIter G cBar .spRC K).1 ∧
      ∀ e ∈ G.switchable,
        (algIter G cBar .btRC K).2.fwd e ≤ (algIter G cBar .spRC K).2.fwd e ∧
        (algIter G cBar .btRC K).2.bwd e ≤ (algIter G cBar .spRC K).2.bwd e := by
  induction K with
  | zero =>
      simp
  | succ k ih =>
      rcases ih with ⟨ihF, ihM⟩
      rw [algIter_succ, algIter_succ]
      simp only [algStep_btRC, algStep_spRC]
      let M_sp' : DirectionalCap E :=
        { fwd := fun e ↦ @ite _ (e ∈ G.switchable) (Classical.propDecidable _)
            ((algIter G cBar .spRC k).2.fwd e) ((algIter G cBar .btRC k).2.fwd e)
          bwd := fun e ↦ @ite _ (e ∈ G.switchable) (Classical.propDecidable _)
            ((algIter G cBar .spRC k).2.bwd e) ((algIter G cBar .btRC k).2.bwd e) }
      have hM_le : (algIter G cBar .btRC k).2 ≤ M_sp' := by
        refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
        · dsimp only [M_sp']
          by_cases he : e ∈ G.switchable
          · simp only [he, ↓reduceIte]
            exact (ihM e he).1
          · simp only [he, ↓reduceIte]
            exact le_rfl
        · dsimp only [M_sp']
          by_cases he : e ∈ G.switchable
          · simp only [he, ↓reduceIte]
            exact (ihM e he).2
          · simp only [he, ↓reduceIte]
            exact le_rfl
      have hrel_eq : relaxedSet G (algIter G cBar .spRC k).1 M_sp' =
          relaxedSet G (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 := by
        apply Set.Subset.antisymm
        · exact relaxedSet_mono_switchable le_rfl fun e he ↦ by
            dsimp only [M_sp']; simp [he]
        · exact relaxedSet_mono_switchable le_rfl fun e he ↦ by
            dsimp only [M_sp']; simp [he]
      have hbl_eq : blUpdate G (algIter G cBar .spRC k).1 M_sp' cBar =
          blUpdate G (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 cBar := by
        ext e <;> simp [hrel_eq]
      have hbm_eq : bmUpdate G (algIter G cBar .spRC k).1 M_sp' cBar =
          bmUpdate G (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 cBar := by
        ext e <;> simp [hrel_eq]
      have hF : blUpdate G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 cBar ≤
          blUpdate G (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 cBar := by
        rw [← hbl_eq]
        exact ⟨fun e ↦ (blUpdate_mono_at hconn ihF hM_le le_rfl e (hon k e)).1,
               fun e ↦ (blUpdate_mono_at hconn ihF hM_le le_rfl e (hon k e)).2⟩
      refine ⟨hF, fun e he ↦ ?_⟩
      have h1 := bmUpdate_mono_at hconn ihF hM_le le_rfl e (hoff k e he)
      rw [hbm_eq] at h1
      have hne_sp : (relaxedSet G (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 ∩
          switchOffSet G e ∩ costSet G cBar).Nonempty :=
        (hoff k e he).mono (Set.inter_subset_inter_left _
          (Set.inter_subset_inter_left _ (relaxedSet_mono_switchable ihF ihM)))
      have h2 := bmUpdate_le_spBounds_blUpdate_at hconn
        (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 cBar e hne_sp
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Method dominance (`BT-RC ≤ BT-OC`, Section III-C): reducing line capacities in `BT-RC` yields
tighter capacities and big-M bounds than `BT-OC` at every iteration `K`. -/
theorem btRC_le_btOC {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ)
    (hoff : ∀ k : ℕ, ∀ e ∈ G.switchable,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOffSet G e ∩ costSet G cBar).Nonempty)
    (K : ℕ) :
    algIter G cBar .btRC K ≤ algIter G cBar .btOC K := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [algIter_succ, algIter_succ]
      simp only [algStep_btRC, algStep_btOC]
      have hF_btOC : (algIter G cBar .btOC k).1 = G.cap := by
        clear ih
        induction k with
        | zero => simp only [algIter_zero, algInit_fst]
        | succ m ihm =>
            rw [algIter_succ]
            simp only [algStep_btOC]
            exact ihm
      have hFk : (algIter G cBar .btRC k).1 ≤ G.cap := hF_btOC ▸ ih.1
      refine ⟨?_, ⟨fun e ↦ ?_, fun e ↦ ?_⟩⟩
      · rw [hF_btOC]
        exact blUpdate_le_of_le hFk G.cap_nonneg (algIter G cBar .btRC k).2 cBar
      · by_cases he : e ∈ G.switchable
        · exact (bmUpdate_mono_at hconn ih.1 ih.2 le_rfl e (hoff k e he)).1
        · rw [(bmUpdate_eq_zero_of_not_switchable _ _ _ he).1,
            (bmUpdate_eq_zero_of_not_switchable _ _ _ he).1]
      · by_cases he : e ∈ G.switchable
        · exact (bmUpdate_mono_at hconn ih.1 ih.2 le_rfl e (hoff k e he)).2
        · rw [(bmUpdate_eq_zero_of_not_switchable _ _ _ he).2,
            (bmUpdate_eq_zero_of_not_switchable _ _ _ he).2]

/-- Method dominance (`BT-OC ≤ SP-OC`, Section III-C): cost-driven big-M tightening `BT-OC(K)`
produces tighter big-M bounds than the shortest-path benchmark `SP-OC` at every iteration `K`. -/
theorem btOC_le_spOC {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ) (K : ℕ) :
    algIter G cBar .btOC K ≤ algIter G cBar .spOC K := by
  rw [spOC_iter_eq]
  have hF : ∀ k : ℕ, (algIter G cBar .btOC k).1 = G.cap := by
    intro k
    induction k with
    | zero => simp only [algIter_zero, algInit_fst]
    | succ m ihm =>
        rw [algIter_succ]
        simp only [algStep_btOC]
        exact ihm
  refine ⟨by rw [algInit_fst]; exact le_of_eq (hF K), ?_⟩
  cases K with
  | zero => simp only [algIter_zero, le_rfl]
  | succ k =>
      rw [algIter_succ]
      simp only [algStep_btOC, algInit_snd, hF k]
      exact bmUpdate_le_spBounds_of_nonneg hconn G.cap_nonneg (algIter G cBar .btOC k).2 cBar

/-- Method dominance (`SP-RC ≤ SP-OC`, Section III-C): reducing line capacities in `SP-RC(K)`
yields tighter capacities and big-M bounds than `SP-OC` whenever `costSublevelMINLP G cBar` is
nonempty. -/
theorem spRC_le_spOC {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {cBar : ℝ}
    (hne : (costSublevelMINLP G cBar).Nonempty) (K : ℕ) :
    algIter G cBar .spRC K ≤ algIter G cBar .spOC K := by
  rw [spOC_iter_eq]
  have hpres := algIter_preserves_costSublevel hconn cBar .spRC K
  refine ⟨by rw [algInit_fst]; exact hpres.1, ?_⟩
  cases K with
  | zero => simp only [algIter_zero, le_rfl]
  | succ k =>
      rw [algIter_succ]
      simp only [algStep_spRC, algInit_snd]
      rcases hne with ⟨pt, hpt⟩
      have hcore := ((mem_relaxedSet_iff _ _ _ _).mp
        ((mem_mipFeasibleSet_iff _ _ _ _).mp (hpres.2 hpt)).1).1
      rw [algIter_succ, algStep_spRC] at hcore
      have hF1 : blUpdate G (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 cBar ≤ G.cap := by
        simpa only [algIter_succ, algStep_spRC] using hpres.1
      exact spBounds_mono_of_core hconn hcore hF1

/-- Average big-M range dominance `Δ^M(BT-RC(K)) ≤ Δ^M(SP-RC(K))` (Section III-C, Tables I–II). -/
theorem btRC_avgRelBigMRange_le_spRC {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ)
    (hoff : ∀ k : ℕ, ∀ e ∈ G.switchable,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOffSet G e ∩ costSet G cBar).Nonempty)
    (hon : ∀ k : ℕ, ∀ e : E,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOnSet G e ∩ costSet G cBar).Nonempty)
    (K : ℕ) :
    avgRelBigMRange G (algIter G cBar .btRC K).2 ≤
      avgRelBigMRange G (algIter G cBar .spRC K).2 := by
  have hM := (btRC_le_spRC hconn cBar hoff hon K).2
  simp only [avgRelBigMRange_def]
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun e he ↦ ?_) (Nat.cast_nonneg _)
  simp only [relBigMRange_apply]
  have hden : 0 ≤ 2 * (spBounds G G.cap).fwd e := by
    rw [spBounds_fwd]
    exact mul_nonneg (by norm_num) (mul_nonneg (le_of_lt (G.susceptance_pos e))
      (shortestPathDist_nonneg hconn G.cap_nonneg _ _))
  refine mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (hM e he).1 (hM e he).2) hden) (by norm_num)

/-- Average big-M range dominance `Δ^M(BT-RC(K)) ≤ Δ^M(BT-OC(K))` (Section III-C, Table I). -/
theorem btRC_avgRelBigMRange_le_btOC {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ)
    (hoff : ∀ k : ℕ, ∀ e ∈ G.switchable,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOffSet G e ∩ costSet G cBar).Nonempty)
    (K : ℕ) :
    avgRelBigMRange G (algIter G cBar .btRC K).2 ≤
      avgRelBigMRange G (algIter G cBar .btOC K).2 :=
  avgRelBigMRange_mono hconn (btRC_le_btOC hconn cBar hoff K).2

/-- Average line-capacity range dominance `Δ^L(BT-RC(K)) ≤ Δ^L(SP-RC(K))`
(Section III-C, Tables I–II). -/
theorem btRC_avgRelCapRange_le_spRC {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ)
    (hoff : ∀ k : ℕ, ∀ e ∈ G.switchable,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOffSet G e ∩ costSet G cBar).Nonempty)
    (hon : ∀ k : ℕ, ∀ e : E,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOnSet G e ∩ costSet G cBar).Nonempty)
    (K : ℕ) :
    avgRelCapRange G (algIter G cBar .btRC K).1 ≤
      avgRelCapRange G (algIter G cBar .spRC K).1 :=
  avgRelCapRange_mono G (btRC_le_spRC hconn cBar hoff hon K).1

/-- Average line-capacity range dominance `Δ^L(BT-RC(K)) ≤ Δ^L(BT-OC(K))`
(Section III-C, Table I). -/
theorem btRC_avgRelCapRange_le_btOC {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ)
    (hoff : ∀ k : ℕ, ∀ e ∈ G.switchable,
      (relaxedSet G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 ∩
        switchOffSet G e ∩ costSet G cBar).Nonempty)
    (K : ℕ) :
    avgRelCapRange G (algIter G cBar .btRC K).1 ≤
      avgRelCapRange G (algIter G cBar .btOC K).1 :=
  avgRelCapRange_mono G (btRC_le_btOC hconn cBar hoff K).1

/-- Single-edge update `blUpdateEdge` tightens `F` when its on-state slice is nonempty. -/
theorem blUpdateEdge_le_self_of_nonempty {G : PowerGrid V E} (F M : DirectionalCap E) (cBar : ℝ)
    (e₀ : E) (hne : (relaxedSet G F M ∩ switchOnSet G e₀ ∩ costSet G cBar).Nonempty) :
    blUpdateEdge G F M cBar e₀ ≤ F := by
  have hle := blUpdate_le_self_at F M cBar e₀ hne
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩ <;> by_cases he : e = e₀
  · simp only [he, blUpdateEdge_fwd_self, hle.1]
  · simp only [blUpdateEdge_fwd_of_ne _ _ _ _ he, le_rfl]
  · simp only [he, blUpdateEdge_bwd_self, hle.2]
  · simp only [blUpdateEdge_bwd_of_ne _ _ _ _ he, le_rfl]

/-- Single-edge update `bmUpdateEdge` tightens `M` when its off-state slice is nonempty. -/
theorem bmUpdateEdge_le_self_of_nonempty {G : PowerGrid V E} (F M : DirectionalCap E) (cBar : ℝ)
    (e₀ : E) (hne : (relaxedSet G F M ∩ switchOffSet G e₀ ∩ costSet G cBar).Nonempty) :
    bmUpdateEdge G F M cBar e₀ ≤ M := by
  have hb := G.susceptance_pos e₀
  have hbd : ∀ pt ∈ relaxedSet G F M ∩ switchOffSet G e₀ ∩ costSet G cBar,
      pt.theta (G.src e₀) - pt.theta (G.dst e₀) ≤ M.fwd e₀ / G.susceptance e₀ ∧
      pt.theta (G.dst e₀) - pt.theta (G.src e₀) ≤ M.bwd e₀ / G.susceptance e₀ := fun pt hpt ↦ by
    have hr := (mem_relaxedSet_iff G F M pt).mp hpt.1.1
    have he : e₀ ∈ G.switchable := by_contra fun h ↦ by
      linarith [((isRelaxedSwitch_def G pt.x).mp hr.2.2).2 e₀ h,
        (mem_switchOffSet_iff G e₀ pt).mp hpt.1.2]
    have hfl := ((satisfiesCoreConstraints_def G F pt).mp hr.1).2.2.2.1 e₀ he
    have hbm := ((satisfiesBigM_def G M pt).mp hr.2.1) e₀ he
    rw [(mem_switchOffSet_iff G e₀ pt).mp hpt.1.2] at hfl hbm
    exact ⟨(le_div_iff₀' hb).mpr (by linarith [hfl.1, hfl.2, hbm.1]),
      (le_div_iff₀' hb).mpr (by linarith [hfl.1, hfl.2, hbm.2])⟩
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩ <;> by_cases he : e = e₀
  · rw [he, bmUpdateEdge_fwd_self, bmUpdate_fwd, ← le_div_iff₀' hb]
    exact csSup_le (hne.image _) fun _ ⟨p, h, hp⟩ ↦ hp ▸ (hbd p h).1
  · simp only [bmUpdateEdge_fwd_of_ne _ _ _ _ he, le_rfl]
  · rw [he, bmUpdateEdge_bwd_self, bmUpdate_bwd, ← le_div_iff₀' hb]
    exact csSup_le (hne.image _) fun _ ⟨p, h, hp⟩ ↦ hp ▸ (hbd p h).2
  · simp only [bmUpdateEdge_bwd_of_ne _ _ _ _ he, le_rfl]

/-- Sequential capacity sweep `seqBLSweep` tightens `F` when each step's slice is nonempty. -/
theorem seqBLSweep_le_self {G : PowerGrid V E} {F M : DirectionalCap E} {cBar : ℝ} :
    ∀ (lines : List E), (∀ k : Fin lines.length,
      (relaxedSet G (seqBLSweep G F M cBar (lines.take k)) M ∩
        switchOnSet G lines[k] ∩ costSet G cBar).Nonempty) →
      seqBLSweep G F M cBar lines ≤ F
  | [], _ => by simp only [seqBLSweep_nil, le_rfl]
  | e :: rest, hne => by
      simp only [seqBLSweep_cons]
      refine (seqBLSweep_le_self rest fun k ↦ by
        simpa [seqBLSweep_cons] using hne ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).trans
          (blUpdateEdge_le_self_of_nonempty F M cBar e (by simpa using hne ⟨0, Nat.succ_pos _⟩))

/-- Sequential big-M sweep `seqBMSweep` tightens `M` when each step's slice is nonempty. -/
theorem seqBMSweep_le_self {G : PowerGrid V E} {F M : DirectionalCap E} {cBar : ℝ} :
    ∀ (lines : List E), (∀ k : Fin lines.length,
      (relaxedSet G F (seqBMSweep G F M cBar (lines.take k)) ∩
        switchOffSet G lines[k] ∩ costSet G cBar).Nonempty) →
      seqBMSweep G F M cBar lines ≤ M
  | [], _ => by simp only [seqBMSweep_nil, le_rfl]
  | e :: rest, hne => by
      simp only [seqBMSweep_cons]
      refine (seqBMSweep_le_self rest fun k ↦ by
        simpa [seqBMSweep_cons] using hne ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).trans
          (bmUpdateEdge_le_self_of_nonempty F M cBar e (by simpa using hne ⟨0, Nat.succ_pos _⟩))

end MonotonicityAndDominance

end Papers.arxiv_2306_02784
