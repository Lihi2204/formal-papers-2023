module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
public import Papers.arxiv_2305_01015.SpanningTree
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Time Continuous Collision-Free Schedule for Horizontal Operations (Theorem 8)

This module formalizes **Theorem 8 (`th:cccs:polynomial`, `arXiv:2305.01015`, Section 4,
lines 494–508)**: when all operations are horizontal (`ops.AllHorizontal`), continuous-time
**Collision-free Schedule** is decidable in `O(n)` unit-cost steps:

* `theorem8_simultaneous_iff`: `HasCollisionFreeSchedule ops ↔ ¬ HasCollision ops (fun _ => 0)`
  (executing all operations simultaneously at `t₀ = 0` is collision-free iff *some* continuous
  schedule is collision-free);
* `horizontalFreeAlg`: `O(n)` step-counted algorithm combining a DFS spanning-tree displacement
  potential, full-graph cycle consistency check, two-pass linear bucket sort on `[0, n - 1]²`,
  and linear consecutive row-gap verification;
* `theorem8_linear_alg`: exact correctness and `≤ 25 * S.n + 10` step bound for
  `horizontalFreeAlg`.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Total walk displacement and horizontal invariance -/

/-- Total integer displacement along a walk `p` when all operations complete (`progress = 1`). -/
@[expose] def walkTotalDelta {S : Shape} (ops : OpSystem S) :
    ∀ {u v : Fin S.n}, S.adj.Walk u v → ℤ × ℤ
  | _, _, .nil => (0, 0)
  | u, _, .cons (v := v) _ rest => vecAdd (ops.edgeDelta u v) (walkTotalDelta ops rest)

private theorem walkTotalDelta_eq_sum {S : Shape} (ops : OpSystem S) :
    ∀ {u v : Fin S.n} (p : S.adj.Walk u v),
      (walkTotalDelta ops p).1 = ∑ c : Fin ops.numCouplings, (ops.walkCouplingDelta c p).1 ∧
      (walkTotalDelta ops p).2 = ∑ c : Fin ops.numCouplings, (ops.walkCouplingDelta c p).2
  | _, _, .nil => by simp [walkTotalDelta]
  | u, _, .cons (v := v) _ rest => by
    rcases walkTotalDelta_eq_sum ops rest with ⟨ih1, ih2⟩
    rcases ops.sum_couplingEdgeDelta u v with ⟨hs1, hs2⟩
    simp only [walkTotalDelta, OpSystem.walkCouplingDelta_cons, vecAdd_fst, vecAdd_snd,
      Finset.sum_add_distrib]
    exact ⟨by rw [hs1, ih1], by rw [hs2, ih2]⟩

private theorem edgeDelta_snd_zero_of_allHorizontal {S : Shape} {ops : OpSystem S}
    (hH : ops.AllHorizontal) (u v : Fin S.n) : (ops.edgeDelta u v).2 = 0 := by
  rw [OpSystem.edgeDelta_eq]
  cases hop : ops.op u v with
  | none => rfl
  | some k =>
    have hy : (S.pos u).2 = (S.pos v).2 := hH u v (by simp [hop])
    cases k <;> dsimp only <;> omega

private theorem walkCouplingDelta_snd_zero_of_allHorizontal {S : Shape} {ops : OpSystem S}
    (hH : ops.AllHorizontal) (c : Fin ops.numCouplings) :
    ∀ {u v : Fin S.n} (p : S.adj.Walk u v), (ops.walkCouplingDelta c p).2 = 0
  | _, _, .nil => rfl
  | u, _, .cons (v := v) _ rest => by
    simp only [OpSystem.walkCouplingDelta_cons, OpSystem.couplingEdgeDelta_eq, vecAdd_snd]
    have ih := walkCouplingDelta_snd_zero_of_allHorizontal hH c rest
    rw [ih, add_zero]
    split_ifs
    · exact edgeDelta_snd_zero_of_allHorizontal hH u v
    · rfl

private theorem walkDisp_snd_zero_of_allHorizontal {S : Shape} {ops : OpSystem S}
    (hH : ops.AllHorizontal) (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    {u v : Fin S.n} (p : S.adj.Walk u v) : (walkDisp ops t₀ t p).2 = 0 := by
  rw [walkDisp_snd]
  apply Finset.sum_eq_zero
  intro c _
  rw [walkCouplingDelta_snd_zero_of_allHorizontal hH c p]
  simp

private theorem nodePosAt_snd_of_allHorizontal {S : Shape} {ops : OpSystem S}
    (hH : ops.AllHorizontal) (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (u₀ v : Fin S.n) :
    (nodePosAt ops t₀ t u₀ v).2 = ((S.pos v).2 : ℝ) := by
  rw [nodePosAt_eq_of_walk ops t₀ t hnc u₀ v (S.connected u₀ v).some,
    walkDisp_snd_zero_of_allHorizontal hH t₀ t, add_zero]

private theorem walkDisp_simultaneous {S : Shape} (ops : OpSystem S) (t : ℝ)
    {u v : Fin S.n} (p : S.adj.Walk u v) :
    walkDisp ops (fun _ => 0) t p =
      (progress 0 t * ((walkTotalDelta ops p).1 : ℝ),
       progress 0 t * ((walkTotalDelta ops p).2 : ℝ)) := by
  rcases walkTotalDelta_eq_sum ops p with ⟨h1, h2⟩
  refine Prod.ext ?_ ?_
  · rw [walkDisp_fst, ← Finset.mul_sum]; congr 1; rw [h1]; push_cast; rfl
  · rw [walkDisp_snd, ← Finset.mul_sum]; congr 1; rw [h2]; push_cast; rfl

private theorem walkDisp_all_done {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (T : ℝ) (hT : ∀ c, t₀ c + 1 ≤ T)
    {u v : Fin S.n} (p : S.adj.Walk u v) :
    walkDisp ops t₀ T p = (((walkTotalDelta ops p).1 : ℝ), ((walkTotalDelta ops p).2 : ℝ)) := by
  rcases walkTotalDelta_eq_sum ops p with ⟨h1, h2⟩
  refine Prod.ext ?_ ?_
  · rw [walkDisp_fst, h1]; push_cast
    exact Finset.sum_congr rfl fun c _ => by rw [progress_eq_one_of_le (hT c), one_mul]
  · rw [walkDisp_snd, h2]; push_cast
    exact Finset.sum_congr rfl fun c _ => by rw [progress_eq_one_of_le (hT c), one_mul]

private theorem walkDisp_all_zero {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (T : ℝ) (hT : ∀ c, T ≤ t₀ c)
    {u v : Fin S.n} (p : S.adj.Walk u v) :
    walkDisp ops t₀ T p = (0, 0) := by
  refine Prod.ext ?_ ?_
  · rw [walkDisp_fst]
    exact Finset.sum_eq_zero fun c _ => by rw [progress_eq_zero_of_le (hT c), zero_mul]
  · rw [walkDisp_snd]
    exact Finset.sum_eq_zero fun c _ => by rw [progress_eq_zero_of_le (hT c), zero_mul]

private theorem continuous_nodePosAt_fst {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings)
    (hnc : ∀ t : ℝ, ¬ HasCycleCollisionAt ops t₀ t) (u₀ v : Fin S.n) :
    Continuous (fun t : ℝ => (nodePosAt ops t₀ t u₀ v).1) := by
  have heq : (fun t : ℝ => (nodePosAt ops t₀ t u₀ v).1) =
      fun t : ℝ => ((S.pos v).1 : ℝ) + (walkDisp ops t₀ t (S.connected u₀ v).some).1 := by
    funext t
    rw [nodePosAt_eq_of_walk ops t₀ t (hnc t) u₀ v (S.connected u₀ v).some]
  rw [heq]
  simp_rw [walkDisp_fst]
  have hsum : ∀ s : Finset (Fin ops.numCouplings),
      Continuous (fun t : ℝ => ∑ c ∈ s,
        progress (t₀ c) t * ((ops.walkCouplingDelta c (S.connected u₀ v).some).1 : ℝ)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have : (fun t : ℝ => ∑ c ∈ insert a s,
          progress (t₀ c) t * ((ops.walkCouplingDelta c (S.connected u₀ v).some).1 : ℝ)) =
          fun t => progress (t₀ a) t * ((ops.walkCouplingDelta a (S.connected u₀ v).some).1 : ℝ) +
            ∑ c ∈ s, progress (t₀ c) t *
              ((ops.walkCouplingDelta c (S.connected u₀ v).some).1 : ℝ) := by
        funext t; exact Finset.sum_insert ha
      rw [this]
      exact ((continuous_progress (t₀ a)).mul continuous_const).add ih
  exact continuous_const.add (hsum Finset.univ)

/-! ### Exact combinatorial characterization under `AllHorizontal` -/

/-- Exact horizontal non-collision condition relative to a total-displacement potential `disp`:
every edge satisfies the total-displacement potential equation, and every pair of modules in the
same row with `x₀(u) < x₀(v)` that do not contract maintain `finalX u + 1 ≤ finalX v`. -/
@[expose] def HorizFreeCond {S : Shape} (ops : OpSystem S) (disp : Fin S.n → ℤ × ℤ) : Prop :=
  disp S.anchor = (0, 0) ∧
  (∀ u v : Fin S.n, S.adj.Adj u v → vecAdd (disp u) (ops.edgeDelta u v) = disp v) ∧
  (∀ u v : Fin S.n, (S.pos u).2 = (S.pos v).2 → (S.pos u).1 < (S.pos v).1 →
    ops.op u v ≠ some .contract →
    (S.pos u).1 + (disp u).1 + 1 ≤ (S.pos v).1 + (disp v).1)

private theorem walkTotalDelta_of_disp {S : Shape} (ops : OpSystem S) (disp : Fin S.n → ℤ × ℤ)
    (hedge : ∀ u v, S.adj.Adj u v → vecAdd (disp u) (ops.edgeDelta u v) = disp v) :
    ∀ {a b : Fin S.n} (p : S.adj.Walk a b), vecAdd (disp a) (walkTotalDelta ops p) = disp b
  | a, _, .nil => by simp [walkTotalDelta]
  | a, _, .cons (v := b) hab rest => by
    have ih := walkTotalDelta_of_disp ops disp hedge rest
    have hstep := hedge a b hab
    simp only [walkTotalDelta]
    have h1 := congrArg Prod.fst hstep
    have h2 := congrArg Prod.snd hstep
    have i1 := congrArg Prod.fst ih
    have i2 := congrArg Prod.snd ih
    simp only [vecAdd_fst, vecAdd_snd] at h1 h2 i1 i2
    exact Prod.ext (by simp only [vecAdd_fst]; omega) (by simp only [vecAdd_snd]; omega)

private theorem exists_bounds_schedule {k : ℕ} (t₀ : ContinuousSchedule k) :
    ∃ T₀ T₁ : ℝ, T₀ ≤ T₁ ∧ (∀ c, T₀ ≤ t₀ c) ∧ (∀ c, t₀ c + 1 ≤ T₁) := by
  by_cases hk : k = 0
  · refine ⟨0, 1, by norm_num, fun c => Fin.elim0 (hk ▸ c), fun c => Fin.elim0 (hk ▸ c)⟩
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
    let lo := Finset.univ.inf' hne t₀
    let hi := Finset.univ.sup' hne t₀
    have hlo : ∀ c, lo ≤ t₀ c := fun c => Finset.inf'_le t₀ (Finset.mem_univ c)
    have hhi : ∀ c, t₀ c ≤ hi := fun c => Finset.le_sup' t₀ (Finset.mem_univ c)
    have hle : lo ≤ hi := le_trans (hlo ⟨0, Nat.pos_of_ne_zero hk⟩) (hhi _)
    refine ⟨lo - 1, hi + 2, by linarith, fun c => by linarith [hlo c], fun c => by linarith [hhi c]⟩

/-- Any collision-free continuous schedule for a horizontal operation system induces a displacement
potential satisfying `HorizFreeCond`. -/
theorem horizFreeCond_of_collisionFree {S : Shape} {ops : OpSystem S}
    (hH : ops.AllHorizontal) (hcf : HasCollisionFreeSchedule ops) :
    ∃ disp : Fin S.n → ℤ × ℤ, HorizFreeCond ops disp := by
  rcases hcf with ⟨t₀, hnc⟩
  rcases exists_bounds_schedule t₀ with ⟨T₀, T₁, hTle, hT₀, hT₁⟩
  have hnc_cyc : ∀ (u : Fin S.n) (C : S.adj.Walk u u), walkTotalDelta ops C = (0, 0) := by
    intro u C
    have h0 : walkDisp ops t₀ T₁ C = (0, 0) := by
      by_contra hne
      exact hnc ⟨T₁, Or.inl ⟨u, C, hne⟩⟩
    rw [walkDisp_all_done ops t₀ T₁ hT₁ C] at h0
    have h1 : ((walkTotalDelta ops C).1 : ℝ) = 0 := congrArg Prod.fst h0
    have h2 : ((walkTotalDelta ops C).2 : ℝ) = 0 := congrArg Prod.snd h0
    exact Prod.ext (Int.cast_eq_zero.mp h1) (Int.cast_eq_zero.mp h2)
  have hwalk_indep : ∀ {u v : Fin S.n} (p q : S.adj.Walk u v),
      walkTotalDelta ops p = walkTotalDelta ops q := by
    intro u v p q
    have hadd : ∀ {a b c : Fin S.n} (w₁ : S.adj.Walk a b) (w₂ : S.adj.Walk b c),
        walkTotalDelta ops (w₁.append w₂) =
          vecAdd (walkTotalDelta ops w₁) (walkTotalDelta ops w₂) := by
      intro a b c w₁ w₂
      induction w₁ with
      | nil => simp [walkTotalDelta]
      | cons _ _ ih =>
        simp only [SimpleGraph.Walk.cons_append, walkTotalDelta, ih, vecAdd_pair]
        exact Prod.ext (by ring) (by ring)
    have hrev : ∀ {a b : Fin S.n} (w : S.adj.Walk a b),
        walkTotalDelta ops w.reverse = vecNeg (walkTotalDelta ops w) := by
      intro a b w
      induction w with
      | nil => simp [walkTotalDelta]
      | @cons x y z hxy rest ih =>
        rw [SimpleGraph.Walk.reverse_cons, hadd, ih]
        simp only [walkTotalDelta, ops.edgeDelta_symm x y, vecAdd_pair, vecNeg_pair]
        exact Prod.ext (by ring) (by ring)
    have hc := hnc_cyc u (p.append q.reverse)
    rw [hadd, hrev] at hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp only [vecAdd_fst, vecAdd_snd, vecNeg_fst, vecNeg_snd] at h1 h2
    exact Prod.ext (by omega) (by omega)
  let disp : Fin S.n → ℤ × ℤ := fun v => walkTotalDelta ops (S.connected S.anchor v).some
  refine ⟨disp, ?_, ?_, ?_⟩
  · dsimp only [disp]
    rw [hwalk_indep (S.connected S.anchor S.anchor).some .nil]
    rfl
  · intro u v huv
    dsimp only [disp]
    have hadd : ∀ {a b c : Fin S.n} (w₁ : S.adj.Walk a b) (w₂ : S.adj.Walk b c),
        walkTotalDelta ops (w₁.append w₂) =
          vecAdd (walkTotalDelta ops w₁) (walkTotalDelta ops w₂) := by
      intro a b c w₁ w₂
      induction w₁ with
      | nil => simp [walkTotalDelta]
      | cons _ _ ih =>
        simp only [SimpleGraph.Walk.cons_append, walkTotalDelta, ih, vecAdd_pair]
        exact Prod.ext (by ring) (by ring)
    rw [hwalk_indep (S.connected S.anchor v).some
      ((S.connected S.anchor u).some.append (.cons huv .nil))]
    rw [hadd]
    simp [walkTotalDelta]
  · intro u v hy hx hncp
    have hnc_t : ∀ t : ℝ, ¬ HasCycleCollisionAt ops t₀ t := fun t hc => hnc ⟨t, Or.inl hc⟩
    have hne : u ≠ v := fun h => by subst h; omega
    let f : ℝ → ℝ := fun t => (nodePosAt ops t₀ t S.anchor v).1 - (nodePosAt ops t₀ t S.anchor u).1
    have hf_cont : ContinuousOn f (Set.Icc T₀ T₁) :=
      ((continuous_nodePosAt_fst ops t₀ hnc_t S.anchor v).sub
        (continuous_nodePosAt_fst ops t₀ hnc_t S.anchor u)).continuousOn
    have hf_T₀ : f T₀ = ((S.pos v).1 : ℝ) - ((S.pos u).1 : ℝ) := by
      dsimp only [f]
      rw [nodePosAt_eq_of_walk ops t₀ T₀ (hnc_t T₀) S.anchor v (S.connected S.anchor v).some,
        nodePosAt_eq_of_walk ops t₀ T₀ (hnc_t T₀) S.anchor u (S.connected S.anchor u).some,
        walkDisp_all_zero ops t₀ T₀ hT₀, walkDisp_all_zero ops t₀ T₀ hT₀]
      simp
    have hf_T₁ : f T₁ = (((S.pos v).1 + (disp v).1 : ℤ) : ℝ) -
        (((S.pos u).1 + (disp u).1 : ℤ) : ℝ) := by
      dsimp only [f]
      rw [nodePosAt_eq_of_walk ops t₀ T₁ (hnc_t T₁) S.anchor v (S.connected S.anchor v).some,
        nodePosAt_eq_of_walk ops t₀ T₁ (hnc_t T₁) S.anchor u (S.connected S.anchor u).some,
        walkDisp_all_done ops t₀ T₁ hT₁, walkDisp_all_done ops t₀ T₁ hT₁]
      push_cast; ring
    have hf_ne_zero : ∀ t ∈ Set.Icc T₀ T₁, f t ≠ 0 := by
      intro t _ h0
      apply hnc
      refine ⟨t, Or.inr ⟨.orig u, .orig v, fun h => hne (by cases h; rfl), ?_, ?_⟩⟩
      · simpa using hncp
      · rw [entityBox_orig, entityBox_orig, Box.overlaps_iff]
        simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
          Box.unitSquare_yMax]
        have hyu := nodePosAt_snd_of_allHorizontal hH t₀ t (hnc_t t) S.anchor u
        have hyv := nodePosAt_snd_of_allHorizontal hH t₀ t (hnc_t t) S.anchor v
        rw [hyu, hyv, hy]
        dsimp only [f] at h0
        exact ⟨by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩
    have hf_pos : 0 < f T₁ := by
      by_contra hle
      push Not at hle
      have hT₀_pos : (0 : ℝ) < f T₀ := by
        rw [hf_T₀]
        have : ((S.pos u).1 : ℝ) < ((S.pos v).1 : ℝ) := by exact_mod_cast hx
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (f T₁) (f T₀) := ⟨hle, le_of_lt hT₀_pos⟩
      rcases intermediate_value_Icc' hTle hf_cont h0_mem with ⟨t, ht, hft⟩
      exact hf_ne_zero t ht hft
    rw [hf_T₁] at hf_pos
    have hint : (S.pos u).1 + (disp u).1 < (S.pos v).1 + (disp v).1 := by
      have : (((S.pos u).1 + (disp u).1 : ℤ) : ℝ) < (((S.pos v).1 + (disp v).1 : ℤ) : ℝ) := by
        linarith
      exact_mod_cast this
    omega

/-- Conversely, `HorizFreeCond` implies that executing all operations simultaneously (`t₀ = 0`)
causes no collisions at any time `t ∈ ℝ`. -/
theorem noCollision_simultaneous_of_horizFreeCond {S : Shape} {ops : OpSystem S}
    (hH : ops.AllHorizontal) {disp : Fin S.n → ℤ × ℤ} (hc : HorizFreeCond ops disp) :
    ¬ HasCollision ops (fun _ => 0) := by
  rcases hc with ⟨hanc, hedge, hrow⟩
  rintro ⟨t, hcyc | hnode⟩
  · rcases hcyc with ⟨u, C, hne⟩
    apply hne
    rw [walkDisp_simultaneous]
    have hpot := walkTotalDelta_of_disp ops disp hedge C
    have h1 := congrArg Prod.fst hpot
    have h2 := congrArg Prod.snd hpot
    simp only [vecAdd_fst, vecAdd_snd] at h1 h2
    have hz : walkTotalDelta ops C = (0, 0) := Prod.ext (by omega) (by omega)
    rw [hz]; simp
  · set α : ℝ := progress 0 t
    have hα0 : 0 ≤ α := progress_nonneg 0 t
    have hα1 : α ≤ 1 := progress_le_one 0 t
    have hnc_t : ¬ HasCycleCollisionAt ops (fun _ => 0) t := by
      rintro ⟨u, C, hne⟩
      apply hne
      rw [walkDisp_simultaneous]
      have hpot := walkTotalDelta_of_disp ops disp hedge C
      have h1 := congrArg Prod.fst hpot
      have h2 := congrArg Prod.snd hpot
      simp only [vecAdd_fst, vecAdd_snd] at h1 h2
      have hz : walkTotalDelta ops C = (0, 0) := Prod.ext (by omega) (by omega)
      rw [hz]; simp
    have hpos : ∀ v : Fin S.n,
        nodePosAt ops (fun _ => 0) t S.anchor v =
          (((S.pos v).1 : ℝ) + α * ((disp v).1 : ℝ), ((S.pos v).2 : ℝ)) := by
      intro v
      have hwd := walkTotalDelta_of_disp ops disp hedge (S.connected S.anchor v).some
      rw [hanc] at hwd
      have h1 := congrArg Prod.fst hwd
      have h2 := congrArg Prod.snd hwd
      simp only [vecAdd_fst, vecAdd_snd, zero_add] at h1 h2
      have hdisp_eq : walkTotalDelta ops (S.connected S.anchor v).some = disp v := Prod.ext h1 h2
      refine Prod.ext ?_ (nodePosAt_snd_of_allHorizontal hH (fun _ => 0) t hnc_t S.anchor v)
      rw [nodePosAt_eq_of_walk ops (fun _ => 0) t hnc_t S.anchor v (S.connected S.anchor v).some,
        walkDisp_simultaneous, hdisp_eq]
    have hsep_orig : ∀ u v : Fin S.n,
        (S.pos u).2 = (S.pos v).2 → (S.pos u).1 < (S.pos v).1 → ops.op u v ≠ some .contract →
        (nodePosAt ops (fun _ => 0) t S.anchor u).1 + 1 ≤
          (nodePosAt ops (fun _ => 0) t S.anchor v).1 := by
      intro u v hy hx hncp
      rw [hpos u, hpos v]
      dsimp only
      have hfin := hrow u v hy hx hncp
      have hxR : ((S.pos u).1 : ℝ) + 1 ≤ ((S.pos v).1 : ℝ) := by exact_mod_cast hx
      have hfinR : ((S.pos u).1 : ℝ) + ((disp u).1 : ℝ) + 1 ≤
          ((S.pos v).1 : ℝ) + ((disp v).1 : ℝ) := by exact_mod_cast hfin
      nlinarith
    have hexp_box : ∀ (u v : Fin S.n) (hlt : u < v) (hexp : ops.op u v = some .expand),
        ∃ a b : Fin S.n, ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
          (S.pos a).2 = (S.pos b).2 ∧ (S.pos b).1 = (S.pos a).1 + 1 ∧
          entityBox ops (fun _ => 0) t S.anchor (.exp u v hlt hexp) =
            ⟨(nodePosAt ops (fun _ => 0) t S.anchor a).1 + 1,
             (nodePosAt ops (fun _ => 0) t S.anchor b).1,
             ((S.pos a).2 : ℝ), ((S.pos a).2 : ℝ) + 1⟩ := by
      intro u v hlt hexp
      have hop_is : (ops.op u v).isSome := by simp [hexp]
      have hy : (S.pos u).2 = (S.pos v).2 := hH u v hop_is
      have hga := S.adj_grid (ops.op_adj u v hop_is)
      rw [gridAdj_iff] at hga
      have hcases : (S.pos v).1 = (S.pos u).1 + 1 ∨ (S.pos u).1 = (S.pos v).1 + 1 := by omega
      rcases hcases with hvx | hux
      · refine ⟨u, v, Or.inl ⟨rfl, rfl⟩, hy, hvx, ?_⟩
        simp only [entityBox_exp, expansionBox_eq, hvx, ↓reduceIte,
          nodePosAt_snd_of_allHorizontal hH _ _ hnc_t]
      · refine ⟨v, u, Or.inr ⟨rfl, rfl⟩, hy.symm, hux, ?_⟩
        have hnv : ¬ (S.pos v).1 = (S.pos u).1 + 1 := by omega
        simp only [entityBox_exp, expansionBox_eq, hnv, ↓reduceIte]
        simp only [hux, ↓reduceIte, nodePosAt_snd_of_allHorizontal hH _ _ hnc_t, hy]
    have hrow_disj : ∀ (y₁ y₂ : ℤ) (a₁ b₁ a₂ b₂ : ℝ), y₁ ≠ y₂ →
        ¬ (Box.mk a₁ b₁ (y₁ : ℝ) ((y₁ : ℝ) + 1)).Overlaps
            (Box.mk a₂ b₂ (y₂ : ℝ) ((y₂ : ℝ) + 1)) := by
      rintro y₁ y₂ a₁ b₁ a₂ b₂ hne ⟨_, _, _, _, _, _, h7, h8⟩
      dsimp only at h7 h8
      have hlt : y₁ < y₂ ∨ y₂ < y₁ := lt_or_gt_of_ne hne
      rcases hlt with h | h
      · have : (y₁ : ℝ) + 1 ≤ (y₂ : ℝ) := by exact_mod_cast h
        linarith
      · have : (y₂ : ℝ) + 1 ≤ (y₁ : ℝ) := by exact_mod_cast h
        linarith
    have horig_exp : ∀ (w u v : Fin S.n) (hlt : u < v) (hexp : ops.op u v = some .expand),
        ¬ (entityBox ops (fun _ => 0) t S.anchor (.orig w)).Overlaps
            (entityBox ops (fun _ => 0) t S.anchor (.exp u v hlt hexp)) := by
      intro w u v hlt hexp hov
      rcases hexp_box u v hlt hexp with ⟨a, b, hab, hyab, hxab, hbox⟩
      rw [entityBox_orig, hbox] at hov
      have hwb : Box.unitSquare (nodePosAt ops (fun _ => 0) t S.anchor w) =
          Box.mk (nodePosAt ops (fun _ => 0) t S.anchor w).1
            ((nodePosAt ops (fun _ => 0) t S.anchor w).1 + 1)
            ((S.pos w).2 : ℝ) (((S.pos w).2 : ℝ) + 1) := by
        ext <;> simp [nodePosAt_snd_of_allHorizontal hH _ _ hnc_t]
      rw [hwb] at hov
      by_cases hyw : (S.pos w).2 = (S.pos a).2
      · rcases hov with ⟨_, _, _, _, h5, h6, _, _⟩
        dsimp only at h5 h6
        have hop_ab : ops.op a b = some .expand := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hexp
          · rw [ops.op_symm]; exact hexp
        have hop_ba : ops.op b a = some .expand := by rw [ops.op_symm]; exact hop_ab
        have hcases : (S.pos w).1 < (S.pos a).1 ∨ (S.pos w).1 = (S.pos a).1 ∨
            (S.pos w).1 = (S.pos b).1 ∨ (S.pos b).1 < (S.pos w).1 := by omega
        rcases hcases with hwa | hwa | hwb' | hbw
        · have hncp : ops.op w a ≠ some .contract := by
            intro hc
            have hwb_eq : w = b := ops.node_disjoint a w b (by rw [ops.op_symm]; simp [hc])
              (by simp [hop_ab])
            subst hwb_eq; omega
          have hle := hsep_orig w a hyw hwa hncp
          linarith
        · have heq : w = a := S.pos_injective (Prod.ext hwa hyw)
          subst heq; linarith
        · have heq : w = b := S.pos_injective (Prod.ext hwb' (hyw.trans hyab))
          subst heq; linarith
        · have hncp : ops.op b w ≠ some .contract := by
            intro hc
            have hwa_eq : w = a := ops.node_disjoint b w a (by simp [hc]) (by simp [hop_ba])
            subst hwa_eq; omega
          have hle := hsep_orig b w (hyab.symm.trans hyw.symm) hbw hncp
          linarith
      · exact hrow_disj _ _ _ _ _ _ hyw hov
    rcases hnode with ⟨e₁, e₂, hne, hncp, hov⟩
    match e₁, e₂ with
    | .orig u, .orig v =>
      have huv : u ≠ v := fun h => hne (by subst h; rfl)
      have hncp' : ops.op u v ≠ some .contract := hncp
      simp only [entityBox_orig] at hov
      have hu_b : Box.unitSquare (nodePosAt ops (fun _ => 0) t S.anchor u) =
          Box.mk (nodePosAt ops (fun _ => 0) t S.anchor u).1
            ((nodePosAt ops (fun _ => 0) t S.anchor u).1 + 1)
            ((S.pos u).2 : ℝ) (((S.pos u).2 : ℝ) + 1) := by
        ext <;> simp [nodePosAt_snd_of_allHorizontal hH _ _ hnc_t]
      have hv_b : Box.unitSquare (nodePosAt ops (fun _ => 0) t S.anchor v) =
          Box.mk (nodePosAt ops (fun _ => 0) t S.anchor v).1
            ((nodePosAt ops (fun _ => 0) t S.anchor v).1 + 1)
            ((S.pos v).2 : ℝ) (((S.pos v).2 : ℝ) + 1) := by
        ext <;> simp [nodePosAt_snd_of_allHorizontal hH _ _ hnc_t]
      rw [hu_b, hv_b] at hov
      by_cases hy : (S.pos u).2 = (S.pos v).2
      · rcases hov with ⟨_, _, _, _, h5, h6, _, _⟩
        dsimp only at h5 h6
        have hxne : (S.pos u).1 ≠ (S.pos v).1 := fun h => huv (S.pos_injective (Prod.ext h hy))
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have hle := hsep_orig u v hy hlt hncp'
          linarith
        · have hncp_sym : ops.op v u ≠ some .contract := by rwa [ops.op_symm]
          have hle := hsep_orig v u hy.symm hgt hncp_sym
          linarith
      · exact hrow_disj _ _ _ _ _ _ hy hov
    | .orig w, .exp u v hlt hexp => exact horig_exp w u v hlt hexp hov
    | .exp u v hlt hexp, .orig w =>
      exact horig_exp w u v hlt hexp hov.symm
    | .exp u₁ v₁ hlt₁ hexp₁, .exp u₂ v₂ hlt₂ hexp₂ =>
      rcases hexp_box u₁ v₁ hlt₁ hexp₁ with ⟨a₁, b₁, hab₁, hy₁, hx₁, hb₁⟩
      rcases hexp_box u₂ v₂ hlt₂ hexp₂ with ⟨a₂, b₂, hab₂, hy₂, hx₂, hb₂⟩
      rw [hb₁, hb₂] at hov
      by_cases hy : (S.pos a₁).2 = (S.pos a₂).2
      · rcases hov with ⟨_, _, _, _, h5, h6, _, _⟩
        dsimp only at h5 h6
        have hop₁ : ops.op a₁ b₁ = some .expand := by
          rcases hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hexp₁
          · rw [ops.op_symm]; exact hexp₁
        have hop₂ : ops.op a₂ b₂ = some .expand := by
          rcases hab₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hexp₂
          · rw [ops.op_symm]; exact hexp₂
        have hdisj : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ := by
          have hne_pair : ¬ ((a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · rcases hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases hab₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · subst h1; subst h2; exact hne rfl
              · subst h1; subst h2; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
              · subst h1; subst h2; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
              · subst h1; subst h2; exact hne rfl
            · omega
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · subst h
            have hb_eq : b₁ = b₂ := ops.node_disjoint a₁ b₁ b₂ (by simp [hop₁]) (by simp [hop₂])
            exact hne_pair (Or.inl ⟨rfl, hb_eq⟩)
          · subst h
            have hb_eq : b₁ = a₂ := ops.node_disjoint a₁ b₁ a₂ (by simp [hop₁])
              (by rw [ops.op_symm]; simp [hop₂])
            exact hne_pair (Or.inr ⟨rfl, hb_eq⟩)
          · subst h
            have ha_eq : a₁ = b₂ := ops.node_disjoint b₁ a₁ b₂
              (by rw [ops.op_symm]; simp [hop₁]) (by simp [hop₂])
            exact hne_pair (Or.inr ⟨ha_eq, rfl⟩)
          · subst h
            have ha_eq : a₁ = a₂ := ops.node_disjoint b₁ a₁ a₂
              (by rw [ops.op_symm]; simp [hop₁]) (by rw [ops.op_symm]; simp [hop₂])
            exact hne_pair (Or.inl ⟨ha_eq, rfl⟩)
        have hxne : (S.pos a₁).1 ≠ (S.pos a₂).1 := fun h =>
          hdisj.1 (S.pos_injective (Prod.ext h hy))
        have hx_b1_a2 : (S.pos b₁).1 ≠ (S.pos a₂).1 := fun h =>
          hdisj.2.2.1 (S.pos_injective (Prod.ext h (hy₁.symm.trans hy)))
        have hx_b2_a1 : (S.pos b₂).1 ≠ (S.pos a₁).1 := fun h =>
          hdisj.2.1 (S.pos_injective (Prod.ext h.symm (hy.trans hy₂)))
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have hba : (S.pos b₁).1 < (S.pos a₂).1 := by omega
          have hncp12 : ops.op b₁ a₂ ≠ some .contract := fun hc => by
            have hEq := ops.node_disjoint b₁ a₂ a₁ (by simp [hc])
              (by rw [ops.op_symm]; simp [hop₁])
            exact hdisj.1 hEq.symm
          have hle := hsep_orig b₁ a₂ (hy₁.symm.trans hy) hba hncp12
          linarith
        · have hba : (S.pos b₂).1 < (S.pos a₁).1 := by omega
          have hncp21 : ops.op b₂ a₁ ≠ some .contract := fun hc => by
            have hEq := ops.node_disjoint b₂ a₁ a₂ (by simp [hc])
              (by rw [ops.op_symm]; simp [hop₂])
            exact hdisj.1 hEq
          have hle := hsep_orig b₂ a₁ (hy₂.symm.trans hy.symm) hba hncp21
          linarith
      · exact hrow_disj _ _ _ _ _ _ hy hov

/-- **Theorem 8 (Simultaneous Execution Characterization, `arXiv:2305.01015`, Section 4,
lines 494–508)**: when all operations are horizontal, there exists a continuous collision-free
schedule if and only if executing all operations simultaneously (`t₀ = 0`) is collision-free. -/
theorem theorem8_simultaneous_iff {S : Shape} {ops : OpSystem S} (hH : ops.AllHorizontal) :
    HasCollisionFreeSchedule ops ↔ ¬ HasCollision ops (fun _ => 0) :=
  ⟨fun h => let ⟨_, hc⟩ := horizFreeCond_of_collisionFree hH h
    noCollision_simultaneous_of_horizFreeCond hH hc,
   fun h => ⟨fun _ => 0, h⟩⟩

/-! ### Linear-time `O(n)` algorithm for Theorem 8 -/

/-- Check edge consistency `vecAdd (disp u) (ops.edgeDelta u v) = disp v` on neighbors of `u`. -/
def checkTotalNbrs {S : Shape} (ops : OpSystem S) (disp : Fin S.n → ℤ × ℤ) (u : Fin S.n) :
    List (Fin S.n) → Timed Bool
  | [] => Timed.tick 1 true
  | v :: vs =>
    if vecAdd (disp u) (ops.edgeDelta u v) == disp v then
      (checkTotalNbrs ops disp u vs).charge 1
    else
      Timed.tick 1 false

private theorem checkTotalNbrs_spec {S : Shape} (ops : OpSystem S) (disp : Fin S.n → ℤ × ℤ)
    (u : Fin S.n) :
    ∀ vs : List (Fin S.n),
      ((checkTotalNbrs ops disp u vs).val = true ↔
        ∀ v ∈ vs, vecAdd (disp u) (ops.edgeDelta u v) = disp v) ∧
      (checkTotalNbrs ops disp u vs).steps ≤ vs.length + 1
  | [] => by simp [checkTotalNbrs]
  | v :: vs => by
    rcases checkTotalNbrs_spec ops disp u vs with ⟨hv, hs⟩
    unfold checkTotalNbrs
    by_cases heq : (vecAdd (disp u) (ops.edgeDelta u v) == disp v) = true
    · simp only [heq, ↓reduceIte, Timed.val_charge, Timed.steps_charge, List.length_cons]
      have heq' : vecAdd (disp u) (ops.edgeDelta u v) = disp v := by simpa using heq
      refine ⟨?_, by omega⟩
      rw [hv]
      constructor
      · intro hall w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact heq'
        · exact hall w hw'
      · intro hall w hw; exact hall w (List.mem_cons_of_mem _ hw)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, Timed.val_tick, Timed.steps_tick,
        List.length_cons, Bool.false_eq_true, false_iff]
      refine ⟨fun hall => heq (by simp [hall v (List.mem_cons_self ..)]), by omega⟩

/-- Check edge consistency `vecAdd (disp u) (ops.edgeDelta u v) = disp v` on vertices `us`. -/
def checkTotalVerts {S : Shape} (G : AdjList S) (ops : OpSystem S) (disp : Fin S.n → ℤ × ℤ) :
    List (Fin S.n) → Timed Bool
  | [] => Timed.tick 1 true
  | u :: us =>
    (checkTotalNbrs ops disp u (G.nbrs u)).bind fun ok =>
      if ok then (checkTotalVerts G ops disp us).charge 1
      else Timed.tick 1 false

private theorem checkTotalVerts_spec {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (disp : Fin S.n → ℤ × ℤ) :
    ∀ us : List (Fin S.n),
      ((checkTotalVerts G ops disp us).val = true ↔
        ∀ u ∈ us, ∀ v, S.adj.Adj u v → vecAdd (disp u) (ops.edgeDelta u v) = disp v) ∧
      (checkTotalVerts G ops disp us).steps ≤ 6 * us.length + 1
  | [] => by simp [checkTotalVerts]
  | u :: us => by
    rcases checkTotalNbrs_spec ops disp u (G.nbrs u) with ⟨hnv, hns⟩
    rcases checkTotalVerts_spec G ops disp us with ⟨hrv, hrs⟩
    have hdeg := G.length_le_four u
    unfold checkTotalVerts
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    cases hok : (checkTotalNbrs ops disp u (G.nbrs u)).val with
    | true =>
      simp only [↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by omega⟩
      rw [hrv]
      constructor
      · intro hrest a ha v hav
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hnv.mp hok v ((G.mem_iff a v).mpr hav)
        · exact hrest a ha' v hav
      · intro hall a ha v hav; exact hall a (List.mem_cons_of_mem _ ha) v hav
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_tick, Timed.steps_tick, false_iff]
      refine ⟨fun hall => ?_, by omega⟩
      have ht := hnv.mpr fun v hv => hall u (List.mem_cons_self ..) v ((G.mem_iff u v).mp hv)
      rw [hok] at ht; cases ht

/-- Compute the minimum `x`- and `y`-coordinates over a list of vertices in `O(n)` steps. -/
def minCoordsAux {S : Shape} : List (Fin S.n) → (ℤ × ℤ) → Timed (ℤ × ℤ)
  | [], acc => Timed.tick 1 acc
  | v :: vs, acc =>
    (minCoordsAux vs (min acc.1 (S.pos v).1, min acc.2 (S.pos v).2)).charge 1

private theorem minCoordsAux_spec {S : Shape} :
    ∀ (vs : List (Fin S.n)) (acc : ℤ × ℤ),
      (minCoordsAux vs acc).val.1 ≤ acc.1 ∧
      (minCoordsAux vs acc).val.2 ≤ acc.2 ∧
      (∀ v ∈ vs, (minCoordsAux vs acc).val.1 ≤ (S.pos v).1 ∧
        (minCoordsAux vs acc).val.2 ≤ (S.pos v).2) ∧
      ((minCoordsAux vs acc).val.1 = acc.1 ∨ ∃ v ∈ vs, (minCoordsAux vs acc).val.1 = (S.pos v).1) ∧
      ((minCoordsAux vs acc).val.2 = acc.2 ∨ ∃ v ∈ vs, (minCoordsAux vs acc).val.2 = (S.pos v).2) ∧
      (minCoordsAux vs acc).steps = vs.length + 1
  | [], acc => by simp [minCoordsAux]
  | v :: vs, acc => by
    let acc' : ℤ × ℤ := (min acc.1 (S.pos v).1, min acc.2 (S.pos v).2)
    rcases minCoordsAux_spec vs acc' with ⟨h1, h2, hall, hex1, hex2, hsteps⟩
    unfold minCoordsAux
    simp only [Timed.val_charge, Timed.steps_charge, List.length_cons]
    refine ⟨le_trans h1 (min_le_left _ _), le_trans h2 (min_le_left _ _), fun w hw => ?_, ?_, ?_,
      by dsimp only [acc'] at hsteps; omega⟩
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨le_trans h1 (min_le_right _ _), le_trans h2 (min_le_right _ _)⟩
      · exact hall w hw'
    · rcases hex1 with heq | ⟨w, hw, heq⟩
      · rcases min_choice acc.1 (S.pos v).1 with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨v, List.mem_cons_self .., heq.trans hm⟩
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, heq⟩
    · rcases hex2 with heq | ⟨w, hw, heq⟩
      · rcases min_choice acc.2 (S.pos v).2 with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨v, List.mem_cons_self .., heq.trans hm⟩
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, heq⟩

/-- Scatter vertices `vs` into buckets indexed by `key : Fin S.n → ℕ` in `O(vs.length)` steps. -/
def scatterByKey {S : Shape} (key : Fin S.n → ℕ) :
    List (Fin S.n) → (ℕ → List (Fin S.n)) → Timed (ℕ → List (Fin S.n))
  | [], b => Timed.tick 1 b
  | v :: vs, b =>
    (scatterByKey key vs (fun k => if k = key v then v :: b k else b k)).charge 1

private theorem scatterByKey_spec {S : Shape} (key : Fin S.n → ℕ) :
    ∀ (vs : List (Fin S.n)) (b : ℕ → List (Fin S.n)),
      (∀ k u, u ∈ (scatterByKey key vs b).val k ↔ u ∈ b k ∨ (u ∈ vs ∧ key u = k)) ∧
      (∀ k, (∀ u ∈ b k, key u = k) → ∀ u ∈ (scatterByKey key vs b).val k, key u = k) ∧
      (vs.Nodup → (∀ k u, u ∈ b k → u ∉ vs) → (∀ k, (b k).Nodup) →
        ∀ k, ((scatterByKey key vs b).val k).Nodup) ∧
      (∀ (m : ℕ), (∀ v ∈ vs, key v < m) →
        (∑ k ∈ Finset.range m, ((scatterByKey key vs b).val k).length) =
          (∑ k ∈ Finset.range m, (b k).length) + vs.length) ∧
      (scatterByKey key vs b).steps = vs.length + 1
  | [], b => by simp [scatterByKey]
  | v :: vs, b => by
    let b' : ℕ → List (Fin S.n) := fun k => if k = key v then v :: b k else b k
    rcases scatterByKey_spec key vs b' with ⟨hmem, hkey, hnd, hsum, hsteps⟩
    unfold scatterByKey
    simp only [Timed.val_charge, Timed.steps_charge, List.length_cons]
    refine ⟨fun k u => ?_, fun k hb u hu => ?_, fun hvs hdisj hbnd k => ?_, fun m hm => ?_,
      by dsimp only [b'] at hsteps; omega⟩
    · rw [hmem k u]
      dsimp only [b']
      by_cases hkv : k = key v
      · simp only [hkv, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ((rfl | hu) | ⟨hu, hk⟩)
          · exact Or.inr ⟨Or.inl rfl, rfl⟩
          · exact Or.inl hu
          · exact Or.inr ⟨Or.inr hu, hk⟩
        · rintro (hu | ⟨rfl | hu, hk⟩)
          · exact Or.inl (Or.inr hu)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hu, hk⟩
      · simp only [hkv, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (hu | ⟨hu, hk⟩)
          · exact Or.inl hu
          · exact Or.inr ⟨Or.inr hu, hk⟩
        · rintro (hu | ⟨rfl | hu, hk⟩)
          · exact Or.inl hu
          · exact absurd hk.symm hkv
          · exact Or.inr ⟨hu, hk⟩
    · refine hkey k (fun w hw => ?_) u hu
      dsimp only [b'] at hw
      by_cases hkv : k = key v
      · subst hkv
        simp only [↓reduceIte, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · rfl
        · exact hb w hw'
      · simp only [hkv, ↓reduceIte] at hw; exact hb w hw
    · simp only [List.nodup_cons] at hvs
      refine hnd hvs.2 (fun j u hu => ?_) (fun j => ?_) k
      · dsimp only [b'] at hu
        by_cases hj : j = key v
        · subst hj
          simp only [↓reduceIte, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact hvs.1
          · exact fun hm => hdisj (key v) u hu' (List.mem_cons_of_mem _ hm)
        · simp only [hj, ↓reduceIte] at hu
          exact fun hm => hdisj j u hu (List.mem_cons_of_mem _ hm)
      · dsimp only [b']
        by_cases hj : j = key v
        · subst hj
          simp only [↓reduceIte, List.nodup_cons]
          exact ⟨fun hm => hdisj (key v) v hm (List.mem_cons_self ..), hbnd (key v)⟩
        · simp only [hj, ↓reduceIte]; exact hbnd j
    · rw [hsum m (fun w hw => hm w (List.mem_cons_of_mem _ hw))]
      have hv_lt : key v ∈ Finset.range m := Finset.mem_range.mpr (hm v (List.mem_cons_self ..))
      have hb'_sum : (∑ k ∈ Finset.range m, (b' k).length) =
          (∑ k ∈ Finset.range m, (b k).length) + 1 := by
        rw [← Finset.add_sum_erase _ _ hv_lt,
          ← Finset.add_sum_erase _ (fun k => (b k).length) hv_lt]
        have hrest : (∑ k ∈ (Finset.range m).erase (key v), (b' k).length) =
            ∑ k ∈ (Finset.range m).erase (key v), (b k).length :=
          Finset.sum_congr rfl fun k hk => by
            have hne : k ≠ key v := (Finset.mem_erase.mp hk).1
            dsimp only [b']; simp only [hne, ↓reduceIte]
        rw [hrest]
        dsimp only [b']; simp only [↓reduceIte, List.length_cons]
        omega
      omega

/-- Insert every element of `L` into row buckets `byRow` via `dy`, preserving strictly decreasing
`x` order when invoked in ascending `dx`-bucket order. -/
def insertBucket {S : Shape} (dy : Fin S.n → ℕ) :
    List (Fin S.n) → (ℕ → List (Fin S.n)) → Timed (ℕ → List (Fin S.n))
  | [], b => Timed.tick 1 b
  | v :: vs, b =>
    (insertBucket dy vs (fun y => if y = dy v then v :: b y else b y)).charge 1

private theorem insertBucket_spec {S : Shape} (dy dx : Fin S.n → ℕ) (xVal : ℕ) :
    ∀ (vs : List (Fin S.n)) (b : ℕ → List (Fin S.n)),
      vs.Nodup →
      (∀ v ∈ vs, dx v = xVal) →
      (∀ u ∈ vs, ∀ w ∈ vs, dy u = dy w → u = w) →
      (∀ y, (b y).Pairwise (fun a c => dx c < dx a)) →
      (∀ y u, u ∈ b y → dx u < xVal ∨ (dx u = xVal ∧ ∀ w ∈ vs, dy w ≠ y)) →
      (∀ y u, u ∈ (insertBucket dy vs b).val y ↔ u ∈ b y ∨ (u ∈ vs ∧ dy u = y)) ∧
      (∀ y, ((insertBucket dy vs b).val y).Pairwise (fun a c => dx c < dx a)) ∧
      (∀ y u, u ∈ (insertBucket dy vs b).val y → dx u ≤ xVal) ∧
      (∀ m, (∀ v ∈ vs, dy v < m) →
        (∑ y ∈ Finset.range m, ((insertBucket dy vs b).val y).length) =
          (∑ y ∈ Finset.range m, (b y).length) + vs.length) ∧
      (insertBucket dy vs b).steps = vs.length + 1
  | [], b, _, _, _, hpw, hlt => by
    refine ⟨fun _ _ => by simp [insertBucket], hpw,
      fun y u hu => by rcases hlt y u hu with h | ⟨h, _⟩ <;> omega,
      fun _ _ => by simp [insertBucket], by simp [insertBucket]⟩
  | v :: vs, b, hnd, hdx, hinj, hpw, hlt => by
    simp only [List.nodup_cons] at hnd
    let b' : ℕ → List (Fin S.n) := fun y => if y = dy v then v :: b y else b y
    have hdx_v : dx v = xVal := hdx v (List.mem_cons_self ..)
    have hvs_dx : ∀ w ∈ vs, dx w = xVal := fun w hw => hdx w (List.mem_cons_of_mem _ hw)
    have hvs_inj : ∀ u ∈ vs, ∀ w ∈ vs, dy u = dy w → u = w := fun u hu w hw h =>
      hinj u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw) h
    have hvs_ne_dy : ∀ w ∈ vs, dy w ≠ dy v := fun w hw h => by
      have heq := hinj w (List.mem_cons_of_mem _ hw) v (List.mem_cons_self ..) h
      subst heq; exact hnd.1 hw
    have hpw' : ∀ y, (b' y).Pairwise (fun a c => dx c < dx a) := fun y => by
      dsimp only [b']
      by_cases hy : y = dy v
      · simp only [hy, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun u hu => ?_, hpw (dy v)⟩
        rcases hlt (dy v) u hu with h | ⟨_, hno⟩
        · omega
        · exact absurd rfl (hno v (List.mem_cons_self ..))
      · simp only [hy, ↓reduceIte]; exact hpw y
    have hlt' : ∀ y u, u ∈ b' y → dx u < xVal ∨ (dx u = xVal ∧ ∀ w ∈ vs, dy w ≠ y) := by
      intro y u hu
      dsimp only [b'] at hu
      by_cases hy : y = dy v
      · simp only [hy, ↓reduceIte, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact Or.inr ⟨hdx_v, fun w hw => by rw [hy]; exact hvs_ne_dy w hw⟩
        · rcases hlt (dy v) u hu' with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, fun w hw => by rw [hy]; exact h2 w (List.mem_cons_of_mem _ hw)⟩
      · simp only [hy, ↓reduceIte] at hu
        rcases hlt y u hu with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩
    rcases insertBucket_spec dy dx xVal vs b' hnd.2 hvs_dx hvs_inj hpw' hlt' with
      ⟨hmem, hpw_r, hle_r, hsum_r, hsteps_r⟩
    unfold insertBucket
    simp only [Timed.val_charge, Timed.steps_charge, List.length_cons]
    refine ⟨fun y u => ?_, hpw_r, hle_r, fun m hm => ?_, by dsimp only [b'] at hsteps_r; omega⟩
    · rw [hmem y u]
      dsimp only [b']
      by_cases hy : y = dy v
      · simp only [hy, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ((rfl | hu) | ⟨hu, hdy⟩)
          · exact Or.inr ⟨Or.inl rfl, rfl⟩
          · exact Or.inl hu
          · exact Or.inr ⟨Or.inr hu, hdy⟩
        · rintro (hu | ⟨rfl | hu, hdy⟩)
          · exact Or.inl (Or.inr hu)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hu, hdy⟩
      · simp only [hy, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (hu | ⟨hu, hdy⟩)
          · exact Or.inl hu
          · exact Or.inr ⟨Or.inr hu, hdy⟩
        · rintro (hu | ⟨rfl | hu, hdy⟩)
          · exact Or.inl hu
          · exact absurd hdy.symm hy
          · exact Or.inr ⟨hu, hdy⟩
    · rw [hsum_r m (fun w hw => hm w (List.mem_cons_of_mem _ hw))]
      have hv_lt : dy v ∈ Finset.range m := Finset.mem_range.mpr (hm v (List.mem_cons_self ..))
      have hb'_sum : (∑ y ∈ Finset.range m, (b' y).length) =
          (∑ y ∈ Finset.range m, (b y).length) + 1 := by
        rw [← Finset.add_sum_erase _ _ hv_lt,
          ← Finset.add_sum_erase _ (fun y => (b y).length) hv_lt]
        have hrest : (∑ y ∈ (Finset.range m).erase (dy v), (b' y).length) =
            ∑ y ∈ (Finset.range m).erase (dy v), (b y).length :=
          Finset.sum_congr rfl fun y hy => by
            have hne : y ≠ dy v := (Finset.mem_erase.mp hy).1
            dsimp only [b']; simp only [hne, ↓reduceIte]
        rw [hrest]
        dsimp only [b']; simp only [↓reduceIte, List.length_cons]
        omega
      omega

/-- Sweep `dx`-buckets `0, 1, ..., limit - 1` in ascending order, scattering into `dy`-buckets so
each row bucket is sorted in strictly decreasing `x` order. -/
def scatterAllBuckets {S : Shape} (bx : ℕ → List (Fin S.n)) (dy : Fin S.n → ℕ) :
    ℕ → (ℕ → List (Fin S.n)) → Timed (ℕ → List (Fin S.n))
  | 0, b => Timed.tick 1 b
  | k + 1, b =>
    (scatterAllBuckets bx dy k b).bind fun b' =>
      insertBucket dy (bx k) b'

private theorem scatterAllBuckets_spec {S : Shape} (bx : ℕ → List (Fin S.n))
    (dx dy : Fin S.n → ℕ)
    (hbx_nd : ∀ k, (bx k).Nodup)
    (hbx_dx : ∀ k v, v ∈ bx k → dx v = k)
    (hxy_inj : ∀ u w, dx u = dx w → dy u = dy w → u = w)
    (hdy_lt : ∀ v, dy v < S.n) :
    ∀ k : ℕ,
      let res := scatterAllBuckets bx dy k (fun _ => [])
      (∀ y u, u ∈ res.val y ↔ ∃ j < k, u ∈ bx j ∧ dy u = y) ∧
      (∀ y, (res.val y).Pairwise (fun a c => dx c < dx a)) ∧
      (∀ y u, u ∈ res.val y → dx u < k) ∧
      (∑ y ∈ Finset.range S.n, (res.val y).length) =
        ∑ j ∈ Finset.range k, (bx j).length ∧
      res.steps = (∑ j ∈ Finset.range k, ((bx j).length + 1)) + 1 := by
  intro k
  induction k with
  | zero => simp [scatterAllBuckets]
  | succ k ih =>
    rcases ih with ⟨hmem, hpw, hlt, hsum, hsteps⟩
    unfold scatterAllBuckets
    simp only [Timed.val_bind, Timed.steps_bind]
    set b' := (scatterAllBuckets bx dy k (fun _ => [])).val
    have hinj_k : ∀ u ∈ bx k, ∀ w ∈ bx k, dy u = dy w → u = w := fun u hu w hw hdy =>
      hxy_inj u w ((hbx_dx k u hu).trans (hbx_dx k w hw).symm) hdy
    rcases insertBucket_spec dy dx k (bx k) b' (hbx_nd k) (hbx_dx k) hinj_k hpw
        (fun y u hu => Or.inl (hlt y u hu)) with ⟨imem, ipw, ile, isum, isteps⟩
    refine ⟨fun y u => ?_, ipw, fun y u hu => Nat.lt_succ_of_le (ile y u hu), ?_, ?_⟩
    · rw [imem y u, hmem y u]
      constructor
      · rintro (⟨j, hj, huj, hdy⟩ | ⟨huk, hdy⟩)
        · exact ⟨j, Nat.lt_succ_of_lt hj, huj, hdy⟩
        · exact ⟨k, Nat.lt_succ_self k, huk, hdy⟩
      · rintro ⟨j, hj, huj, hdy⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
        · exact Or.inl ⟨j, hlt', huj, hdy⟩
        · exact Or.inr ⟨huj, hdy⟩
    · rw [isum S.n (fun v _ => hdy_lt v), hsum, Finset.sum_range_succ]
    · rw [isteps, Finset.sum_range_succ]; omega

/-- Scan one row bucket (sorted in strictly decreasing `x₀` order) and check all consecutive
non-contracting gaps in linear time. -/
def checkRowList {S : Shape} (ops : OpSystem S) (disp : Fin S.n → ℤ × ℤ) :
    List (Fin S.n) → Timed Bool
  | [] => Timed.tick 1 true
  | [_] => Timed.tick 1 true
  | a :: b :: rest =>
    let ok : Bool :=
      decide (ops.op b a = some .contract) ||
        decide ((S.pos b).1 + (disp b).1 + 1 ≤ (S.pos a).1 + (disp a).1)
    if ok then (checkRowList ops disp (b :: rest)).charge 1
    else Timed.tick 1 false

private theorem checkRowList_head_spec {S : Shape} {ops : OpSystem S}
    (disp : Fin S.n → ℤ × ℤ)
    (hedge : ∀ u v, S.adj.Adj u v → vecAdd (disp u) (ops.edgeDelta u v) = disp v) :
    ∀ (L : List (Fin S.n)),
      L.Pairwise (fun a c => (S.pos c).1 < (S.pos a).1) →
      (∀ u ∈ L, ∀ v ∈ L, (S.pos u).2 = (S.pos v).2) →
      (checkRowList ops disp L).val = true →
      ∀ a rest, L = a :: rest →
        ∀ u ∈ rest,
          (S.pos u).1 + (disp u).1 ≤ (S.pos a).1 + (disp a).1 ∧
          (ops.op u a ≠ some .contract →
            (S.pos u).1 + (disp u).1 + 1 ≤ (S.pos a).1 + (disp a).1)
  | [], _, _, _, _, _, h => by cases h
  | [_], _, _, _, _, _, h => by cases h; intro u hu; cases hu
  | a :: b :: rest, hpw, hrow, hok, a', r', heq => by
    cases heq
    rcases List.pairwise_cons.mp hpw with ⟨ha_gt, hpw_br⟩
    have hrow_br : ∀ u ∈ b :: rest, ∀ v ∈ b :: rest, (S.pos u).2 = (S.pos v).2 :=
      fun u hu v hv => hrow u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    unfold checkRowList at hok
    dsimp only at hok
    have hstep_ok : ops.op b a = some .contract ∨
        (S.pos b).1 + (disp b).1 + 1 ≤ (S.pos a).1 + (disp a).1 := by
      split_ifs at hok with h
      · simpa [Bool.or_eq_true] using h
      · simp at hok
    have hrest_ok : (checkRowList ops disp (b :: rest)).val = true := by
      split_ifs at hok with h
      · simpa using hok
      · simp at hok
    have ih := checkRowList_head_spec disp hedge (b :: rest) hpw_br hrow_br hrest_ok b rest rfl
    have hab_gt : (S.pos b).1 < (S.pos a).1 := ha_gt b (List.mem_cons_self ..)
    have hab_y : (S.pos b).2 = (S.pos a).2 :=
      hrow b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a (List.mem_cons_self ..)
    have hba_le : (S.pos b).1 + (disp b).1 ≤ (S.pos a).1 + (disp a).1 := by
      rcases hstep_ok with hcon | hle
      · have hadj := ops.op_adj b a (by simp [hcon])
        have hga := S.adj_grid hadj
        rw [gridAdj_iff] at hga
        have hax : (S.pos a).1 = (S.pos b).1 + 1 := by omega
        have hed := hedge b a hadj
        have hed1 := congrArg Prod.fst hed
        rw [vecAdd_fst, OpSystem.edgeDelta_eq, hcon] at hed1
        dsimp only at hed1
        omega
      · omega
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · refine ⟨hba_le, fun hncp => ?_⟩
      rcases hstep_ok with hcon | hle
      · exact absurd hcon hncp
      · exact hle
    · rcases ih u hu' with ⟨hub_le, hub_strict⟩
      refine ⟨le_trans hub_le hba_le, fun _ => ?_⟩
      rcases hstep_ok with hcon | hle
      · have hne_ua : u ≠ a := fun h => by
          subst h; have := ha_gt u (List.mem_cons_of_mem _ hu'); omega
        have hncp_ub : ops.op u b ≠ some .contract := by
          intro hcub
          have hua := ops.node_disjoint b u a (by rw [ops.op_symm]; simp [hcub]) (by simp [hcon])
          exact hne_ua hua
        have := hub_strict hncp_ub
        omega
      · omega

private theorem checkRowList_spec {S : Shape} {ops : OpSystem S}
    (disp : Fin S.n → ℤ × ℤ)
    (hedge : ∀ u v, S.adj.Adj u v → vecAdd (disp u) (ops.edgeDelta u v) = disp v) :
    ∀ (L : List (Fin S.n)),
      L.Pairwise (fun a c => (S.pos c).1 < (S.pos a).1) →
      (∀ u ∈ L, ∀ v ∈ L, (S.pos u).2 = (S.pos v).2) →
      ((checkRowList ops disp L).val = true ↔
        ∀ u ∈ L, ∀ v ∈ L, (S.pos u).1 < (S.pos v).1 → ops.op u v ≠ some .contract →
          (S.pos u).1 + (disp u).1 + 1 ≤ (S.pos v).1 + (disp v).1) ∧
      (checkRowList ops disp L).steps ≤ L.length + 1
  | [], _, _ => by simp [checkRowList]
  | [a], _, _ => by
    simp only [checkRowList, Timed.val_tick, Timed.steps_tick, List.length_singleton, true_iff]
    refine ⟨fun u hu v hv hx => ?_, by omega⟩
    simp only [List.mem_singleton] at hu hv
    subst hu; subst hv; omega
  | a :: b :: rest, hpw, hrow => by
    rcases List.pairwise_cons.mp hpw with ⟨ha_gt, hpw_br⟩
    have hrow_br : ∀ u ∈ b :: rest, ∀ v ∈ b :: rest, (S.pos u).2 = (S.pos v).2 :=
      fun u hu v hv => hrow u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    rcases checkRowList_spec disp hedge (b :: rest) hpw_br hrow_br with ⟨ihv, ihs⟩
    have hpw_full : (a :: b :: rest).Pairwise (fun x y => (S.pos y).1 < (S.pos x).1) :=
      List.pairwise_cons.mpr ⟨ha_gt, hpw_br⟩
    unfold checkRowList
    dsimp only
    by_cases hok : (decide (ops.op b a = some .contract) ||
        decide ((S.pos b).1 + (disp b).1 + 1 ≤ (S.pos a).1 + (disp a).1)) = true
    · simp only [hok, ↓reduceIte, Timed.val_charge, Timed.steps_charge, List.length_cons] at ihs ⊢
      refine ⟨?_, by omega⟩
      constructor
      · intro htr u hu v hv hx hncp
        have hfull_ok : (checkRowList ops disp (a :: b :: rest)).val = true := by
          unfold checkRowList; dsimp only; simp only [hok, ↓reduceIte, Timed.val_charge]; exact htr
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_cons.mp hv with rfl | hv'
          · omega
          · have := ha_gt v hv'; omega
        · rcases List.mem_cons.mp hv with hv_eq | hv'
          · rw [hv_eq] at hncp ⊢
            exact (checkRowList_head_spec disp hedge (a :: b :: rest) hpw_full hrow hfull_ok
              a (b :: rest) rfl u hu').2 hncp
          · exact ihv.mp htr u hu' v hv' hx hncp
      · intro hall
        exact ihv.mpr fun u hu v hv hx hncp =>
          hall u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) hx hncp
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, Timed.val_tick, Timed.steps_tick,
        List.length_cons, false_iff]
      refine ⟨fun hall => hok ?_, by omega⟩
      by_cases hc : ops.op b a = some .contract
      · simp [hc]
      · have hle := hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a
          (List.mem_cons_self ..) (ha_gt b (List.mem_cons_self ..)) hc
        simp [hle]

/-- Check all row buckets `0, 1, ..., k - 1` via `checkRowList`. -/
def checkAllRows {S : Shape} (ops : OpSystem S) (disp : Fin S.n → ℤ × ℤ)
    (byRow : ℕ → List (Fin S.n)) : ℕ → Timed Bool
  | 0 => Timed.tick 1 true
  | k + 1 =>
    (checkRowList ops disp (byRow k)).bind fun ok =>
      if ok then (checkAllRows ops disp byRow k).charge 1
      else Timed.tick 1 false

private theorem checkAllRows_spec {S : Shape} {ops : OpSystem S}
    (disp : Fin S.n → ℤ × ℤ) (byRow : ℕ → List (Fin S.n))
    (hedge : ∀ u v, S.adj.Adj u v → vecAdd (disp u) (ops.edgeDelta u v) = disp v)
    (hpw : ∀ y, (byRow y).Pairwise (fun a c => (S.pos c).1 < (S.pos a).1))
    (hrow : ∀ y, ∀ u ∈ byRow y, ∀ v ∈ byRow y, (S.pos u).2 = (S.pos v).2) :
    ∀ k : ℕ,
      ((checkAllRows ops disp byRow k).val = true ↔
        ∀ y < k, ∀ u ∈ byRow y, ∀ v ∈ byRow y, (S.pos u).1 < (S.pos v).1 →
          ops.op u v ≠ some .contract →
          (S.pos u).1 + (disp u).1 + 1 ≤ (S.pos v).1 + (disp v).1) ∧
      (checkAllRows ops disp byRow k).steps ≤
        (∑ y ∈ Finset.range k, ((byRow y).length + 2)) + 1 := by
  intro k
  induction k with
  | zero => simp [checkAllRows]
  | succ k ih =>
    rcases checkRowList_spec disp hedge (byRow k) (hpw k) (hrow k) with ⟨hkv, hks⟩
    rcases ih with ⟨ihv, ihs⟩
    unfold checkAllRows
    simp only [Timed.val_bind, Timed.steps_bind, Finset.sum_range_succ]
    cases hok : (checkRowList ops disp (byRow k)).val with
    | true =>
      simp only [↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by omega⟩
      rw [ihv]
      constructor
      · intro hrest y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
        · exact hrest y hlt
        · exact hkv.mp hok
      · intro hall y hy; exact hall y (Nat.lt_succ_of_lt hy)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_tick, Timed.steps_tick, false_iff]
      refine ⟨fun hall => ?_, by omega⟩
      have ht := hkv.mpr (hall k (Nat.lt_succ_self k))
      rw [hok] at ht; cases ht

/-- Linear-time `O(n)` algorithm deciding continuous-time `Collision-free Schedule` whenever all
operations are horizontal (`Theorem 8`, `arXiv:2305.01015`, Section 4). -/
def horizontalFreeAlg {S : Shape} (G : AdjList S) (ops : OpSystem S) : Timed Bool :=
  (runDfs G).bind fun st =>
    (computeTreePot st (fun u v => ops.edgeDelta u v)).bind fun disp =>
      (checkTotalVerts G ops disp (List.finRange S.n)).bind fun edgeOk =>
        if !edgeOk then Timed.tick 1 false
        else
          (minCoordsAux (List.finRange S.n) (S.pos S.anchor)).bind fun mn =>
            let dx : Fin S.n → ℕ := fun v => ((S.pos v).1 - mn.1).toNat
            let dy : Fin S.n → ℕ := fun v => ((S.pos v).2 - mn.2).toNat
            (scatterByKey dx (List.finRange S.n) (fun _ => [])).bind fun bx =>
              (scatterAllBuckets bx dy S.n (fun _ => [])).bind fun byRow =>
                checkAllRows ops disp byRow S.n

/-- **Theorem 8 (`th:cccs:polynomial`, `arXiv:2305.01015`, Section 4, lines 494–508)**:
for any connected grid shape `S` of `n` modules with all operations horizontal
(`ops.AllHorizontal`), `horizontalFreeAlg` decides `HasCollisionFreeSchedule ops` in `O(n)`
unit-cost steps (`≤ 25 * n + 10`). -/
theorem theorem8_linear_alg {S : Shape} (G : AdjList S) {ops : OpSystem S}
    (hH : ops.AllHorizontal) :
    ((horizontalFreeAlg G ops).val = true ↔ HasCollisionFreeSchedule ops) ∧
    (horizontalFreeAlg G ops).steps ≤ 25 * S.n + 10 := by
  unfold horizontalFreeAlg
  simp only [Timed.val_bind, Timed.steps_bind]
  rcases runDfs_spec G with
    ⟨_, _, hanc, hsub, hconn, htree, _, _, _, _, ht_lt, ht_inj, hpt, hdfs_s⟩
  set st := (runDfs G).val
  have hw_anti : ∀ u v, st.treeAdj.Adj u v →
      vecAdd (ops.edgeDelta u v) (ops.edgeDelta v u) = (0, 0) := by
    intro u v _
    rw [ops.edgeDelta_symm u v]
    exact Prod.ext (by simp [vecAdd_fst, vecNeg_fst]) (by simp [vecAdd_snd, vecNeg_snd])
  rcases computeTreePot_spec st (fun u v => ops.edgeDelta u v) hanc ht_lt ht_inj hpt hw_anti with
    ⟨hdisp_anc, hdisp_tree, hpot_s⟩
  set disp := (computeTreePot st (fun u v => ops.edgeDelta u v)).val
  rcases checkTotalVerts_spec G ops disp (List.finRange S.n) with ⟨hev, hes⟩
  rw [List.length_finRange] at hes
  cases hok : (checkTotalVerts G ops disp (List.finRange S.n)).val with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Timed.val_tick, Timed.steps_tick, Bool.false_eq_true,
      false_iff]
    refine ⟨fun hcf => ?_, by omega⟩
    rcases horizFreeCond_of_collisionFree hH hcf with ⟨disp', hd'_anc, hd'_edge, _⟩
    have hdisp_eq : ∀ v : Fin S.n, disp v = disp' v := by
      intro v
      let S_T := S.ofSpanningTree st.treeAdj hsub hconn
      have hT : S_T.IsTree := htree
      have hwalk : ∀ {a b : Fin S.n} (p : st.treeAdj.Walk a b),
          disp a = disp' a → disp b = disp' b := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons x y _ hxy rest ih =>
          intro hx
          apply ih
          rw [← hdisp_tree x y hxy, ← hd'_edge x y (hsub x y hxy), hx]
      exact hwalk (S_T.treePath hT S.anchor v) (hdisp_anc.trans hd'_anc.symm)
    have ht := hev.mpr fun u _ v huv => by rw [hdisp_eq u, hdisp_eq v]; exact hd'_edge u v huv
    rw [hok] at ht; cases ht
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind]
    have hedge : ∀ u v, S.adj.Adj u v → vecAdd (disp u) (ops.edgeDelta u v) = disp v :=
      fun u v huv => hev.mp hok u (List.mem_finRange u) v huv
    rcases minCoordsAux_spec (List.finRange S.n) (S.pos S.anchor) with
      ⟨hmn1_le, hmn2_le, hmn_all, hmn1_ex, hmn2_ex, hmn_s⟩
    rw [List.length_finRange] at hmn_s
    set mn := (minCoordsAux (List.finRange S.n) (S.pos S.anchor)).val
    have hex_x : ∃ u₀ : Fin S.n, (S.pos u₀).1 = mn.1 := by
      rcases hmn1_ex with h | ⟨u, _, h⟩
      · exact ⟨S.anchor, h.symm⟩
      · exact ⟨u, h.symm⟩
    have hex_y : ∃ u₀ : Fin S.n, (S.pos u₀).2 = mn.2 := by
      rcases hmn2_ex with h | ⟨u, _, h⟩
      · exact ⟨S.anchor, h.symm⟩
      · exact ⟨u, h.symm⟩
    let dx : Fin S.n → ℕ := fun v => ((S.pos v).1 - mn.1).toNat
    let dy : Fin S.n → ℕ := fun v => ((S.pos v).2 - mn.2).toNat
    have hmn_le : ∀ v : Fin S.n, mn.1 ≤ (S.pos v).1 ∧ mn.2 ≤ (S.pos v).2 :=
      fun v => hmn_all v (List.mem_finRange v)
    have hdx_eq : ∀ v : Fin S.n, (dx v : ℤ) = (S.pos v).1 - mn.1 := fun v =>
      Int.toNat_of_nonneg (by linarith [(hmn_le v).1])
    have hdy_eq : ∀ v : Fin S.n, (dy v : ℤ) = (S.pos v).2 - mn.2 := fun v =>
      Int.toNat_of_nonneg (by linarith [(hmn_le v).2])
    have hdx_lt : ∀ v : Fin S.n, dx v < S.n := by
      intro v
      rcases hex_x with ⟨u₀, hu₀⟩
      have hd := S.pos_dist_le_n v u₀
      have hnpos := S.n_pos
      have := hdx_eq v
      omega
    have hdy_lt : ∀ v : Fin S.n, dy v < S.n := by
      intro v
      rcases hex_y with ⟨u₀, hu₀⟩
      have hd := S.pos_dist_le_n v u₀
      have hnpos := S.n_pos
      have := hdy_eq v
      omega
    have hxy_inj : ∀ u w, dx u = dx w → dy u = dy w → u = w := by
      intro u w hx hy
      apply S.pos_injective
      have h1 := hdx_eq u; have h2 := hdx_eq w
      have h3 := hdy_eq u; have h4 := hdy_eq w
      exact Prod.ext (by omega) (by omega)
    rcases scatterByKey_spec dx (List.finRange S.n) (fun _ => []) with
      ⟨hbx_mem, hbx_key, hbx_nd, hbx_sum, hbx_s⟩
    rw [List.length_finRange] at hbx_sum hbx_s
    set bx := (scatterByKey dx (List.finRange S.n) (fun _ => [])).val
    have hbx_nd' : ∀ k, (bx k).Nodup :=
      hbx_nd (List.nodup_finRange S.n) (fun _ _ h => by cases h) (fun _ => List.nodup_nil)
    have hbx_dx' : ∀ k v, v ∈ bx k → dx v = k := fun k => hbx_key k (fun _ h => by cases h)
    have hbx_sum' : (∑ k ∈ Finset.range S.n, (bx k).length) = S.n := by
      have := hbx_sum S.n (fun v _ => hdx_lt v)
      simpa using this
    rcases scatterAllBuckets_spec bx dx dy hbx_nd' hbx_dx' hxy_inj hdy_lt S.n with
      ⟨hby_mem, hby_pw, _, hby_sum, hby_s⟩
    set byRow := (scatterAllBuckets bx dy S.n (fun _ => [])).val
    have hby_mem_iff : ∀ y u, u ∈ byRow y ↔ dy u = y := fun y u => by
      rw [hby_mem y u]
      constructor
      · rintro ⟨_, _, _, hdy⟩; exact hdy
      · intro hdy
        refine ⟨dx u, hdx_lt u, ?_, hdy⟩
        exact (hbx_mem (dx u) u).mpr (Or.inr ⟨List.mem_finRange u, rfl⟩)
    have hby_pw_x : ∀ y, (byRow y).Pairwise (fun a c => (S.pos c).1 < (S.pos a).1) := fun y =>
      (hby_pw y).imp fun {a c} h => by
        have h1 := hdx_eq a; have h2 := hdx_eq c; omega
    have hby_same_y : ∀ y, ∀ u ∈ byRow y, ∀ v ∈ byRow y, (S.pos u).2 = (S.pos v).2 := by
      intro y u hu v hv
      have hu' := (hby_mem_iff y u).mp hu
      have hv' := (hby_mem_iff y v).mp hv
      have h1 := hdy_eq u; have h2 := hdy_eq v; omega
    rcases checkAllRows_spec disp byRow hedge hby_pw_x hby_same_y S.n with ⟨hrv, hrs⟩
    refine ⟨?_, ?_⟩
    · rw [hrv]
      constructor
      · intro hall
        refine ⟨fun _ => 0, noCollision_simultaneous_of_horizFreeCond hH ⟨hdisp_anc, hedge, ?_⟩⟩
        intro u v hy hx hncp
        have hdy_eq' : dy u = dy v := by
          have h1 := hdy_eq u; have h2 := hdy_eq v; omega
        exact hall (dy u) (hdy_lt u) u ((hby_mem_iff _ _).mpr rfl) v
          ((hby_mem_iff _ _).mpr hdy_eq'.symm) hx hncp
      · intro hcf y _ u hu v hv hx hncp
        rcases horizFreeCond_of_collisionFree hH hcf with ⟨disp', hd'_anc, hd'_edge, hd'_row⟩
        have hdisp_eq : ∀ w : Fin S.n, disp w = disp' w := by
          intro w
          let S_T := S.ofSpanningTree st.treeAdj hsub hconn
          have hT : S_T.IsTree := htree
          have hwalk : ∀ {a b : Fin S.n} (p : st.treeAdj.Walk a b),
              disp a = disp' a → disp b = disp' b := by
            intro a b p
            induction p with
            | nil => exact id
            | @cons x y _ hxy rest ih =>
              intro hx'
              apply ih
              rw [← hdisp_tree x y hxy, ← hd'_edge x y (hsub x y hxy), hx']
          exact hwalk (S_T.treePath hT S.anchor w) (hdisp_anc.trans hd'_anc.symm)
        rw [hdisp_eq u, hdisp_eq v]
        exact hd'_row u v (hby_same_y y u hu v hv) hx hncp
    · have hby_s' : (scatterAllBuckets bx dy S.n (fun _ => [])).steps = 2 * S.n + 1 := by
        rw [hby_s, Finset.sum_add_distrib, hbx_sum']
        simp; omega
      have hby_sum' : (∑ y ∈ Finset.range S.n, (byRow y).length) = S.n := by
        rw [hby_sum, hbx_sum']
      have hrs' : (checkAllRows ops disp byRow S.n).steps ≤ 3 * S.n + 1 := by
        rw [Finset.sum_add_distrib, hby_sum'] at hrs
        simp at hrs; omega
      dsimp only [dx, dy] at hbx_s hby_s' hrs' ⊢
      omega

end

end Papers.arxiv_2305_01015

