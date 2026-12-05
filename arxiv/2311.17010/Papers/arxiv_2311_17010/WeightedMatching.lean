module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.WeightedMatchingDual
public import Papers.arxiv_2311_17010.WeightedMatchingExpand
public import Papers.arxiv_2311_17010.WeightedMatchingAugment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' Weighted Perfect Matching: Global Optimality and Polynomial Bounds

Assembly of the primal-dual blossom phase potential (`phasePotential`), phase termination
(`edmondsPhase_spec`), full `n / 2`-phase optimality and polynomial state/dual bounds
(`edmondsSolveEven_spec`), and global minimum-weight perfect matching correctness for arbitrary
symmetric integer edge weights (`edmondsMinWeightPerfectMatching_spec`).

## Main results

* `Papers.arxiv_2311_17010.edmondsPhase_spec`: each phase decreases `unmatchedCount` by `2`
  whenever `2 ≤ unmatchedCount n s`, growing `blossoms.length` by at most `5 * n + 1` and
  shifting duals by at most `(5 * n + 1) * W` (vertices) and `2 * (5 * n + 1) * W` (blossoms).
* `Papers.arxiv_2311_17010.edmondsSolveEven_spec`: `edmondsSolveEven n c` computes a
  minimum-weight perfect matching on `K_n` (`n` even) for symmetric nonnegative even costs `c`,
  with polynomial bounds on blossom count and all dual variables.
* `Papers.arxiv_2311_17010.edmondsMinWeightPerfectMatching_spec`:
  `edmondsMinWeightPerfectMatching n c` computes a global minimum-weight perfect matching on `K_n`
  (`n` even) for arbitrary symmetric integer costs `c`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Phase Potential and Single-Step Progress -/

/-- Boolean indicating that an immediate primal or expand step is available without a dual step. -/
private def progressReady (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) : Bool :=
  (findTightEdge n c s).isSome || (findZeroTBlossom n s).isSome

/-- Phase termination potential `Φ = 4 * (n - sVertCount) + 2 * activeBlossomCount + (0 | 1)`. -/
private def phasePotential (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState) : ℕ :=
  4 * (n - sVertCount n s) + 2 * activeBlossomCount s +
    if progressReady n c s then 0 else 1

/-- One non-terminal call to `edmondsPhaseStep` either augments (establishing `EdmondsBaseInv`
with `augmented = true` and `unmatchedCount` reduced by `2`), or preserves `EdmondsPhaseInv` and
strictly decreases `phasePotential`, while bounding blossom growth by `1` and dual shifts by
`W` / `2 * W`. -/
private theorem edmondsPhaseStep_progress {n : ℕ} {c : ℕ → ℕ → ℤ} {W : ℤ}
    (hW : 0 ≤ W)
    (hcsym : ∀ u < n, ∀ v < n, c u v = c v u)
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    (hcbound : ∀ u < n, ∀ v < n, c u v ≤ 2 * W)
    {s : EdmondsState} (h : EdmondsPhaseInv n c s) (hunm : 2 ≤ unmatchedCount n s) :
    let s' := edmondsPhaseStep n c s
    s.blossoms.length ≤ s'.blossoms.length ∧
    s'.blossoms.length ≤ s.blossoms.length + 1 ∧
    (∀ v < n, -W ≤ s'.y.getD v 0 - s.y.getD v 0 ∧ s'.y.getD v 0 - s.y.getD v 0 ≤ W) ∧
    (∀ i < s'.blossoms.length,
      (i < s.blossoms.length →
        -(2 * W) ≤ (s'.blossoms.getD i defaultBlossom).dual -
            (s.blossoms.getD i defaultBlossom).dual ∧
        (s'.blossoms.getD i defaultBlossom).dual -
            (s.blossoms.getD i defaultBlossom).dual ≤ 2 * W) ∧
      (s.blossoms.length ≤ i → (s'.blossoms.getD i defaultBlossom).dual = 0)) ∧
    ((EdmondsBaseInv n c s' ∧ s'.augmented = true ∧
        unmatchedCount n s' + 2 = unmatchedCount n s) ∨
     (EdmondsPhaseInv n c s' ∧ unmatchedCount n s' = unmatchedCount n s ∧
        phasePotential n c s' < phasePotential n c s)) := by
  have hnot_aug : s.augmented = false := h.not_aug
  simp only [edmondsPhaseStep_eq]
  rw [hnot_aug]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hte : findTightEdge n c s with
  | some uv =>
    rcases uv with ⟨u, v⟩
    dsimp only
    obtain ⟨hu, hv, hne, hlu, hlv, hrc⟩ := findTightEdge_some_spec hte
    have hready_s : progressReady n c s = true := by simp [progressReady, hte]
    by_cases hlv0 : (s.label.getD (s.top.getD v v) 0 == 0) = true
    · -- Grow step:
      simp only [hlv0, ↓reduceIte]
      have hlv_eq0 : s.label.getD (s.top.getD v v) 0 = 0 := beq_iff_eq.mp hlv0
      obtain ⟨hph', hact', hs_inc, hbl', hy', hmate'⟩ :=
        growStep_preserves hceven h hu hv hne hlu hlv_eq0 hrc
      refine ⟨by rw [hbl'], by rw [hbl']; omega, fun x _ => by rw [hy']; constructor <;> linarith,
        fun i hi => ⟨fun _ => by rw [hbl']; constructor <;> linarith,
          fun hge => by rw [hbl'] at hi; omega⟩,
        Or.inr ⟨hph', by simp only [unmatchedCount_eq]; rw [hmate'], ?_⟩⟩
      unfold phasePotential
      rw [hready_s, hact']
      have hle' := sVertCount_le_n n (growStep n s u v)
      split_ifs <;> omega
    · -- `S`-`S` edge: augment or shrink!
      have hlv0f : (s.label.getD (s.top.getD v v) 0 == 0) = false := Bool.eq_false_iff.mpr hlv0
      rw [hlv0f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlv_eq1 : s.label.getD (s.top.getD v v) 0 = 1 :=
        hlv.resolve_left fun h0 => hlv0 (beq_iff_eq.mpr h0)
      by_cases hroot_ne :
          (treeRoot n s (s.top.getD u u) != treeRoot n s (s.top.getD v v)) = true
      · -- Augment step:
        simp only [hroot_ne, ↓reduceIte]
        have hrt_ne : treeRoot n s (s.top.getD u u) ≠ treeRoot n s (s.top.getD v v) :=
          bne_iff_ne.mp hroot_ne
        obtain ⟨hbase', haug', hunm', hbl', hy', hduals'⟩ :=
          augmentStep_preserves hcsym h hu hv hne hlu hlv_eq1 hrc hrt_ne
        refine ⟨by omega, by omega, fun x _ => by rw [hy']; constructor <;> linarith,
          fun i hi => ⟨fun hilt => by rw [hduals' i hilt]; constructor <;> linarith,
            fun hge => by omega⟩,
          Or.inl ⟨hbase', haug', hunm'⟩⟩
      · -- Shrink step:
        have hroot_nef :
            (treeRoot n s (s.top.getD u u) != treeRoot n s (s.top.getD v v)) = false :=
          Bool.eq_false_iff.mpr hroot_ne
        rw [hroot_nef]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrt_eq : treeRoot n s (s.top.getD u u) = treeRoot n s (s.top.getD v v) := by
          by_contra hne'
          exact hroot_ne (bne_iff_ne.mpr hne')
        obtain ⟨hph', hact', hs_inc, hbl', hy', hmate', hduals_old, hdual_new⟩ :=
          shrinkStep_preserves hcsym h hu hv hne hlu hlv_eq1 hrc hrt_eq
        refine ⟨by omega, by omega, fun x _ => by rw [hy']; constructor <;> linarith,
          fun i hi => ⟨fun hilt => by rw [hduals_old i hilt]; constructor <;> linarith,
            fun hge => by
              have hi_eq : i = s.blossoms.length := by omega
              rw [hi_eq]; exact hdual_new⟩,
          Or.inr ⟨hph', by simp only [unmatchedCount_eq]; rw [hmate'], ?_⟩⟩
        unfold phasePotential
        rw [hready_s, hact']
        have hle' := sVertCount_le_n n (shrinkStep n s u v)
        split_ifs <;> omega
  | none =>
    dsimp only
    cases hzb : findZeroTBlossom n s with
    | some idx =>
      dsimp only
      -- Expand step:
      obtain ⟨hidx, htop, hlbl, hdual⟩ := findZeroTBlossom_some_spec hzb
      have hready_s : progressReady n c s = true := by simp [progressReady, hzb]
      obtain ⟨hph', hact', hs_mono, hbl', hy', hmate', hduals'⟩ :=
        expandStep_preserves hcsym h hidx htop hlbl hdual
      refine ⟨by omega, by omega, fun x _ => by rw [hy']; constructor <;> linarith,
        fun i hi => ⟨fun hilt => by rw [hduals' i hilt]; constructor <;> linarith,
          fun hge => by omega⟩,
        Or.inr ⟨hph', by simp only [unmatchedCount_eq]; rw [hmate'], ?_⟩⟩
      unfold phasePotential
      rw [hready_s]
      have hle' := sVertCount_le_n n (expandStep n s idx)
      split_ifs <;> omega
    | none =>
      dsimp only
      -- Dual update step:
      have hready_s : progressReady n c s = false := by simp [progressReady, hte, hzb]
      obtain ⟨δ, hcomp, hδpos, hδW, hph', hact', hs_eq, hprog', hbl', hmate', hy_bnd, hb_bnd⟩ :=
        applyDualUpdate_of_computeDelta hcsym hceven hcbound h hte hzb hunm
      rw [hcomp]
      dsimp only
      have hready' : progressReady n c (applyDualUpdate n s δ) = true := by
        unfold progressReady
        rcases hprog' with h1 | h2
        · simp [h1]
        · simp [h2]
      refine ⟨by omega, by omega,
        fun x hx => by have := hy_bnd x hx; constructor <;> linarith,
        fun i hi => ⟨fun hilt => by have := hb_bnd i hilt; constructor <;> linarith,
          fun hge => by omega⟩,
        Or.inr ⟨hph', by simp only [unmatchedCount_eq]; rw [hmate'], ?_⟩⟩
      unfold phasePotential
      rw [hready_s, hready', hact', hs_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- Fixed point of `edmondsPhaseStep` once `s.augmented = true`. -/
private lemma edmondsPhaseStep_iter_of_augmented (n : ℕ) (c : ℕ → ℕ → ℤ) (s : EdmondsState)
    (haug : s.augmented = true) :
    ∀ k, (edmondsPhaseStep n c)^[k] s = s := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [edmondsPhaseStep_eq]
    simp only [haug, ↓reduceIte]

/-- Iterating `edmondsPhaseStep` for `steps + 1` steps from a phase state with
`phasePotential ≤ steps` reaches an augmented `EdmondsBaseInv` state with `unmatchedCount`
reduced by `2`, bounding blossom count growth and dual shifts linearly in `steps + 1`. -/
private theorem edmondsPhaseStep_iter_augments {n : ℕ} {c : ℕ → ℕ → ℤ} {W : ℤ}
    (hW : 0 ≤ W)
    (hcsym : ∀ u < n, ∀ v < n, c u v = c v u)
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    (hcbound : ∀ u < n, ∀ v < n, c u v ≤ 2 * W) :
    ∀ steps s, EdmondsPhaseInv n c s → 2 ≤ unmatchedCount n s → phasePotential n c s ≤ steps →
      let s' := (edmondsPhaseStep n c)^[steps + 1] s
      EdmondsBaseInv n c s' ∧
      s'.augmented = true ∧
      unmatchedCount n s' + 2 = unmatchedCount n s ∧
      s'.blossoms.length ≤ s.blossoms.length + (steps + 1) ∧
      (∀ v < n,
        -((steps + 1 : ℕ) : ℤ) * W ≤ s'.y.getD v 0 - s.y.getD v 0 ∧
        s'.y.getD v 0 - s.y.getD v 0 ≤ ((steps + 1 : ℕ) : ℤ) * W) ∧
      (∀ i < s'.blossoms.length,
        (i < s.blossoms.length →
          -(2 * ((steps + 1 : ℕ) : ℤ) * W) ≤ (s'.blossoms.getD i defaultBlossom).dual -
              (s.blossoms.getD i defaultBlossom).dual ∧
          (s'.blossoms.getD i defaultBlossom).dual -
              (s.blossoms.getD i defaultBlossom).dual ≤ 2 * ((steps + 1 : ℕ) : ℤ) * W) ∧
        (s.blossoms.length ≤ i →
          -(2 * ((steps + 1 : ℕ) : ℤ) * W) ≤ (s'.blossoms.getD i defaultBlossom).dual ∧
          (s'.blossoms.getD i defaultBlossom).dual ≤ 2 * ((steps + 1 : ℕ) : ℤ) * W)) := by
  intro steps
  induction steps with
  | zero =>
    intro s h hunm hpot
    dsimp only
    rw [Function.iterate_one]
    have hstep := edmondsPhaseStep_progress hW hcsym hceven hcbound h hunm
    rcases hstep.2.2.2.2 with ⟨hbase', haug', hunm'⟩ | ⟨_, _, hlt⟩
    · refine ⟨hbase', haug', hunm', hstep.2.1, ?_, ?_⟩
      · intro v hv
        have := hstep.2.2.1 v hv
        push_cast; constructor <;> linarith
      · intro i hi
        have hbi := hstep.2.2.2.1 i hi
        push_cast
        refine ⟨fun hilt => by have := hbi.1 hilt; constructor <;> linarith,
          fun hge => by rw [hbi.2 hge]; constructor <;> linarith⟩
    · omega
  | succ steps ih =>
    intro s h hunm hpot
    dsimp only
    rw [Function.iterate_succ_apply]
    have hstep := edmondsPhaseStep_progress hW hcsym hceven hcbound h hunm
    set s1 := edmondsPhaseStep n c s
    dsimp only at hstep
    rcases hstep.2.2.2.2 with ⟨hbase1, haug1, hunm1⟩ | ⟨hph1, hunm1, hlt1⟩
    · -- Already augmented on step 1; remaining `steps + 1` steps are no-ops!
      have hfix := edmondsPhaseStep_iter_of_augmented n c s1 haug1 (steps + 1)
      rw [hfix]
      have hsteps_ge1 : (1 : ℤ) ≤ ((steps + 1 + 1 : ℕ) : ℤ) := by
        push_cast; linarith
      refine ⟨hbase1, haug1, hunm1, by have := hstep.2.1; omega, ?_, ?_⟩
      · intro v hv
        have := hstep.2.2.1 v hv
        have hmul : W ≤ ((steps + 1 + 1 : ℕ) : ℤ) * W := by nlinarith
        constructor <;> linarith
      · intro i hi
        have hbi := hstep.2.2.2.1 i hi
        have hmul : 2 * W ≤ 2 * ((steps + 1 + 1 : ℕ) : ℤ) * W := by nlinarith
        refine ⟨fun hilt => by have := hbi.1 hilt; constructor <;> linarith,
          fun hge => by rw [hbi.2 hge]; constructor <;> linarith⟩
    · -- Continue for `steps + 1` more steps from `s1`:
      have hrest := ih s1 hph1 (by omega) (by omega)
      refine ⟨hrest.1, hrest.2.1, by omega,
        by have := hstep.2.1; have := hrest.2.2.2.1; omega, ?_, ?_⟩
      · intro v hv
        have h1 := hstep.2.2.1 v hv
        have h2 := hrest.2.2.2.2.1 v hv
        push_cast at h2 ⊢
        constructor <;> linarith
      · intro i hi
        have h2 := hrest.2.2.2.2.2 i hi
        push_cast at h2 ⊢
        constructor
        · intro hilt
          have hi_lt1 : i < s1.blossoms.length := lt_of_lt_of_le hilt hstep.1
          have h1 := (hstep.2.2.2.1 i hi_lt1).1 hilt
          have h2' := h2.1 hi_lt1
          constructor <;> linarith
        · intro hge
          by_cases hi1 : i < s1.blossoms.length
          · have hd1 := (hstep.2.2.2.1 i hi1).2 hge
            have h2' := h2.1 hi1
            rw [hd1, sub_zero] at h2'
            constructor <;> linarith
          · have h2' := h2.2 (by omega)
            constructor <;> linarith

/-! ### Phase Specification, `edmondsSolveEven`, and Global Optimality -/

/-- Specification of one full phase `edmondsPhase n c s`. -/
theorem edmondsPhase_spec {n : ℕ} {c : ℕ → ℕ → ℤ} {W : ℤ}
    (hW : 0 ≤ W)
    (hcsym : ∀ u < n, ∀ v < n, c u v = c v u)
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    (hcbound : ∀ u < n, ∀ v < n, c u v ≤ 2 * W)
    {s : EdmondsState} (h : EdmondsBaseInv n c s) (hunm : 2 ≤ unmatchedCount n s) :
    let s' := edmondsPhase n c s
    EdmondsBaseInv n c s' ∧
    unmatchedCount n s' + 2 = unmatchedCount n s ∧
    s'.blossoms.length ≤ s.blossoms.length + (5 * n + 1) ∧
    (∀ v < n,
      -((5 * n + 1 : ℕ) : ℤ) * W ≤ s'.y.getD v 0 - s.y.getD v 0 ∧
      s'.y.getD v 0 - s.y.getD v 0 ≤ ((5 * n + 1 : ℕ) : ℤ) * W) ∧
    (∀ i < s'.blossoms.length,
      (i < s.blossoms.length →
        -(2 * ((5 * n + 1 : ℕ) : ℤ) * W) ≤ (s'.blossoms.getD i defaultBlossom).dual -
            (s.blossoms.getD i defaultBlossom).dual ∧
        (s'.blossoms.getD i defaultBlossom).dual -
            (s.blossoms.getD i defaultBlossom).dual ≤ 2 * ((5 * n + 1 : ℕ) : ℤ) * W) ∧
      (s.blossoms.length ≤ i →
        -(2 * ((5 * n + 1 : ℕ) : ℤ) * W) ≤ (s'.blossoms.getD i defaultBlossom).dual ∧
        (s'.blossoms.getD i defaultBlossom).dual ≤ 2 * ((5 * n + 1 : ℕ) : ℤ) * W)) := by
  have hinit := edmondsPhaseInv_initPhase hceven h
  have h2a := two_mul_activeBlossomCount_le h
  -- Show `sVertCount n (initPhase n s) ≥ 2` (in fact `≥ unmatchedCount n s ≥ 2`):
  have hs_ge_unm : unmatchedCount n s ≤ sVertCount n (initPhase n s) := by
    simp only [unmatchedCount_eq, sVertCount_eq]
    have haux : ∀ L : List ℕ, (∀ v ∈ L, v < n) →
        (L.filter fun v => (s.mate.getD v none).isNone).length ≤
        (L.filter fun v =>
          (initPhase n s).label.getD ((initPhase n s).top.getD v v) 0 == 1).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ih =>
        have ha : a < n := hL a List.mem_cons_self
        have ih' := ih fun x hx => hL x (List.mem_cons_of_mem a hx)
        simp only [List.filter_cons]
        cases hma : (s.mate.getD a none).isNone with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · simp only [List.length_cons]; omega
          · exact ih'
        | true =>
          have hma_none : s.mate.getD a none = none := Option.isNone_iff_eq_none.mp hma
          -- Since `a` is unmatched in `s`, `initPhase` sets `label[top[a]] = 1`:
          have h1 : (initPhase n s).label.getD ((initPhase n s).top.getD a a) 0 = 1 := by
            obtain ⟨depth, hdepth⟩ := hinit.forest
            have hta : isTopBlossom n (initPhase n s) ((initPhase n s).top.getD a a) = true :=
              isTopBlossom_eq_true_iff.mpr ⟨a, ha, rfl⟩
            have hfa := hdepth _ hta
            have hact := (hinit.base.top_inv.2.1 a ha).1
            obtain ⟨base, _, _, hbase_in⟩ := blossom_near_perfect hinit.base _ hact
            have hab : a = base := by
              by_contra hne'
              obtain ⟨_, _, hm'⟩ := hbase_in a (hinit.base.top_inv.2.1 a ha).2 hne'
              change s.mate.getD a none = some _ at hm'
              rw [hma_none] at hm'; cases hm'
            rcases hfa.1 with h0 | h1' | h2
            · exfalso
              obtain ⟨_, x, w, hxin, hxm, hwx, _⟩ := hfa.2.1 h0
              have hxb : x = base := by
                by_contra hne'
                obtain ⟨z, hzin, hm'⟩ := hbase_in x hxin hne'
                have hzw := Option.some.inj (hm'.symm.trans hxm)
                have hxlt := (active_verts_props hinit.base _ hact).2.1 x hxin
                have hwlt := (hinit.base.mate_ok.2 x hxlt w hxm).1
                exact hwx (hinit.base.top_inv.2.2.1 w hwlt _ hta (hzw ▸ hzin))
              rw [← hab] at hxb; change s.mate.getD x none = some w at hxm
              rw [hxb, hma_none] at hxm; cases hxm
            · exact h1'
            · exfalso
              obtain ⟨_, x, w, hxin, hxm, hwx, _, _⟩ := hfa.2.2.2 h2
              have hxb : x = base := by
                by_contra hne'
                obtain ⟨z, hzin, hm'⟩ := hbase_in x hxin hne'
                have hzw := Option.some.inj (hm'.symm.trans hxm)
                have hxlt := (active_verts_props hinit.base _ hact).2.1 x hxin
                have hwlt := (hinit.base.mate_ok.2 x hxlt w hxm).1
                exact hwx (hinit.base.top_inv.2.2.1 w hwlt _ hta (hzw ▸ hzin))
              rw [← hab] at hxb; change s.mate.getD x none = some w at hxm
              rw [hxb, hma_none] at hxm; cases hxm
          simp only [h1, beq_self_eq_true, ↓reduceIte, List.length_cons]
          omega
    exact haux (List.range n) fun v hv => List.mem_range.mp hv
  have hpot : phasePotential n c (initPhase n s) ≤ 5 * n := by
    unfold phasePotential
    have hact_eq : activeBlossomCount (initPhase n s) = activeBlossomCount s := rfl
    rw [hact_eq]
    have hge2 : 2 ≤ sVertCount n (initPhase n s) := le_trans hunm hs_ge_unm
    have hn2 : 2 ≤ n := le_trans hge2 (sVertCount_le_n n (initPhase n s))
    split_ifs <;> omega
  have hiter := edmondsPhaseStep_iter_augments hW hcsym hceven hcbound (5 * n) (initPhase n s)
    hinit (by simp only [unmatchedCount_eq]; exact hunm) hpot
  refine ⟨hiter.1, hiter.2.2.1, hiter.2.2.2.1, hiter.2.2.2.2.1, hiter.2.2.2.2.2⟩

/-- Full specification of `edmondsSolveEven n c` on even `n` with symmetric nonnegative even
costs `c ≤ 2 * W`: returns a dual-feasible `EdmondsBaseInv` state whose `mate` is a global
minimum-weight perfect matching on `K_n`, together with polynomial bounds on `blossoms.length`,
all vertex duals `y`, and all blossom duals. -/
theorem edmondsSolveEven_spec {n : ℕ} {c : ℕ → ℕ → ℤ} {W : ℤ}
    (heven_n : Even n) (hW : 0 ≤ W)
    (hcsym : ∀ u < n, ∀ v < n, c u v = c v u)
    (hcnonneg : ∀ u < n, ∀ v < n, 0 ≤ c u v)
    (hceven : ∀ u < n, ∀ v < n, Even (c u v))
    (hcbound : ∀ u < n, ∀ v < n, c u v ≤ 2 * W) :
    let s := edmondsSolveEven n c
    EdmondsBaseInv n c s ∧
    IsPerfectMatching n s.mate ∧
    (∀ mate', IsPerfectMatching n mate' →
      doubleMatchingCost n c s.mate ≤ doubleMatchingCost n c mate') ∧
    s.blossoms.length ≤ (n / 2) * (5 * n + 1) ∧
    (∀ v < n,
      -(((n / 2) * (5 * n + 1) : ℕ) : ℤ) * W ≤ s.y.getD v 0 ∧
      s.y.getD v 0 ≤ (((n / 2) * (5 * n + 1) : ℕ) : ℤ) * W) ∧
    (∀ i < s.blossoms.length,
      -(2 * (((n / 2) * (5 * n + 1) : ℕ) : ℤ) * W) ≤ (s.blossoms.getD i defaultBlossom).dual ∧
      (s.blossoms.getD i defaultBlossom).dual ≤ 2 * (((n / 2) * (5 * n + 1) : ℕ) : ℤ) * W) := by
  -- Induction on `k ≤ n / 2` phases:
  have hphase_iter : ∀ k ≤ n / 2,
      let sk := (edmondsPhase n c)^[k] (initEdmondsState n)
      EdmondsBaseInv n c sk ∧
      unmatchedCount n sk + 2 * k = n ∧
      sk.blossoms.length ≤ k * (5 * n + 1) ∧
      (∀ v < n,
        -((k * (5 * n + 1) : ℕ) : ℤ) * W ≤ sk.y.getD v 0 ∧
        sk.y.getD v 0 ≤ ((k * (5 * n + 1) : ℕ) : ℤ) * W) ∧
      (∀ i < sk.blossoms.length,
        -(2 * ((k * (5 * n + 1) : ℕ) : ℤ) * W) ≤ (sk.blossoms.getD i defaultBlossom).dual ∧
        (sk.blossoms.getD i defaultBlossom).dual ≤ 2 * ((k * (5 * n + 1) : ℕ) : ℤ) * W) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨edmondsBaseInv_initEdmondsState hcnonneg, ?_, by simp [initEdmondsState_eq],
        fun v hv => by
          simp only [initEdmondsState_eq]
          rw [Function.iterate_zero_apply, getD_replicate _ _ _ _ hv]
          exact ⟨by simp, by simp⟩,
        fun i hi => by simp [initEdmondsState_eq] at hi⟩
      simp only [unmatchedCount_eq]
      rw [Function.iterate_zero_apply]
      have hfil : ((List.range n).filter fun v =>
          ((initEdmondsState n).mate.getD v none).isNone) = List.range n := by
        apply List.filter_eq_self.mpr
        intro v hv
        rw [List.mem_range] at hv
        simp only [initEdmondsState_eq]
        rw [getD_replicate _ _ _ _ hv]; rfl
      rw [hfil, List.length_range]; omega
    | succ k ih =>
      intro hk
      obtain ⟨hbk, hunmk, hblk, hyk, hdk⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hunm_ge2 : 2 ≤ unmatchedCount n ((edmondsPhase n c)^[k] (initEdmondsState n)) := by
        rcases heven_n with ⟨h, hh⟩; omega
      obtain ⟨hb', hunm', hbl', hy', hd'⟩ :=
        edmondsPhase_spec hW hcsym hceven hcbound hbk hunm_ge2
      refine ⟨hb', by omega, by nlinarith, ?_, ?_⟩
      · intro v hv
        have h1 := hyk v hv
        have h2 := hy' v hv
        push_cast at h1 h2 ⊢
        constructor <;> nlinarith
      · intro i hi
        have h2 := hd' i hi
        by_cases hilt : i < ((edmondsPhase n c)^[k] (initEdmondsState n)).blossoms.length
        · have h1 := hdk i hilt
          have h2' := h2.1 hilt
          push_cast at h1 h2' ⊢
          constructor <;> nlinarith
        · have h2' := h2.2 (by omega)
          push_cast at h2' ⊢
          have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
          constructor <;> nlinarith
  obtain ⟨hbfin, hunmfin, hblfin, hyfin, hdfin⟩ := hphase_iter (n / 2) le_rfl
  set s := edmondsSolveEven n c
  have hs_def : s = (edmondsPhase n c)^[n / 2] (initEdmondsState n) := rfl
  have hunm0 : unmatchedCount n s = 0 := by rw [hs_def]; rcases heven_n with ⟨h, hh⟩; omega
  have hpm : IsPerfectMatching n s.mate := by
    refine ⟨hbfin.mate_ok, fun u hu => ?_⟩
    by_contra hnot
    have hnone : (s.mate.getD u none).isNone = true := by
      cases hm : s.mate.getD u none with
      | none => rfl
      | some _ => rw [hm] at hnot; exact absurd rfl hnot
    have hmem : u ∈ (List.range n).filter fun v => (s.mate.getD v none).isNone :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hu, hnone⟩
    have hpos : 0 < unmatchedCount n s := List.length_pos_iff_exists_mem.mpr ⟨u, hmem⟩
    omega
  have hopt : ∀ mate', IsPerfectMatching n mate' →
      doubleMatchingCost n c s.mate ≤ doubleMatchingCost n c mate' := by
    refine isMinWeightPerfectMatching_of_complementary_slackness hbfin.isDualFeasible hpm
      hbfin.mate_tight ?_
    intro B hB hact _
    exact active_blossom_full hbfin hB hact
  exact ⟨hbfin, hpm, hopt, hblfin, hyfin, hdfin⟩

/-- `minCostEntry n c` is `≤ 0` and `≤ c u v` for all `u, v < n`. -/
lemma minCostEntry_le (n : ℕ) (c : ℕ → ℕ → ℤ) :
    minCostEntry n c ≤ 0 ∧ ∀ u < n, ∀ v < n, minCostEntry n c ≤ c u v := by
  have hfold_min : ∀ (L : List ℕ) (f : ℕ → ℤ) (a : ℤ),
      L.foldl (fun acc x => min acc (f x)) a ≤ a ∧
      ∀ x ∈ L, L.foldl (fun acc y => min acc (f y)) a ≤ f x := by
    intro L f a
    induction L generalizing a with
    | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x rest ih =>
      rw [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (min a (f x))
      refine ⟨le_trans h1 (min_le_left a (f x)), fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact le_trans h1 (min_le_right a (f y))
      · exact h2 y hyr
  have houter : ∀ (L : List ℕ) (a : ℤ),
      L.foldl (fun acc u => (List.range n).foldl (fun acc2 v => min acc2 (c u v)) acc) a ≤ a ∧
      ∀ u ∈ L, ∀ v < n,
        L.foldl (fun acc u => (List.range n).foldl (fun acc2 v => min acc2 (c u v)) acc) a ≤
          c u v := by
    intro L a
    induction L generalizing a with
    | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons u rest ih =>
      rw [List.foldl_cons]
      set a1 := (List.range n).foldl (fun acc2 v => min acc2 (c u v)) a
      have ha1 := hfold_min (List.range n) (c u) a
      have ⟨h1, h2⟩ := ih a1
      refine ⟨le_trans h1 ha1.1, fun x hx v hv => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact le_trans h1 (ha1.2 v (List.mem_range.mpr hv))
      · exact h2 x hxr v hv
  have hfin := houter (List.range n) 0
  exact ⟨hfin.1, fun u hu v hv => hfin.2 u (List.mem_range.mpr hu) v hv⟩

/-- Shifting and doubling edge costs shifts `doubleMatchingCost` of every perfect matching by the
exact same constant `-2 * n * m`. -/
private lemma doubleMatchingCost_shift_double {n : ℕ} (c : ℕ → ℕ → ℤ) (m : ℤ)
    {mate : List (Option ℕ)} (hpm : IsPerfectMatching n mate) :
    doubleMatchingCost n (fun u v => 2 * (c u v - m)) mate =
      2 * doubleMatchingCost n c mate - 2 * (n : ℤ) * m := by
  simp only [doubleMatchingCost_eq_sum]
  have haux : ∀ L : List ℕ, (∀ u ∈ L, u < n) →
      (L.map fun u => match mate.getD u none with | some v => 2 * (c u v - m) | none => 0).sum =
      2 * (L.map fun u => match mate.getD u none with | some v => c u v | none => 0).sum -
        2 * (L.length : ℤ) * m := by
    intro L hL
    induction L with
    | nil => simp
    | cons u rest ih =>
      have hu := hL u List.mem_cons_self
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpm.2 u hu)
      have ih' := ih fun x hx => hL x (List.mem_cons_of_mem u hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, hv]
      push_cast
      linarith
  have hfin := haux (List.range n) fun u hu => List.mem_range.mp hu
  rwa [List.length_range] at hfin

/-- **Edmonds' Minimum-Weight Perfect Matching Correctness**: on any complete graph `K_n` with
even `n` and arbitrary symmetric integer edge weights `c`, `edmondsMinWeightPerfectMatching n c`
returns a perfect matching minimizing `doubleMatchingCost n c` (and `matchingCost n c`) over all
perfect matchings on `K_n`. -/
theorem edmondsMinWeightPerfectMatching_spec {n : ℕ} {c : ℕ → ℕ → ℤ}
    (heven_n : Even n) (hcsym : ∀ u < n, ∀ v < n, c u v = c v u) :
    let mate := edmondsMinWeightPerfectMatching n c
    IsPerfectMatching n mate ∧
    (∀ mate', IsPerfectMatching n mate' →
      doubleMatchingCost n c mate ≤ doubleMatchingCost n c mate') ∧
    (∀ mate', IsPerfectMatching n mate' →
      matchingCost n c mate ≤ matchingCost n c mate') := by
  set m := minCostEntry n c
  set cEven := fun u v => 2 * (c u v - m)
  have hm_le := minCostEntry_le n c
  -- Existence of a finite upper bound `W ≥ 0` on `cEven u v / 2`:
  have hW_ex : ∃ W : ℤ, 0 ≤ W ∧ ∀ u < n, ∀ v < n, cEven u v ≤ 2 * W := by
    have hmax : ∀ (L : List ℕ) (f : ℕ → ℤ), ∃ M : ℤ, 0 ≤ M ∧ ∀ x ∈ L, f x ≤ M := by
      intro L f
      induction L with
      | nil => exact ⟨0, le_rfl, fun _ h => by cases h⟩
      | cons a rest ih =>
        obtain ⟨M, hM0, hM⟩ := ih
        exact ⟨max M (f a), le_trans hM0 (le_max_left _ _), fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact le_max_right _ _
          · exact le_trans (hM x hxr) (le_max_left _ _)⟩
    have hmax2 : ∀ L : List ℕ, ∃ M : ℤ, 0 ≤ M ∧ ∀ u ∈ L, ∀ v < n, c u v - m ≤ M := by
      intro L
      induction L with
      | nil => exact ⟨0, le_rfl, fun _ h => by cases h⟩
      | cons u rest ih =>
        obtain ⟨M1, hM10, hM1⟩ := hmax (List.range n) (fun v => c u v - m)
        obtain ⟨M2, hM20, hM2⟩ := ih
        refine ⟨max M1 M2, le_trans hM10 (le_max_left _ _), fun x hx v hv => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_trans (hM1 v (List.mem_range.mpr hv)) (le_max_left _ _)
        · exact le_trans (hM2 x hxr v hv) (le_max_right _ _)
    obtain ⟨W, hW0, hWb⟩ := hmax2 (List.range n)
    exact ⟨W, hW0, fun u hu v hv => by
      have := hWb u (List.mem_range.mpr hu) v hv
      dsimp only [cEven]; linarith⟩
  obtain ⟨W, hW0, hWbound⟩ := hW_ex
  have hspec := edmondsSolveEven_spec heven_n hW0
    (fun u hu v hv => by dsimp only [cEven]; rw [hcsym u hu v hv])
    (fun u hu v hv => by have := hm_le.2 u hu v hv; dsimp only [cEven]; linarith)
    (fun u _ v _ => ⟨c u v - m, by dsimp only [cEven]; ring⟩)
    hWbound
  have hmate_eq : edmondsMinWeightPerfectMatching n c = (edmondsSolveEven n cEven).mate := rfl
  rw [hmate_eq]
  refine ⟨hspec.2.1, ?_, ?_⟩
  · intro mate' hpm'
    have hopt := hspec.2.2.1 mate' hpm'
    rw [doubleMatchingCost_shift_double c m hspec.2.1,
      doubleMatchingCost_shift_double c m hpm'] at hopt
    linarith
  · intro mate' hpm'
    have hopt := hspec.2.2.1 mate' hpm'
    rw [doubleMatchingCost_shift_double c m hspec.2.1,
      doubleMatchingCost_shift_double c m hpm',
      doubleMatchingCost_eq_two_mul_matchingCost hcsym hspec.2.1.1,
      doubleMatchingCost_eq_two_mul_matchingCost hcsym hpm'.1] at hopt
    linarith

end Papers.arxiv_2311_17010
