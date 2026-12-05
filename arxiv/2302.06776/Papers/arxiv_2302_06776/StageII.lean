module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.StageIIScans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage II (Algorithm 1) and Main Theorem ($O(|C|^2 n^2)$ Minimum-Link Tour)

This module implements Stage II (`Algorithm 1`, `main.tex:699-759`, ) in
`Cslib.Algorithms.Lean.TimeM`, proves its exact $O(|C| \cdot (n+1)^2)$ running time and exact
path-reconstruction invariant, and combines Stage I (`runStageIM`) and Stage II (`runStageIIM`)
into `computeMinLinkTourM` to establish the main theorem (`main.tex:607-609`).

## Main definitions

* `RecoveryStepOut`: Output of one backward recovery step (`recoveryStepM`).
* `recoveryStepM`: Single-segment backward recovery step (Algorithm 1, `main.tex:699-759`).
* `runStageIIM`: Full Stage II backward traversal and path simplification (`main.tex:603, 688-697`).
* `computeMinLinkTourM`: Complete two-stage algorithm computing a minimum-link $C$-oriented tour.

## Main results

* `recoveryStepM_spec`: Correctness and $O(|C| \cdot (i + 1))$ tick bound for `recoveryStepM`.
* `runStageIIM_spec`: Exact minimum-link tour reconstruction and $O(|C| \cdot (n+1)^2)$ tick bound
  for Stage II (`main.tex:603`).
* `main_theorem_minLink_tour_algorithm`: Main Theorem (`main.tex:607-609`) — computes a
  minimum-link $C$-oriented tour with strictly positive link lengths in $O(|C|^2 (n+1)^2)$ ticks.
* `main_theorem_minLink_tour_algorithm_pos`: Main Theorem for `1 ≤ n` with bound
  `K * C.card ^ 2 * n ^ 2`.
-/

public section

namespace Papers.arxiv_2302_06776

open Cslib.Algorithms.Lean

/-! ### Algorithm 1 (`recoveryStepM`) and specification -/

/-- Output of a single backward recovery step (`recoveryStepM`, Algorithm 1 `main.tex:699-759`). -/
@[ext]
public structure RecoveryStepOut (C : OrientationSet) where
  /-- Orientation of the recovered predecessor interval on `e_i`. -/
  dir : Plane
  /-- Recovered predecessor point `p' ∈ e_i`. -/
  point : Plane
  /-- `false` if `(dir, point)` lies in `I(e_i, dir)`, `true` if in `I^+(e_i, dir)`. -/
  isPlus : Bool
  /-- Recovered `C`-oriented subpath from `point` (starting in `dir`) to `p_cur`
  (ending in `c_cur`). -/
  segPath : COrientedPath C

/-- **Algorithm 1 (`SubPath Recovery`, `main.tex:699-759`, )**:
given consecutive segments `e = e_i`, `e' = e_{i+1}`, their Stage I layer states `st_prev`,
`st_cur`, and a current state `(c_cur, p_cur, isPlus_cur)` on `e'`, recovers a predecessor
`(dir, point, isPlus)` on `e` and an explicit `C`-oriented subpath from `point` to `p_cur` of
length `curL - prevL + 1` in `O(|C| * (i + 1))` ticks. -/
public noncomputable def recoveryStepM {C : OrientationSet} (e e' : OrientedSegment C)
    (st_prev : LayerState C e.len) (st_cur : LayerState C e'.len)
    (c_cur p_cur : Plane) (isPlus_cur : Bool) : TimeM ℕ (RecoveryStepOut C) :=
  let fallback : RecoveryStepOut C :=
    { dir := c_cur, point := e.base, isPlus := false,
      segPath := ⟨e.base, [], fun _ h ↦ by simp at h⟩ }
  let curL := st_cur.dist + if isPlus_cur then 1 else 0
  let Δd := curL - st_prev.dist
  let _ := Classical.propDecidable (c_cur ∈ C.dirs)
  if hccur : c_cur ∈ C.dirs then
    if Δd = 0 then do
      let res ← findPtInListM e c_cur p_cur (st_prev.I c_cur).list
      match res with
      | some (p', t) =>
        let _ := Classical.propDecidable (0 ≤ t)
        if ht : 0 ≤ t then
          pure { dir := c_cur, point := p', isPlus := false,
                 segPath := mkPath1 p' c_cur t hccur ht }
        else pure fallback
      | none => pure fallback
    else if Δd = 1 then do
      let res0 ← findPtInListM e c_cur p_cur (st_prev.IPlus c_cur).list
      match res0 with
      | some (p', t) =>
        let _ := Classical.propDecidable (0 ≤ t)
        if ht : 0 ≤ t then
          pure { dir := c_cur, point := p', isPlus := true,
                 segPath := mkPath1 p' c_cur t hccur ht }
        else pure fallback
      | none =>
        let res1 ← findPsiAcrossDirsM e st_prev.I c_cur p_cur C.dirList
        match res1 with
        | some (c_a, p', t₁, t₂) =>
          let _ := Classical.propDecidable (c_a ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_a ≠ c_cur)
          if hok : c_a ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_a ≠ c_cur then
            pure { dir := c_a, point := p', isPlus := false,
                   segPath := mkPath2 p' c_a c_cur t₁ t₂ hok.1 hccur hok.2.1 hok.2.2.1 hok.2.2.2 }
          else pure fallback
        | none => pure fallback
    else if Δd = 2 then do
      let resNA ← findNonAdjNonemptyDirM e st_prev.I c_cur C.dirList
      match resNA with
      | some (c_a, p') =>
        let _ := Classical.propDecidable (c_a ∈ C.dirs ∧ ¬ IsAdjDir C c_a c_cur)
        if hok : c_a ∈ C.dirs ∧ ¬ IsAdjDir C c_a c_cur then do
          let _ ← TimeM.tick 3
          pure { dir := c_a, point := p', isPlus := false,
                 segPath := mkPath3OfNonAdj p' p_cur c_a c_cur hok.1 hccur hok.2 }
        else pure fallback
      | none =>
        let resP ← findPsiAcrossDirsM e st_prev.IPlus c_cur p_cur C.dirList
        match resP with
        | some (c_b, p', t₁, t₂) =>
          let _ := Classical.propDecidable (c_b ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_b ≠ c_cur)
          if hok : c_b ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_b ≠ c_cur then
            pure { dir := c_b, point := p', isPlus := true,
                   segPath := mkPath2 p' c_b c_cur t₁ t₂ hok.1 hccur hok.2.1 hok.2.2.1 hok.2.2.2 }
          else pure fallback
        | none =>
          let resD ← findDeltaAcrossDirsM e st_prev.I p_cur C.dirList
          match resD with
          | some (c_d, c_m, p', t₁, t₂) =>
            let _ := Classical.propDecidable
              (c_d ∈ C.dirs ∧ c_m ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_m ≠ c_d)
            if hok : c_d ∈ C.dirs ∧ c_m ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_m ≠ c_d then do
              let _ ← TimeM.tick 3
              pure { dir := c_d, point := p', isPlus := false,
                     segPath := mkPath3OfDelta p' c_d c_m c_cur t₁ t₂ hok.1 hok.2.1 hccur
                       hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2 }
            else pure fallback
          | none => pure fallback
    else do
      -- `Δd = 3`: Case C (`st_cur.dist = st_prev.dist + 2`, `isPlus_cur = true`), Claim 5.
      let resAny ← findNonemptyDirM e st_prev.I C.dirList
      match resAny with
      | some (c_a, p') =>
        let _ := Classical.propDecidable (c_a ∈ C.dirs)
        if hca : c_a ∈ C.dirs then do
          let _ ← TimeM.tick 4
          pure { dir := c_a, point := p', isPlus := false,
                 segPath := mkPath4OfClaim5 p' p_cur c_a c_cur hca hccur }
        else pure fallback
      | none => pure fallback
  else pure fallback

/-- Correctness and $O(|C| \cdot (i + 1))$ tick bound for `recoveryStepM` (Algorithm 1). -/
public theorem recoveryStepM_spec {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (hne_st : n = 0 → inst.s ≠ inst.t) {i : ℕ} (hi : i ≤ n)
    (st_prev : LayerState C (inst.extSeg ⟨i, by omega⟩).len)
    (hinv : StageILayerInv inst i (by omega) st_prev)
    {c_cur p_cur : Plane} (hccur : c_cur ∈ C.dirs) (isPlus_cur : Bool)
    (hp_cur : p_cur ∈ (if isPlus_cur then
      ((stepStageIM (inst.extSeg ⟨i, by omega⟩) (inst.extSeg ⟨i + 1, by omega⟩) st_prev).ret).IPlus
        c_cur
      else
      ((stepStageIM (inst.extSeg ⟨i, by omega⟩) (inst.extSeg ⟨i + 1, by omega⟩) st_prev).ret).I
        c_cur).unionSet (inst.extSeg ⟨i + 1, by omega⟩)) :
    let e := inst.extSeg ⟨i, by omega⟩
    let e' := inst.extSeg ⟨i + 1, by omega⟩
    let st_cur := (stepStageIM e e' st_prev).ret
    let res := recoveryStepM e e' st_prev st_cur c_cur p_cur isPlus_cur
    let out := res.ret
    let prevL := st_prev.dist + if out.isPlus then 1 else 0
    let curL := st_cur.dist + if isPlus_cur then 1 else 0
    out.dir ∈ C.dirs ∧
    out.point ∈ (if out.isPlus then st_prev.IPlus out.dir else st_prev.I out.dir).unionSet e ∧
    out.segPath.start = out.point ∧
    out.segPath.endpoint = p_cur ∧
    (∃ hne : out.segPath.links ≠ [],
      (out.segPath.links.head hne).dir = out.dir ∧
      (out.segPath.links.getLast hne).dir = c_cur) ∧
    prevL ≤ curL ∧
    out.segPath.length = curL - prevL + 1 ∧
    res.time ≤ 16 * C.card * (i + 1) := by
  let e := inst.extSeg ⟨i, by omega⟩
  let e' := inst.extSeg ⟨i + 1, by omega⟩
  let st_cur := (stepStageIM e e' st_prev).ret
  have hdisj : Disjoint e.toSet e'.toSet := inst.consecutive_disjoint hne_st i hi
  let p0 := (computeAllDirsM IntervalList.empty (computePlus0M e e' st_prev) C.dirList).ret
  let p1 := (computeAllDirsM IntervalList.empty (computePlus1M e e' st_prev) C.dirList).ret
  let p2 := (computeAllDirsM IntervalList.empty (computePlus2M e e' st_prev) C.dirList).ret
  have hp0_eq : (p0 c_cur).unionSet e' = PT ((st_prev.I c_cur).unionSet e) c_cur ∩ e'.toSet := by
    dsimp only [p0]
    rw [(computeAllDirsM_spec IntervalList.empty (computePlus0M e e' st_prev) C.dirList).1 c_cur
      (C.mem_dirList_iff.2 hccur), computePlus0M_eq]
    exact (mapPtListM_spec e e' (st_prev.I c_cur) hccur).1
  have hp1_eq : (p1 c_cur).unionSet e' =
      (PT ((st_prev.IPlus c_cur).unionSet e) c_cur ∪
       ⋃ c_a ∈ C.dirs, if c_a = c_cur then ∅ else psi ((st_prev.I c_a).unionSet e) c_a c_cur) ∩
        e'.toSet := by
    dsimp only [p1]
    rw [(computeAllDirsM_spec IntervalList.empty (computePlus1M e e' st_prev) C.dirList).1 c_cur
      (C.mem_dirList_iff.2 hccur)]
    exact (computePlus1M_spec hdisj st_prev hccur hinv.lemma31 (2 * i + 1) hinv.card_bound).1
  have hp2_eq :
      ((∃ c_a ∈ C.dirs, (st_prev.I c_a).list ≠ [] ∧ ¬ IsAdjDir C c_a c_cur) ∧
        (p2 c_cur).unionSet e' = e'.toSet ∨
       (∀ c_a ∈ C.dirs, (st_prev.I c_a).list ≠ [] → IsAdjDir C c_a c_cur) ∧
        (p2 c_cur).unionSet e' =
          ((⋃ c_d ∈ C.dirs, deltaRegion C ((st_prev.I c_d).unionSet e) c_d) ∪
           (⋃ c_b ∈ C.dirs, if c_b = c_cur then ∅ else
             psi ((st_prev.IPlus c_b).unionSet e) c_b c_cur)) ∩ e'.toSet) := by
    dsimp only [p2]
    rw [(computeAllDirsM_spec IntervalList.empty (computePlus2M e e' st_prev) C.dirList).1 c_cur
      (C.mem_dirList_iff.2 hccur)]
    exact (computePlus2M_spec st_prev hccur hinv.nonempty hinv.par_full
      (2 * i + 1) hinv.card_bound).1
  have hstep_unfold : st_cur =
      if C.dirList.any (fun c ↦ !(p0 c).list.isEmpty) then
        { dist := st_prev.dist, I := p0, IPlus := p1 }
      else if C.dirList.any (fun c ↦ !(p1 c).list.isEmpty) then
        { dist := st_prev.dist + 1, I := p1, IPlus := p2 }
      else
        { dist := st_prev.dist + 2, I := p2,
          IPlus := fun _ ↦ IntervalList.singleton (SubInterval.full e'.len_nonneg) } := by
    dsimp only [st_cur]
    rw [stepStageIM_eq]
    simp only [TimeM.ret_bind, p0, p1, p2]
    split_ifs <;> rfl
  have hcases :
      let curL := st_cur.dist + if isPlus_cur then 1 else 0
      st_prev.dist ≤ curL ∧ curL ≤ st_prev.dist + 3 ∧
      (curL = st_prev.dist → p_cur ∈ (p0 c_cur).unionSet e') ∧
      (curL = st_prev.dist + 1 → p_cur ∈ (p1 c_cur).unionSet e') ∧
      (curL = st_prev.dist + 2 → p_cur ∈ (p2 c_cur).unionSet e') := by
    change p_cur ∈ (if isPlus_cur then st_cur.IPlus c_cur else st_cur.I c_cur).unionSet e' at hp_cur
    rw [hstep_unfold] at hp_cur ⊢
    cases isPlus_cur with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hp_cur ⊢
      split_ifs at hp_cur ⊢ <;> dsimp only at hp_cur ⊢ <;>
        refine ⟨by omega, by omega,
          fun h ↦ by first | exact hp_cur | omega,
          fun h ↦ by first | exact hp_cur | omega,
          fun h ↦ by first | exact hp_cur | omega⟩
    | true =>
      simp only [↓reduceIte] at hp_cur ⊢
      split_ifs at hp_cur ⊢ <;> dsimp only at hp_cur ⊢ <;>
        refine ⟨by omega, by omega,
          fun h ↦ by omega,
          fun h ↦ by first | exact hp_cur | omega,
          fun h ↦ by first | exact hp_cur | omega⟩
  have hC4 : 4 ≤ C.card := C.four_le_card
  have hdirLen : C.dirList.length = C.card := C.dirList_length
  have hcardI : ∀ c ∈ C.dirList, (st_prev.I c).card ≤ 2 * i + 1 := fun c hc ↦
    (hinv.card_bound c (C.mem_dirList_iff.1 hc)).1
  have hcardIP : ∀ c ∈ C.dirList, (st_prev.IPlus c).card ≤ 2 * i + 1 := fun c hc ↦
    (hinv.card_bound c (C.mem_dirList_iff.1 hc)).2
  have hdirMem : ∀ c ∈ C.dirList, c ∈ C.dirs := fun c hc ↦ C.mem_dirList_iff.1 hc
  change
    let res := recoveryStepM e e' st_prev st_cur c_cur p_cur isPlus_cur
    let out := res.ret
    let prevL := st_prev.dist + if out.isPlus then 1 else 0
    let curL := st_cur.dist + if isPlus_cur then 1 else 0
    out.dir ∈ C.dirs ∧
    out.point ∈ (if out.isPlus then st_prev.IPlus out.dir else st_prev.I out.dir).unionSet e ∧
    out.segPath.start = out.point ∧ out.segPath.endpoint = p_cur ∧
    (∃ hne : out.segPath.links ≠ [],
      (out.segPath.links.head hne).dir = out.dir ∧
      (out.segPath.links.getLast hne).dir = c_cur) ∧
    prevL ≤ curL ∧ out.segPath.length = curL - prevL + 1 ∧
    res.time ≤ 16 * C.card * (i + 1)
  unfold recoveryStepM
  dsimp only
  rw [dite_eq_left hccur]
  set curL := st_cur.dist + if isPlus_cur then 1 else 0
  set Δd := curL - st_prev.dist
  have hΔle : Δd ≤ 3 := by omega
  have hcurL_ge : st_prev.dist ≤ curL := hcases.1
  by_cases h0 : Δd = 0
  · rw [ite_eq_left h0]
    have hp0 : p_cur ∈ (p0 c_cur).unionSet e' := hcases.2.2.1 (by omega)
    rw [hp0_eq] at hp0
    have hscan := findPtInListM_spec e c_cur p_cur (st_prev.I c_cur).list
    have hcard_c : (st_prev.I c_cur).list.length ≤ 2 * i + 1 := (hinv.card_bound c_cur hccur).1
    cases hres : (findPtInListM e c_cur p_cur (st_prev.I c_cur).list).ret with
    | none =>
      exfalso
      obtain ⟨p', hp', t, ht, hpeq⟩ := mem_PT_iff.1 hp0.1
      obtain ⟨iv, hiv, hp'_iv⟩ := (IntervalList.mem_unionSet_iff e (st_prev.I c_cur)).1 hp'
      exact hscan.2.2 hres iv hiv (mem_PT_iff.2 ⟨p', hp'_iv, t, ht, hpeq⟩)
    | some val =>
      rcases val with ⟨p', t⟩
      obtain ⟨⟨iv, hiv, hp'_iv⟩, ht, hpeq⟩ := hscan.2.1 p' t hres
      simp only [TimeM.ret_bind, TimeM.time_bind, hres, dite_eq_left ht, TimeM.ret_pure,
        TimeM.time_pure, add_zero, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hs, he, hl, hne, hhd, hgl⟩ := mkPath1_spec p' c_cur t hccur ht
      refine ⟨hccur, (IntervalList.mem_unionSet_iff e (st_prev.I c_cur)).2 ⟨iv, hiv, hp'_iv⟩,
        hs, he.trans hpeq.symm, ⟨hne, hhd, hgl⟩, by omega, by rw [hl]; omega, ?_⟩
      nlinarith [hscan.1]
  · rw [ite_eq_right h0]
    by_cases h1 : Δd = 1
    · rw [ite_eq_left h1]
      have hp1 : p_cur ∈ (p1 c_cur).unionSet e' := hcases.2.2.2.1 (by omega)
      rw [hp1_eq] at hp1
      have hscan0 := findPtInListM_spec e c_cur p_cur (st_prev.IPlus c_cur).list
      have hcard_p : (st_prev.IPlus c_cur).list.length ≤ 2 * i + 1 :=
        (hinv.card_bound c_cur hccur).2
      cases hres0 : (findPtInListM e c_cur p_cur (st_prev.IPlus c_cur).list).ret with
      | some val =>
        rcases val with ⟨p', t⟩
        obtain ⟨⟨iv, hiv, hp'_iv⟩, ht, hpeq⟩ := hscan0.2.1 p' t hres0
        simp only [TimeM.ret_bind, TimeM.time_bind, hres0, dite_eq_left ht, TimeM.ret_pure,
          TimeM.time_pure, add_zero, ↓reduceIte]
        obtain ⟨hs, he, hl, hne, hhd, hgl⟩ := mkPath1_spec p' c_cur t hccur ht
        refine ⟨hccur, (IntervalList.mem_unionSet_iff e (st_prev.IPlus c_cur)).2 ⟨iv, hiv, hp'_iv⟩,
          hs, he.trans hpeq.symm, ⟨hne, hhd, hgl⟩, by omega, by rw [hl]; omega, ?_⟩
        nlinarith [hscan0.1]
      | none =>
        have hscan1 := findPsiAcrossDirsM_spec e st_prev.I c_cur p_cur (2 * i + 1) C.dirList hcardI
        cases hres1 : (findPsiAcrossDirsM e st_prev.I c_cur p_cur C.dirList).ret with
        | none =>
          exfalso
          rcases hp1.1 with hpt | hpsiU
          · obtain ⟨p', hp', t, ht, hpeq⟩ := mem_PT_iff.1 hpt
            obtain ⟨iv, hiv, hp'_iv⟩ :=
              (IntervalList.mem_unionSet_iff e (st_prev.IPlus c_cur)).1 hp'
            exact hscan0.2.2 hres0 iv hiv (mem_PT_iff.2 ⟨p', hp'_iv, t, ht, hpeq⟩)
          · obtain ⟨c_a, hca, hpsi⟩ := Set.mem_iUnion₂.1 hpsiU
            by_cases hceq : c_a = c_cur
            · simp [hceq] at hpsi
            · simp only [hceq, ↓reduceIte] at hpsi
              exact hscan1.2.2 hres1 c_a (C.mem_dirList_iff.2 hca) hceq hpsi
        | some val =>
          rcases val with ⟨c_a, p', t₁, t₂⟩
          obtain ⟨hca_l, hne_ca, hp'_in, ht1, ht2, hpeq⟩ := hscan1.2.1 c_a p' t₁ t₂ hres1
          have hok : c_a ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_a ≠ c_cur :=
            ⟨C.mem_dirList_iff.1 hca_l, ht1, ht2, hne_ca⟩
          simp only [TimeM.ret_bind, TimeM.time_bind, hres0, hres1, dite_eq_left hok,
            TimeM.ret_pure, TimeM.time_pure, add_zero, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
            mkPath2_spec p' c_a c_cur t₁ t₂ hok.1 hccur ht1 ht2 hne_ca
          refine ⟨hok.1, hp'_in, hs, he.trans hpeq.symm, ⟨hne, hhd, hgl⟩, by omega,
            by rw [hl]; omega, ?_⟩
          have ht0 := hscan0.1
          have ht1' := hscan1.1
          rw [hdirLen] at ht1'
          nlinarith
    · rw [ite_eq_right h1]
      by_cases h2 : Δd = 2
      · rw [ite_eq_left h2]
        have hp2 : p_cur ∈ (p2 c_cur).unionSet e' := hcases.2.2.2.2 (by omega)
        have hscanNA := findNonAdjNonemptyDirM_spec e st_prev.I c_cur C.dirList
        cases hresNA : (findNonAdjNonemptyDirM e st_prev.I c_cur C.dirList).ret with
        | some val =>
          rcases val with ⟨c_a, p'⟩
          obtain ⟨hca_l, hna, hp'_in⟩ := hscanNA.2.1 c_a p' hresNA
          have hok : c_a ∈ C.dirs ∧ ¬ IsAdjDir C c_a c_cur := ⟨C.mem_dirList_iff.1 hca_l, hna⟩
          simp only [TimeM.ret_bind, TimeM.time_bind, hresNA, dite_eq_left hok, TimeM.ret_pure,
            TimeM.time_pure, TimeM.time_tick, add_zero, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
            mkPath3OfNonAdj_spec p' p_cur c_a c_cur hok.1 hccur hna
          refine ⟨hok.1, hp'_in, hs, he, ⟨hne, hhd, hgl⟩, by omega, by rw [hl]; omega, ?_⟩
          have htNA := hscanNA.1; rw [hdirLen] at htNA; nlinarith
        | none =>
          have hall_adj : ∀ c_a ∈ C.dirs, (st_prev.I c_a).list ≠ [] → IsAdjDir C c_a c_cur :=
            fun c_a hca hne ↦ hscanNA.2.2 hresNA c_a (C.mem_dirList_iff.2 hca) hne
          have hform : (p2 c_cur).unionSet e' =
              ((⋃ c_d ∈ C.dirs, deltaRegion C ((st_prev.I c_d).unionSet e) c_d) ∪
               (⋃ c_b ∈ C.dirs, if c_b = c_cur then ∅ else
                 psi ((st_prev.IPlus c_b).unionSet e) c_b c_cur)) ∩ e'.toSet := by
            rcases hp2_eq with ⟨⟨c_a, hca, hne, hna⟩, _⟩ | ⟨_, hf⟩
            · exact absurd (hall_adj c_a hca hne) hna
            · exact hf
          rw [hform] at hp2
          have hscanP := findPsiAcrossDirsM_spec e st_prev.IPlus c_cur p_cur (2 * i + 1)
            C.dirList hcardIP
          cases hresP : (findPsiAcrossDirsM e st_prev.IPlus c_cur p_cur C.dirList).ret with
          | some val =>
            rcases val with ⟨c_b, p', t₁, t₂⟩
            obtain ⟨hcb_l, hne_cb, hp'_in, ht1, ht2, hpeq⟩ := hscanP.2.1 c_b p' t₁ t₂ hresP
            have hok : c_b ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_b ≠ c_cur :=
              ⟨C.mem_dirList_iff.1 hcb_l, ht1, ht2, hne_cb⟩
            simp only [TimeM.ret_bind, TimeM.time_bind, hresNA, hresP, dite_eq_left hok,
              TimeM.ret_pure, TimeM.time_pure, add_zero, ↓reduceIte]
            obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
              mkPath2_spec p' c_b c_cur t₁ t₂ hok.1 hccur ht1 ht2 hne_cb
            refine ⟨hok.1, hp'_in, hs, he.trans hpeq.symm, ⟨hne, hhd, hgl⟩, by omega,
              by rw [hl]; omega, ?_⟩
            have htNA := hscanNA.1; have htP := hscanP.1; rw [hdirLen] at htNA htP; nlinarith
          | none =>
            have hscanD := findDeltaAcrossDirsM_spec e st_prev.I p_cur (2 * i + 1)
              C.dirList hdirMem hcardI
            cases hresD : (findDeltaAcrossDirsM e st_prev.I p_cur C.dirList).ret with
            | none =>
              exfalso
              rcases hp2.1 with hdelU | hpsiU
              · obtain ⟨c_d, hcd, hdel⟩ := Set.mem_iUnion₂.1 hdelU
                exact hscanD.2.2 hresD c_d (C.mem_dirList_iff.2 hcd) hdel
              · obtain ⟨c_b, hcb, hpsi⟩ := Set.mem_iUnion₂.1 hpsiU
                by_cases hceq : c_b = c_cur
                · simp [hceq] at hpsi
                · simp only [hceq, ↓reduceIte] at hpsi
                  exact hscanP.2.2 hresP c_b (C.mem_dirList_iff.2 hcb) hceq hpsi
            | some val =>
              rcases val with ⟨c_d, c_m, p', t₁, t₂⟩
              obtain ⟨hcd_l, hcm, hne_cm, hp'_in, ht1, ht2, hpeq⟩ :=
                hscanD.2.1 c_d c_m p' t₁ t₂ hresD
              have hok : c_d ∈ C.dirs ∧ c_m ∈ C.dirs ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ c_m ≠ c_d :=
                ⟨C.mem_dirList_iff.1 hcd_l, hcm, ht1, ht2, hne_cm⟩
              simp only [TimeM.ret_bind, TimeM.time_bind, hresNA, hresP, hresD, dite_eq_left hok,
                TimeM.ret_pure, TimeM.time_pure, TimeM.time_tick, add_zero, Bool.false_eq_true,
                ↓reduceIte]
              obtain ⟨hs, he, hl, hne, hhd, hgl⟩ :=
                mkPath3OfDelta_spec p' c_d c_m c_cur t₁ t₂ hok.1 hcm hccur ht1 ht2 hne_cm
              refine ⟨hok.1, hp'_in, hs, he.trans hpeq.symm, ⟨hne, hhd, hgl⟩, by omega,
                by rw [hl]; omega, ?_⟩
              have htNA := hscanNA.1; have htP := hscanP.1; have htD := hscanD.1
              rw [hdirLen] at htNA htP htD; nlinarith
      · rw [ite_eq_right h2]
        have h3 : Δd = 3 := by omega
        have hscanA := findNonemptyDirM_spec e st_prev.I C.dirList
        cases hresA : (findNonemptyDirM e st_prev.I C.dirList).ret with
        | none =>
          exfalso
          obtain ⟨c_a, hca, hne⟩ := hinv.nonempty
          exact hne (hscanA.2.2 hresA c_a (C.mem_dirList_iff.2 hca))
        | some val =>
          rcases val with ⟨c_a, p'⟩
          obtain ⟨hca_l, hp'_in⟩ := hscanA.2.1 c_a p' hresA
          have hca : c_a ∈ C.dirs := C.mem_dirList_iff.1 hca_l
          simp only [TimeM.ret_bind, TimeM.time_bind, hresA, dite_eq_left hca, TimeM.ret_pure,
            TimeM.time_pure, TimeM.time_tick, add_zero, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hs, he, hl, hne, hhd, hgl⟩ := mkPath4OfClaim5_spec p' p_cur c_a c_cur hca hccur
          refine ⟨hca, hp'_in, hs, he, ⟨hne, hhd, hgl⟩, by omega, by rw [hl]; omega, ?_⟩
          have htA := hscanA.1; rw [hdirLen] at htA; nlinarith

/-! ### Stage II backward loop (`runStageIIM`) and full algorithm (`computeMinLinkTourM`) -/

/-- Backward recursion of Stage II from layer `k` down to layer `0` (`main.tex:603, 693-695`). -/
private noncomputable def runStageIILoopM {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n)
    (layers : (i : Fin (n + 2)) → LayerState C (inst.extSeg i).len) :
    (k : ℕ) → (hk : k ≤ n + 1) → Plane → Plane → Bool → COrientedPath C →
    TimeM ℕ (COrientedPath C)
  | 0, _, _, _, _, acc => pure acc
  | j + 1, hk, c_cur, p_cur, isPlus_cur, acc => do
    let stepOut ← recoveryStepM (inst.extSeg ⟨j, by omega⟩) (inst.extSeg ⟨j + 1, by omega⟩)
      (layers ⟨j, by omega⟩) (layers ⟨j + 1, by omega⟩) c_cur p_cur isPlus_cur
    let _ ← TimeM.tick (stepOut.segPath.length + 1)
    let acc' := stepOut.segPath.concat acc
    runStageIILoopM inst layers j (by omega) stepOut.dir stepOut.point stepOut.isPlus acc'

private theorem runStageIILoopM_spec {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n) (hne_st : n = 0 → inst.s ≠ inst.t)
    (layers : (i : Fin (n + 2)) → LayerState C (inst.extSeg i).len)
    (hinv : ∀ j : Fin (n + 2), StageILayerInv inst j.1 (by omega) (layers j))
    (hrec : ∀ (j : ℕ) (hj : j ≤ n),
      layers ⟨j + 1, by omega⟩ =
        (stepStageIM (inst.extSeg ⟨j, by omega⟩) (inst.extSeg ⟨j + 1, by omega⟩)
          (layers ⟨j, by omega⟩)).ret)
    (hl0 : layers ⟨0, by omega⟩ = initLayer0 inst)
    (targetL : ℕ) (h1target : 1 ≤ targetL) :
    ∀ (k : ℕ) (hk : k ≤ n + 1) (c_cur p_cur : Plane) (isPlus_cur : Bool)
      (acc : COrientedPath C),
      c_cur ∈ C.dirs →
      p_cur ∈ (if isPlus_cur then (layers ⟨k, by omega⟩).IPlus c_cur
        else (layers ⟨k, by omega⟩).I c_cur).unionSet (inst.extSeg ⟨k, by omega⟩) →
      acc.start = p_cur →
      acc.endpoint = inst.t →
      (∃ hne : acc.links ≠ [], (acc.links.head hne).dir = c_cur) →
      (layers ⟨k, by omega⟩).dist + (if isPlus_cur then 1 else 0) ≤ targetL →
      acc.length = targetL - ((layers ⟨k, by omega⟩).dist + if isPlus_cur then 1 else 0) + 1 →
      acc.VisitsInOrder (fun j : Fin (n + 1 - k) ↦ inst.extSeg ⟨k + j.1, by omega⟩) →
      let res := runStageIILoopM inst layers k hk c_cur p_cur isPlus_cur acc
      res.ret.IsTour inst.s inst.t inst.segs ∧
      res.ret.length ≤ targetL ∧
      res.time ≤ 18 * C.card * k ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro hk c_cur p_cur isPlus_cur acc _ hp_cur hacc_s hacc_e _ _ hacc_len hacc_vis
    unfold runStageIILoopM
    simp only [TimeM.ret_pure, TimeM.time_pure]
    have hp_s : p_cur = inst.s := by
      have hp0 := (if isPlus_cur then (layers ⟨0, by omega⟩).IPlus c_cur
        else (layers ⟨0, by omega⟩).I c_cur).unionSet_subset _ hp_cur
      rw [inst.extSeg_zero_toSet, Set.mem_singleton_iff] at hp0
      exact hp0
    have hd0 : (layers ⟨0, by omega⟩).dist = 1 := by rw [hl0, initLayer0_dist]
    have hvis_n : acc.VisitsInOrder inst.segs := by
      obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hacc_vis
      rw [COrientedPath.visitsInOrder_iff]
      refine ⟨fun j ↦ pos ⟨j.1 + 1, by omega⟩,
        fun a b hab ↦ hm ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ (Fin.mk_le_mk.2 (by omega)),
        fun j ↦ ?_⟩
      have hmj := hmem ⟨j.1 + 1, by omega⟩
      have hseg : inst.extSeg ⟨0 + (j.1 + 1), by omega⟩ = inst.segs j := by
        simpa [Nat.zero_add] using inst.extSeg_succ_cast j
      rwa [hseg] at hmj
    refine ⟨(COrientedPath.isTour_iff _ _ _ _).2 ⟨hacc_s.trans hp_s, hacc_e, hvis_n⟩, ?_, by omega⟩
    cases isPlus_cur <;> simp only [hd0, Bool.false_eq_true, ↓reduceIte, add_zero] at hacc_len <;>
      omega
  | succ j ih =>
    intro hk c_cur p_cur isPlus_cur acc hccur hp_cur hacc_s hacc_e ⟨hacc_ne, hacc_hd⟩
      hcurL_le hacc_len hacc_vis
    have hrec_j := hrec j (by omega)
    have hstep := recoveryStepM_spec inst hne_st (by omega : j ≤ n) (layers ⟨j, by omega⟩)
      (hinv ⟨j, by omega⟩) hccur isPlus_cur (hrec_j ▸ hp_cur)
    dsimp only at hstep
    rw [← hrec_j] at hstep
    obtain ⟨hdir', hp', hseg_s, hseg_e, ⟨hseg_ne, hseg_hd, hseg_gl⟩, hprev_le, hseg_len, htime⟩ :=
      hstep
    set stepOut := (recoveryStepM (inst.extSeg ⟨j, by omega⟩) (inst.extSeg ⟨j + 1, by omega⟩)
      (layers ⟨j, by omega⟩) (layers ⟨j + 1, by omega⟩) c_cur p_cur isPlus_cur).ret
    set acc' := stepOut.segPath.concat acc
    have hacc'_s : acc'.start = stepOut.point := (stepOut.segPath.concat_start acc).trans hseg_s
    have hacc'_e : acc'.endpoint = inst.t :=
      (stepOut.segPath.concat_endpoint acc (hacc_s.trans hseg_e.symm)).trans hacc_e
    obtain ⟨hacc'_ne, hacc'_hd⟩ := concat_head_dir stepOut.segPath acc hseg_ne
    have hacc'_len : acc'.length =
        targetL - ((layers ⟨j, by omega⟩).dist + if stepOut.isPlus then 1 else 0) + 1 := by
      have hm := stepOut.segPath.concat_length_of_same_dir acc hseg_ne hacc_ne
        (hseg_gl.trans hacc_hd.symm)
      dsimp only [acc']
      omega
    have hseg_len_le4 : stepOut.segPath.length ≤ 4 := by
      have hd_step : (layers ⟨j + 1, by omega⟩).dist ≤ (layers ⟨j, by omega⟩).dist + 2 := by
        rw [hrec_j, stepStageIM_eq]
        simp only [TimeM.ret_bind]
        split_ifs <;> simp only [TimeM.ret_bind, TimeM.ret_pure] <;> omega
      cases stepOut.isPlus <;> cases isPlus_cur <;> simp_all <;> omega
    have hp'_e : stepOut.point ∈ (inst.extSeg ⟨j, by omega⟩).toSet := by
      cases hfl : stepOut.isPlus <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hp'
      · exact ((layers ⟨j, by omega⟩).I stepOut.dir).unionSet_subset _ hp'
      · exact ((layers ⟨j, by omega⟩).IPlus stepOut.dir).unionSet_subset _ hp'
    have hacc'_vis : acc'.VisitsInOrder
        (fun a : Fin (n + 1 - j) ↦ inst.extSeg ⟨j + a.1, by omega⟩) := by
      have hvis2 : acc.VisitsInOrder
          (fun a : Fin (n - j) ↦ inst.extSeg ⟨j + 1 + a.1, by omega⟩) := by
        obtain ⟨pos2, hm2, hmem2⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hacc_vis
        exact (COrientedPath.visitsInOrder_iff _ _).2
          ⟨fun a ↦ pos2 ⟨a.1, by omega⟩,
           fun a b hab ↦ hm2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab,
           fun a ↦ hmem2 ⟨a.1, by omega⟩⟩
      exact concat_visitsInOrder_cons inst (by omega) (hacc_s.trans hseg_e.symm)
        (hseg_s.symm ▸ hp'_e) hvis2
    have hih := ih (by omega) stepOut.dir stepOut.point stepOut.isPlus acc' hdir' hp'
      hacc'_s hacc'_e ⟨hacc'_ne, hacc'_hd.trans hseg_hd⟩ (by omega) hacc'_len hacc'_vis
    unfold runStageIILoopM
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    refine ⟨hih.1, hih.2.1, ?_⟩
    have hC4 : 4 ≤ C.card := C.four_le_card
    have ht_ih := hih.2.2
    dsimp only [stepOut, acc'] at ht_ih htime hseg_len_le4
    have hsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
    nlinarith

/-- **Stage II (`main.tex:603, 688-697`)**: given the Stage I layer table `layers`, recovers a
minimum-link `C`-oriented tour of `inst` with strictly positive link lengths in
`O(|C| * (n + 1)^2)` ticks. -/
public noncomputable def runStageIIM {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n)
    (layers : (i : Fin (n + 2)) → LayerState C (inst.extSeg i).len) :
    TimeM ℕ (COrientedPath C) := do
  let resT ← findNonemptyDirM (inst.extSeg ⟨n + 1, by omega⟩)
    (layers ⟨n + 1, by omega⟩).I C.dirList
  match resT with
  | some (c_t, p_t) =>
    let _ := Classical.propDecidable (c_t ∈ C.dirs)
    if hct : c_t ∈ C.dirs then do
      let initPath := mkPath1 p_t c_t 0 hct le_rfl
      let raw ← runStageIILoopM inst layers (n + 1) le_rfl c_t p_t false initPath
      let _ ← TimeM.tick (raw.length + 1)
      pure raw.simplify
    else
      pure ⟨inst.s, [], fun _ h ↦ by simp at h⟩
  | none =>
    pure ⟨inst.s, [], fun _ h ↦ by simp at h⟩

/-- Correctness and $O(|C| \cdot (n+1)^2)$ running-time bound for Stage II (`main.tex:603`). -/
public theorem runStageIIM_spec {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (hne_st : n = 0 → inst.s ≠ inst.t) :
    let res := runStageIIM inst (runStageIM inst).ret
    res.ret.IsMinLinkTour inst.s inst.t inst.segs ∧
    res.ret.AllLinksPos ∧
    res.time ≤ 22 * C.card * (n + 1) ^ 2 := by
  let layers := (runStageIM inst).ret
  have hspec := runStagePrefixM_spec inst hne_st (n + 1) le_rfl
  rw [← runStageIM_eq] at hspec
  have hinv : ∀ i : Fin (n + 2), StageILayerInv inst i.1 (by omega) (layers i) := hspec.1
  have hrec : ∀ (j : ℕ) (hj : j ≤ n),
      layers ⟨j + 1, by omega⟩ =
        (stepStageIM (inst.extSeg ⟨j, by omega⟩) (inst.extSeg ⟨j + 1, by omega⟩)
          (layers ⟨j, by omega⟩)).ret := fun j hj ↦ hspec.2.1 j (by omega)
  have hl0 : layers ⟨0, by omega⟩ = initLayer0 inst := by
    dsimp only [layers]; rw [runStageIM_eq]
    exact runStagePrefixM_ret_zero inst (n + 1) le_rfl
  have hdist_last : (layers ⟨n + 1, by omega⟩).dist = inst.minLinkDist (n + 1) le_rfl :=
    runStageIM_dist_eq inst hne_st (by omega) le_rfl
  have h1target : 1 ≤ (layers ⟨n + 1, by omega⟩).dist := by
    rw [hdist_last]; exact inst.one_le_minLinkDist hne_st (by omega) le_rfl
  have htarget_le : (layers ⟨n + 1, by omega⟩).dist ≤ 2 * (n + 1) + 1 := by
    have hstep_bd : ∀ k (hk : k ≤ n + 1), (layers ⟨k, by omega⟩).dist ≤ 2 * k + 1 := by
      intro k
      induction k with
      | zero => intro _; rw [hl0, initLayer0_dist]
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 : (layers ⟨j + 1, by omega⟩).dist ≤ (layers ⟨j, by omega⟩).dist + 2 := by
          rw [hrec j (by omega), stepStageIM_eq]
          simp only [TimeM.ret_bind]
          split_ifs <;> simp only [TimeM.ret_bind, TimeM.ret_pure] <;> omega
        omega
    exact hstep_bd (n + 1) le_rfl
  have hscanT := findNonemptyDirM_spec (inst.extSeg ⟨n + 1, by omega⟩)
    (layers ⟨n + 1, by omega⟩).I C.dirList
  change
    let res := runStageIIM inst layers
    res.ret.IsMinLinkTour inst.s inst.t inst.segs ∧
    res.ret.AllLinksPos ∧
    res.time ≤ 22 * C.card * (n + 1) ^ 2
  unfold runStageIIM
  cases hresT : (findNonemptyDirM (inst.extSeg ⟨n + 1, by omega⟩)
      (layers ⟨n + 1, by omega⟩).I C.dirList).ret with
  | none =>
    exfalso
    obtain ⟨c_t, hct, hne⟩ := (hinv ⟨n + 1, by omega⟩).nonempty
    exact hne (hscanT.2.2 hresT c_t (C.mem_dirList_iff.2 hct))
  | some val =>
    rcases val with ⟨c_t, p_t⟩
    obtain ⟨hct_l, hp_t⟩ := hscanT.2.1 c_t p_t hresT
    have hct : c_t ∈ C.dirs := C.mem_dirList_iff.1 hct_l
    have hpt_eq : p_t = inst.t := by
      have hp := ((layers ⟨n + 1, by omega⟩).I c_t).unionSet_subset _ hp_t
      rw [inst.extSeg_last_toSet, Set.mem_singleton_iff] at hp
      exact hp
    obtain ⟨hs0, he0, hl0', hne0, hhd0, _⟩ := mkPath1_spec p_t c_t 0 hct le_rfl
    have hvis0 : (mkPath1 p_t c_t 0 hct le_rfl).VisitsInOrder
        (fun j : Fin (n + 1 - (n + 1)) ↦ inst.extSeg ⟨n + 1 + j.1, by omega⟩) := by
      rw [COrientedPath.visitsInOrder_iff]
      exact ⟨fun j ↦ Fin.elim0 (by simpa using j), fun j ↦ Fin.elim0 (by simpa using j),
        fun j ↦ Fin.elim0 (by simpa using j)⟩
    have hloop := runStageIILoopM_spec inst hne_st layers hinv hrec hl0
      (layers ⟨n + 1, by omega⟩).dist h1target (n + 1) le_rfl c_t p_t false
      (mkPath1 p_t c_t 0 hct le_rfl) hct hp_t hs0 (by simpa [hpt_eq] using he0)
      ⟨hne0, hhd0⟩ (by simp) (by simp [hl0']) hvis0
    simp only [TimeM.ret_bind, TimeM.time_bind, hresT]
    rw [dite_eq_left hct]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
      TimeM.time_tick, add_zero]
    set raw := (runStageIILoopM inst layers (n + 1) le_rfl c_t p_t false
      (mkPath1 p_t c_t 0 hct le_rfl)).ret
    have hlen_raw : raw.length ≤ (layers ⟨n + 1, by omega⟩).dist := hloop.2.1
    have hsimp_tour : raw.simplify.IsTour inst.s inst.t inst.segs := by
      have ht := (COrientedPath.isTour_iff _ _ _ _).1 hloop.1
      exact (COrientedPath.isTour_iff _ _ _ _).2
        ⟨raw.simplify_start.trans ht.1, raw.simplify_endpoint.trans ht.2.1,
         raw.simplify_visitsInOrder inst.segs ht.2.2⟩
    refine ⟨(COrientedPath.isMinLinkTour_iff _ _ _ _).2 ⟨hsimp_tour, fun π' hπ' ↦ ?_⟩,
      raw.simplify_allLinksPos, ?_⟩
    · have hle1 := raw.simplify_length_le
      have hle2 := minLinkDist_last_le_of_isTour inst hπ'
      omega
    · have htT := hscanT.1; rw [C.dirList_length] at htT
      have htL := hloop.2.2
      have hC4 : 4 ≤ C.card := C.four_le_card
      have hn1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
      nlinarith

/-- **Complete two-stage minimum-link $C$-oriented tour algorithm** (`main.tex:607-609`):
runs Stage I (`runStageIM`) followed by Stage II (`runStageIIM`), handling the trivial `n = 0,
s = t` case directly in `0` ticks. -/
public noncomputable def computeMinLinkTourM {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n) : TimeM ℕ (COrientedPath C) :=
  let _ := Classical.propDecidable (n = 0 ∧ inst.s = inst.t)
  if n = 0 ∧ inst.s = inst.t then
    pure ⟨inst.s, [], fun _ h ↦ by simp at h⟩
  else do
    let layers ← runStageIM inst
    runStageIIM inst layers

/-- **Main Theorem** (`main.tex:607-609`):
Given a set `E` of `n` disjoint `C`-oriented segments in the plane and points `s, t` outside every
segment in `E`, `computeMinLinkTourM` computes a minimum-link `C`-oriented tour of `E` (with
strictly positive link lengths) in `O(|C|^2 * (n + 1)^2)` time. -/
public theorem main_theorem_minLink_tour_algorithm :
    ∃ K : ℕ, ∀ (C : OrientationSet) (n : ℕ) (inst : ProblemInstance C n),
      (computeMinLinkTourM inst).ret.IsMinLinkTour inst.s inst.t inst.segs ∧
      (computeMinLinkTourM inst).ret.AllLinksPos ∧
      (computeMinLinkTourM inst).time ≤ K * C.card ^ 2 * (n + 1) ^ 2 := by
  refine ⟨144, fun C n inst ↦ ?_⟩
  unfold computeMinLinkTourM
  by_cases htriv : n = 0 ∧ inst.s = inst.t
  · rw [ite_eq_left htriv]
    simp only [TimeM.ret_pure, TimeM.time_pure]
    have hvis :
        (⟨inst.s, [], fun _ h ↦ by simp at h⟩ : COrientedPath C).VisitsInOrder inst.segs := by
      rw [COrientedPath.visitsInOrder_iff]
      exact ⟨fun j ↦ Fin.elim0 (htriv.1 ▸ j), fun j ↦ Fin.elim0 (htriv.1 ▸ j),
        fun j ↦ Fin.elim0 (htriv.1 ▸ j)⟩
    have htour : (⟨inst.s, [], fun _ h ↦ by simp at h⟩ : COrientedPath C).IsTour
        inst.s inst.t inst.segs :=
      (COrientedPath.isTour_iff _ _ _ _).2
        ⟨rfl, by rw [COrientedPath.endpoint_eq_add_displacement]; simp [htriv.2], hvis⟩
    refine ⟨(COrientedPath.isMinLinkTour_iff _ _ _ _).2 ⟨htour, fun _ _ ↦ Nat.zero_le _⟩,
      (COrientedPath.allLinksPos_iff _).2 (by simp), Nat.zero_le _⟩
  · have hne_st : n = 0 → inst.s ≠ inst.t := fun hn0 hst ↦ htriv ⟨hn0, hst⟩
    rw [ite_eq_right htriv]
    simp only [TimeM.ret_bind, TimeM.time_bind]
    have h1 := runStageIM_time_le inst hne_st
    have h2 := runStageIIM_spec inst hne_st
    have hC4 : 4 ≤ C.card := C.four_le_card
    have hCC : C.card ≤ C.card ^ 2 := by nlinarith
    refine ⟨h2.1, h2.2.1, ?_⟩
    nlinarith [h2.2.2]

/-- **Main Theorem (positive `n` form)** (`main.tex:607-609`):
For `1 ≤ n`, `computeMinLinkTourM` computes a minimum-link `C`-oriented tour of `E` in
`O(|C|^2 * n^2)` time. -/
public theorem main_theorem_minLink_tour_algorithm_pos :
    ∃ K : ℕ, ∀ (C : OrientationSet) (n : ℕ) (_hn : 1 ≤ n) (inst : ProblemInstance C n),
      (computeMinLinkTourM inst).ret.IsMinLinkTour inst.s inst.t inst.segs ∧
      (computeMinLinkTourM inst).ret.AllLinksPos ∧
      (computeMinLinkTourM inst).time ≤ K * C.card ^ 2 * n ^ 2 := by
  obtain ⟨K, hK⟩ := main_theorem_minLink_tour_algorithm
  refine ⟨4 * K, fun C n hn inst ↦ ?_⟩
  obtain ⟨hmin, hpos, ht⟩ := hK C n inst
  refine ⟨hmin, hpos, ?_⟩
  have hn_sq : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  nlinarith

end Papers.arxiv_2302_06776
