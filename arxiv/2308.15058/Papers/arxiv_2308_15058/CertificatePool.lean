module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "Better Prefix
   Authentication", arXiv:2308.15058, https://arxiv.org/abs/2308.15058. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2308_15058.SkipList
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# Certificate Pools and Jump-Edge Closure for `SLLS_b`

This module formalizes generations, vertebrae, spines, shortest-path splitting at vertebrae,
certificate pools, certificate pool validity, and jump-edge closure for all base-`b` skip list
linking schemes `SLLS_b` (`b ≥ 2`), covering Sections 4 and 5 of Aljoscha Meyer, *Better Prefix
Authentication* (`arXiv:2308.15058`, `main.tex:521-542, 626-628, 681`).

## Main definitions

* `Papers.arxiv_2308_15058.generation`: generation `⌈log_b n⌉` (`Nat.clog b n`,
  `main.tex:521, 626`).
* `Papers.arxiv_2308_15058.sllsGreedyStep`: direct greedy step on `SkipVertex b`.
* `Papers.arxiv_2308_15058.spinePath`: the spine `[(b^t, t), …, (1, 0)]` of generation `t`
  (`main.tex:521, 537, 626`).
* `Papers.arxiv_2308_15058.sllsCertPoolInternal`, `sllsCertPoolFinset`, `sllsCertPool`: the
  certificate pool of `n` in `SLLS_b` (`main.tex:521, 626`).

## Main results

* `sllsShortestPath_split_at_vertebra`: every shortest path crossing a vertebra `(b^s, s)`
  splits cleanly at `(b^s, s)`.
* `spinePath_eq_sllsShortestPath`: the shortest path from `(b^t, t)` to `(1, 0)` is
  `[(b^t, t), (b^(t-1), t-1), …, (1, 0)]` of `t + 1` vertices (`main.tex:537, 628`).
* `sllsCertPool_isCertificatePool`: `sllsCertPool b hb` is a valid certificate pool for
  `sllsLinkingScheme b hb` for every base `b ≥ 2` (`main.tex:521, 626, 681`).
* `sllsCertPool_jump_closed`: every jump edge from `sllsCertPoolInternal b hb n` stays inside
  `sllsCertPoolInternal b hb n` (`main.tex:541`).
* `sllsPositionalCert_card_eq_exposed`: the positional certificate size equals the number of pool
  vertices whose predecessor/sink edge leaves the pool.
-/

public section

namespace Papers.arxiv_2308_15058

/-! ### Generations, vertebra splitting, and greedy step on `SkipVertex b` -/

/-- Generation `⌈log_b n⌉` of `n ∈ ℕ+` in `SLLS_b` (`main.tex:521, 626`). -/
@[expose] def generation (b : ℕ) (n : ℕ+) : ℕ :=
  Nat.clog b n.val

/-- `generation b n = 0` iff `n = 1` (for `b ≥ 2`). -/
theorem generation_eq_zero_iff {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) :
    generation b n = 0 ↔ n = 1 := by
  unfold generation
  constructor
  · intro h
    have hle : n.val ≤ b ^ 0 := (Nat.clog_le_iff_le_pow (by omega)).mp (by omega)
    rw [pow_zero] at hle
    exact PNat.eq (le_antisymm hle n.pos)
  · intro h
    subst h
    exact Nat.clog_one_right b

/-- For `n ≥ 2` and `b ≥ 2`, `b ^ (generation b n - 1) < n ≤ b ^ (generation b n)`. -/
theorem generation_bounds {b : ℕ} (hb : 2 ≤ b) {n : ℕ+} (hn : 1 < n) :
    b ^ (generation b n - 1) < n.val ∧ n.val ≤ b ^ generation b n := by
  unfold generation
  have hgt : 1 < n.val := hn
  refine ⟨?_, Nat.le_pow_clog (by omega) n.val⟩
  have hpred := Nat.pow_pred_clog_lt_self b hgt
  simpa [Nat.pred_eq_sub_one] using hpred

/-- In `sllsInternalDigraph b hb`, every directed path from `u` to `w` with
`w ≤ vertebra s ≤ u` must pass through `vertebra s`. -/
theorem vertebra_mem_of_dipath {b : ℕ} (hb : 2 ≤ b) (s : ℕ) {u w : SkipVertex b}
    {p : List (SkipVertex b)} (hp : (sllsInternalDigraph b hb).IsDipath u w p)
    (hw : w ≤ SkipVertex.vertebra b hb s) (hu : SkipVertex.vertebra b hb s ≤ u) :
    SkipVertex.vertebra b hb s ∈ p := by
  induction p generalizing u with
  | nil => exact absurd rfl (isDipath_ne_nil hp)
  | cons a rest ih =>
    cases rest with
    | nil =>
      have h1 : a = u := Option.some.inj hp.2.1
      have h2 : a = w := Option.some.inj hp.2.2.1
      have huw : u = w := h1.symm.trans h2
      have heq : a = SkipVertex.vertebra b hb s := h1.trans (le_antisymm (huw ▸ hw) hu)
      exact List.mem_singleton.mpr heq.symm
    | cons c cs =>
      rw [isDipath_cons_cons_iff] at hp
      rcases hp with ⟨hux, _, hac, hrest⟩
      subst hux
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hrest (vertebra_barrier hb s hac hlt))

/-- Splitting a shortest path at a vertebra: whenever `w ≤ vertebra s ≤ u`, the unique shortest
path `sllsShortestPath b hb u w` decomposes as
`sllsShortestPath b hb u (vertebra s) ++ (sllsShortestPath b hb (vertebra s) w).tail`. -/
theorem sllsShortestPath_split_at_vertebra (b : ℕ) (hb : 2 ≤ b) (s : ℕ) {u w : SkipVertex b}
    (hw : w ≤ SkipVertex.vertebra b hb s) (hu : SkipVertex.vertebra b hb s ≤ u) :
    sllsShortestPath b hb u w =
      sllsShortestPath b hb u (SkipVertex.vertebra b hb s) ++
        (sllsShortestPath b hb (SkipVertex.vertebra b hb s) w).tail := by
  let v := SkipVertex.vertebra b hb s
  have hp1 := sllsShortestPath_isShortestDipath b hb hu
  have hp2 := sllsShortestPath_isShortestDipath b hb hw
  have hdip : (sllsInternalDigraph b hb).IsDipath u w
      (sllsShortestPath b hb u v ++ (sllsShortestPath b hb v w).tail) :=
    isDipath_append_tail_of_measure (fun x : SkipVertex b ↦ (SkipVertex.rankIso b hb x).val)
      (fun _ _ h ↦ sllsInternal_adj_rank_lt hb h) hp1.1 hp2.1
  symm
  apply sllsInternal_isShortestDipath_unique b hb (le_trans hw hu)
  refine ⟨hdip, ?_⟩
  intro q hq
  have hvmem : v ∈ q := vertebra_mem_of_dipath hb s hq hw hu
  obtain ⟨pre, suf, hqeq⟩ := List.append_of_mem hvmem
  have hq1_dip : (sllsInternalDigraph b hb).IsDipath u v (pre ++ [v]) := by
    apply isDipath_of_chain_measure (fun x : SkipVertex b ↦ (SkipVertex.rankIso b hb x).val)
      (fun _ _ h ↦ sllsInternal_adj_rank_lt hb h)
    · cases pre with
      | nil =>
        simp only [List.nil_append] at hqeq ⊢
        have h1 := hq.2.1
        rw [hqeq] at h1
        have hvu : v = u := Option.some.inj h1
        simp [hvu]
      | cons x xs =>
        have h1 := hq.2.1
        rw [hqeq] at h1
        simpa using h1
    · simp
    · have hch := hq.2.2.2
      rw [hqeq] at hch
      have hpre : pre ++ [v] <+: pre ++ v :: suf := ⟨suf, by simp [List.append_assoc]⟩
      exact hch.prefix hpre
  have hq2_dip : (sllsInternalDigraph b hb).IsDipath v w (v :: suf) := by
    apply isDipath_of_chain_measure (fun x : SkipVertex b ↦ (SkipVertex.rankIso b hb x).val)
      (fun _ _ h ↦ sllsInternal_adj_rank_lt hb h)
    · rfl
    · have h2 := hq.2.2.1
      rw [hqeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v suf)] at h2
      exact h2
    · have hch := hq.2.2.2
      rw [hqeq] at hch
      exact hch.suffix (List.suffix_append pre (v :: suf))
  have hlen1 := hp1.2 (pre ++ [v]) hq1_dip
  have hlen2 := hp2.2 (v :: suf) hq2_dip
  have hp2_ne : sllsShortestPath b hb v w ≠ [] := isDipath_ne_nil hp2.1
  have hp2_pos : 1 ≤ (sllsShortestPath b hb v w).length := List.length_pos_of_ne_nil hp2_ne
  rw [hqeq, List.length_append, List.length_tail, List.length_append, List.length_cons]
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 hlen2
  dsimp only [v] at hlen1 hlen2 hp2_pos
  omega

/-- Membership corollary of `sllsShortestPath_split_at_vertebra`. -/
theorem mem_sllsShortestPath_split_at_vertebra (b : ℕ) (hb : 2 ≤ b) (s : ℕ) {u w x : SkipVertex b}
    (hw : w ≤ SkipVertex.vertebra b hb s) (hu : SkipVertex.vertebra b hb s ≤ u)
    (hx : x ∈ sllsShortestPath b hb u w) :
    x ∈ sllsShortestPath b hb u (SkipVertex.vertebra b hb s) ∨
      x ∈ sllsShortestPath b hb (SkipVertex.vertebra b hb s) w := by
  rw [sllsShortestPath_split_at_vertebra b hb s hw hu, List.mem_append] at hx
  rcases hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_of_mem_tail h2)

/-- Membership in `sllsShortestPath b hb u w` transported to `AntimonotoneGraph.greedyPath`. -/
theorem mem_sllsShortestPath_iff_mem_greedyPath (b : ℕ) (hb : 2 ≤ b) {u w x : SkipVertex b} :
    x ∈ sllsShortestPath b hb u w ↔
      SkipVertex.rankIso b hb x ∈
        (sllsAntimonotoneGraph b hb).greedyPath
          (SkipVertex.rankIso b hb u) (SkipVertex.rankIso b hb w) := by
  rw [sllsShortestPath_eq_map, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rwa [(SkipVertex.rankIso b hb).apply_symm_apply]
  · intro hx
    exact ⟨SkipVertex.rankIso b hb x, hx, (SkipVertex.rankIso b hb).symm_apply_apply x⟩

/-- Direct greedy-step function on `SkipVertex b` mirroring `AntimonotoneGraph.greedyStep`. -/
def sllsGreedyStep (b : ℕ) (hb : 2 ≤ b) (target u : SkipVertex b) : SkipVertex b :=
  match u.jumpTarget? hb with
  | some w =>
    if target ≤ w then w
    else match u.predInternal? with
      | some p => p
      | none => u
  | none => u

/-- Evaluation of `sllsGreedyStep` when the jump target is `≥ target`. -/
theorem sllsGreedyStep_of_jump_ge (b : ℕ) (hb : 2 ≤ b) {target u w : SkipVertex b}
    (hj : u.jumpTarget? hb = some w) (htw : target ≤ w) :
    sllsGreedyStep b hb target u = w := by
  unfold sllsGreedyStep
  rw [hj]
  simp [htw]

/-- Evaluation of `sllsGreedyStep` when the jump target is `< target` and `predInternal?` exists. -/
theorem sllsGreedyStep_of_jump_lt (b : ℕ) (hb : 2 ≤ b) {target u w p : SkipVertex b}
    (hj : u.jumpTarget? hb = some w) (htw : ¬ target ≤ w) (hp : u.predInternal? = some p) :
    sllsGreedyStep b hb target u = p := by
  unfold sllsGreedyStep
  rw [hj]
  simp [htw, hp]

/-- `sllsGreedyStep` agrees with `AntimonotoneGraph.greedyStep` under `rankIso`. -/
theorem rankIso_sllsGreedyStep (b : ℕ) (hb : 2 ≤ b) {target u : SkipVertex b}
    (h : target < u) :
    SkipVertex.rankIso b hb (sllsGreedyStep b hb target u) =
      (sllsAntimonotoneGraph b hb).greedyStep
        (SkipVertex.rankIso b hb target) (SkipVertex.rankIso b hb u) := by
  have hu_ne : u ≠ SkipVertex.base b 1 := by
    intro heq
    subst heq
    exact not_lt_of_ge (SkipVertex.base_one_le target) h
  unfold sllsGreedyStep
  cases hj : u.jumpTarget? hb with
  | none => exact absurd ((SkipVertex.jumpTarget?_eq_none_iff hb u).mp hj) hu_ne
  | some w =>
    have hjr := sllsAntimonotoneGraph_jump_rankIso b hb hj
    by_cases htw : target ≤ w
    · have htw' : SkipVertex.rankIso b hb target ≤
          (sllsAntimonotoneGraph b hb).jump (SkipVertex.rankIso b hb u) :=
        hjr.symm ▸ (SkipVertex.rankIso b hb).monotone htw
      simp only [htw, ↓reduceIte]
      rw [AntimonotoneGraph.greedyStep_of_le _ htw', hjr]
    · have htw' : ¬ SkipVertex.rankIso b hb target ≤
          (sllsAntimonotoneGraph b hb).jump (SkipVertex.rankIso b hb u) := by
        rw [hjr, (SkipVertex.rankIso b hb).le_iff_le]; exact htw
      simp only [htw, ↓reduceIte]
      rw [AntimonotoneGraph.greedyStep_of_not_le _ htw']
      cases hp : u.predInternal? with
      | some p =>
        apply PNat.eq
        have hu1 : 1 < SkipVertex.rankIso b hb u := by
          rw [← SkipVertex.rankIso_base_one b hb]
          exact (SkipVertex.rankIso b hb).strictMono
            (lt_of_le_of_lt (SkipVertex.base_one_le target) h)
        rw [SkipVertex.rankIso_val, PNat.sub_coe]
        simp only [hu1, ↓reduceIte, PNat.one_coe, SkipVertex.rankIso_val]
        have := SkipVertex.rankVal_predInternal hp
        omega
      | none =>
        have hlev0 : u.level = 0 := SkipVertex.predInternal?_eq_none_iff.mp hp
        have hpos1 : 1 < u.pos := by
          by_contra hnot
          have hp1 : u.pos = 1 := le_antisymm (not_lt.mp hnot) u.pos_pos
          exact hu_ne (SkipVertex.ext (by simpa using hp1) (by simpa using hlev0))
        have hrw := SkipVertex.rankVal_jump_level_zero hb hlev0 hpos1 hj
        have htr : target.rankVal < u.rankVal := SkipVertex.rankVal_strictMono hb h
        have hle : target ≤ w :=
          (SkipVertex.rankVal_strictMono hb).le_iff_le.mp (by omega)
        exact absurd hle htw

/-- Unfolding equation for `sllsShortestPath` when `target = u`. -/
theorem sllsShortestPath_self (b : ℕ) (hb : 2 ≤ b) (u : SkipVertex b) :
    sllsShortestPath b hb u u = [u] := by
  rw [sllsShortestPath_eq_map, AntimonotoneGraph.greedyPath_self]
  simp

/-- Unfolding equation for `sllsShortestPath` when `target < u`. -/
theorem sllsShortestPath_of_lt (b : ℕ) (hb : 2 ≤ b) {u target : SkipVertex b}
    (h : target < u) :
    sllsShortestPath b hb u target =
      u :: sllsShortestPath b hb (sllsGreedyStep b hb target u) target := by
  rw [sllsShortestPath_eq_map, sllsShortestPath_eq_map]
  have hlt : SkipVertex.rankIso b hb target < SkipVertex.rankIso b hb u :=
    (SkipVertex.rankIso b hb).strictMono h
  rw [AntimonotoneGraph.greedyPath_of_lt _ hlt, List.map_cons,
    (SkipVertex.rankIso b hb).symm_apply_apply, ← rankIso_sllsGreedyStep b hb h]

/-- Universal immediate-predecessor orbit lemma: if `S` is a finite set of vertices such that
every `u ∈ S` with `target < u` steps via `sllsGreedyStep` to an element of `S` in `[target, u)`
with no element of `S` strictly in between, then for every `u ∈ S` with `target ≤ u`,
`sllsShortestPath b hb u target` contains precisely `{z ∈ S | target ≤ z ∧ z ≤ u}`. -/
theorem mem_sllsShortestPath_iff_of_immediate_step (b : ℕ) (hb : 2 ≤ b)
    (target : SkipVertex b) (S : Finset (SkipVertex b))
    (hstep : ∀ u ∈ S, target < u →
      sllsGreedyStep b hb target u ∈ S ∧
      target ≤ sllsGreedyStep b hb target u ∧
      sllsGreedyStep b hb target u < u ∧
      ∀ z ∈ S, ¬ (sllsGreedyStep b hb target u < z ∧ z < u))
    {u : SkipVertex b} (huS : u ∈ S) (htu : target ≤ u) :
    ∀ z, z ∈ sllsShortestPath b hb u target ↔ z ∈ S ∧ target ≤ z ∧ z ≤ u := by
  induction hr : u.rankVal using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    rcases eq_or_lt_of_le htu with rfl | hlt
    · intro z
      rw [sllsShortestPath_self, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨huS, le_refl _, le_refl _⟩
      · rintro ⟨_, h1, h2⟩; exact le_antisymm h2 h1
    · obtain ⟨hsS, hts, hslt, hgap⟩ := hstep u huS hlt
      have hsr : (sllsGreedyStep b hb target u).rankVal < m :=
        hr ▸ SkipVertex.rankVal_strictMono hb hslt
      have hih := ih (sllsGreedyStep b hb target u).rankVal hsr hsS hts rfl
      intro z
      rw [sllsShortestPath_of_lt b hb hlt, List.mem_cons, hih]
      constructor
      · rintro (rfl | ⟨hzS, htz, hzs⟩)
        · exact ⟨huS, le_of_lt hlt, le_refl _⟩
        · exact ⟨hzS, htz, le_trans hzs (le_of_lt hslt)⟩
      · rintro ⟨hzS, htz, hzu⟩
        rcases eq_or_lt_of_le hzu with rfl | hzu_lt
        · exact Or.inl rfl
        · right
          refine ⟨hzS, htz, ?_⟩
          by_contra hnot
          exact hgap z hzS ⟨not_le.mp hnot, hzu_lt⟩

/-! ### Spine shortest path (`main.tex:521, 537, 626, 628`) -/

/-- The spine path `[(b ^ t, t), (b ^ (t - 1), t - 1), …, (1, 0)]` (`main.tex:521, 537, 626`). -/
def spinePath (b : ℕ) (hb : 2 ≤ b) : ℕ → List (SkipVertex b)
  | 0 => [SkipVertex.vertebra b hb 0]
  | t + 1 => SkipVertex.vertebra b hb (t + 1) :: spinePath b hb t

/-- Length of `spinePath b hb t` is `t + 1` (`main.tex:537`). -/
theorem spinePath_length (b : ℕ) (hb : 2 ≤ b) (t : ℕ) :
    (spinePath b hb t).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [spinePath, ih]

/-- Membership in `spinePath b hb t`. -/
theorem mem_spinePath_iff (b : ℕ) (hb : 2 ≤ b) (t : ℕ) (v : SkipVertex b) :
    v ∈ spinePath b hb t ↔ ∃ j ≤ t, v = SkipVertex.vertebra b hb j := by
  induction t with
  | zero =>
    simp [spinePath]
  | succ t ih =>
    simp only [spinePath, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨t + 1, le_refl _, rfl⟩
      · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨j, Nat.lt_succ_iff.mp hlt, rfl⟩

/-- The shortest path from vertebra `(b ^ t, t)` to `(1, 0)` in `SLLS_b` is `spinePath b hb t`
(`main.tex:537, 628`). -/
theorem spinePath_eq_sllsShortestPath (b : ℕ) (hb : 2 ≤ b) (t : ℕ) :
    sllsShortestPath b hb (SkipVertex.vertebra b hb t) (SkipVertex.base b 1) =
      spinePath b hb t := by
  induction t with
  | zero =>
    have hv0 : SkipVertex.vertebra b hb 0 = SkipVertex.base b 1 := by
      ext <;> simp
    rw [hv0, sllsShortestPath_self]
    simp [spinePath, hv0]
  | succ t ih =>
    have hlt : SkipVertex.base b 1 < SkipVertex.vertebra b hb (t + 1) := by
      rw [SkipVertex.lt_iff]
      left
      simp only [SkipVertex.base_pos, PNat.one_coe, SkipVertex.vertebra_pos]
      exact one_lt_pow₀ (by omega) (Nat.succ_ne_zero t)
    rw [sllsShortestPath_of_lt b hb hlt]
    have hstep : sllsGreedyStep b hb (SkipVertex.base b 1) (SkipVertex.vertebra b hb (t + 1)) =
        SkipVertex.vertebra b hb t :=
      sllsGreedyStep_of_jump_ge b hb (SkipVertex.jumpTarget?_vertebra hb t)
        (SkipVertex.base_one_le _)
    rw [hstep, ih]
    rfl

/-! ### Certificate pools, validity, and jump-edge closure (`main.tex:521, 541, 626`) -/

/-- Internal vertices of the certificate pool of `n ∈ ℕ+` in `SLLS_b` (`main.tex:521, 626`):
for `n = 1` (`t = 0`), `{(1, 0)}`; for `n ≥ 2` (`t = ⌈log_b n⌉ ≥ 1`), the union of the shortest
paths from `(b ^ t, t)` to `(n, 0)`, from `(n, 0)` to `(b ^ (t - 1), t - 1)`, and from
`(b ^ (t - 1), t - 1)` to `(1, 0)`. -/
noncomputable def sllsCertPoolInternal (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) : Finset (SkipVertex b) :=
  let t := generation b n
  if t = 0 then
    {SkipVertex.base b 1}
  else
    (sllsShortestPath b hb (SkipVertex.vertebra b hb t) (SkipVertex.base b n)).toFinset ∪
    (sllsShortestPath b hb (SkipVertex.base b n) (SkipVertex.vertebra b hb (t - 1))).toFinset ∪
    (sllsShortestPath b hb (SkipVertex.vertebra b hb (t - 1)) (SkipVertex.base b 1)).toFinset

/-- Certificate pool of `n ∈ ℕ+` as a `Finset (SllsVertex b)`. -/
noncomputable def sllsCertPoolFinset (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) : Finset (SllsVertex b) :=
  (sllsCertPoolInternal b hb n).image Sum.inl

/-- Certificate pool of `n ∈ ℕ+` as a `Set (SllsVertex b)`. -/
noncomputable def sllsCertPool (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) : Set (SllsVertex b) :=
  (sllsCertPoolFinset b hb n : Set (SllsVertex b))

/-- Membership in `sllsCertPoolInternal b hb 1`. -/
theorem sllsCertPoolInternal_one (b : ℕ) (hb : 2 ≤ b) :
    sllsCertPoolInternal b hb 1 = {SkipVertex.base b 1} := by
  unfold sllsCertPoolInternal
  simp [(generation_eq_zero_iff hb 1).mpr rfl]

/-- Membership in `sllsCertPoolInternal b hb n` for `1 < n`. -/
theorem mem_sllsCertPoolInternal_of_one_lt (b : ℕ) (hb : 2 ≤ b) {n : ℕ+} (hn : 1 < n)
    (v : SkipVertex b) :
    v ∈ sllsCertPoolInternal b hb n ↔
      v ∈ sllsShortestPath b hb (SkipVertex.vertebra b hb (generation b n)) (SkipVertex.base b n) ∨
      v ∈ sllsShortestPath b hb (SkipVertex.base b n)
        (SkipVertex.vertebra b hb (generation b n - 1)) ∨
      v ∈ sllsShortestPath b hb (SkipVertex.vertebra b hb (generation b n - 1))
        (SkipVertex.base b 1) := by
  have ht_ne : generation b n ≠ 0 := Nat.ne_of_gt (Nat.clog_pos (by omega) hn)
  unfold sllsCertPoolInternal
  simp only [ht_ne, ↓reduceIte, Finset.mem_union, List.mem_toFinset, or_assoc]

/-- Membership of `Sum.inl v` in `sllsCertPoolFinset b hb n`. -/
theorem inl_mem_sllsCertPoolFinset_iff (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) (v : SkipVertex b) :
    Sum.inl v ∈ sllsCertPoolFinset b hb n ↔ v ∈ sllsCertPoolInternal b hb n := by
  simp [sllsCertPoolFinset]

/-- No sink belongs to `sllsCertPoolFinset b hb n`. -/
theorem inr_not_mem_sllsCertPoolFinset (b : ℕ) (hb : 2 ≤ b) (n m : ℕ+) :
    Sum.inr m ∉ sllsCertPoolFinset b hb n := by
  simp [sllsCertPoolFinset]

/-- Certificate pool validity theorem (`main.tex:521, 626, 681`): for every base `b ≥ 2`,
`sllsCertPool b hb` is a valid certificate pool for `sllsLinkingScheme b hb`. -/
theorem sllsCertPool_isCertificatePool (b : ℕ) (hb : 2 ≤ b) :
    IsCertificatePool (sllsLinkingScheme b hb) (sllsCertPool b hb) := by
  intro s t hst
  simp only [sllsLinkingScheme_graph, sllsLinkingScheme_digestVertex]
  have hle_base : SkipVertex.base b s ≤ SkipVertex.base b t := by
    rw [SkipVertex.le_iff]
    exact Or.inl (by simpa using hst)
  refine ⟨(sllsShortestPath b hb (SkipVertex.base b t) (SkipVertex.base b s)).map Sum.inl,
    sllsShortestPath_lift_isShortestDipath b hb hle_base, ?_⟩
  intro v hv
  rw [List.mem_map] at hv
  rcases hv with ⟨x, hx, rfl⟩
  have hmem_iff : ∀ m : ℕ+, Sum.inl x ∈ sllsCertPool b hb m ↔ x ∈ sllsCertPoolInternal b hb m := by
    intro m
    simp [sllsCertPool, sllsCertPoolFinset]
  rw [Set.mem_union, hmem_iff s, hmem_iff t]
  have ht1 : 1 < t := lt_of_le_of_lt one_le hst
  have hgs_le_gt : generation b s ≤ generation b t := Nat.clog_mono_right b (le_of_lt hst)
  obtain ⟨ht_lo, ht_hi⟩ := generation_bounds hb ht1
  have hvt_ge : SkipVertex.base b t ≤ SkipVertex.vertebra b hb (generation b t) := by
    rw [SkipVertex.le_iff]
    simp only [SkipVertex.base_pos, SkipVertex.base_level, SkipVertex.vertebra_pos,
      SkipVertex.vertebra_level]
    rcases eq_or_lt_of_le ht_hi with heq | hlt
    · exact Or.inr ⟨heq, Nat.zero_le _⟩
    · exact Or.inl hlt
  have hvtm1_lt_t : SkipVertex.vertebra b hb (generation b t - 1) < SkipVertex.base b t := by
    rw [SkipVertex.lt_iff]
    exact Or.inl (by simpa using ht_lo)
  rcases eq_or_lt_of_le hgs_le_gt with hsame | hdiff
  · have hgt_ne : generation b t ≠ 0 := Nat.ne_of_gt (Nat.clog_pos (by omega) ht1)
    have hgs_ne : generation b s ≠ 0 := hsame ▸ hgt_ne
    have hs1 : 1 < s := by
      by_contra hnot
      exact hgs_ne ((generation_eq_zero_iff hb s).mpr (le_antisymm (not_lt.mp hnot) one_le))
    obtain ⟨hs_lo, _⟩ := generation_bounds hb hs1
    have hvtm1_lt_s : SkipVertex.vertebra b hb (generation b t - 1) < SkipVertex.base b s := by
      rw [SkipVertex.lt_iff]
      exact Or.inl (by simpa [hsame] using hs_lo)
    have hr := (sllsAntimonotoneGraph b hb).greedyPath_subset_pool_union
      ((SkipVertex.rankIso b hb).monotone (le_of_lt hvtm1_lt_s))
      ((SkipVertex.rankIso b hb).monotone hle_base)
      ((SkipVertex.rankIso b hb).monotone hvt_ge)
      (SkipVertex.rankIso b hb x) ((mem_sllsShortestPath_iff_mem_greedyPath b hb).mp hx)
    rcases hr with hright | hleft
    · right
      rw [mem_sllsCertPoolInternal_of_one_lt b hb ht1]
      exact Or.inr (Or.inl ((mem_sllsShortestPath_iff_mem_greedyPath b hb).mpr hright))
    · left
      rw [mem_sllsCertPoolInternal_of_one_lt b hb hs1, hsame]
      exact Or.inl ((mem_sllsShortestPath_iff_mem_greedyPath b hb).mpr hleft)
  · have hgs_le_pred : generation b s ≤ generation b t - 1 := by omega
    have hvs_le_vtm1 : SkipVertex.vertebra b hb (generation b s) ≤
        SkipVertex.vertebra b hb (generation b t - 1) := by
      rw [SkipVertex.le_iff]
      simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level]
      rcases eq_or_lt_of_le hgs_le_pred with heq | hlt
      · exact Or.inr ⟨by rw [heq], le_of_eq heq⟩
      · exact Or.inl (Nat.pow_lt_pow_right (by omega) hlt)
    have hs_le_vs : SkipVertex.base b s ≤ SkipVertex.vertebra b hb (generation b s) := by
      have hle : s.val ≤ b ^ generation b s := Nat.le_pow_clog (by omega) s.val
      rw [SkipVertex.le_iff]
      simp only [SkipVertex.base_pos, SkipVertex.base_level, SkipVertex.vertebra_pos,
        SkipVertex.vertebra_level]
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inr ⟨heq, Nat.zero_le _⟩
      · exact Or.inl hlt
    rcases mem_sllsShortestPath_split_at_vertebra b hb (generation b t - 1)
        (le_trans hs_le_vs hvs_le_vtm1) (le_of_lt hvtm1_lt_t) hx with h1 | h2
    · right
      rw [mem_sllsCertPoolInternal_of_one_lt b hb ht1]
      exact Or.inr (Or.inl h1)
    · rcases mem_sllsShortestPath_split_at_vertebra b hb (generation b s)
          hs_le_vs hvs_le_vtm1 h2 with h2a | h2b
      · right
        rw [mem_sllsCertPoolInternal_of_one_lt b hb ht1]
        right; right
        have hsplit := sllsShortestPath_split_at_vertebra b hb (generation b s)
          (SkipVertex.base_one_le _) hvs_le_vtm1
        rw [hsplit, List.mem_append]
        exact Or.inl h2a
      · left
        by_cases hgs0 : generation b s = 0
        · have hs1 : s = 1 := (generation_eq_zero_iff hb s).mp hgs0
          subst hs1
          rw [sllsCertPoolInternal_one b hb, Finset.mem_singleton]
          have hv0 : SkipVertex.vertebra b hb 0 = SkipVertex.base b 1 := by ext <;> simp
          rw [hgs0, hv0, sllsShortestPath_self, List.mem_singleton] at h2b
          exact h2b
        · have hs1 : 1 < s := by
            by_contra hnot
            exact hgs0 ((generation_eq_zero_iff hb s).mpr (le_antisymm (not_lt.mp hnot) one_le))
          rw [mem_sllsCertPoolInternal_of_one_lt b hb hs1]
          exact Or.inl h2b

/-- Jump-edge closure on `sllsCertPoolInternal b hb n` (`main.tex:541`): every jump edge from any
vertex of the certificate pool lands back inside the certificate pool. -/
theorem sllsCertPool_jump_closed (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) {u w : SkipVertex b}
    (hu : u ∈ sllsCertPoolInternal b hb n) (hj : u.jumpTarget? hb = some w) :
    w ∈ sllsCertPoolInternal b hb n := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [sllsCertPoolInternal_one b hb, Finset.mem_singleton] at hu
    subst hu
    have hnone := (SkipVertex.jumpTarget?_eq_none_iff hb (SkipVertex.base b 1)).mpr rfl
    rw [hnone] at hj
    simp at hj
  · have hgt1 : 1 < n := lt_of_le_of_ne one_le (Ne.symm hn1)
    rw [mem_sllsCertPoolInternal_of_one_lt b hb hgt1] at hu ⊢
    obtain ⟨hlo, hhi⟩ := generation_bounds hb hgt1
    have hgt_pos : 0 < generation b n := Nat.clog_pos (by omega) hgt1
    have ha_lt_b : SkipVertex.vertebra b hb (generation b n - 1) < SkipVertex.base b n :=
      SkipVertex.lt_iff.mpr (Or.inl (by simpa using hlo))
    have hb_le_c : SkipVertex.base b n ≤ SkipVertex.vertebra b hb (generation b n) := by
      rw [SkipVertex.le_iff]
      simp only [SkipVertex.base_pos, SkipVertex.base_level, SkipVertex.vertebra_pos,
        SkipVertex.vertebra_level]
      rcases eq_or_lt_of_le hhi with heq | hlt
      · exact Or.inr ⟨heq, Nat.zero_le _⟩
      · exact Or.inl hlt
    have hca : (sllsAntimonotoneGraph b hb).jump
        (SkipVertex.rankIso b hb (SkipVertex.vertebra b hb (generation b n))) =
        SkipVertex.rankIso b hb (SkipVertex.vertebra b hb (generation b n - 1)) := by
      have hsucc : generation b n = (generation b n - 1) + 1 := by omega
      have hjv : (SkipVertex.vertebra b hb (generation b n)).jumpTarget? hb =
          some (SkipVertex.vertebra b hb (generation b n - 1)) := by
        conv_lhs => rw [hsucc]
        exact SkipVertex.jumpTarget?_vertebra hb (generation b n - 1)
      exact sllsAntimonotoneGraph_jump_rankIso b hb hjv
    have hu_ne1 : u ≠ SkipVertex.base b 1 := by
      intro heq
      subst heq
      have hnone := (SkipVertex.jumpTarget?_eq_none_iff hb (SkipVertex.base b 1)).mpr rfl
      rw [hnone] at hj
      simp at hj
    have hz1 : 1 < SkipVertex.rankIso b hb u := by
      rw [← SkipVertex.rankIso_base_one b hb]
      exact (SkipVertex.rankIso b hb).strictMono
        (lt_of_le_of_ne (SkipVertex.base_one_le u) hu_ne1.symm)
    have hw_eq := sllsAntimonotoneGraph_jump_rankIso b hb hj
    have hbase1 : SkipVertex.rankIso b hb (SkipVertex.base b 1) = 1 :=
      SkipVertex.rankIso_base_one b hb
    have hdisj :
        SkipVertex.rankIso b hb u ∈
            (sllsAntimonotoneGraph b hb).greedyPath
              (SkipVertex.rankIso b hb (SkipVertex.vertebra b hb (generation b n)))
              (SkipVertex.rankIso b hb (SkipVertex.base b n)) ∨
          SkipVertex.rankIso b hb u ∈
            (sllsAntimonotoneGraph b hb).greedyPath
              (SkipVertex.rankIso b hb (SkipVertex.base b n))
              (SkipVertex.rankIso b hb (SkipVertex.vertebra b hb (generation b n - 1))) ∨
          SkipVertex.rankIso b hb u ∈
            (sllsAntimonotoneGraph b hb).greedyPath
              (SkipVertex.rankIso b hb (SkipVertex.vertebra b hb (generation b n - 1))) 1 := by
      rcases hu with h1 | h2 | h3
      · exact Or.inl ((mem_sllsShortestPath_iff_mem_greedyPath b hb).mp h1)
      · exact Or.inr (Or.inl ((mem_sllsShortestPath_iff_mem_greedyPath b hb).mp h2))
      · exact Or.inr (Or.inr (hbase1 ▸ (mem_sllsShortestPath_iff_mem_greedyPath b hb).mp h3))
    have hres := (sllsAntimonotoneGraph b hb).jump_mem_threeSegmentPool
      ((SkipVertex.rankIso b hb).strictMono ha_lt_b)
      ((SkipVertex.rankIso b hb).monotone hb_le_c) hca hz1 hdisj
    rw [hw_eq] at hres
    rcases hres with h1 | h2 | h3
    · exact Or.inl ((mem_sllsShortestPath_iff_mem_greedyPath b hb).mpr h1)
    · exact Or.inr (Or.inl ((mem_sllsShortestPath_iff_mem_greedyPath b hb).mpr h2))
    · exact Or.inr (Or.inr ((mem_sllsShortestPath_iff_mem_greedyPath b hb).mpr (hbase1.symm ▸ h3)))

/-- Because `predTarget` is injective and every jump edge stays inside `sllsCertPoolInternal`,
the positional certificate size equals the number of pool vertices whose `predTarget` lies outside
the pool. -/
theorem sllsPositionalCert_card_eq_exposed (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) :
    (outNeighborhoodFinset (sllsOut b hb) (sllsCertPoolFinset b hb n)).card =
      ((sllsCertPoolInternal b hb n).filter
        (fun u ↦ u.predTarget ∉ sllsCertPoolFinset b hb n)).card := by
  have heq : outNeighborhoodFinset (sllsOut b hb) (sllsCertPoolFinset b hb n) =
      ((sllsCertPoolInternal b hb n).filter
        (fun u ↦ u.predTarget ∉ sllsCertPoolFinset b hb n)).image SkipVertex.predTarget := by
    ext w
    rw [mem_outNeighborhoodFinset, Finset.mem_image]
    simp only [Finset.mem_filter, sllsCertPoolFinset, Finset.mem_image]
    constructor
    · rintro ⟨hnot, x, ⟨u, hu, rfl⟩, hw⟩
      rw [← sllsDigraph_adj_iff_mem_out, sllsDigraph_adj_inl_iff] at hw
      rcases hw with rfl | ⟨u', hj, rfl⟩
      · exact ⟨u, ⟨hu, hnot⟩, rfl⟩
      · exact absurd ⟨u', sllsCertPool_jump_closed b hb n hu hj, rfl⟩ hnot
    · rintro ⟨u, ⟨hu, hnot⟩, rfl⟩
      refine ⟨hnot, Sum.inl u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← sllsDigraph_adj_iff_mem_out, sllsDigraph_adj_inl_iff]
      exact Or.inl rfl
  rw [heq, Finset.card_image_of_injective _ (SkipVertex.predTarget_injective b)]

end Papers.arxiv_2308_15058
