module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dani Dorfman, Haim Kaplan, Robert E.
   Tarjan, Uri Zwick, "Optimal energetic paths for electric cars", arXiv:2305.19015,
   https://arxiv.org/abs/2305.19015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19015.Dijkstra
public import TauCeti.Data.EReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum Initial Charges and Maximum Final Charges (Section 5)

This file formalizes Section 5 of *Optimal energetic paths for electric cars*
(`arXiv:2305.19015`, `main.tex:407-430`) together with concrete non-degenerate
joint-hypothesis non-vacuity witnesses for all main results of the paper:

* **Maximum final charge** `α_B(s, t)` (`maxFinalCharge`) and the identity
  `α_B(s, t) = B - δ_B(s, t)` (`maxFinalCharge_eq_sub`, using `WithTop.toEReal` from
  `TauCeti.Data.EReal.Operations`, `main.tex:409, 411`).
* **Minimum initial charge** of a path `b_B(P)` (`pathMinInitCharge`) and between vertices
  `β_B(s, t)` (`minInitCharge`), plus `β_B(s, t) = inf {b | δ_{B,b}(s, t) < ∞}` and
  `β_B(s, t) = inf {b | δ_{B,b}(s, t) ≤ b}` (`main.tex:158, 411`).
* **Lemma 5.1** (`pathMinInitCharge_nil`, `pathMinInitCharge_prepend`,
  `pathMinInitCharge_eq_foldr`, `pathMinInitCharge_eq_reverse_pathEnergeticCost`):
  `b_B(u_0 u_1 … u_k) = c_1 ⊕_B b_B(u_1 … u_k) = c_1 ⊕_B (⋯ ⊕_B (c_k ⊕_B 0)⋯) = d_B^{G←}(P←)`.
* **Corollary 5.2** (`main.tex:425-427`, `minInitCharge_eq_reverse_energeticCost`):
  `β_B^G(s, t) = δ_B^{G←}(t, s)` for all `s, t ∈ V`.
* **Algorithmic corollaries** (`main.tex:429-430`): reversal invariance of potentials
  (`-p` for `G←`) and negative cycles, solving single-target minimum initial charges in
  `O(m + n log n)` time given a valid potential and all-pairs minimum initial charges in
  `O(mn + n^2 log n)` time.
* **Concrete non-degenerate witnesses**: a 4-vertex digraph with positive, negative,
  over-capacity, and zero-cycle arcs jointly witnessing the hypotheses of Theorems 3.1, 4.2,
  and Corollaries 3.2, 4.3, and 5.2.
-/

public section

namespace Papers.arxiv_2305_19015

universe u

/-! ### Maximum final charge `α_B(s, t) = B - δ_B(s, t)` (`main.tex:409, 411`) -/

/-- The final battery charge (in `EReal`, or `⊥ = -∞` if untraversable) after traversing walk
`p` starting with a full battery of capacity `B`. -/
@[nolint defsWithUnderscore]
noncomputable def pathFinalCharge {V : Type u} (G : WeightedDigraph V) (B : ℝ) {s t : V}
    (p : G.Walk s t) : EReal :=
  match traverseCharge G B B p with
  | none => ⊥
  | some bf => (bf : EReal)

/-- Exact relation between final charge and energetic cost along a single walk:
`pathFinalCharge G B p = B - d_B(p)`. -/
theorem pathFinalCharge_eq_sub {V : Type u} (G : WeightedDigraph V) (B : ℝ) {s t : V}
    (p : G.Walk s t) :
    pathFinalCharge G B p = (B : EReal) - (pathEnergeticCost G B p).toEReal := by
  unfold pathFinalCharge
  rw [pathEnergeticCost_eq_from]
  cases htr : traverseCharge G B B p with
  | none =>
    rw [pathEnergeticCostFrom_of_none htr, WithTop.toEReal_top]
    simp [EReal.sub_top]
  | some bf =>
    rw [pathEnergeticCostFrom_of_traverseCharge htr, WithTop.toEReal_coe, ← EReal.coe_sub]
    exact congrArg (fun r : ℝ ↦ (r : EReal)) (by ring)

/-- The *maximum final charge* `α_B(s, t)` with which `t` can be reached from `s` starting
with a full battery of capacity `B`, or `⊥` (`-∞`) if no traversable `s`-`t` walk exists
(`main.tex:409`). -/
@[nolint defsWithUnderscore]
noncomputable def maxFinalCharge {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s t : V) :
    EReal :=
  ⨆ p : G.Walk s t, pathFinalCharge G B p

private theorem coe_sub_toEReal_antitone (B : ℝ) {x y : WithTop ℝ} (hxy : x ≤ y) :
    (B : EReal) - y.toEReal ≤ (B : EReal) - x.toEReal := by
  cases x with
  | top =>
    have hy : y = ⊤ := top_unique hxy
    subst hy
    exact le_rfl
  | coe a =>
    cases y with
    | top =>
      simp [EReal.sub_top]
    | coe b =>
      have hab : a ≤ b := WithTop.coe_le_coe.mp hxy
      rw [WithTop.toEReal_coe, WithTop.toEReal_coe, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith

/-- Exact identity relating maximum final charge and minimum energetic cost (`main.tex:411`):
`α_B(s, t) = B - δ_B(s, t)` in `EReal`. -/
theorem maxFinalCharge_eq_sub {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s t : V) :
    maxFinalCharge G B s t = (B : EReal) - (energeticCost G B s t).toEReal := by
  unfold maxFinalCharge
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ?_
    rw [pathFinalCharge_eq_sub]
    exact coe_sub_toEReal_antitone B (energeticCost_le G B p)
  · set u := ⨆ p : G.Walk s t, pathFinalCharge G B p
    have hub : ∀ p : G.Walk s t, pathFinalCharge G B p ≤ u := fun p ↦ le_iSup _ p
    cases hd : energeticCost G B s t with
    | top =>
      simp [EReal.sub_top]
    | coe d =>
      cases hu : u with
      | top => exact le_top
      | bot =>
        have hall_top : ∀ p : G.Walk s t, (⊤ : WithTop ℝ) ≤ pathEnergeticCost G B p := by
          intro p
          have hp := hub p
          rw [hu, pathFinalCharge_eq_sub] at hp
          cases hpc : pathEnergeticCost G B p with
          | top => exact le_rfl
          | coe x =>
            rw [hpc, WithTop.toEReal_coe, ← EReal.coe_sub] at hp
            exact absurd (le_bot_iff.mp hp) (EReal.coe_ne_bot _)
        have htop : (⊤ : WithTop ℝ) ≤ energeticCost G B s t := le_energeticCost G B hall_top
        rw [hd] at htop
        exact absurd (top_unique htop) WithTop.coe_ne_top
      | coe r =>
        have hlb : ∀ p : G.Walk s t, WithTop.some (B - r) ≤ pathEnergeticCost G B p := by
          intro p
          have hp := hub p
          rw [hu, pathFinalCharge_eq_sub] at hp
          cases hpc : pathEnergeticCost G B p with
          | top => exact le_top
          | coe x =>
            rw [hpc, WithTop.toEReal_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hp
            exact WithTop.coe_le_coe.mpr (by linarith)
        have hle : WithTop.some (B - r) ≤ energeticCost G B s t := le_energeticCost G B hlb
        rw [hd, WithTop.coe_le_coe] at hle
        rw [WithTop.toEReal_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith

/-! ### Minimum initial charge `b_B(P)` and Lemma 5.1 -/

/-- The *minimum initial charge* `b_B(P)` at the start of walk `P` with which `P` can be
traversed under battery capacity `B`, or `⊤` (`∞`) if no initial charge in `[0, B]`
suffices (`main.tex:414`). -/
@[nolint defsWithUnderscore]
noncomputable def pathMinInitCharge {V : Type u} (G : WeightedDigraph V) (B : ℝ)
    {s t : V} (p : G.Walk s t) : WithTop ℝ :=
  sInf {x : WithTop ℝ |
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ B ∧ IsTraversableFrom G B b p ∧ x = WithTop.some b}

private theorem eAdd_le_coe_iff {B c b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B)
    {r : WithTop ℝ} (hr0 : (0 : WithTop ℝ) ≤ r) (hrB : r ≠ ⊤ → r ≤ (B : ℝ)) :
    eAdd B r (WithTop.some c) ≤ WithTop.some b ↔
      c ≤ b ∧ r ≤ WithTop.some (min (b - c) B) := by
  cases r with
  | top =>
    simp [eAdd_top_left]
  | coe x =>
    have hx0 : 0 ≤ x := WithTop.coe_le_coe.mp hr0
    have hxB : x ≤ B := WithTop.coe_le_coe.mp (hrB WithTop.coe_ne_top)
    rw [eAdd_coe_coe, clamp_coe]
    by_cases hneg : x + c < 0
    · simp only [hneg, ↓reduceIte, WithTop.coe_le_coe, le_min_iff]
      constructor
      · intro _
        exact ⟨by linarith, by linarith, hxB⟩
      · intro _
        exact hb0
    · by_cases hleB : x + c ≤ B
      · simp only [hneg, ↓reduceIte, hleB, WithTop.coe_le_coe, le_min_iff]
        constructor
        · intro hxb
          exact ⟨by linarith, by linarith, hxB⟩
        · rintro ⟨_, hxb, _⟩
          linarith
      · simp only [hneg, ↓reduceIte, hleB, top_le_iff, WithTop.coe_ne_top, false_iff, not_and,
          WithTop.coe_le_coe, le_min_iff]
        intro _ h
        linarith [h]

/-- Key operational duality for a single walk: for `0 ≤ b ≤ B`, a walk `p` is traversable
from initial charge `b` iff its reversal `p.reverse` in `G←` has energetic cost at most `b`. -/
theorem isTraversableFrom_iff_reverse_pathEnergeticCost_le {V : Type u}
    {G : WeightedDigraph V} {B : ℝ} (hB : 0 ≤ B) {s t : V} (p : G.Walk s t) :
    ∀ {b : ℝ}, 0 ≤ b → b ≤ B →
      (IsTraversableFrom G B b p ↔
        pathEnergeticCost G.reverse B p.reverse ≤ WithTop.some b) := by
  induction p using WeightedDigraph.Walk.inductionLeft with
  | nil =>
    intro b hb0 _
    rw [isTraversableFrom_iff, traverseCharge_nil, WeightedDigraph.Walk.reverse_nil,
      pathEnergeticCost_nil]
    simp [hb0]
  | @prepend u v hadj p' ih =>
    intro b hb0 hbB
    rw [WeightedDigraph.Walk.reverse_prepend, pathEnergeticCost_cons G.reverse hB p'.reverse hadj,
      WeightedDigraph.reverse_cost]
    have hstep : IsTraversableFrom G B b (WeightedDigraph.Walk.prepend hadj p') ↔
        G.cost u v ≤ b ∧ IsTraversableFrom G B (min (b - G.cost u v) B) p' := by
      rw [isTraversableFrom_iff, traverseCharge_prepend, stepCharge_some]
      by_cases hcb : G.cost u v ≤ b
      · simp [hcb, isTraversableFrom_iff]
      · simp [hcb]
    rw [hstep, eAdd_le_coe_iff hb0 hbB (zero_le_pathEnergeticCost G.reverse B p'.reverse)
      (pathEnergeticCost_le_capacity_of_ne_top G.reverse hB p'.reverse)]
    constructor
    · rintro ⟨hcb, htr⟩
      have hb'0 : 0 ≤ min (b - G.cost u v) B := le_min (by linarith) hB
      have hb'B : min (b - G.cost u v) B ≤ B := min_le_right _ _
      exact ⟨hcb, (ih hb'0 hb'B).mp htr⟩
    · rintro ⟨hcb, hle⟩
      have hb'0 : 0 ≤ min (b - G.cost u v) B := le_min (by linarith) hB
      have hb'B : min (b - G.cost u v) B ≤ B := min_le_right _ _
      exact ⟨hcb, (ih hb'0 hb'B).mpr hle⟩

/-- Traversability from a full battery `B` is invariant under reversing both the graph and
the walk. -/
theorem isTraversable_reverse_iff {V : Type u} {G : WeightedDigraph V} {B : ℝ} (hB : 0 ≤ B)
    {s t : V} (p : G.Walk s t) :
    IsTraversable G.reverse B p.reverse ↔ IsTraversable G B p := by
  have htr : IsTraversable G B p ↔ IsTraversableFrom G B B p := by
    rw [isTraversable_iff, isTraversableFrom_iff]
  rw [htr, isTraversableFrom_iff_reverse_pathEnergeticCost_le hB p hB le_rfl,
    ← pathEnergeticCost_lt_top_iff]
  constructor
  · intro hlt
    exact pathEnergeticCost_le_capacity_of_ne_top G.reverse hB p.reverse (ne_of_lt hlt)
  · intro hle
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top B)

/-- Exact path-level duality (`main.tex:414`): the minimum initial charge `b_B(P)` of a walk
`P` in `G` equals the energetic cost `d_B^{G←}(P←)` of its reversal in `G←`. -/
theorem pathMinInitCharge_eq_reverse_pathEnergeticCost {V : Type u} {G : WeightedDigraph V}
    {B : ℝ} (hB : 0 ≤ B) {s t : V} (p : G.Walk s t) :
    pathMinInitCharge G B p = pathEnergeticCost G.reverse B p.reverse := by
  unfold pathMinInitCharge
  set S : Set (WithTop ℝ) :=
    {x | ∃ b : ℝ, 0 ≤ b ∧ b ≤ B ∧ IsTraversableFrom G B b p ∧ x = WithTop.some b}
  have hbdd : BddBelow S := ⟨(0 : WithTop ℝ), by
    rintro _ ⟨b, hb0, _, _, rfl⟩
    exact WithTop.coe_le_coe.mpr hb0⟩
  cases hrev : pathEnergeticCost G.reverse B p.reverse with
  | top =>
    have hempty : S = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨b, hb0, hbB, htr, rfl⟩
      have hle := (isTraversableFrom_iff_reverse_pathEnergeticCost_le hB p hb0 hbB).mp htr
      rw [hrev] at hle
      exact WithTop.coe_ne_top (top_unique hle)
    rw [hempty, WithTop.sInf_empty]
  | coe x =>
    have hx0 : 0 ≤ x := by
      have h := zero_le_pathEnergeticCost G.reverse B p.reverse
      rw [hrev] at h
      exact WithTop.coe_le_coe.mp h
    have hxB : x ≤ B := by
      have h := pathEnergeticCost_le_capacity_of_ne_top G.reverse hB p.reverse
        (by rw [hrev]; exact WithTop.coe_ne_top)
      rw [hrev] at h
      exact WithTop.coe_le_coe.mp h
    have hx_mem : WithTop.some x ∈ S :=
      ⟨x, hx0, hxB,
        (isTraversableFrom_iff_reverse_pathEnergeticCost_le hB p hx0 hxB).mpr
          (by rw [hrev]), rfl⟩
    have hglb := WithTop.isGLB_sInf' hbdd
    refine le_antisymm (hglb.1 hx_mem) (hglb.2 ?_)
    rintro _ ⟨b, hb0, hbB, htr, rfl⟩
    have hle := (isTraversableFrom_iff_reverse_pathEnergeticCost_le hB p hb0 hbB).mp htr
    rwa [hrev] at hle

/-- **Lemma 5.1 (`main.tex:417`, base case)**: the minimum initial charge of
an empty walk is `0`. -/
@[simp]
theorem pathMinInitCharge_nil {V : Type u} (G : WeightedDigraph V) {B : ℝ} (hB : 0 ≤ B)
    (u : V) :
    pathMinInitCharge G B (WeightedDigraph.Walk.nil : G.Walk u u) = (0 : ℝ) := by
  rw [pathMinInitCharge_eq_reverse_pathEnergeticCost hB, WeightedDigraph.Walk.reverse_nil,
    pathEnergeticCost_nil G.reverse]

/-- **Lemma 5.1 (`main.tex:419-422`, inductive step)**:
for a walk `P = u_0 u_1 · P'`, `b_B(P) = c(u_0 u_1) ⊕_B b_B(P')`. -/
theorem pathMinInitCharge_prepend {V : Type u} (G : WeightedDigraph V) {B : ℝ} (hB : 0 ≤ B)
    {u v w : V} (h : G.Adj u v) (p' : G.Walk v w) :
    pathMinInitCharge G B (WeightedDigraph.Walk.prepend h p') =
      eAdd B (WithTop.some (G.cost u v)) (pathMinInitCharge G B p') := by
  rw [pathMinInitCharge_eq_reverse_pathEnergeticCost hB,
    pathMinInitCharge_eq_reverse_pathEnergeticCost hB,
    WeightedDigraph.Walk.reverse_prepend,
    pathEnergeticCost_cons G.reverse hB p'.reverse h,
    WeightedDigraph.reverse_cost,
    eAdd_comm]

/-- **Lemma 5.1 (`main.tex:421-422`, iterated right-fold form)**:
`b_B(P) = c_1 ⊕_B (c_2 ⊕_B (⋯ ⊕_B (c_k ⊕_B 0) ⋯))`. -/
theorem pathMinInitCharge_eq_foldr {V : Type u} (G : WeightedDigraph V) {B : ℝ} (hB : 0 ≤ B)
    {s t : V} (p : G.Walk s t) :
    pathMinInitCharge G B p =
      p.arcCosts.foldr (fun (c : ℝ) (acc : WithTop ℝ) ↦ eAdd B (WithTop.some c) acc) (0 : ℝ) := by
  induction p using WeightedDigraph.Walk.inductionLeft with
  | nil =>
    rw [pathMinInitCharge_nil G hB, WeightedDigraph.Walk.arcCosts_nil, List.foldr_nil]
  | prepend h p' ih =>
    rw [pathMinInitCharge_prepend G hB h p', WeightedDigraph.Walk.arcCosts_prepend,
      List.foldr_cons, ih]

/-! ### Minimum initial charge `β_B(s, t)` and Corollary 5.2 (`main.tex:409-430`) -/

/-- The *minimum initial charge* `β_B(s, t)` required at `s` to reach `t` under battery
capacity `B`, or `⊤` (`∞`) if no initial charge in `[0, B]` suffices (`main.tex:409`). -/
@[nolint defsWithUnderscore]
noncomputable def minInitCharge {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s t : V) :
    WithTop ℝ :=
  sInf {x : WithTop ℝ |
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ B ∧ (∃ p : G.Walk s t, IsTraversableFrom G B b p) ∧
      x = WithTop.some b}

/-- For `0 ≤ b ≤ B`, `δ_{B,b}(s, t) < ∞` iff there exists an `s`-`t` walk traversable from
initial charge `b`. -/
theorem energeticCostFrom_lt_top_iff {V : Type u} {G : WeightedDigraph V} {B b : ℝ}
    (hb0 : 0 ≤ b) (hbB : b ≤ B) (s t : V) :
    energeticCostFrom G B b s t < ⊤ ↔ ∃ p : G.Walk s t, IsTraversableFrom G B b p := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hall : ∀ p : G.Walk s t, (⊤ : WithTop ℝ) ≤ pathEnergeticCostFrom G B b p := by
      intro p
      have htop : pathEnergeticCostFrom G B b p = ⊤ := by
        by_contra hne
        exact hno p (pathEnergeticCostFrom_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne))
      rw [htop]
    have hge := le_energeticCostFrom G hb0 hbB hall
    exact not_lt_of_ge hge hlt
  · rintro ⟨p, hp⟩
    exact lt_of_le_of_lt (energeticCostFrom_le G hb0 hbB p)
      (pathEnergeticCostFrom_lt_top_iff.mpr hp)

/-- For `0 ≤ b ≤ B`, `δ_{B,b}(s, t) ≤ b` is equivalent to `δ_{B,b}(s, t) < ∞`
(`main.tex:158, 411`). -/
theorem energeticCostFrom_le_init_iff_lt_top {V : Type u} {G : WeightedDigraph V} {B b : ℝ}
    (hb0 : 0 ≤ b) (hbB : b ≤ B) (s t : V) :
    energeticCostFrom G B b s t ≤ WithTop.some b ↔ energeticCostFrom G B b s t < ⊤ := by
  constructor
  · intro hle
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top b)
  · intro hlt
    obtain ⟨p, hp⟩ := (energeticCostFrom_lt_top_iff hb0 hbB s t).mp hlt
    obtain ⟨bf, hbf⟩ := isTraversableFrom_iff.mp hp
    have ⟨hbf0, _⟩ := traverseCharge_mem_Icc hb0 hbB hbf
    have hple : pathEnergeticCostFrom G B b p ≤ WithTop.some b := by
      rw [pathEnergeticCostFrom_of_traverseCharge hbf, WithTop.coe_le_coe]
      linarith
    exact (energeticCostFrom_le G hb0 hbB p).trans hple

/-- Equivalent characterizations of `β_B(s, t)` as the infimum of `b ∈ [0, B]` with
`δ_{B,b}(s, t) < ∞` or `δ_{B,b}(s, t) ≤ b` (`main.tex:158, 411`). -/
theorem minInitCharge_eq_sInf_energeticCostFrom {V : Type u} (G : WeightedDigraph V) (B : ℝ)
    (s t : V) :
    minInitCharge G B s t =
      sInf {x : WithTop ℝ |
        ∃ b : ℝ, 0 ≤ b ∧ b ≤ B ∧ energeticCostFrom G B b s t < ⊤ ∧ x = WithTop.some b} ∧
    minInitCharge G B s t =
      sInf {x : WithTop ℝ |
        ∃ b : ℝ, 0 ≤ b ∧ b ≤ B ∧ energeticCostFrom G B b s t ≤ WithTop.some b ∧
          x = WithTop.some b} := by
  unfold minInitCharge
  constructor
  · congr 1
    ext x
    constructor <;> rintro ⟨b, hb0, hbB, h, rfl⟩
    · exact ⟨b, hb0, hbB, (energeticCostFrom_lt_top_iff hb0 hbB s t).mpr h, rfl⟩
    · exact ⟨b, hb0, hbB, (energeticCostFrom_lt_top_iff hb0 hbB s t).mp h, rfl⟩
  · congr 1
    ext x
    constructor <;> rintro ⟨b, hb0, hbB, h, rfl⟩
    · exact ⟨b, hb0, hbB,
        (energeticCostFrom_le_init_iff_lt_top hb0 hbB s t).mpr
          ((energeticCostFrom_lt_top_iff hb0 hbB s t).mpr h), rfl⟩
    · exact ⟨b, hb0, hbB,
        (energeticCostFrom_lt_top_iff hb0 hbB s t).mp
          ((energeticCostFrom_le_init_iff_lt_top hb0 hbB s t).mp h), rfl⟩

/-- **Corollary 5.2 (`main.tex:425-427`)**:
for every `s, t ∈ V`, `β_B^G(s, t) = δ_B^{G←}(t, s)`. -/
theorem minInitCharge_eq_reverse_energeticCost {V : Type u} {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) (s t : V) :
    minInitCharge G B s t = energeticCost G.reverse B t s := by
  unfold minInitCharge
  set S : Set (WithTop ℝ) :=
    {x | ∃ b : ℝ, 0 ≤ b ∧ b ≤ B ∧ (∃ p : G.Walk s t, IsTraversableFrom G B b p) ∧
      x = WithTop.some b}
  have hbdd : BddBelow S := ⟨(0 : WithTop ℝ), by
    rintro _ ⟨b, hb0, _, _, rfl⟩
    exact WithTop.coe_le_coe.mpr hb0⟩
  have hglb := WithTop.isGLB_sInf' hbdd
  refine le_antisymm ?_ ?_
  · refine le_energeticCost G.reverse B fun q ↦ ?_
    cases hq : pathEnergeticCost G.reverse B q with
    | top => exact le_top
    | coe b =>
      have hb0 : 0 ≤ b := by
        have h := zero_le_pathEnergeticCost G.reverse B q
        rw [hq] at h
        exact WithTop.coe_le_coe.mp h
      have hbB : b ≤ B := by
        have h := pathEnergeticCost_le_capacity_of_ne_top G.reverse hB q
          (by rw [hq]; exact WithTop.coe_ne_top)
        rw [hq] at h
        exact WithTop.coe_le_coe.mp h
      let p : G.Walk s t := q.reverse
      have hp_rev : p.reverse = q := WeightedDigraph.Walk.reverse_reverse (G := G.reverse) q
      have htr : IsTraversableFrom G B b p :=
        (isTraversableFrom_iff_reverse_pathEnergeticCost_le hB p hb0 hbB).mpr (by rw [hp_rev, hq])
      exact hglb.1 ⟨b, hb0, hbB, ⟨p, htr⟩, rfl⟩
  · refine hglb.2 ?_
    rintro _ ⟨b, hb0, hbB, ⟨p, htr⟩, rfl⟩
    have hle := (isTraversableFrom_iff_reverse_pathEnergeticCost_le hB p hb0 hbB).mp htr
    exact (energeticCost_le G.reverse B p.reverse).trans hle

/-! ### Reversal invariance and algorithmic corollaries (`main.tex:429-430`) -/

/-- Negating a valid potential yields a valid potential on the reversed graph `G←` (and
conversely). -/
theorem isValidPotential_reverse_neg_iff {V : Type u} {G : WeightedDigraph V} {p : V → ℝ} :
    IsValidPotential G.reverse (fun v ↦ -p v) ↔ IsValidPotential G p := by
  rw [isValidPotential_iff, isValidPotential_iff]
  constructor
  · intro h u v hadj
    have h' := h v u hadj
    rw [WeightedDigraph.reverse_cost] at h'
    linarith
  · intro h u v hadj
    have h' := h v u hadj
    rw [WeightedDigraph.reverse_cost]
    linarith

private theorem hasNoNegativeCycles_of_reverse {V : Type u} {G : WeightedDigraph V}
    (h : HasNoNegativeCycles G.reverse) : HasNoNegativeCycles G := by
  rw [hasNoNegativeCycles_iff] at h ⊢
  intro v c
  have h' := h v c.reverse
  rwa [WeightedDigraph.walkWeight_reverse (G := G) c] at h'

/-- Absence of negative cycles is invariant under reversing all arcs. -/
theorem hasNoNegativeCycles_reverse_iff {V : Type u} {G : WeightedDigraph V} :
    HasNoNegativeCycles G.reverse ↔ HasNoNegativeCycles G :=
  ⟨hasNoNegativeCycles_of_reverse,
    fun h ↦ hasNoNegativeCycles_of_reverse (G := G.reverse) (by simpa using h)⟩

private theorem hasNoTraversableNegativeCycles_of_reverse {V : Type u} {G : WeightedDigraph V}
    {B : ℝ} (hB : 0 ≤ B) (h : HasNoTraversableNegativeCycles G.reverse B) :
    HasNoTraversableNegativeCycles G B := by
  rw [hasNoTraversableNegativeCycles_iff] at h ⊢
  intro v c htr
  have htr' : IsTraversable G.reverse B c.reverse := (isTraversable_reverse_iff hB c).mpr htr
  have h' := h v c.reverse htr'
  rwa [WeightedDigraph.walkWeight_reverse (G := G) c] at h'

/-- Absence of traversable negative cycles is invariant under reversing all arcs. -/
theorem hasNoTraversableNegativeCycles_reverse_iff {V : Type u} {G : WeightedDigraph V}
    {B : ℝ} (hB : 0 ≤ B) :
    HasNoTraversableNegativeCycles G.reverse B ↔ HasNoTraversableNegativeCycles G B :=
  ⟨hasNoTraversableNegativeCycles_of_reverse hB,
    fun h ↦ hasNoTraversableNegativeCycles_of_reverse (G := G.reverse) hB (by simpa using h)⟩

/-- **Single-target minimum initial-charge algorithm (`main.tex:429-430`)**:
given a valid potential `p` for `G`, running `e-Dijkstra` on `G←` with potential `-p` from
target `t` computes `β_B^G(s, t)` for all sources `s ∈ V` in `O(m + n log n)` operations
(bounded by `eDijkFibBudget C n m`, which is `O(m + n log₂ n)` by
`eDijkstra_isBigO_linearithmic`). -/
theorem singleTargetMinInitCharge_correct {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedDigraph V} [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B)
    {p : V → ℝ} (hp : IsValidPotential G p) (Arev : OutAdjList G.reverse) (t : V) (C : ℕ) :
    let st := eDijkstra B (fun v ↦ -p v) Arev t
    st.heap = ∅ ∧
    (∀ s : V, st.dist s = minInitCharge G B s t) ∧
    IsMinEnergeticTree G.reverse B t st.pred ∧
    eDijkCost C (C * (Nat.log 2 (Fintype.card V) + 1)) C st ≤
      eDijkFibBudget C (Fintype.card V) G.arcCount := by
  have hp_rev : IsValidPotential G.reverse (fun v ↦ -p v) :=
    isValidPotential_reverse_neg_iff.mpr hp
  have hcor := eDijkstra_correct hB hp_rev Arev t
  have hcost := (eDijkstra_isBigO_linearithmic C).2.2 G.reverse Arev B (fun v ↦ -p v) t hB hp_rev
  rw [WeightedDigraph.arcCount_reverse] at hcost
  refine ⟨hcor.1, fun s ↦ ?_, hcor.2.2.1, hcost⟩
  rw [hcor.2.1 s, minInitCharge_eq_reverse_energeticCost hB s t]

/-- **All-pairs minimum initial-charge algorithm (`main.tex:430`)**:
on any finite graph `G` with no negative cycles and duplicate-free vertex list `vs`, running
`allPairsEnergeticPaths` on `G←` computes `β_B^G(s, t)` for all pairs `(s, t)` in
`O(mn + n^2 log n)` operations (bounded by `allPairsBudget C n m`, which is
`O(mn + n^2 log₂ n)` by `allPairsEnergeticPaths_isBigO`). -/
theorem allPairsMinInitCharge_correct {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedDigraph V} [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B)
    (hno : HasNoNegativeCycles G) (Arev : OutAdjList G.reverse) {vs : List V}
    (hvs : ∀ v, v ∈ vs) (hnodup : vs.Nodup) (C : ℕ) :
    ∃ res : V → EDijkState V,
      allPairsEnergeticPaths G.reverse B Arev vs = some res ∧
      (∀ s t : V, (res t).dist s = minInitCharge G B s t) ∧
      allPairsCost C Arev vs res ≤ allPairsBudget C (Fintype.card V) G.arcCount := by
  have hno_rev : HasNoNegativeCycles G.reverse := hasNoNegativeCycles_reverse_iff.mpr hno
  obtain ⟨res, hrun, hdist, _, hcost⟩ :=
    allPairsEnergeticPaths_correct hB hno_rev Arev hvs hnodup C
  rw [WeightedDigraph.arcCount_reverse] at hcost
  refine ⟨res, hrun, fun s t ↦ ?_, hcost⟩
  rw [hdist t s, minInitCharge_eq_reverse_energeticCost hB s t]

/-! ### Concrete non-degenerate joint-hypothesis non-vacuity witness -/

/-- A concrete 4-vertex weighted digraph with positive, negative (regenerative),
over-capacity, and zero-weight cycle arcs used to witness non-vacuity of the main theorems:
* `0 → 1` (cost `4`), `1 → 2` (cost `-3`), `2 → 3` (cost `3`),
* `0 → 2` (cost `2`), `2 → 1` (cost `3`, forming a zero-weight cycle `1 ↔ 2`),
* `1 → 3` (cost `6`, untraversable for `B = 5`). -/
private def witnessGraph : WeightedDigraph (Fin 4) where
  toDigraph :=
    { Adj u v :=
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) }
  cost u v :=
    if u = 0 ∧ v = 1 then 4
    else if u = 1 ∧ v = 2 then -3
    else if u = 2 ∧ v = 3 then 3
    else if u = 0 ∧ v = 2 then 2
    else if u = 2 ∧ v = 1 then 3
    else if u = 1 ∧ v = 3 then 6
    else 0

private instance instDecidableRelWitnessGraphAdj : DecidableRel witnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
     (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3)))

private def witnessPotential : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -4

private theorem witnessGraph_adj (u v : Fin 4) :
    witnessGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) :=
  Iff.rfl

private theorem witnessPotential_valid : IsValidPotential witnessGraph witnessPotential := by
  rw [isValidPotential_iff]
  intro u v hadj
  rw [witnessGraph_adj] at hadj
  fin_cases u <;> fin_cases v <;>
    simp [witnessGraph, witnessPotential] at hadj ⊢ <;> norm_num

/-- Non-degenerate joint-hypothesis non-vacuity witness on `witnessGraph` (`4` vertices, `6`
arcs, `B = 5`, containing positive, negative, over-capacity, and zero-weight cycle arcs):
simultaneously instantiates the hypotheses and verifies non-trivial outputs of Theorem 3.1
(`eBF_correct`), Corollary 3.2 (`energeticCost_eq_of_relax_le`), Lemma 4.1
(`eDijkstra_key_invariant`), Theorem 4.2 (`eDijkstra_correct`), Corollary 4.3
(`allPairsEnergeticPaths_correct`), and Corollary 5.2 (`minInitCharge_eq_reverse_energeticCost`,
`singleTargetMinInitCharge_correct`, `allPairsMinInitCharge_correct`), with a concrete
upper bound `δ_5(0, 3) ≤ 4` attained via the negative regenerative arc `1 → 2`. -/
theorem nonvacuity_main_theorems :
    ∃ (G : WeightedDigraph (Fin 4)) (_ : DecidableRel G.Adj) (B : ℝ) (p : Fin 4 → ℝ)
      (A : OutAdjList G) (Arev : OutAdjList G.reverse),
      0 < B ∧
      G.arcCount = 6 ∧
      (∃ u v, G.Adj u v ∧ G.cost u v < 0) ∧
      IsValidPotential G p ∧
      HasNoNegativeCycles G ∧
      HasNoTraversableNegativeCycles G B ∧
      energeticCost G B 0 3 ≤ (4 : ℝ) ∧
      (eBF B A 0).dist 3 = energeticCost G B 0 3 ∧
      (eDijkstra B p A 0).dist 3 = energeticCost G B 0 3 ∧
      IsMinEnergeticTree G B 0 (eDijkstra B p A 0).pred ∧
      (eDijkstra B (fun v ↦ -p v) Arev 3).dist 0 = minInitCharge G B 0 3 := by
  let A := canonicalOutAdj witnessGraph
  let Arev := canonicalOutAdj witnessGraph.reverse
  have hB : (0 : ℝ) ≤ 5 := by norm_num
  have hp := witnessPotential_valid
  have hno := hasNoNegativeCycles_of_isValidPotential hp
  have hneg := hno.hasNoTraversableNegativeCycles 5
  have h01 : witnessGraph.Adj 0 1 := (witnessGraph_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : witnessGraph.Adj 1 2 := (witnessGraph_adj 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : witnessGraph.Adj 2 3 :=
    (witnessGraph_adj 2 3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  let walk03 : witnessGraph.Walk 0 3 :=
    (((WeightedDigraph.Walk.nil : witnessGraph.Walk 0 0).snoc h01).snoc h12).snoc h23
  have hwalk03_cost : pathEnergeticCost witnessGraph 5 walk03 = (4 : ℝ) := by
    rw [pathEnergeticCost_cons witnessGraph hB _ h23,
      pathEnergeticCost_cons witnessGraph hB _ h12,
      pathEnergeticCost_cons witnessGraph hB _ h01,
      pathEnergeticCost_nil]
    have hc01 : witnessGraph.cost 0 1 = 4 := by simp [witnessGraph]
    have hc12 : witnessGraph.cost 1 2 = -3 := by simp [witnessGraph]
    have hc23 : witnessGraph.cost 2 3 = 3 := by simp [witnessGraph]
    rw [hc01, hc12, hc23, eAdd_coe_coe, clamp_coe_of_mem_Icc (by norm_num) (by norm_num),
      eAdd_coe_coe, clamp_coe_of_mem_Icc (by norm_num) (by norm_num),
      eAdd_coe_coe, clamp_coe_of_mem_Icc (by norm_num) (by norm_num)]
    norm_num
  have hcards : witnessGraph.arcCount = 6 := by
    rw [WeightedDigraph.arcCount_eq_sum_outDegree]
    decide
  refine ⟨witnessGraph, instDecidableRelWitnessGraphAdj, 5, witnessPotential, A, Arev,
    by norm_num, hcards, ⟨1, 2, h12, by simp [witnessGraph]⟩, hp, hno, hneg,
    (energeticCost_le witnessGraph 5 walk03).trans_eq hwalk03_cost,
    (eBF_correct hB hneg A 0).2.1 3,
    (eDijkstra_correct hB hp A 0).2.1 3,
    (eDijkstra_correct hB hp A 0).2.2.1,
    (singleTargetMinInitCharge_correct hB hp Arev 3 1).2.1 0⟩

end Papers.arxiv_2305_19015
