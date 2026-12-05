module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13769.TreeCharacterization

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Tree Dynamic Programming: `lem:observation` and `lem:countFix`

Formalization of the capacity-constrained edge-subset counts and tree-DP recurrences from
Section 4.1 (`main.tex:491-611`) and Section 5 (`main.tex:1080-1091`):
* `capLegal`, literal `wCount` (`main.tex:546-550`), and unclamped `wCountUnclamped`
  (Algorithm 1's exact DP invariant).
* Lemma `lem:observation` (`main.tex:556-558`): $|E_{fix}(T)| = w(T_R, b_t)$ and the pure-cycle
  analogue $|E_{pure}(T)| = w_{pure}(T_R, b_t)$.
* Lemma `lem:countFix` (`main.tex:561-569`):
  - `wCountUnclamped_join_edge` and `lem_countFix_first_unclamped`: exact recurrences for
    `wCountUnclamped` valid for all $b \ge 0$.
  - `lem_countFix_le`: repaired recurrence for literal `wCount` under the sharp condition
    $b \le b_i$.
  - `lem_countFix_counterexample`: concrete counterexample when $b > b_i$ under the literal
    clamped definition of $w(S, b)$.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 1: Capacity-Constrained Legal Edge Subsets and $w(S, b)$ -/

/-- The finite set of edge subsets $F \subseteq E(H)$ satisfying $\deg_F(v) \le \mathrm{cap}(v)$
for every vertex $v$ of $H$. -/
def capLegal {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (cap : V → ℕ) : Finset (Finset (Sym2 V)) :=
  H.edgeFinset.powerset.filter (fun F ↦ ∀ v : V, edgeDeg F v ≤ cap v)

/-- Membership characterization of `capLegal`. -/
theorem mem_capLegal_iff {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {cap : V → ℕ} {F : Finset (Sym2 V)} :
    F ∈ capLegal H cap ↔ F ⊆ H.edgeFinset ∧ ∀ v : V, edgeDeg F v ≤ cap v := by
  simp [capLegal]

/-- The paper's literal function $w(S, b)$ (`main.tex:546-550`), taking an integer bound `b : ℤ`
(with $w(S, b) = 0$ for $b < 0$): counts subsets $F \subseteq E(S)$ with $\deg_F(u) \le b_u$ for
all $u \in S$ and $\deg_F(s) \le b$. -/
def wCount {V : Type*} [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    [DecidableRel S.Adj] (s : V) (cap : V → ℕ) (b : ℤ) : ℕ :=
  if 0 ≤ b then
    (capLegal S (Function.update cap s (min (cap s) b.toNat))).card
  else
    0

/-- The unclamped variant $w'(S, b)$ imposing $\deg_F(u) \le b_u$ for $u \neq s$ and
$\deg_F(s) \le b$ (with $w'(S, b) = 0$ for $b < 0$). Agrees with `wCount` whenever $b \le b_s$,
and satisfies the recurrence of Lemma `lem:countFix` for all $b \ge 0$. -/
def wCountUnclamped {V : Type*} [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    [DecidableRel S.Adj] (s : V) (cap : V → ℕ) (b : ℤ) : ℕ :=
  if 0 ≤ b then
    (capLegal S (Function.update cap s b.toNat)).card
  else
    0

/-- Whenever $b \le \mathrm{cap}(s)$, literal `wCount` agrees with `wCountUnclamped`. -/
theorem wCount_eq_wCountUnclamped_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (s : V) (cap : V → ℕ) {b : ℤ}
    (hb : b ≤ cap s) : wCount S s cap b = wCountUnclamped S s cap b := by
  unfold wCount wCountUnclamped
  split_ifs with h0
  · have hmin : min (cap s) b.toNat = b.toNat := Nat.min_eq_right (by omega)
    rw [hmin]
  · rfl

/-- At `b = cap s`, `wCount S s cap (cap s)` equals `(capLegal S cap).card`. -/
theorem wCount_self {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (s : V) (cap : V → ℕ) :
    wCount S s cap (cap s) = (capLegal S cap).card := by
  unfold wCount
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, min_self, Function.update_eq_self]

/-- At `b = -1`, literal `wCount` equals `0` (`main.tex:549`). -/
theorem wCount_neg_one {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (s : V) (cap : V → ℕ) :
    wCount S s cap (-1) = 0 := by
  simp [wCount]

/-- At `b = -1`, `wCountUnclamped` equals `0`. -/
theorem wCountUnclamped_neg_one {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (s : V) (cap : V → ℕ) :
    wCountUnclamped S s cap (-1) = 0 := by
  simp [wCountUnclamped]

/-- On a single-vertex graph, `wCountUnclamped` is `1` for every `b ≥ 0` (`main.tex:550-552`). -/
theorem wCountUnclamped_subsingleton {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (s : V) (cap : V → ℕ) {b : ℤ} (hb : 0 ≤ b) :
    wCountUnclamped S s cap b = 1 := by
  unfold wCountUnclamped
  simp only [hb, ↓reduceIte]
  have hsub : capLegal S (Function.update cap s b.toNat) = {∅} := by
    ext F
    simp only [mem_capLegal_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hF, _⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have he' := SimpleGraph.mem_edgeFinset.mp (hF he)
      induction e using Sym2.ind with
      | _ a c => exact S.loopless.irrefl a (Subsingleton.elim c a ▸ he')
    · rintro rfl
      exact ⟨Finset.empty_subset _, fun v ↦ by simp⟩
  rw [hsub, Finset.card_singleton]

/-- Congruence of `wCountUnclamped` across equal induced vertex finsets. -/
theorem wCountUnclamped_induce_congr {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (cap : V → ℕ)
    {S₁ S₂ : Finset V} (hS : S₁ = S₂) {r : V} (hr₁ : r ∈ S₁) (hr₂ : r ∈ S₂) (b : ℤ) :
    wCountUnclamped (H.induce (↑S₁ : Set V)) ⟨r, hr₁⟩ (fun x ↦ cap x.val) b =
    wCountUnclamped (H.induce (↑S₂ : Set V)) ⟨r, hr₂⟩ (fun x ↦ cap x.val) b := by
  subst hS
  rfl

/-- Evaluation of `wCountUnclamped` for nonnegative `b`. -/
theorem wCountUnclamped_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (s : V) (cap : V → ℕ) {b : ℤ} (hb : 0 ≤ b) :
    wCountUnclamped S s cap b = (capLegal S (Function.update cap s b.toNat)).card := by
  unfold wCountUnclamped
  simp only [hb, ↓reduceIte]

/-- Evaluation of `wCountUnclamped` for negative `b`. -/
theorem wCountUnclamped_of_neg {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (s : V) (cap : V → ℕ) {b : ℤ} (hb : b < 0) :
    wCountUnclamped S s cap b = 0 := by
  unfold wCountUnclamped
  have hnot : ¬(0 ≤ b) := by omega
  simp only [hnot, ↓reduceIte]

/-- `wCountUnclamped` depends on `cap` only at vertices different from the root `s`. -/
theorem wCountUnclamped_congr_cap {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [DecidableRel S.Adj] (s : V) {cap₁ cap₂ : V → ℕ}
    (h : ∀ v, v ≠ s → cap₁ v = cap₂ v) (b : ℤ) :
    wCountUnclamped S s cap₁ b = wCountUnclamped S s cap₂ b := by
  by_cases hb : 0 ≤ b
  · rw [wCountUnclamped_of_nonneg _ _ _ hb, wCountUnclamped_of_nonneg _ _ _ hb]
    have hfun : Function.update cap₁ s b.toNat = Function.update cap₂ s b.toNat := by
      funext v
      by_cases hvs : v = s
      · subst hvs; simp
      · rw [Function.update_of_ne hvs, Function.update_of_ne hvs, h v hvs]
    rw [hfun]
  · have hlt : b < 0 := by omega
    rw [wCountUnclamped_of_neg _ _ _ hlt, wCountUnclamped_of_neg _ _ _ hlt]

private lemma map_edges_subset_edgeFinset {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : V ↪ W) (hf : ∀ {a b : V}, G₁.Adj a b → G₂.Adj (f a) (f b))
    {F : Finset (Sym2 V)} (hF : F ⊆ G₁.edgeFinset) :
    F.map f.sym2Map ⊆ G₂.edgeFinset := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
  have hy' := SimpleGraph.mem_edgeFinset.mp (hF hy)
  rw [SimpleGraph.mem_edgeFinset]
  induction y using Sym2.ind with
  | _ a b => exact hf hy'

private lemma edgeDeg_map_subtype_eq_zero {V : Type*} [DecidableEq V] {P : V → Prop}
    (F : Finset (Sym2 {v : V // P v})) {w : V} (hw : ¬P w) :
    edgeDeg (F.map (Function.Embedding.subtype P).sym2Map) w = 0 := by
  rw [edgeDeg_eq_zero_iff]
  intro x hx hwx
  rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
  induction y using Sym2.ind with
  | _ a b =>
    change w ∈ s(a.val, b.val) at hwx
    rw [Sym2.mem_iff] at hwx
    rcases hwx with rfl | rfl
    · exact hw a.prop
    · exact hw b.prop

/-- Isomorphism invariance of `wCountUnclamped`. -/
theorem wCountUnclamped_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (c₁ : V → ℕ) (c₂ : W → ℕ) (hce : ∀ v, c₂ (e v) = c₁ v)
    (r : V) (b : ℤ) :
    wCountUnclamped G₁ r c₁ b = wCountUnclamped G₂ (e r) c₂ b := by
  by_cases hb : 0 ≤ b
  · rw [wCountUnclamped_of_nonneg _ _ _ hb, wCountUnclamped_of_nonneg _ _ _ hb]
    let f : V ↪ W := e.toEquiv.toEmbedding
    let g : W ↪ V := e.symm.toEquiv.toEmbedding
    refine Finset.card_bij (fun F _ ↦ F.map f.sym2Map) ?_ ?_ ?_
    · intro F hF
      rw [mem_capLegal_iff] at hF ⊢
      refine ⟨map_edges_subset_edgeFinset f (fun h ↦ e.map_rel_iff.mpr h) hF.1, fun w ↦ ?_⟩
      have hw : w = f (e.symm w) := (e.apply_symm_apply w).symm
      rw [hw, edgeDeg_map]
      have hle := hF.2 (e.symm w)
      by_cases hwr : e.symm w = r
      · rw [hwr, Function.update_self] at hle
        have h2 : f (e.symm w) = e r := by simp [f, hwr]
        rw [h2, hwr, Function.update_self]; exact hle
      · rw [Function.update_of_ne hwr] at hle
        have h2 : f (e.symm w) ≠ e r := fun h ↦ hwr (e.injective h)
        rw [Function.update_of_ne h2, show f (e.symm w) = e (e.symm w) from rfl, hce (e.symm w)]
        exact hle
    · intro _ _ _ _ h; exact Finset.map_injective _ h
    · intro F' hF'
      refine ⟨F'.map g.sym2Map, ?_, ?_⟩
      · rw [mem_capLegal_iff] at hF' ⊢
        refine ⟨map_edges_subset_edgeFinset g (fun h ↦ e.symm.map_rel_iff.mpr h) hF'.1, fun v ↦ ?_⟩
        have hv : v = g (e v) := (e.symm_apply_apply v).symm
        rw [hv, edgeDeg_map]
        have hle := hF'.2 (e v)
        by_cases hvr : v = r
        · subst hvr
          rw [Function.update_self] at hle
          rw [show g (e v) = v from e.symm_apply_apply v, Function.update_self]
          exact hle
        · have h2 : e v ≠ e r := fun h ↦ hvr (e.injective h)
          rw [Function.update_of_ne h2, hce v] at hle
          rw [show g (e v) = v from e.symm_apply_apply v, Function.update_of_ne hvr]
          exact hle
      · ext z
        simp only [Finset.mem_map, Function.Embedding.sym2Map_apply]
        constructor
        · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
          have hfg : Sym2.map f (Sym2.map g w) = w := by
            induction w using Sym2.ind with
            | _ a c => change s(e (e.symm a), e (e.symm c)) = s(a, c); simp
          rwa [hfg]
        · intro hz
          refine ⟨Sym2.map g z, ⟨z, hz, rfl⟩, ?_⟩
          induction z using Sym2.ind with
          | _ a c => change s(e (e.symm a), e (e.symm c)) = s(a, c); simp
  · have hlt : b < 0 := by omega
    rw [wCountUnclamped_of_neg _ _ _ hlt, wCountUnclamped_of_neg _ _ _ hlt]

/-- `|eFix G|` equals `wCountUnclamped G v (fun x ↦ G.degree x / 2) (G.degree v / 2)` for any
root vertex `v`. -/
theorem card_eFix_eq_wCountUnclamped {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (eFix G).card = wCountUnclamped G v (fun x ↦ G.degree x / 2) (G.degree v / 2 : ℕ) := by
  rw [wCountUnclamped_of_nonneg _ _ _ (Nat.cast_nonneg _), Int.toNat_natCast,
    Function.update_eq_self]
  congr 1
  ext F
  simp only [mem_eFix_iff, isFLegal_iff, mem_capLegal_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  omega

/-! ### Part 2: Lemma `lem:observation` (Reduction from $T$ to $T_R$) -/

/-- **Lemma `lem:observation`** (`main.tex:556-558`): For any finite tree $T$ with at least one
inner node and $T_R = \mathrm{leafPruned}(T)$ annotated with $b_v = \lfloor \deg_T(v) / 2 \rfloor$,
for any chosen root $t$ of $T_R$, $|E_{fix}(T)| = w(T_R, b_t)$. -/
theorem lem_observation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (root : LeafPrunedVert G) :
    (eFix G).card = wCount (leafPruned G) root (fun v ↦ G.degree v.val / 2)
      (G.degree root.val / 2 : ℕ) := by
  rw [wCount_self]
  let emb : LeafPrunedVert G ↪ V := Function.Embedding.subtype _
  symm
  refine Finset.card_bij (fun F _ ↦ F.map emb.sym2Map) ?_ ?_ ?_
  · intro F hF
    rw [mem_capLegal_iff] at hF
    rw [mem_eFix_iff, isFLegal_iff]
    refine ⟨map_edges_subset_edgeFinset emb (fun h ↦ leafPruned_adj_iff.mp h) hF.1, fun w ↦ ?_⟩
    by_cases hw : IsInner G w
    · let u : LeafPrunedVert G := ⟨w, hw⟩
      have hdeg : edgeDeg (F.map emb.sym2Map) w = edgeDeg F u := by
        simpa [emb, u] using edgeDeg_map emb F u
      rw [hdeg]
      have hle : edgeDeg F u ≤ G.degree w / 2 := hF.2 u
      omega
    · rw [edgeDeg_map_subtype_eq_zero F hw]
      omega
  · intro F₁ _ F₂ _ h
    exact Finset.map_injective _ h
  · intro F hF
    have hsub2 := subset_highDegEdges_two_of_mem_eFix hF
    rw [mem_eFix_iff, isFLegal_iff] at hF
    let F' : Finset (Sym2 (LeafPrunedVert G)) :=
      (leafPruned G).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)
    have hmap : F'.map emb.sym2Map = F := by
      ext z
      simp only [Finset.mem_map, F', Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hz
        have hz2 := mem_highDegEdges_iff.mp (hsub2 hz)
        have hz_adj := SimpleGraph.mem_edgeFinset.mp hz2.1
        induction z using Sym2.ind with
        | _ a b =>
          have ha : IsInner G a := isInner_iff.mpr (hz2.2 a (Sym2.mem_mk_left a b))
          have hb : IsInner G b := isInner_iff.mpr (hz2.2 b (Sym2.mem_mk_right a b))
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, hz⟩, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]
          exact leafPruned_adj_iff.mpr hz_adj
    refine ⟨F', ?_, hmap⟩
    rw [mem_capLegal_iff]
    refine ⟨Finset.filter_subset _ _, fun u ↦ ?_⟩
    have hdeg : edgeDeg F' u = edgeDeg F u.val := by
      rw [← hmap]
      simpa [emb] using (edgeDeg_map emb F' u).symm
    rw [hdeg]
    have hle := hF.2 u.val
    omega

/-- Pure 2-cycle analogue of Lemma `lem:observation` (`main.tex:1084-1090`):
for any finite graph $G$ with $\deg(v) \ge 1$ for all $v$ (e.g., any tree on $n \ge 2$ nodes),
$|E_{pure}(G)| = w(T_R, b_t)$ with $b_v = \lfloor (\deg_G(v) - 1) / 2 \rfloor$. -/
theorem lem_observation_pure {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : ∀ v : V, 1 ≤ G.degree v)
    (root : LeafPrunedVert G) :
    (ePure G).card = wCount (leafPruned G) root (fun v ↦ (G.degree v.val - 1) / 2)
      ((G.degree root.val - 1) / 2 : ℕ) := by
  rw [wCount_self]
  let emb : LeafPrunedVert G ↪ V := Function.Embedding.subtype _
  symm
  refine Finset.card_bij (fun F _ ↦ F.map emb.sym2Map) ?_ ?_ ?_
  · intro F hF
    rw [mem_capLegal_iff] at hF
    rw [mem_ePure_iff, isPLegal_iff]
    refine ⟨map_edges_subset_edgeFinset emb (fun h ↦ leafPruned_adj_iff.mp h) hF.1, fun w ↦ ?_⟩
    by_cases hw : IsInner G w
    · let u : LeafPrunedVert G := ⟨w, hw⟩
      have hdeg : edgeDeg (F.map emb.sym2Map) w = edgeDeg F u := by
        simpa [emb, u] using edgeDeg_map emb F u
      rw [hdeg]
      have hle : edgeDeg F u ≤ (G.degree w - 1) / 2 := hF.2 u
      have hpos := hmin w
      omega
    · rw [edgeDeg_map_subtype_eq_zero F hw]
      have hpos := hmin w
      omega
  · intro F₁ _ F₂ _ h
    exact Finset.map_injective _ h
  · intro F hF
    have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
    rw [mem_ePure_iff, isPLegal_iff] at hF
    let F' : Finset (Sym2 (LeafPrunedVert G)) :=
      (leafPruned G).edgeFinset.filter (fun y ↦ emb.sym2Map y ∈ F)
    have hmap : F'.map emb.sym2Map = F := by
      ext z
      simp only [Finset.mem_map, F', Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hz
        have hz3 := mem_highDegEdges_iff.mp (hsub3 hz)
        have hz_adj := SimpleGraph.mem_edgeFinset.mp hz3.1
        induction z using Sym2.ind with
        | _ a b =>
          have ha : IsInner G a :=
            isInner_iff.mpr (by have := hz3.2 a (Sym2.mem_mk_left a b); omega)
          have hb : IsInner G b :=
            isInner_iff.mpr (by have := hz3.2 b (Sym2.mem_mk_right a b); omega)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, hz⟩, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]
          exact leafPruned_adj_iff.mpr hz_adj
    refine ⟨F', ?_, hmap⟩
    rw [mem_capLegal_iff]
    refine ⟨Finset.filter_subset _ _, fun u ↦ ?_⟩
    have hdeg : edgeDeg F' u = edgeDeg F u.val := by
      rw [← hmap]
      simpa [emb] using (edgeDeg_map emb F' u).symm
    rw [hdeg]
    have hlt := hF.2 u.val
    omega

/-! ### Part 3: Lemma `lem:countFix` (Recurrence, Counterexample, and Sharp Repair) -/

/-- General gluing recurrence for `wCountUnclamped` when two disjoint subtrees `S₁` (with root `i`)
and `S₂` (with root `k`) of a graph `H` are joined by a single bridge edge `s(i, k)` to form
`S₁ ∪ S₂ ∪ {s(i, k)}`. This captures both cases of Lemma `lem:countFix` (`main.tex:561-569`)
uniformly on `wCountUnclamped` for all $b \ge 0$. -/
theorem wCountUnclamped_join_edge {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (cap : V → ℕ)
    {A B : Finset V} {i k : V}
    (hdisj : Disjoint A B) (hiA : i ∈ A) (hkB : k ∈ B) (hik : H.Adj i k)
    (hbridge : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b → a = i ∧ b = k)
    {b : ℕ} :
    wCountUnclamped (H.induce (↑(A ∪ B) : Set V)) ⟨i, Finset.mem_union_left _ hiA⟩
      (fun x ↦ cap x.val) b =
    wCountUnclamped (H.induce (↑A : Set V)) ⟨i, hiA⟩ (fun x ↦ cap x.val) b *
      wCountUnclamped (H.induce (↑B : Set V)) ⟨k, hkB⟩ (fun x ↦ cap x.val) (cap k) +
    wCountUnclamped (H.induce (↑A : Set V)) ⟨i, hiA⟩ (fun x ↦ cap x.val) ((b : ℤ) - 1) *
      wCountUnclamped (H.induce (↑B : Set V)) ⟨k, hkB⟩ (fun x ↦ cap x.val) ((cap k : ℤ) - 1) := by
  classical
  let U := (A ∪ B : Finset V)
  let HU := H.induce (↑U : Set V)
  let HA := H.induce (↑A : Set V)
  let HB := H.induce (↑B : Set V)
  let iU : (↑U : Set V) := ⟨i, Finset.mem_union_left _ hiA⟩
  let kU : (↑U : Set V) := ⟨k, Finset.mem_union_right _ hkB⟩
  let iA : (↑A : Set V) := ⟨i, hiA⟩
  let kB : (↑B : Set V) := ⟨k, hkB⟩
  let embA : (↑A : Set V) ↪ (↑U : Set V) :=
    ⟨fun x ↦ ⟨x.val, Finset.mem_union_left _ x.prop⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : (↑U : Set V) → V) h)⟩
  let embB : (↑B : Set V) ↪ (↑U : Set V) :=
    ⟨fun x ↦ ⟨x.val, Finset.mem_union_right _ x.prop⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : (↑U : Set V) → V) h)⟩
  let capU := Function.update (fun x : (↑U : Set V) ↦ cap x.val) iU b
  let e : Sym2 (↑U : Set V) := s(iU, kU)
  let S0 := (capLegal HU capU).filter (fun F ↦ e ∉ F)
  let S1 := (capLegal HU capU).filter (fun F ↦ e ∈ F)
  have hlhs : wCountUnclamped HU iU (fun x ↦ cap x.val) b = S0.card + S1.card := by
    unfold wCountUnclamped
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    change (capLegal HU capU).card = S0.card + S1.card
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := capLegal HU capU) (p := fun F ↦ e ∈ F)
    dsimp only [S0, S1]
    omega
  have hdisj_AB : ∀ FA ⊆ HA.edgeFinset, ∀ FB ⊆ HB.edgeFinset,
      Disjoint (FA.map embA.sym2Map) (FB.map embB.sym2Map) := by
    intro FA _ FB _
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨yA, _, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨yB, _, heq⟩
    induction yA using Sym2.ind with
    | _ a₁ a₂ =>
      induction yB using Sym2.ind with
      | _ b₁ b₂ =>
        change s(embB b₁, embB b₂) = s(embA a₁, embA a₂) at heq
        have hmem : embA a₁ ∈ s(embB b₁, embB b₂) := by rw [heq]; exact Sym2.mem_mk_left _ _
        rw [Sym2.mem_iff] at hmem
        rcases hmem with h | h
        · have hv : a₁.val = b₁.val := congrArg Subtype.val h
          exact Finset.disjoint_left.mp hdisj a₁.prop (hv ▸ b₁.prop)
        · have hv : a₁.val = b₂.val := congrArg Subtype.val h
          exact Finset.disjoint_left.mp hdisj a₁.prop (hv ▸ b₂.prop)
  have he_notA : ∀ FA ⊆ HA.edgeFinset, e ∉ FA.map embA.sym2Map := by
    intro FA _ hmem
    rcases Finset.mem_map.mp hmem with ⟨y, _, heq⟩
    induction y using Sym2.ind with
    | _ a₁ a₂ =>
      change s(embA a₁, embA a₂) = s(iU, kU) at heq
      have hk_in : kU ∈ s(embA a₁, embA a₂) := by rw [heq]; exact Sym2.mem_mk_right _ _
      rw [Sym2.mem_iff] at hk_in
      rcases hk_in with h | h
      · have hv : k = a₁.val := congrArg Subtype.val h
        exact Finset.disjoint_left.mp hdisj (hv ▸ a₁.prop) hkB
      · have hv : k = a₂.val := congrArg Subtype.val h
        exact Finset.disjoint_left.mp hdisj (hv ▸ a₂.prop) hkB
  have he_notB : ∀ FB ⊆ HB.edgeFinset, e ∉ FB.map embB.sym2Map := by
    intro FB _ hmem
    rcases Finset.mem_map.mp hmem with ⟨y, _, heq⟩
    induction y using Sym2.ind with
    | _ b₁ b₂ =>
      change s(embB b₁, embB b₂) = s(iU, kU) at heq
      have hi_in : iU ∈ s(embB b₁, embB b₂) := by rw [heq]; exact Sym2.mem_mk_left _ _
      rw [Sym2.mem_iff] at hi_in
      rcases hi_in with h | h
      · have hv : i = b₁.val := congrArg Subtype.val h
        exact Finset.disjoint_left.mp hdisj hiA (hv ▸ b₁.prop)
      · have hv : i = b₂.val := congrArg Subtype.val h
        exact Finset.disjoint_left.mp hdisj hiA (hv ▸ b₂.prop)
  have hedge_split : ∀ x ∈ HU.edgeFinset, x ≠ e →
      (∃ y ∈ HA.edgeFinset, embA.sym2Map y = x) ∨ (∃ y ∈ HB.edgeFinset, embB.sym2Map y = x) := by
    intro x hx hxe
    rw [SimpleGraph.mem_edgeFinset] at hx
    induction x using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u.val v.val := hx
      rcases Finset.mem_union.mp u.prop with huA | huB <;>
        rcases Finset.mem_union.mp v.prop with hvA | hvB
      · left
        refine ⟨s(⟨u.val, huA⟩, ⟨v.val, hvA⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]; exact huv
      · exfalso
        obtain ⟨hui, hvk⟩ := hbridge u.val huA v.val hvB huv
        apply hxe
        have hu_eq : u = iU := Subtype.ext hui
        have hv_eq : v = kU := Subtype.ext hvk
        rw [hu_eq, hv_eq]
      · exfalso
        obtain ⟨hvi, huk⟩ := hbridge v.val hvA u.val huB huv.symm
        apply hxe
        have hu_eq : u = kU := Subtype.ext huk
        have hv_eq : v = iU := Subtype.ext hvi
        rw [hu_eq, hv_eq, Sym2.eq_swap]
      · right
        refine ⟨s(⟨u.val, huB⟩, ⟨v.val, hvB⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]; exact huv
  have hdeg_zero_B : ∀ FA : Finset (Sym2 (↑A : Set V)), ∀ u : (↑B : Set V),
      edgeDeg (FA.map embA.sym2Map) (embB u) = 0 := by
    intro FA u
    rw [edgeDeg_eq_zero_iff]
    intro x hx hmem
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    induction y using Sym2.ind with
    | _ a₁ a₂ =>
      change embB u ∈ s(embA a₁, embA a₂) at hmem
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact Finset.disjoint_left.mp hdisj ((congrArg Subtype.val h) ▸ a₁.prop) u.prop
      · exact Finset.disjoint_left.mp hdisj ((congrArg Subtype.val h) ▸ a₂.prop) u.prop
  have hdeg_zero_A : ∀ FB : Finset (Sym2 (↑B : Set V)), ∀ u : (↑A : Set V),
      edgeDeg (FB.map embB.sym2Map) (embA u) = 0 := by
    intro FB u
    rw [edgeDeg_eq_zero_iff]
    intro x hx hmem
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    induction y using Sym2.ind with
    | _ b₁ b₂ =>
      change embA u ∈ s(embB b₁, embB b₂) at hmem
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact Finset.disjoint_left.mp hdisj u.prop ((congrArg Subtype.val h) ▸ b₁.prop)
      · exact Finset.disjoint_left.mp hdisj u.prop ((congrArg Subtype.val h) ▸ b₂.prop)
  have hsubA_HU : ∀ FA ⊆ HA.edgeFinset, FA.map embA.sym2Map ⊆ HU.edgeFinset := by
    intro FA hFA x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy' := SimpleGraph.mem_edgeFinset.mp (hFA hy)
    rw [SimpleGraph.mem_edgeFinset]
    induction y using Sym2.ind with
    | _ a₁ a₂ => exact hy'
  have hsubB_HU : ∀ FB ⊆ HB.edgeFinset, FB.map embB.sym2Map ⊆ HU.edgeFinset := by
    intro FB hFB x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy' := SimpleGraph.mem_edgeFinset.mp (hFB hy)
    rw [SimpleGraph.mem_edgeFinset]
    induction y using Sym2.ind with
    | _ b₁ b₂ => exact hy'
  have hS0 : S0.card =
      wCountUnclamped HA iA (fun x ↦ cap x.val) b *
      wCountUnclamped HB kB (fun x ↦ cap x.val) (cap k) := by
    unfold wCountUnclamped
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    rw [← Finset.card_product]
    symm
    let capA := Function.update (fun x : (↑A : Set V) ↦ cap x.val) iA b
    let capB := Function.update (fun x : (↑B : Set V) ↦ cap x.val) kB (cap k)
    refine Finset.card_bij (fun p _ ↦ p.1.map embA.sym2Map ∪ p.2.map embB.sym2Map) ?_ ?_ ?_
    · rintro ⟨FA, FB⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hFA, hFB⟩
      rw [mem_capLegal_iff] at hFA hFB
      rw [Finset.mem_filter, mem_capLegal_iff]
      refine ⟨⟨Finset.union_subset (hsubA_HU FA hFA.1) (hsubB_HU FB hFB.1), fun u ↦ ?_⟩, ?_⟩
      · rw [edgeDeg_union_of_disjoint (hdisj_AB FA hFA.1 FB hFB.1)]
        rcases Finset.mem_union.mp u.prop with huA | huB
        · have hu_eq : u = embA ⟨u.val, huA⟩ := Subtype.ext rfl
          rw [hu_eq, edgeDeg_map embA FA ⟨u.val, huA⟩, hdeg_zero_A FB ⟨u.val, huA⟩, add_zero]
          have hle := hFA.2 ⟨u.val, huA⟩
          dsimp only [capU]
          by_cases hui : u.val = i
          · have h1 : (⟨u.val, huA⟩ : (↑A : Set V)) = iA := Subtype.ext hui
            have h2 : embA ⟨u.val, huA⟩ = iU := Subtype.ext hui
            rw [h1, Function.update_self] at hle
            rw [h2, h1, Function.update_self]
            exact hle
          · have h1 : (⟨u.val, huA⟩ : (↑A : Set V)) ≠ iA := fun h ↦ hui (congrArg Subtype.val h)
            have h2 : embA ⟨u.val, huA⟩ ≠ iU := fun h ↦ hui (congrArg Subtype.val h)
            rw [Function.update_of_ne h1] at hle
            rw [Function.update_of_ne h2]
            exact hle
        · have hu_eq : u = embB ⟨u.val, huB⟩ := Subtype.ext rfl
          rw [hu_eq, hdeg_zero_B FA ⟨u.val, huB⟩, edgeDeg_map embB FB ⟨u.val, huB⟩, zero_add]
          have hle := hFB.2 ⟨u.val, huB⟩
          have hui : embB ⟨u.val, huB⟩ ≠ iU := fun h ↦ by
            have hv : u.val = i := congrArg (Subtype.val : (↑U : Set V) → V) h
            exact Finset.disjoint_left.mp hdisj hiA (hv ▸ huB)
          dsimp only [capU]
          rw [Function.update_of_ne hui]
          have hcapB : capB ⟨u.val, huB⟩ = cap u.val := by
            dsimp only [capB]
            by_cases huk : u.val = k
            · have h1 : (⟨u.val, huB⟩ : (↑B : Set V)) = kB := Subtype.ext huk
              rw [h1, Function.update_self, huk]
            · have h1 : (⟨u.val, huB⟩ : (↑B : Set V)) ≠ kB := fun h ↦ huk (congrArg Subtype.val h)
              rw [Function.update_of_ne h1]
          change edgeDeg FB ⟨u.val, huB⟩ ≤ capB ⟨u.val, huB⟩ at hle
          rw [hcapB] at hle
          exact hle
      · intro he_mem
        rcases Finset.mem_union.mp he_mem with h1 | h2
        · exact he_notA FA hFA.1 h1
        · exact he_notB FB hFB.1 h2
    · rintro ⟨FA, FB⟩ hp ⟨FA', FB'⟩ hp' heq
      rcases Finset.mem_product.mp hp with ⟨hFA, hFB⟩
      rcases Finset.mem_product.mp hp' with ⟨hFA', hFB'⟩
      rw [mem_capLegal_iff] at hFA hFB hFA' hFB'
      have heqA : FA.map embA.sym2Map = FA'.map embA.sym2Map := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left _ hx) with h | h
          · exact h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_AB FA hFA.1 FB' hFB'.1) hx h)
        · intro hx
          rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_left _ hx) with h | h
          · exact h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_AB FA' hFA'.1 FB hFB.1) hx h)
      have heqB : FB.map embB.sym2Map = FB'.map embB.sym2Map := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_right _ hx) with h | h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_AB FA' hFA'.1 FB hFB.1) h hx)
          · exact h
        · intro hx
          rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_right _ hx) with h | h
          · exact False.elim (Finset.disjoint_left.mp (hdisj_AB FA hFA.1 FB' hFB'.1) h hx)
          · exact h
      exact Prod.ext (Finset.map_injective _ heqA) (Finset.map_injective _ heqB)
    · intro F hF
      rw [Finset.mem_filter, mem_capLegal_iff] at hF
      let FA := HA.edgeFinset.filter (fun y ↦ embA.sym2Map y ∈ F)
      let FB := HB.edgeFinset.filter (fun y ↦ embB.sym2Map y ∈ F)
      have hFA_sub : FA.map embA.sym2Map ⊆ F := fun z hz ↦ by
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
      have hFB_sub : FB.map embB.sym2Map ⊆ F := fun z hz ↦ by
        rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
      have hFA_mem : FA ∈ capLegal HA capA := by
        rw [mem_capLegal_iff]
        refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
        rw [← edgeDeg_map embA FA x]
        have hle := (edgeDeg_mono hFA_sub (embA x)).trans (hF.1.2 (embA x))
        dsimp only [capU] at hle
        dsimp only [capA]
        by_cases hxi : x = iA
        · subst hxi
          have h2 : embA iA = iU := Subtype.ext rfl
          rw [h2, Function.update_self] at hle
          rw [Function.update_self]
          exact hle
        · have h2 : embA x ≠ iU := fun h ↦
            hxi (Subtype.ext (congrArg (Subtype.val : (↑U : Set V) → V) h))
          rw [Function.update_of_ne h2] at hle
          rw [Function.update_of_ne hxi]
          exact hle
      have hFB_mem : FB ∈ capLegal HB capB := by
        rw [mem_capLegal_iff]
        refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
        rw [← edgeDeg_map embB FB x]
        have hle := (edgeDeg_mono hFB_sub (embB x)).trans (hF.1.2 (embB x))
        have hxi : embB x ≠ iU := fun h ↦ by
          have hv : x.val = i := congrArg (Subtype.val : (↑U : Set V) → V) h
          exact Finset.disjoint_left.mp hdisj hiA (hv ▸ x.prop)
        dsimp only [capU] at hle
        rw [Function.update_of_ne hxi] at hle
        have hcapB : capB x = cap x.val := by
          dsimp only [capB]
          by_cases hxk : x = kB
          · subst hxk; rw [Function.update_self]
          · rw [Function.update_of_ne hxk]
        rw [hcapB]; exact hle
      refine ⟨(FA, FB), Finset.mem_product.mpr ⟨hFA_mem, hFB_mem⟩, ?_⟩
      ext z
      simp only [Finset.mem_union, Finset.mem_map, FA, FB, Finset.mem_filter]
      constructor
      · rintro (⟨y, ⟨_, hy⟩, rfl⟩ | ⟨y, ⟨_, hy⟩, rfl⟩) <;> exact hy
      · intro hz
        have hze : z ≠ e := fun h ↦ hF.2 (h ▸ hz)
        rcases hedge_split z (hF.1.1 hz) hze with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Or.inl ⟨y, ⟨hy, hz⟩, rfl⟩
        · exact Or.inr ⟨y, ⟨hy, hz⟩, rfl⟩
  have hS1 : S1.card =
      wCountUnclamped HA iA (fun x ↦ cap x.val) ((b : ℤ) - 1) *
      wCountUnclamped HB kB (fun x ↦ cap x.val) ((cap k : ℤ) - 1) := by
    by_cases hpos : 1 ≤ b ∧ 1 ≤ cap k
    · rcases hpos with ⟨hb1, hk1⟩
      have hb0 : 0 ≤ (b : ℤ) - 1 := by omega
      have hk0 : 0 ≤ (cap k : ℤ) - 1 := by omega
      have hb_toNat : ((b : ℤ) - 1).toNat = b - 1 := by omega
      have hk_toNat : ((cap k : ℤ) - 1).toNat = cap k - 1 := by omega
      unfold wCountUnclamped
      simp only [hb0, hk0, ↓reduceIte, hb_toNat, hk_toNat]
      rw [← Finset.card_product]
      symm
      let capA := Function.update (fun x : (↑A : Set V) ↦ cap x.val) iA (b - 1)
      let capB := Function.update (fun x : (↑B : Set V) ↦ cap x.val) kB (cap k - 1)
      refine Finset.card_bij
        (fun p _ ↦ insert e (p.1.map embA.sym2Map ∪ p.2.map embB.sym2Map)) ?_ ?_ ?_
      · rintro ⟨FA, FB⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hFA, hFB⟩
        rw [mem_capLegal_iff] at hFA hFB
        have he_not : e ∉ FA.map embA.sym2Map ∪ FB.map embB.sym2Map := by
          intro hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact he_notA FA hFA.1 h1
          · exact he_notB FB hFB.1 h2
        rw [Finset.mem_filter, mem_capLegal_iff]
        refine ⟨⟨Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hik)
            (Finset.union_subset (hsubA_HU FA hFA.1) (hsubB_HU FB hFB.1)), fun u ↦ ?_⟩,
          Finset.mem_insert_self _ _⟩
        rw [edgeDeg_insert_of_notMem he_not,
          edgeDeg_union_of_disjoint (hdisj_AB FA hFA.1 FB hFB.1)]
        rcases Finset.mem_union.mp u.prop with huA | huB
        · have hu_eq : u = embA ⟨u.val, huA⟩ := Subtype.ext rfl
          rw [hu_eq, edgeDeg_map embA FA ⟨u.val, huA⟩, hdeg_zero_A FB ⟨u.val, huA⟩, add_zero]
          have hle := hFA.2 ⟨u.val, huA⟩
          dsimp only [capU]
          by_cases hui : u.val = i
          · have h1 : (⟨u.val, huA⟩ : (↑A : Set V)) = iA := Subtype.ext hui
            have h2 : embA ⟨u.val, huA⟩ = iU := Subtype.ext hui
            dsimp only at hle
            rw [h1, Function.update_self] at hle
            rw [h2, h1, Function.update_self]
            have hmem : iU ∈ e := Sym2.mem_mk_left iU kU
            simp only [hmem, ↓reduceIte]; omega
          · have h1 : (⟨u.val, huA⟩ : (↑A : Set V)) ≠ iA := fun h ↦ hui (congrArg Subtype.val h)
            have h2 : embA ⟨u.val, huA⟩ ≠ iU := fun h ↦ hui (congrArg Subtype.val h)
            have hnot_e : embA ⟨u.val, huA⟩ ∉ e := by
              intro hm; rcases Sym2.mem_iff.mp hm with h | h
              · exact h2 h
              · exact Finset.disjoint_left.mp hdisj huA ((congrArg Subtype.val h) ▸ hkB)
            rw [Function.update_of_ne h1] at hle
            rw [Function.update_of_ne h2]
            simp only [hnot_e, ↓reduceIte, add_zero]; exact hle
        · have hu_eq : u = embB ⟨u.val, huB⟩ := Subtype.ext rfl
          rw [hu_eq, hdeg_zero_B FA ⟨u.val, huB⟩, edgeDeg_map embB FB ⟨u.val, huB⟩, zero_add]
          have hle := hFB.2 ⟨u.val, huB⟩
          have hui : embB ⟨u.val, huB⟩ ≠ iU := fun h ↦ by
            have hv : u.val = i := congrArg (Subtype.val : (↑U : Set V) → V) h
            exact Finset.disjoint_left.mp hdisj hiA (hv ▸ huB)
          dsimp only [capU]
          rw [Function.update_of_ne hui]
          by_cases huk : u.val = k
          · have h1 : (⟨u.val, huB⟩ : (↑B : Set V)) = kB := Subtype.ext huk
            have h2 : embB ⟨u.val, huB⟩ = kU := Subtype.ext huk
            dsimp only at hle
            rw [h1, Function.update_self] at hle
            rw [h2, h1]
            have hmem : kU ∈ e := Sym2.mem_mk_right iU kU
            simp only [hmem, ↓reduceIte]; change edgeDeg FB kB + 1 ≤ cap k; omega
          · have h1 : (⟨u.val, huB⟩ : (↑B : Set V)) ≠ kB := fun h ↦ huk (congrArg Subtype.val h)
            have h2 : embB ⟨u.val, huB⟩ ≠ kU := fun h ↦ huk (congrArg Subtype.val h)
            have hnot_e : embB ⟨u.val, huB⟩ ∉ e := by
              intro hm; rcases Sym2.mem_iff.mp hm with h | h
              · exact hui h
              · exact h2 h
            rw [Function.update_of_ne h1] at hle
            simp only [hnot_e, ↓reduceIte, add_zero]; exact hle
      · rintro ⟨FA, FB⟩ hp ⟨FA', FB'⟩ hp' heq
        rcases Finset.mem_product.mp hp with ⟨hFA, hFB⟩
        rcases Finset.mem_product.mp hp' with ⟨hFA', hFB'⟩
        rw [mem_capLegal_iff] at hFA hFB hFA' hFB'
        have he_not : e ∉ FA.map embA.sym2Map ∪ FB.map embB.sym2Map := by
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact he_notA FA hFA.1 h1
          · exact he_notB FB hFB.1 h2
        have he_not' : e ∉ FA'.map embA.sym2Map ∪ FB'.map embB.sym2Map := by
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact he_notA FA' hFA'.1 h1
          · exact he_notB FB' hFB'.1 h2
        have hun : FA.map embA.sym2Map ∪ FB.map embB.sym2Map =
            FA'.map embA.sym2Map ∪ FB'.map embB.sym2Map := by
          have := congrArg (fun S ↦ S.erase e) heq
          simpa [Finset.erase_insert he_not, Finset.erase_insert he_not'] using this
        have heqA : FA.map embA.sym2Map = FA'.map embA.sym2Map := by
          ext x; constructor
          · intro hx
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_left _ hx) with h | h
            · exact h
            · exact False.elim (Finset.disjoint_left.mp (hdisj_AB FA hFA.1 FB' hFB'.1) hx h)
          · intro hx
            rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_left _ hx) with h | h
            · exact h
            · exact False.elim (Finset.disjoint_left.mp (hdisj_AB FA' hFA'.1 FB hFB.1) hx h)
        have heqB : FB.map embB.sym2Map = FB'.map embB.sym2Map := by
          ext x; constructor
          · intro hx
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_right _ hx) with h | h
            · exact False.elim (Finset.disjoint_left.mp (hdisj_AB FA' hFA'.1 FB hFB.1) h hx)
            · exact h
          · intro hx
            rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_right _ hx) with h | h
            · exact False.elim (Finset.disjoint_left.mp (hdisj_AB FA hFA.1 FB' hFB'.1) h hx)
            · exact h
        exact Prod.ext (Finset.map_injective _ heqA) (Finset.map_injective _ heqB)
      · intro F hF
        rw [Finset.mem_filter, mem_capLegal_iff] at hF
        let F' := F.erase e
        let FA := HA.edgeFinset.filter (fun y ↦ embA.sym2Map y ∈ F')
        let FB := HB.edgeFinset.filter (fun y ↦ embB.sym2Map y ∈ F')
        have hFA_sub : FA.map embA.sym2Map ⊆ F' := fun z hz ↦ by
          rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
        have hFB_sub : FB.map embB.sym2Map ⊆ F' := fun z hz ↦ by
          rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
        have hFA_mem : FA ∈ capLegal HA capA := by
          rw [mem_capLegal_iff]
          refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
          rw [← edgeDeg_map embA FA x]
          dsimp only [capA]
          by_cases hxi : x = iA
          · subst hxi
            have h2 : embA iA = iU := Subtype.ext rfl
            rw [h2, Function.update_self]
            have hle1 : edgeDeg (FA.map embA.sym2Map) iU ≤ edgeDeg (F.erase e) iU :=
              edgeDeg_mono hFA_sub iU
            have her := edgeDeg_erase_add_one hF.2 (Sym2.mem_mk_left iU kU)
            have hbd := hF.1.2 iU
            dsimp only [capU] at hbd
            rw [Function.update_self] at hbd
            omega
          · have h2 : embA x ≠ iU := fun h ↦
              hxi (Subtype.ext (congrArg (Subtype.val : (↑U : Set V) → V) h))
            have hle := (edgeDeg_mono (hFA_sub.trans (Finset.erase_subset _ _)) (embA x)).trans
              (hF.1.2 (embA x))
            dsimp only [capU] at hle
            rw [Function.update_of_ne h2] at hle
            rw [Function.update_of_ne hxi]
            exact hle
        have hFB_mem : FB ∈ capLegal HB capB := by
          rw [mem_capLegal_iff]
          refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
          rw [← edgeDeg_map embB FB x]
          have hxi : embB x ≠ iU := fun h ↦ by
            have hv : x.val = i := congrArg (Subtype.val : (↑U : Set V) → V) h
            exact Finset.disjoint_left.mp hdisj hiA (hv ▸ x.prop)
          dsimp only [capB]
          by_cases hxk : x = kB
          · subst hxk
            have h2 : embB kB = kU := Subtype.ext rfl
            rw [h2, Function.update_self]
            have hle1 : edgeDeg (FB.map embB.sym2Map) kU ≤ edgeDeg (F.erase e) kU :=
              edgeDeg_mono hFB_sub kU
            have her := edgeDeg_erase_add_one hF.2 (Sym2.mem_mk_right iU kU)
            have hbd := hF.1.2 kU
            dsimp only [capU] at hbd
            rw [Function.update_of_ne (h2 ▸ hxi)] at hbd
            change edgeDeg (FB.map embB.sym2Map) kU ≤ cap k - 1
            have hbd' : edgeDeg F kU ≤ cap k := hbd
            omega
          · have hle := (edgeDeg_mono (hFB_sub.trans (Finset.erase_subset _ _)) (embB x)).trans
              (hF.1.2 (embB x))
            dsimp only [capU] at hle
            rw [Function.update_of_ne hxi] at hle
            rw [Function.update_of_ne hxk]
            exact hle
        refine ⟨(FA, FB), Finset.mem_product.mpr ⟨hFA_mem, hFB_mem⟩, ?_⟩
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, FA, FB, Finset.mem_filter,
          F', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨y, ⟨_, _, hy⟩, rfl⟩ | ⟨y, ⟨_, _, hy⟩, rfl⟩)
          · exact hF.2
          · exact hy
          · exact hy
        · intro hz
          by_cases hze : z = e
          · exact Or.inl hze
          · right
            rcases hedge_split z (hF.1.1 hz) hze with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · exact Or.inl ⟨y, ⟨hy, hze, hz⟩, rfl⟩
            · exact Or.inr ⟨y, ⟨hy, hze, hz⟩, rfl⟩
    · have hS1_empty : S1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro F hF
        rw [Finset.mem_filter, mem_capLegal_iff] at hF
        rcases not_and_or.mp hpos with hb0 | hk0
        · have hb_eq : b = 0 := by omega
          have h1 := one_le_edgeDeg_of_mem hF.2 (Sym2.mem_mk_left iU kU)
          have hbd := hF.1.2 iU
          dsimp only [capU] at hbd
          rw [Function.update_self] at hbd
          omega
        · have hk_eq : cap k = 0 := by omega
          have h1 := one_le_edgeDeg_of_mem hF.2 (Sym2.mem_mk_right iU kU)
          have hbd := hF.1.2 kU
          have hne : kU ≠ iU := fun h ↦ by
            have hv : k = i := congrArg (Subtype.val : (↑U : Set V) → V) h
            exact Finset.disjoint_left.mp hdisj hiA (hv ▸ hkB)
          dsimp only [capU] at hbd
          rw [Function.update_of_ne hne] at hbd
          change edgeDeg F kU ≤ cap k at hbd
          omega
      rw [hS1_empty, Finset.card_empty]
      rcases not_and_or.mp hpos with hb0 | hk0
      · have hb_eq : b = 0 := by omega
        simp [hb_eq, wCountUnclamped_neg_one]
      · have hk_eq : cap k = 0 := by omega
        simp [hk_eq, wCountUnclamped_neg_one]
  rw [hlhs, hS0, hS1]

/-- First-child case of **Lemma `lem:countFix`** (`main.tex:563-565`) for `wCountUnclamped`:
when `A = {i}` is a single vertex joined by edge `s(i, k)` to `B`,
$w'(T_k, b) = w'(S_k, b_k) + w'(S_k, b_k - 1) \cdot \delta_{b, 0}$ for all $b \ge 0$. -/
theorem lem_countFix_first_unclamped {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (cap : V → ℕ)
    {B : Finset V} {i k : V}
    (hiB : i ∉ B) (hkB : k ∈ B) (hik : H.Adj i k)
    (hbridge : ∀ b ∈ B, H.Adj i b → b = k) (b : ℕ) :
    wCountUnclamped (H.induce (↑(insert i B) : Set V)) ⟨i, Finset.mem_insert_self i B⟩
      (fun x ↦ cap x.val) b =
    wCountUnclamped (H.induce (↑B : Set V)) ⟨k, hkB⟩ (fun x ↦ cap x.val) (cap k) +
      (if b = 0 then 0 else 1) *
        wCountUnclamped (H.induce (↑B : Set V)) ⟨k, hkB⟩ (fun x ↦ cap x.val) ((cap k : ℤ) - 1) := by
  have hdisj : Disjoint ({i} : Finset V) B := Finset.disjoint_singleton_left.mpr hiB
  have hbr : ∀ a ∈ ({i} : Finset V), ∀ b' ∈ B, H.Adj a b' → a = i ∧ b' = k := by
    intro a ha b' hb' hadj
    rw [Finset.mem_singleton] at ha
    subst ha
    exact ⟨rfl, hbridge b' hb' hadj⟩
  have hrec := wCountUnclamped_join_edge cap hdisj
    (Finset.mem_singleton_self i) hkB hik hbr (b := b)
  have hunion : ({i} : Finset V) ∪ B = insert i B := Finset.singleton_union i B
  have hsub_sing : Subsingleton (↑({i} : Finset V) : Set V) := ⟨fun x y ↦ Subtype.ext (by
    have hx := Finset.mem_singleton.mp x.prop
    have hy := Finset.mem_singleton.mp y.prop
    exact hx.trans hy.symm)⟩
  have hsing_ge : wCountUnclamped (H.induce (↑({i} : Finset V) : Set V))
      ⟨i, Finset.mem_singleton_self i⟩ (fun x ↦ cap x.val) b = 1 :=
    wCountUnclamped_subsingleton _ _ _ (Nat.cast_nonneg b)
  have hsing_prev : wCountUnclamped (H.induce (↑({i} : Finset V) : Set V))
      ⟨i, Finset.mem_singleton_self i⟩ (fun x ↦ cap x.val) ((b : ℤ) - 1) =
      if b = 0 then 0 else 1 := by
    by_cases hb0 : b = 0
    · subst hb0; simp [wCountUnclamped_neg_one]
    · simp only [hb0, ↓reduceIte]
      exact wCountUnclamped_subsingleton _ _ _ (by omega)
  rw [hsing_ge, hsing_prev, one_mul] at hrec
  rw [← wCountUnclamped_induce_congr cap hunion
    (Finset.mem_union_left _ (Finset.mem_singleton_self i)) (Finset.mem_insert_self i B) b]
  exact hrec

/-- **Lemma `lem:countFix`** (`main.tex:561-569`, repaired for literal `wCount` under $b \le b_i$):
for the paper's literal clamped definition $w(S, b)$, the sibling recurrence holds whenever
$b \le b_i$. -/
theorem lem_countFix_le {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (cap : V → ℕ)
    {A B : Finset V} {i k : V}
    (hdisj : Disjoint A B) (hiA : i ∈ A) (hkB : k ∈ B) (hik : H.Adj i k)
    (hbridge : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b → a = i ∧ b = k)
    {b : ℕ} (hb : b ≤ cap i) :
    wCount (H.induce (↑(A ∪ B) : Set V)) ⟨i, Finset.mem_union_left _ hiA⟩
      (fun x ↦ cap x.val) b =
    wCount (H.induce (↑A : Set V)) ⟨i, hiA⟩ (fun x ↦ cap x.val) b *
      wCount (H.induce (↑B : Set V)) ⟨k, hkB⟩ (fun x ↦ cap x.val) (cap k) +
    wCount (H.induce (↑A : Set V)) ⟨i, hiA⟩ (fun x ↦ cap x.val) ((b : ℤ) - 1) *
      wCount (H.induce (↑B : Set V)) ⟨k, hkB⟩ (fun x ↦ cap x.val) ((cap k : ℤ) - 1) := by
  have h1 : (b : ℤ) ≤ (cap i : ℤ) := by omega
  have h2 : (b : ℤ) - 1 ≤ (cap i : ℤ) := by omega
  have h3 : (cap k : ℤ) ≤ (cap k : ℤ) := le_rfl
  have h4 : (cap k : ℤ) - 1 ≤ (cap k : ℤ) := by omega
  rw [wCount_eq_wCountUnclamped_of_le (H.induce (↑(A ∪ B) : Set V))
      ⟨i, Finset.mem_union_left _ hiA⟩ (fun x ↦ cap x.val) h1,
    wCount_eq_wCountUnclamped_of_le (H.induce (↑A : Set V)) ⟨i, hiA⟩ (fun x ↦ cap x.val) h1,
    wCount_eq_wCountUnclamped_of_le (H.induce (↑B : Set V)) ⟨k, hkB⟩ (fun x ↦ cap x.val) h3,
    wCount_eq_wCountUnclamped_of_le (H.induce (↑A : Set V)) ⟨i, hiA⟩ (fun x ↦ cap x.val) h2,
    wCount_eq_wCountUnclamped_of_le (H.induce (↑B : Set V)) ⟨k, hkB⟩ (fun x ↦ cap x.val) h4]
  exact wCountUnclamped_join_edge cap hdisj hiA hkB hik hbridge

/-- Counterexample for the literal statement of **Lemma `lem:countFix`** (`main.tex:561-569`)
when $b > b_i$: on $T_R = P_3$ with vertices `{0, 1, 2}` (inner node `i = 1` with $b_1 = 1$,
children `j = 0` and `k = 2` with $b_0 = b_2 = 1$, arising from the 6-vertex tree with center `1`,
one attached leaf, and two length-2 arms) at $b = 2 > b_1$:
$w(T_k, 2) = 3$ whereas $w(T_j, 2) w(S_k, 1) + w(T_j, 1) w(S_k, 0) = 2 \cdot 1 + 2 \cdot 1 = 4$. -/
theorem lem_countFix_counterexample :
    let H := pathGraph 3
    let cap : Fin 3 → ℕ := fun _ ↦ 1
    let A : Finset (Fin 3) := {0, 1}
    let B : Finset (Fin 3) := {2}
    let i : Fin 3 := 1
    let k : Fin 3 := 2
    let hiA : i ∈ A := by decide
    let hkB : k ∈ B := by decide
    wCount (H.induce (↑(A ∪ B) : Set (Fin 3))) ⟨i, Finset.mem_union_left _ hiA⟩
      (fun x ↦ cap x.val) 2 = 3 ∧
    wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 2 *
      wCount (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩ (fun x ↦ cap x.val) 1 +
    wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 1 *
      wCount (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩ (fun x ↦ cap x.val) 0 = 4 ∧
    wCount (H.induce (↑(A ∪ B) : Set (Fin 3))) ⟨i, Finset.mem_union_left _ hiA⟩
      (fun x ↦ cap x.val) 2 ≠
    wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 2 *
      wCount (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩ (fun x ↦ cap x.val) 1 +
    wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 1 *
      wCount (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩ (fun x ↦ cap x.val) 0 := by
  dsimp only
  let H := pathGraph 3
  let cap : Fin 3 → ℕ := fun _ ↦ 1
  let A : Finset (Fin 3) := {0, 1}
  let B : Finset (Fin 3) := {2}
  let i : Fin 3 := 1
  let k : Fin 3 := 2
  have hiA : i ∈ A := by decide
  have hkB : k ∈ B := by decide
  have hdisj : Disjoint A B := by decide
  have hik : H.Adj i k := by rw [SimpleGraph.pathGraph_adj]; left; rfl
  have hbr : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b → a = i ∧ b = k := by
    intro a ha b hb hadj
    fin_cases a <;> fin_cases b <;> simp_all [A, B, H, i, k, SimpleGraph.pathGraph_adj]
  have hB_sub : Subsingleton (↑B : Set (Fin 3)) := ⟨fun x y ↦ Subtype.ext (by
    have hx := Finset.mem_singleton.mp x.prop
    have hy := Finset.mem_singleton.mp y.prop
    exact hx.trans hy.symm)⟩
  have hwB1 : wCount (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩ (fun x ↦ cap x.val) 1 = 1 := by
    rw [wCount_eq_wCountUnclamped_of_le (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩
      (fun x ↦ cap x.val) (show (1 : ℤ) ≤ cap k by simp [cap])]
    exact wCountUnclamped_subsingleton _ _ _ (by omega)
  have hwB0 : wCount (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩ (fun x ↦ cap x.val) 0 = 1 := by
    rw [wCount_eq_wCountUnclamped_of_le (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩
      (fun x ↦ cap x.val) (show (0 : ℤ) ≤ cap k by simp [cap])]
    exact wCountUnclamped_subsingleton _ _ _ (by omega)
  have hA_ins : A = insert 1 ({0} : Finset (Fin 3)) := by decide
  have h0_sub : Subsingleton (↑({0} : Finset (Fin 3)) : Set (Fin 3)) := ⟨fun x y ↦ Subtype.ext (by
    have hx := Finset.mem_singleton.mp x.prop
    have hy := Finset.mem_singleton.mp y.prop
    exact hx.trans hy.symm)⟩
  have hA10 : H.Adj (1 : Fin 3) (0 : Fin 3) := by rw [SimpleGraph.pathGraph_adj]; right; rfl
  have hA_rec : ∀ m : ℕ, wCountUnclamped (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩
      (fun x ↦ cap x.val) m = 1 + (if m = 0 then 0 else 1) := by
    intro m
    have h1 := lem_countFix_first_unclamped (H := H) cap (B := {0}) (i := 1) (k := 0)
      (by decide) (by decide) hA10 (fun b hb _ ↦ Finset.mem_singleton.mp hb) m
    have h10 : wCountUnclamped (H.induce (↑({0} : Finset (Fin 3)) : Set (Fin 3)))
        ⟨0, by decide⟩ (fun x ↦ cap x.val) (cap 0) = 1 :=
      wCountUnclamped_subsingleton _ _ _ (by omega)
    have h00 : wCountUnclamped (H.induce (↑({0} : Finset (Fin 3)) : Set (Fin 3)))
        ⟨0, by decide⟩ (fun x ↦ cap x.val) ((cap 0 : ℤ) - 1) = 1 :=
      wCountUnclamped_subsingleton _ _ _ (by simp [cap])
    rw [h10, h00, mul_one] at h1
    rw [wCountUnclamped_induce_congr cap hA_ins hiA (Finset.mem_insert_self 1 {0}) m]
    exact h1
  have hwA0 : wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 0 = 1 := by
    rw [wCount_eq_wCountUnclamped_of_le (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩
      (fun x ↦ cap x.val) (show (0 : ℤ) ≤ cap i by simp [cap])]
    simpa using hA_rec 0
  have hwA1 : wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 1 = 2 := by
    rw [wCount_eq_wCountUnclamped_of_le (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩
      (fun x ↦ cap x.val) (show (1 : ℤ) ≤ cap i by simp [cap])]
    simpa using hA_rec 1
  have hwA2 : wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 2 = 2 := by
    have hclamp : wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 2 =
        wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 1 := by
      simp [wCount, cap]
    rw [hclamp, hwA1]
  have hwAB2 : wCount (H.induce (↑(A ∪ B) : Set (Fin 3))) ⟨i, Finset.mem_union_left _ hiA⟩
      (fun x ↦ cap x.val) 2 = 3 := by
    have hclamp : wCount (H.induce (↑(A ∪ B) : Set (Fin 3))) ⟨i, Finset.mem_union_left _ hiA⟩
        (fun x ↦ cap x.val) 2 =
        wCount (H.induce (↑(A ∪ B) : Set (Fin 3))) ⟨i, Finset.mem_union_left _ hiA⟩
          (fun x ↦ cap x.val) 1 := by
      simp [wCount, cap]
    rw [hclamp]
    have hstep := lem_countFix_le (H := H) cap hdisj hiA hkB hik hbr (b := 1) (by simp [cap])
    change wCount (H.induce (↑(A ∪ B) : Set (Fin 3))) ⟨i, Finset.mem_union_left _ hiA⟩
      (fun x ↦ cap x.val) (1 : ℕ) = 3
    rw [hstep]
    change wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 1 *
        wCount (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩ (fun x ↦ cap x.val) 1 +
      wCount (H.induce (↑A : Set (Fin 3))) ⟨i, hiA⟩ (fun x ↦ cap x.val) 0 *
        wCount (H.induce (↑B : Set (Fin 3))) ⟨k, hkB⟩ (fun x ↦ cap x.val) 0 = 3
    rw [hwA1, hwB1, hwA0, hwB0]
  refine ⟨hwAB2, ?_, ?_⟩
  · rw [hwA2, hwB1, hwA1, hwB0]
  · rw [hwAB2, hwA2, hwB1, hwA1, hwB0]; decide

end Papers.arxiv_2312_13769
