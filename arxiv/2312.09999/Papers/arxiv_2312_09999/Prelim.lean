module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Preliminaries on Graphs Without Cycles of Length Zero Modulo Four

Graph-theoretic preliminaries for simple graphs avoiding cycles of length divisible by $4$:
`HasCycleDivFour`, walk/cycle assembly helpers, `IsAdjustablePath`, and forbidden parity
configurations (`\label{LeThetaNH}`: $\varTheta^e$, $N^o$, $H_3^e$, $H_4^o$, $H_4^e$), together
with subdivision-model cycle-lifting helpers used for Kuratowski planarity in
`Papers.arxiv_2312_09999.KuratowskiSwitch`.

## Main declarations

* `HasCycleDivFour` (`_def`, `_iff`, `.mono`, `Iso.hasCycleDivFour_iff`, `.of_induce`,
  `hasCycleDivFour_cycleGraph_four`, `not_hasCycleDivFour_completeGraph_fin_three`).
* `isPath_append_of_support_inter`, `ne_of_two_le_length_of_internallyDisjoint`,
  `isCycle_append_reverse_of_internallyDisjoint`, `exists_even_isCycle_of_theta`.
* `IsAdjustablePath` (`_def`, `_iff`, `.ne`, `.left_mem`, `.right_mem`, `.symm`, `.mono`,
  `isAdjustablePath_completeGraph_fin_three`, `not_isAdjustablePath_bot_fin_two`,
  `.exists_even_and_odd_path`, `.exists_path_mod_four_pair`).
* `hasCycleDivFour_of_thetaEven`, `hasCycleDivFour_of_evenOdd_triangle`,
  `hasCycleDivFour_of_oddNecklace`, `hasCycleDivFour_of_h3Even`, `hasCycleDivFour_of_h4SameParity`,
  `hasCycleDivFour_of_h4Odd`, `hasCycleDivFour_of_h4Even`.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 2 (lines 114–120): `HasCycleDivFour`,
  `IsAdjustablePath`, `.exists_even_and_odd_path`, `.exists_path_mod_four_pair`.
* `arXiv:2312.09999v1` (`main.tex`), `\label{LeThetaNH}` (lines 122–136):
  `hasCycleDivFour_of_thetaEven`, `hasCycleDivFour_of_evenOdd_triangle`,
  `hasCycleDivFour_of_oddNecklace`, `hasCycleDivFour_of_h3Even`, `hasCycleDivFour_of_h4SameParity`,
  `hasCycleDivFour_of_h4Odd`, `hasCycleDivFour_of_h4Even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Cycles of Length Divisible by Four -/

section HasCycleDivFour
variable {V W : Type*}

/-- A simple graph $G$ satisfies `HasCycleDivFour` if it contains a simple cycle whose length is
divisible by $4$. -/
def HasCycleDivFour (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 4 ∣ c.length

lemma hasCycleDivFour_def (G : SimpleGraph V) :
    HasCycleDivFour G = ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 4 ∣ c.length := rfl

@[simp, grind =]
lemma hasCycleDivFour_iff (G : SimpleGraph V) :
    HasCycleDivFour G ↔ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 4 ∣ c.length := Iff.rfl

private lemma hasCycleDivFour_of_injective_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (hG : HasCycleDivFour G) : HasCycleDivFour H :=
  let ⟨v, c, hc, hdvd⟩ := hG; ⟨f v, c.map f, hc.map hf, by simpa [Walk.length_map] using hdvd⟩

/-- Monotonicity of `HasCycleDivFour` under spanning supergraphs. -/
theorem HasCycleDivFour.mono {G H : SimpleGraph V} (hle : G ≤ H) (h : HasCycleDivFour G) :
    HasCycleDivFour H := hasCycleDivFour_of_injective_hom (Hom.ofLE hle) Function.injective_id h

/-- Graph isomorphism invariance of `HasCycleDivFour`. -/
theorem Iso.hasCycleDivFour_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasCycleDivFour G ↔ HasCycleDivFour H :=
  ⟨hasCycleDivFour_of_injective_hom e.toHom e.injective,
   hasCycleDivFour_of_injective_hom e.symm.toHom e.symm.injective⟩

/-- If an induced subgraph of $G$ contains a cycle of length divisible by $4$, then so does $G$. -/
theorem HasCycleDivFour.of_induce {G : SimpleGraph V} {s : Set V}
    (h : HasCycleDivFour (G.induce s)) : HasCycleDivFour G :=
  hasCycleDivFour_of_injective_hom (@Embedding.induce V G s).toHom
    (@Embedding.induce V G s).injective h

/-- Positive witness: `cycleGraph 4` contains a cycle of length divisible by $4$. -/
theorem hasCycleDivFour_cycleGraph_four : HasCycleDivFour (cycleGraph 4) :=
  ⟨0, cycleGraph.cycle 1, cycleGraph.isCycle_cycle, by simp⟩

/-- Negative witness: `completeGraph (Fin 3)` contains no cycle of length divisible by $4$. -/
theorem not_hasCycleDivFour_completeGraph_fin_three :
    ¬ HasCycleDivFour (completeGraph (Fin 3)) := by
  rintro ⟨_, c, hc, hdvd⟩
  have h3 := hc.three_le_length; have hlt := hc.isPath_tail.length_lt
  have hlen := c.length_tail_add_one hc.not_nil
  simp only [Fintype.card_fin] at hlt; omega

end HasCycleDivFour

/-! ### 2. Walk and Cycle Assembly Helpers -/

section WalkHelpers
variable {V : Type*} {G : SimpleGraph V}

/-- Concatenating two simple paths $p$ from $x$ to $y$ and $q$ from $y$ to $z$ whose vertex sets
intersect only at $y$ yields a simple path from $x$ to $z$. -/
theorem isPath_append_of_support_inter {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath) (hinter : ∀ w ∈ p.support, w ∈ q.support → w = y) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun w hwp w' hwq heq ↦ ?_⟩
  subst heq; rw [hinter w hwp (List.mem_of_mem_tail hwq)] at hwq
  have hcons : y :: q.support.tail = q.support := by cases q <;> rfl
  exact (List.nodup_cons.mp (hcons ▸ hq.support_nodup)).1 hwq

/-- Two internally vertex-disjoint $(x, y)$-paths are distinct whenever the first is a simple path
of length at least $2$. -/
lemma ne_of_two_le_length_of_internallyDisjoint {x y : V} {p q : G.Walk x y}
    (hp : p.IsPath) (h2 : 2 ≤ p.length)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = x ∨ z = y) : p ≠ q := by
  rintro rfl
  rcases hdisj _ (Walk.getVert_mem_support p 1) (Walk.getVert_mem_support p 1) with h | h
  · have := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (h.trans p.getVert_zero.symm); omega
  · have := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (h.trans p.getVert_length.symm); omega

private lemma three_le_length_add_of_ne {x y : V} (hxy : x ≠ y) {p q : G.Walk x y}
    (hne : p ≠ q) : 3 ≤ p.length + q.length := by
  have hp1 : 1 ≤ p.length := by cases p with | nil => exact absurd rfl hxy | cons _ _ => simp
  have hq1 : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hxy | cons _ _ => simp
  by_contra hlt
  cases p with
  | nil => exact absurd rfl hxy
  | cons _ p' => cases p' with
    | cons _ _ => simp at hlt; omega
    | nil => cases q with
      | nil => exact absurd rfl hxy
      | cons _ q' => cases q' with | cons _ _ => simp at hlt; omega | nil => exact hne rfl

/-- Two distinct internally vertex-disjoint simple $(x, y)$-paths with $x \ne y$ assemble into a
simple cycle `p.append q.reverse` at $x$. -/
theorem isCycle_append_reverse_of_internallyDisjoint {x y : V} (hxy : x ≠ y)
    {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = x ∨ z = y) :
    (p.append q.reverse).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, ?_⟩
  · cases p with
    | nil => exact absurd rfl hxy
    | cons hadj p' =>
      have ⟨hp', hxnot⟩ := (Walk.cons_isPath_iff hadj p').mp hp
      simp only [Walk.cons_append, Walk.tail_cons, Walk.getVert_cons_succ, Walk.isPath_copy]
      refine isPath_append_of_support_inter hp' hq.reverse fun z hzp' hzq ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hzq
      exact (hdisj z (by simp [hzp']) hzq).resolve_left fun h ↦ hxnot (h ▸ hzp')
  · rw [Walk.length_append, Walk.length_reverse]; exact three_le_length_add_of_ne hxy hne

/-- Three pairwise distinct, pairwise internally vertex-disjoint $(x, y)$-paths with $x \ne y$
contain an even simple cycle based at $x$ whose vertices lie in the union of the three paths. -/
theorem exists_even_isCycle_of_theta {x y : V} (hxy : x ≠ y) {p₁ p₂ p₃ : G.Walk x y}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃)
    (hd12 : ∀ z ∈ p₁.support, z ∈ p₂.support → z = x ∨ z = y)
    (hd23 : ∀ z ∈ p₂.support, z ∈ p₃.support → z = x ∨ z = y)
    (hd13 : ∀ z ∈ p₁.support, z ∈ p₃.support → z = x ∨ z = y) :
    ∃ c : G.Walk x x, c.IsCycle ∧ Even c.length ∧
      ∀ z ∈ c.support, z ∈ p₁.support ∨ z ∈ p₂.support ∨ z ∈ p₃.support := by
  have hmk : ∀ (a b : G.Walk x y), a.IsPath → b.IsPath → a ≠ b →
      (∀ z ∈ a.support, z ∈ b.support → z = x ∨ z = y) → Even (a.length + b.length) →
      (∀ z, z ∈ a.support ∨ z ∈ b.support → z ∈ p₁.support ∨ z ∈ p₂.support ∨ z ∈ p₃.support) →
      ∃ c : G.Walk x x, c.IsCycle ∧ Even c.length ∧
        ∀ z ∈ c.support, z ∈ p₁.support ∨ z ∈ p₂.support ∨ z ∈ p₃.support :=
    fun a b ha hb hab hd he hsub ↦
      ⟨a.append b.reverse, isCycle_append_reverse_of_internallyDisjoint hxy ha hb hab hd,
        by simpa [Walk.length_append, Walk.length_reverse] using he,
        fun z hz ↦ hsub z (by simpa [Walk.mem_support_append_iff] using hz)⟩
  have hpar : Even (p₁.length + p₂.length) ∨ Even (p₂.length + p₃.length) ∨
      Even (p₁.length + p₃.length) := by simp only [Nat.even_iff]; omega
  rcases hpar with h | h | h
  · exact hmk p₁ p₂ hp₁ hp₂ h12 hd12 h (fun _ hz ↦ by tauto)
  · exact hmk p₂ p₃ hp₂ hp₃ h23 hd23 h (fun _ hz ↦ by tauto)
  · exact hmk p₁ p₃ hp₁ hp₃ h13 hd13 h (fun _ hz ↦ by tauto)

end WalkHelpers

/-! ### 3. Adjustable Paths -/

section AdjustablePath
variable {V : Type*}

/-- An *adjustable $(x, y)$-path* in $G$ supported in $S \subseteq V$ consists of an odd cycle $c$
at $u$, a vertex $v$ on $c$, a simple path $p_1$ from $x$ to $u$ meeting $c$ only at $u$, and a
simple path $p_2$ from $v$ to $y$ meeting $c$ only at $v$, such that $p_1$ and $p_2$ are vertex
disjoint and all vertices of $c, p_1, p_2$ lie in $S$. -/
def IsAdjustablePath (G : SimpleGraph V) (x y : V) (S : Set V) : Prop :=
  ∃ (u v : V) (c : G.Walk u u) (p₁ : G.Walk x u) (p₂ : G.Walk v y),
    c.IsCycle ∧ Odd c.length ∧ v ∈ c.support ∧ p₁.IsPath ∧ p₂.IsPath ∧
    (∀ z ∈ p₁.support, z ∈ c.support → z = u) ∧ (∀ z ∈ p₂.support, z ∈ c.support → z = v) ∧
    (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
    (∀ z ∈ c.support, z ∈ S) ∧ (∀ z ∈ p₁.support, z ∈ S) ∧ (∀ z ∈ p₂.support, z ∈ S)

lemma isAdjustablePath_def (G : SimpleGraph V) (x y : V) (S : Set V) :
    IsAdjustablePath G x y S = (∃ (u v : V) (c : G.Walk u u) (p₁ : G.Walk x u) (p₂ : G.Walk v y),
      c.IsCycle ∧ Odd c.length ∧ v ∈ c.support ∧ p₁.IsPath ∧ p₂.IsPath ∧
      (∀ z ∈ p₁.support, z ∈ c.support → z = u) ∧ (∀ z ∈ p₂.support, z ∈ c.support → z = v) ∧
      (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
      (∀ z ∈ c.support, z ∈ S) ∧ (∀ z ∈ p₁.support, z ∈ S) ∧ (∀ z ∈ p₂.support, z ∈ S)) := rfl

@[simp, grind =]
lemma isAdjustablePath_iff (G : SimpleGraph V) (x y : V) (S : Set V) :
    IsAdjustablePath G x y S ↔ ∃ (u v : V) (c : G.Walk u u) (p₁ : G.Walk x u) (p₂ : G.Walk v y),
      c.IsCycle ∧ Odd c.length ∧ v ∈ c.support ∧ p₁.IsPath ∧ p₂.IsPath ∧
      (∀ z ∈ p₁.support, z ∈ c.support → z = u) ∧ (∀ z ∈ p₂.support, z ∈ c.support → z = v) ∧
      (∀ z ∈ p₁.support, z ∉ p₂.support) ∧
      (∀ z ∈ c.support, z ∈ S) ∧ (∀ z ∈ p₁.support, z ∈ S) ∧ (∀ z ∈ p₂.support, z ∈ S) := Iff.rfl

/-- The endpoints of an adjustable path are distinct. -/
theorem IsAdjustablePath.ne {G : SimpleGraph V} {x y : V} {S : Set V}
    (h : IsAdjustablePath G x y S) : x ≠ y := by
  rcases h with ⟨_, _, _, p₁, p₂, _, _, _, _, _, _, _, h12, _, _, _⟩
  rintro rfl; exact h12 x (Walk.start_mem_support p₁) (Walk.end_mem_support p₂)

/-- The start vertex of an adjustable path lies in its carrier set $S$. -/
theorem IsAdjustablePath.left_mem {G : SimpleGraph V} {x y : V} {S : Set V}
    (h : IsAdjustablePath G x y S) : x ∈ S :=
  let ⟨_, _, _, p₁, _, _, _, _, _, _, _, _, _, _, h1S, _⟩ := h; h1S x (Walk.start_mem_support p₁)

/-- The end vertex of an adjustable path lies in its carrier set $S$. -/
theorem IsAdjustablePath.right_mem {G : SimpleGraph V} {x y : V} {S : Set V}
    (h : IsAdjustablePath G x y S) : y ∈ S :=
  let ⟨_, _, _, _, p₂, _, _, _, _, _, _, _, _, _, _, h2S⟩ := h; h2S y (Walk.end_mem_support p₂)

/-- Symmetry of `IsAdjustablePath` in its two endpoints. -/
theorem IsAdjustablePath.symm {G : SimpleGraph V} {x y : V} {S : Set V}
    (h : IsAdjustablePath G x y S) : IsAdjustablePath G y x S := by
  classical
  rcases h with ⟨u, v, c, p₁, p₂, hc, hodd, hv, hp₁, hp₂, h1c, h2c, h12, hcS, h1S, h2S⟩
  exact ⟨v, u, c.rotate v hv, p₂.reverse, p₁.reverse, hc.rotate hv,
    by simpa [Walk.length_rotate] using hodd,
    (Walk.mem_support_rotate_iff c v hv).mpr (Walk.start_mem_support c), hp₂.reverse, hp₁.reverse,
    fun z hz2 hzc ↦ h2c z (by simpa using hz2) ((Walk.mem_support_rotate_iff c v hv).mp hzc),
    fun z hz1 hzc ↦ h1c z (by simpa using hz1) ((Walk.mem_support_rotate_iff c v hv).mp hzc),
    fun z hz2 hz1 ↦ h12 z (by simpa using hz1) (by simpa using hz2),
    fun z hzc ↦ hcS z ((Walk.mem_support_rotate_iff c v hv).mp hzc),
    fun z hz2 ↦ h2S z (by simpa using hz2), fun z hz1 ↦ h1S z (by simpa using hz1)⟩

/-- Monotonicity of `IsAdjustablePath` in both the host graph and the carrier set. -/
theorem IsAdjustablePath.mono {G H : SimpleGraph V} {x y : V} {S T : Set V}
    (hGH : G ≤ H) (hST : S ⊆ T) (h : IsAdjustablePath G x y S) : IsAdjustablePath H x y T := by
  rcases h with ⟨u, v, c, p₁, p₂, hc, hodd, hv, hp₁, hp₂, h1c, h2c, h12, hcS, h1S, h2S⟩
  have hsupp : ∀ {a b : V} (w : G.Walk a b), (w.mapLe hGH).support = w.support :=
    fun w ↦ by simp [Walk.mapLe, Walk.support_map]
  exact ⟨u, v, c.mapLe hGH, p₁.mapLe hGH, p₂.mapLe hGH, hc.mapLe hGH,
    by simpa [Walk.length_mapLe] using hodd, by rwa [hsupp], hp₁.mapLe hGH, hp₂.mapLe hGH,
    fun z hz1 hzc ↦ h1c z (hsupp p₁ ▸ hz1) (hsupp c ▸ hzc),
    fun z hz2 hzc ↦ h2c z (hsupp p₂ ▸ hz2) (hsupp c ▸ hzc),
    fun z hz1 hz2 ↦ h12 z (hsupp p₁ ▸ hz1) (hsupp p₂ ▸ hz2),
    fun z hzc ↦ hST (hcS z (hsupp c ▸ hzc)), fun z hz1 ↦ hST (h1S z (hsupp p₁ ▸ hz1)),
    fun z hz2 ↦ hST (h2S z (hsupp p₂ ▸ hz2))⟩

/-- Positive witness: `completeGraph (Fin 3)` admits an adjustable $(0, 1)$-path in `Set.univ`. -/
theorem isAdjustablePath_completeGraph_fin_three :
    IsAdjustablePath (completeGraph (Fin 3)) 0 1 Set.univ := by
  let c : (completeGraph (Fin 3)).Walk 0 0 := .cons (show (completeGraph (Fin 3)).Adj 0 1 by decide)
    (.cons (show (completeGraph (Fin 3)).Adj 1 2 by decide)
      (.cons (show (completeGraph (Fin 3)).Adj 2 0 by decide) .nil))
  refine ⟨0, 1, c, .nil, .nil, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp only [c, Walk.tail_cons, Walk.getVert_cons_succ, Walk.isPath_def]; decide,
       by simp [c]⟩,
    ⟨1, rfl⟩, by simp [c], Walk.IsPath.nil, Walk.IsPath.nil,
    fun _ hz _ ↦ by simpa using hz, fun _ hz _ ↦ by simpa using hz,
    fun _ hz1 hz2 ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz1 hz2
                       exact absurd (hz1.symm.trans hz2) (by decide),
    fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Negative witness: the empty graph `⊥` on `Fin 2` admits no adjustable path. -/
theorem not_isAdjustablePath_bot_fin_two (x y : Fin 2) (S : Set (Fin 2)) :
    ¬ IsAdjustablePath (⊥ : SimpleGraph (Fin 2)) x y S :=
  fun ⟨_, _, _, _, _, hc, _, _, _, _, _, _, _, _, _, _⟩ ↦ hc.ne_bot rfl

/-- Every adjustable $(x, y)$-path supported in $S$ contains both an even simple $(x, y)$-path
and an odd simple $(x, y)$-path supported in $S$. -/
theorem IsAdjustablePath.exists_even_and_odd_path {G : SimpleGraph V} {x y : V} {S : Set V}
    (h : IsAdjustablePath G x y S) :
    ∃ (pe po : G.Walk x y), pe.IsPath ∧ po.IsPath ∧ Even pe.length ∧ Odd po.length ∧
      (∀ z ∈ pe.support, z ∈ S) ∧ (∀ z ∈ po.support, z ∈ S) := by
  classical
  rcases h with ⟨u, v, c, p₁, p₂, hc, hodd, hv, hp₁, hp₂, h1c, h2c, h12, hcS, h1S, h2S⟩
  have huv : u ≠ v := fun heq ↦
    h12 u (Walk.end_mem_support p₁) (heq ▸ Walk.start_mem_support p₂)
  let a : G.Walk u v := c.takeUntil v hv; let b : G.Walk u v := (c.dropUntil v hv).reverse
  have hbuild : ∀ (w : G.Walk u v), w.IsPath → (∀ z ∈ w.support, z ∈ c.support) →
      ((p₁.append w).append p₂).IsPath ∧ ∀ z ∈ ((p₁.append w).append p₂).support, z ∈ S :=
    fun w hw hwsub ↦ ⟨isPath_append_of_support_inter
      (isPath_append_of_support_inter hp₁ hw fun z hz1 hzw ↦ h1c z hz1 (hwsub z hzw)) hp₂
      fun z hz1w hz2 ↦ ((Walk.mem_support_append_iff p₁ w).mp hz1w).elim
        (fun hz1 ↦ absurd hz2 (h12 z hz1)) (fun hzw ↦ h2c z hz2 (hwsub z hzw)),
      fun z hz ↦ by
        simp only [Walk.mem_support_append_iff] at hz
        exact hz.elim (fun h ↦ h.elim (h1S z) (fun hzw ↦ hcS z (hwsub z hzw))) (h2S z)⟩
  obtain ⟨hq₁, hq₁S⟩ := hbuild a (hc.isPath_takeUntil hv) fun z hz ↦
    Walk.support_takeUntil_subset_support c hv hz
  obtain ⟨hq₂, hq₂S⟩ := hbuild b
    (((Walk.take_spec c hv).symm ▸ hc).isPath_of_append_right (Walk.not_nil_of_ne huv)).reverse
    fun z hz ↦
      Walk.support_dropUntil_subset_support c hv (by simpa [b, Walk.support_reverse] using hz)
  have hab_len : a.length + b.length = c.length := by
    have hspec := congrArg Walk.length (Walk.take_spec c hv)
    rw [Walk.length_append] at hspec; simpa [a, b, Walk.length_reverse] using hspec
  have hl1 : ((p₁.append a).append p₂).length = p₁.length + a.length + p₂.length := by
    simp [Walk.length_append]
  have hl2 : ((p₁.append b).append p₂).length = p₁.length + b.length + p₂.length := by
    simp [Walk.length_append]
  rcases Nat.even_or_odd ((p₁.append a).append p₂).length with h1e | h1o
  · exact ⟨(p₁.append a).append p₂, (p₁.append b).append p₂, hq₁, hq₂, h1e,
      Nat.odd_iff.mpr (by have := Nat.even_iff.mp h1e; have := Nat.odd_iff.mp hodd; omega),
      hq₁S, hq₂S⟩
  · exact ⟨(p₁.append b).append p₂, (p₁.append a).append p₂, hq₂, hq₁,
      Nat.even_iff.mpr (by have := Nat.odd_iff.mp h1o; have := Nat.odd_iff.mp hodd; omega),
      h1o, hq₂S, hq₁S⟩

private lemma exists_mod_four_pair_of_even_and_odd {G : SimpleGraph V} {x y : V} {S : Set V}
    (h : ∃ (pe po : G.Walk x y), pe.IsPath ∧ po.IsPath ∧ Even pe.length ∧ Odd po.length ∧
      (∀ z ∈ pe.support, z ∈ S) ∧ (∀ z ∈ po.support, z ∈ S)) :
    ∃ (a : ℕ) (p₀ p₁ : G.Walk x y), p₀.IsPath ∧ p₁.IsPath ∧
      p₀.length % 4 = a % 4 ∧ p₁.length % 4 = (a + 1) % 4 ∧
      (∀ z ∈ p₀.support, z ∈ S) ∧ (∀ z ∈ p₁.support, z ∈ S) := by
  obtain ⟨pe, po, hpe, hpo, he, ho, heS, hoS⟩ := h
  rw [Nat.even_iff] at he; rw [Nat.odd_iff] at ho
  exact (em (po.length % 4 = (pe.length + 1) % 4)).elim
    (fun h1 ↦ ⟨pe.length, pe, po, hpe, hpo, rfl, h1, heS, hoS⟩)
    (fun _ ↦ ⟨po.length, po, pe, hpo, hpe, rfl, by omega, hoS, heS⟩)

/-- Every adjustable $(x, y)$-path supported in $S$ contains two simple $(x, y)$-paths in $S$
whose lengths are congruent to $a$ and $a + 1$ modulo $4$ for some natural number $a$. -/
theorem IsAdjustablePath.exists_path_mod_four_pair {G : SimpleGraph V} {x y : V} {S : Set V}
    (h : IsAdjustablePath G x y S) :
    ∃ (a : ℕ) (p₀ p₁ : G.Walk x y), p₀.IsPath ∧ p₁.IsPath ∧
      p₀.length % 4 = a % 4 ∧ p₁.length % 4 = (a + 1) % 4 ∧
      (∀ z ∈ p₀.support, z ∈ S) ∧ (∀ z ∈ p₁.support, z ∈ S) :=
  exists_mod_four_pair_of_even_and_odd h.exists_even_and_odd_path

end AdjustablePath

/-! ### 4. Forbidden Parity Configurations -/

section ForbiddenConfigurations
variable {V : Type*}

/-- Every $\varTheta^e$-configuration (three pairwise internally vertex-disjoint even simple
$(x, y)$-paths with $x \ne y$) produces a cycle of length divisible by $4$. -/
theorem hasCycleDivFour_of_thetaEven {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    {p₁ p₂ p₃ : G.Walk x y}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (he₁ : Even p₁.length) (he₂ : Even p₂.length) (he₃ : Even p₃.length)
    (hd12 : ∀ z ∈ p₁.support, z ∈ p₂.support → z = x ∨ z = y)
    (hd23 : ∀ z ∈ p₂.support, z ∈ p₃.support → z = x ∨ z = y)
    (hd13 : ∀ z ∈ p₁.support, z ∈ p₃.support → z = x ∨ z = y) : HasCycleDivFour G := by
  have hge2 : ∀ {p : G.Walk x y}, Even p.length → 2 ≤ p.length := fun {p} he ↦ by
    have hp1 : 1 ≤ p.length := by cases p with | nil => exact absurd rfl hxy | cons _ _ => simp
    rw [Nat.even_iff] at he; omega
  have h12 := ne_of_two_le_length_of_internallyDisjoint hp₁ (hge2 he₁) hd12
  have h23 := ne_of_two_le_length_of_internallyDisjoint hp₂ (hge2 he₂) hd23
  have h13 := ne_of_two_le_length_of_internallyDisjoint hp₁ (hge2 he₁) hd13
  rw [Nat.even_iff] at he₁ he₂ he₃
  by_cases h1 : 4 ∣ p₁.length + p₂.length
  · exact ⟨x, p₁.append p₂.reverse, isCycle_append_reverse_of_internallyDisjoint hxy hp₁ hp₂ h12
      hd12, by simpa [Walk.length_append, Walk.length_reverse] using h1⟩
  · by_cases h2 : 4 ∣ p₂.length + p₃.length
    · exact ⟨x, p₂.append p₃.reverse, isCycle_append_reverse_of_internallyDisjoint hxy hp₂ hp₃ h23
        hd23, by simpa [Walk.length_append, Walk.length_reverse] using h2⟩
    · exact ⟨x, p₁.append p₃.reverse, isCycle_append_reverse_of_internallyDisjoint hxy hp₁ hp₃ h13
        hd13, by rw [Walk.length_append, Walk.length_reverse]; omega⟩

private lemma isCycle_triangle_append {G : SimpleGraph V} {x₁ x₂ x₃ : V}
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁) {S₁ S₂ S₃ : Set V}
    (hS12 : S₁ ∩ S₂ ⊆ {x₂}) (hS23 : S₂ ∩ S₃ ⊆ {x₃}) (hS31 : S₃ ∩ S₁ ⊆ {x₁})
    {q₁ : G.Walk x₁ x₂} {q₂ : G.Walk x₂ x₃} {q₃ : G.Walk x₃ x₁}
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath) (hq₃ : q₃.IsPath)
    (h1S : ∀ z ∈ q₁.support, z ∈ S₁) (h2S : ∀ z ∈ q₂.support, z ∈ S₂)
    (h3S : ∀ z ∈ q₃.support, z ∈ S₃) : ((q₁.append q₂).append q₃).IsCycle := by
  have hp12 := isPath_append_of_support_inter hq₁ hq₂ fun z hz1 hz2 ↦ hS12 ⟨h1S z hz1, h2S z hz2⟩
  have hdisj : ∀ z ∈ (q₁.append q₂).support, z ∈ q₃.reverse.support → z = x₁ ∨ z = x₃ := by
    intro z hz12 hz3
    rw [Walk.mem_support_append_iff] at hz12; rw [Walk.support_reverse, List.mem_reverse] at hz3
    exact hz12.imp (fun hz1 ↦ hS31 ⟨h3S z hz3, h1S z hz1⟩) (fun hz2 ↦ hS23 ⟨h2S z hz2, h3S z hz3⟩)
  have hlen2 : 2 ≤ (q₁.append q₂).length := by
    have hl1 : 1 ≤ q₁.length := by cases q₁ with | nil => exact absurd rfl h12 | cons _ _ => simp
    have hl2 : 1 ≤ q₂.length := by cases q₂ with | nil => exact absurd rfl h23 | cons _ _ => simp
    rw [Walk.length_append]; omega
  simpa [Walk.reverse_reverse] using isCycle_append_reverse_of_internallyDisjoint h31.symm hp12
    hq₃.reverse (ne_of_two_le_length_of_internallyDisjoint hp12 hlen2 hdisj) hdisj

/-- If three pairwise distinct vertices $x_1, x_2, x_3$ are linked in a cycle by three pairwise
internally disjoint carrier sets $S_1, S_2, S_3$ each containing both an even and an odd simple
path between its endpoints, then $G$ contains a cycle of length divisible by $4$. -/
theorem hasCycleDivFour_of_evenOdd_triangle {G : SimpleGraph V} {x₁ x₂ x₃ : V}
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁) {S₁ S₂ S₃ : Set V}
    (hS12 : S₁ ∩ S₂ ⊆ {x₂}) (hS23 : S₂ ∩ S₃ ⊆ {x₃}) (hS31 : S₃ ∩ S₁ ⊆ {x₁})
    (hp₁ : ∃ (pe po : G.Walk x₁ x₂), pe.IsPath ∧ po.IsPath ∧ Even pe.length ∧ Odd po.length ∧
      (∀ z ∈ pe.support, z ∈ S₁) ∧ (∀ z ∈ po.support, z ∈ S₁))
    (hp₂ : ∃ (pe po : G.Walk x₂ x₃), pe.IsPath ∧ po.IsPath ∧ Even pe.length ∧ Odd po.length ∧
      (∀ z ∈ pe.support, z ∈ S₂) ∧ (∀ z ∈ po.support, z ∈ S₂))
    (hp₃ : ∃ (pe po : G.Walk x₃ x₁), pe.IsPath ∧ po.IsPath ∧ Even pe.length ∧ Odd po.length ∧
      (∀ z ∈ pe.support, z ∈ S₃) ∧ (∀ z ∈ po.support, z ∈ S₃)) : HasCycleDivFour G := by
  obtain ⟨a₁, p₁₀, p₁₁, hp₁₀, hp₁₁, hl₁₀, hl₁₁, hS₁₀, hS₁₁⟩ :=
    exists_mod_four_pair_of_even_and_odd hp₁
  obtain ⟨a₂, p₂₀, p₂₁, hp₂₀, hp₂₁, hl₂₀, hl₂₁, hS₂₀, hS₂₁⟩ :=
    exists_mod_four_pair_of_even_and_odd hp₂
  obtain ⟨a₃, p₃₀, p₃₁, hp₃₀, hp₃₁, hl₃₀, hl₃₁, hS₃₀, hS₃₁⟩ :=
    exists_mod_four_pair_of_even_and_odd hp₃
  have hmk : ∀ (q₁ : G.Walk x₁ x₂) (q₂ : G.Walk x₂ x₃) (q₃ : G.Walk x₃ x₁),
      q₁.IsPath → q₂.IsPath → q₃.IsPath → (∀ z ∈ q₁.support, z ∈ S₁) →
      (∀ z ∈ q₂.support, z ∈ S₂) → (∀ z ∈ q₃.support, z ∈ S₃) →
      4 ∣ q₁.length + q₂.length + q₃.length → HasCycleDivFour G := fun q₁ q₂ q₃ hq₁ hq₂ hq₃
        h1 h2 h3 hdvd ↦ ⟨x₁, (q₁.append q₂).append q₃,
          isCycle_triangle_append h12 h23 h31 hS12 hS23 hS31 hq₁ hq₂ hq₃ h1 h2 h3,
          by simpa [Walk.length_append] using hdvd⟩
  by_cases h0 : (a₁ + a₂ + a₃) % 4 = 0
  · exact hmk p₁₀ p₂₀ p₃₀ hp₁₀ hp₂₀ hp₃₀ hS₁₀ hS₂₀ hS₃₀ (by omega)
  · by_cases h1 : (a₁ + a₂ + a₃) % 4 = 1
    · exact hmk p₁₁ p₂₁ p₃₁ hp₁₁ hp₂₁ hp₃₁ hS₁₁ hS₂₁ hS₃₁ (by omega)
    · by_cases h2 : (a₁ + a₂ + a₃) % 4 = 2
      · exact hmk p₁₁ p₂₁ p₃₀ hp₁₁ hp₂₁ hp₃₀ hS₁₁ hS₂₁ hS₃₀ (by omega)
      · exact hmk p₁₁ p₂₀ p₃₀ hp₁₁ hp₂₀ hp₃₀ hS₁₁ hS₂₀ hS₃₀ (by omega)

/-- Every odd necklace $N^o$ (three pairwise internally disjoint adjustable paths forming a
triangle on pairwise distinct vertices $x_1, x_2, x_3$) produces a cycle of length divisible by
$4$. -/
theorem hasCycleDivFour_of_oddNecklace {G : SimpleGraph V} {x₁ x₂ x₃ : V}
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁) {S₁ S₂ S₃ : Set V}
    (hS12 : S₁ ∩ S₂ ⊆ {x₂}) (hS23 : S₂ ∩ S₃ ⊆ {x₃}) (hS31 : S₃ ∩ S₁ ⊆ {x₁})
    (hR₁ : IsAdjustablePath G x₁ x₂ S₁) (hR₂ : IsAdjustablePath G x₂ x₃ S₂)
    (hR₃ : IsAdjustablePath G x₃ x₁ S₃) : HasCycleDivFour G :=
  hasCycleDivFour_of_evenOdd_triangle h12 h23 h31 hS12 hS23 hS31
    hR₁.exists_even_and_odd_path hR₂.exists_even_and_odd_path hR₃.exists_even_and_odd_path

/-! #### Arithmetic and Cycle-Lifting Helpers for Subdivisions -/

/-- Pairwise distinctness characterization of a three-element list. -/
lemma nodup_three_iff {α : Type*} {a b c : α} :
    [a, b, c].Nodup ↔ (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]

/-- Pairwise distinctness characterization of a four-element list. -/
lemma nodup_four_iff {α : Type*} {a b c d : α} :
    [a, b, c, d].Nodup ↔ (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]

/-- Pairwise distinctness characterization of a five-element list. -/
lemma nodup_five_iff {α : Type*} {a b c d e : α} :
    [a, b, c, d, e].Nodup ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e) ∧ (c ≠ d ∧ c ≠ e) ∧ d ≠ e := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]

/-- Modulo-$4$ elimination for a $K_4$ whose $4$-cycle edges `a, b, c, d` share the same parity. -/
lemma four_dvd_k4_h4 {a b c d e g r : ℕ} {Q : Prop}
    (ha : a % 2 = r) (hb : b % 2 = r) (hc : c % 2 = r) (hd : d % 2 = r)
    (h1 : 4 ∣ a + b + c + d → Q) (h2 : 4 ∣ a + g + c + e → Q) (h3 : 4 ∣ e + b + g + d → Q)
    (h4 : 4 ∣ a + b + e → Q) (h5 : 4 ∣ e + c + d → Q) (h6 : 4 ∣ a + g + d → Q)
    (h7 : 4 ∣ b + c + g → Q) : Q :=
  (em (4 ∣ a + b + c + d)).elim h1 fun _ ↦
    (em (e % 2 = 0)).elim (fun _ ↦ (em (4 ∣ a + b + e)).elim h4 fun _ ↦ h5 (by omega)) fun _ ↦
    (em (g % 2 = 0)).elim (fun _ ↦ (em (4 ∣ a + g + d)).elim h6 fun _ ↦ h7 (by omega)) fun _ ↦
    (em (4 ∣ a + g + c + e)).elim h2 fun _ ↦ h3 (by omega)

/-- Modulo-$4$ elimination for a $K_4$ whose triangle edges `a, b, e` are all even. -/
lemma four_dvd_k4_h3 {a b c d e g : ℕ} {Q : Prop}
    (ha : a % 2 = 0) (hb : b % 2 = 0) (he : e % 2 = 0)
    (h1 : 4 ∣ a + b + c + d → Q) (h2 : 4 ∣ a + g + c + e → Q) (h3 : 4 ∣ e + b + g + d → Q)
    (h4 : 4 ∣ a + b + e → Q) (h5 : 4 ∣ e + c + d → Q) (h6 : 4 ∣ a + g + d → Q)
    (h7 : 4 ∣ b + c + g → Q) : Q :=
  (em (4 ∣ a + b + e)).elim h4 fun _ ↦
    (em (c % 2 = d % 2)).elim (fun _ ↦ (em (4 ∣ e + c + d)).elim h5 fun _ ↦ h1 (by omega)) fun _ ↦
    (em (d % 2 = g % 2)).elim (fun _ ↦ (em (4 ∣ a + g + d)).elim h6 fun _ ↦ h3 (by omega)) fun _ ↦
    (em (4 ∣ b + c + g)).elim h7 fun _ ↦ h2 (by omega)

private def liftModelWalk {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)) :
    ∀ {u v : W}, H.Walk u v → G.Walk (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .cons hadj w' => (P hadj).append (liftModelWalk P w')

section ModelLift
variable {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
  (hf : Function.Injective f)
  (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
  (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
  (havoid : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v)
  (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
    s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
      (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂))

private lemma mem_support_liftModelWalk_iff {u v : W} (w : H.Walk u v) {z : V} :
    z ∈ (liftModelWalk P w).support →
      z = f v ∨ ∃ (a b : W) (hab : H.Adj a b),
        s(a, b) ∈ w.edges ∧ a ∈ w.support ∧ b ∈ w.support ∧ z ∈ (P hab).support := by
  induction w with
  | nil => intro hz; simpa [liftModelWalk] using hz
  | @cons a b c hab w' ih =>
    intro hz; simp only [liftModelWalk, Walk.mem_support_append_iff] at hz
    rcases hz with hza | hzw'
    · exact Or.inr ⟨a, b, hab, by simp, Walk.start_mem_support _, by simp, hza⟩
    · rcases ih hzw' with rfl | ⟨a', b', hab', he, ha', hb', hz'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a', b', hab', by simp [he], by simp [ha'], by simp [hb'], hz'⟩

private lemma f_mem_support_liftModelWalk {u v : W} (w : H.Walk u v) {x : W} (hx : x ∈ w.support) :
    f x ∈ (liftModelWalk P w).support := by
  induction w with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; simp [liftModelWalk]
  | @cons a b c hab w' ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    simp only [liftModelWalk, Walk.mem_support_append_iff]
    rcases hx with rfl | hx'
    · exact Or.inl (Walk.start_mem_support _)
    · exact Or.inr (ih hx')

include hf hpath havoid hdisj

private lemma isPath_liftModelWalk {u v : W} {w : H.Walk u v} (hw : w.IsPath) :
    (liftModelWalk P w).IsPath := by
  induction w with
  | nil => exact Walk.IsPath.nil
  | @cons a b c hab w' ih =>
    have ⟨hw', hanot⟩ := (Walk.cons_isPath_iff hab w').mp hw
    refine isPath_append_of_support_inter (hpath hab) (ih hw') fun z hza hzw' ↦ ?_
    rcases mem_support_liftModelWalk_iff P w' hzw' with rfl | ⟨a', b', hab', _, ha', hb', hz'⟩
    · exact congrArg f ((havoid hab c hza).resolve_left fun h ↦ hanot (h ▸ Walk.end_mem_support w'))
    · have hne : s(a, b) ≠ s(a', b') := fun heq ↦ by
        have ha_mem : a ∈ s(a', b') := heq ▸ Sym2.mem_mk_left a b
        rw [Sym2.mem_iff] at ha_mem; rcases ha_mem with rfl | rfl <;> tauto
      obtain ⟨hzab, hza'b'⟩ := hdisj hab hab' hne z hza hz'
      refine hzab.resolve_left fun h ↦ ?_
      rcases hza'b' with h1 | h2
      · exact hanot (hf (h.symm.trans h1) ▸ ha')
      · exact hanot (hf (h.symm.trans h2) ▸ hb')

private lemma isCycle_liftModelWalk {u : W} {c : H.Walk u u} (hc : c.IsCycle) :
    (liftModelWalk P c).IsCycle := by
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons _ b _ hab w' =>
    have ⟨hw', hnotedge⟩ := (Walk.cons_isCycle_iff w' hab).mp hc
    have hq_path := (isPath_liftModelWalk hf P hpath havoid hdisj hw').reverse
    have hdisj_pq : ∀ z ∈ (P hab).support, z ∈ (liftModelWalk P w').reverse.support →
        z = f u ∨ z = f b := fun z hzp hzq ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hzq
      rcases mem_support_liftModelWalk_iff P w' hzq with rfl | ⟨_, _, hab', he, _, _, hz'⟩
      · exact Or.inl rfl
      · exact (hdisj hab hab' (fun heq ↦ hnotedge (heq ▸ he)) z hzp hz').1
    have hw'len : 2 ≤ w'.length := by
      have h3 := hc.three_le_length; simp only [Walk.length_cons] at h3; omega
    have hne_pq : P hab ≠ (liftModelWalk P w').reverse := fun heq ↦ by
      have hfmem : f (w'.getVert 1) ∈ (liftModelWalk P w').reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        exact f_mem_support_liftModelWalk P w' (Walk.getVert_mem_support w' 1)
      rw [← heq] at hfmem
      rcases havoid hab _ hfmem with h | h
      · have := hw'.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (h.trans w'.getVert_length.symm); omega
      · have := hw'.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (h.trans w'.getVert_zero.symm); omega
    simpa [liftModelWalk, Walk.reverse_reverse] using
      isCycle_append_reverse_of_internallyDisjoint (hf.ne hab.ne) (hpath hab) hq_path hne_pq
        hdisj_pq

private lemma lift_cons {u v : W} (h1 : H.Adj u v) (w : H.Walk v u) (hw : w.IsPath)
    (hlen : 2 ≤ w.length) (hdvd : 4 ∣ (P h1).length + (liftModelWalk P w).length) :
    HasCycleDivFour G :=
  ⟨f u, liftModelWalk P (.cons h1 w),
    isCycle_liftModelWalk hf P hpath havoid hdisj <| Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp only [Walk.tail_cons, Walk.getVert_cons_succ, Walk.isPath_copy]; exact hw,
       by simp; omega⟩,
    by simpa [liftModelWalk, Walk.length_append] using hdvd⟩

/-- Lift a $3$-cycle in a subdivision model whose branch-path lengths sum to a multiple of $4$. -/
lemma lift_tri {a b c : W} (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c a)
    (hdvd : 4 ∣ (P h1).length + (P h2).length + (P h3).length) : HasCycleDivFour G :=
  lift_cons hf P hpath havoid hdisj h1 (.cons h2 (.cons h3 .nil))
    (by simp [Walk.isPath_def, h2.ne, h3.ne, h1.ne.symm]) (by simp)
    (by simpa [liftModelWalk, Walk.length_append, add_assoc] using hdvd)

/-- Lift a $4$-cycle in a subdivision model whose branch-path lengths sum to a multiple of $4$. -/
lemma lift_quad {a b c d : W} (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d)
    (h4 : H.Adj d a) (hac : a ≠ c) (hbd : b ≠ d)
    (hdvd : 4 ∣ (P h1).length + (P h2).length + (P h3).length + (P h4).length) :
    HasCycleDivFour G :=
  lift_cons hf P hpath havoid hdisj h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
    (by simp [Walk.isPath_def, h2.ne, h3.ne, h4.ne, hbd, h1.ne.symm, hac.symm]) (by simp)
    (by simpa [liftModelWalk, Walk.length_append, add_assoc] using hdvd)

/-- Lift a $5$-cycle in a subdivision model whose branch-path lengths sum to a multiple of $4$. -/
lemma lift_five {a b c d e : W} (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d)
    (h4 : H.Adj d e) (h5 : H.Adj e a) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e)
    (hce : c ≠ e)
    (hdvd : 4 ∣ (P h1).length + (P h2).length + (P h3).length + (P h4).length + (P h5).length) :
    HasCycleDivFour G :=
  lift_cons hf P hpath havoid hdisj h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))
    (by simp [Walk.isPath_def, h2.ne, h3.ne, h4.ne, h5.ne, h1.ne.symm, hac.symm, had.symm,
      hbd, hbe, hce]) (by simp) (by simpa [liftModelWalk, Walk.length_append, add_assoc] using hdvd)

/-- Lift a $6$-cycle in a subdivision model whose branch-path lengths sum to a multiple of $4$. -/
lemma lift_six {a b c d e g : W} (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d)
    (h4 : H.Adj d e) (h5 : H.Adj e g) (h6 : H.Adj g a) (hnod : [b, c, d, e, g, a].Nodup)
    (hdvd : 4 ∣ (P h1).length + (P h2).length + (P h3).length +
      (P h4).length + (P h5).length + (P h6).length) : HasCycleDivFour G :=
  lift_cons hf P hpath havoid hdisj h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil)))))
    (by simpa [Walk.isPath_def] using hnod) (by simp)
    (by simpa [liftModelWalk, Walk.length_append, add_assoc] using hdvd)

end ModelLift

section CompleteModel

variable {W : Type*} [DecidableEq W] {G : SimpleGraph V} {f : W → V}
  (hf : Function.Injective f)
  (P : ∀ ⦃u v : W⦄, (completeGraph W).Adj u v → G.Walk (f u) (f v))
  (hsymm : ∀ ⦃u v : W⦄ (h : (completeGraph W).Adj u v), P h.symm = (P h).reverse)
  (hpath : ∀ ⦃u v : W⦄ (h : (completeGraph W).Adj u v), (P h).IsPath)
  (havoid : ∀ ⦃u v : W⦄ (h : (completeGraph W).Adj u v) (w : W),
    f w ∈ (P h).support → w = u ∨ w = v)
  (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : (completeGraph W).Adj u₁ v₁)
    (h₂ : (completeGraph W).Adj u₂ v₂),
    s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
      (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂))
include hf hsymm hpath havoid hdisj

/-- Reduce finding a $(0 \bmod 4)$-cycle in a complete-graph subdivision model to checking the
seven cycles of a $K_4$ on four distinct branch vertices. -/
lemma hasCycleDivFour_complete_four {a₁ a₂ a₃ a₄ : W} (hnod : [a₁, a₂, a₃, a₄].Nodup)
    (h7 :
      let l : W → W → ℕ := fun u v ↦ if h : u ≠ v then (P h).length else 0
      (4 ∣ l a₁ a₂ + l a₂ a₃ + l a₃ a₄ + l a₄ a₁ → HasCycleDivFour G) →
      (4 ∣ l a₁ a₂ + l a₂ a₄ + l a₃ a₄ + l a₁ a₃ → HasCycleDivFour G) →
      (4 ∣ l a₁ a₃ + l a₂ a₃ + l a₂ a₄ + l a₄ a₁ → HasCycleDivFour G) →
      (4 ∣ l a₁ a₂ + l a₂ a₃ + l a₁ a₃ → HasCycleDivFour G) →
      (4 ∣ l a₁ a₃ + l a₃ a₄ + l a₄ a₁ → HasCycleDivFour G) →
      (4 ∣ l a₁ a₂ + l a₂ a₄ + l a₄ a₁ → HasCycleDivFour G) →
      (4 ∣ l a₂ a₃ + l a₃ a₄ + l a₂ a₄ → HasCycleDivFour G) → HasCycleDivFour G) :
    HasCycleDivFour G := by
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := nodup_four_iff.mp hnod
  have hsym : ∀ {u v : W} (h : u ≠ v), (P h.symm).length = (P h).length :=
    fun h ↦ by rw [hsymm h, Walk.length_reverse]
  simp only [dite_eq_left h12, dite_eq_left h23, dite_eq_left h34, dite_eq_left h14.symm,
    dite_eq_left h13, dite_eq_left h24] at h7
  let lq := @lift_quad V _ (completeGraph W) G f hf P hpath havoid hdisj
  let lt := @lift_tri V _ (completeGraph W) G f hf P hpath havoid hdisj
  exact h7 (lq h12 h23 h34 h14.symm h13 h24)
    (fun h ↦ lq h12 h24 h34.symm h13.symm h14 h23 (by simpa [hsym h34, hsym h13] using h))
    (fun h ↦ lq h13 h23.symm h24 h14.symm h12 h34 (by simpa [hsym h23] using h))
    (fun h ↦ lt h12 h23 h13.symm (by simpa [hsym h13] using h))
    (lt h13 h34 h14.symm) (lt h12 h24 h14.symm)
    (fun h ↦ lt h23 h34 h24.symm (by simpa [hsym h24] using h))

/-- Reduce finding a $(0 \bmod 4)$-cycle in a complete-graph subdivision model to checking the
seven cycles of a $K_4$ on `a₁, a₂, a₃, a₄` with the `(a₁, a₂)` branch routed through `a₅`. -/
lemma hasCycleDivFour_complete_via_fifth {a₁ a₂ a₃ a₄ a₅ : W}
    (hnod : [a₁, a₂, a₃, a₄, a₅].Nodup)
    (h7 :
      let l : W → W → ℕ := fun u v ↦ if h : u ≠ v then (P h).length else 0
      let p := l a₁ a₅ + l a₅ a₂
      (4 ∣ p + l a₂ a₃ + l a₃ a₄ + l a₄ a₁ → HasCycleDivFour G) →
      (4 ∣ p + l a₂ a₄ + l a₃ a₄ + l a₁ a₃ → HasCycleDivFour G) →
      (4 ∣ l a₁ a₃ + l a₂ a₃ + l a₂ a₄ + l a₄ a₁ → HasCycleDivFour G) →
      (4 ∣ p + l a₂ a₃ + l a₁ a₃ → HasCycleDivFour G) →
      (4 ∣ l a₁ a₃ + l a₃ a₄ + l a₄ a₁ → HasCycleDivFour G) →
      (4 ∣ p + l a₂ a₄ + l a₄ a₁ → HasCycleDivFour G) →
      (4 ∣ l a₂ a₃ + l a₃ a₄ + l a₂ a₄ → HasCycleDivFour G) → HasCycleDivFour G) :
    HasCycleDivFour G := by
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := nodup_five_iff.mp hnod
  have hsym : ∀ {u v : W} (h : u ≠ v), (P h.symm).length = (P h).length :=
    fun h ↦ by rw [hsymm h, Walk.length_reverse]
  simp only [dite_eq_left h15, dite_eq_left h25.symm, dite_eq_left h23, dite_eq_left h34,
    dite_eq_left h14.symm, dite_eq_left h13, dite_eq_left h24] at h7
  let l5 := @lift_five V _ (completeGraph W) G f hf P hpath havoid hdisj
  let lq := @lift_quad V _ (completeGraph W) G f hf P hpath havoid hdisj
  let lt := @lift_tri V _ (completeGraph W) G f hf P hpath havoid hdisj
  exact h7 (l5 h15 h25.symm h23 h34 h14.symm h12 h13 h35.symm h45.symm h24)
    (fun h ↦ l5 h15 h25.symm h24 h34.symm h13.symm h12 h14 h45.symm h35.symm h23
      (by simpa [hsym h34, hsym h13] using h))
    (fun h ↦ lq h13 h23.symm h24 h14.symm h12 h34 (by simpa [hsym h23] using h))
    (fun h ↦ lq h15 h25.symm h23 h13.symm h12 h35.symm (by simpa [hsym h13] using h))
    (lt h13 h34 h14.symm) (lq h15 h25.symm h24 h14.symm h12 h45.symm)
    (fun h ↦ lt h23 h34 h24.symm (by simpa [hsym h24] using h))

end CompleteModel

section K4Forbidden
variable {G : SimpleGraph V} {f : Fin 4 → V}
  (hf : Function.Injective f)
  (P : ∀ ⦃u v : Fin 4⦄, (completeGraph (Fin 4)).Adj u v → G.Walk (f u) (f v))
  (hsymm : ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v), P h.symm = (P h).reverse)
  (hpath : ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v), (P h).IsPath)
  (havoid : ∀ ⦃u v : Fin 4⦄ (h : (completeGraph (Fin 4)).Adj u v) (w : Fin 4),
    f w ∈ (P h).support → w = u ∨ w = v)
  (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : Fin 4⦄ (h₁ : (completeGraph (Fin 4)).Adj u₁ v₁)
    (h₂ : (completeGraph (Fin 4)).Adj u₂ v₂),
    s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
      (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂))
include hf hsymm hpath havoid hdisj

/-- Every $H_3^e$-configuration (a topological minor model of $K_4$ whose triangle `(0, 1)-(1, 2)-
(2, 0)` consists of even paths) produces a cycle of length divisible by $4$. -/
theorem hasCycleDivFour_of_h3Even
    (h01 : Even (P (show (completeGraph (Fin 4)).Adj 0 1 by decide)).length)
    (h12 : Even (P (show (completeGraph (Fin 4)).Adj 1 2 by decide)).length)
    (h20 : Even (P (show (completeGraph (Fin 4)).Adj 2 0 by decide)).length) :
    HasCycleDivFour G := by
  have h02 : (P (show (completeGraph (Fin 4)).Adj 0 2 by decide)).length % 2 = 0 := by
    rw [← Walk.length_reverse, ← hsymm (show (completeGraph (Fin 4)).Adj 0 2 by decide)]
    exact Nat.even_iff.mp h20
  refine hasCycleDivFour_complete_four hf P hsymm hpath havoid hdisj
    (show [(0 : Fin 4), 1, 2, 3].Nodup by decide) ?_
  dsimp only; simp only [dite_eq_left (show (0 : Fin 4) ≠ 1 by decide),
    dite_eq_left (show (1 : Fin 4) ≠ 2 by decide), dite_eq_left (show (0 : Fin 4) ≠ 2 by decide)]
  exact four_dvd_k4_h3 (Nat.even_iff.mp h01) (Nat.even_iff.mp h12) h02

/-- Every $H_4$-configuration with a monochromatic-parity $4$-cycle `(0, 1)-(1, 2)-(2, 3)-(3, 0)`
(unifying $H_4^o$ and $H_4^e$) produces a cycle of length divisible by $4$. -/
theorem hasCycleDivFour_of_h4SameParity {r : ℕ}
    (h01 : (P (show (completeGraph (Fin 4)).Adj 0 1 by decide)).length % 2 = r)
    (h12 : (P (show (completeGraph (Fin 4)).Adj 1 2 by decide)).length % 2 = r)
    (h23 : (P (show (completeGraph (Fin 4)).Adj 2 3 by decide)).length % 2 = r)
    (h30 : (P (show (completeGraph (Fin 4)).Adj 3 0 by decide)).length % 2 = r) :
    HasCycleDivFour G := by
  refine hasCycleDivFour_complete_four hf P hsymm hpath havoid hdisj
    (show [(0 : Fin 4), 1, 2, 3].Nodup by decide) ?_
  dsimp only; simp only [dite_eq_left (show (0 : Fin 4) ≠ 1 by decide),
    dite_eq_left (show (1 : Fin 4) ≠ 2 by decide), dite_eq_left (show (2 : Fin 4) ≠ 3 by decide),
    dite_eq_left (show (3 : Fin 4) ≠ 0 by decide)]
  exact four_dvd_k4_h4 h01 h12 h23 h30

/-- Every $H_4^o$-configuration (a topological minor model of $K_4$ whose $4$-cycle `(0, 1)-(1, 2)-
(2, 3)-(3, 0)` consists of odd paths) produces a cycle of length divisible by $4$. -/
theorem hasCycleDivFour_of_h4Odd
    (h01 : Odd (P (show (completeGraph (Fin 4)).Adj 0 1 by decide)).length)
    (h12 : Odd (P (show (completeGraph (Fin 4)).Adj 1 2 by decide)).length)
    (h23 : Odd (P (show (completeGraph (Fin 4)).Adj 2 3 by decide)).length)
    (h30 : Odd (P (show (completeGraph (Fin 4)).Adj 3 0 by decide)).length) :
    HasCycleDivFour G :=
  hasCycleDivFour_of_h4SameParity (r := 1) hf P hsymm hpath havoid hdisj
    (Nat.odd_iff.mp h01) (Nat.odd_iff.mp h12) (Nat.odd_iff.mp h23) (Nat.odd_iff.mp h30)

/-- Every $H_4^e$-configuration (a topological minor model of $K_4$ whose $4$-cycle `(0, 1)-(1, 2)-
(2, 3)-(3, 0)` consists of even paths) produces a cycle of length divisible by $4$. -/
theorem hasCycleDivFour_of_h4Even
    (h01 : Even (P (show (completeGraph (Fin 4)).Adj 0 1 by decide)).length)
    (h12 : Even (P (show (completeGraph (Fin 4)).Adj 1 2 by decide)).length)
    (h23 : Even (P (show (completeGraph (Fin 4)).Adj 2 3 by decide)).length)
    (h30 : Even (P (show (completeGraph (Fin 4)).Adj 3 0 by decide)).length) :
    HasCycleDivFour G :=
  hasCycleDivFour_of_h4SameParity (r := 0) hf P hsymm hpath havoid hdisj
    (Nat.even_iff.mp h01) (Nat.even_iff.mp h12) (Nat.even_iff.mp h23) (Nat.even_iff.mp h30)

end K4Forbidden
end ForbiddenConfigurations

end Papers.arxiv_2312_09999
