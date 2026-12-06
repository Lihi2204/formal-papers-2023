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

public import Papers.arxiv_2305_19015.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Structural Properties of Energetic Paths (Sections 1–2)

This file establishes the structural properties of energetic paths from Sections 1–2 of
*Optimal energetic paths for electric cars* (`arXiv:2305.19015`):

* **Simple-path shortening** (`main.tex:236`): in a graph with no traversable negative
  cycles, every walk can be shortened to a simple walk of no larger energetic cost, and on
  a finite graph every finite `δ_B(s, t)` is attained by a simple path of `< n` arcs.
* **Monotonicity and reductions** (`main.tex:152-160, 196`): capacity monotonicity,
  non-monotonicity in initial charge `b`, reduction from `δ_{B,b}` to `δ_B`, arc-cost
  clamping to `[-B, B]`, and comparison with standard shortest-path distances.
* **Non-existence of single-target trees** (Figure 1, `main.tex:164, 240, 247`): an
  explicit 5-vertex acyclic graph for all `B ≥ 3` admitting no spanning in-arborescence
  of minimum energetic paths to `t`.
-/

public section

namespace Papers.arxiv_2305_19015

universe u

open WeightedDigraph

/-! ### Fold lemmas and path concatenation -/

/-- Folding `eAdd B` over a list of arc costs is monotone in the starting depletion. -/
@[gcongr]
theorem foldl_eAdd_mono {B : ℝ} {x₁ x₂ : WithTop ℝ} (hx : x₁ ≤ x₂) (cs : List ℝ) :
    cs.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c)) x₁ ≤
      cs.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c)) x₂ := by
  induction cs generalizing x₁ x₂ with
  | nil => exact hx
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih (eAdd_mono hx le_rfl)

/-- Folding `eAdd B` over a list of arc costs is at least the ordinary sum `x + cs.sum`. -/
theorem add_sum_le_foldl_eAdd (B : ℝ) (x : WithTop ℝ) (cs : List ℝ) :
    x + WithTop.some cs.sum ≤
      cs.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c)) x := by
  induction cs generalizing x with
  | nil =>
    simp only [List.sum_nil, List.foldl_nil]
    exact le_of_eq (add_zero x)
  | cons c cs ih =>
    simp only [List.sum_cons, List.foldl_cons]
    calc x + WithTop.some (c + cs.sum)
        = (x + WithTop.some c) + WithTop.some cs.sum := by
          rw [WithTop.coe_add, add_assoc]
      _ ≤ eAdd B x (WithTop.some c) + WithTop.some cs.sum :=
          add_le_add (add_le_eAdd B x (WithTop.some c)) le_rfl
      _ ≤ cs.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c))
            (eAdd B x (WithTop.some c)) := ih _

/-- Folding `eAdd B` is antitone in the battery capacity `B`. -/
theorem foldl_eAdd_anti_capacity {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (x : WithTop ℝ) (cs : List ℝ) :
    cs.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B₂ acc (WithTop.some c)) x ≤
      cs.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B₁ acc (WithTop.some c)) x := by
  induction cs generalizing x with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact (foldl_eAdd_mono (eAdd_anti_capacity hB x (WithTop.some c)) cs).trans (ih _)

/-- Folding `eAdd B` over a concatenated walk starts from the energetic cost of the prefix. -/
theorem pathEnergeticCost_append_eq_foldl {V : Type u} (G : WeightedDigraph V) {B : ℝ}
    (hB : 0 ≤ B) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    pathEnergeticCost G B (Walk.append p q) =
      q.arcCosts.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c))
        (pathEnergeticCost G B p) := by
  rw [pathEnergeticCost_eq_foldl G hB (Walk.append p q), Walk.arcCosts_append,
    List.foldl_append, ← pathEnergeticCost_eq_foldl G hB p]

/-- Appending a suffix `q` to a prefix `p` increases energetic cost by at least `walkWeight q`. -/
theorem pathEnergeticCost_add_walkWeight_le_append {V : Type u} (G : WeightedDigraph V)
    {B : ℝ} (hB : 0 ≤ B) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    pathEnergeticCost G B p + WithTop.some (G.walkWeight q) ≤
      pathEnergeticCost G B (Walk.append p q) := by
  rw [pathEnergeticCost_append_eq_foldl G hB p q, walkWeight_eq_sum_arcCosts]
  exact add_sum_le_foldl_eAdd B (pathEnergeticCost G B p) q.arcCosts

/-- Replacing the prefix of a walk with one of no greater energetic cost cannot increase
the energetic cost of the concatenated walk. -/
theorem pathEnergeticCost_append_mono_left {V : Type u} (G : WeightedDigraph V) {B : ℝ}
    (hB : 0 ≤ B) {u v w : V} {p₁ p₂ : G.Walk u v}
    (h : pathEnergeticCost G B p₁ ≤ pathEnergeticCost G B p₂) (q : G.Walk v w) :
    pathEnergeticCost G B (Walk.append p₁ q) ≤ pathEnergeticCost G B (Walk.append p₂ q) := by
  rw [pathEnergeticCost_append_eq_foldl G hB p₁ q, pathEnergeticCost_append_eq_foldl G hB p₂ q]
  exact foldl_eAdd_mono h q.arcCosts

/-- Every suffix of a traversable walk is itself traversable (starting from full charge `B`). -/
theorem isTraversable_right_of_append {V : Type u} {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (h : IsTraversable G B (Walk.append p q)) : IsTraversable G B q := by
  rw [← pathEnergeticCost_lt_top_iff] at h ⊢
  refine lt_of_le_of_lt ?_ h
  rw [pathEnergeticCost_eq_foldl G hB q, pathEnergeticCost_append_eq_foldl G hB p q]
  exact foldl_eAdd_mono (zero_le_pathEnergeticCost G B p) q.arcCosts

/-- Monotonicity of `stepCharge` in the current charge `b`. -/
theorem stepCharge_mono_charge {B c b₁ b₂ bf₁ : ℝ} (hb : b₁ ≤ b₂)
    (h : stepCharge B c (some b₁) = some bf₁) :
    ∃ bf₂, stepCharge B c (some b₂) = some bf₂ ∧ bf₁ ≤ bf₂ := by
  rw [stepCharge_some] at h ⊢
  split_ifs at h with hle
  · simp only [Option.some.injEq] at h
    have hle₂ : c ≤ b₂ := hle.trans hb
    simp only [hle₂, ↓reduceIte]
    exact ⟨min (b₂ - c) B, rfl, h ▸ min_le_min_right B (by linarith)⟩

/-- Monotonicity of `traverseCharge` in the initial charge `b`. -/
theorem traverseCharge_mono_init {V : Type u} (G : WeightedDigraph V) {B b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) {u v : V} (p : G.Walk u v) {bf₁ : ℝ}
    (h : traverseCharge G B b₁ p = some bf₁) :
    ∃ bf₂, traverseCharge G B b₂ p = some bf₂ ∧ bf₁ ≤ bf₂ := by
  induction p using Walk.induction generalizing bf₁ with
  | nil =>
    simp only [traverseCharge_nil, Option.some.injEq] at h
    exact ⟨b₂, traverseCharge_nil G B b₂ u, h ▸ hb⟩
  | snoc p e ih =>
    rw [traverseCharge_snoc] at h ⊢
    cases hp₁ : traverseCharge G B b₁ p with
    | none => simp [hp₁] at h
    | some cur₁ =>
      rw [hp₁] at h
      obtain ⟨cur₂, hp₂, hle⟩ := ih hp₁
      rw [hp₂]
      exact stepCharge_mono_charge hle h

/-- Monotonicity of `stepCharge` in the battery capacity `B`. -/
theorem stepCharge_mono_capacity {B₁ B₂ c b₁ b₂ bf₁ : ℝ} (hB : B₁ ≤ B₂) (hb : b₁ ≤ b₂)
    (h : stepCharge B₁ c (some b₁) = some bf₁) :
    ∃ bf₂, stepCharge B₂ c (some b₂) = some bf₂ ∧ bf₁ ≤ bf₂ := by
  rw [stepCharge_some] at h ⊢
  split_ifs at h with hle
  · simp only [Option.some.injEq] at h
    have hle₂ : c ≤ b₂ := hle.trans hb
    simp only [hle₂, ↓reduceIte]
    exact ⟨min (b₂ - c) B₂, rfl, h ▸ min_le_min (by linarith) hB⟩

/-- Monotonicity of `traverseCharge` in the battery capacity `B`. -/
theorem traverseCharge_mono_capacity {V : Type u} (G : WeightedDigraph V) {B₁ B₂ b : ℝ}
    (hB : B₁ ≤ B₂) {u v : V} (p : G.Walk u v) {bf₁ : ℝ}
    (h : traverseCharge G B₁ b p = some bf₁) :
    ∃ bf₂, traverseCharge G B₂ b p = some bf₂ ∧ bf₁ ≤ bf₂ := by
  induction p using Walk.induction generalizing bf₁ with
  | nil =>
    simp only [traverseCharge_nil, Option.some.injEq] at h
    exact ⟨b, traverseCharge_nil G B₂ b u, h ▸ le_rfl⟩
  | snoc p e ih =>
    rw [traverseCharge_snoc] at h ⊢
    cases hp₁ : traverseCharge G B₁ b p with
    | none => simp [hp₁] at h
    | some cur₁ =>
      rw [hp₁] at h
      obtain ⟨cur₂, hp₂, hle⟩ := ih hp₁
      rw [hp₂]
      exact stepCharge_mono_capacity hB hle h

/-- Traversability from initial charge `b ≤ B` implies traversability from full charge `B`. -/
theorem isTraversable_of_isTraversableFrom {V : Type u} {G : WeightedDigraph V} {B b : ℝ}
    (hbB : b ≤ B) {u v : V} {p : G.Walk u v} (h : IsTraversableFrom G B b p) :
    IsTraversable G B p := by
  rw [isTraversableFrom_iff] at h
  rw [isTraversable_iff]
  obtain ⟨bf₁, hbf₁⟩ := h
  obtain ⟨bf₂, hbf₂, _⟩ := traverseCharge_mono_init G hbB p hbf₁
  exact ⟨bf₂, hbf₂⟩

/-! ### Simple-path shortening and attainment (`main.tex:236`) -/

/-- Two walks in a simple weighted digraph with identical vertex lists are equal. -/
theorem walk_support_injective {V : Type u} {G : WeightedDigraph V} {u v : V} :
    Function.Injective (Walk.support (G := G) (u := u) (v := v)) := by
  have hgen : ∀ {x y : V} (p : G.Walk u x) (q : G.Walk u y),
      p.support = q.support → ∃ h : x = y, h ▸ p = q := by
    intro x y p q h
    have hlen : p.length = q.length := by
      have hs := congrArg List.length h
      simp only [Walk.length_support] at hs
      omega
    induction p using Walk.induction generalizing y with
    | nil =>
      induction q using Walk.induction with
      | nil => exact ⟨rfl, rfl⟩
      | snoc q' h' _ =>
        simp only [Walk.length_nil, Walk.length_snoc] at hlen
        omega
    | @snoc a b p hp ih =>
      induction q using Walk.induction with
      | nil =>
        simp only [Walk.length_nil, Walk.length_snoc] at hlen
        omega
      | @snoc c d q hq _ =>
        simp only [Walk.support_snoc, List.concat_eq_append] at h
        simp only [Walk.length_snoc] at hlen
        have hlen' : p.length = q.length := by omega
        obtain ⟨hsub, hbd⟩ := List.append_inj h (by simp only [Walk.length_support]; omega)
        simp only [List.cons.injEq, and_true] at hbd
        subst hbd
        obtain ⟨hac, hpq⟩ := ih q hsub hlen'
        subst hac
        subst hpq
        exact ⟨rfl, rfl⟩
  intro p q h
  obtain ⟨_, hpq⟩ := hgen p q h
  exact hpq

/-- **Simple-path shortening** (`main.tex:236`): if `G` has no traversable negative cycles,
every `s`-`t` walk can be shortened to a simple `s`-`t` walk of no larger energetic cost. -/
theorem exists_isSimple_walk_le {V : Type u} {G : WeightedDigraph V} {B : ℝ} (hB : 0 ≤ B)
    (hneg : HasNoTraversableNegativeCycles G B) {s t : V} (p : G.Walk s t) :
    ∃ q : G.Walk s t, q.IsSimple ∧ pathEnergeticCost G B q ≤ pathEnergeticCost G B p := by
  induction p using Walk.induction with
  | nil =>
    exact ⟨Walk.nil, Walk.isSimple_nil, le_rfl⟩
  | @snoc v w p h ih =>
    obtain ⟨q, hq, hqp⟩ := ih
    by_cases hw : w ∈ q.support
    · obtain ⟨q₁, q₂, rfl⟩ := Walk.exists_eq_append_of_mem_support q hw
      have hq₁_simple : q₁.IsSimple := by
        rw [Walk.isSimple_iff] at hq ⊢
        rw [Walk.support_append] at hq
        refine hq.sublist ?_
        rw [← Walk.dropLast_support_append q₁]
        exact List.Sublist.append (by rw [Walk.dropLast_support_append])
          (List.singleton_sublist.2 (Walk.start_mem_support q₂))
      refine ⟨q₁, hq₁_simple, ?_⟩
      have hstep : pathEnergeticCost G B ((Walk.append q₁ q₂).snoc h) ≤
          pathEnergeticCost G B (p.snoc h) := by
        rw [pathEnergeticCost_cons G hB _ h, pathEnergeticCost_cons G hB _ h]
        exact eAdd_mono hqp le_rfl
      refine le_trans ?_ hstep
      by_cases htop : pathEnergeticCost G B ((Walk.append q₁ q₂).snoc h) = ⊤
      · rw [htop]; exact le_top
      · have htr : IsTraversable G B (Walk.append q₁ (q₂.snoc h)) := by
          rw [← pathEnergeticCost_lt_top_iff, Walk.append_snoc]
          exact lt_top_iff_ne_top.mpr htop
        have hcyc_tr : IsTraversable G B (q₂.snoc h) :=
          isTraversable_right_of_append hB htr
        have hcyc_nonneg : 0 ≤ G.walkWeight (q₂.snoc h) :=
          (hasNoTraversableNegativeCycles_iff.mp hneg) w (q₂.snoc h) hcyc_tr
        calc pathEnergeticCost G B q₁
            = pathEnergeticCost G B q₁ + (0 : WithTop ℝ) := (add_zero _).symm
          _ ≤ pathEnergeticCost G B q₁ + WithTop.some (G.walkWeight (q₂.snoc h)) :=
              add_le_add le_rfl (WithTop.coe_le_coe.mpr hcyc_nonneg)
          _ ≤ pathEnergeticCost G B (Walk.append q₁ (q₂.snoc h)) :=
              pathEnergeticCost_add_walkWeight_le_append G hB q₁ (q₂.snoc h)
          _ = pathEnergeticCost G B ((Walk.append q₁ q₂).snoc h) := by
              rw [Walk.append_snoc]
    · refine ⟨q.snoc h, Walk.isSimple_snoc_of_not_mem hq hw h, ?_⟩
      rw [pathEnergeticCost_cons G hB q h, pathEnergeticCost_cons G hB p h]
      exact eAdd_mono hqp le_rfl

/-- A graph has no traversable negative cycles iff every traversable simple cycle
(`c.support.dropLast.Nodup`) has non-negative weight. -/
theorem hasNoTraversableNegativeCycles_iff_simple {V : Type u} {G : WeightedDigraph V}
    {B : ℝ} (hB : 0 ≤ B) :
    HasNoTraversableNegativeCycles G B ↔
      ∀ (v : V) (c : G.Walk v v), IsTraversable G B c →
        c.support.dropLast.Nodup → 0 ≤ G.walkWeight c := by
  rw [hasNoTraversableNegativeCycles_iff]
  constructor
  · intro h v c htr _
    exact h v c htr
  · intro hsimple
    suffices ∀ (k : ℕ) (v : V) (c : G.Walk v v), c.length = k → IsTraversable G B c →
        0 ≤ G.walkWeight c by
      intro v c htr
      exact this c.length v c rfl htr
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v c hlen htr
      by_cases hnodup : c.support.dropLast.Nodup
      · exact hsimple v c htr hnodup
      · cases c with
        | nil =>
          change 0 ≤ G.walkWeight (Walk.nil (G := G) (u := v))
          rw [walkWeight_nil]
        | @cons u _ p e =>
          let p' : G.Walk v u := p
          have hlen' : (p'.snoc e.down).length = k := hlen
          have htr' : IsTraversable G B (p'.snoc e.down) := htr
          have hdrop : (p'.snoc e.down).support.dropLast = p'.support := by
            rw [Walk.support_snoc, List.concat_eq_append, List.dropLast_concat]
          change ¬ (p'.snoc e.down).support.dropLast.Nodup at hnodup
          rw [hdrop] at hnodup
          have hrep : ∀ {w : V} (q : G.Walk v w), ¬ q.support.Nodup →
              ∃ (x : V) (p₁ : G.Walk v x) (c₀ : G.Walk x x) (p₂ : G.Walk x w),
                q = Walk.append (Walk.append p₁ c₀) p₂ ∧ 0 < c₀.length := by
            intro w q
            induction q using Walk.induction with
            | nil =>
              intro hnd
              rw [Walk.support_nil] at hnd
              exact absurd (List.nodup_singleton v) hnd
            | @snoc a b p'' h' ihp =>
              intro hnd
              rw [Walk.support_snoc] at hnd
              by_cases hnd' : p''.support.Nodup
              · have hb : b ∈ p''.support := by
                  by_contra hnb
                  exact hnd (hnd'.concat hnb)
                obtain ⟨q₁, q₂, rfl⟩ := Walk.exists_eq_append_of_mem_support p'' hb
                refine ⟨b, q₁, q₂.snoc h', Walk.nil, ?_, by rw [Walk.length_snoc]; omega⟩
                rw [Walk.append_nil, Walk.append_snoc]
              · obtain ⟨x, p₁, c₀, p₂, rfl, hpos⟩ := ihp hnd'
                exact ⟨x, p₁, c₀, p₂.snoc h', by rw [Walk.append_snoc], hpos⟩
          obtain ⟨x, p₁, c₀, p₂, hp'eq, hpos⟩ := hrep p' hnodup
          have htr_eq : IsTraversable G B
              (Walk.append (Walk.append p₁ c₀) (p₂.snoc e.down)) := by
            rw [hp'eq] at htr'
            simpa only [Walk.append_snoc] using htr'
          have htr_c₀ : IsTraversable G B c₀ := by
            have h1 : IsTraversable G B (Walk.append p₁ c₀) := by
              rw [← pathEnergeticCost_lt_top_iff] at htr_eq ⊢
              by_contra htop
              have heq : pathEnergeticCost G B (Walk.append p₁ c₀) = ⊤ :=
                top_unique (not_lt.mp htop)
              rw [pathEnergeticCost_append_eq_foldl G hB (Walk.append p₁ c₀) (p₂.snoc e.down),
                heq] at htr_eq
              have hfold_top : ∀ cs : List ℝ,
                  cs.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c)) ⊤ =
                    ⊤ := by
                intro cs
                induction cs with
                | nil => rfl
                | cons a as ihas => simp only [List.foldl_cons, eAdd_top_left]; exact ihas
              rw [hfold_top] at htr_eq
              exact lt_irrefl _ htr_eq
            exact isTraversable_right_of_append hB h1
          have hc₀_lt : c₀.length < k := by
            rw [← hlen', hp'eq, Walk.length_snoc, Walk.length_append, Walk.length_append]
            omega
          have hc₀_nonneg : 0 ≤ G.walkWeight c₀ := ih c₀.length hc₀_lt x c₀ rfl htr_c₀
          have hshort_le :
              pathEnergeticCost G B (Walk.append p₁ (p₂.snoc e.down)) ≤
                pathEnergeticCost G B (Walk.append (Walk.append p₁ c₀) (p₂.snoc e.down)) := by
            apply pathEnergeticCost_append_mono_left G hB
            calc pathEnergeticCost G B p₁
                = pathEnergeticCost G B p₁ + (0 : WithTop ℝ) := (add_zero _).symm
              _ ≤ pathEnergeticCost G B p₁ + WithTop.some (G.walkWeight c₀) :=
                  add_le_add le_rfl (WithTop.coe_le_coe.mpr hc₀_nonneg)
              _ ≤ pathEnergeticCost G B (Walk.append p₁ c₀) :=
                  pathEnergeticCost_add_walkWeight_le_append G hB p₁ c₀
          have hshort_tr : IsTraversable G B (Walk.append p₁ (p₂.snoc e.down)) := by
            rw [← pathEnergeticCost_lt_top_iff] at htr_eq ⊢
            exact lt_of_le_of_lt hshort_le htr_eq
          have hshort_lt : (Walk.append p₁ (p₂.snoc e.down)).length < k := by
            rw [← hlen', hp'eq, Walk.length_snoc, Walk.length_append, Walk.length_append,
              Walk.length_append, Walk.length_snoc]
            omega
          have hshort_nonneg : 0 ≤ G.walkWeight (Walk.append p₁ (p₂.snoc e.down)) :=
            ih _ hshort_lt v _ rfl hshort_tr
          change 0 ≤ G.walkWeight (p'.snoc e.down)
          rw [hp'eq, walkWeight_snoc, walkWeight_append, walkWeight_append]
          rw [walkWeight_append, walkWeight_snoc] at hshort_nonneg
          linarith

/-- On a finite graph, the type of simple walks between two vertices is finite. -/
theorem finite_simple_walks {V : Type u} [Finite V] (G : WeightedDigraph V) (s t : V) :
    Finite {p : G.Walk s t // p.IsSimple} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hinj : Function.Injective (fun p : {p : G.Walk s t // p.IsSimple} ↦
      (⟨p.1.support, (Walk.isSimple_iff p.1).mp p.2⟩ : {l : List V // l.Nodup})) := by
    intro p q h
    apply Subtype.ext
    exact walk_support_injective (congrArg Subtype.val h)
  exact Finite.of_injective _ hinj

/-- On a finite graph with no traversable negative cycles, every finite `δ_B(s, t)` is
attained by a simple minimum energetic path (hence of length `< |V|`, `main.tex:236, 257`). -/
theorem exists_isSimple_isMinEnergeticPath {V : Type u} [Finite V] {G : WeightedDigraph V}
    {B : ℝ} (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B) {s t : V}
    (hfin : energeticCost G B s t < ⊤) :
    ∃ p : G.Walk s t, p.IsSimple ∧ IsMinEnergeticPath G B p := by
  classical
  have : Finite {p : G.Walk s t // p.IsSimple} := finite_simple_walks G s t
  have : Fintype {p : G.Walk s t // p.IsSimple} := Fintype.ofFinite _
  have hne : Nonempty {p : G.Walk s t // p.IsSimple} := by
    by_contra hempty
    have hall : ∀ p : G.Walk s t, (⊤ : WithTop ℝ) ≤ pathEnergeticCost G B p := by
      intro p
      obtain ⟨q, hq, _⟩ := exists_isSimple_walk_le hB hneg p
      exact absurd ⟨⟨q, hq⟩⟩ hempty
    have htop : (⊤ : WithTop ℝ) ≤ energeticCost G B s t := le_energeticCost G B hall
    exact not_lt.mpr htop hfin
  let S : Finset (WithTop ℝ) :=
    Finset.univ.image fun p : {p : G.Walk s t // p.IsSimple} ↦ pathEnergeticCost G B p.1
  have hSne : S.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨m, hmS, hmmin⟩ := S.exists_min_image id hSne
  obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.mp hmS
  refine ⟨p, hp, (isMinEnergeticPath_iff).mpr ⟨hfin, le_antisymm ?_ (energeticCost_le G B p)⟩⟩
  refine le_energeticCost G B fun r ↦ ?_
  obtain ⟨q, hq, hqr⟩ := exists_isSimple_walk_le hB hneg r
  have hqS : pathEnergeticCost G B q ∈ S :=
    Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩
  exact (hmmin _ hqS).trans hqr

/-! ### Capacity monotonicity, initial-charge reduction, clamping, and standard distances -/

/-- Increasing battery capacity `B` cannot increase energetic costs `δ_{B,b}(s, t)`
(`main.tex:155`). -/
theorem energeticCostFrom_anti_capacity {V : Type u} (G : WeightedDigraph V) {B₁ B₂ b : ℝ}
    (hb0 : 0 ≤ b) (hbB₁ : b ≤ B₁) (hB : B₁ ≤ B₂) (s t : V) :
    energeticCostFrom G B₂ b s t ≤ energeticCostFrom G B₁ b s t := by
  refine le_energeticCostFrom G hb0 hbB₁ fun p ↦ ?_
  refine (energeticCostFrom_le G hb0 (hbB₁.trans hB) p).trans ?_
  cases htr : traverseCharge G B₁ b p with
  | none =>
    rw [pathEnergeticCostFrom_of_none htr]
    exact le_top
  | some bf₁ =>
    obtain ⟨bf₂, htr₂, hle⟩ := traverseCharge_mono_capacity G hB p htr
    rw [pathEnergeticCostFrom_of_traverseCharge htr, pathEnergeticCostFrom_of_traverseCharge htr₂]
    exact WithTop.coe_le_coe.mpr (by linarith)

/-- Increasing battery capacity `B` cannot increase full-battery energetic costs `δ_B(s, t)`
(`main.tex:155`). -/
theorem energeticCost_anti_capacity {V : Type u} (G : WeightedDigraph V) {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (s t : V) :
    energeticCost G B₂ s t ≤ energeticCost G B₁ s t := by
  refine le_energeticCost G B₁ fun p ↦ ?_
  refine (energeticCost_le G B₂ p).trans ?_
  rw [pathEnergeticCost_eq_foldl G (hB₁.trans hB) p, pathEnergeticCost_eq_foldl G hB₁ p]
  exact foldl_eAdd_anti_capacity hB (0 : WithTop ℝ) p.arcCosts

/-- Explicit witness (`main.tex:156`, footnote 1) that increasing the initial charge `b`
can strictly *decrease* `δ_{B,b}(s, t)`: a two-arc mountain crossing `(1, -1)` is
untraversable from `b = 0` (`δ = ∞`) but has cost `0` from `b = 1`. -/
theorem energeticCostFrom_can_decrease_with_init :
    ∃ (G : WeightedDigraph (Fin 3)) (B b₁ b₂ : ℝ),
      0 ≤ b₁ ∧ b₁ < b₂ ∧ b₂ ≤ B ∧ HasNoNegativeCycles G ∧
      energeticCostFrom G B b₂ 0 2 < energeticCostFrom G B b₁ 0 2 := by
  let G : WeightedDigraph (Fin 3) :=
    { toDigraph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
      cost := fun u v ↦ if u = 0 ∧ v = 1 then 1 else -1 }
  have hstep : ∀ {a b : Fin 3}, G.Adj a b → a.val < b.val := by
    intro a b hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hle_val : ∀ {a b : Fin 3} (p : G.Walk a b), a.val ≤ b.val := by
    intro a b p
    induction p using Walk.induction with
    | nil => exact le_rfl
    | snoc p h ih => exact ih.trans (hstep h).le
  refine ⟨G, 2, 0, 1, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hasNoNegativeCycles_iff]
    intro v c
    cases c with
    | nil =>
      change 0 ≤ G.walkWeight (Walk.nil (G := G) (u := v))
      rw [walkWeight_nil]
    | cons p e =>
      have := hle_val p
      have := hstep e.down
      omega
  · have htr1 : traverseCharge G 2 1
        ((Walk.single (G := G) (Or.inl ⟨rfl, rfl⟩)).snoc (Or.inr ⟨rfl, rfl⟩)) = some 1 := by
      rw [traverseCharge_snoc, Walk.single_eq_snoc, traverseCharge_snoc, traverseCharge_nil,
        stepCharge_some]
      have hc1 : G.cost 0 1 = 1 := by simp [G]
      have hc2 : G.cost 1 2 = -1 := by simp [G]
      rw [hc1, hc2]
      simp only [le_refl, ↓reduceIte, sub_self]
      rw [show min (0 : ℝ) 2 = 0 by norm_num, stepCharge_some]
      simp only [show (-1 : ℝ) ≤ 0 by norm_num, ↓reduceIte]
      norm_num
    have h2 : energeticCostFrom G 2 1 0 2 ≤ (0 : ℝ) := by
      refine (energeticCostFrom_le G (by norm_num) (by norm_num)
        ((Walk.single (G := G) (Or.inl ⟨rfl, rfl⟩)).snoc (Or.inr ⟨rfl, rfl⟩))).trans_eq ?_
      rw [pathEnergeticCostFrom_of_traverseCharge htr1, sub_self]
    have h1 : energeticCostFrom G 2 0 0 2 = ⊤ := by
      refine top_unique (le_energeticCostFrom G le_rfl (by norm_num) fun p ↦ ?_)
      have hnone : ∀ {v : Fin 3} (q : G.Walk 0 v), v ≠ 0 → traverseCharge G 2 0 q = none := by
        intro v q hv
        induction q using Walk.induction with
        | nil => exact absurd rfl hv
        | @snoc a b q h ih =>
          rw [traverseCharge_snoc]
          by_cases ha : a = 0
          · subst ha
            have hqnil : q = Walk.nil := by
              cases q with
              | nil => rfl
              | cons q' e' =>
                have := hstep e'.down
                omega
            subst hqnil
            rw [traverseCharge_nil, stepCharge_some]
            rcases h with ⟨_, rfl⟩ | ⟨h0, _⟩
            · have hc1 : G.cost 0 1 = 1 := by simp [G]
              rw [hc1]
              simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte]
            · cases h0
          · rw [ih ha, stepCharge_none]
      rw [pathEnergeticCostFrom_of_none (hnone p (by decide))]
    rw [h1]
    exact lt_of_le_of_lt h2 (WithTop.coe_lt_top 0)

/-- Explicit witness (`main.tex:156`) that increasing the initial charge `b` can strictly
*increase* `δ_{B,b}(s, t)`: on a single downhill arc of cost `-1` with `B = 2`, starting
at `b = 1` gives `δ = -1` whereas starting at `b = 2` caps at `B`, giving `δ = 0`. -/
theorem energeticCostFrom_can_increase_with_init :
    ∃ (G : WeightedDigraph (Fin 2)) (B b₁ b₂ : ℝ),
      0 ≤ b₁ ∧ b₁ < b₂ ∧ b₂ ≤ B ∧ HasNoNegativeCycles G ∧
      energeticCostFrom G B b₁ 0 1 < energeticCostFrom G B b₂ 0 1 := by
  let G : WeightedDigraph (Fin 2) :=
    { toDigraph := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
      cost := fun _ _ ↦ -1 }
  have huniq : ∀ p : G.Walk 0 1, p = Walk.single (G := G) ⟨rfl, rfl⟩ := by
    intro p
    cases p with
    | cons q e =>
      obtain ⟨h0, _⟩ := e.down
      subst h0
      cases q with
      | nil => rfl
      | cons _ e' =>
        obtain ⟨_, h1'⟩ := e'.down
        cases h1'
  have htr1 : traverseCharge G 2 1 (Walk.single (G := G) ⟨rfl, rfl⟩) = some 2 := by
    rw [Walk.single_eq_snoc, traverseCharge_snoc, traverseCharge_nil, stepCharge_some]
    have hc : G.cost 0 1 = -1 := rfl
    rw [hc]
    simp only [show (-1 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    norm_num
  have htr2 : traverseCharge G 2 2 (Walk.single (G := G) ⟨rfl, rfl⟩) = some 2 := by
    rw [Walk.single_eq_snoc, traverseCharge_snoc, traverseCharge_nil, stepCharge_some]
    have hc : G.cost 0 1 = -1 := rfl
    rw [hc]
    simp only [show (-1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
    norm_num
  refine ⟨G, 2, 1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hasNoNegativeCycles_iff]
    intro v c
    cases c with
    | nil =>
      change 0 ≤ G.walkWeight (Walk.nil (G := G) (u := v))
      rw [walkWeight_nil]
    | cons p e =>
      obtain ⟨h0, h1⟩ := e.down
      subst h1
      cases p with
      | nil => cases h0
      | cons _ e' =>
        obtain ⟨_, h1'⟩ := e'.down
        rw [h0] at h1'
        cases h1'
  · have hcost1 : energeticCostFrom G 2 1 0 1 = ((-1 : ℝ) : WithTop ℝ) := by
      refine le_antisymm ?_ (le_energeticCostFrom G (by norm_num) (by norm_num) fun p ↦ ?_)
      · refine (energeticCostFrom_le G (by norm_num) (by norm_num)
          (Walk.single (G := G) ⟨rfl, rfl⟩)).trans_eq ?_
        rw [pathEnergeticCostFrom_of_traverseCharge htr1]
        exact congrArg WithTop.some (by norm_num)
      · rw [huniq p, pathEnergeticCostFrom_of_traverseCharge htr1]
        exact WithTop.coe_le_coe.mpr (by norm_num)
    have hcost2 : energeticCostFrom G 2 2 0 1 = (0 : ℝ) := by
      refine le_antisymm ?_ (le_energeticCostFrom G (by norm_num) le_rfl fun p ↦ ?_)
      · refine (energeticCostFrom_le G (by norm_num) le_rfl
          (Walk.single (G := G) ⟨rfl, rfl⟩)).trans_eq ?_
        rw [pathEnergeticCostFrom_of_traverseCharge htr2, sub_self]
      · rw [huniq p, pathEnergeticCostFrom_of_traverseCharge htr2, sub_self]
    rw [hcost1, hcost2]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- The augmented graph `G'` on `Option V` adding a fresh source `none` (`s'`) and a
single arc `none → some s` of cost `B - b` (`main.tex:196`). -/
@[nolint defsWithUnderscore]
def addInitSource {V : Type u} (G : WeightedDigraph V) (B b : ℝ) (s : V) :
    WeightedDigraph (Option V) where
  toDigraph := ⟨fun u v ↦
    match u, v with
    | none, some w => w = s
    | some u', some v' => G.Adj u' v'
    | _, none => False⟩
  cost u v :=
    match u, v with
    | none, some _ => B - b
    | some u', some v' => G.cost u' v'
    | _, none => 0

/-- Lift a walk in `G` to a walk in `addInitSource G B b s` on `some` vertices. -/
@[nolint defsWithUnderscore]
def liftWalkToInitSource {V : Type u} (G : WeightedDigraph V) (B b : ℝ) (s : V)
    {u : V} : ∀ {v : V}, G.Walk u v → (addInitSource G B b s).Walk (some u) (some v)
  | _, .nil => Walk.nil
  | _, .cons p e => (liftWalkToInitSource G B b s p).snoc e.down

/-- Private helper: arc costs of a lifted walk in `addInitSource` equal the original arc costs. -/
private theorem liftWalkToInitSource_arcCosts {V : Type u} (G : WeightedDigraph V)
    (B b : ℝ) (s : V) {u v : V} (p : G.Walk u v) :
    (liftWalkToInitSource G B b s p).arcCosts = p.arcCosts := by
  induction p using Walk.induction with
  | nil =>
    change (Walk.nil (G := addInitSource G B b s) (u := some u)).arcCosts = _
    rw [Walk.arcCosts_nil, Walk.arcCosts_nil]
  | @snoc x y p h ih =>
    have h' : (addInitSource G B b s).Adj (some x) (some y) := h
    change ((liftWalkToInitSource G B b s p).snoc (G := addInitSource G B b s) h').arcCosts =
      (p.snoc h).arcCosts
    rw [Walk.arcCosts_snoc, Walk.arcCosts_snoc, ih]
    rfl

/-- Private helper: energetic cost of the prepended walk in `addInitSource` equals
`d_{B,b}(p) + (B - b)`. -/
private theorem addInitSource_path_cost {V : Type u} (G : WeightedDigraph V)
    {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) (s : V) {v : V} (p : G.Walk s v) :
    pathEnergeticCost (addInitSource G B b s) B
        (Walk.prepend (G := addInitSource G B b s) (u := none) (v := some s) rfl
          (liftWalkToInitSource G B b s p)) =
      pathEnergeticCostFrom G B b p + WithTop.some (B - b) := by
  have hB : 0 ≤ B := hb0.trans hbB
  have hadj : (addInitSource G B b s).Adj none (some s) := rfl
  rw [pathEnergeticCostFrom_add_deficit_eq_foldl G hB p,
    pathEnergeticCost_eq_foldl (addInitSource G B b s) hB]
  rw [Walk.arcCosts_prepend (G := addInitSource G B b s) hadj (liftWalkToInitSource G B b s p),
    liftWalkToInitSource_arcCosts]
  change List.foldl (fun (acc : WithTop ℝ) (c : ℝ) ↦ eAdd B acc (WithTop.some c))
      (0 : WithTop ℝ) ((B - b) :: p.arcCosts) = _
  rw [List.foldl_cons]
  have h0 : eAdd B (0 : WithTop ℝ) (WithTop.some (B - b)) = WithTop.some (B - b) := by
    change eAdd B ((0 : ℝ) : WithTop ℝ) ((B - b : ℝ) : WithTop ℝ) = _
    rw [eAdd_coe_coe, zero_add]
    exact clamp_coe_of_mem_Icc (by linarith) (by linarith)
  rw [h0]

/-- Private helper: every walk from `none` to `some v` in `addInitSource` lifts a walk in `G`. -/
private theorem unliftWalkFromInitSource {V : Type u} (G : WeightedDigraph V)
    (B b : ℝ) (s : V) {v : V} (q : (addInitSource G B b s).Walk none (some v)) :
    ∃ p : G.Walk s v,
      q = Walk.prepend (G := addInitSource G B b s) (u := none) (v := some s) rfl
        (liftWalkToInitSource G B b s p) := by
  suffices ∀ (y : Option V) (r : (addInitSource G B b s).Walk none y),
      match y with
      | none => r = Walk.nil
      | some v => ∃ p : G.Walk s v,
          r = Walk.prepend (G := addInitSource G B b s) (u := none) (v := some s) rfl
            (liftWalkToInitSource G B b s p) by
    exact this (some v) q
  intro y r
  induction r using Walk.induction with
  | nil => rfl
  | @snoc a c' r h ih =>
    cases c' with
    | none => cases a <;> cases h
    | some v' =>
      cases a with
      | none =>
        subst ih
        have hv' : v' = s := h
        subst hv'
        exact ⟨Walk.nil, rfl⟩
      | some u' =>
        obtain ⟨p, rfl⟩ := ih
        exact ⟨p.snoc h, rfl⟩

/-- **Reduction from `δ_{B,b}(s, t)` to `δ_B(s', t)`** (`main.tex:196`): adding a fresh
source `s'` (`none`) with a single arc `s's` of cost `B - b` gives
`δ_{B,b}(s, t) = δ_B(s', t) - (B - b)` (expressed as `+ (-(B - b))` in `WithTop ℝ`). -/
theorem energeticCostFrom_eq_addInitSource {V : Type u} (G : WeightedDigraph V)
    {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) (s t : V) :
    energeticCostFrom G B b s t =
      energeticCost (addInitSource G B b s) B none (some t) + WithTop.some (-(B - b)) := by
  have hadd_le : ∀ x y : WithTop ℝ,
      x + WithTop.some (B - b) ≤ y ↔ x ≤ y + WithTop.some (-(B - b)) := by
    intro x y
    cases x with
    | top =>
      cases y with
      | top => simp
      | coe r =>
        simp only [WithTop.top_add, top_le_iff]
        rw [← WithTop.coe_add]
        exact ⟨fun h ↦ absurd h WithTop.coe_ne_top, fun h ↦ absurd h WithTop.coe_ne_top⟩
    | coe a =>
      cases y with
      | top => simp
      | coe r =>
        change WithTop.some (a + (B - b)) ≤ WithTop.some r ↔
          WithTop.some a ≤ WithTop.some (r + -(B - b))
        simp only [WithTop.coe_le_coe]
        constructor <;> intro h <;> linarith
  have hle_add : ∀ x y : WithTop ℝ,
      y ≤ x + WithTop.some (B - b) ↔ y + WithTop.some (-(B - b)) ≤ x := by
    intro x y
    cases x with
    | top => simp
    | coe a =>
      cases y with
      | top =>
        simp only [WithTop.top_add, top_le_iff]
        rw [← WithTop.coe_add]
        exact ⟨fun h ↦ absurd h WithTop.coe_ne_top, fun h ↦ absurd h WithTop.coe_ne_top⟩
      | coe r =>
        change WithTop.some r ≤ WithTop.some (a + (B - b)) ↔
          WithTop.some (r + -(B - b)) ≤ WithTop.some a
        simp only [WithTop.coe_le_coe]
        constructor <;> intro h <;> linarith
  refine le_antisymm ?_ ?_
  · refine (hadd_le _ _).mp ?_
    refine le_energeticCost (addInitSource G B b s) B fun q ↦ ?_
    obtain ⟨p, rfl⟩ := unliftWalkFromInitSource G B b s q
    rw [addInitSource_path_cost G hb0 hbB s p]
    exact add_le_add (energeticCostFrom_le G hb0 hbB p) le_rfl
  · refine le_energeticCostFrom G hb0 hbB fun p ↦ ?_
    refine (hle_add _ _).mp ?_
    rw [← addInitSource_path_cost G hb0 hbB s p]
    exact energeticCost_le (addInitSource G B b s) B _

/-- The clamped graph replacing costs `< -B` by `-B` and deleting arcs with cost `> B`
(`main.tex:152`). -/
@[nolint defsWithUnderscore]
noncomputable def clampGraph {V : Type u} (G : WeightedDigraph V) (B : ℝ) :
    WeightedDigraph V where
  toDigraph := ⟨fun u v ↦ G.Adj u v ∧ G.cost u v ≤ B⟩
  cost u v := max (G.cost u v) (-B)

/-- Every walk in `clampGraph G B` corresponds to a walk in `G` with identical
`traverseCharge` (`main.tex:152`). -/
theorem traverseCharge_clampGraph {V : Type u} (G : WeightedDigraph V) {B b : ℝ}
    (hb0 : 0 ≤ b) (hbB : b ≤ B) {u v : V} (p : (clampGraph G B).Walk u v) :
    ∃ q : G.Walk u v, traverseCharge (clampGraph G B) B b p = traverseCharge G B b q := by
  induction p using Walk.induction with
  | nil =>
    exact ⟨Walk.nil, by rw [traverseCharge_nil, traverseCharge_nil]⟩
  | @snoc x y p h ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q.snoc h.1, ?_⟩
    rw [traverseCharge_snoc, traverseCharge_snoc, hq]
    cases htr : traverseCharge G B b q with
    | none => rw [stepCharge_none, stepCharge_none]
    | some cur =>
      have ⟨hcur0, hcurB⟩ := traverseCharge_mem_Icc hb0 hbB htr
      rw [stepCharge_some, stepCharge_some]
      change (if max (G.cost x y) (-B) ≤ cur then some (min (cur - max (G.cost x y) (-B)) B)
          else none) =
        if G.cost x y ≤ cur then some (min (cur - G.cost x y) B) else none
      by_cases hneg : G.cost x y ≤ -B
      · have hmax : max (G.cost x y) (-B) = -B := max_eq_right hneg
        rw [hmax]
        simp only [show -B ≤ cur by linarith, show G.cost x y ≤ cur by linarith, ↓reduceIte]
        rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      · have hmax : max (G.cost x y) (-B) = G.cost x y := max_eq_left (le_of_not_ge hneg)
        rw [hmax]

/-- Conversely, every traversable walk in `G` lifts to `clampGraph G B` with identical
final charge (`main.tex:152`). -/
theorem exists_clampGraph_walk_of_traverseCharge {V : Type u} (G : WeightedDigraph V)
    {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) {u v : V} (p : G.Walk u v) {bf : ℝ}
    (h : traverseCharge G B b p = some bf) :
    ∃ q : (clampGraph G B).Walk u v, traverseCharge (clampGraph G B) B b q = some bf := by
  induction p using Walk.induction generalizing bf with
  | nil =>
    exact ⟨Walk.nil, by rw [traverseCharge_nil]; rw [traverseCharge_nil] at h; exact h⟩
  | @snoc x y p e ih =>
    rw [traverseCharge_snoc] at h
    cases hp : traverseCharge G B b p with
    | none => simp [hp] at h
    | some cur =>
      rw [hp, stepCharge_some] at h
      split_ifs at h with hle
      · have ⟨hcur0, hcurB⟩ := traverseCharge_mem_Icc hb0 hbB hp
        have hcB : G.cost x y ≤ B := hle.trans hcurB
        obtain ⟨q, hq⟩ := ih hp
        have hadj : (clampGraph G B).Adj x y := ⟨e, hcB⟩
        refine ⟨q.snoc (G := clampGraph G B) hadj, ?_⟩
        rw [traverseCharge_snoc, hq, stepCharge_some]
        change (if max (G.cost x y) (-B) ≤ cur then some (min (cur - max (G.cost x y) (-B)) B)
            else none) = some bf
        by_cases hneg : G.cost x y ≤ -B
        · have hmax : max (G.cost x y) (-B) = -B := max_eq_right hneg
          rw [hmax]
          simp only [show -B ≤ cur by linarith, ↓reduceIte]
          rw [min_eq_right (by linarith)] at h ⊢
          exact h
        · have hmax : max (G.cost x y) (-B) = G.cost x y := max_eq_left (le_of_not_ge hneg)
          rw [hmax]
          simp only [hle, ↓reduceIte]
          exact h

/-- Clamping arc costs to `[-B, B]` and removing arcs of cost `> B` preserves all
energetic costs `δ_{B,b}(s, t)` (`main.tex:152`). -/
theorem energeticCostFrom_clampGraph {V : Type u} (G : WeightedDigraph V) {B b : ℝ}
    (hb0 : 0 ≤ b) (hbB : b ≤ B) (s t : V) :
    energeticCostFrom (clampGraph G B) B b s t = energeticCostFrom G B b s t := by
  refine le_antisymm ?_ ?_
  · refine le_energeticCostFrom G hb0 hbB fun p ↦ ?_
    cases htr : traverseCharge G B b p with
    | none =>
      rw [pathEnergeticCostFrom_of_none htr]
      exact le_top
    | some bf =>
      obtain ⟨q, hq⟩ := exists_clampGraph_walk_of_traverseCharge G hb0 hbB p htr
      refine (energeticCostFrom_le (clampGraph G B) hb0 hbB q).trans_eq ?_
      rw [pathEnergeticCostFrom_of_traverseCharge hq, pathEnergeticCostFrom_of_traverseCharge htr]
  · refine le_energeticCostFrom (clampGraph G B) hb0 hbB fun p ↦ ?_
    obtain ⟨q, hq⟩ := traverseCharge_clampGraph G hb0 hbB p
    refine (energeticCostFrom_le G hb0 hbB q).trans_eq ?_
    cases htr : traverseCharge G B b q with
    | none =>
      rw [htr] at hq
      rw [pathEnergeticCostFrom_of_none hq, pathEnergeticCostFrom_of_none htr]
    | some bf =>
      rw [htr] at hq
      rw [pathEnergeticCostFrom_of_traverseCharge hq, pathEnergeticCostFrom_of_traverseCharge htr]

/-! ### Comparison with standard shortest paths (`main.tex:160`) -/

/-- Standard shortest-path distance `δ(s, t)` in `G` (as an infimum in `WithTop ℝ`). -/
@[nolint defsWithUnderscore]
noncomputable def stdDist {V : Type u} (G : WeightedDigraph V) (s t : V) : WithTop ℝ :=
  sInf (Set.range fun p : G.Walk s t ↦ (G.walkWeight p : WithTop ℝ))

/-- Along any walk, `walkWeight p ≤ pathEnergeticCostFrom G B b p` (`main.tex:160`). -/
theorem walkWeight_le_pathEnergeticCostFrom {V : Type u} (G : WeightedDigraph V)
    {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) {u v : V} (p : G.Walk u v) :
    (G.walkWeight p : WithTop ℝ) ≤ pathEnergeticCostFrom G B b p := by
  have hB : 0 ≤ B := hb0.trans hbB
  have h1 := pathEnergeticCostFrom_add_deficit_eq_foldl G (b := b) hB p
  have h2 := add_sum_le_foldl_eAdd B (WithTop.some (B - b)) p.arcCosts
  rw [← h1, ← walkWeight_eq_sum_arcCosts] at h2
  cases hcost : pathEnergeticCostFrom G B b p with
  | top => exact le_top
  | coe r =>
    rw [hcost] at h2
    have h2' : B - b + G.walkWeight p ≤ r + (B - b) := by
      simpa only [← WithTop.coe_add, WithTop.coe_le_coe] using h2
    exact WithTop.coe_le_coe.mpr (by linarith)

/-- Standard distance never exceeds energetic cost: `δ(s, t) ≤ δ_{B,b}(s, t)` when the
walk weights from `s` to `t` are bounded below (`main.tex:160`). -/
theorem stdDist_le_energeticCostFrom {V : Type u} (G : WeightedDigraph V) {B b : ℝ}
    (hb0 : 0 ≤ b) (hbB : b ≤ B) {s t : V}
    (hbdd : BddBelow (Set.range fun p : G.Walk s t ↦ (G.walkWeight p : WithTop ℝ))) :
    stdDist G s t ≤ energeticCostFrom G B b s t := by
  refine le_energeticCostFrom G hb0 hbB fun p ↦ ?_
  have hle : stdDist G s t ≤ (G.walkWeight p : WithTop ℝ) :=
    (WithTop.isGLB_sInf' hbdd).1 ⟨p, rfl⟩
  exact hle.trans (walkWeight_le_pathEnergeticCostFrom G hb0 hbB p)

/-- Every prefix of a walk `p` has weight in `[lo, hi]` (`main.tex:160`). -/
@[nolint defsWithUnderscore]
def Walk.PrefixWeightsIn {V : Type u} (G : WeightedDigraph V) (lo hi : ℝ) {u v : V}
    (p : G.Walk u v) : Prop :=
  ∀ (w : V) (p₁ : G.Walk u w) (p₂ : G.Walk w v),
    p = Walk.append p₁ p₂ → lo ≤ G.walkWeight p₁ ∧ G.walkWeight p₁ ≤ hi

/-- Exact characterization of when `pathEnergeticCostFrom G B b p = walkWeight p`
(`main.tex:160`). -/
theorem pathEnergeticCostFrom_eq_walkWeight_iff {V : Type u} (G : WeightedDigraph V)
    {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) {u v : V} (p : G.Walk u v) :
    pathEnergeticCostFrom G B b p = (G.walkWeight p : WithTop ℝ) ↔
      Walk.PrefixWeightsIn G (b - B) b p := by
  constructor
  · intro heq w p₁ p₂ hpq
    subst hpq
    cases hp₁ : traverseCharge G B b p₁ with
    | none =>
      have hnone : traverseCharge G B b (Walk.append p₁ p₂) = none := by
        rw [traverseCharge_append, hp₁]; rfl
      rw [pathEnergeticCostFrom_of_none hnone] at heq
      exact absurd heq WithTop.top_ne_coe
    | some b₁ =>
      cases hp₂ : traverseCharge G B b₁ p₂ with
      | none =>
        have hnone : traverseCharge G B b (Walk.append p₁ p₂) = none := by
          rw [traverseCharge_append, hp₁, Option.bind_some, hp₂]
        rw [pathEnergeticCostFrom_of_none hnone] at heq
        exact absurd heq WithTop.top_ne_coe
      | some b₂ =>
        have htot_tr : traverseCharge G B b (Walk.append p₁ p₂) = some b₂ := by
          rw [traverseCharge_append, hp₁, Option.bind_some, hp₂]
        rw [pathEnergeticCostFrom_of_traverseCharge htot_tr] at heq
        have hb₁_mem := traverseCharge_mem_Icc hb0 hbB hp₁
        have h1 : G.walkWeight p₁ ≤ b - b₁ := by
          have := walkWeight_le_pathEnergeticCostFrom G hb0 hbB p₁
          rw [pathEnergeticCostFrom_of_traverseCharge hp₁] at this
          exact WithTop.coe_le_coe.mp this
        have h2 : G.walkWeight p₂ ≤ b₁ - b₂ := by
          have := walkWeight_le_pathEnergeticCostFrom G hb₁_mem.1 hb₁_mem.2 p₂
          rw [pathEnergeticCostFrom_of_traverseCharge hp₂] at this
          exact WithTop.coe_le_coe.mp this
        have htot : b - b₂ = G.walkWeight p₁ + G.walkWeight p₂ := by
          rw [← walkWeight_append]
          exact WithTop.coe_eq_coe.mp heq
        have hwp₁ : G.walkWeight p₁ = b - b₁ := by linarith
        constructor <;> linarith [hb₁_mem.1, hb₁_mem.2]
  · intro hpref
    have htr : ∀ {x : V} (q : G.Walk u x), Walk.PrefixWeightsIn G (b - B) b q →
        traverseCharge G B b q = some (b - G.walkWeight q) := by
      intro x q hq
      induction q using Walk.induction with
      | nil => simp
      | @snoc a c q e ih =>
        have hq' : Walk.PrefixWeightsIn G (b - B) b q := by
          intro w p₁ p₂ hp
          exact hq w p₁ (p₂.snoc e) (by rw [Walk.append_snoc, ← hp])
        have hfull := hq c (q.snoc e) Walk.nil (by rw [Walk.append_nil])
        rw [traverseCharge_snoc, ih hq', stepCharge_some]
        rw [walkWeight_snoc] at hfull ⊢
        simp only [show G.cost a c ≤ b - G.walkWeight q by linarith [hfull.2], ↓reduceIte]
        congr 1
        rw [min_eq_left (by linarith [hfull.1])]
        ring
    rw [pathEnergeticCostFrom_of_traverseCharge (htr p hpref)]
    exact congrArg WithTop.some (by ring)

/-- In a graph with no negative cycles, every `s`-`t` walk can be shortened to a simple
walk of no larger standard additive weight. -/
theorem exists_isSimple_walk_weight_le {V : Type u} {G : WeightedDigraph V}
    (hneg : HasNoNegativeCycles G) {s t : V} (p : G.Walk s t) :
    ∃ q : G.Walk s t, q.IsSimple ∧ G.walkWeight q ≤ G.walkWeight p := by
  induction p using Walk.induction with
  | nil => exact ⟨Walk.nil, Walk.isSimple_nil, le_rfl⟩
  | @snoc v w p h ih =>
    obtain ⟨q, hq, hqp⟩ := ih
    by_cases hw : w ∈ q.support
    · obtain ⟨q₁, q₂, rfl⟩ := Walk.exists_eq_append_of_mem_support q hw
      have hq₁_simple : q₁.IsSimple := by
        rw [Walk.isSimple_iff] at hq ⊢
        rw [Walk.support_append] at hq
        refine hq.sublist ?_
        rw [← Walk.dropLast_support_append q₁]
        exact List.Sublist.append (by rw [Walk.dropLast_support_append])
          (List.singleton_sublist.2 (Walk.start_mem_support q₂))
      have hcyc : 0 ≤ G.walkWeight (q₂.snoc h) := (hasNoNegativeCycles_iff.mp hneg) w (q₂.snoc h)
      rw [walkWeight_snoc] at hcyc ⊢
      rw [walkWeight_append] at hqp
      exact ⟨q₁, hq₁_simple, by linarith⟩
    · refine ⟨q.snoc h, Walk.isSimple_snoc_of_not_mem hq hw h, ?_⟩
      rw [walkWeight_snoc, walkWeight_snoc]
      linarith

/-- On a finite graph with no negative cycles, any finite `stdDist G s t` is attained by
a simple shortest path. -/
theorem exists_isSimple_stdDist {V : Type u} [Finite V] {G : WeightedDigraph V}
    (hneg : HasNoNegativeCycles G) {s t : V} (hfin : stdDist G s t < ⊤) :
    ∃ p : G.Walk s t, p.IsSimple ∧ (G.walkWeight p : WithTop ℝ) = stdDist G s t := by
  classical
  have : Finite {p : G.Walk s t // p.IsSimple} := finite_simple_walks G s t
  have : Fintype {p : G.Walk s t // p.IsSimple} := Fintype.ofFinite _
  have hne : Nonempty {p : G.Walk s t // p.IsSimple} := by
    by_contra hempty
    have hrange_empty : (Set.range fun p : G.Walk s t ↦ (G.walkWeight p : WithTop ℝ)) = ∅ := by
      ext x
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro p
      obtain ⟨q, hq, _⟩ := exists_isSimple_walk_weight_le hneg p
      exact absurd ⟨⟨q, hq⟩⟩ hempty
    unfold stdDist at hfin
    rw [hrange_empty, WithTop.sInf_empty] at hfin
    exact lt_irrefl _ hfin
  let S : Finset (WithTop ℝ) :=
    Finset.univ.image fun p : {p : G.Walk s t // p.IsSimple} ↦ (G.walkWeight p.1 : WithTop ℝ)
  have hSne : S.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨m, hmS, hmmin⟩ := S.exists_min_image id hSne
  obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.mp hmS
  have hbdd : BddBelow (Set.range fun r : G.Walk s t ↦ (G.walkWeight r : WithTop ℝ)) := by
    refine ⟨(G.walkWeight p : WithTop ℝ), ?_⟩
    rintro _ ⟨r, rfl⟩
    obtain ⟨q, hq, hqr⟩ := exists_isSimple_walk_weight_le hneg r
    have hqS : (G.walkWeight q : WithTop ℝ) ∈ S :=
      Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩
    exact (hmmin _ hqS).trans (WithTop.coe_le_coe.mpr hqr)
  refine ⟨p, hp, le_antisymm ?_ ((WithTop.isGLB_sInf' hbdd).1 ⟨p, rfl⟩)⟩
  refine (WithTop.isGLB_sInf' hbdd).2 ?_
  rintro _ ⟨r, rfl⟩
  obtain ⟨q, hq, hqr⟩ := exists_isSimple_walk_weight_le hneg r
  have hqS : (G.walkWeight q : WithTop ℝ) ∈ S :=
    Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩
  exact (hmmin _ hqS).trans (WithTop.coe_le_coe.mpr hqr)

/-- If all arc costs are non-negative on a finite graph, then `δ_{B,b}(s, t) = δ(s, t)`
whenever `δ(s, t) ≤ b ≤ B`, and `δ_{B,b}(s, t) = ⊤` otherwise (`main.tex:160`). -/
theorem energeticCostFrom_of_nonneg {V : Type u} [Finite V] {G : WeightedDigraph V}
    (hnn : ∀ u v : V, G.Adj u v → 0 ≤ G.cost u v) {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B)
    (s t : V) :
    energeticCostFrom G B b s t =
      if stdDist G s t ≤ (b : WithTop ℝ) then stdDist G s t else ⊤ := by
  have hwalk_nn : ∀ {x y : V} (p : G.Walk x y), 0 ≤ G.walkWeight p := by
    intro x y p
    induction p using Walk.induction with
    | nil => simp
    | snoc p h ih =>
      rw [walkWeight_snoc]
      linarith [hnn _ _ h]
  have hneg : HasNoNegativeCycles G := hasNoNegativeCycles_iff.mpr fun _ c ↦ hwalk_nn c
  have hbdd : BddBelow (Set.range fun p : G.Walk s t ↦ (G.walkWeight p : WithTop ℝ)) :=
    ⟨(0 : WithTop ℝ), by rintro _ ⟨p, rfl⟩; exact WithTop.coe_le_coe.mpr (hwalk_nn p)⟩
  have hpath_eq : ∀ p : G.Walk s t,
      pathEnergeticCostFrom G B b p =
        if G.walkWeight p ≤ b then (G.walkWeight p : WithTop ℝ) else ⊤ := by
    intro p
    split_ifs with hle
    · rw [pathEnergeticCostFrom_eq_walkWeight_iff G hb0 hbB p]
      intro w p₁ p₂ hp
      have htot : G.walkWeight p = G.walkWeight p₁ + G.walkWeight p₂ := by
        rw [hp, walkWeight_append]
      constructor <;> linarith [hwalk_nn p₁, hwalk_nn p₂]
    · by_contra hne
      have htr : IsTraversableFrom G B b p :=
        pathEnergeticCostFrom_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne)
      obtain ⟨bf, hbf⟩ := isTraversableFrom_iff.mp htr
      have ⟨hbf0, _⟩ := traverseCharge_mem_Icc hb0 hbB hbf
      have hle' := walkWeight_le_pathEnergeticCostFrom G hb0 hbB p
      rw [pathEnergeticCostFrom_of_traverseCharge hbf] at hle'
      have hle'' := WithTop.coe_le_coe.mp hle'
      linarith
  split_ifs with hdist
  · refine le_antisymm ?_ (stdDist_le_energeticCostFrom G hb0 hbB hbdd)
    have hfin : stdDist G s t < ⊤ := lt_of_le_of_lt hdist (WithTop.coe_lt_top b)
    obtain ⟨p, -, hp⟩ := exists_isSimple_stdDist hneg hfin
    have hpb : G.walkWeight p ≤ b := WithTop.coe_le_coe.mp (hp.trans_le hdist)
    calc energeticCostFrom G B b s t
        ≤ pathEnergeticCostFrom G B b p := energeticCostFrom_le G hb0 hbB p
      _ = (G.walkWeight p : WithTop ℝ) := by rw [hpath_eq p]; simp only [hpb, ↓reduceIte]
      _ = stdDist G s t := hp
  · refine top_unique (le_energeticCostFrom G hb0 hbB fun p ↦ ?_)
    rw [hpath_eq p]
    split_ifs with hle
    · exfalso
      exact hdist (((WithTop.isGLB_sInf' hbdd).1 ⟨p, rfl⟩).trans (WithTop.coe_le_coe.mpr hle))
    · exact le_rfl

/-- **General shortest-path characterization (`main.tex:160`)**: on a finite graph with no
negative cycles and `δ(s, t) < ∞`, we have `δ_{B,b}(s, t) = δ(s, t)` if and only if there
exists a shortest `s`-`t` path `P` whose every prefix length lies in `[b - B, b]`. -/
theorem energeticCostFrom_eq_stdDist_iff {V : Type u} [Finite V] {G : WeightedDigraph V}
    (hneg : HasNoNegativeCycles G) {B b : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B) {s t : V}
    (hfin : stdDist G s t < ⊤) :
    energeticCostFrom G B b s t = stdDist G s t ↔
      ∃ p : G.Walk s t, (G.walkWeight p : WithTop ℝ) = stdDist G s t ∧
        Walk.PrefixWeightsIn G (b - B) b p := by
  classical
  have hB : 0 ≤ B := hb0.trans hbB
  have : Finite {r : G.Walk s t // r.IsSimple} := finite_simple_walks G s t
  have : Fintype {r : G.Walk s t // r.IsSimple} := Fintype.ofFinite _
  obtain ⟨p₀, hp₀_simple, _⟩ := exists_isSimple_stdDist hneg hfin
  have : Nonempty {r : G.Walk s t // r.IsSimple} := ⟨⟨p₀, hp₀_simple⟩⟩
  let S : Finset (WithTop ℝ) :=
    Finset.univ.image fun r : {r : G.Walk s t // r.IsSimple} ↦ (G.walkWeight r.1 : WithTop ℝ)
  obtain ⟨m, -, hmmin⟩ := S.exists_min_image id (Finset.univ_nonempty.image _)
  have hbdd : BddBelow (Set.range fun r : G.Walk s t ↦ (G.walkWeight r : WithTop ℝ)) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨r, rfl⟩
    obtain ⟨r', hr', hrr'⟩ := exists_isSimple_walk_weight_le hneg r
    exact (hmmin _ (Finset.mem_image.mpr ⟨⟨r', hr'⟩, Finset.mem_univ _, rfl⟩)).trans
      (WithTop.coe_le_coe.mpr hrr')
  constructor
  · intro heq
    have hneg_ext : HasNoTraversableNegativeCycles (addInitSource G B b s) B := by
      rw [hasNoTraversableNegativeCycles_iff]
      intro v c _
      cases v with
      | none =>
        cases c with
        | nil =>
          change 0 ≤ (addInitSource G B b s).walkWeight (Walk.nil (G := addInitSource G B b s))
          rw [walkWeight_nil]
        | @cons a _ _ e => cases a <;> cases e.down
      | some v' =>
        have hlift : ∀ {y : Option V} (q : (addInitSource G B b s).Walk (some v') y),
            ∃ y' : V, ∃ _ : y = some y', ∃ q' : G.Walk v' y',
              (addInitSource G B b s).walkWeight q = G.walkWeight q' := by
          intro y q
          induction q using Walk.induction with
          | nil => exact ⟨v', rfl, Walk.nil, by simp⟩
          | @snoc a c' q e ih =>
            obtain ⟨a', rfl, q', hq'⟩ := ih
            cases c' with
            | none => cases e
            | some c'' =>
              have e' : G.Adj a' c'' := e
              refine ⟨c'', rfl, q'.snoc e', ?_⟩
              rw [walkWeight_snoc, walkWeight_snoc, hq']
              rfl
        obtain ⟨y', hy', c', hc'⟩ := hlift c
        cases hy'
        rw [hc']
        exact (hasNoNegativeCycles_iff.mp hneg) v' c'
    have hfin_ext : energeticCost (addInitSource G B b s) B none (some t) < ⊤ := by
      have hred := energeticCostFrom_eq_addInitSource G hb0 hbB s t
      rw [heq] at hred
      by_contra htop
      have h1 : energeticCost (addInitSource G B b s) B none (some t) = ⊤ :=
        top_unique (not_lt.mp htop)
      rw [h1, WithTop.top_add] at hred
      exact absurd hred (ne_of_lt hfin)
    obtain ⟨q, -, hqmin⟩ := exists_isSimple_isMinEnergeticPath hB hneg_ext hfin_ext
    obtain ⟨p, rfl⟩ := unliftWalkFromInitSource G B b s q
    have hcost_p : pathEnergeticCostFrom G B b p = stdDist G s t := by
      have hred := energeticCostFrom_eq_addInitSource G hb0 hbB s t
      have hlift_eq := addInitSource_path_cost G hb0 hbB s p
      have hqeq := (isMinEnergeticPath_iff.mp hqmin).2
      rw [hlift_eq] at hqeq
      have h2 : pathEnergeticCostFrom G B b p + WithTop.some (B - b) + WithTop.some (-(B - b)) =
          stdDist G s t := by
        rw [hqeq, ← hred, heq]
      cases hcp : pathEnergeticCostFrom G B b p with
      | top =>
        rw [hcp] at h2
        simp at h2
        exact absurd h2.symm (ne_of_lt hfin)
      | coe r =>
        rw [hcp] at h2
        rw [← h2, add_assoc, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, add_zero]
    have hwp_eq : (G.walkWeight p : WithTop ℝ) = stdDist G s t := by
      refine le_antisymm ?_ ((WithTop.isGLB_sInf' hbdd).1 ⟨p, rfl⟩)
      rw [← hcost_p]
      exact walkWeight_le_pathEnergeticCostFrom G hb0 hbB p
    refine ⟨p, hwp_eq, ?_⟩
    exact (pathEnergeticCostFrom_eq_walkWeight_iff G hb0 hbB p).mp (hcost_p.trans hwp_eq.symm)
  · rintro ⟨p, hwp, hpref⟩
    refine le_antisymm ?_ (stdDist_le_energeticCostFrom G hb0 hbB hbdd)
    calc energeticCostFrom G B b s t
        ≤ pathEnergeticCostFrom G B b p := energeticCostFrom_le G hb0 hbB p
      _ = (G.walkWeight p : WithTop ℝ) :=
          (pathEnergeticCostFrom_eq_walkWeight_iff G hb0 hbB p).mpr hpref
      _ = stdDist G s t := hwp

/-! ### Non-existence of single-target minimum energetic path trees (Figure 1) -/

/-- The 5-vertex DAG from Figure 1 (`main.tex:242-250`) with vertices
`0 = s`, `1 = a`, `2 = b`, `3 = c`, `4 = t` and arc costs `c(s,a)=1`, `c(s,b)=1`,
`c(a,b)=2`, `c(b,c)=-2`, `c(c,t)=3`, `c(b,t)=2`. -/
@[nolint defsWithUnderscore]
def figureOneGraph : WeightedDigraph (Fin 5) where
  toDigraph := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 2 ∧ v = 4)⟩
  cost u v :=
    if u = 0 ∧ v = 1 then 1
    else if u = 0 ∧ v = 2 then 1
    else if u = 1 ∧ v = 2 then 2
    else if u = 2 ∧ v = 3 then -2
    else if u = 3 ∧ v = 4 then 3
    else if u = 2 ∧ v = 4 then 2
    else 0

/-- `figureOneGraph` is acyclic and hence has no negative cycles. -/
theorem figureOneGraph_hasNoNegativeCycles : HasNoNegativeCycles figureOneGraph := by
  have hstep : ∀ {a b : Fin 5}, figureOneGraph.Adj a b → a.val < b.val := by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  have hle : ∀ {a b : Fin 5} (p : figureOneGraph.Walk a b), a.val ≤ b.val := by
    intro a b p
    induction p using Walk.induction with
    | nil => exact le_rfl
    | snoc p h ih => exact ih.trans (hstep h).le
  rw [hasNoNegativeCycles_iff]
  intro v c
  cases c with
  | nil =>
    change 0 ≤ figureOneGraph.walkWeight (Walk.nil (G := figureOneGraph) (u := v))
    rw [walkWeight_nil]
  | cons p e =>
    have := hle p
    have := hstep e.down
    omega

/-- **Figure 1 (`main.tex:164, 240, 247`)**: for every `B ≥ 3`,
there is no spanning in-arborescence `T ≤ figureOneGraph.toDigraph` rooted at `t = 4`
such that the unique path in `T` from every vertex to `t` is a minimum energetic path. -/
theorem no_single_target_min_energetic_tree {B : ℝ} (hB : 3 ≤ B) :
    ¬ ∃ T : Digraph (Fin 5), T ≤ figureOneGraph.toDigraph ∧ T.IsInArborescence 4 ∧
      ∀ v : Fin 5, ∃ p : figureOneGraph.Walk v 4,
        (∀ x y : Fin 5, (∃ (q₁ : figureOneGraph.Walk v x) (q₂ : figureOneGraph.Walk y 4)
          (h : figureOneGraph.Adj x y), p = Walk.append (q₁.snoc h) q₂) → T.Adj x y) ∧
        IsMinEnergeticPath figureOneGraph B p := by
  have hB0 : 0 ≤ B := by linarith
  have hstep : ∀ {a b : Fin 5}, figureOneGraph.Adj a b → a.val < b.val := by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  have hle : ∀ {a b : Fin 5} (p : figureOneGraph.Walk a b), a.val ≤ b.val := by
    intro a b p
    induction p using Walk.induction with
    | nil => exact le_rfl
    | snoc p h ih => exact ih.trans (hstep h).le
  have h_bt : figureOneGraph.Adj 2 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have h_bc : figureOneGraph.Adj 2 3 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h_ct : figureOneGraph.Adj 3 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h_ab : figureOneGraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hcost_bt : pathEnergeticCost figureOneGraph B (Walk.single h_bt) = (2 : ℝ) := by
    rw [pathEnergeticCost_single _ hB0 h_bt]
    have hc : figureOneGraph.cost 2 4 = 2 := by simp [figureOneGraph]
    rw [hc, eAdd_zero_coe]
    exact clamp_coe_of_mem_Icc (by norm_num) (by linarith)
  have hcost_bct : pathEnergeticCost figureOneGraph B ((Walk.single h_bc).snoc h_ct) = (3 : ℝ) := by
    rw [pathEnergeticCost_cons _ hB0 _ h_ct, pathEnergeticCost_single _ hB0 h_bc]
    have hc1 : figureOneGraph.cost 2 3 = -2 := by simp [figureOneGraph]
    have hc2 : figureOneGraph.cost 3 4 = 3 := by simp [figureOneGraph]
    rw [hc1, hc2, eAdd_zero_coe, clamp_coe_of_neg (by norm_num),
      eAdd_coe_coe, zero_add]
    exact clamp_coe_of_mem_Icc (by norm_num) hB
  have hcost_abct :
      pathEnergeticCost figureOneGraph B (((Walk.single h_ab).snoc h_bc).snoc h_ct) = (3 : ℝ) := by
    rw [pathEnergeticCost_cons _ hB0 _ h_ct, pathEnergeticCost_cons _ hB0 _ h_bc,
      pathEnergeticCost_single _ hB0 h_ab]
    have hc0 : figureOneGraph.cost 1 2 = 2 := by simp [figureOneGraph]
    have hc1 : figureOneGraph.cost 2 3 = -2 := by simp [figureOneGraph]
    have hc2 : figureOneGraph.cost 3 4 = 3 := by simp [figureOneGraph]
    rw [hc0, hc1, hc2, eAdd_zero_coe, clamp_coe_of_mem_Icc (by norm_num) (by linarith),
      eAdd_coe_coe, add_neg_cancel, clamp_coe_of_mem_Icc le_rfl hB0, eAdd_coe_coe, zero_add]
    exact clamp_coe_of_mem_Icc (by norm_num) hB
  have hcost_abt_gt : ((3 : ℝ) : WithTop ℝ) <
      pathEnergeticCost figureOneGraph B ((Walk.single h_ab).snoc h_bt) := by
    rw [pathEnergeticCost_cons _ hB0 _ h_bt, pathEnergeticCost_single _ hB0 h_ab]
    have hc0 : figureOneGraph.cost 1 2 = 2 := by simp [figureOneGraph]
    have hc1 : figureOneGraph.cost 2 4 = 2 := by simp [figureOneGraph]
    rw [hc0, hc1, eAdd_zero_coe, clamp_coe_of_mem_Icc (by norm_num) (by linarith),
      eAdd_coe_coe]
    have h4 : (2 : ℝ) + 2 = 4 := by norm_num
    rw [h4]
    by_cases hB4 : 4 ≤ B
    · rw [clamp_coe_of_mem_Icc (by norm_num) hB4]
      exact WithTop.coe_lt_coe.mpr (by norm_num)
    · rw [clamp_coe_of_gt hB0 (lt_of_not_ge hB4)]
      exact WithTop.coe_lt_top 3
  have hwalks_24 : ∀ p : figureOneGraph.Walk 2 4,
      p = Walk.single h_bt ∨ p = (Walk.single h_bc).snoc h_ct := by
    intro p
    cases p with
    | cons p₁ e₁ =>
      rcases e₁.down with ⟨h0, h4⟩ | ⟨h0, h4⟩ | ⟨h0, h4⟩ | ⟨h0, h4⟩ | ⟨h0, h4⟩ | ⟨h0, h4⟩
      · cases h4
      · cases h4
      · cases h4
      · cases h4
      · subst h0
        cases p₁ with
        | cons p₂ e₂ =>
          rcases e₂.down with ⟨h0', h3⟩ | ⟨h0', h3⟩ | ⟨h0', h3⟩ | ⟨h0', h3⟩ | ⟨h0', h3⟩ | ⟨h0', h3⟩
          · cases h3
          · cases h3
          · cases h3
          · subst h0'
            cases p₂ with
            | nil => exact Or.inr rfl
            | cons p₃ e₃ => have := hle p₃; have := hstep e₃.down; omega
          · cases h3
          · cases h3
      · subst h0
        cases p₁ with
        | nil => exact Or.inl rfl
        | cons p₂ e₂ => have := hle p₂; have := hstep e₂.down; omega
  have hwalks_14 : ∀ p : figureOneGraph.Walk 1 4,
      p = (Walk.single h_ab).snoc h_bt ∨ p = ((Walk.single h_ab).snoc h_bc).snoc h_ct := by
    intro p
    cases p with
    | cons p₁ e₁ =>
      rcases e₁.down with ⟨h0, h4⟩ | ⟨h0, h4⟩ | ⟨h0, h4⟩ | ⟨h0, h4⟩ | ⟨h0, h4⟩ | ⟨h0, h4⟩
      · cases h4
      · cases h4
      · cases h4
      · cases h4
      · subst h0
        cases p₁ with
        | cons p₂ e₂ =>
          rcases e₂.down with ⟨h0', h3⟩ | ⟨h0', h3⟩ | ⟨h0', h3⟩ | ⟨h0', h3⟩ | ⟨h0', h3⟩ | ⟨h0', h3⟩
          · cases h3
          · cases h3
          · cases h3
          · subst h0'
            cases p₂ with
            | cons p₃ e₃ =>
              rcases e₃.down with
                ⟨h0'', h2⟩ | ⟨h0'', h2⟩ | ⟨h0'', h2⟩ | ⟨h0'', h2⟩ | ⟨h0'', h2⟩ | ⟨h0'', h2⟩
              · cases h2
              · subst h0''; have := hle p₃; omega
              · subst h0''
                cases p₃ with
                | nil => exact Or.inr rfl
                | cons p₄ e₄ => have := hle p₄; have := hstep e₄.down; omega
              · cases h2
              · cases h2
              · cases h2
          · cases h3
          · cases h3
      · subst h0
        cases p₁ with
        | cons p₂ e₂ =>
          rcases e₂.down with ⟨h0', h2⟩ | ⟨h0', h2⟩ | ⟨h0', h2⟩ | ⟨h0', h2⟩ | ⟨h0', h2⟩ | ⟨h0', h2⟩
          · cases h2
          · subst h0'; have := hle p₂; omega
          · subst h0'
            cases p₂ with
            | nil => exact Or.inl rfl
            | cons p₃ e₃ => have := hle p₃; have := hstep e₃.down; omega
          · cases h2
          · cases h2
          · cases h2
  rintro ⟨T, _, hArb, hpaths⟩
  obtain ⟨p₂, hp₂T, hp₂min⟩ := hpaths 2
  obtain ⟨p₁, hp₁T, hp₁min⟩ := hpaths 1
  have hp₂_eq : p₂ = Walk.single h_bt := by
    rcases hwalks_24 p₂ with rfl | rfl
    · rfl
    · exfalso
      have hle2 : energeticCost figureOneGraph B 2 4 ≤ (2 : ℝ) :=
        (energeticCost_le figureOneGraph B (Walk.single h_bt)).trans_eq hcost_bt
      rw [← (isMinEnergeticPath_iff.mp hp₂min).2, hcost_bct] at hle2
      have := WithTop.coe_le_coe.mp hle2
      linarith
  have hT24 : T.Adj 2 4 := hp₂T 2 4 ⟨Walk.nil, Walk.nil, h_bt, by rw [hp₂_eq]; rfl⟩
  have hp₁_eq : p₁ = ((Walk.single h_ab).snoc h_bc).snoc h_ct := by
    rcases hwalks_14 p₁ with rfl | rfl
    · exfalso
      have hle3 : energeticCost figureOneGraph B 1 4 ≤ (3 : ℝ) :=
        (energeticCost_le figureOneGraph B (((Walk.single h_ab).snoc h_bc).snoc h_ct)).trans_eq
          hcost_abct
      rw [← (isMinEnergeticPath_iff.mp hp₁min).2] at hle3
      exact not_lt.mpr hle3 hcost_abt_gt
    · rfl
  have hT23 : T.Adj 2 3 :=
    hp₁T 2 3 ⟨Walk.single h_ab, Walk.single h_ct, h_bc, by rw [hp₁_eq]; rfl⟩
  obtain ⟨w, -, huniq⟩ := hArb.existsUnique_adj 2 (by decide)
  have h43 : (4 : Fin 5) = 3 := (huniq 4 hT24).trans (huniq 3 hT23).symm
  cases h43

end Papers.arxiv_2305_19015
