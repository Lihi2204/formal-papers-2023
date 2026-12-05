module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.CactusBlocks

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD

/-!
# Refutation of Lemma 6 and Algorithm 1 (`BURN-GUESS-CACTUS`, `arXiv:2307.08505`)

Formalizes Algorithm 1 (`\label{algo:cactus}`, `BURN-GUESS`, `main.tex:374-419`) on finite
connected cactus graphs and proves a complete, unconditional refutation of **Lemma 6**
(`\label{lemma6}`, `main.tex:351-366`):

* `burnGuessCactus`: faithful formalization of Algorithm 1 parameterized over an arbitrary root
  articulation point `r`, arbitrary farthest-vertex tie-breaking, and arbitrary valid
  `ARTICULATION-POINT(G, f, r)` oracle (subsuming both the separating-cut-vertex and
  shortest-path-cut-vertex interpretations).
* `not_lemma6_burnGuessCactus`: constructs a finite connected cactus graph `G` (`roseGraph` at
  `b = 224`: a hub gluing 27 cycles of length `1352` with three pendant paths of length `55` at
  positions `338, 676, 1014`, plus 91 cycles of length `676` with one pendant path of length `55`
  at position `338`), proves `G.Connected`, `IsCactus G`, `∃ r, G.IsCutVertex r`, and
  `G.burningNumber ≤ 224` (via an explicit 224-round burning sequence), while proving that for
  **every** root articulation point `r` and **every** valid Algorithm 1 oracle,
  `burnGuessCactus G 224 r oracle = none` (`BAD-GUESS`).
* `exists_burnGuessCactus_success`: non-vacuity sanity check showing `burnGuessCactus` returns
  `some` on `pathGraph 3` with `b = 2`.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

/-! ### Formalization of Algorithm 1 (`BURN-GUESS-CACTUS`, `main.tex:374-419`) -/

section Algorithm1

variable {V : Type*}

/-- Valid choice oracle for Algorithm 1 (`BURN-GUESS-CACTUS`, `main.tex:374-419`):
* `pickFarthest M hne` picks an unmarked vertex `f ∉ M` maximizing `G.dist r x` over `x ∉ M`.
* `pickArticulation f` implements `ARTICULATION-POINT(G, f, r)`: returns `some v_k` only when `v_k`
  is a cut-vertex satisfying `0.25 * b ≤ d(f, v_k) ≤ 1.75 * b`, and returns `none` only when no
  cut-vertex separating `f` from `r` satisfies that distance window. (Any oracle requiring `v_k` to
  separate `f` from `r`, or to lie on a shortest path from `f` to `r`, satisfies these specs.) -/
structure BurnGuessCactusOracle (G : SimpleGraph V) (b : ℕ) (r : V) where
  /-- Chooses a farthest unmarked vertex from `r`. -/
  pickFarthest : (M : Set V) → (∃ u, u ∉ M) → V
  pickFarthest_notMem : ∀ M hne, pickFarthest M hne ∉ M
  pickFarthest_max : ∀ M hne u, u ∉ M → G.dist r u ≤ G.dist r (pickFarthest M hne)
  /-- Implements `ARTICULATION-POINT(G, f, r)` (`main.tex:395-397`). -/
  pickArticulation : V → Option V
  pickArticulation_some : ∀ f v, pickArticulation f = some v →
    G.IsCutVertex v ∧ b ≤ 4 * G.dist f v ∧ 4 * G.dist f v ≤ 7 * b
  pickArticulation_none : ∀ f, pickArticulation f = none →
    ∀ v, G.IsCutVertex v → Separates G v f r →
      b ≤ 4 * G.dist f v → 4 * G.dist f v ≤ 7 * b → False

/-- Core while-loop of Algorithm 1 (`main.tex:392-412`), with fuel decreasing by `1` per step
(starting at `b₁ + b₂ + 1`, so termination is guaranteed before fuel exhaustion). -/
@[expose] noncomputable def burnGuessCactusLoop (G : SimpleGraph V) (b : ℕ) (r : V)
    (oracle : BurnGuessCactusOracle G b r) :
    ℕ → Set V → ℕ → ℕ → List V → List V → Option (List V × List V)
  | 0, _, _, _, _, _ => none
  | fuel + 1, M, b₁, b₂, bs₁, bs₂ => by
    classical
    exact if hne : ∃ u, u ∉ M then
      let f := oracle.pickFarthest M hne
      match oracle.pickArticulation f with
      | some v_k =>
        if 1 ≤ b₁ then
          let M' := M ∪ {v : V | 4 * G.dist v_k v ≤ 7 * b}
          burnGuessCactusLoop G b r oracle fuel M' (b₁ - 1) b₂ (bs₁ ++ [v_k]) bs₂
        else if 1 ≤ b₂ then
          let M' := M ∪ {v : V | G.dist f v ≤ 2 * b - 2}
          burnGuessCactusLoop G b r oracle fuel M' b₁ (b₂ - 1) bs₁ (bs₂ ++ [f])
        else
          none
      | none =>
        if 1 ≤ b₂ then
          let M' := M ∪ {v : V | G.dist f v ≤ 2 * b - 2}
          burnGuessCactusLoop G b r oracle fuel M' b₁ (b₂ - 1) bs₁ (bs₂ ++ [f])
        else
          none
    else
      some (bs₁, bs₂)

/-- Algorithm 1 (`BURN-GUESS-CACTUS`, `main.tex:382-415`): initializes `b₁ = ⌈0.25 * b⌉`,
`b₂ = ⌈0.75 * b⌉`, `M = ∅`, and executes the marking loop. Returns `none` for `BAD-GUESS (-1)`
and `some (BS₁, BS₂)` otherwise. -/
@[expose] noncomputable def burnGuessCactus (G : SimpleGraph V) (b : ℕ) (r : V)
    (oracle : BurnGuessCactusOracle G b r) : Option (List V × List V) :=
  let b₁ := (b + 3) / 4
  let b₂ := (3 * b + 3) / 4
  burnGuessCactusLoop G b r oracle (b₁ + b₂ + 1) ∅ b₁ b₂ [] []

lemma burnGuessCactus_eq_loop (G : SimpleGraph V) (b : ℕ) (r : V)
    (oracle : BurnGuessCactusOracle G b r) :
    burnGuessCactus G b r oracle =
      burnGuessCactusLoop G b r oracle ((b + 3) / 4 + (3 * b + 3) / 4 + 1) ∅
        ((b + 3) / 4) ((3 * b + 3) / 4) [] [] := rfl

lemma burnGuessCactusLoop_succ (G : SimpleGraph V) (b : ℕ) (r : V)
    (oracle : BurnGuessCactusOracle G b r) (fuel : ℕ) (M : Set V) (b₁ b₂ : ℕ)
    (bs₁ bs₂ : List V) :
    burnGuessCactusLoop G b r oracle (fuel + 1) M b₁ b₂ bs₁ bs₂ =
      @dite _ (∃ u, u ∉ M) (Classical.propDecidable _)
        (fun hne ↦
          let f := oracle.pickFarthest M hne
          match oracle.pickArticulation f with
          | some v_k =>
            if 1 ≤ b₁ then
              burnGuessCactusLoop G b r oracle fuel (M ∪ {v : V | 4 * G.dist v_k v ≤ 7 * b})
                (b₁ - 1) b₂ (bs₁ ++ [v_k]) bs₂
            else if 1 ≤ b₂ then
              burnGuessCactusLoop G b r oracle fuel (M ∪ {v : V | G.dist f v ≤ 2 * b - 2})
                b₁ (b₂ - 1) bs₁ (bs₂ ++ [f])
            else none
          | none =>
            if 1 ≤ b₂ then
              burnGuessCactusLoop G b r oracle fuel (M ∪ {v : V | G.dist f v ≤ 2 * b - 2})
                b₁ (b₂ - 1) bs₁ (bs₂ ++ [f])
            else none)
        (fun _ ↦ some (bs₁, bs₂)) := rfl

/-- Sanity check on `pathGraph 3` with `b = 2` and root articulation point `r = 1`:
`burnGuessCactus` succeeds (returns `some`), demonstrating that the specification is non-vacuous. -/
theorem exists_burnGuessCactus_success :
    ∃ (oracle : BurnGuessCactusOracle (pathGraph 3) 2 1),
      (pathGraph 3).IsCutVertex 1 ∧
      (burnGuessCactus (pathGraph 3) 2 1 oracle).isSome := by
  classical
  have hconn : (pathGraph 3).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have to1 : ∀ u : Fin 3, (pathGraph 3).Reachable u 1 := by
      intro u
      fin_cases u
      · exact Adj.reachable (by simp [pathGraph_adj])
      · exact Reachable.refl _
      · exact Adj.reachable (by simp [pathGraph_adj])
    exact (to1 x).trans (to1 y).symm
  have hcut1 : (pathGraph 3).IsCutVertex 1 := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨0, 2, by decide, by decide, hconn.preconnected 0 2, fun p ↦ ?_⟩
    cases p with
    | cons hadj rest =>
      rename_i w
      have hw : w = 1 := by simp only [pathGraph_adj] at hadj; omega
      subst hw
      exact List.mem_cons_of_mem _ rest.start_mem_support
  let pickF : (M : Set (Fin 3)) → (∃ u, u ∉ M) → Fin 3 := fun M hne ↦
    if h0 : (0 : Fin 3) ∉ M then 0
    else if h2 : (2 : Fin 3) ∉ M then 2
    else 1
  let oracle : BurnGuessCactusOracle (pathGraph 3) 2 1 :=
    { pickFarthest := pickF
      pickFarthest_notMem := by
        intro M hne
        dsimp only [pickF]
        by_cases h0 : (0 : Fin 3) ∉ M
        · rw [dite_eq_left h0]; exact h0
        · rw [dite_eq_right h0]
          by_cases h2 : (2 : Fin 3) ∉ M
          · rw [dite_eq_left h2]; exact h2
          · rw [dite_eq_right h2]
            obtain ⟨u, hu⟩ := hne
            fin_cases u
            · exact absurd hu h0
            · exact hu
            · exact absurd hu h2
      pickFarthest_max := by
        intro M hne u hu
        dsimp only [pickF]
        by_cases h0 : (0 : Fin 3) ∉ M
        · rw [dite_eq_left h0, SimpleGraph.dist_pathGraph, SimpleGraph.dist_pathGraph]
          fin_cases u <;> decide
        · rw [dite_eq_right h0]
          by_cases h2 : (2 : Fin 3) ∉ M
          · rw [dite_eq_left h2, SimpleGraph.dist_pathGraph, SimpleGraph.dist_pathGraph]
            fin_cases u <;> decide
          · rw [dite_eq_right h2]
            have hu1 : u = 1 := by
              fin_cases u
              · exact absurd hu h0
              · rfl
              · exact absurd hu h2
            rw [hu1]
      pickArticulation := fun f ↦ if f = 1 then none else some 1
      pickArticulation_some := by
        intro f v h
        by_cases hf : f = 1
        · simp [hf] at h
        · simp only [hf, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨hcut1, ?_, ?_⟩
          · rw [SimpleGraph.dist_pathGraph]; fin_cases f <;> simp_all
          · rw [SimpleGraph.dist_pathGraph]; fin_cases f <;> simp_all
      pickArticulation_none := by
        intro f hf v hv _ hlo _
        by_cases hf1 : f = 1
        · subst hf1
          have hv1 : v = 1 := by
            rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
            obtain ⟨x, y, hxv, hyv, -, hsep⟩ := hv
            fin_cases v
            · fin_cases x <;> fin_cases y
              · exact absurd rfl hxv
              · exact absurd rfl hxv
              · exact absurd rfl hxv
              · exact absurd rfl hyv
              · have hm := hsep Walk.nil; simp at hm
              · have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
                have hm := hsep (Walk.cons h12 Walk.nil); simp at hm
              · exact absurd rfl hyv
              · have h21 : (pathGraph 3).Adj 2 1 := by simp [pathGraph_adj]
                have hm := hsep (Walk.cons h21 Walk.nil); simp at hm
              · have hm := hsep Walk.nil; simp at hm
            · rfl
            · fin_cases x <;> fin_cases y
              · have hm := hsep Walk.nil; simp at hm
              · have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
                have hm := hsep (Walk.cons h01 Walk.nil); simp at hm
              · exact absurd rfl hyv
              · have h10 : (pathGraph 3).Adj 1 0 := by simp [pathGraph_adj]
                have hm := hsep (Walk.cons h10 Walk.nil); simp at hm
              · have hm := hsep Walk.nil; simp at hm
              · exact absurd rfl hyv
              · exact absurd rfl hxv
              · exact absurd rfl hxv
              · exact absurd rfl hxv
          subst hv1
          simp at hlo
        · simp [hf1] at hf }
  refine ⟨oracle, hcut1, ?_⟩
  -- After 1 step (`v_k = 1`, radius `1.75 * 2 = 3.5`, i.e. `4 * d(1, u) ≤ 14`, so `d(1, u) ≤ 3`),
  -- ALL vertices of `pathGraph 3` are marked!
  unfold burnGuessCactus burnGuessCactusLoop
  have hne0 : ∃ u : Fin 3, u ∉ (∅ : Set (Fin 3)) := ⟨0, Set.notMem_empty 0⟩
  simp only [hne0, ↓reduceDIte]
  have hpf : oracle.pickFarthest ∅ hne0 = 0 := by simp [oracle, pickF]
  have hpa : oracle.pickArticulation (oracle.pickFarthest ∅ hne0) = some 1 := by
    rw [hpf]; simp [oracle]
  rw [hpa]
  have hall : ¬ ∃ u : Fin 3, u ∉ ((∅ : Set (Fin 3)) ∪ {v | 4 * (pathGraph 3).dist 1 v ≤
      7 * 2}) := by
    push Not
    intro u
    right
    change 4 * (pathGraph 3).dist 1 u ≤ 14
    rw [SimpleGraph.dist_pathGraph]
    fin_cases u <;> decide
  simp only [Nat.reduceAdd, Nat.reduceDiv, le_refl, ↓reduceIte, Nat.sub_self, List.nil_append]
  unfold burnGuessCactusLoop
  simp only [hall, ↓reduceDIte]
  rfl

end Algorithm1

/-! ### Counterexample cactus graph `roseGraph` at `b = 224` -/

section CounterexampleCactus

/-- Non-hub vertices on an `S3` petal: `1351` cycle positions (`1..1351`, with `0` being the shared
hub) plus three pendant tails of length `55` (`1..55`) attached at positions `338, 676, 1014`. -/
inductive S3Local where
  | cyc (k : Fin 1351)
  | tail (a : Fin 3) (d : Fin 55)
  deriving DecidableEq

/-- Non-hub vertices on an `S1` petal: `675` cycle positions (`1..675`, with `0` being the shared
hub) plus one pendant tail of length `55` (`1..55`) attached at position `338`. -/
inductive S1Local where
  | cyc (k : Fin 675)
  | tail (d : Fin 55)
  deriving DecidableEq

/-- Vertex set of the `b = 224` counterexample cactus graph: one central `hub` gluing `27` `S3`
petals and `91` `S1` petals (`114,578` vertices total). -/
inductive RoseVert where
  | hub
  | s3 (p : Fin 27) (v : S3Local)
  | s1 (p : Fin 91) (v : S1Local)
  deriving DecidableEq

/-- Equivalence identifying a local `S3` petal vertex with a finite sum type. -/
def s3LocalEquiv : S3Local ≃ Fin 1351 ⊕ (Fin 3 × Fin 55) where
  toFun
    | .cyc k => .inl k
    | .tail a d => .inr (a, d)
  invFun
    | .inl k => .cyc k
    | .inr (a, d) => .tail a d
  left_inv := by rintro (k | ⟨a, d⟩) <;> rfl
  right_inv := by rintro (k | ⟨a, d⟩) <;> rfl

/-- Equivalence identifying a local `S1` petal vertex with a finite sum type. -/
def s1LocalEquiv : S1Local ≃ Fin 675 ⊕ Fin 55 where
  toFun
    | .cyc k => .inl k
    | .tail d => .inr d
  invFun
    | .inl k => .cyc k
    | .inr d => .tail d
  left_inv := by rintro (k | d) <;> rfl
  right_inv := by rintro (k | d) <;> rfl

/-- Equivalence decomposing `RoseVert` into the hub, `27` `S3` petals, and `91` `S1` petals. -/
def roseVertEquiv :
    RoseVert ≃ Unit ⊕ (Fin 27 × S3Local) ⊕ (Fin 91 × S1Local) where
  toFun
    | .hub => .inl ()
    | .s3 p v => .inr (.inl (p, v))
    | .s1 p v => .inr (.inr (p, v))
  invFun
    | .inl () => .hub
    | .inr (.inl (p, v)) => .s3 p v
    | .inr (.inr (p, v)) => .s1 p v
  left_inv := by rintro (_ | ⟨p, v⟩ | ⟨p, v⟩) <;> rfl
  right_inv := by rintro (_ | ⟨p, v⟩ | ⟨p, v⟩) <;> rfl

instance instFintypeS3Local : Fintype S3Local :=
  Fintype.ofEquiv _ s3LocalEquiv.symm

instance instFintypeS1Local : Fintype S1Local :=
  Fintype.ofEquiv _ s1LocalEquiv.symm

instance instFintypeRoseVert : Fintype RoseVert :=
  Fintype.ofEquiv _ roseVertEquiv.symm

/-- Attachment position on the `S3` cycle (`L = 1352`) for tail `a ∈ {0, 1, 2}`:
`338`, `676`, `1014`. -/
@[expose] def s3Attach (a : Fin 3) : ℕ :=
  match a with
  | 0 => 338
  | 1 => 676
  | 2 => 1014

lemma s3Attach_zero : s3Attach 0 = 338 := rfl
lemma s3Attach_one : s3Attach 1 = 676 := rfl
lemma s3Attach_two : s3Attach 2 = 1014 := rfl

/-- Unsigned shortest arc distance on a cycle of length `L` between positions `x, y < L`. -/
@[expose] def cycArcDist (L x y : ℕ) : ℕ :=
  if x ≤ y then min (y - x) (L - (y - x)) else min (x - y) (L - (x - y))

lemma cycArcDist_eq_ite (L x y : ℕ) :
    cycArcDist L x y =
      if x ≤ y then min (y - x) (L - (y - x)) else min (x - y) (L - (x - y)) := rfl

lemma cycArcDist_zero_left (L y : ℕ) : cycArcDist L 0 y = min y (L - y) := by
  simp [cycArcDist]

lemma cycArcDist_self {L x : ℕ} : cycArcDist L x x = 0 := by
  simp [cycArcDist]

lemma cycArcDist_comm (L x y : ℕ) : cycArcDist L x y = cycArcDist L y x := by
  unfold cycArcDist
  split_ifs <;> omega

private lemma cycArcDist_step {L x y z : ℕ} (hx : x < L) (hy : y < L) (hz : z < L)
    (hstep : x + 1 = y ∨ y + 1 = x ∨ (x = 0 ∧ y + 1 = L) ∨ (y = 0 ∧ x + 1 = L)) :
    cycArcDist L x z ≤ cycArcDist L y z + 1 := by
  unfold cycArcDist
  rcases hstep with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> split_ifs <;> omega

/-- Adjacency predicate within a single `S3` petal (including hub at position `0`). -/
@[expose] def s3AdjLocal : Option S3Local → Option S3Local → Prop
  | none, some (.cyc k) => k.val = 0 ∨ k.val = 1350
  | some (.cyc k), none => k.val = 0 ∨ k.val = 1350
  | some (.cyc k₁), some (.cyc k₂) => k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val
  | some (.cyc k), some (.tail a d) => d.val = 0 ∧ k.val + 1 = s3Attach a
  | some (.tail a d), some (.cyc k) => d.val = 0 ∧ k.val + 1 = s3Attach a
  | some (.tail a₁ d₁), some (.tail a₂ d₂) =>
    a₁ = a₂ ∧ (d₁.val + 1 = d₂.val ∨ d₂.val + 1 = d₁.val)
  | _, _ => False

/-- Adjacency predicate within a single `S1` petal (including hub at position `0`). -/
@[expose] def s1AdjLocal : Option S1Local → Option S1Local → Prop
  | none, some (.cyc k) => k.val = 0 ∨ k.val = 674
  | some (.cyc k), none => k.val = 0 ∨ k.val = 674
  | some (.cyc k₁), some (.cyc k₂) => k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val
  | some (.cyc k), some (.tail d) => d.val = 0 ∧ k.val + 1 = 338
  | some (.tail d), some (.cyc k) => d.val = 0 ∧ k.val + 1 = 338
  | some (.tail d₁), some (.tail d₂) => d₁.val + 1 = d₂.val ∨ d₂.val + 1 = d₁.val
  | _, _ => False

lemma s1AdjLocal_tail_tail (d₁ d₂ : Fin 55) :
    s1AdjLocal (some (.tail d₁)) (some (.tail d₂)) ↔
      d₁.val + 1 = d₂.val ∨ d₂.val + 1 = d₁.val := Iff.rfl

/-- The `b = 224` counterexample cactus graph: hub `0` glued to `27` `S3` petals (`L = 1352`,
3 tails of length `55` at `338, 676, 1014`) and `91` `S1` petals (`L = 676`, 1 tail of length `55`
at `338`). -/
@[expose] def roseGraph : SimpleGraph RoseVert where
  Adj x y :=
    match x, y with
    | .hub, .s3 _ v => s3AdjLocal none (some v)
    | .s3 _ v, .hub => s3AdjLocal (some v) none
    | .s3 p₁ v₁, .s3 p₂ v₂ => p₁ = p₂ ∧ s3AdjLocal (some v₁) (some v₂)
    | .hub, .s1 _ v => s1AdjLocal none (some v)
    | .s1 _ v, .hub => s1AdjLocal (some v) none
    | .s1 p₁ v₁, .s1 p₂ v₂ => p₁ = p₂ ∧ s1AdjLocal (some v₁) (some v₂)
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | hub =>
      cases y with
      | hub => exact h
      | s3 p v => cases v <;> exact h
      | s1 p v => cases v <;> exact h
    | s3 p₁ v₁ =>
      cases y with
      | hub => cases v₁ <;> exact h
      | s3 p₂ v₂ =>
        rcases h with ⟨rfl, hv⟩
        refine ⟨rfl, ?_⟩
        cases v₁ <;> cases v₂
        · exact hv.symm
        · exact hv
        · exact hv
        · exact ⟨hv.1.symm, hv.2.symm⟩
      | s1 _ _ => exact h
    | s1 p₁ v₁ =>
      cases y with
      | hub => cases v₁ <;> exact h
      | s3 _ _ => exact h
      | s1 p₂ v₂ =>
        rcases h with ⟨rfl, hv⟩
        refine ⟨rfl, ?_⟩
        cases v₁ <;> cases v₂
        · exact hv.symm
        · exact hv
        · exact hv
        · exact hv.symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | hub => exact h
    | s3 p v =>
      rcases h with ⟨_, hv⟩
      cases v with
      | cyc k => simp [s3AdjLocal] at hv
      | tail a d => simp [s3AdjLocal] at hv
    | s1 p v =>
      rcases h with ⟨_, hv⟩
      cases v with
      | cyc k => simp [s1AdjLocal] at hv
      | tail d => simp [s1AdjLocal] at hv⟩

/-- Distance from `hub` to each vertex of `roseGraph`. -/
@[expose] def roseDistHub : RoseVert → ℕ
  | .hub => 0
  | .s3 _ (.cyc k) => cycArcDist 1352 0 (k.val + 1)
  | .s3 _ (.tail a d) => cycArcDist 1352 0 (s3Attach a) + (d.val + 1)
  | .s1 _ (.cyc k) => cycArcDist 676 0 (k.val + 1)
  | .s1 _ (.tail d) => 338 + (d.val + 1)

/-- Local distance between two non-hub vertices on the same `S3` petal. -/
@[expose] def s3DistLocal : S3Local → S3Local → ℕ
  | .cyc k₁, .cyc k₂ => cycArcDist 1352 (k₁.val + 1) (k₂.val + 1)
  | .cyc k, .tail a d => cycArcDist 1352 (k.val + 1) (s3Attach a) + (d.val + 1)
  | .tail a d, .cyc k => cycArcDist 1352 (s3Attach a) (k.val + 1) + (d.val + 1)
  | .tail a₁ d₁, .tail a₂ d₂ =>
    if a₁ = a₂ then
      if d₁.val ≤ d₂.val then d₂.val - d₁.val else d₁.val - d₂.val
    else
      (d₁.val + 1) + cycArcDist 1352 (s3Attach a₁) (s3Attach a₂) + (d₂.val + 1)

/-- Local distance between two non-hub vertices on the same `S1` petal. -/
@[expose] def s1DistLocal : S1Local → S1Local → ℕ
  | .cyc k₁, .cyc k₂ => cycArcDist 676 (k₁.val + 1) (k₂.val + 1)
  | .cyc k, .tail d => cycArcDist 676 (k.val + 1) 338 + (d.val + 1)
  | .tail d, .cyc k => cycArcDist 676 338 (k.val + 1) + (d.val + 1)
  | .tail d₁, .tail d₂ =>
    if d₁.val ≤ d₂.val then d₂.val - d₁.val else d₁.val - d₂.val

/-- Closed-form exact distance function on `roseGraph`. -/
@[expose] def roseDist : RoseVert → RoseVert → ℕ
  | .s3 p₁ v₁, .s3 p₂ v₂ =>
    if p₁ = p₂ then s3DistLocal v₁ v₂ else roseDistHub (.s3 p₁ v₁) + roseDistHub (.s3 p₂ v₂)
  | .s1 p₁ v₁, .s1 p₂ v₂ =>
    if p₁ = p₂ then s1DistLocal v₁ v₂ else roseDistHub (.s1 p₁ v₁) + roseDistHub (.s1 p₂ v₂)
  | u, v => roseDistHub u + roseDistHub v

lemma roseDistHub_hub : roseDistHub .hub = 0 := rfl
lemma roseDistHub_s3_cyc (p : Fin 27) (k : Fin 1351) :
    roseDistHub (.s3 p (.cyc k)) = cycArcDist 1352 0 (k.val + 1) := rfl
lemma roseDistHub_s3_tail (p : Fin 27) (a : Fin 3) (d : Fin 55) :
    roseDistHub (.s3 p (.tail a d)) = cycArcDist 1352 0 (s3Attach a) + (d.val + 1) := rfl
lemma roseDistHub_s1_cyc (p : Fin 91) (k : Fin 675) :
    roseDistHub (.s1 p (.cyc k)) = cycArcDist 676 0 (k.val + 1) := rfl
lemma roseDistHub_s1_tail (p : Fin 91) (d : Fin 55) :
    roseDistHub (.s1 p (.tail d)) = 338 + (d.val + 1) := rfl

lemma s3DistLocal_cyc_cyc (k₁ k₂ : Fin 1351) :
    s3DistLocal (.cyc k₁) (.cyc k₂) = cycArcDist 1352 (k₁.val + 1) (k₂.val + 1) := rfl
lemma s3DistLocal_cyc_tail (k : Fin 1351) (a : Fin 3) (d : Fin 55) :
    s3DistLocal (.cyc k) (.tail a d) = cycArcDist 1352 (k.val + 1) (s3Attach a) + (d.val + 1) := rfl
lemma s3DistLocal_tail_cyc (a : Fin 3) (d : Fin 55) (k : Fin 1351) :
    s3DistLocal (.tail a d) (.cyc k) = cycArcDist 1352 (s3Attach a) (k.val + 1) + (d.val + 1) := rfl
lemma s3DistLocal_tail_tail (a₁ : Fin 3) (d₁ : Fin 55) (a₂ : Fin 3) (d₂ : Fin 55) :
    s3DistLocal (.tail a₁ d₁) (.tail a₂ d₂) =
      if a₁ = a₂ then
        if d₁.val ≤ d₂.val then d₂.val - d₁.val else d₁.val - d₂.val
      else
        (d₁.val + 1) + cycArcDist 1352 (s3Attach a₁) (s3Attach a₂) + (d₂.val + 1) := rfl

lemma s1DistLocal_cyc_cyc (k₁ k₂ : Fin 675) :
    s1DistLocal (.cyc k₁) (.cyc k₂) = cycArcDist 676 (k₁.val + 1) (k₂.val + 1) := rfl
lemma s1DistLocal_cyc_tail (k : Fin 675) (d : Fin 55) :
    s1DistLocal (.cyc k) (.tail d) = cycArcDist 676 (k.val + 1) 338 + (d.val + 1) := rfl
lemma s1DistLocal_tail_cyc (d : Fin 55) (k : Fin 675) :
    s1DistLocal (.tail d) (.cyc k) = cycArcDist 676 338 (k.val + 1) + (d.val + 1) := rfl
lemma s1DistLocal_tail_tail (d₁ d₂ : Fin 55) :
    s1DistLocal (.tail d₁) (.tail d₂) =
      if d₁.val ≤ d₂.val then d₂.val - d₁.val else d₁.val - d₂.val := rfl

lemma roseDist_hub_left (v : RoseVert) : roseDist .hub v = roseDistHub v := by
  cases v <;> simp [roseDist, roseDistHub]
lemma roseDist_hub_right (u : RoseVert) : roseDist u .hub = roseDistHub u := by
  cases u <;> simp [roseDist, roseDistHub]
lemma roseDist_s3_s3 (p₁ : Fin 27) (v₁ : S3Local) (p₂ : Fin 27) (v₂ : S3Local) :
    roseDist (.s3 p₁ v₁) (.s3 p₂ v₂) =
      if p₁ = p₂ then s3DistLocal v₁ v₂
      else roseDistHub (.s3 p₁ v₁) + roseDistHub (.s3 p₂ v₂) := rfl
lemma roseDist_s1_s1 (p₁ : Fin 91) (v₁ : S1Local) (p₂ : Fin 91) (v₂ : S1Local) :
    roseDist (.s1 p₁ v₁) (.s1 p₂ v₂) =
      if p₁ = p₂ then s1DistLocal v₁ v₂
      else roseDistHub (.s1 p₁ v₁) + roseDistHub (.s1 p₂ v₂) := rfl
lemma roseDist_s3_s1 (p₁ : Fin 27) (v₁ : S3Local) (p₂ : Fin 91) (v₂ : S1Local) :
    roseDist (.s3 p₁ v₁) (.s1 p₂ v₂) = roseDistHub (.s3 p₁ v₁) + roseDistHub (.s1 p₂ v₂) := rfl
lemma roseDist_s1_s3 (p₁ : Fin 91) (v₁ : S1Local) (p₂ : Fin 27) (v₂ : S3Local) :
    roseDist (.s1 p₁ v₁) (.s3 p₂ v₂) = roseDistHub (.s1 p₁ v₁) + roseDistHub (.s3 p₂ v₂) := rfl

private lemma roseDist_self (u : RoseVert) : roseDist u u = 0 := by
  cases u with
  | hub => rfl
  | s3 p v =>
    simp only [roseDist, ↓reduceIte]
    cases v with
    | cyc k => exact cycArcDist_self
    | tail a d => simp [s3DistLocal]
  | s1 p v =>
    simp only [roseDist, ↓reduceIte]
    cases v with
    | cyc k => exact cycArcDist_self
    | tail d => simp [s1DistLocal]

private lemma roseDistHub_s3_indep (p q : Fin 27) (v : S3Local) :
    roseDistHub (.s3 p v) = roseDistHub (.s3 q v) := by
  cases v <;> rfl

private lemma roseDistHub_s1_indep (p q : Fin 91) (v : S1Local) :
    roseDistHub (.s1 p v) = roseDistHub (.s1 q v) := by
  cases v <;> rfl

private lemma roseDistHub_step {x y : RoseVert} (h : roseGraph.Adj x y) :
    roseDistHub x ≤ roseDistHub y + 1 := by
  cases x with
  | hub => simp [roseDistHub]
  | s3 p₁ v₁ =>
    cases y with
    | hub =>
      cases v₁ with
      | cyc k =>
        rcases h with h0 | h1
        · simp [roseDistHub, cycArcDist, h0]
        · simp [roseDistHub, cycArcDist, h1]
      | tail _ _ => exact False.elim h
    | s3 p₂ v₂ =>
      rcases h with ⟨rfl, hv⟩
      cases v₁ with
      | cyc k₁ =>
        cases v₂ with
        | cyc k₂ =>
          have h1 := k₁.isLt; have h2 := k₂.isLt
          have hc := cycArcDist_step (L := 1352) (x := k₁.val + 1) (y := k₂.val + 1) (z := 0)
            (by omega) (by omega) (by omega)
            (hv.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (Or.inl (by omega))))
          simpa [roseDistHub, cycArcDist_comm] using hc
        | tail a d =>
          rcases hv with ⟨hd0, hk⟩
          simp only [roseDistHub, hk, hd0]; omega
      | tail a₁ d₁ =>
        cases v₂ with
        | cyc k₂ =>
          rcases hv with ⟨hd0, hk⟩
          simp [roseDistHub, hk, hd0]
        | tail a₂ d₂ =>
          rcases hv with ⟨rfl, hd⟩
          simp only [roseDistHub]
          omega
    | s1 _ _ => exact False.elim h
  | s1 p₁ v₁ =>
    cases y with
    | hub =>
      cases v₁ with
      | cyc k =>
        rcases h with h0 | h1
        · simp [roseDistHub, cycArcDist, h0]
        · simp [roseDistHub, cycArcDist, h1]
      | tail _ => exact False.elim h
    | s3 _ _ => exact False.elim h
    | s1 p₂ v₂ =>
      rcases h with ⟨rfl, hv⟩
      cases v₁ with
      | cyc k₁ =>
        cases v₂ with
        | cyc k₂ =>
          have h1 := k₁.isLt; have h2 := k₂.isLt
          have hc := cycArcDist_step (L := 676) (x := k₁.val + 1) (y := k₂.val + 1) (z := 0)
            (by omega) (by omega) (by omega)
            (hv.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (Or.inl (by omega))))
          simpa [roseDistHub, cycArcDist_comm] using hc
        | tail d =>
          rcases hv with ⟨hd0, hk⟩
          simp [roseDistHub, cycArcDist, hk, hd0]
      | tail d₁ =>
        cases v₂ with
        | cyc k₂ =>
          rcases hv with ⟨hd0, hk⟩
          simp [roseDistHub, cycArcDist, hk, hd0]
        | tail d₂ =>
          dsimp only [s1AdjLocal] at hv
          simp only [roseDistHub]
          omega

private lemma s3DistLocal_triangle_hub (v₁ v₂ : S3Local) :
    s3DistLocal v₁ v₂ ≤ roseDistHub (.s3 0 v₁) + roseDistHub (.s3 0 v₂) := by
  have htri : ∀ x y : ℕ, x < 1352 → y < 1352 →
      cycArcDist 1352 x y ≤ cycArcDist 1352 0 x + cycArcDist 1352 0 y := by
    intro x y hx hy
    unfold cycArcDist
    split_ifs <;> omega
  cases v₁ with
  | cyc k₁ =>
    cases v₂ with
    | cyc k₂ =>
      exact htri _ _ (by omega) (by omega)
    | tail a₂ d₂ =>
      have ha : s3Attach a₂ < 1352 := by fin_cases a₂ <;> decide
      have h1 := htri (k₁.val + 1) (s3Attach a₂) (by omega) ha
      simp only [s3DistLocal, roseDistHub]; omega
  | tail a₁ d₁ =>
    have ha₁ : s3Attach a₁ < 1352 := by fin_cases a₁ <;> decide
    cases v₂ with
    | cyc k₂ =>
      have h1 := htri (s3Attach a₁) (k₂.val + 1) ha₁ (by omega)
      simp only [s3DistLocal, roseDistHub]; omega
    | tail a₂ d₂ =>
      have ha₂ : s3Attach a₂ < 1352 := by fin_cases a₂ <;> decide
      have h1 := htri (s3Attach a₁) (s3Attach a₂) ha₁ ha₂
      simp only [s3DistLocal, roseDistHub]
      split_ifs <;> omega

private lemma s1DistLocal_triangle_hub (v₁ v₂ : S1Local) :
    s1DistLocal v₁ v₂ ≤ roseDistHub (.s1 0 v₁) + roseDistHub (.s1 0 v₂) := by
  have htri : ∀ x y : ℕ, x < 676 → y < 676 →
      cycArcDist 676 x y ≤ cycArcDist 676 0 x + cycArcDist 676 0 y := by
    intro x y hx hy
    unfold cycArcDist
    split_ifs <;> omega
  cases v₁ with
  | cyc k₁ =>
    cases v₂ with
    | cyc k₂ => exact htri _ _ (by omega) (by omega)
    | tail d₂ =>
      have h1 := htri (k₁.val + 1) 338 (by omega) (by omega)
      have h338 : cycArcDist 676 0 338 = 338 := by decide
      simp only [s1DistLocal, roseDistHub]; omega
  | tail d₁ =>
    cases v₂ with
    | cyc k₂ =>
      have h1 := htri 338 (k₂.val + 1) (by omega) (by omega)
      have h338 : cycArcDist 676 0 338 = 338 := by decide
      simp only [s1DistLocal, roseDistHub]; omega
    | tail d₂ =>
      simp only [s1DistLocal, roseDistHub]
      split_ifs <;> omega

private lemma s3DistLocal_step {v₁ v₂ w : S3Local} (h : s3AdjLocal (some v₁) (some v₂)) :
    s3DistLocal v₁ w ≤ s3DistLocal v₂ w + 1 := by
  cases v₁ with
  | cyc k₁ =>
    cases v₂ with
    | cyc k₂ =>
      have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
      cases w with
      | cyc kw =>
        have hkw := kw.isLt
        exact cycArcDist_step (by omega) (by omega) (by omega)
          (h.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (Or.inl (by omega))))
      | tail aw dw =>
        have haw : s3Attach aw < 1352 := by fin_cases aw <;> decide
        have hc := cycArcDist_step (L := 1352) (x := k₁.val + 1) (y := k₂.val + 1)
          (z := s3Attach aw) (by omega) (by omega) haw
          (h.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (Or.inl (by omega))))
        simp only [s3DistLocal]; omega
    | tail a₂ d₂ =>
      rcases h with ⟨hd0, hk⟩
      cases w with
      | cyc kw =>
        simp only [s3DistLocal, hk, hd0]
        rw [cycArcDist_comm]; omega
      | tail aw dw =>
        simp only [s3DistLocal, hk, hd0]
        by_cases ha : a₂ = aw
        · subst ha; simp only [↓reduceIte, cycArcDist_self]; split_ifs <;> omega
        · simp only [ha, ↓reduceIte]; omega
  | tail a₁ d₁ =>
    cases v₂ with
    | cyc k₂ =>
      rcases h with ⟨hd0, hk⟩
      cases w with
      | cyc kw =>
        simp only [s3DistLocal, hk, hd0]
        rw [cycArcDist_comm]
      | tail aw dw =>
        simp only [s3DistLocal, hk, hd0]
        by_cases ha : a₁ = aw
        · subst ha; simp only [↓reduceIte, cycArcDist_self]; split_ifs <;> omega
        · simp only [ha, ↓reduceIte]; omega
    | tail a₂ d₂ =>
      rcases h with ⟨rfl, hd⟩
      cases w with
      | cyc kw => simp only [s3DistLocal]; omega
      | tail aw dw =>
        simp only [s3DistLocal]
        split_ifs <;> omega

private lemma s1DistLocal_step {v₁ v₂ w : S1Local} (h : s1AdjLocal (some v₁) (some v₂)) :
    s1DistLocal v₁ w ≤ s1DistLocal v₂ w + 1 := by
  cases v₁ with
  | cyc k₁ =>
    cases v₂ with
    | cyc k₂ =>
      have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
      cases w with
      | cyc kw =>
        have hkw := kw.isLt
        exact cycArcDist_step (by omega) (by omega) (by omega)
          (h.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (Or.inl (by omega))))
      | tail dw =>
        have hc := cycArcDist_step (L := 676) (x := k₁.val + 1) (y := k₂.val + 1)
          (z := 338) (by omega) (by omega) (by omega)
          (h.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (Or.inl (by omega))))
        simp only [s1DistLocal]; omega
    | tail d₂ =>
      rcases h with ⟨hd0, hk⟩
      cases w with
      | cyc kw =>
        simp only [s1DistLocal, hk, hd0]
        rw [cycArcDist_comm]; omega
      | tail dw =>
        simp only [s1DistLocal, hk, hd0, cycArcDist_self]
        split_ifs <;> omega
  | tail d₁ =>
    cases v₂ with
    | cyc k₂ =>
      rcases h with ⟨hd0, hk⟩
      cases w with
      | cyc kw =>
        simp only [s1DistLocal, hk, hd0]
        rw [cycArcDist_comm]
      | tail dw =>
        simp only [s1DistLocal, hk, hd0, cycArcDist_self]
        split_ifs <;> omega
    | tail d₂ =>
      dsimp only [s1AdjLocal] at h
      cases w with
      | cyc kw => simp only [s1DistLocal]; omega
      | tail dw => simp only [s1DistLocal]; split_ifs <;> omega

private lemma roseDist_step_le {x y : RoseVert} (h : roseGraph.Adj x y) (z : RoseVert) :
    roseDist x z ≤ roseDist y z + 1 := by
  have hhub := roseDistHub_step h
  cases x with
  | hub =>
    cases y with
    | hub => exact False.elim h
    | s3 p₂ v₂ =>
      cases z with
      | hub => simp [roseDist, roseDistHub]
      | s3 pz vz =>
        simp only [roseDist, roseDistHub, zero_add]
        split_ifs with hp
        · subst hp
          cases v₂ with
          | cyc k₂ =>
            cases vz with
            | cyc kz =>
              have hk₂ := k₂.isLt; have hkz := kz.isLt
              exact cycArcDist_step (L := 1352) (x := 0) (y := k₂.val + 1) (z := kz.val + 1)
                (by omega) (by omega) (by omega)
                (h.elim (fun h0 ↦ Or.inl (by omega))
                  (fun h1 ↦ Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
            | tail az dz =>
              have haz : s3Attach az < 1352 := by fin_cases az <;> decide
              have hc := cycArcDist_step (L := 1352) (x := 0) (y := k₂.val + 1) (z := s3Attach az)
                (by omega) (by omega) haz
                (h.elim (fun h0 ↦ Or.inl (by omega))
                  (fun h1 ↦ Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
              simp only [s3DistLocal]; omega
          | tail _ _ => exact False.elim h
        · have : roseDistHub (.s3 p₂ v₂) = 1 := by
            cases v₂ with
            | cyc k₂ =>
              rcases h with h0 | h1
              · simp [roseDistHub, cycArcDist, h0]
              · simp [roseDistHub, cycArcDist, h1]
            | tail _ _ => exact False.elim h
          omega
      | s1 pz vz => simp only [roseDist, roseDistHub]; omega
    | s1 p₂ v₂ =>
      cases z with
      | hub => simp [roseDist, roseDistHub]
      | s3 pz vz => simp only [roseDist, roseDistHub]; omega
      | s1 pz vz =>
        simp only [roseDist, roseDistHub, zero_add]
        split_ifs with hp
        · subst hp
          cases v₂ with
          | cyc k₂ =>
            cases vz with
            | cyc kz =>
              have hk₂ := k₂.isLt; have hkz := kz.isLt
              exact cycArcDist_step (L := 676) (x := 0) (y := k₂.val + 1) (z := kz.val + 1)
                (by omega) (by omega) (by omega)
                (h.elim (fun h0 ↦ Or.inl (by omega))
                  (fun h1 ↦ Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
            | tail dz =>
              have hc := cycArcDist_step (L := 676) (x := 0) (y := k₂.val + 1) (z := 338)
                (by omega) (by omega) (by omega)
                (h.elim (fun h0 ↦ Or.inl (by omega))
                  (fun h1 ↦ Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
              have h338 : cycArcDist 676 0 338 = 338 := by decide
              simp only [s1DistLocal]; omega
          | tail _ => exact False.elim h
        · omega
  | s3 p₁ v₁ =>
    cases y with
    | hub =>
      have hv1_hub : roseDistHub (.s3 p₁ v₁) = 1 := by
        cases v₁ with
        | cyc k₁ =>
          rcases h with h0 | h1
          · simp [roseDistHub, cycArcDist, h0]
          · simp [roseDistHub, cycArcDist, h1]
        | tail _ _ => exact False.elim h
      cases z with
      | hub =>
        change roseDistHub (.s3 p₁ v₁) + 0 ≤ 0 + 0 + 1
        omega
      | s3 pz vz =>
        simp only [roseDist]
        split_ifs with hp
        · subst hp
          have htri := s3DistLocal_triangle_hub v₁ vz
          rw [roseDistHub_s3_indep 0 p₁ v₁, roseDistHub_s3_indep 0 p₁ vz] at htri
          change s3DistLocal v₁ vz ≤ 0 + roseDistHub (.s3 p₁ vz) + 1
          omega
        · change roseDistHub (.s3 p₁ v₁) + roseDistHub (.s3 pz vz) ≤
            0 + roseDistHub (.s3 pz vz) + 1
          omega
      | s1 pz vz =>
        change roseDistHub (.s3 p₁ v₁) + roseDistHub (.s1 pz vz) ≤
          0 + roseDistHub (.s1 pz vz) + 1
        omega
    | s3 p₂ v₂ =>
      rcases h with ⟨rfl, hv⟩
      cases z with
      | hub =>
        change roseDistHub (.s3 p₁ v₁) + 0 ≤ roseDistHub (.s3 p₁ v₂) + 0 + 1
        omega
      | s3 pz vz =>
        simp only [roseDist]
        split_ifs
        · exact s3DistLocal_step hv
        · omega
      | s1 pz vz => simp only [roseDist]; omega
    | s1 _ _ => exact False.elim h
  | s1 p₁ v₁ =>
    cases y with
    | hub =>
      have hv1_hub : roseDistHub (.s1 p₁ v₁) = 1 := by
        cases v₁ with
        | cyc k₁ =>
          rcases h with h0 | h1
          · simp [roseDistHub, cycArcDist, h0]
          · simp [roseDistHub, cycArcDist, h1]
        | tail _ => exact False.elim h
      cases z with
      | hub =>
        change roseDistHub (.s1 p₁ v₁) + 0 ≤ 0 + 0 + 1
        omega
      | s3 pz vz =>
        change roseDistHub (.s1 p₁ v₁) + roseDistHub (.s3 pz vz) ≤
          0 + roseDistHub (.s3 pz vz) + 1
        omega
      | s1 pz vz =>
        simp only [roseDist]
        split_ifs with hp
        · subst hp
          have htri := s1DistLocal_triangle_hub v₁ vz
          rw [roseDistHub_s1_indep 0 p₁ v₁, roseDistHub_s1_indep 0 p₁ vz] at htri
          change s1DistLocal v₁ vz ≤ 0 + roseDistHub (.s1 p₁ vz) + 1
          omega
        · change roseDistHub (.s1 p₁ v₁) + roseDistHub (.s1 pz vz) ≤
            0 + roseDistHub (.s1 pz vz) + 1
          omega
    | s3 _ _ => exact False.elim h
    | s1 p₂ v₂ =>
      rcases h with ⟨rfl, hv⟩
      cases z with
      | hub =>
        change roseDistHub (.s1 p₁ v₁) + 0 ≤ roseDistHub (.s1 p₁ v₂) + 0 + 1
        omega
      | s3 pz vz => simp only [roseDist]; omega
      | s1 pz vz =>
        simp only [roseDist]
        split_ifs
        · exact s1DistLocal_step hv
        · omega

private lemma roseDist_le_walk_length {u v : RoseVert} (p : roseGraph.Walk u v) :
    roseDist u v ≤ p.length := by
  induction p with
  | nil => simp [roseDist_self]
  | cons hadj rest ih =>
    rename_i a b c
    rw [Walk.length_cons]
    have h1 := roseDist_step_le hadj c
    omega

/-- Upper-bound walk construction along an `S3` cycle (`0 → 1 → ... → k`). -/
private lemma rose_dist_s3_cyc_fwd (p : Fin 27) (k : ℕ) (hk : k < 1351) :
    roseGraph.dist .hub (.s3 p (.cyc ⟨k, hk⟩)) ≤ k + 1 := by
  induction k with
  | zero =>
    have hadj : roseGraph.Adj .hub (.s3 p (.cyc ⟨0, hk⟩)) := Or.inl rfl
    exact SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
  | succ k ih =>
    have h1 := ih (by omega)
    have hadj : roseGraph.Adj (.s3 p (.cyc ⟨k, by omega⟩)) (.s3 p (.cyc ⟨k + 1, hk⟩)) :=
      ⟨rfl, Or.inl rfl⟩
    have hr1 : roseGraph.Reachable .hub (.s3 p (.cyc ⟨k, by omega⟩)) := by
      have : ∀ m (hm : m < 1351), roseGraph.Reachable .hub (.s3 p (.cyc ⟨m, hm⟩)) := by
        intro m
        induction m with
        | zero => intro _; exact Adj.reachable (Or.inl rfl)
        | succ m ihm =>
          intro hm
          exact (ihm (by omega)).trans (Adj.reachable ⟨rfl, Or.inl rfl⟩)
      exact this k (by omega)
    have htri := hr1.dist_triangle_left (.s3 p (.cyc ⟨k + 1, hk⟩))
    have h2 : roseGraph.dist (.s3 p (.cyc ⟨k, by omega⟩)) (.s3 p (.cyc ⟨k + 1, hk⟩)) ≤ 1 :=
      SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
    omega

private lemma rose_dist_s3_cyc_bwd (p : Fin 27) (m : ℕ) (hm : m < 1351) :
    roseGraph.dist .hub (.s3 p (.cyc ⟨1350 - m, by omega⟩)) ≤ m + 1 := by
  induction m with
  | zero =>
    have hadj : roseGraph.Adj .hub (.s3 p (.cyc ⟨1350 - 0, by omega⟩)) := Or.inr rfl
    exact SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
  | succ m ih =>
    have h1 := ih (by omega)
    have hadj : roseGraph.Adj (.s3 p (.cyc ⟨1350 - m, by omega⟩))
        (.s3 p (.cyc ⟨1350 - (m + 1), by omega⟩)) := ⟨rfl, Or.inr (by dsimp; omega)⟩
    have hr1 : roseGraph.Reachable (.s3 p (.cyc ⟨1350 - m, by omega⟩))
        (.s3 p (.cyc ⟨1350 - (m + 1), by omega⟩)) := Adj.reachable hadj
    have htri := hr1.dist_triangle_right .hub
    have h2 : roseGraph.dist (.s3 p (.cyc ⟨1350 - m, by omega⟩))
        (.s3 p (.cyc ⟨1350 - (m + 1), by omega⟩)) ≤ 1 :=
      SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
    omega

private lemma rose_dist_s1_cyc_fwd (p : Fin 91) (k : ℕ) (hk : k < 675) :
    roseGraph.dist .hub (.s1 p (.cyc ⟨k, hk⟩)) ≤ k + 1 := by
  induction k with
  | zero =>
    have hadj : roseGraph.Adj .hub (.s1 p (.cyc ⟨0, hk⟩)) := Or.inl rfl
    exact SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
  | succ k ih =>
    have h1 := ih (by omega)
    have hadj : roseGraph.Adj (.s1 p (.cyc ⟨k, by omega⟩)) (.s1 p (.cyc ⟨k + 1, hk⟩)) :=
      ⟨rfl, Or.inl rfl⟩
    have htri := (Adj.reachable hadj).dist_triangle_right .hub
    have h2 : roseGraph.dist (.s1 p (.cyc ⟨k, by omega⟩)) (.s1 p (.cyc ⟨k + 1, hk⟩)) ≤ 1 :=
      SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
    omega

private lemma rose_dist_s1_cyc_bwd (p : Fin 91) (m : ℕ) (hm : m < 675) :
    roseGraph.dist .hub (.s1 p (.cyc ⟨674 - m, by omega⟩)) ≤ m + 1 := by
  induction m with
  | zero =>
    have hadj : roseGraph.Adj .hub (.s1 p (.cyc ⟨674 - 0, by omega⟩)) := Or.inr rfl
    exact SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
  | succ m ih =>
    have h1 := ih (by omega)
    have hadj : roseGraph.Adj (.s1 p (.cyc ⟨674 - m, by omega⟩))
        (.s1 p (.cyc ⟨674 - (m + 1), by omega⟩)) := ⟨rfl, Or.inr (by dsimp; omega)⟩
    have htri := (Adj.reachable hadj).dist_triangle_right .hub
    have h2 : roseGraph.dist (.s1 p (.cyc ⟨674 - m, by omega⟩))
        (.s1 p (.cyc ⟨674 - (m + 1), by omega⟩)) ≤ 1 :=
      SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
    omega

private lemma rose_dist_s3_tail (p : Fin 27) (a : Fin 3) (d : ℕ) (hd : d < 55) :
    roseGraph.dist (.s3 p (.cyc ⟨s3Attach a - 1, by fin_cases a <;> decide⟩))
      (.s3 p (.tail a ⟨d, hd⟩)) ≤ d + 1 := by
  induction d with
  | zero =>
    have hadj : roseGraph.Adj (.s3 p (.cyc ⟨s3Attach a - 1, by fin_cases a <;> decide⟩))
        (.s3 p (.tail a ⟨0, hd⟩)) :=
      ⟨rfl, rfl, by fin_cases a <;> decide⟩
    exact SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
  | succ d ih =>
    have h1 := ih (by omega)
    have hadj : roseGraph.Adj (.s3 p (.tail a ⟨d, by omega⟩)) (.s3 p (.tail a ⟨d + 1, hd⟩)) :=
      ⟨rfl, rfl, Or.inl rfl⟩
    have htri := (Adj.reachable hadj).dist_triangle_right
      (.s3 p (.cyc ⟨s3Attach a - 1, by fin_cases a <;> decide⟩))
    have h2 : roseGraph.dist (.s3 p (.tail a ⟨d, by omega⟩)) (.s3 p (.tail a ⟨d + 1, hd⟩)) ≤ 1 :=
      SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
    omega

private lemma rose_dist_s1_tail (p : Fin 91) (d : ℕ) (hd : d < 55) :
    roseGraph.dist (.s1 p (.cyc ⟨337, by decide⟩)) (.s1 p (.tail ⟨d, hd⟩)) ≤ d + 1 := by
  induction d with
  | zero =>
    have hadj : roseGraph.Adj (.s1 p (.cyc ⟨337, by decide⟩)) (.s1 p (.tail ⟨0, hd⟩)) :=
      ⟨rfl, rfl, rfl⟩
    exact SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
  | succ d ih =>
    have h1 := ih (by omega)
    have hadj : roseGraph.Adj (.s1 p (.tail ⟨d, by omega⟩)) (.s1 p (.tail ⟨d + 1, hd⟩)) :=
      ⟨rfl, Or.inl rfl⟩
    have htri := (Adj.reachable hadj).dist_triangle_right (.s1 p (.cyc ⟨337, by decide⟩))
    have h2 : roseGraph.dist (.s1 p (.tail ⟨d, by omega⟩)) (.s1 p (.tail ⟨d + 1, hd⟩)) ≤ 1 :=
      SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
    omega

theorem rose_connected : roseGraph.Connected := by
  have : Nonempty RoseVert := ⟨.hub⟩
  refine ⟨fun x y ↦ ?_⟩
  have toHub : ∀ u : RoseVert, roseGraph.Reachable .hub u := by
    intro u
    cases u with
    | hub => exact Reachable.refl _
    | s3 p v =>
      have hcyc : ∀ k : Fin 1351, roseGraph.Reachable .hub (.s3 p (.cyc k)) := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact Adj.reachable (Or.inl rfl)
        | succ k ih => exact (ih (by omega)).trans (Adj.reachable ⟨rfl, Or.inl rfl⟩)
      cases v with
      | cyc k => exact hcyc k
      | tail a d =>
        have ha : s3Attach a - 1 < 1351 := by fin_cases a <;> decide
        have haeq : s3Attach a - 1 + 1 = s3Attach a := by fin_cases a <;> decide
        have h1 := hcyc ⟨s3Attach a - 1, ha⟩
        have htail : ∀ (m : ℕ) (hm : m < 55),
            roseGraph.Reachable (.s3 p (.cyc ⟨s3Attach a - 1, ha⟩))
              (.s3 p (.tail a ⟨m, hm⟩)) := by
          intro m
          induction m with
          | zero => intro _; exact Adj.reachable ⟨rfl, rfl, haeq⟩
          | succ m ihm =>
            intro hm
            exact (ihm (by omega)).trans (Adj.reachable ⟨rfl, rfl, Or.inl rfl⟩)
        exact h1.trans (htail d.val d.isLt)
    | s1 p v =>
      have hcyc : ∀ k : Fin 675, roseGraph.Reachable .hub (.s1 p (.cyc k)) := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact Adj.reachable (Or.inl rfl)
        | succ k ih => exact (ih (by omega)).trans (Adj.reachable ⟨rfl, Or.inl rfl⟩)
      cases v with
      | cyc k => exact hcyc k
      | tail d =>
        have h1 := hcyc ⟨337, by decide⟩
        have htail : ∀ (m : ℕ) (hm : m < 55),
            roseGraph.Reachable (.s1 p (.cyc ⟨337, by decide⟩)) (.s1 p (.tail ⟨m, hm⟩)) := by
          intro m
          induction m with
          | zero => intro _; exact Adj.reachable ⟨rfl, rfl, rfl⟩
          | succ m ihm => intro hm; exact (ihm (by omega)).trans (Adj.reachable ⟨rfl, Or.inl rfl⟩)
        exact h1.trans (htail d.val d.isLt)
  exact (toHub x).symm.trans (toHub y)

private lemma rose_dist_hub_le (u : RoseVert) : roseGraph.dist .hub u ≤ roseDistHub u := by
  cases u with
  | hub => simp [roseDistHub]
  | s3 p v =>
    cases v with
    | cyc k =>
      have hk := k.isLt
      have h1 : roseGraph.dist .hub (.s3 p (.cyc k)) ≤ k.val + 1 := by
        simpa using rose_dist_s3_cyc_fwd p k.val hk
      have h2 := rose_dist_s3_cyc_bwd p (1350 - k.val) (by omega)
      have heq : (⟨1350 - (1350 - k.val), by omega⟩ : Fin 1351) = k := Fin.ext (by dsimp; omega)
      rw [heq] at h2
      simp only [roseDistHub, cycArcDist]
      split_ifs <;> omega
    | tail a d =>
      have ha : s3Attach a - 1 < 1351 := by fin_cases a <;> decide
      have h1 : roseGraph.dist .hub (.s3 p (.cyc ⟨s3Attach a - 1, ha⟩)) ≤
          cycArcDist 1352 0 (s3Attach a) := by
        have hf := rose_dist_s3_cyc_fwd p (s3Attach a - 1) ha
        have hb := rose_dist_s3_cyc_bwd p (1350 - (s3Attach a - 1)) (by omega)
        have heq : (⟨1350 - (1350 - (s3Attach a - 1)), by omega⟩ : Fin 1351) =
            ⟨s3Attach a - 1, ha⟩ := Fin.ext (by dsimp; omega)
        rw [heq] at hb
        fin_cases a <;> simp [s3Attach, cycArcDist] at hf hb ⊢ <;> omega
      have h2 : roseGraph.dist (.s3 p (.cyc ⟨s3Attach a - 1, ha⟩)) (.s3 p (.tail a d)) ≤
          d.val + 1 := by
        simpa using rose_dist_s3_tail p a d.val d.isLt
      have htri := rose_connected.dist_triangle (u := .hub)
        (v := .s3 p (.cyc ⟨s3Attach a - 1, ha⟩)) (w := .s3 p (.tail a d))
      simp only [roseDistHub]; omega
  | s1 p v =>
    cases v with
    | cyc k =>
      have hk := k.isLt
      have h1 : roseGraph.dist .hub (.s1 p (.cyc k)) ≤ k.val + 1 := by
        simpa using rose_dist_s1_cyc_fwd p k.val hk
      have h2 := rose_dist_s1_cyc_bwd p (674 - k.val) (by omega)
      have heq : (⟨674 - (674 - k.val), by omega⟩ : Fin 675) = k := Fin.ext (by dsimp; omega)
      rw [heq] at h2
      simp only [roseDistHub, cycArcDist]
      split_ifs <;> omega
    | tail d =>
      have h1 : roseGraph.dist .hub (.s1 p (.cyc ⟨337, by decide⟩)) ≤ 338 :=
        rose_dist_s1_cyc_fwd p 337 (by decide)
      have h2 : roseGraph.dist (.s1 p (.cyc ⟨337, by decide⟩)) (.s1 p (.tail d)) ≤ d.val + 1 := by
        simpa using rose_dist_s1_tail p d.val d.isLt
      have htri := rose_connected.dist_triangle (u := .hub)
        (v := .s1 p (.cyc ⟨337, by decide⟩)) (w := .s1 p (.tail d))
      simp only [roseDistHub]; omega

private lemma rose_dist_s3_cyc_diff (p : Fin 27) (k₁ k₂ : Fin 1351) :
    roseGraph.dist (.s3 p (.cyc k₁)) (.s3 p (.cyc k₂)) ≤
      cycArcDist 1352 (k₁.val + 1) (k₂.val + 1) := by
  have hlin : ∀ (a b : Fin 1351), a.val ≤ b.val →
      roseGraph.dist (.s3 p (.cyc a)) (.s3 p (.cyc b)) ≤ b.val - a.val := by
    intro a b hab
    obtain ⟨m, hm⟩ : ∃ m, b.val = a.val + m := ⟨b.val - a.val, by omega⟩
    have haux : ∀ d (hd : a.val + d < 1351),
        roseGraph.dist (.s3 p (.cyc a)) (.s3 p (.cyc ⟨a.val + d, hd⟩)) ≤ d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hadj : roseGraph.Adj (.s3 p (.cyc ⟨a.val + d, by omega⟩))
            (.s3 p (.cyc ⟨a.val + (d + 1), hd⟩)) := ⟨rfl, Or.inl (by dsimp; omega)⟩
        have htri := rose_connected.dist_triangle (u := .s3 p (.cyc a))
          (v := .s3 p (.cyc ⟨a.val + d, by omega⟩)) (w := .s3 p (.cyc ⟨a.val + (d + 1), hd⟩))
        have h2 : roseGraph.dist (.s3 p (.cyc ⟨a.val + d, by omega⟩))
            (.s3 p (.cyc ⟨a.val + (d + 1), hd⟩)) ≤ 1 :=
              SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
        omega
    have h := haux m (by omega)
    have heq : (⟨a.val + m, by omega⟩ : Fin 1351) = b := Fin.ext hm.symm
    rw [heq] at h
    omega
  have h1 : roseGraph.dist (.s3 p (.cyc k₁)) (.s3 p (.cyc k₂)) ≤
      if k₁.val ≤ k₂.val then k₂.val - k₁.val else k₁.val - k₂.val := by
    split_ifs with h
    · exact hlin k₁ k₂ h
    · rw [SimpleGraph.dist_comm]; exact hlin k₂ k₁ (by omega)
  have h2 : roseGraph.dist (.s3 p (.cyc k₁)) (.s3 p (.cyc k₂)) ≤
      1352 - (if k₁.val ≤ k₂.val then k₂.val - k₁.val else k₁.val - k₂.val) := by
    have htri := rose_connected.dist_triangle (u := .s3 p (.cyc k₁)) (v := .hub)
      (w := .s3 p (.cyc k₂))
    have hcomm : roseGraph.dist (.s3 p (.cyc k₁)) .hub = roseGraph.dist .hub (.s3 p (.cyc k₁)) :=
      roseGraph.dist_comm
    have hf1 : roseGraph.dist .hub (.s3 p (.cyc k₁)) ≤ k₁.val + 1 := by
      simpa using rose_dist_s3_cyc_fwd p k₁.val k₁.isLt
    have hb1 := rose_dist_s3_cyc_bwd p (1350 - k₁.val) (by omega)
    have heq1 : (⟨1350 - (1350 - k₁.val), by omega⟩ : Fin 1351) = k₁ := Fin.ext (by dsimp; omega)
    rw [heq1] at hb1
    have hf2 : roseGraph.dist .hub (.s3 p (.cyc k₂)) ≤ k₂.val + 1 := by
      simpa using rose_dist_s3_cyc_fwd p k₂.val k₂.isLt
    have hb2 := rose_dist_s3_cyc_bwd p (1350 - k₂.val) (by omega)
    have heq2 : (⟨1350 - (1350 - k₂.val), by omega⟩ : Fin 1351) = k₂ := Fin.ext (by dsimp; omega)
    rw [heq2] at hb2
    split_ifs <;> omega
  unfold cycArcDist
  split_ifs at h1 h2 ⊢ <;> omega

private lemma rose_dist_s1_cyc_diff (p : Fin 91) (k₁ k₂ : Fin 675) :
    roseGraph.dist (.s1 p (.cyc k₁)) (.s1 p (.cyc k₂)) ≤
      cycArcDist 676 (k₁.val + 1) (k₂.val + 1) := by
  have hlin : ∀ (a b : Fin 675), a.val ≤ b.val →
      roseGraph.dist (.s1 p (.cyc a)) (.s1 p (.cyc b)) ≤ b.val - a.val := by
    intro a b hab
    obtain ⟨m, hm⟩ : ∃ m, b.val = a.val + m := ⟨b.val - a.val, by omega⟩
    have haux : ∀ d (hd : a.val + d < 675),
        roseGraph.dist (.s1 p (.cyc a)) (.s1 p (.cyc ⟨a.val + d, hd⟩)) ≤ d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hadj : roseGraph.Adj (.s1 p (.cyc ⟨a.val + d, by omega⟩))
            (.s1 p (.cyc ⟨a.val + (d + 1), hd⟩)) := ⟨rfl, Or.inl (by dsimp; omega)⟩
        have htri := rose_connected.dist_triangle (u := .s1 p (.cyc a))
          (v := .s1 p (.cyc ⟨a.val + d, by omega⟩)) (w := .s1 p (.cyc ⟨a.val + (d + 1), hd⟩))
        have h2 : roseGraph.dist (.s1 p (.cyc ⟨a.val + d, by omega⟩))
            (.s1 p (.cyc ⟨a.val + (d + 1), hd⟩)) ≤ 1 :=
              SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
        omega
    have h := haux m (by omega)
    have heq : (⟨a.val + m, by omega⟩ : Fin 675) = b := Fin.ext hm.symm
    rw [heq] at h
    omega
  have h1 : roseGraph.dist (.s1 p (.cyc k₁)) (.s1 p (.cyc k₂)) ≤
      if k₁.val ≤ k₂.val then k₂.val - k₁.val else k₁.val - k₂.val := by
    split_ifs with h
    · exact hlin k₁ k₂ h
    · rw [SimpleGraph.dist_comm]; exact hlin k₂ k₁ (by omega)
  have h2 : roseGraph.dist (.s1 p (.cyc k₁)) (.s1 p (.cyc k₂)) ≤
      676 - (if k₁.val ≤ k₂.val then k₂.val - k₁.val else k₁.val - k₂.val) := by
    have htri := rose_connected.dist_triangle (u := .s1 p (.cyc k₁)) (v := .hub)
      (w := .s1 p (.cyc k₂))
    have hcomm : roseGraph.dist (.s1 p (.cyc k₁)) .hub = roseGraph.dist .hub (.s1 p (.cyc k₁)) :=
      roseGraph.dist_comm
    have hf1 : roseGraph.dist .hub (.s1 p (.cyc k₁)) ≤ k₁.val + 1 := by
      simpa using rose_dist_s1_cyc_fwd p k₁.val k₁.isLt
    have hb1 := rose_dist_s1_cyc_bwd p (674 - k₁.val) (by omega)
    have heq1 : (⟨674 - (674 - k₁.val), by omega⟩ : Fin 675) = k₁ := Fin.ext (by dsimp; omega)
    rw [heq1] at hb1
    have hf2 : roseGraph.dist .hub (.s1 p (.cyc k₂)) ≤ k₂.val + 1 := by
      simpa using rose_dist_s1_cyc_fwd p k₂.val k₂.isLt
    have hb2 := rose_dist_s1_cyc_bwd p (674 - k₂.val) (by omega)
    have heq2 : (⟨674 - (674 - k₂.val), by omega⟩ : Fin 675) = k₂ := Fin.ext (by dsimp; omega)
    rw [heq2] at hb2
    split_ifs <;> omega
  unfold cycArcDist
  split_ifs at h1 h2 ⊢ <;> omega

private lemma rose_dist_s3_tail_diff (p : Fin 27) (a : Fin 3) (d₁ d₂ : Fin 55) :
    roseGraph.dist (.s3 p (.tail a d₁)) (.s3 p (.tail a d₂)) ≤
      if d₁.val ≤ d₂.val then d₂.val - d₁.val else d₁.val - d₂.val := by
  have hlin : ∀ (x y : Fin 55), x.val ≤ y.val →
      roseGraph.dist (.s3 p (.tail a x)) (.s3 p (.tail a y)) ≤ y.val - x.val := by
    intro x y hxy
    obtain ⟨m, hm⟩ : ∃ m, y.val = x.val + m := ⟨y.val - x.val, by omega⟩
    have haux : ∀ d (hd : x.val + d < 55),
        roseGraph.dist (.s3 p (.tail a x)) (.s3 p (.tail a ⟨x.val + d, hd⟩)) ≤ d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hadj : roseGraph.Adj (.s3 p (.tail a ⟨x.val + d, by omega⟩))
            (.s3 p (.tail a ⟨x.val + (d + 1), hd⟩)) := ⟨rfl, rfl, Or.inl (by dsimp; omega)⟩
        have htri := rose_connected.dist_triangle (u := .s3 p (.tail a x))
          (v := .s3 p (.tail a ⟨x.val + d, by omega⟩))
          (w := .s3 p (.tail a ⟨x.val + (d + 1), hd⟩))
        have h2 : roseGraph.dist (.s3 p (.tail a ⟨x.val + d, by omega⟩))
            (.s3 p (.tail a ⟨x.val + (d + 1), hd⟩)) ≤ 1 :=
          SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
        omega
    have h := haux m (by omega)
    have heq : (⟨x.val + m, by omega⟩ : Fin 55) = y := Fin.ext hm.symm
    rw [heq] at h
    omega
  split_ifs with h
  · exact hlin d₁ d₂ h
  · rw [SimpleGraph.dist_comm]; exact hlin d₂ d₁ (by omega)

private lemma rose_dist_s1_tail_diff (p : Fin 91) (d₁ d₂ : Fin 55) :
    roseGraph.dist (.s1 p (.tail d₁)) (.s1 p (.tail d₂)) ≤
      if d₁.val ≤ d₂.val then d₂.val - d₁.val else d₁.val - d₂.val := by
  have hlin : ∀ (x y : Fin 55), x.val ≤ y.val →
      roseGraph.dist (.s1 p (.tail x)) (.s1 p (.tail y)) ≤ y.val - x.val := by
    intro x y hxy
    obtain ⟨m, hm⟩ : ∃ m, y.val = x.val + m := ⟨y.val - x.val, by omega⟩
    have haux : ∀ d (hd : x.val + d < 55),
        roseGraph.dist (.s1 p (.tail x)) (.s1 p (.tail ⟨x.val + d, hd⟩)) ≤ d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hadj : roseGraph.Adj (.s1 p (.tail ⟨x.val + d, by omega⟩))
            (.s1 p (.tail ⟨x.val + (d + 1), hd⟩)) := ⟨rfl, Or.inl (by dsimp; omega)⟩
        have htri := rose_connected.dist_triangle (u := .s1 p (.tail x))
          (v := .s1 p (.tail ⟨x.val + d, by omega⟩)) (w := .s1 p (.tail ⟨x.val + (d + 1), hd⟩))
        have h2 : roseGraph.dist (.s1 p (.tail ⟨x.val + d, by omega⟩))
            (.s1 p (.tail ⟨x.val + (d + 1), hd⟩)) ≤ 1 :=
          SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
        omega
    have h := haux m (by omega)
    have heq : (⟨x.val + m, by omega⟩ : Fin 55) = y := Fin.ext hm.symm
    rw [heq] at h
    omega
  split_ifs with h
  · exact hlin d₁ d₂ h
  · rw [SimpleGraph.dist_comm]; exact hlin d₂ d₁ (by omega)

/-- Exact closed-form distance theorem for `roseGraph`. -/
theorem rose_dist_eq (u v : RoseVert) : roseGraph.dist u v = roseDist u v := by
  apply le_antisymm
  · have viaHub : roseGraph.dist u v ≤ roseDistHub u + roseDistHub v := by
      have htri := rose_connected.dist_triangle (u := u) (v := .hub) (w := v)
      have hcomm : roseGraph.dist u .hub = roseGraph.dist .hub u := roseGraph.dist_comm
      have h1 := rose_dist_hub_le u
      have h2 := rose_dist_hub_le v
      omega
    cases u with
    | hub => simpa [roseDist, roseDistHub] using rose_dist_hub_le v
    | s3 p₁ v₁ =>
      cases v with
      | hub =>
        rw [SimpleGraph.dist_comm]
        simpa [roseDist, roseDistHub] using rose_dist_hub_le (.s3 p₁ v₁)
      | s3 p₂ v₂ =>
        simp only [roseDist]
        split_ifs with hp
        · subst hp
          cases v₁ with
          | cyc k₁ =>
            cases v₂ with
            | cyc k₂ => exact rose_dist_s3_cyc_diff p₁ k₁ k₂
            | tail a₂ d₂ =>
              have ha₂ : s3Attach a₂ - 1 < 1351 := by fin_cases a₂ <;> decide
              have ha2eq : s3Attach a₂ - 1 + 1 = s3Attach a₂ := by fin_cases a₂ <;> decide
              have htri := rose_connected.dist_triangle (u := .s3 p₁ (.cyc k₁))
                (v := .s3 p₁ (.cyc ⟨s3Attach a₂ - 1, ha₂⟩)) (w := .s3 p₁ (.tail a₂ d₂))
              have h1 := rose_dist_s3_cyc_diff p₁ k₁ ⟨s3Attach a₂ - 1, ha₂⟩
              dsimp only at h1; rw [ha2eq] at h1
              have h2 : roseGraph.dist (.s3 p₁ (.cyc ⟨s3Attach a₂ - 1, ha₂⟩))
                  (.s3 p₁ (.tail a₂ d₂)) ≤ d₂.val + 1 := by
                simpa using rose_dist_s3_tail p₁ a₂ d₂.val d₂.isLt
              simp only [s3DistLocal]; omega
          | tail a₁ d₁ =>
            have ha₁ : s3Attach a₁ - 1 < 1351 := by fin_cases a₁ <;> decide
            have ha1eq : s3Attach a₁ - 1 + 1 = s3Attach a₁ := by fin_cases a₁ <;> decide
            cases v₂ with
            | cyc k₂ =>
              have htri := rose_connected.dist_triangle (u := .s3 p₁ (.tail a₁ d₁))
                (v := .s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩)) (w := .s3 p₁ (.cyc k₂))
              have hcomm : roseGraph.dist (.s3 p₁ (.tail a₁ d₁))
                  (.s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩)) =
                  roseGraph.dist (.s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩))
                    (.s3 p₁ (.tail a₁ d₁)) := roseGraph.dist_comm
              have h1 : roseGraph.dist (.s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩))
                  (.s3 p₁ (.tail a₁ d₁)) ≤ d₁.val + 1 := by
                simpa using rose_dist_s3_tail p₁ a₁ d₁.val d₁.isLt
              have h2 := rose_dist_s3_cyc_diff p₁ ⟨s3Attach a₁ - 1, ha₁⟩ k₂
              dsimp only at h2; rw [ha1eq] at h2
              simp only [s3DistLocal]; omega
            | tail a₂ d₂ =>
              simp only [s3DistLocal]
              by_cases ha : a₁ = a₂
              · subst ha; simp only [↓reduceIte]; exact rose_dist_s3_tail_diff p₁ a₁ d₁ d₂
              · simp only [ha, ↓reduceIte]
                have ha₂ : s3Attach a₂ - 1 < 1351 := by fin_cases a₂ <;> decide
                have ha2eq : s3Attach a₂ - 1 + 1 = s3Attach a₂ := by fin_cases a₂ <;> decide
                have htri1 := rose_connected.dist_triangle (u := .s3 p₁ (.tail a₁ d₁))
                  (v := .s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩)) (w := .s3 p₁ (.tail a₂ d₂))
                have hcomm : roseGraph.dist (.s3 p₁ (.tail a₁ d₁))
                    (.s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩)) =
                    roseGraph.dist (.s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩))
                      (.s3 p₁ (.tail a₁ d₁)) := roseGraph.dist_comm
                have htri2 := rose_connected.dist_triangle
                  (u := .s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩))
                  (v := .s3 p₁ (.cyc ⟨s3Attach a₂ - 1, ha₂⟩)) (w := .s3 p₁ (.tail a₂ d₂))
                have h1 : roseGraph.dist (.s3 p₁ (.cyc ⟨s3Attach a₁ - 1, ha₁⟩))
                    (.s3 p₁ (.tail a₁ d₁)) ≤ d₁.val + 1 := by
                  simpa using rose_dist_s3_tail p₁ a₁ d₁.val d₁.isLt
                have h2 := rose_dist_s3_cyc_diff p₁ ⟨s3Attach a₁ - 1, ha₁⟩ ⟨s3Attach a₂ - 1, ha₂⟩
                dsimp only at h2; rw [ha1eq, ha2eq] at h2
                have h3 : roseGraph.dist (.s3 p₁ (.cyc ⟨s3Attach a₂ - 1, ha₂⟩))
                    (.s3 p₁ (.tail a₂ d₂)) ≤ d₂.val + 1 := by
                  simpa using rose_dist_s3_tail p₁ a₂ d₂.val d₂.isLt
                omega
        · exact viaHub
      | s1 _ _ => exact viaHub
    | s1 p₁ v₁ =>
      cases v with
      | hub =>
        rw [SimpleGraph.dist_comm]
        simpa [roseDist, roseDistHub] using rose_dist_hub_le (.s1 p₁ v₁)
      | s3 _ _ => exact viaHub
      | s1 p₂ v₂ =>
        simp only [roseDist]
        split_ifs with hp
        · subst hp
          cases v₁ with
          | cyc k₁ =>
            cases v₂ with
            | cyc k₂ => exact rose_dist_s1_cyc_diff p₁ k₁ k₂
            | tail d₂ =>
              have htri := rose_connected.dist_triangle (u := .s1 p₁ (.cyc k₁))
                (v := .s1 p₁ (.cyc ⟨337, by decide⟩)) (w := .s1 p₁ (.tail d₂))
              have h1 : roseGraph.dist (.s1 p₁ (.cyc k₁)) (.s1 p₁ (.cyc ⟨337, by decide⟩)) ≤
                  cycArcDist 676 (k₁.val + 1) 338 := by
                simpa using rose_dist_s1_cyc_diff p₁ k₁ ⟨337, by decide⟩
              have h2 : roseGraph.dist (.s1 p₁ (.cyc ⟨337, by decide⟩)) (.s1 p₁ (.tail d₂)) ≤
                  d₂.val + 1 := by
                simpa using rose_dist_s1_tail p₁ d₂.val d₂.isLt
              simp only [s1DistLocal]; omega
          | tail d₁ =>
            cases v₂ with
            | cyc k₂ =>
              have htri := rose_connected.dist_triangle (u := .s1 p₁ (.tail d₁))
                (v := .s1 p₁ (.cyc ⟨337, by decide⟩)) (w := .s1 p₁ (.cyc k₂))
              have hcomm : roseGraph.dist (.s1 p₁ (.tail d₁)) (.s1 p₁ (.cyc ⟨337, by decide⟩)) =
                  roseGraph.dist (.s1 p₁ (.cyc ⟨337, by decide⟩)) (.s1 p₁ (.tail d₁)) :=
                roseGraph.dist_comm
              have h1 : roseGraph.dist (.s1 p₁ (.cyc ⟨337, by decide⟩)) (.s1 p₁ (.tail d₁)) ≤
                  d₁.val + 1 := by
                simpa using rose_dist_s1_tail p₁ d₁.val d₁.isLt
              have h2 : roseGraph.dist (.s1 p₁ (.cyc ⟨337, by decide⟩)) (.s1 p₁ (.cyc k₂)) ≤
                  cycArcDist 676 338 (k₂.val + 1) := by
                simpa using rose_dist_s1_cyc_diff p₁ ⟨337, by decide⟩ k₂
              simp only [s1DistLocal]; omega
            | tail d₂ => exact rose_dist_s1_tail_diff p₁ d₁ d₂
        · exact viaHub
  · obtain ⟨p, hp⟩ := rose_connected.exists_walk_length_eq_dist u v
    rw [← hp]
    exact roseDist_le_walk_length p


end CounterexampleCactus

end Papers.arxiv_2307_08505
