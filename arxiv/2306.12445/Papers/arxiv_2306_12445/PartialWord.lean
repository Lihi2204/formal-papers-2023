module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Lichman, Michał Pawlikowski, Szymon
   Smolarek, Jarosław Swaczyna, "Free group of Hamel functions", arXiv:2306.12445,
   https://arxiv.org/abs/2306.12445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2306_12445.Preliminaries

/-!
# One-to-One Partial Functions, Reduced Word Paths, and Domain/Range Extensions

This module develops the calculus of one-to-one partial functions $f : \mathbb{R} \rightharpoonup
\mathbb{R}$ (`PartialBij`), partial compositions along reduced free-group words (`HasPath`,
`evalSteps`, `WordPLIF`), directed unions of partial bijections, and **Steps II and III**
(`main.tex:237-284`) of the proof of Theorem 1.
-/

@[expose] public section

noncomputable section

open Cardinal Function Module Set Submodule

namespace Papers.arxiv_2306_12445

/-! ### One-to-One Partial Functions on $\mathbb{R}$ (`main.tex:82, 122`) -/

/-- A one-to-one partial function $f : \mathbb{R} \rightharpoonup \mathbb{R}$ (`main.tex:82, 122`),
represented by its graph in $\mathbb{R}^2$ together with single-valuedness (`right_unique`) and
injectivity (`left_unique`). -/
structure PartialBij where
  /-- Graph of the one-to-one partial function as a subset of $\mathbb{R}^2$. -/
  graph : Set (ℝ × ℝ)
  /-- Single-valuedness: each domain element maps to at most one value. -/
  right_unique : ∀ ⦃x y₁ y₂ : ℝ⦄, (x, y₁) ∈ graph → (x, y₂) ∈ graph → y₁ = y₂
  /-- Injectivity: each range element has at most one preimage. -/
  left_unique : ∀ ⦃x₁ x₂ y : ℝ⦄, (x₁, y) ∈ graph → (x₂, y) ∈ graph → x₁ = x₂

namespace PartialBij

@[ext]
theorem ext {f g : PartialBij} (h : f.graph = g.graph) : f = g := by
  cases f
  cases g
  congr

instance instPartialOrder : PartialOrder PartialBij where
  le f g := f.graph ⊆ g.graph
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ext (Subset.antisymm h₁ h₂)

theorem le_def {f g : PartialBij} : f ≤ g ↔ f.graph ⊆ g.graph :=
  Iff.rfl

/-- The empty partial bijection $\emptyset$ (`main.tex:159`). -/
def empty : PartialBij where
  graph := ∅
  right_unique := by simp
  left_unique := by simp

@[simp]
theorem empty_graph : empty.graph = ∅ :=
  rfl

/-- Domain $\mathrm{dom}(f)$ of a one-to-one partial function (`main.tex:82`). -/
def dom (f : PartialBij) : Set ℝ :=
  {x | ∃ y, (x, y) ∈ f.graph}

/-- Range $\mathrm{rng}(f)$ of a one-to-one partial function (`main.tex:82`). -/
def rng (f : PartialBij) : Set ℝ :=
  {y | ∃ x, (x, y) ∈ f.graph}

/-- Set $\mathrm{dom}(f) \cup \mathrm{rng}(f)$ of all coordinates occurring in $f$. -/
def coords (f : PartialBij) : Set ℝ :=
  f.dom ∪ f.rng

@[simp]
theorem mem_dom_iff {f : PartialBij} {x : ℝ} : x ∈ f.dom ↔ ∃ y, (x, y) ∈ f.graph :=
  Iff.rfl

@[simp]
theorem mem_rng_iff {f : PartialBij} {y : ℝ} : y ∈ f.rng ↔ ∃ x, (x, y) ∈ f.graph :=
  Iff.rfl

theorem fst_mem_dom {f : PartialBij} {x y : ℝ} (h : (x, y) ∈ f.graph) : x ∈ f.dom :=
  ⟨y, h⟩

theorem snd_mem_rng {f : PartialBij} {x y : ℝ} (h : (x, y) ∈ f.graph) : y ∈ f.rng :=
  ⟨x, h⟩

theorem fst_mem_coords {f : PartialBij} {x y : ℝ} (h : (x, y) ∈ f.graph) : x ∈ f.coords :=
  Or.inl (fst_mem_dom h)

theorem snd_mem_coords {f : PartialBij} {x y : ℝ} (h : (x, y) ∈ f.graph) : y ∈ f.coords :=
  Or.inr (snd_mem_rng h)

theorem dom_mono {f g : PartialBij} (h : f ≤ g) : f.dom ⊆ g.dom := fun _ ⟨y, hy⟩ => ⟨y, h hy⟩

theorem rng_mono {f g : PartialBij} (h : f ≤ g) : f.rng ⊆ g.rng := fun _ ⟨x, hx⟩ => ⟨x, h hx⟩

/-- Relational inverse $f^{-1}$ of a one-to-one partial function. -/
def inv (f : PartialBij) : PartialBij where
  graph := Prod.swap '' f.graph
  right_unique := by
    rintro x y₁ y₂ ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl⟩
    exact f.left_unique hp₁ hp₂
  left_unique := by
    rintro x₁ x₂ y ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl⟩
    exact f.right_unique hp₁ hp₂

@[simp]
theorem mem_inv_graph {f : PartialBij} {x y : ℝ} :
    (x, y) ∈ f.inv.graph ↔ (y, x) ∈ f.graph := by
  simp [inv, Prod.exists, eq_comm]

@[simp]
theorem inv_inv (f : PartialBij) : f.inv.inv = f := by
  ext ⟨x, y⟩
  simp

@[simp]
theorem dom_inv (f : PartialBij) : f.inv.dom = f.rng := by
  ext x
  simp

@[simp]
theorem rng_inv (f : PartialBij) : f.inv.rng = f.dom := by
  ext y
  simp

@[simp]
theorem coords_inv (f : PartialBij) : f.inv.coords = f.coords := by
  simp [coords, union_comm]

theorem inv_mono {f g : PartialBij} (h : f ≤ g) : f.inv ≤ g.inv := by
  rintro ⟨x, y⟩ hxy
  exact mem_inv_graph.mpr (h (mem_inv_graph.mp hxy))

/-- Underlying Mathlib partial function `ℝ →. ℝ`. -/
def toPFun (f : PartialBij) : ℝ →. ℝ := fun x =>
  ⟨x ∈ f.dom, fun hx => Classical.choose hx⟩

@[simp]
theorem toPFun_graph (f : PartialBij) : f.toPFun.graph = f.graph := by
  ext ⟨x, y⟩
  change (∃ hx : x ∈ f.dom, Classical.choose hx = y) ↔ (x, y) ∈ f.graph
  constructor
  · rintro ⟨hx, heq⟩
    rw [← heq]
    exact Classical.choose_spec hx
  · intro hxy
    have hx : x ∈ f.dom := ⟨y, hxy⟩
    exact ⟨hx, f.right_unique (Classical.choose_spec hx) hxy⟩

theorem isPLIF_toPFun_iff (f : PartialBij) : IsPLIF f.toPFun ↔ LinearIndepOn ℚ id f.graph := by
  rw [isPLIF_iff, f.toPFun_graph]

/-- View a total permutation $e \in \mathrm{Perm}(\mathbb{R})$ as a `PartialBij`. -/
def ofPerm (e : Equiv.Perm ℝ) : PartialBij where
  graph := fnGraph e
  right_unique := by
    rintro x y₁ y₂ h₁ h₂
    rw [mem_fnGraph_iff] at h₁ h₂
    exact h₁.symm.trans h₂
  left_unique := by
    rintro x₁ x₂ y h₁ h₂
    rw [mem_fnGraph_iff] at h₁ h₂
    exact e.injective (h₁.trans h₂.symm)

@[simp]
theorem ofPerm_graph (e : Equiv.Perm ℝ) : (ofPerm e).graph = fnGraph e :=
  rfl

@[simp]
theorem ofPerm_inv (e : Equiv.Perm ℝ) : (ofPerm e).inv = ofPerm e⁻¹ := by
  ext ⟨x, y⟩
  simp only [mem_inv_graph, ofPerm_graph, mem_fnGraph_iff, Equiv.Perm.inv_def]
  exact ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [← h, e.apply_symm_apply]⟩

/-- Promote a `PartialBij` with $\mathrm{dom}(f) = \mathbb{R}$ and $\mathrm{rng}(f) = \mathbb{R}$
to a total permutation $e \in \mathrm{Perm}(\mathbb{R})$ (`main.tex:139`). -/
def toPerm (f : PartialBij) (hdom : f.dom = Set.univ) (hrng : f.rng = Set.univ) :
    Equiv.Perm ℝ where
  toFun x := Classical.choose (show x ∈ f.dom by rw [hdom]; trivial)
  invFun y := Classical.choose (show y ∈ f.rng by rw [hrng]; trivial)
  left_inv x := by
    have hx : x ∈ f.dom := by rw [hdom]; trivial
    have hxy : (x, Classical.choose hx) ∈ f.graph := Classical.choose_spec hx
    have hy : Classical.choose hx ∈ f.rng := by rw [hrng]; trivial
    have hyx : (Classical.choose hy, Classical.choose hx) ∈ f.graph := Classical.choose_spec hy
    exact f.left_unique hyx hxy
  right_inv y := by
    have hy : y ∈ f.rng := by rw [hrng]; trivial
    have hyx : (Classical.choose hy, y) ∈ f.graph := Classical.choose_spec hy
    have hx : Classical.choose hy ∈ f.dom := by rw [hdom]; trivial
    have hxy : (Classical.choose hy, Classical.choose hx) ∈ f.graph := Classical.choose_spec hx
    exact f.right_unique hxy hyx

@[simp]
theorem fnGraph_toPerm (f : PartialBij) (hdom : f.dom = Set.univ) (hrng : f.rng = Set.univ) :
    fnGraph (f.toPerm hdom hrng) = f.graph := by
  ext ⟨x, y⟩
  simp only [mem_fnGraph_iff]
  have hx : x ∈ f.dom := by rw [hdom]; trivial
  have hspec : (x, (f.toPerm hdom hrng) x) ∈ f.graph := Classical.choose_spec hx
  exact ⟨fun h => h ▸ hspec, fun hxy => f.right_unique hspec hxy⟩

@[simp]
theorem ofPerm_toPerm (f : PartialBij) (hdom : f.dom = Set.univ) (hrng : f.rng = Set.univ) :
    ofPerm (f.toPerm hdom hrng) = f :=
  ext (fnGraph_toPerm f hdom hrng)

/-- Enlarge a `PartialBij` by a single fresh pair $(x, y)$ with $x \notin \mathrm{dom}(f)$ and
$y \notin \mathrm{rng}(f)$ (`main.tex:245, 271`). -/
def insertPair (f : PartialBij) (x y : ℝ) (hx : x ∉ f.dom) (hy : y ∉ f.rng) : PartialBij where
  graph := insert (x, y) f.graph
  right_unique := by
    rintro a b₁ b₂ (h₁ | h₁) (h₂ | h₂)
    · injection h₁ with _ hb₁
      injection h₂ with _ hb₂
      exact hb₁.trans hb₂.symm
    · injection h₁ with ha _
      subst ha
      exact False.elim (hx ⟨b₂, h₂⟩)
    · injection h₂ with ha _
      subst ha
      exact False.elim (hx ⟨b₁, h₁⟩)
    · exact f.right_unique h₁ h₂
  left_unique := by
    rintro a₁ a₂ b (h₁ | h₁) (h₂ | h₂)
    · injection h₁ with ha₁ _
      injection h₂ with ha₂ _
      exact ha₁.trans ha₂.symm
    · injection h₁ with _ hb
      subst hb
      exact False.elim (hy ⟨a₂, h₂⟩)
    · injection h₂ with _ hb
      subst hb
      exact False.elim (hy ⟨a₁, h₁⟩)
    · exact f.left_unique h₁ h₂

@[simp]
theorem insertPair_graph (f : PartialBij) (x y : ℝ) (hx : x ∉ f.dom) (hy : y ∉ f.rng) :
    (f.insertPair x y hx hy).graph = insert (x, y) f.graph :=
  rfl

/-- Union of a directed family of one-to-one partial functions (`main.tex:136, 159`). -/
def directedSup {κ : Type*} (c : κ → PartialBij) (hc : Directed (· ≤ ·) c) : PartialBij where
  graph := ⋃ i, (c i).graph
  right_unique := by
    rintro x y₁ y₂ h₁ h₂
    rw [mem_iUnion] at h₁ h₂
    rcases h₁ with ⟨i, hi⟩
    rcases h₂ with ⟨j, hj⟩
    rcases hc i j with ⟨k, hik, hjk⟩
    exact (c k).right_unique (hik hi) (hjk hj)
  left_unique := by
    rintro x₁ x₂ y h₁ h₂
    rw [mem_iUnion] at h₁ h₂
    rcases h₁ with ⟨i, hi⟩
    rcases h₂ with ⟨j, hj⟩
    rcases hc i j with ⟨k, hik, hjk⟩
    exact (c k).left_unique (hik hi) (hjk hj)

@[simp]
theorem directedSup_graph {κ : Type*} (c : κ → PartialBij) (hc : Directed (· ≤ ·) c) :
    (directedSup c hc).graph = ⋃ i, (c i).graph :=
  rfl

end PartialBij

/-! ### Reduced Word Evaluation and Condition (I) (`WordPLIF`, `main.tex:119-121`) -/

/-- Formal inverse of a signed generator letter `(β, b)`. -/
def invLetter {ι : Type*} (p : ι × Bool) : ι × Bool :=
  (p.1, !p.2)

theorem invLetter_def {ι : Type*} (p : ι × Bool) : invLetter p = (p.1, !p.2) :=
  rfl

@[simp]
theorem invLetter_fst {ι : Type*} (p : ι × Bool) : (invLetter p).1 = p.1 :=
  rfl

@[simp]
theorem invLetter_snd {ι : Type*} (p : ι × Bool) : (invLetter p).2 = !p.2 :=
  rfl

@[simp]
theorem invLetter_invLetter {ι : Type*} (p : ι × Bool) : invLetter (invLetter p) = p := by
  rcases p with ⟨a, b⟩
  simp [invLetter]

/-- Single signed step $f_\beta^{+1}$ (`b = true`) or $f_\beta^{-1}$ (`b = false`). -/
def stepBij {ι : Type*} (F : ι → PartialBij) (p : ι × Bool) : PartialBij :=
  if p.2 then F p.1 else (F p.1).inv

@[simp]
theorem stepBij_true {ι : Type*} (F : ι → PartialBij) (β : ι) :
    stepBij F (β, true) = F β :=
  rfl

@[simp]
theorem stepBij_false {ι : Type*} (F : ι → PartialBij) (β : ι) :
    stepBij F (β, false) = (F β).inv :=
  rfl

@[simp]
theorem mem_stepBij_invLetter {ι : Type*} (F : ι → PartialBij) (p : ι × Bool) {x y : ℝ} :
    (x, y) ∈ (stepBij F (invLetter p)).graph ↔ (y, x) ∈ (stepBij F p).graph := by
  rcases p with ⟨β, (_ | _)⟩ <;> simp [invLetter, stepBij]

@[simp]
theorem stepBij_inv_family {ι : Type*} (F : ι → PartialBij) (p : ι × Bool) :
    stepBij (fun β => (F β).inv) p = stepBij F (invLetter p) := by
  rcases p with ⟨β, (_ | _)⟩ <;> simp [invLetter, stepBij]

/-- Relational path along a sequence `S : List (ι × Bool)` of signed steps applied left-to-right:
`S = [s₀, s₁, ..., s_{m-1}]` sends `x` to `z` iff `x = v₀ →^{s₀} v₁ → ... →^{s_{m-1}} v_m = z`. -/
def HasPath {ι : Type*} (F : ι → PartialBij) : List (ι × Bool) → ℝ → ℝ → Prop
  | [], x, z => x = z
  | p :: tl, x, z => ∃ y : ℝ, (x, y) ∈ (stepBij F p).graph ∧ HasPath F tl y z

@[simp]
theorem hasPath_nil {ι : Type*} (F : ι → PartialBij) (x z : ℝ) :
    HasPath F [] x z ↔ x = z :=
  Iff.rfl

@[simp]
theorem hasPath_cons {ι : Type*} (F : ι → PartialBij) (p : ι × Bool) (tl : List (ι × Bool))
    (x z : ℝ) :
    HasPath F (p :: tl) x z ↔ ∃ y : ℝ, (x, y) ∈ (stepBij F p).graph ∧ HasPath F tl y z :=
  Iff.rfl

theorem HasPath.mono {ι : Type*} {F G : ι → PartialBij} (hFG : ∀ β, F β ≤ G β) :
    ∀ {S : List (ι × Bool)} {x z : ℝ}, HasPath F S x z → HasPath G S x z
  | [], _, _, h => h
  | p :: _, _, _, ⟨y, hxy, htl⟩ => by
    refine ⟨y, ?_, HasPath.mono hFG htl⟩
    rcases p with ⟨β, (_ | _)⟩
    · exact PartialBij.inv_mono (hFG β) hxy
    · exact hFG β hxy

theorem hasPath_append {ι : Type*} (F : ι → PartialBij) :
    ∀ (S₁ S₂ : List (ι × Bool)) (x z : ℝ),
      HasPath F (S₁ ++ S₂) x z ↔ ∃ y : ℝ, HasPath F S₁ x y ∧ HasPath F S₂ y z
  | [], S₂, x, z => by simp
  | p :: tl, S₂, x, z => by
    simp only [List.cons_append, hasPath_cons, hasPath_append F tl S₂]
    constructor
    · rintro ⟨w, huw, y, hwy, hyz⟩
      exact ⟨y, ⟨w, huw, hwy⟩, hyz⟩
    · rintro ⟨y, ⟨w, huw, hwy⟩, hyz⟩
      exact ⟨w, huw, y, hwy, hyz⟩

theorem hasPath_inv_family {ι : Type*} (F : ι → PartialBij) :
    ∀ (S : List (ι × Bool)) (x z : ℝ),
      HasPath (fun β => (F β).inv) S x z ↔ HasPath F (S.map invLetter) x z
  | [], x, z => Iff.rfl
  | p :: tl, x, z => by
    simp [stepBij_inv_family, hasPath_inv_family F tl]

theorem hasPath_invRev {ι : Type*} (F : ι → PartialBij) :
    ∀ (S : List (ι × Bool)) (x z : ℝ),
      HasPath F (FreeGroup.invRev S) x z ↔ HasPath F S z x
  | [], x, z => by simp [FreeGroup.invRev, eq_comm]
  | p :: tl, x, z => by
    have hrev : FreeGroup.invRev (p :: tl) = FreeGroup.invRev tl ++ [invLetter p] := by
      rcases p with ⟨β, b⟩
      simp [FreeGroup.invRev, invLetter]
    rw [hrev, hasPath_append]
    simp only [hasPath_invRev F tl, hasPath_cons, hasPath_nil, exists_eq_right,
      mem_stepBij_invLetter]
    exact ⟨fun ⟨y, hyz, hyx⟩ => ⟨y, hyx, hyz⟩, fun ⟨y, hyx, hyz⟩ => ⟨y, hyz, hyx⟩⟩

/-- Composition of partial bijections along a step list `S` (`main.tex:111, 120, 137`). -/
def evalSteps {ι : Type*} (F : ι → PartialBij) (S : List (ι × Bool)) : PartialBij where
  graph := {q : ℝ × ℝ | HasPath F S q.1 q.2}
  right_unique := by
    intro x y₁ y₂ h₁ h₂
    induction S generalizing x with
    | nil => exact h₁.symm.trans h₂
    | cons p tl ih =>
      rcases h₁ with ⟨w₁, hw₁, htl₁⟩
      rcases h₂ with ⟨w₂, hw₂, htl₂⟩
      have hw : w₁ = w₂ := (stepBij F p).right_unique hw₁ hw₂
      subst hw
      exact ih htl₁ htl₂
  left_unique := by
    intro x₁ x₂ y h₁ h₂
    induction S generalizing x₁ x₂ with
    | nil => exact h₁.trans h₂.symm
    | cons p tl ih =>
      rcases h₁ with ⟨w₁, hw₁, htl₁⟩
      rcases h₂ with ⟨w₂, hw₂, htl₂⟩
      have hw : w₁ = w₂ := ih htl₁ htl₂
      subst hw
      exact (stepBij F p).left_unique hw₁ hw₂

@[simp]
theorem mem_evalSteps_graph {ι : Type*} (F : ι → PartialBij) (S : List (ι × Bool)) {x z : ℝ} :
    (x, z) ∈ (evalSteps F S).graph ↔ HasPath F S x z :=
  Iff.rfl

theorem evalSteps_mono {ι : Type*} {F G : ι → PartialBij} (hFG : ∀ β, F β ≤ G β)
    (S : List (ι × Bool)) : evalSteps F S ≤ evalSteps G S := fun ⟨_, _⟩ h =>
  HasPath.mono hFG h

theorem evalSteps_inv_family {ι : Type*} (F : ι → PartialBij) (S : List (ι × Bool)) :
    evalSteps (fun β => (F β).inv) S = evalSteps F (S.map invLetter) := by
  ext ⟨x, z⟩
  exact hasPath_inv_family F S x z

/-- Evaluation of `L.reverse` on total permutations `e : ι → Equiv.Perm ℝ` coincides with the
homomorphic image `FreeGroup.lift e (FreeGroup.mk L)` in `Equiv.Perm ℝ`. -/
theorem evalSteps_ofPerm_reverse {ι : Type*} (e : ι → Equiv.Perm ℝ) (L : List (ι × Bool)) :
    (evalSteps (fun β => PartialBij.ofPerm (e β)) L.reverse).graph =
      fnGraph (FreeGroup.lift e (FreeGroup.mk L)) := by
  ext ⟨x, z⟩
  simp only [mem_evalSteps_graph, mem_fnGraph_iff]
  induction L generalizing z with
  | nil =>
    simp only [List.reverse_nil, hasPath_nil, FreeGroup.lift_mk, List.map_nil, List.prod_nil,
      Equiv.Perm.one_apply]
  | cons p tl ih =>
    rw [List.reverse_cons, hasPath_append]
    rcases p with ⟨β, (_ | _)⟩
    · simp only [FreeGroup.lift_mk, List.map_cons, Bool.cond_false, List.prod_cons,
        Equiv.Perm.mul_apply, hasPath_cons, hasPath_nil, exists_eq_right, stepBij_false,
        PartialBij.ofPerm_inv, PartialBij.ofPerm_graph, mem_fnGraph_iff]
      simp only [FreeGroup.lift_mk] at ih
      constructor
      · rintro ⟨y, hy, hyz⟩
        rw [ih] at hy
        rw [hy, hyz]
      · intro hz
        exact ⟨_, (ih _).mpr rfl, hz⟩
    · simp only [FreeGroup.lift_mk, List.map_cons, Bool.cond_true, List.prod_cons,
        Equiv.Perm.mul_apply, hasPath_cons, hasPath_nil, exists_eq_right, stepBij_true,
        PartialBij.ofPerm_graph, mem_fnGraph_iff]
      simp only [FreeGroup.lift_mk] at ih
      constructor
      · rintro ⟨y, hy, hyz⟩
        rw [ih] at hy
        rw [hy, hyz]
      · intro hz
        exact ⟨_, (ih _).mpr rfl, hz⟩

theorem isReduced_map_invLetter {ι : Type*} {S : List (ι × Bool)} :
    FreeGroup.IsReduced (S.map invLetter) ↔ FreeGroup.IsReduced S := by
  induction S with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons,
        FreeGroup.isReduced_cons_cons, ← List.map_cons, ih]
      simp [invLetter]

private theorem isReduced_append_singleton {ι : Type*} {S : List (ι × Bool)} {p : ι × Bool} :
    FreeGroup.IsReduced (S ++ [p]) ↔
      FreeGroup.IsReduced S ∧ ∀ q, S.getLast? = some q → (q.1 = p.1 → q.2 = p.2) := by
  induction S with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      rw [List.cons_append, List.cons_append, FreeGroup.isReduced_cons_cons,
        ← List.cons_append, ih, FreeGroup.isReduced_cons_cons, List.getLast?_cons_cons,
        and_assoc]

theorem isReduced_reverse {ι : Type*} {L : List (ι × Bool)} :
    FreeGroup.IsReduced L.reverse ↔ FreeGroup.IsReduced L := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.reverse_cons, isReduced_append_singleton, ih]
    cases tl with
    | nil => simp
    | cons b rest =>
      rw [FreeGroup.isReduced_cons_cons, List.reverse_cons,
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp only [List.getLast?_singleton, Option.some.injEq, forall_eq']
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun hab => (h2 hab.symm).symm, h1⟩,
        fun ⟨h1, h2⟩ => ⟨h2, fun hab => (h1 hab.symm).symm⟩⟩

theorem isReduced_invRev {ι : Type*} {L : List (ι × Bool)} :
    FreeGroup.IsReduced (FreeGroup.invRev L) ↔ FreeGroup.IsReduced L := by
  have heq : FreeGroup.invRev L = L.reverse.map invLetter := by
    induction L with
    | nil => rfl
    | cons p tl ih =>
      rcases p with ⟨a, b⟩
      rw [FreeGroup.invRev, List.map_reverse] at ih ⊢
      rfl
  rw [heq, isReduced_map_invLetter, isReduced_reverse]

/-- Every word produced by `FreeGroup.toWord` is reduced. -/
theorem isReduced_toWord {ι : Type*} [DecidableEq ι] (w : FreeGroup ι) :
    FreeGroup.IsReduced w.toWord := by
  rw [FreeGroup.isReduced_iff_not_step]
  intro L₂ hstep
  have heq : FreeGroup.reduce w.toWord = L₂ :=
    FreeGroup.reduce.min (by rw [FreeGroup.reduce_toWord]; exact hstep.to_red)
  rw [FreeGroup.reduce_toWord] at heq
  have hlen := FreeGroup.Red.Step.length hstep
  rw [← heq] at hlen
  omega

/-- Inductive condition (I) of `main.tex:119-121`: every nonempty reduced word evaluated on $F$
belongs to $\mathrm{PLIF}$. -/
def WordPLIF {ι : Type*} (F : ι → PartialBij) : Prop :=
  ∀ S : List (ι × Bool), S ≠ [] → FreeGroup.IsReduced S →
    LinearIndepOn ℚ id (evalSteps F S).graph

theorem wordPLIF_iff {ι : Type*} {F : ι → PartialBij} :
    WordPLIF F ↔
      ∀ S : List (ι × Bool), S ≠ [] → FreeGroup.IsReduced S →
        LinearIndepOn ℚ id (evalSteps F S).graph :=
  Iff.rfl

theorem wordPLIF_empty {ι : Type*} : WordPLIF (fun _ : ι => PartialBij.empty) := by
  intro S hne _
  cases S with
  | nil => exact False.elim (hne rfl)
  | cons p tl =>
    have hemp : (evalSteps (fun _ : ι => PartialBij.empty) (p :: tl)).graph = ∅ := by
      ext ⟨x, z⟩
      rcases p with ⟨β, (_ | _)⟩ <;> simp [stepBij]
    rw [hemp]
    exact linearIndependent_empty ℚ (ℝ × ℝ)

theorem wordPLIF_inv_iff {ι : Type*} {F : ι → PartialBij} :
    WordPLIF (fun β => (F β).inv) ↔ WordPLIF F := by
  constructor
  · intro h S hne hred
    have hmap_ne : S.map invLetter ≠ [] := by simpa using hne
    have hmap_red : FreeGroup.IsReduced (S.map invLetter) := isReduced_map_invLetter.mpr hred
    have hli := h (S.map invLetter) hmap_ne hmap_red
    rw [evalSteps_inv_family, List.map_map] at hli
    have hid : invLetter ∘ invLetter = (id : ι × Bool → ι × Bool) :=
      funext invLetter_invLetter
    simpa [hid] using hli
  · intro h S hne hred
    rw [evalSteps_inv_family]
    exact h (S.map invLetter) (by simpa using hne) (isReduced_map_invLetter.mpr hred)

/-- Directed unions preserve `WordPLIF` (`main.tex:141, 159`). -/
theorem wordPLIF_directedSup {ι κ : Type*} [Nonempty κ] (c : κ → ι → PartialBij)
    (hdir : ∀ i j : κ, ∃ k : κ, ∀ β : ι, c i β ≤ c k β ∧ c j β ≤ c k β)
    (hplif : ∀ i : κ, WordPLIF (c i)) :
    WordPLIF (fun β => PartialBij.directedSup (fun i => c i β)
      (fun i j => let ⟨k, hk⟩ := hdir i j; ⟨k, (hk β).1, (hk β).2⟩)) := by
  let Fsup : ι → PartialBij := fun β =>
    PartialBij.directedSup (fun i => c i β)
      (fun i j => let ⟨k, hk⟩ := hdir i j; ⟨k, (hk β).1, (hk β).2⟩)
  have hpath_fin : ∀ (S : List (ι × Bool)) (x z : ℝ),
      HasPath Fsup S x z → ∃ i : κ, HasPath (c i) S x z := by
    intro S
    induction S with
    | nil =>
      intro x z hxz
      exact ⟨Classical.arbitrary κ, hxz⟩
    | cons p tl ih =>
      intro x z ⟨y, hxy, htl⟩
      have hstep_i : ∃ i₁ : κ, (x, y) ∈ (stepBij (c i₁) p).graph := by
        rcases p with ⟨β, (_ | _)⟩
        · simp only [stepBij_false, PartialBij.mem_inv_graph] at hxy ⊢
          exact mem_iUnion.mp hxy
        · simp only [stepBij_true] at hxy ⊢
          exact mem_iUnion.mp hxy
      rcases hstep_i with ⟨i₁, hi₁⟩
      rcases ih y z htl with ⟨i₂, hi₂⟩
      rcases hdir i₁ i₂ with ⟨k, hk⟩
      refine ⟨k, y, ?_, HasPath.mono (fun β => (hk β).2) hi₂⟩
      rcases p with ⟨β, (_ | _)⟩
      · exact PartialBij.inv_mono (hk β).1 hi₁
      · exact (hk β).1 hi₁
  intro S hne hred
  change LinearIndependent ℚ ((↑) : (evalSteps Fsup S).graph → ℝ × ℝ)
  rw [linearIndependent_iff']
  intro s g hsum
  classical
  have hex_stage : ∀ t : Finset (evalSteps Fsup S).graph,
      ∃ i : κ, ∀ q ∈ t, q.1 ∈ (evalSteps (c i) S).graph := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary κ, by simp⟩
    | insert a t _ ih =>
      rcases ih with ⟨i₁, hi₁⟩
      rcases hpath_fin S a.1.1 a.1.2 a.2 with ⟨i₂, hi₂⟩
      rcases hdir i₁ i₂ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqt
      · exact evalSteps_mono (fun β => (hk β).2) S hi₂
      · exact evalSteps_mono (fun β => (hk β).1) S (hi₁ q hqt)
  rcases hex_stage s with ⟨i₀, hi₀⟩
  let emb : { q // q ∈ s } → (evalSteps (c i₀) S).graph :=
    fun q => ⟨q.1.1, hi₀ q.1 q.2⟩
  have hemb_inj : Injective emb := by
    intro a b hab
    have hv : (emb a : ℝ × ℝ) = (emb b : ℝ × ℝ) := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext hv)
  have hli_sub : LinearIndependent ℚ (fun q : { q // q ∈ s } => (q.1.1 : ℝ × ℝ)) :=
    (hplif i₀ S hne hred).linearIndependent.comp emb hemb_inj
  rw [Fintype.linearIndependent_iff] at hli_sub
  have hsum_sub : ∑ q : { q // q ∈ s }, g q.1 • (q.1.1 : ℝ × ℝ) = 0 := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach s (fun q : (evalSteps Fsup S).graph => g q • (q : ℝ × ℝ))]
    exact hsum
  intro q hqs
  exact hli_sub (fun r => g r.1) hsum_sub ⟨q, hqs⟩

/-! ### Family Coordinate Sets and Steps II & III (`main.tex:237-284`) -/

/-- All real coordinates appearing in $\bigcup_{\beta} (\mathrm{dom}(F_\beta) \cup
\mathrm{rng}(F_\beta))$ (`main.tex:167, 243, 269`). -/
def familyCoords {ι : Type*} (F : ι → PartialBij) : Set ℝ :=
  ⋃ β : ι, (F β).coords

theorem mem_familyCoords_of_stepBij {ι : Type*} {F : ι → PartialBij} {p : ι × Bool} {x y : ℝ}
    (h : (x, y) ∈ (stepBij F p).graph) : x ∈ familyCoords F ∧ y ∈ familyCoords F := by
  rcases p with ⟨β, (_ | _)⟩
  · simp only [stepBij_false, PartialBij.mem_inv_graph] at h
    exact ⟨mem_iUnion.mpr ⟨β, (F β).snd_mem_coords h⟩,
      mem_iUnion.mpr ⟨β, (F β).fst_mem_coords h⟩⟩
  · exact ⟨mem_iUnion.mpr ⟨β, (F β).fst_mem_coords h⟩,
      mem_iUnion.mpr ⟨β, (F β).snd_mem_coords h⟩⟩

theorem mem_familyCoords_of_hasPath_nonempty {ι : Type*} {F : ι → PartialBij}
    {S : List (ι × Bool)} (hne : S ≠ []) {x z : ℝ} (h : HasPath F S x z) :
    x ∈ familyCoords F ∧ z ∈ familyCoords F := by
  induction S generalizing x with
  | nil => exact False.elim (hne rfl)
  | cons p tl ih =>
    rcases h with ⟨y, hxy, htl⟩
    have hx := (mem_familyCoords_of_stepBij hxy).1
    cases tl with
    | nil =>
      simp only [hasPath_nil] at htl
      subst htl
      exact ⟨hx, (mem_familyCoords_of_stepBij hxy).2⟩
    | cons q rest =>
      exact ⟨hx, (ih (List.cons_ne_nil q rest) htl).2⟩

theorem card_familyCoords_lt_of_card_iUnion_lt {ι : Type*} {F : ι → PartialBij}
    (hcard : #(⋃ β : ι, (F β).graph) < 𝔠) : #(familyCoords F) < 𝔠 := by
  let U : Set (ℝ × ℝ) := ⋃ β : ι, (F β).graph
  have hsub : familyCoords F ⊆ (Prod.fst '' U) ∪ (Prod.snd '' U) := by
    intro r hr
    rw [familyCoords, mem_iUnion] at hr
    rcases hr with ⟨β, ⟨y, hy⟩ | ⟨x, hx⟩⟩
    · exact Or.inl ⟨(r, y), mem_iUnion.mpr ⟨β, hy⟩, rfl⟩
    · exact Or.inr ⟨(x, r), mem_iUnion.mpr ⟨β, hx⟩, rfl⟩
  have h1 : #(Prod.fst '' U) ≤ #U := Cardinal.mk_image_le
  have h2 : #(Prod.snd '' U) ≤ #U := Cardinal.mk_image_le
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt <|
    (Cardinal.mk_union_le _ _).trans_lt <|
      Cardinal.add_lt_of_lt aleph0_le_continuum (h1.trans_lt hcard) (h2.trans_lt hcard)

/-- **Step II** of Theorem 1 (`main.tex:237-260`):
Given `WordPLIF F`, `#(familyCoords F) < 𝔠`, `β₀ : ι`, and `x₀ : ℝ`, we can extend `F` by at most
one pair so that `x₀ ∈ (F' β₀).dom` while preserving `WordPLIF`. -/
theorem exists_dom_extension_wordPLIF {ι : Type*} (F : ι → PartialBij)
    (hplif : WordPLIF F) (hcard : #(familyCoords F) < 𝔠) (β₀ : ι) (x₀ : ℝ) :
    ∃ F' : ι → PartialBij,
      (∀ β, F β ≤ F' β) ∧
      x₀ ∈ (F' β₀).dom ∧
      (⋃ β, (F' β).graph \ (F β).graph).Finite ∧
      WordPLIF F' := by
  classical
  by_cases hx₀ : x₀ ∈ (F β₀).dom
  · refine ⟨F, fun _ => le_rfl, hx₀, ?_, hplif⟩
    simp
  let A : Set ℝ := insert x₀ (familyCoords F)
  have hA_lt : #A < 𝔠 := by
    refine (Cardinal.mk_insert_le.trans ?_).trans_lt
      (Cardinal.add_lt_of_lt aleph0_le_continuum hcard (nat_lt_continuum 1))
    rfl
  rcases exists_notMem_span_rat_of_lt_continuum hA_lt with ⟨y, hy_span⟩
  have hy_not_A : y ∉ A := fun hyA => hy_span (subset_span hyA)
  have hy_ne_x₀ : y ≠ x₀ := fun h => hy_not_A (h ▸ mem_insert x₀ _)
  have hy_not_coords : y ∉ familyCoords F := fun h => hy_not_A (mem_insert_of_mem x₀ h)
  have hy_not_rng : y ∉ (F β₀).rng := fun h =>
    hy_not_coords (mem_iUnion.mpr ⟨β₀, Or.inr h⟩)
  let F' : ι → PartialBij := fun β =>
    if β = β₀ then (F β₀).insertPair x₀ y hx₀ hy_not_rng else F β
  have hle : ∀ β, F β ≤ F' β := by
    intro β
    by_cases hβ : β = β₀
    · subst hβ
      simp only [F', ↓reduceIte, PartialBij.le_def, PartialBij.insertPair_graph]
      exact subset_insert (x₀, y) (F β).graph
    · simp [F', hβ]
  have hdom : x₀ ∈ (F' β₀).dom := by
    simp only [F', ↓reduceIte, PartialBij.mem_dom_iff, PartialBij.insertPair_graph]
    exact ⟨y, mem_insert (x₀, y) _⟩
  have hfin : (⋃ β, (F' β).graph \ (F β).graph).Finite := by
    refine Set.Finite.subset (Set.finite_singleton (x₀, y)) ?_
    intro q hq
    rw [mem_iUnion] at hq
    rcases hq with ⟨β, hq₁, hq₂⟩
    by_cases hβ : β = β₀
    · subst hβ
      simp only [F', ↓reduceIte, PartialBij.insertPair_graph, mem_insert_iff] at hq₁
      rcases hq₁ with rfl | hmem
      · exact mem_singleton _
      · exact False.elim (hq₂ hmem)
    · simp only [F', hβ, ↓reduceIte] at hq₁
      exact False.elim (hq₂ hq₁)
  have hstep_iff : ∀ (p : ι × Bool) (a b : ℝ),
      (a, b) ∈ (stepBij F' p).graph ↔
        (a, b) ∈ (stepBij F p).graph ∨
        (p = (β₀, true) ∧ a = x₀ ∧ b = y) ∨
        (p = (β₀, false) ∧ a = y ∧ b = x₀) := by
    rintro ⟨β, (_ | _)⟩ a b
    · by_cases hβ : β = β₀
      · subst hβ
        simp only [stepBij_false, PartialBij.mem_inv_graph, F', ↓reduceIte,
          PartialBij.insertPair_graph, mem_insert_iff, Prod.mk.injEq, Prod.mk.injEq]
        tauto
      · simp [stepBij_false, F', hβ]
    · by_cases hβ : β = β₀
      · subst hβ
        simp only [stepBij_true, F', ↓reduceIte, PartialBij.insertPair_graph, mem_insert_iff,
          Prod.mk.injEq]
        tauto
      · simp [stepBij_true, F', hβ]
  have hno_from_y : ∀ (tl : List (ι × Bool)) (v : ℝ),
      FreeGroup.IsReduced ((β₀, true) :: tl) → HasPath F' tl y v → tl = [] ∧ v = y := by
    intro tl v hred hpath
    cases tl with
    | nil => exact ⟨rfl, hpath.symm⟩
    | cons q rest =>
      rcases hpath with ⟨z, hyz, _⟩
      rw [hstep_iff] at hyz
      rcases hyz with hold | ⟨_, hyx₀, _⟩ | ⟨hq, _, _⟩
      · exact False.elim (hy_not_coords (mem_familyCoords_of_stepBij hold).1)
      · exact False.elim (hy_ne_x₀ hyx₀)
      · subst hq
        rw [FreeGroup.isReduced_cons_cons] at hred
        exact Bool.noConfusion (hred.1 rfl)
  have hpath_class : ∀ (S : List (ι × Bool)) (u v : ℝ),
      FreeGroup.IsReduced S → HasPath F' S u v →
        HasPath F S u v ∨ (u = y ∧ v = y) ∨ (u = y ∧ v ∈ A) ∨ (u ∈ A ∧ v = y) := by
    intro S
    induction S with
    | nil =>
      intro u v _ huv
      exact Or.inl huv
    | cons p tl ih =>
      intro u v hred ⟨w, huw, htl⟩
      have hred_tl : FreeGroup.IsReduced tl := by
        cases tl with
        | nil => exact FreeGroup.IsReduced.nil
        | cons q rest => exact (FreeGroup.isReduced_cons_cons.mp hred).2
      rw [hstep_iff] at huw
      rcases huw with hold | ⟨hp, hu, hw⟩ | ⟨hp, hu, hw⟩
      · have huA : u ∈ A := mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold).1
        have hwA : w ∈ A := mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold).2
        rcases ih w v hred_tl htl with hF_tl | ⟨hwy, _⟩ | ⟨hwy, _⟩ | ⟨_, hvy⟩
        · exact Or.inl ⟨w, hold, hF_tl⟩
        · exact False.elim (hy_not_A (hwy ▸ hwA))
        · exact False.elim (hy_not_A (hwy ▸ hwA))
        · exact Or.inr (Or.inr (Or.inr ⟨huA, hvy⟩))
      · subst hp
        rw [hw] at htl
        rcases hno_from_y tl v hred htl with ⟨_, hv⟩
        exact Or.inr (Or.inr (Or.inr ⟨hu ▸ mem_insert x₀ _, hv⟩))
      · rw [hw] at htl
        rcases ih x₀ v hred_tl htl with hF_tl | ⟨hx₀y, _⟩ | ⟨hx₀y, _⟩ | ⟨_, hv⟩
        · cases tl with
          | nil =>
            simp only [hasPath_nil] at hF_tl
            exact Or.inr (Or.inr (Or.inl ⟨hu, hF_tl ▸ mem_insert x₀ _⟩))
          | cons q rest =>
            have hvA : v ∈ A := mem_insert_of_mem x₀
              (mem_familyCoords_of_hasPath_nonempty (List.cons_ne_nil q rest) hF_tl).2
            exact Or.inr (Or.inr (Or.inl ⟨hu, hvA⟩))
        · exact False.elim (hy_ne_x₀ hx₀y.symm)
        · exact False.elim (hy_ne_x₀ hx₀y.symm)
        · exact Or.inr (Or.inl ⟨hu, hv⟩)
  refine ⟨F', hle, hdom, hfin, ?_⟩
  intro S hne hred
  change LinearIndependent ℚ ((↑) : (evalSteps F' S).graph → ℝ × ℝ)
  rw [linearIndependent_iff']
  intro s g hsum
  have h1 : ∑ q ∈ s, g q • q.1.1 = 0 := by
    simpa using map_sum (LinearMap.fst ℚ ℝ ℝ)
      (fun q : (evalSteps F' S).graph => g q • (q : ℝ × ℝ)) s |>.symm.trans
      (congrArg Prod.fst hsum)
  have h2 : ∑ q ∈ s, g q • q.1.2 = 0 := by
    simpa using map_sum (LinearMap.snd ℚ ℝ ℝ)
      (fun q : (evalSteps F' S).graph => g q • (q : ℝ × ℝ)) s |>.symm.trans
      (congrArg Prod.snd hsum)
  have hcoord_mem_or_y : ∀ q : (evalSteps F' S).graph,
      (q.1.1 ∈ A ∨ q.1.1 = y) ∧ (q.1.2 ∈ A ∨ q.1.2 = y) := by
    intro q
    rcases hpath_class S q.1.1 q.1.2 hred q.2 with hF | ⟨h1y, h2y⟩ | ⟨h1y, h2A⟩ | ⟨h1A, h2y⟩
    · have hc := mem_familyCoords_of_hasPath_nonempty hne hF
      exact ⟨Or.inl (mem_insert_of_mem x₀ hc.1), Or.inl (mem_insert_of_mem x₀ hc.2)⟩
    · exact ⟨Or.inr h1y, Or.inr h2y⟩
    · exact ⟨Or.inr h1y, Or.inl h2A⟩
    · exact ⟨Or.inl h1A, Or.inr h2y⟩
  have hfst_y_zero : ∀ q ∈ s, q.1.1 = y → g q = 0 := by
    intro q₀ hq₀ hqy
    by_contra hg0
    have hrest : ∀ q ∈ s.erase q₀, q.1.1 ∈ A := by
      intro q hq
      rcases (hcoord_mem_or_y q).1 with hA | hy'
      · exact hA
      · have hne_q : q ≠ q₀ := (Finset.mem_erase.mp hq).1
        have hq_mem : (y, q.1.2) ∈ (evalSteps F' S).graph := by
          rw [← hy']
          exact q.2
        have hq₀_mem : (y, q₀.1.2) ∈ (evalSteps F' S).graph := by
          rw [← hqy]
          exact q₀.2
        have hv_eq : q.1.2 = q₀.1.2 := (evalSteps F' S).right_unique hq_mem hq₀_mem
        exact False.elim (hne_q (Subtype.ext (Prod.ext (hy'.trans hqy.symm) hv_eq)))
    have hsplit : g q₀ • y + ∑ q ∈ s.erase q₀, g q • q.1.1 = 0 := by
      simpa [hqy] using (Finset.add_sum_erase s (fun q => g q • q.1.1) hq₀).trans h1
    have hgy : g q₀ • y ∈ span ℚ A := by
      rw [eq_neg_of_add_eq_zero_left hsplit]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq => ?_)
      exact Submodule.smul_mem _ _ (subset_span (hrest q hq))
    have hy_in : y ∈ span ℚ A := by
      simpa [inv_smul_smul₀ hg0] using Submodule.smul_mem _ (g q₀)⁻¹ hgy
    exact hy_span hy_in
  have hsnd_y_zero : ∀ q ∈ s, q.1.2 = y → g q = 0 := by
    intro q₀ hq₀ hqy
    by_contra hg0
    have hrest : ∀ q ∈ s.erase q₀, q.1.2 ∈ A := by
      intro q hq
      rcases (hcoord_mem_or_y q).2 with hA | hy'
      · exact hA
      · have hne_q : q ≠ q₀ := (Finset.mem_erase.mp hq).1
        have hq_mem : (q.1.1, y) ∈ (evalSteps F' S).graph := by
          rw [← hy']
          exact q.2
        have hq₀_mem : (q₀.1.1, y) ∈ (evalSteps F' S).graph := by
          rw [← hqy]
          exact q₀.2
        have hu_eq : q.1.1 = q₀.1.1 := (evalSteps F' S).left_unique hq_mem hq₀_mem
        exact False.elim (hne_q (Subtype.ext (Prod.ext hu_eq (hy'.trans hqy.symm))))
    have hsplit : g q₀ • y + ∑ q ∈ s.erase q₀, g q • q.1.2 = 0 := by
      simpa [hqy] using (Finset.add_sum_erase s (fun q => g q • q.1.2) hq₀).trans h2
    have hgy : g q₀ • y ∈ span ℚ A := by
      rw [eq_neg_of_add_eq_zero_left hsplit]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq => ?_)
      exact Submodule.smul_mem _ _ (subset_span (hrest q hq))
    have hy_in : y ∈ span ℚ A := by
      simpa [inv_smul_smul₀ hg0] using Submodule.smul_mem _ (g q₀)⁻¹ hgy
    exact hy_span hy_in
  let s_old := s.filter (fun q => q.1 ∈ (evalSteps F S).graph)
  have hs_old_sum : ∑ q ∈ s_old, g q • (q : ℝ × ℝ) = 0 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not s
      (fun q => q.1 ∈ (evalSteps F S).graph) (fun q => g q • (q : ℝ × ℝ))).symm
    have hnew0 : ∑ q ∈ s.filter (fun q => q.1 ∉ (evalSteps F S).graph), g q • (q : ℝ × ℝ) = 0 :=
      Finset.sum_eq_zero fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hqs, hnotF⟩
        rcases hpath_class S q.1.1 q.1.2 hred q.2 with hF | ⟨h1y, _⟩ | ⟨h1y, _⟩ | ⟨_, h2y⟩
        · exact False.elim (hnotF hF)
        · simp [hfst_y_zero q hqs h1y]
        · simp [hfst_y_zero q hqs h1y]
        · simp [hsnd_y_zero q hqs h2y]
    rw [hsplit, hnew0, add_zero] at hsum
    exact hsum
  let emb : { q // q ∈ s_old } → (evalSteps F S).graph :=
    fun q => ⟨q.1.1, (Finset.mem_filter.mp q.2).2⟩
  have hemb_inj : Injective emb := by
    intro a b hab
    have hv : (emb a : ℝ × ℝ) = (emb b : ℝ × ℝ) := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext hv)
  have hli_old : LinearIndependent ℚ (fun q : { q // q ∈ s_old } => (q.1.1 : ℝ × ℝ)) :=
    (hplif S hne hred).linearIndependent.comp emb hemb_inj
  rw [Fintype.linearIndependent_iff] at hli_old
  have hsub_old : ∑ q : { q // q ∈ s_old }, g q.1 • (q.1.1 : ℝ × ℝ) = 0 := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach s_old (fun q : (evalSteps F' S).graph => g q • (q : ℝ × ℝ))]
    exact hs_old_sum
  intro q hqs
  by_cases hqF : q.1 ∈ (evalSteps F S).graph
  · exact hli_old (fun r => g r.1) hsub_old ⟨q, Finset.mem_filter.mpr ⟨hqs, hqF⟩⟩
  · rcases hpath_class S q.1.1 q.1.2 hred q.2 with hF | ⟨h1y, _⟩ | ⟨h1y, _⟩ | ⟨_, h2y⟩
    · exact False.elim (hqF hF)
    · exact hfst_y_zero q hqs h1y
    · exact hfst_y_zero q hqs h1y
    · exact hsnd_y_zero q hqs h2y

/-- **Step III** of Theorem 1 (`main.tex:262-284`):
Given `WordPLIF F`, `#(familyCoords F) < 𝔠`, `β₀ : ι`, and `x₀ : ℝ`, we can extend `F` by at most
one pair so that `x₀ ∈ (F' β₀).rng` while preserving `WordPLIF`. Obtained by duality from Step II
on `fun β => (F β).inv`. -/
theorem exists_rng_extension_wordPLIF {ι : Type*} (F : ι → PartialBij)
    (hplif : WordPLIF F) (hcard : #(familyCoords F) < 𝔠) (β₀ : ι) (x₀ : ℝ) :
    ∃ F' : ι → PartialBij,
      (∀ β, F β ≤ F' β) ∧
      x₀ ∈ (F' β₀).rng ∧
      (⋃ β, (F' β).graph \ (F β).graph).Finite ∧
      WordPLIF F' := by
  have hinv_plif : WordPLIF (fun β => (F β).inv) := wordPLIF_inv_iff.mpr hplif
  have hinv_card : #(familyCoords (fun β => (F β).inv)) < 𝔠 := by
    have heq : familyCoords (fun β => (F β).inv) = familyCoords F := by
      simp [familyCoords]
    rwa [heq]
  rcases exists_dom_extension_wordPLIF (fun β => (F β).inv) hinv_plif hinv_card β₀ x₀ with
    ⟨G, hGle, hGdom, hGfin, hGplif⟩
  refine ⟨fun β => (G β).inv, ?_, ?_, ?_, wordPLIF_inv_iff.mpr hGplif⟩
  · intro β
    simpa using PartialBij.inv_mono (hGle β)
  · simpa using hGdom
  · have himg : (⋃ β, ((G β).inv).graph \ (F β).graph) =
        Prod.swap '' (⋃ β, (G β).graph \ ((F β).inv).graph) := by
      ext ⟨u, v⟩
      simp [Prod.exists, eq_comm]
    rw [himg]
    exact hGfin.image Prod.swap

end Papers.arxiv_2306_12445
