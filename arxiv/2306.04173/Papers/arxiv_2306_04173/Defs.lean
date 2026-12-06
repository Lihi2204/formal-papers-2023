module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v2,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Core Definitions for Local Multigraph Edge Colouring

Shared definitions and definitional characterizations for Sections 1–2 of Clinton T. Conley,
Jan Grebík, and Oleg Pikhurko, *"Local version of Vizing's theorem for multi-graphs"*
(`arXiv:2306.04173v2`), strictly isolated in `namespace Papers.arxiv_2306_04173` on
Mathlib's multigraph carrier `Graph α β` and `TauCeti`'s `Graph.EdgeColoring`.

## Main declarations

- `Papers.arxiv_2306_04173.maxMultiplicityAt`: vertex maximum multiplicity $\pi(x)$.
- `Papers.arxiv_2306_04173.IsLocalEdgeColoring`: total local edge colouring (`eq:main`).
- `Papers.arxiv_2306_04173.IsProperPartialColoring`,
  `Papers.arxiv_2306_04173.IsColorMissing`,
  `Papers.arxiv_2306_04173.IsLocalPartialColoring`,
  `Papers.arxiv_2306_04173.IsProperLocalKColoring`: partial proper local `[k]`-colourings
  (`eq:Locality`).
- `Papers.arxiv_2306_04173.coloredDegree`, `Papers.arxiv_2306_04173.missingColors`,
  `Papers.arxiv_2306_04173.safeColors`, `Papers.arxiv_2306_04173.potential`: coloured degree
  $d_\phi(z)$, missing colours $\overline{\phi}(x)$, safe colours $\widetilde{\phi}(x)$, and
  potential $\Phi(\phi)$.
- `Papers.arxiv_2306_04173.IsPhiChain`, `Papers.arxiv_2306_04173.stepShift`,
  `Papers.arxiv_2306_04173.chainShift`, `Papers.arxiv_2306_04173.IsSafeTwoChain`,
  `Papers.arxiv_2306_04173.IsSafeChain`: $\phi$-chains, shifts, and $\phi$-safe chains.
- `Papers.arxiv_2306_04173.kempeSimpleGraph`: the $\{\alpha_0, \beta_0\}$-Kempe simple graph.

## Source correspondence

- Sec. 1, lines 105–108 (`eq:main`): `IsLocalEdgeColoring`.
- Sec. 2, lines 136–157 (`eq:Locality`): `maxMultiplicityAt`, `IsProperPartialColoring`,
  `IsColorMissing`, `IsLocalPartialColoring`, `IsProperLocalKColoring`, `IsPhiChain`,
  `stepShift`, `chainShift`, `IsSafeTwoChain`, `IsSafeChain`, `kempeSimpleGraph`.
- Sec. 2, lines 168–180 & Sec. 3, line 220: `missingColors`, `safeColors`, `potential`,
  `coloredDegree`.
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set
open scoped Graph

section CoreDefs

variable {α β : Type*} {G : Graph α β}

/-- Maximum edge multiplicity $\pi(x) := \sup_{y \in V(G) \setminus \{x\}} \pi(x, y)$ at `x`
(`0` if `V(G) \setminus \{x\}` is empty or multiplicities at `x` are unbounded above). -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxMultiplicityAt (G : Graph α β) (x : α) : ℕ :=
  sSup ((G.edgeMultiplicity x) '' (V(G) \ {x}))

theorem maxMultiplicityAt_def (G : Graph α β) (x : α) :
    maxMultiplicityAt G x = sSup ((G.edgeMultiplicity x) '' (V(G) \ {x})) := rfl

/-- A proper edge colouring `ϕ : G.EdgeColoring ℕ+` is **local** if for every `G.IsLink e.1 x y`,
`(ϕ e : ℕ) ≤ max (G.degree x + maxMultiplicityAt G x) (G.degree y + maxMultiplicityAt G y)`. -/
@[expose, nolint defsWithUnderscore]
def IsLocalEdgeColoring (G : Graph α β) (ϕ : G.EdgeColoring ℕ+) : Prop :=
  ∀ ⦃e : E(G)⦄ ⦃x y : α⦄, G.IsLink e.1 x y →
    (ϕ e : ℕ) ≤ max (G.degree x + maxMultiplicityAt G x) (G.degree y + maxMultiplicityAt G y)

theorem isLocalEdgeColoring_def (G : Graph α β) (ϕ : G.EdgeColoring ℕ+) :
    IsLocalEdgeColoring G ϕ = (∀ ⦃e : E(G)⦄ ⦃x y : α⦄, G.IsLink e.1 x y → (ϕ e : ℕ) ≤
      max (G.degree x + maxMultiplicityAt G x) (G.degree y + maxMultiplicityAt G y)) := rfl

@[simp, grind =]
theorem isLocalEdgeColoring_iff {G : Graph α β} {ϕ : G.EdgeColoring ℕ+} :
    IsLocalEdgeColoring G ϕ ↔ ∀ ⦃e : E(G)⦄ ⦃x y : α⦄, G.IsLink e.1 x y → (ϕ e : ℕ) ≤
      max (G.degree x + maxMultiplicityAt G x) (G.degree y + maxMultiplicityAt G y) := Iff.rfl

/-- A partial edge colouring `ϕ : E(G) → Option ℕ+` is **proper** if no two distinct incident
edges receive the same colour. -/
@[expose, nolint defsWithUnderscore]
def IsProperPartialColoring (G : Graph α β) (ϕ : E(G) → Option ℕ+) : Prop :=
  ∀ ⦃e₁ e₂ : E(G)⦄ ⦃x : α⦄ ⦃c : ℕ+⦄,
    G.Inc e₁.1 x → G.Inc e₂.1 x → ϕ e₁ = some c → ϕ e₂ = some c → e₁ = e₂

theorem isProperPartialColoring_def (G : Graph α β) (ϕ : E(G) → Option ℕ+) :
    IsProperPartialColoring G ϕ = (∀ ⦃e₁ e₂ : E(G)⦄ ⦃x : α⦄ ⦃c : ℕ+⦄,
      G.Inc e₁.1 x → G.Inc e₂.1 x → ϕ e₁ = some c → ϕ e₂ = some c → e₁ = e₂) := rfl

@[simp, grind =]
theorem isProperPartialColoring_iff {G : Graph α β} {ϕ : E(G) → Option ℕ+} :
    IsProperPartialColoring G ϕ ↔ ∀ ⦃e₁ e₂ : E(G)⦄ ⦃x : α⦄ ⦃c : ℕ+⦄,
      G.Inc e₁.1 x → G.Inc e₂.1 x → ϕ e₁ = some c → ϕ e₂ = some c → e₁ = e₂ := Iff.rfl

/-- A colour `c : ℕ+` is **missing** at `x` under `ϕ` if no edge incident to `x` has colour `c`.
-/
@[expose, nolint defsWithUnderscore]
def IsColorMissing (G : Graph α β) (ϕ : E(G) → Option ℕ+) (x : α) (c : ℕ+) : Prop :=
  ∀ ⦃e : E(G)⦄, G.Inc e.1 x → ϕ e ≠ some c

theorem isColorMissing_def (G : Graph α β) (ϕ : E(G) → Option ℕ+) (x : α) (c : ℕ+) :
    IsColorMissing G ϕ x c = (∀ ⦃e : E(G)⦄, G.Inc e.1 x → ϕ e ≠ some c) := rfl

@[grind =]
theorem isColorMissing_iff {G : Graph α β} {ϕ : E(G) → Option ℕ+} {x : α} {c : ℕ+} :
    IsColorMissing G ϕ x c ↔ ∀ ⦃e : E(G)⦄, G.Inc e.1 x → ϕ e ≠ some c := Iff.rfl

/-- A partial colouring `ϕ : E(G) → Option ℕ+` is **local** if every coloured edge `ϕ e = some c`
has an incident vertex `x` with `(c : ℕ) ≤ G.degree x + maxMultiplicityAt G x`. -/
@[expose, nolint defsWithUnderscore]
def IsLocalPartialColoring (G : Graph α β) (ϕ : E(G) → Option ℕ+) : Prop :=
  ∀ ⦃e : E(G)⦄ ⦃c : ℕ+⦄, ϕ e = some c →
    ∃ x : α, G.Inc e.1 x ∧ (c : ℕ) ≤ G.degree x + maxMultiplicityAt G x

theorem isLocalPartialColoring_def (G : Graph α β) (ϕ : E(G) → Option ℕ+) :
    IsLocalPartialColoring G ϕ = (∀ ⦃e : E(G)⦄ ⦃c : ℕ+⦄, ϕ e = some c →
      ∃ x : α, G.Inc e.1 x ∧ (c : ℕ) ≤ G.degree x + maxMultiplicityAt G x) := rfl

@[simp, grind =]
theorem isLocalPartialColoring_iff {G : Graph α β} {ϕ : E(G) → Option ℕ+} :
    IsLocalPartialColoring G ϕ ↔ ∀ ⦃e : E(G)⦄ ⦃c : ℕ+⦄, ϕ e = some c →
      ∃ x : α, G.Inc e.1 x ∧ (c : ℕ) ≤ G.degree x + maxMultiplicityAt G x := Iff.rfl

/-- A `[k]`-valued **proper local partial edge colouring**: proper, local, and every assigned
colour `c` satisfies `(c : ℕ) ≤ k`. -/
@[expose, nolint defsWithUnderscore]
def IsProperLocalKColoring (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) : Prop :=
  IsProperPartialColoring G ϕ ∧ IsLocalPartialColoring G ϕ ∧
    ∀ ⦃e : E(G)⦄ ⦃c : ℕ+⦄, ϕ e = some c → (c : ℕ) ≤ k

theorem isProperLocalKColoring_def (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) :
    IsProperLocalKColoring G k ϕ = (IsProperPartialColoring G ϕ ∧ IsLocalPartialColoring G ϕ ∧
      ∀ ⦃e : E(G)⦄ ⦃c : ℕ+⦄, ϕ e = some c → (c : ℕ) ≤ k) := rfl

@[simp, grind =]
theorem isProperLocalKColoring_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+} :
    IsProperLocalKColoring G k ϕ ↔ IsProperPartialColoring G ϕ ∧ IsLocalPartialColoring G ϕ ∧
      ∀ ⦃e : E(G)⦄ ⦃c : ℕ+⦄, ϕ e = some c → (c : ℕ) ≤ k := Iff.rfl

/-- Coloured vertex degree $d_\phi(z) := |\{e \in \mathrm{dom}(\phi) : e \ni z\}|$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coloredDegree (G : Graph α β) (ϕ : E(G) → Option ℕ+) (z : α) : ℕ :=
  {e : E(G) | (ϕ e).isSome ∧ G.Inc e.1 z}.ncard

theorem coloredDegree_def (G : Graph α β) (ϕ : E(G) → Option ℕ+) (z : α) :
    coloredDegree G ϕ z = {e : E(G) | (ϕ e).isSome ∧ G.Inc e.1 z}.ncard := rfl

/-- The finite set $\overline{\phi}(x) := [1, k] \setminus \{\phi(e) : e \ni x\}$ of missing
colours in `Finset.Icc 1 k` at vertex `x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def missingColors (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (x : α) :
    Finset ℕ := by
  classical
  exact (Finset.Icc 1 k).filter fun c ↦
    ∀ ⦃e : E(G)⦄ ⦃a : ℕ+⦄, G.Inc e.1 x → ϕ e = some a → (a : ℕ) ≠ c

@[simp, grind =]
theorem mem_missingColors_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+} {x : α} {c : ℕ} :
    c ∈ missingColors G k ϕ x ↔
      1 ≤ c ∧ c ≤ k ∧ ∀ ⦃e : E(G)⦄ ⦃a : ℕ+⦄, G.Inc e.1 x → ϕ e = some a → (a : ℕ) ≠ c := by
  classical
  unfold missingColors
  simp [and_assoc]

/-- The finite set $\widetilde{\phi}(x) := \overline{\phi}(x) \cap [1, d(x) + \pi(x)]$ of safe
colours at `x` under `ϕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def safeColors (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (x : α) : Finset ℕ :=
  missingColors G k ϕ x ∩ Finset.Icc 1 (G.degree x + maxMultiplicityAt G x)

theorem safeColors_def (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) (x : α) :
    safeColors G k ϕ x =
      missingColors G k ϕ x ∩ Finset.Icc 1 (G.degree x + maxMultiplicityAt G x) := rfl

@[simp, grind =]
theorem mem_safeColors_iff {G : Graph α β} {k : ℕ} {ϕ : E(G) → Option ℕ+} {x : α} {c : ℕ} :
    c ∈ safeColors G k ϕ x ↔
      1 ≤ c ∧ c ≤ k ∧ c ≤ G.degree x + maxMultiplicityAt G x ∧
        ∀ ⦃e : E(G)⦄ ⦃a : ℕ+⦄, G.Inc e.1 x → ϕ e = some a → (a : ℕ) ≠ c := by
  rw [safeColors_def, Finset.mem_inter, mem_missingColors_iff, Finset.mem_Icc]
  tauto

/-- Potential function $\Phi(\phi) := \sum_{x \in V(G)} |\widetilde{\phi}(x)|$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def potential (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) : ℕ :=
  ∑' x : V(G), (safeColors G k ϕ x.1).card

theorem potential_def (G : Graph α β) (k : ℕ) (ϕ : E(G) → Option ℕ+) :
    potential G k ϕ = ∑' x : V(G), (safeColors G k ϕ x.1).card := rfl

/-- A **$\phi$-chain** in `G` is a nonempty list `C : List E(G)` of distinct edges with `C[0]`
uncoloured, `C[i]` coloured for `0 < i < C.length`, and consecutive edges sharing a unique vertex.
-/
@[expose, nolint defsWithUnderscore]
def IsPhiChain (G : Graph α β) (ϕ : E(G) → Option ℕ+) (C : List E(G)) : Prop :=
  C ≠ [] ∧ C.Nodup ∧ (∀ hne : C ≠ [], ϕ (C[0]'(List.length_pos_of_ne_nil hne)) = none) ∧
    (∀ (i : ℕ) (hi : i < C.length), 0 < i → (ϕ (C[i]'hi)).isSome) ∧
    ∀ (i : ℕ) (hi : i + 1 < C.length),
      ∃! x : α, G.Inc (C[i]'(Nat.lt_of_succ_lt hi)).1 x ∧ G.Inc (C[i + 1]'hi).1 x

theorem isPhiChain_def (G : Graph α β) (ϕ : E(G) → Option ℕ+) (C : List E(G)) :
    IsPhiChain G ϕ C = (C ≠ [] ∧ C.Nodup ∧
      (∀ hne : C ≠ [], ϕ (C[0]'(List.length_pos_of_ne_nil hne)) = none) ∧
      (∀ (i : ℕ) (hi : i < C.length), 0 < i → (ϕ (C[i]'hi)).isSome) ∧
      ∀ (i : ℕ) (hi : i + 1 < C.length),
        ∃! x : α, G.Inc (C[i]'(Nat.lt_of_succ_lt hi)).1 x ∧ G.Inc (C[i + 1]'hi).1 x) := rfl

@[grind =]
theorem isPhiChain_iff {G : Graph α β} {ϕ : E(G) → Option ℕ+} {C : List E(G)} :
    IsPhiChain G ϕ C ↔ C ≠ [] ∧ C.Nodup ∧
      (∀ hne : C ≠ [], ϕ (C[0]'(List.length_pos_of_ne_nil hne)) = none) ∧
      (∀ (i : ℕ) (hi : i < C.length), 0 < i → (ϕ (C[i]'hi)).isSome) ∧
      ∀ (i : ℕ) (hi : i + 1 < C.length),
        ∃! x : α, G.Inc (C[i]'(Nat.lt_of_succ_lt hi)).1 x ∧ G.Inc (C[i + 1]'hi).1 x := Iff.rfl

/-- One-step shift `stepShift ϕ e₁ e₂` moving the colour of `e₂` to `e₁` and uncolouring `e₂`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stepShift (ϕ : E(G) → Option ℕ+) (e₁ e₂ : E(G)) : E(G) → Option ℕ+ := by
  classical
  exact fun f ↦ if f = e₂ then none else if f = e₁ then ϕ e₂ else ϕ f

@[simp]
theorem stepShift_apply_left (ϕ : E(G) → Option ℕ+) {e₁ e₂ : E(G)} (hne : e₁ ≠ e₂) :
    stepShift ϕ e₁ e₂ e₁ = ϕ e₂ := by
  classical
  unfold stepShift
  simp [hne]

@[simp]
theorem stepShift_apply_right (ϕ : E(G) → Option ℕ+) (e₁ e₂ : E(G)) :
    stepShift ϕ e₁ e₂ e₂ = none := by
  classical
  unfold stepShift
  simp

@[simp]
theorem stepShift_apply_of_ne (ϕ : E(G) → Option ℕ+) {e₁ e₂ f : E(G)}
    (h1 : f ≠ e₁) (h2 : f ≠ e₂) : stepShift ϕ e₁ e₂ f = ϕ f := by
  classical
  unfold stepShift
  simp [h1, h2]

/-- Shift of `ϕ` along `C : List E(G)`, moving colours one step towards the head and uncolouring
the last edge. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chainShift (ϕ : E(G) → Option ℕ+) : List E(G) → (E(G) → Option ℕ+)
  | [] => ϕ
  | [e] => by classical exact fun f ↦ if f = e then none else ϕ f
  | e₁ :: e₂ :: rest => chainShift (stepShift ϕ e₁ e₂) (e₂ :: rest)

@[simp]
theorem chainShift_nil (ϕ : E(G) → Option ℕ+) : chainShift ϕ [] = ϕ := rfl

@[simp]
theorem chainShift_singleton_self (ϕ : E(G) → Option ℕ+) (e : E(G)) :
    chainShift ϕ [e] e = none := by
  classical
  simp [chainShift]

@[simp]
theorem chainShift_singleton_of_ne (ϕ : E(G) → Option ℕ+) {e f : E(G)} (hne : f ≠ e) :
    chainShift ϕ [e] f = ϕ f := by
  classical
  simp [chainShift, hne]

@[simp]
theorem chainShift_cons_cons (ϕ : E(G) → Option ℕ+) (e₁ e₂ : E(G)) (rest : List E(G)) :
    chainShift ϕ (e₁ :: e₂ :: rest) = chainShift (stepShift ϕ e₁ e₂) (e₂ :: rest) := rfl

/-- A 2-edge $\phi$-chain `[e, e']` is **$\phi$-safe** if `e = xy`, `e' = xz`, `y ≠ z`,
`ϕ e = none`, `ϕ e' = some c`, `(c : ℕ) ≤ G.degree y + maxMultiplicityAt G y`, and `c` is missing
at `y` under `ϕ`. -/
@[expose, nolint defsWithUnderscore]
def IsSafeTwoChain (G : Graph α β) (ϕ : E(G) → Option ℕ+) (e e' : E(G)) : Prop :=
  ∃ (x y z : α) (c : ℕ+), G.IsLink e.1 x y ∧ G.IsLink e'.1 x z ∧ y ≠ z ∧
    ϕ e = none ∧ ϕ e' = some c ∧ (c : ℕ) ≤ G.degree y + maxMultiplicityAt G y ∧
    IsColorMissing G ϕ y c

theorem isSafeTwoChain_def (G : Graph α β) (ϕ : E(G) → Option ℕ+) (e e' : E(G)) :
    IsSafeTwoChain G ϕ e e' = (∃ (x y z : α) (c : ℕ+), G.IsLink e.1 x y ∧ G.IsLink e'.1 x z ∧
      y ≠ z ∧ ϕ e = none ∧ ϕ e' = some c ∧ (c : ℕ) ≤ G.degree y + maxMultiplicityAt G y ∧
      IsColorMissing G ϕ y c) := rfl

@[simp, grind =]
theorem isSafeTwoChain_iff {G : Graph α β} {ϕ : E(G) → Option ℕ+} {e e' : E(G)} :
    IsSafeTwoChain G ϕ e e' ↔ ∃ (x y z : α) (c : ℕ+), G.IsLink e.1 x y ∧ G.IsLink e'.1 x z ∧
      y ≠ z ∧ ϕ e = none ∧ ϕ e' = some c ∧ (c : ℕ) ≤ G.degree y + maxMultiplicityAt G y ∧
      IsColorMissing G ϕ y c := Iff.rfl

/-- A $\phi$-chain `C` is **$\phi$-safe** if every 1-edge step `(C[i], C[i + 1])` is safe with
respect to `chainShift ϕ (C.take (i + 1))`. -/
@[expose, nolint defsWithUnderscore]
def IsSafeChain (G : Graph α β) (ϕ : E(G) → Option ℕ+) (C : List E(G)) : Prop :=
  IsPhiChain G ϕ C ∧ ∀ (i : ℕ) (hi : i + 1 < C.length),
    IsSafeTwoChain G (chainShift ϕ (C.take (i + 1)))
      (C[i]'(Nat.lt_of_succ_lt hi)) (C[i + 1]'hi)

theorem isSafeChain_def (G : Graph α β) (ϕ : E(G) → Option ℕ+) (C : List E(G)) :
    IsSafeChain G ϕ C = (IsPhiChain G ϕ C ∧ ∀ (i : ℕ) (hi : i + 1 < C.length),
      IsSafeTwoChain G (chainShift ϕ (C.take (i + 1)))
        (C[i]'(Nat.lt_of_succ_lt hi)) (C[i + 1]'hi)) := rfl

@[grind =]
theorem isSafeChain_iff {G : Graph α β} {ϕ : E(G) → Option ℕ+} {C : List E(G)} :
    IsSafeChain G ϕ C ↔ IsPhiChain G ϕ C ∧ ∀ (i : ℕ) (hi : i + 1 < C.length),
      IsSafeTwoChain G (chainShift ϕ (C.take (i + 1)))
        (C[i]'(Nat.lt_of_succ_lt hi)) (C[i + 1]'hi) := Iff.rfl

/-- The `{α₀, β₀}`-Kempe simple graph on `α` induced by `ϕ`. -/
@[expose, nolint defsWithUnderscore]
def kempeSimpleGraph (G : Graph α β) (ϕ : E(G) → Option ℕ+) (α₀ β₀ : ℕ+) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ e : E(G), G.IsLink e.1 u v ∧ (ϕ e = some α₀ ∨ ϕ e = some β₀)
  symm := ⟨fun _ _ ⟨hne, e, he, hcol⟩ ↦ ⟨hne.symm, e, he.symm, hcol⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem kempeSimpleGraph_adj {G : Graph α β} {ϕ : E(G) → Option ℕ+} {α₀ β₀ : ℕ+} {u v : α} :
    (kempeSimpleGraph G ϕ α₀ β₀).Adj u v ↔
      u ≠ v ∧ ∃ e : E(G), G.IsLink e.1 u v ∧ (ϕ e = some α₀ ∨ ϕ e = some β₀) := Iff.rfl

end CoreDefs

end Papers.arxiv_2306_04173
