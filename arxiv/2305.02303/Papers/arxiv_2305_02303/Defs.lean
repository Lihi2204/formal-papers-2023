module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liran Ron-George, Ariel Yadin, "Groups with
   finitely many Busemann points", arXiv:2305.02303 (v1), https://arxiv.org/abs/2305.02303.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Growth.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Core Definitions for Groups with Finitely Many Busemann Points

Shared definitions, carrier abbreviations, and definitional unfolding lemmas for Liran Ron-George
and Ariel Yadin, *Groups with finitely many Busemann points* (`arXiv:2305.02303v1`,
`finite_Buseman_boundary-arxiv.tex`).

All declarations live strictly in `namespace Papers.«arxiv-2305.02303»`.
-/

public section

namespace Papers.arxiv_2305_02303

open Filter Function Set
open scoped Pointwise Topology

/-! ### 1. Graph Horofunctions, Geodesics, and Busemann Boundaries -/

section GraphDefs

variable {V : Type*}

/-- The space `L(Γ, o)` of basepoint-normalized `1`-Lipschitz real-valued functions on a simple
graph `Γ` with basepoint `o : V`: `{h : V → ℝ | h o = 0 ∧ ∀ x y, |h x - h y| ≤ Γ.dist x y}`. -/
def horofunctionSpace (Γ : SimpleGraph V) (o : V) : Set (V → ℝ) :=
  {h : V → ℝ | h o = 0 ∧ ∀ x y : V, |h x - h y| ≤ (Γ.dist x y : ℝ)}

/-- Definitional unfolding of `horofunctionSpace`. -/
theorem horofunctionSpace_def (Γ : SimpleGraph V) (o : V) :
    horofunctionSpace Γ o =
      {h : V → ℝ | h o = 0 ∧ ∀ x y : V, |h x - h y| ≤ (Γ.dist x y : ℝ)} := by exact rfl

@[simp, grind =]
theorem mem_horofunctionSpace_iff {Γ : SimpleGraph V} {o : V} {h : V → ℝ} :
    h ∈ horofunctionSpace Γ o ↔ h o = 0 ∧ ∀ x y : V, |h x - h y| ≤ (Γ.dist x y : ℝ) := by
  exact Iff.rfl

/-- The graph *Busemann function* `b_z : V → ℝ` centered at `z : V` with basepoint `o : V`, given
by `b_z(x) = d(z, x) - d(z, o)`. -/
noncomputable def busemannFun (Γ : SimpleGraph V) (o z : V) : V → ℝ :=
  fun x ↦ (Γ.dist z x : ℝ) - (Γ.dist z o : ℝ)

/-- Definitional unfolding of `busemannFun`. -/
theorem busemannFun_def (Γ : SimpleGraph V) (o z : V) :
    busemannFun Γ o z = fun x ↦ (Γ.dist z x : ℝ) - (Γ.dist z o : ℝ) := by exact rfl

@[simp, grind =]
theorem busemannFun_apply (Γ : SimpleGraph V) (o z x : V) :
    busemannFun Γ o z x = (Γ.dist z x : ℝ) - (Γ.dist z o : ℝ) := by exact rfl

/-- The *horofunction compactification* `overline(Γ)` of `(Γ, o)` inside `V → ℝ`, defined as the
pointwise-convergence closure of `{b_z | z : V}`. -/
noncomputable def horofunctionClosure (Γ : SimpleGraph V) (o : V) : Set (V → ℝ) :=
  closure (Set.range (busemannFun Γ o))

/-- Definitional unfolding of `horofunctionClosure`. -/
theorem horofunctionClosure_def (Γ : SimpleGraph V) (o : V) :
    horofunctionClosure Γ o = closure (Set.range (busemannFun Γ o)) := by exact rfl

/-- The *horofunction boundary* (or *horoboundary*) `∂Γ` of `(Γ, o)`:
`horofunctionClosure Γ o \ Set.range (busemannFun Γ o)`. -/
noncomputable def horoboundary (Γ : SimpleGraph V) (o : V) : Set (V → ℝ) :=
  horofunctionClosure Γ o \ Set.range (busemannFun Γ o)

/-- Definitional unfolding of `horoboundary`. -/
theorem horoboundary_def (Γ : SimpleGraph V) (o : V) :
    horoboundary Γ o = horofunctionClosure Γ o \ Set.range (busemannFun Γ o) := by exact rfl

@[simp, grind =]
theorem mem_horoboundary_iff {Γ : SimpleGraph V} {o : V} {h : V → ℝ} :
    h ∈ horoboundary Γ o ↔ h ∈ horofunctionClosure Γ o ∧ h ∉ Set.range (busemannFun Γ o) := by
  exact Iff.rfl

/-- A *finite geodesic* of length `n : ℕ` in a simple graph `Γ` is a sequence `γ : ℕ → V` such that
`Γ.dist (γ k) (γ m) = k - m` for all `0 ≤ m ≤ k ≤ n`. -/
def IsFiniteGeodesic (Γ : SimpleGraph V) (n : ℕ) (γ : ℕ → V) : Prop :=
  ∀ ⦃m k : ℕ⦄, m ≤ k → k ≤ n → Γ.dist (γ k) (γ m) = k - m

/-- Definitional unfolding of `IsFiniteGeodesic`. -/
theorem isFiniteGeodesic_def (Γ : SimpleGraph V) (n : ℕ) (γ : ℕ → V) :
    IsFiniteGeodesic Γ n γ = ∀ ⦃m k : ℕ⦄, m ≤ k → k ≤ n → Γ.dist (γ k) (γ m) = k - m := by
  exact rfl

@[grind =]
theorem isFiniteGeodesic_iff {Γ : SimpleGraph V} {n : ℕ} {γ : ℕ → V} :
    IsFiniteGeodesic Γ n γ ↔ ∀ ⦃m k : ℕ⦄, m ≤ k → k ≤ n → Γ.dist (γ k) (γ m) = k - m := by
  exact Iff.rfl

/-- An *infinite geodesic* in a simple graph `Γ` is a sequence `γ : ℕ → V` such that
`Γ.dist (γ k) (γ m) = k - m` for all `0 ≤ m ≤ k`. -/
def IsInfiniteGeodesic (Γ : SimpleGraph V) (γ : ℕ → V) : Prop :=
  ∀ ⦃m k : ℕ⦄, m ≤ k → Γ.dist (γ k) (γ m) = k - m

/-- Definitional unfolding of `IsInfiniteGeodesic`. -/
theorem isInfiniteGeodesic_def (Γ : SimpleGraph V) (γ : ℕ → V) :
    IsInfiniteGeodesic Γ γ = ∀ ⦃m k : ℕ⦄, m ≤ k → Γ.dist (γ k) (γ m) = k - m := by exact rfl

@[grind =]
theorem isInfiniteGeodesic_iff {Γ : SimpleGraph V} {γ : ℕ → V} :
    IsInfiniteGeodesic Γ γ ↔ ∀ ⦃m k : ℕ⦄, m ≤ k → Γ.dist (γ k) (γ m) = k - m := by exact Iff.rfl

/-- Pointwise limit `γ_∞ : V → ℝ` of `t ↦ busemannFun Γ o (γ t)` along `Filter.atTop`. -/
noncomputable def geodesicLimit (Γ : SimpleGraph V) (o : V) (γ : ℕ → V) : V → ℝ :=
  fun x ↦ limUnder Filter.atTop (fun t ↦ busemannFun Γ o (γ t) x)

/-- Definitional unfolding of `geodesicLimit`. -/
theorem geodesicLimit_def (Γ : SimpleGraph V) (o : V) (γ : ℕ → V) :
    geodesicLimit Γ o γ = fun x ↦ limUnder Filter.atTop (fun t ↦ busemannFun Γ o (γ t) x) := by
  exact rfl

/-- The set of *Busemann points* of `(Γ, o)`: limits `lim_{t → ∞} b_{γ_t}` of infinite geodesics
`γ` in `Γ`. -/
noncomputable def busemannPoints (Γ : SimpleGraph V) (o : V) : Set (V → ℝ) :=
  {h : V → ℝ | ∃ γ : ℕ → V, IsInfiniteGeodesic Γ γ ∧
    Tendsto (fun t ↦ busemannFun Γ o (γ t)) atTop (𝓝 h)}

/-- Definitional unfolding of `busemannPoints`. -/
theorem busemannPoints_def (Γ : SimpleGraph V) (o : V) :
    busemannPoints Γ o =
      {h : V → ℝ | ∃ γ : ℕ → V, IsInfiniteGeodesic Γ γ ∧
        Tendsto (fun t ↦ busemannFun Γ o (γ t)) atTop (𝓝 h)} := by exact rfl

@[simp, grind =]
theorem mem_busemannPoints_iff {Γ : SimpleGraph V} {o : V} {h : V → ℝ} :
    h ∈ busemannPoints Γ o ↔
      ∃ γ : ℕ → V, IsInfiniteGeodesic Γ γ ∧
        Tendsto (fun t ↦ busemannFun Γ o (γ t)) atTop (𝓝 h) := by exact Iff.rfl

/-- The *Busemann boundary* `∂_b Γ` of `(Γ, o)`: the pointwise-convergence closure of
`busemannPoints Γ o`. -/
noncomputable def busemannBoundary (Γ : SimpleGraph V) (o : V) : Set (V → ℝ) :=
  closure (busemannPoints Γ o)

/-- Definitional unfolding of `busemannBoundary`. -/
theorem busemannBoundary_def (Γ : SimpleGraph V) (o : V) :
    busemannBoundary Γ o = closure (busemannPoints Γ o) := by exact rfl

/-- A simple graph `Γ` has *linear growth* around a base vertex `o : V` if there exists a positive
real constant `C > 0` such that for every radius `r : ℕ`, the closed ball
`{x : V | Γ.dist x o ≤ r}` is finite and has cardinality at most `C * (r + 1)`. -/
def HasLinearGrowth (Γ : SimpleGraph V) (o : V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, {x : V | Γ.dist x o ≤ r}.Finite ∧
    ({x : V | Γ.dist x o ≤ r}.ncard : ℝ) ≤ C * ((r : ℝ) + 1)

/-- Definitional unfolding of `HasLinearGrowth`. -/
theorem hasLinearGrowth_def (Γ : SimpleGraph V) (o : V) :
    HasLinearGrowth Γ o = (∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, {x : V | Γ.dist x o ≤ r}.Finite ∧
      ({x : V | Γ.dist x o ≤ r}.ncard : ℝ) ≤ C * ((r : ℝ) + 1)) := by exact rfl

@[simp, grind =]
theorem hasLinearGrowth_iff {Γ : SimpleGraph V} {o : V} :
    HasLinearGrowth Γ o ↔ ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, {x : V | Γ.dist x o ≤ r}.Finite ∧
      ({x : V | Γ.dist x o ≤ r}.ncard : ℝ) ≤ C * ((r : ℝ) + 1) := by exact Iff.rfl

end GraphDefs

/-! ### 2. Cayley Graph Specializations, Group Action, and Virtually `ℤ` -/

section CayleyDefs

variable {G : Type*} [Group G]

/-- The space `L(G, S)` of basepoint-normalized `1`-Lipschitz functions on `Γ(G, S)` at `1 : G`. -/
noncomputable def cayleyHorofunctionSpace (S : Set G) : Set (G → ℝ) :=
  horofunctionSpace (SimpleGraph.mulCayley S) 1

/-- Definitional unfolding of `cayleyHorofunctionSpace`. -/
theorem cayleyHorofunctionSpace_def (S : Set G) :
    cayleyHorofunctionSpace S = horofunctionSpace (SimpleGraph.mulCayley S) 1 := by exact rfl

@[simp, grind =]
theorem mem_cayleyHorofunctionSpace_iff {S : Set G} {h : G → ℝ} :
    h ∈ cayleyHorofunctionSpace S ↔
      h 1 = 0 ∧ ∀ x y : G, |h x - h y| ≤ ((SimpleGraph.mulCayley S).dist x y : ℝ) := by
  exact Iff.rfl

/-- The Cayley Busemann function `b_x : G → ℝ` (`b_x(y) = d_S(x, y) - d_S(x, 1)`). -/
noncomputable def cayleyBusemannFun (S : Set G) (x : G) : G → ℝ :=
  busemannFun (SimpleGraph.mulCayley S) 1 x

/-- Definitional unfolding of `cayleyBusemannFun`. -/
theorem cayleyBusemannFun_def (S : Set G) (x : G) :
    cayleyBusemannFun S x = busemannFun (SimpleGraph.mulCayley S) 1 x := by exact rfl

@[simp, grind =]
theorem cayleyBusemannFun_apply (S : Set G) (x y : G) :
    cayleyBusemannFun S x y =
      ((SimpleGraph.mulCayley S).dist x y : ℝ) - ((SimpleGraph.mulCayley S).dist x 1 : ℝ) := by
  exact rfl

/-- The Cayley horofunction compactification `overline(Γ(G, S))` inside `G → ℝ`. -/
noncomputable def cayleyHorofunctionClosure (S : Set G) : Set (G → ℝ) :=
  horofunctionClosure (SimpleGraph.mulCayley S) 1

/-- Definitional unfolding of `cayleyHorofunctionClosure`. -/
theorem cayleyHorofunctionClosure_def (S : Set G) :
    cayleyHorofunctionClosure S = horofunctionClosure (SimpleGraph.mulCayley S) 1 := by exact rfl

/-- The Cayley horofunction boundary `∂Γ(G, S)` with basepoint `1 : G`. -/
noncomputable def cayleyHoroboundary (S : Set G) : Set (G → ℝ) :=
  horoboundary (SimpleGraph.mulCayley S) 1

/-- Definitional unfolding of `cayleyHoroboundary`. -/
theorem cayleyHoroboundary_def (S : Set G) :
    cayleyHoroboundary S = horoboundary (SimpleGraph.mulCayley S) 1 := by exact rfl

@[simp, grind =]
theorem mem_cayleyHoroboundary_iff {S : Set G} {h : G → ℝ} :
    h ∈ cayleyHoroboundary S ↔
      h ∈ cayleyHorofunctionClosure S ∧ h ∉ Set.range (cayleyBusemannFun S) := by exact Iff.rfl

/-- Pointwise geodesic limit `γ_∞` in `SimpleGraph.mulCayley S` with basepoint `1 : G`. -/
noncomputable def cayleyGeodesicLimit (S : Set G) (γ : ℕ → G) : G → ℝ :=
  geodesicLimit (SimpleGraph.mulCayley S) 1 γ

/-- Definitional unfolding of `cayleyGeodesicLimit`. -/
theorem cayleyGeodesicLimit_def (S : Set G) (γ : ℕ → G) :
    cayleyGeodesicLimit S γ = geodesicLimit (SimpleGraph.mulCayley S) 1 γ := by exact rfl

/-- The set of Busemann points of `Γ(G, S)` with basepoint `1 : G`. -/
noncomputable def cayleyBusemannPoints (S : Set G) : Set (G → ℝ) :=
  busemannPoints (SimpleGraph.mulCayley S) 1

/-- Definitional unfolding of `cayleyBusemannPoints`. -/
theorem cayleyBusemannPoints_def (S : Set G) :
    cayleyBusemannPoints S = busemannPoints (SimpleGraph.mulCayley S) 1 := by exact rfl

/-- The Busemann boundary `∂_b Γ(G, S)` with basepoint `1 : G`. -/
noncomputable def cayleyBusemannBoundary (S : Set G) : Set (G → ℝ) :=
  busemannBoundary (SimpleGraph.mulCayley S) 1

/-- Definitional unfolding of `cayleyBusemannBoundary`. -/
theorem cayleyBusemannBoundary_def (S : Set G) :
    cayleyBusemannBoundary S = busemannBoundary (SimpleGraph.mulCayley S) 1 := by exact rfl

/-- Canonical left action `(x.h)(y) = h(x⁻¹ y) - h(x⁻¹)` of `G` on real-valued functions `G → ℝ`. -/
def horofunctionAct (x : G) (h : G → ℝ) : G → ℝ := fun y ↦ h (x⁻¹ * y) - h x⁻¹

/-- Definitional unfolding of `horofunctionAct`. -/
theorem horofunctionAct_def (x : G) (h : G → ℝ) :
    horofunctionAct x h = fun y ↦ h (x⁻¹ * y) - h x⁻¹ := by exact rfl

@[simp, grind =]
theorem horofunctionAct_apply (x : G) (h : G → ℝ) (y : G) :
    horofunctionAct x h y = h (x⁻¹ * y) - h x⁻¹ := by exact rfl

/-- The stabilizer subgroup `stab(h) ≤ G` of a function `h : G → ℝ` under `horofunctionAct`
(normalized via `h y - h 1` so it forms a subgroup for every `h : G → ℝ`, and equals
`{x : G | horofunctionAct x h = h}` whenever `h 1 = 0`). -/
def horofunctionStabilizer (h : G → ℝ) : Subgroup G where
  carrier := {x : G | ∀ y : G, h (x⁻¹ * y) - h x⁻¹ = h y - h 1}
  one_mem' _ := by simp
  mul_mem' {a b} ha hb y := by
    have hb1 := hb (a⁻¹ * y); have hb2 := hb a⁻¹; have ha1 := ha y
    simp only [mul_inv_rev, mul_assoc]; linarith
  inv_mem' {a} ha y := by
    have ha1 := ha (a * y); have ha2 := ha a
    simp only [inv_inv, inv_mul_cancel_left, inv_mul_cancel] at ha1 ha2 ⊢; linarith

/-- Raw membership characterization for `horofunctionStabilizer`. -/
theorem mem_horofunctionStabilizer_raw_iff {h : G → ℝ} {x : G} :
    x ∈ horofunctionStabilizer h ↔ ∀ y : G, h (x⁻¹ * y) - h x⁻¹ = h y - h 1 := by exact Iff.rfl

/-- Pointwise-fixing subgroup `K(A) = ⨅ h ∈ A, horofunctionStabilizer h` of `A ⊆ G → ℝ`. -/
def horofunctionPointwiseStabilizer (A : Set (G → ℝ)) : Subgroup G :=
  ⨅ h ∈ A, horofunctionStabilizer h

/-- Definitional unfolding of `horofunctionPointwiseStabilizer`. -/
theorem horofunctionPointwiseStabilizer_def (A : Set (G → ℝ)) :
    horofunctionPointwiseStabilizer A = ⨅ h ∈ A, horofunctionStabilizer h := by exact rfl

/-- A *bi-infinite geodesic* in `SimpleGraph.mulCayley S` is a two-sided sequence `γ : ℤ → G` such
that `d_S(γ b, γ a) = (b - a).toNat` for all `a ≤ b` in `ℤ`. -/
def IsBiInfiniteCayleyGeodesic (S : Set G) (γ : ℤ → G) : Prop :=
  ∀ ⦃a b : ℤ⦄, a ≤ b → (SimpleGraph.mulCayley S).dist (γ b) (γ a) = (b - a).toNat

/-- Definitional unfolding of `IsBiInfiniteCayleyGeodesic`. -/
theorem isBiInfiniteCayleyGeodesic_def (S : Set G) (γ : ℤ → G) :
    IsBiInfiniteCayleyGeodesic S γ =
      ∀ ⦃a b : ℤ⦄, a ≤ b → (SimpleGraph.mulCayley S).dist (γ b) (γ a) = (b - a).toNat := by
  exact rfl

@[simp, grind =]
theorem isBiInfiniteCayleyGeodesic_iff {S : Set G} {γ : ℤ → G} :
    IsBiInfiniteCayleyGeodesic S γ ↔
      ∀ ⦃a b : ℤ⦄, a ≤ b → (SimpleGraph.mulCayley S).dist (γ b) (γ a) = (b - a).toNat := by
  exact Iff.rfl

end CayleyDefs

section VirtuallyZDefs

/-- A group `G` is *virtually `ℤ`* if `G` contains a finite-index infinite cyclic subgroup, i.e.,
a subgroup `H ≤ G` with `H.FiniteIndex` and `Nonempty (H ≃* Multiplicative ℤ)`. -/
def IsVirtuallyZ (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative ℤ)

/-- Definitional unfolding of `IsVirtuallyZ`. -/
theorem isVirtuallyZ_def (G : Type*) [Group G] :
    IsVirtuallyZ G = ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative ℤ) := by
  exact rfl

@[simp, grind =]
theorem isVirtuallyZ_iff {G : Type*} [Group G] :
    IsVirtuallyZ G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative ℤ) := by
  exact Iff.rfl

end VirtuallyZDefs

/-! ### 3. Grove Graph Construction (Example 4.2) -/

section GroveDefs

/-- Vertex type `ℕ ⊕ Σ n : ℕ, W n` of a grove graph attaching finite graphs on `(W n)_{n ∈ ℕ}` along
the one-sided path spine `ℕ`. -/
abbrev GroveVert (W : ℕ → Type*) : Type _ := ℕ ⊕ (Σ n : ℕ, W n)

/-- Adjacency relation of the grove graph attaching `(G n, x n)` to `n : ℕ` for each `n : ℕ`. -/
inductive GroveAdj {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n) :
    GroveVert W → GroveVert W → Prop
  /-- Forward spine edge `{n, n + 1}` on `ℕ`. -/
  | spine_succ (n : ℕ) : GroveAdj G x (.inl n) (.inl (n + 1))
  /-- Backward spine edge `{n + 1, n}` on `ℕ`. -/
  | spine_pred (n : ℕ) : GroveAdj G x (.inl (n + 1)) (.inl n)
  /-- Internal edge of `G n` inside the `n`-th attached component. -/
  | leaf {n : ℕ} {u v : W n} : (G n).Adj u v → GroveAdj G x (.inr ⟨n, u⟩) (.inr ⟨n, v⟩)
  /-- Outgoing bridge edge `{n, x_n}` from spine vertex `n` to the basepoint `x n : W n`. -/
  | bridge_out (n : ℕ) : GroveAdj G x (.inl n) (.inr ⟨n, x n⟩)
  /-- Incoming bridge edge `{x_n, n}` from the basepoint `x n : W n` to spine vertex `n`. -/
  | bridge_in (n : ℕ) : GroveAdj G x (.inr ⟨n, x n⟩) (.inl n)

/-- The grove graph on `ℕ ⊕ Σ n : ℕ, W n` formed by the spine path on `ℕ`, the graphs `G n` on
`W n`, and the bridge edges `{n, x n}` for each `n : ℕ`. -/
def groveGraph {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n) :
    SimpleGraph (GroveVert W) where
  Adj := GroveAdj G x
  symm := ⟨fun _ _ h ↦ by
    cases h with
    | spine_succ n => exact .spine_pred n
    | spine_pred n => exact .spine_succ n
    | leaf hadj => exact .leaf hadj.symm
    | bridge_out n => exact .bridge_in n
    | bridge_in n => exact .bridge_out n⟩
  loopless := ⟨fun _ h ↦ by
    cases h with
    | leaf hadj => exact (G _).loopless.irrefl _ hadj⟩

@[simp, grind =]
theorem groveGraph_adj {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n)
    (u v : GroveVert W) : (groveGraph G x).Adj u v ↔ GroveAdj G x u v := by exact Iff.rfl

/-- Spine-level projection `groveIndex : GroveVert W → ℕ` sending both `Sum.inl n` and
`Sum.inr ⟨n, w⟩` to `n`. -/
def groveIndex {W : ℕ → Type*} : GroveVert W → ℕ
  | .inl n => n
  | .inr ⟨n, _⟩ => n

/-- Definitional unfolding of `groveIndex` on spine vertices. -/
@[simp, grind =]
theorem groveIndex_inl {W : ℕ → Type*} (n : ℕ) :
    groveIndex (Sum.inl n : GroveVert W) = n := by exact rfl

/-- Definitional unfolding of `groveIndex` on attached-component vertices. -/
@[simp, grind =]
theorem groveIndex_inr {W : ℕ → Type*} (n : ℕ) (w : W n) :
    groveIndex (Sum.inr ⟨n, w⟩ : GroveVert W) = n := by exact rfl

/-- The unique horofunction `h(z) = d(n, z) - n` (for `n = groveIndex z`) on `groveGraph G x` with
respect to the spine basepoint `Sum.inl 0`. -/
noncomputable def groveHorofunction {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n))
    (x : ∀ n, W n) : GroveVert W → ℝ :=
  fun z ↦ (((groveGraph G x).dist (.inl (groveIndex z)) z : ℤ) - (groveIndex z : ℤ) : ℝ)

/-- Definitional unfolding of `groveHorofunction`. -/
theorem groveHorofunction_def {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n) :
    groveHorofunction G x =
      fun z ↦ (((groveGraph G x).dist (.inl (groveIndex z)) z : ℤ) - (groveIndex z : ℤ) : ℝ) := by
  exact rfl

@[simp, grind =]
theorem groveHorofunction_apply {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n)
    (z : GroveVert W) :
    groveHorofunction G x z =
      (((groveGraph G x).dist (.inl (groveIndex z)) z : ℤ) - (groveIndex z : ℤ) : ℝ) := by
  exact rfl

end GroveDefs

end Papers.arxiv_2305_02303

end
