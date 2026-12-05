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

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.PFun
public import Mathlib.Data.Set.Operations
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Preliminaries on Hamel Bases, $\mathrm{PLIF}$, $\mathrm{LIF}$, and Hamel Functions

This module formalizes Section 2 (*Preliminaries*, `main.tex:76-89`) and the foundational
invertibility observation from Section 1 (`main.tex:74`) of Lichman, Pawlikowski, Smolarek,
and Swaczyna, *"Free group of Hamel functions"* (`arXiv:2306.12445`), together with cardinal
bounds on $\mathbb{Q}$-linear spans in $\mathbb{R}$ used in the transfinite construction of
Section 3.

## Main Definitions and Results

* `IsQBasis`: A subset $B \subseteq V$ of a $\mathbb{Q}$-vector space $V$ is a basis of $V$
  over $\mathbb{Q}$ (`LinearIndepOn ℚ id B ∧ Submodule.span ℚ B = ⊤`).
* `fnGraph`: The graph $\{(x, f(x)) : x \in \mathbb{R}\} \subseteq \mathbb{R}^2$ of a function
  $f : \mathbb{R} \to \mathbb{R}$.
* `IsPLIF`: Partially linearly independent functions $f : \mathbb{R} \rightharpoonup \mathbb{R}$
  (`f ∈ \mathrm{PLIF}`, `main.tex:84`).
* `IsLIF`: Linearly independent total functions $f : \mathbb{R} \to \mathbb{R}$
  (`f ∈ \mathrm{LIF}`, `main.tex:84`), with `not_isLIF_id` ($\mathrm{id}_{\mathbb{R}} \notin
  \mathrm{LIF}$, `main.tex:153`).
* `IsHamelFunction`: Hamel functions $f : \mathbb{R} \to \mathbb{R}$ whose graph is a
  $\mathbb{Q}$-basis of $\mathbb{R}^2$ (`f ∈ \mathrm{HF}`, `main.tex:78`).
* `isHamelFunction_iff_vertical_mem_span`: **Proposition 1** (`\label{T:dost HF}`,
  `main.tex:87-88`), characterizing $f \in \mathrm{HF}$ among $f \in \mathrm{LIF}$ by
  $(0, x) \in \mathrm{LIN}_{\mathbb{Q}}(f)$ for all $x \in \mathbb{R}$.
* `isHamelFunction_symm`: The inverse of a Hamel bijection is a Hamel bijection
  (`main.tex:74`, Matusik–Natkaniec Corollary 2.1).
* `exists_notMem_span_rat_of_lt_continuum` and
  `exists_linearIndependent_disjoint_span_rat`: Selection of $\mathbb{Q}$-linearly independent
  reals outside $\mathrm{LIN}_{\mathbb{Q}}(S)$ whenever $|S| < \mathfrak{c}$.
-/

@[expose] public section

noncomputable section

open Cardinal Function Module Set Submodule

namespace Papers.arxiv_2306_12445

/-! ### $\mathbb{Q}$-Bases of Vector Spaces -/

/-- A subset $B \subseteq V$ of a $\mathbb{Q}$-module $V$ is a $\mathbb{Q}$-basis (a *Hamel basis*
when $V = \mathbb{R}^2$ or $V = \mathbb{R}$; `main.tex:78, 300`) if $B$ is linearly independent
over $\mathbb{Q}$ and spans $V$ over $\mathbb{Q}$. -/
def IsQBasis {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Set V) : Prop :=
  LinearIndepOn ℚ id B ∧ span ℚ B = ⊤

theorem isQBasis_iff {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V} :
    IsQBasis B ↔ LinearIndepOn ℚ id B ∧ span ℚ B = ⊤ :=
  Iff.rfl

/-- `IsQBasis B` is equivalent to the existence of a `Module.Basis` indexed by `B` whose coercion
to `V` is the subtype inclusion. -/
theorem isQBasis_iff_exists_basis {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Set V} :
    IsQBasis B ↔ ∃ b : Basis B ℚ V, ∀ x : B, b x = (x : V) := by
  constructor
  · rintro ⟨hli, hsp⟩
    refine ⟨Basis.mk hli.linearIndependent (by simpa [Subtype.range_coe] using hsp.ge), ?_⟩
    intro x
    simp [Basis.mk_apply]
  · rintro ⟨b, hb⟩
    have hcoe : (⇑b : B → V) = Subtype.val := funext hb
    refine ⟨?_, ?_⟩
    · change LinearIndependent ℚ ((↑) : B → V)
      simpa [hcoe] using b.linearIndependent
    · have hrng : range (⇑b) = B := by simp [hcoe]
      rw [← hrng]
      exact b.span_eq

/-- The range of any $\mathbb{Q}$-basis of $V$ satisfies `IsQBasis`. -/
theorem basis_range_isQBasis {ι V : Type*} [AddCommGroup V] [Module ℚ V] (b : Basis ι ℚ V) :
    IsQBasis (range b) := by
  refine ⟨?_, b.span_eq⟩
  let eqv : ι ≃ range b := Equiv.ofInjective b b.injective
  have hcomp : ((↑) : range b → V) ∘ eqv = b := by
    ext i
    rfl
  change LinearIndependent ℚ ((↑) : range b → V)
  exact (linearIndependent_equiv eqv).mp (by simpa [hcomp] using b.linearIndependent)

/-- A $\mathbb{Q}$-linear equivalence preserves $\mathbb{Q}$-bases. -/
theorem isQBasis_image_linearEquiv {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (e : V ≃ₗ[ℚ] W) {B : Set V} (hB : IsQBasis B) :
    IsQBasis (e '' B) := by
  rcases hB with ⟨hli, hsp⟩
  refine ⟨?_, ?_⟩
  · have hmap : LinearIndependent ℚ (fun x : B => e x.1) :=
      hli.linearIndependent.map' e.toLinearMap e.ker
    let eqv : B ≃ (e '' B) := Equiv.Set.image e B e.injective
    have hcomp : ((↑) : (e '' B) → W) ∘ eqv = fun x : B => e x.1 := by
      ext x
      rfl
    change LinearIndependent ℚ ((↑) : (e '' B) → W)
    exact (linearIndependent_equiv eqv).mp (by simpa [hcomp] using hmap)
  · have hmap_sp : Submodule.map e.toLinearMap (span ℚ B) = span ℚ (e '' B) :=
      Submodule.map_span e.toLinearMap B
    rw [← hmap_sp, hsp, Submodule.map_top, LinearEquiv.range]

/-! ### Graphs, $\mathrm{PLIF}$, $\mathrm{LIF}$, and Hamel Functions ($\mathrm{HF}$) -/

/-- The graph of $f : \mathbb{R} \to \mathbb{R}$ viewed as a subset of $\mathbb{R}^2$
(`main.tex:78`). -/
def fnGraph (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  graphOn f Set.univ

@[simp]
theorem mem_fnGraph_iff {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ fnGraph f ↔ f p.1 = p.2 := by
  rcases p with ⟨x, y⟩
  simp [fnGraph, graphOn, eq_comm]

theorem pair_mem_fnGraph (f : ℝ → ℝ) (x : ℝ) : (x, f x) ∈ fnGraph f := by
  simp

theorem fnGraph_eq_range (f : ℝ → ℝ) : fnGraph f = range (fun x : ℝ => (x, f x)) := by
  ext ⟨x, y⟩
  simp [eq_comm]

theorem graph_coe_pFun (f : ℝ → ℝ) : (f : ℝ →. ℝ).graph = fnGraph f := by
  ext ⟨x, y⟩
  simp [PFun.graph, eq_comm]

/-- A partial function $f : \mathbb{R} \rightharpoonup \mathbb{R}$ is a *partially linearly
independent function* ($f \in \mathrm{PLIF}$, `main.tex:84`) if its graph in $\mathbb{R}^2$ is
linearly independent over $\mathbb{Q}$. -/
def IsPLIF (f : ℝ →. ℝ) : Prop :=
  LinearIndepOn ℚ id f.graph

theorem isPLIF_iff (f : ℝ →. ℝ) : IsPLIF f ↔ LinearIndepOn ℚ id f.graph :=
  Iff.rfl

/-- A partial function given explicitly on a domain $X \subseteq \mathbb{R}$ by
$f : X \to \mathbb{R}$ is in $\mathrm{PLIF}$ (`main.tex:82-84`) if
$\{(x, f(x)) : x \in X\} \subseteq \mathbb{R}^2$ is $\mathbb{Q}$-linearly independent. -/
def IsSubtypePLIF {X : Set ℝ} (f : X → ℝ) : Prop :=
  LinearIndepOn ℚ id (range fun x : X => (x.1, f x))

/-- A total function $f : \mathbb{R} \to \mathbb{R}$ is a *linearly independent function*
($f \in \mathrm{LIF}$, `main.tex:84`) if its graph in $\mathbb{R}^2$ is linearly independent
over $\mathbb{Q}$. -/
def IsLIF (f : ℝ → ℝ) : Prop :=
  LinearIndepOn ℚ id (fnGraph f)

theorem isLIF_def {f : ℝ → ℝ} : IsLIF f ↔ LinearIndepOn ℚ id (fnGraph f) :=
  Iff.rfl

theorem isLIF_iff_isPLIF_lift {f : ℝ → ℝ} : IsLIF f ↔ IsPLIF (f : ℝ →. ℝ) := by
  simp [IsLIF, IsPLIF, graph_coe_pFun]

/-- Since $x \mapsto (x, f(x))$ is injective, $f \in \mathrm{LIF}$ is equivalent to
$\mathbb{Q}$-linear independence of the indexed family $x \mapsto (x, f(x))$. -/
theorem isLIF_iff_linearIndependent {f : ℝ → ℝ} :
    IsLIF f ↔ LinearIndependent ℚ (fun x : ℝ => (x, f x)) := by
  let eqv : ℝ ≃ fnGraph f :=
    { toFun := fun x => ⟨(x, f x), pair_mem_fnGraph f x⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨x, y⟩, hp⟩ => Subtype.ext <| Prod.ext rfl (mem_fnGraph_iff.mp hp) }
  have hcomp : ((↑) : fnGraph f → ℝ × ℝ) ∘ eqv = fun x : ℝ => (x, f x) :=
    funext fun _ => rfl
  change LinearIndependent ℚ ((↑) : fnGraph f → ℝ × ℝ) ↔ _
  rw [← hcomp]
  exact (linearIndependent_equiv eqv).symm

/-- Any $f \in \mathrm{LIF}$ satisfies $f(0) \neq 0$, since $(0, 0)$ cannot belong to a
$\mathbb{Q}$-linearly independent subset of $\mathbb{R}^2$. -/
theorem IsLIF.map_zero_ne_zero {f : ℝ → ℝ} (hf : IsLIF f) : f 0 ≠ 0 := by
  intro h0
  have hli := isLIF_iff_linearIndependent.mp hf
  exact hli.ne_zero (0 : ℝ) (Prod.ext rfl h0)

/-- The identity function $\mathrm{id}_{\mathbb{R}}$ is not in $\mathrm{LIF}$ (`main.tex:153`),
because $(0, \mathrm{id}_{\mathbb{R}}(0)) = (0, 0)$ lies on its graph. -/
theorem not_isLIF_id : ¬ IsLIF (id : ℝ → ℝ) := fun h =>
  h.map_zero_ne_zero rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a *Hamel function* ($f \in \mathrm{HF}$,
`main.tex:78`) if its graph in $\mathbb{R}^2$ is a Hamel basis of $\mathbb{R}^2$ over
$\mathbb{Q}$. -/
def IsHamelFunction (f : ℝ → ℝ) : Prop :=
  IsQBasis (fnGraph f)

theorem isHamelFunction_def {f : ℝ → ℝ} : IsHamelFunction f ↔ IsQBasis (fnGraph f) :=
  Iff.rfl

theorem isHamelFunction_iff {f : ℝ → ℝ} :
    IsHamelFunction f ↔ IsLIF f ∧ span ℚ (fnGraph f) = ⊤ :=
  Iff.rfl

theorem IsHamelFunction.isLIF {f : ℝ → ℝ} (hf : IsHamelFunction f) : IsLIF f :=
  hf.1

theorem IsHamelFunction.span_eq_top {f : ℝ → ℝ} (hf : IsHamelFunction f) :
    span ℚ (fnGraph f) = ⊤ :=
  hf.2

theorem not_isHamelFunction_id : ¬ IsHamelFunction (id : ℝ → ℝ) := fun h =>
  not_isLIF_id h.isLIF

/-! ### Proposition 1 and Bijection Inversion -/

/-- **Proposition 1** (`\label{T:dost HF}`, `main.tex:87-88`; Matusik–Natkaniec Fact 2.2):
For any $f \in \mathrm{LIF}$, $f$ is a Hamel function ($f \in \mathrm{HF}$) if and only if
$(0, x) \in \mathrm{LIN}_{\mathbb{Q}}(f)$ for every $x \in \mathbb{R}$. -/
theorem isHamelFunction_iff_vertical_mem_span {f : ℝ → ℝ} (hf : IsLIF f) :
    IsHamelFunction f ↔ ∀ x : ℝ, (0, x) ∈ span ℚ (fnGraph f) := by
  rw [isHamelFunction_iff]
  constructor
  · rintro ⟨_, hsp⟩ x
    rw [hsp]
    trivial
  · intro hvert
    refine ⟨hf, eq_top_iff.mpr ?_⟩
    rintro ⟨u, v⟩ _
    have hu : (u, f u) ∈ span ℚ (fnGraph f) := subset_span (pair_mem_fnGraph f u)
    have hv : (0, v - f u) ∈ span ℚ (fnGraph f) := hvert (v - f u)
    have hsum := Submodule.add_mem _ hu hv
    simpa using hsum

/-- Coordinate swap $(x, y) \mapsto (y, x)$ maps $\mathrm{fnGraph}(e)$ onto
$\mathrm{fnGraph}(e^{-1})$ for any bijection $e \in \mathrm{Perm}(\mathbb{R})$. -/
theorem image_swap_fnGraph_perm (e : Equiv.Perm ℝ) :
    (LinearEquiv.prodComm ℚ ℝ ℝ) '' fnGraph e = fnGraph e.symm := by
  ext ⟨x, y⟩
  simp only [mem_image, Prod.exists, LinearEquiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq,
    mem_fnGraph_iff]
  constructor
  · rintro ⟨a, u, rfl, rfl, rfl⟩
    exact e.symm_apply_apply a
  · intro h
    refine ⟨y, x, ?_, rfl, rfl⟩
    rw [← h, e.apply_symm_apply]

/-- The inverse of a Hamel bijection is also a Hamel bijection (`main.tex:74`,
Matusik–Natkaniec Proof of Corollary 2.1). -/
theorem isHamelFunction_symm (e : Equiv.Perm ℝ) (he : IsHamelFunction e) :
    IsHamelFunction e.symm := by
  rw [IsHamelFunction, ← image_swap_fnGraph_perm e]
  exact isQBasis_image_linearEquiv (LinearEquiv.prodComm ℚ ℝ ℝ) he

@[simp]
theorem isHamelFunction_symm_iff (e : Equiv.Perm ℝ) :
    IsHamelFunction e.symm ↔ IsHamelFunction e :=
  ⟨fun h => by simpa using isHamelFunction_symm e.symm h, isHamelFunction_symm e⟩

/-! ### Cardinal Bounds on $\mathbb{Q}$-Linear Spans in $\mathbb{R}$ -/

/-- If $S \subseteq \mathbb{R}$ has cardinality strictly less than $\mathfrak{c}$, then its
$\mathbb{Q}$-linear span $\mathrm{LIN}_{\mathbb{Q}}(S)$ also has cardinality strictly less than
$\mathfrak{c}$ (`main.tex:169-171, 245, 271`). -/
theorem card_span_rat_lt_continuum_of_lt {S : Set ℝ} (hS : #S < 𝔠) :
    #(span ℚ S) < 𝔠 := by
  let g : ((S ⊕ ℕ) →₀ ℚ) →ₗ[ℚ] ℝ :=
    Finsupp.linearCombination ℚ (Sum.elim ((↑) : S → ℝ) (fun _ => 0))
  have hsub : (span ℚ S : Set ℝ) ⊆ LinearMap.range g := by
    change span ℚ S ≤ LinearMap.range g
    rw [span_le]
    intro x hx
    refine ⟨Finsupp.single (Sum.inl ⟨x, hx⟩) 1, ?_⟩
    simp [g]
  have hle_rng : #(span ℚ S) ≤ #(LinearMap.range g) :=
    Cardinal.mk_le_mk_of_subset hsub
  have hle_dom : #(LinearMap.range g) ≤ #((S ⊕ ℕ) →₀ ℚ) := by
    have hsurj : Surjective g.rangeRestrict := g.surjective_rangeRestrict
    exact Cardinal.mk_le_of_surjective hsurj
  have hdom_eq : #((S ⊕ ℕ) →₀ ℚ) = #(S ⊕ ℕ) := by
    rw [Cardinal.mk_finsupp_of_infinite]
    have hq : #ℚ = ℵ₀ := Cardinal.mk_eq_aleph0 ℚ
    have hinf : ℵ₀ ≤ #(S ⊕ ℕ) := by
      rw [Cardinal.mk_sum, Cardinal.lift_uzero, Cardinal.lift_uzero, Cardinal.mk_nat]
      exact le_add_self
    rw [hq, max_eq_left hinf]
  have hsum_lt : #(S ⊕ ℕ) < 𝔠 := by
    rw [Cardinal.mk_sum, Cardinal.lift_uzero, Cardinal.lift_uzero, Cardinal.mk_nat]
    exact Cardinal.add_lt_of_lt aleph0_le_continuum hS aleph0_lt_continuum
  exact (hle_rng.trans hle_dom).trans_lt (hdom_eq.trans_lt hsum_lt)

/-- Whenever $S \subseteq \mathbb{R}$ satisfies $|S| < \mathfrak{c}$, $S$ does not span
$\mathbb{R}$ over $\mathbb{Q}$, so there exists
$x \in \mathbb{R} \setminus \mathrm{LIN}_{\mathbb{Q}}(S)$ (`main.tex:171, 245, 271`). -/
theorem exists_notMem_span_rat_of_lt_continuum {S : Set ℝ} (hS : #S < 𝔠) :
    ∃ x : ℝ, x ∉ span ℚ S := by
  by_contra hall
  push Not at hall
  have htop : span ℚ S = ⊤ := eq_top_iff.mpr fun x _ => hall x
  have hcard : #(span ℚ S) = 𝔠 := by
    rw [htop]
    exact (Submodule.topEquiv : (⊤ : Submodule ℚ ℝ) ≃ₗ[ℚ] ℝ).toEquiv.cardinal_eq.trans
      Cardinal.mk_real
  exact (card_span_rat_lt_continuum_of_lt hS).ne hcard

/-- Extending a $\mathbb{Q}$-linearly independent tuple `v : Fin k → V` by `z ∉ span ℚ (range v)`
via `Fin.cons` remains $\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_fin_cons_of_notMem_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    {k : ℕ} {v : Fin k → V} (hli : LinearIndependent ℚ v) {z : V}
    (hz : z ∉ span ℚ (range v)) :
    LinearIndependent ℚ (Fin.cons z v) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have hcz : c 0 • z = -∑ i : Fin k, c i.succ • v i := eq_neg_of_add_eq_zero_left hc
    have hmem : c 0 • z ∈ span ℚ (range v) := by
      rw [hcz]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      exact Submodule.smul_mem _ _ (subset_span (mem_range_self i))
    have hz_mem : z ∈ span ℚ (range v) := by
      simpa [inv_smul_smul₀ h0] using Submodule.smul_mem _ (c 0)⁻¹ hmem
    exact hz hz_mem
  have htail : ∑ i : Fin k, c i.succ • v i = 0 := by
    simpa [hc0] using hc
  intro j
  refine Fin.cases hc0 (fun i => hli (fun t => c t.succ) htail i) j

/-- Given $S \subseteq \mathbb{R}$ with $|S| < \mathfrak{c}$ and any $k \in \mathbb{N}$, we can
choose $k$ elements $v_0, \dots, v_{k-1} \in \mathbb{R}$ that are $\mathbb{Q}$-linearly
independent and whose $\mathbb{Q}$-span intersects $\mathrm{LIN}_{\mathbb{Q}}(S)$ trivially. -/
theorem exists_linearIndependent_disjoint_span_rat {S : Set ℝ} (hS : #S < 𝔠) :
    ∀ k : ℕ, ∃ v : Fin k → ℝ,
      LinearIndependent ℚ v ∧ Disjoint (span ℚ S) (span ℚ (range v))
  | 0 => by
    refine ⟨Fin.elim0, linearIndependent_empty_type, ?_⟩
    simp
  | k + 1 => by
    rcases exists_linearIndependent_disjoint_span_rat hS k with ⟨v, hli, hdisj⟩
    have hvr_lt : #(range v : Set ℝ) < 𝔠 :=
      (Cardinal.mk_range_le.trans (by simp)).trans_lt (nat_lt_continuum k)
    have hunion_lt : #(S ∪ range v : Set ℝ) < 𝔠 :=
      (Cardinal.mk_union_le S (range v)).trans_lt
        (Cardinal.add_lt_of_lt aleph0_le_continuum hS hvr_lt)
    rcases exists_notMem_span_rat_of_lt_continuum hunion_lt with ⟨z, hz⟩
    have hz_not_v : z ∉ span ℚ (range v) := fun hzv =>
      hz (span_mono subset_union_right hzv)
    refine ⟨Fin.cons z v, linearIndependent_fin_cons_of_notMem_span hli hz_not_v, ?_⟩
    rw [Fin.range_cons, span_insert, disjoint_iff_inf_le]
    intro w hw
    rcases hw with ⟨hwS, hwzv⟩
    have hwzv' : w ∈ (ℚ ∙ z) ⊔ span ℚ (range v) := hwzv
    rw [Submodule.mem_sup] at hwzv'
    rcases hwzv' with ⟨u, hu, y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    have hc : c = 0 := by
      by_contra hc0
      have hcz : c • z ∈ span ℚ (S ∪ range v) := by
        have hw' : c • z + y ∈ span ℚ (S ∪ range v) :=
          span_mono subset_union_left hwS
        have hy' : y ∈ span ℚ (S ∪ range v) :=
          span_mono subset_union_right hy
        simpa using Submodule.sub_mem _ hw' hy'
      have hz_mem : z ∈ span ℚ (S ∪ range v) := by
        simpa [inv_smul_smul₀ hc0] using Submodule.smul_mem _ c⁻¹ hcz
      exact hz hz_mem
    subst hc
    simp only [zero_smul, zero_add] at hwS ⊢
    exact hdisj.le_bot ⟨hwS, hy⟩

end Papers.arxiv_2306_12445
