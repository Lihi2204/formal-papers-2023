module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On a polynomial
   bound for the orbital diameter of primitive affine groups", arXiv:2305.03460 (v1),
   https://arxiv.org/abs/2305.03460v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Pointwise Sumset Calculus and Irreducible Orbit Saturation on Vector Spaces

This module formalizes under standard Lean axioms the pointwise sumset calculus, irreducible
orbit-span lemmas, affine-line sumset saturation, and prime-field orbit-saturation bound from
Section 2 (lines 84–116 and line 148) of Saveliy V. Skresanov, *On a polynomial bound for the
orbital diameter of primitive affine groups* (`arXiv:2305.03460v1`,
`main.tex`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2305_03460`:

- **Pointwise sumset calculus**:
  - `Papers.arxiv_2305_03460.finset_sum_mem_nsmul`,
    `Papers.arxiv_2305_03460.fin_sum_mem_nsmul`: finite sums of elements of $\Delta$ lie in the
    $m$-fold sumset $m \cdot \Delta$.
  - `Papers.arxiv_2305_03460.nsmul_subset_nsmul_of_zero_mem`: monotonicity
    $m \cdot \Delta \subseteq n \cdot \Delta$ for $0 \in \Delta$ and $m \le n$.
  - `Papers.arxiv_2305_03460.nsmul_eq_univ_of_le`,
    `Papers.arxiv_2305_03460.nsmul_eq_univ_of_one_le`,
    `Papers.arxiv_2305_03460.nsmul_union_zero_eq_univ_of_le`: saturation propagation from
    $m \cdot \Delta = V$ to $n \cdot \Delta = V$ and $n \cdot (\Delta \cup \{0\}) = V$ for
    $m \le n$.
  - `Papers.arxiv_2305_03460.smul_mem_nsmul_of_invariant`: invariance of $m \cdot \Delta$ under
    an invertible linear map preserving $\Delta$.
- **Irreducible linear subgroup span and proper-subspace escape**:
  - `Papers.arxiv_2305_03460.span_orbit_eq_top`: any nonzero orbit of an irreducible linear
    subgroup $G \le \mathrm{GL}_R(V)$ spans $V$.
  - `Papers.arxiv_2305_03460.exists_mem_orbit_notMem`: every nonzero $G$-orbit escapes any proper
    submodule $W \ne \top$.
  - `Papers.arxiv_2305_03460.finrank_pos_of_isIrreducibleLinearSubgroup`: positive finite
    dimension $1 \le \mathrm{finrank}_F(V)$ when $G$ acts irreducibly on $V$.
  - `Papers.arxiv_2305_03460.exists_span_range_eq_top`,
    `Papers.arxiv_2305_03460.exists_fin_sum_smul_eq`: extraction of $d = \mathrm{finrank}_F(V)$
    group elements $g_1, \dots, g_d \in G$ whose orbit translates $g_i \cdot v$ span $V$.
- **Affine-line sumset saturation and prime-field orbit saturation**:
  - `Papers.arxiv_2305_03460.one_le_of_line_subset_nsmul`: any $m$-fold sumset containing a
    nontrivial affine line satisfies $1 \le m$.
  - `Papers.arxiv_2305_03460.nsmul_eq_univ_of_line_subset`,
    `Papers.arxiv_2305_03460.zmod_nsmul_eq_univ_of_line_subset`,
    `Papers.arxiv_2305_03460.zmod_nsmul_eq_univ_of_vadd_span_subset`: saturation
    $(d m) \cdot \Delta = V$ whenever a $G$-invariant subset $\Delta$ has $m \cdot \Delta$
    containing a nontrivial affine line $b + F v$.
  - `Papers.arxiv_2305_03460.zmod_smul_mem_pred_nsmul_union_zero`: for $v \in \Delta \subseteq V$
    over $\mathbb{Z}/p\mathbb{Z}$, the zero-line $\mathbb{F}_p v$ lies in
    $(p - 1) \cdot (\Delta \cup \{0\})$.
  - `Papers.arxiv_2305_03460.finrank_mul_pred_nsmul_orbit_union_zero`: saturation
    $(d(p - 1)) \cdot (\mathcal{O} \cup \{0\}) = V$ for every nonzero orbit
    $\mathcal{O} = G \cdot v$ over $\mathbb{Z}/p\mathbb{Z}$.
  - `Papers.arxiv_2305_03460.isIrreducibleLinearSubgroup_top_fin_two_zmod_three`,
    `Papers.arxiv_2305_03460.four_nsmul_orbit_top_fin_two_zmod_three_eq_univ`: concrete
    two-dimensional prime-field non-vacuity witnesses on $\mathrm{Fin}(2) \to \mathrm{ZMod}(3)$.

## Source correspondence

- Section 2, lines 84–91 (pointwise sumset calculus on $V$):
  `Papers.arxiv_2305_03460.finset_sum_mem_nsmul`,
  `Papers.arxiv_2305_03460.fin_sum_mem_nsmul`,
  `Papers.arxiv_2305_03460.nsmul_subset_nsmul_of_zero_mem`,
  `Papers.arxiv_2305_03460.nsmul_eq_univ_of_le`,
  `Papers.arxiv_2305_03460.nsmul_eq_univ_of_one_le`,
  `Papers.arxiv_2305_03460.nsmul_union_zero_eq_univ_of_le`,
  `Papers.arxiv_2305_03460.smul_mem_nsmul_of_invariant`.
- Section 2, lines 89–90, 100–101, and line 148 (irreducible orbit span and escape from proper
  subspaces): `Papers.arxiv_2305_03460.span_orbit_eq_top`,
  `Papers.arxiv_2305_03460.exists_mem_orbit_notMem`,
  `Papers.arxiv_2305_03460.finrank_pos_of_isIrreducibleLinearSubgroup`,
  `Papers.arxiv_2305_03460.exists_span_range_eq_top`,
  `Papers.arxiv_2305_03460.exists_fin_sum_smul_eq`.
- Lemma 1 (`\label{subspace}`, lines 94–108):
  `Papers.arxiv_2305_03460.one_le_of_line_subset_nsmul`,
  `Papers.arxiv_2305_03460.nsmul_eq_univ_of_line_subset`
  (generalizing from $\mathbb{F}_p^d$ to any finite-dimensional vector space over an arbitrary field
  $F$, with $1 \le m$ automatic from `one_le_of_line_subset_nsmul`),
  `Papers.arxiv_2305_03460.zmod_nsmul_eq_univ_of_line_subset`,
  `Papers.arxiv_2305_03460.zmod_nsmul_eq_univ_of_vadd_span_subset`.
- Corollary 1 sumset saturation step (`\label{trivial}`, lines 110–116):
  `Papers.arxiv_2305_03460.zmod_smul_mem_pred_nsmul_union_zero`,
  `Papers.arxiv_2305_03460.finrank_mul_pred_nsmul_orbit_union_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03460

open AffineGeneralLinearGroup
open scoped Pointwise

/-! ### 1. Pointwise sumset calculus on `Set V` -/

section AddMonoid

variable {V : Type*} [AddMonoid V]

/-- If $0 \in \Delta$ and $m \le n$, then the $m$-fold pointwise sumset $m \cdot \Delta$ is
contained in the $n$-fold pointwise sumset $n \cdot \Delta$. -/
theorem nsmul_subset_nsmul_of_zero_mem {Δ : Set V} (h0 : (0 : V) ∈ Δ) {m n : ℕ} (hmn : m ≤ n) :
    m • Δ ⊆ n • Δ :=
  Set.nsmul_subset_nsmul_right h0 hmn

/-- If $m \cdot \Delta = V$ and $m \le n$, then adjoining $0$ preserves full-space saturation:
$n \cdot (\Delta \cup \{0\}) = V$. -/
theorem nsmul_union_zero_eq_univ_of_le {Δ : Set V} {m n : ℕ} (hmn : m ≤ n)
    (huniv : m • Δ = (Set.univ : Set V)) :
    n • (Δ ∪ {0}) = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  calc
    (Set.univ : Set V) = m • Δ := huniv.symm
    _ ⊆ m • (Δ ∪ {0}) := Set.nsmul_subset_nsmul_left Set.subset_union_left
    _ ⊆ n • (Δ ∪ {0}) := nsmul_subset_nsmul_of_zero_mem (Or.inr rfl) hmn

end AddMonoid

section AddCommMonoid

variable {V : Type*} [AddCommMonoid V]

/-- For a finite index set $s$ and a family $f \colon \iota \to V$ with $f(i) \in \Delta$ for all
$i \in s$, the sum $\sum_{i \in s} f(i)$ belongs to $|s| \cdot \Delta$. -/
theorem finset_sum_mem_nsmul {Δ : Set V} {ι : Type*} (s : Finset ι) (f : ι → V)
    (hf : ∀ i ∈ s, f i ∈ Δ) :
    ∑ i ∈ s, f i ∈ s.card • Δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, succ_nsmul']
    exact Set.add_mem_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For $f \colon \mathrm{Fin}(m) \to V$ with $f(j) \in \Delta$ for every $j$, the sum
$\sum_{j : \mathrm{Fin}(m)} f(j)$ belongs to the $m$-fold sumset $m \cdot \Delta$. -/
theorem fin_sum_mem_nsmul {Δ : Set V} {m : ℕ} (f : Fin m → V) (hf : ∀ j, f j ∈ Δ) :
    ∑ j : Fin m, f j ∈ m • Δ := by
  simpa using finset_sum_mem_nsmul Finset.univ f fun j _ ↦ hf j

end AddCommMonoid

section AddCommGroup

variable {V : Type*} [AddCommGroup V]

/-- In an additive commutative group $V$, if $\Delta$ is nonempty, $m \le n$, and
$m \cdot \Delta = V$, then $n \cdot \Delta = V$. -/
theorem nsmul_eq_univ_of_le {Δ : Set V} (hΔ : Δ.Nonempty) {m n : ℕ} (hmn : m ≤ n)
    (huniv : m • Δ = (Set.univ : Set V)) :
    n • Δ = Set.univ := by
  rw [← Nat.add_sub_of_le hmn, add_nsmul, huniv, Set.univ_add hΔ.nsmul]

/-- In an additive commutative group $V$, if $1 \le m \le n$ and $m \cdot \Delta = V$, then
$n \cdot \Delta = V$. -/
theorem nsmul_eq_univ_of_one_le {Δ : Set V} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (huniv : m • Δ = (Set.univ : Set V)) :
    n • Δ = Set.univ := by
  have hΔ : Δ.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hEmpty
    have h0 : (0 : V) ∈ m • Δ := huniv ▸ Set.mem_univ 0
    rw [hEmpty, Set.nsmul_empty (Nat.one_le_iff_ne_zero.mp hm)] at h0
    exact Set.notMem_empty 0 h0
  exact nsmul_eq_univ_of_le hΔ hmn huniv

end AddCommGroup

/-! ### 2. Invariant sumsets and irreducible linear subgroup span -/

section InvariantSumset

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- If an invertible $R$-linear map $g \in \mathrm{GL}_R(V)$ maps $\Delta \subseteq V$ into itself,
then $g$ maps the $m$-fold sumset $m \cdot \Delta$ into itself for every $m \in \mathbb{N}$. -/
theorem smul_mem_nsmul_of_invariant {g : LinearMap.GeneralLinearGroup R V} {Δ : Set V}
    (hΔ : ∀ x ∈ Δ, g • x ∈ Δ) {m : ℕ} {x : V} (hx : x ∈ m • Δ) :
    g • x ∈ m • Δ := by
  induction m generalizing x with
  | zero =>
    rw [zero_nsmul, Set.mem_zero] at hx ⊢
    rw [hx, smul_zero]
  | succ m ih =>
    rw [succ_nsmul, Set.mem_add] at hx ⊢
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    exact ⟨g • y, ih hy, g • z, hΔ z hz, (smul_add g y z).symm⟩

end InvariantSumset

section OrbitSpan

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- If $G \le \mathrm{GL}_R(V)$ acts irreducibly on $V$, then the $R$-linear span of the $G$-orbit
of any nonzero vector $v \in V$ equals the whole module $\top$. -/
theorem span_orbit_eq_top
    {G : Subgroup (LinearMap.GeneralLinearGroup R V)}
    (hG : IsIrreducibleLinearSubgroup G) {v : V} (hv : v ≠ 0) :
    Submodule.span R (MulAction.orbit G v) = ⊤ := by
  rcases (isIrreducibleLinearSubgroup_iff G).mp hG with ⟨_, hIrr⟩
  have hInv : ∀ g ∈ G, ∀ w ∈ Submodule.span R (MulAction.orbit G v),
      g • w ∈ Submodule.span R (MulAction.orbit G v) := by
    intro g hg w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro x hx
      obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hx
      refine Submodule.subset_span (MulAction.mem_orbit_iff.mpr ⟨⟨g, hg⟩ * h, ?_⟩)
      exact mul_smul (⟨g, hg⟩ : G) h v
    · rw [smul_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have hcomm : g • (c • x) = c • (g • x) := (g : V →ₗ[R] V).map_smul c x
      rw [hcomm]
      exact Submodule.smul_mem _ c hx
  rcases hIrr (Submodule.span R (MulAction.orbit G v)) hInv with hbot | htop
  · exfalso
    have hv_mem : v ∈ Submodule.span R (MulAction.orbit G v) :=
      Submodule.subset_span (MulAction.mem_orbit_self v)
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv hv_mem
  · exact htop

/-- If $G \le \mathrm{GL}_R(V)$ acts irreducibly on $V$, $v \in V$ is nonzero, and $W < \top$ is a
proper $R$-submodule of $V$, then the $G$-orbit of $v$ contains an element outside $W$. -/
theorem exists_mem_orbit_notMem
    {G : Subgroup (LinearMap.GeneralLinearGroup R V)}
    (hG : IsIrreducibleLinearSubgroup G) {v : V} (hv : v ≠ 0)
    {W : Submodule R V} (hW : W ≠ ⊤) :
    ∃ w ∈ MulAction.orbit G v, w ∉ W := by
  by_contra! hAll
  apply hW
  rw [eq_top_iff, ← span_orbit_eq_top hG hv, Submodule.span_le]
  exact hAll

end OrbitSpan

section FiniteDimensionalVectorSpace

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every finite-dimensional vector space $V$ admitting an irreducible linear subgroup
$G \le \mathrm{GL}_F(V)$ has positive dimension $1 \le \mathrm{finrank}_F(V)$. -/
theorem finrank_pos_of_isIrreducibleLinearSubgroup
    {G : Subgroup (LinearMap.GeneralLinearGroup F V)}
    (hG : IsIrreducibleLinearSubgroup G) :
    1 ≤ Module.finrank F V := by
  have ⟨hNontriv, _⟩ := (isIrreducibleLinearSubgroup_iff G).mp hG
  exact Module.finrank_pos

private lemma exists_partial_orbit_span
    {G : Subgroup (LinearMap.GeneralLinearGroup F V)}
    (hG : IsIrreducibleLinearSubgroup G) {v : V} (hv : v ≠ 0) :
    ∀ {r : ℕ}, r ≤ Module.finrank F V →
      ∃ g : Fin r → G,
        Module.finrank F
          (Submodule.span F
            (Set.range fun i ↦ (g i : LinearMap.GeneralLinearGroup F V) • v)) = r
  | 0, _ => by
    refine ⟨Fin.elim0, ?_⟩
    have hEmpty :
        (Set.range fun i : Fin 0 ↦ ((Fin.elim0 i : G) : LinearMap.GeneralLinearGroup F V) • v) =
          ∅ := Set.range_eq_empty _
    rw [hEmpty, Submodule.span_empty, finrank_bot]
  | r + 1, hr => by
    obtain ⟨g, hg⟩ := exists_partial_orbit_span hG hv (Nat.le_of_succ_le hr)
    set W : Submodule F V :=
      Submodule.span F (Set.range fun i ↦ (g i : LinearMap.GeneralLinearGroup F V) • v)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have htop_rank : Module.finrank F W = Module.finrank F V := by
        rw [htop, finrank_top]
      omega
    obtain ⟨w, hw_orb, hw_notMem⟩ := exists_mem_orbit_notMem hG hv hW_ne_top
    obtain ⟨g₀, rfl⟩ := MulAction.mem_orbit_iff.mp hw_orb
    have hw_notMem' : (g₀ : LinearMap.GeneralLinearGroup F V) • v ∉ W := hw_notMem
    let g' : Fin (r + 1) → G := Fin.cons g₀ g
    refine ⟨g', ?_⟩
    have hRange :
        (Set.range fun i ↦ (g' i : LinearMap.GeneralLinearGroup F V) • v) =
          insert ((g₀ : LinearMap.GeneralLinearGroup F V) • v)
            (Set.range fun i ↦ (g i : LinearMap.GeneralLinearGroup F V) • v) := by
      ext y
      simp only [g', Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      tauto
    have hSpan :
        Submodule.span F
            (insert ((g₀ : LinearMap.GeneralLinearGroup F V) • v)
              (Set.range fun i ↦ (g i : LinearMap.GeneralLinearGroup F V) • v)) =
          W ⊔ Submodule.span F {(g₀ : LinearMap.GeneralLinearGroup F V) • v} := by
      rw [Submodule.span_insert, sup_comm]
    rw [hRange, hSpan, Submodule.finrank_sup_span_singleton hw_notMem', hg]

/-- If $G \le \mathrm{GL}_F(V)$ acts irreducibly on a finite-dimensional $F$-vector space $V$ and
$v \ne 0$, then there exist $d = \mathrm{finrank}_F(V)$ group elements $g_1, \dots, g_d \in G$
whose translates $g_i \cdot v$ span $V$. -/
theorem exists_span_range_eq_top
    {G : Subgroup (LinearMap.GeneralLinearGroup F V)}
    (hG : IsIrreducibleLinearSubgroup G) {v : V} (hv : v ≠ 0) :
    ∃ g : Fin (Module.finrank F V) → G,
      Submodule.span F
        (Set.range fun i ↦ (g i : LinearMap.GeneralLinearGroup F V) • v) = ⊤ := by
  obtain ⟨g, hg⟩ := exists_partial_orbit_span hG hv le_rfl
  exact ⟨g, Submodule.eq_top_iff_finrank_eq.mpr hg⟩

/-- If $G \le \mathrm{GL}_F(V)$ acts irreducibly on a finite-dimensional $F$-vector space $V$ and
$v \ne 0$, then there exist $d = \mathrm{finrank}_F(V)$ group elements $g_1, \dots, g_d \in G$ such
that every vector $x \in V$ is an $F$-linear combination $\sum_{i = 1}^d c_i (g_i \cdot v)$. -/
theorem exists_fin_sum_smul_eq
    {G : Subgroup (LinearMap.GeneralLinearGroup F V)}
    (hG : IsIrreducibleLinearSubgroup G) {v : V} (hv : v ≠ 0) :
    ∃ g : Fin (Module.finrank F V) → G,
      ∀ x : V, ∃ c : Fin (Module.finrank F V) → F,
        ∑ i : Fin (Module.finrank F V),
          c i • ((g i : LinearMap.GeneralLinearGroup F V) • v) = x := by
  obtain ⟨g, hg⟩ := exists_span_range_eq_top hG hv
  refine ⟨g, fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span F
      (Set.range fun i ↦ (g i : LinearMap.GeneralLinearGroup F V) • v) := by
    rw [hg]
    exact Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun F).mp hx

end FiniteDimensionalVectorSpace

/-! ### 3. Affine-line sumset saturation -/

section AffineLineSumset

/-- If an $m$-fold pointwise sumset $m \cdot \Delta$ in an $R$-module $V$ contains the affine line
$\{b + c \cdot v \mid c \in R\}$ with $v \ne 0$, then $1 \le m$. -/
theorem one_le_of_line_subset_nsmul {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    {Δ : Set V} {m : ℕ} {b v : V} (hv : v ≠ 0) (hline : ∀ c : R, b + c • v ∈ m • Δ) :
    1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  have h0 : b + (0 : R) • v ∈ (0 : Set V) := by
    simpa only [hm0, zero_nsmul] using hline 0
  have h1 : b + (1 : R) • v ∈ (0 : Set V) := by
    simpa only [hm0, zero_nsmul] using hline 1
  rw [Set.mem_zero, zero_smul, add_zero] at h0
  rw [Set.mem_zero, h0, zero_add, one_smul] at h1
  exact hv h1

/-- If $G \le \mathrm{GL}_F(V)$ acts irreducibly on a finite-dimensional $F$-vector space $V$,
$\Delta \subseteq V$ is $G$-invariant, and the $m$-fold sumset $m \cdot \Delta$ contains a
nontrivial affine line $\{b + c \cdot v \mid c \in F\}$ with $v \ne 0$ (which automatically forces
$1 \le m$ by `one_le_of_line_subset_nsmul`), then
$(\mathrm{finrank}_F(V) \cdot m) \cdot \Delta = V$. -/
theorem nsmul_eq_univ_of_line_subset
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {G : Subgroup (LinearMap.GeneralLinearGroup F V)}
    (hG : IsIrreducibleLinearSubgroup G)
    {Δ : Set V} (hΔ : ∀ g ∈ G, ∀ x ∈ Δ, g • x ∈ Δ)
    {m : ℕ} {b v : V} (hv : v ≠ 0)
    (hline : ∀ c : F, b + c • v ∈ m • Δ) :
    (Module.finrank F V * m) • Δ = Set.univ := by
  obtain ⟨g, hg⟩ := exists_fin_sum_smul_eq hG hv
  refine Set.eq_univ_of_forall fun x ↦ ?_
  set B : V :=
    ∑ i : Fin (Module.finrank F V), (g i : LinearMap.GeneralLinearGroup F V) • b
  obtain ⟨c, hc⟩ := hg (x - B)
  have hmem :
      ∑ i : Fin (Module.finrank F V),
          (g i : LinearMap.GeneralLinearGroup F V) • (b + c i • v) ∈
        (Module.finrank F V * m) • Δ := by
    rw [mul_nsmul']
    refine fin_sum_mem_nsmul _ fun i ↦ ?_
    exact smul_mem_nsmul_of_invariant (hΔ (g i) (g i).2) (hline (c i))
  have hsum :
      ∑ i : Fin (Module.finrank F V),
          (g i : LinearMap.GeneralLinearGroup F V) • (b + c i • v) = x := by
    have hterm :
        ∀ i : Fin (Module.finrank F V),
          (g i : LinearMap.GeneralLinearGroup F V) • (b + c i • v) =
            (g i : LinearMap.GeneralLinearGroup F V) • b +
              c i • ((g i : LinearMap.GeneralLinearGroup F V) • v) := fun i ↦ by
      have hcomm :
          (g i : LinearMap.GeneralLinearGroup F V) • (c i • v) =
            c i • ((g i : LinearMap.GeneralLinearGroup F V) • v) :=
        ((g i : LinearMap.GeneralLinearGroup F V) : V →ₗ[F] V).map_smul (c i) v
      rw [smul_add, hcomm]
    simp_rw [hterm, Finset.sum_add_distrib, hc]
    exact add_sub_cancel B x
  rwa [hsum] at hmem

/-- Over a prime field $\mathbb{Z}/p\mathbb{Z}$, if $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ acts
irreducibly on $V$, $\Delta \subseteq V$ is $G$-invariant, and
$\{b + c \cdot v \mid c \in \mathbb{Z}/p\mathbb{Z}\} \subseteq m \cdot \Delta$ for some $v \ne 0$,
then $(\mathrm{finrank}_{\mathbb{F}_p}(V) \cdot m) \cdot \Delta = V$. -/
theorem zmod_nsmul_eq_univ_of_line_subset
    {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V]
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (hG : IsIrreducibleLinearSubgroup G)
    {Δ : Set V} (hΔ : ∀ g ∈ G, ∀ x ∈ Δ, g • x ∈ Δ)
    {m : ℕ} {b v : V} (hv : v ≠ 0)
    (hline : {x : V | ∃ c : ZMod p, x = b + c • v} ⊆ m • Δ) :
    (Module.finrank (ZMod p) V * m) • Δ = Set.univ :=
  nsmul_eq_univ_of_line_subset hG hΔ hv fun c ↦ hline ⟨c, rfl⟩

/-- Coset-line formulation over $\mathbb{Z}/p\mathbb{Z}$: if $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$
acts irreducibly on $V$, $\Delta \subseteq V$ is $G$-invariant, and the translated one-dimensional
subspace $b + \mathbb{F}_p v$ lies in $m \cdot \Delta$ for some $v \ne 0$, then
$(\mathrm{finrank}_{\mathbb{F}_p}(V) \cdot m) \cdot \Delta = V$. -/
theorem zmod_nsmul_eq_univ_of_vadd_span_subset
    {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V]
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (hG : IsIrreducibleLinearSubgroup G)
    {Δ : Set V} (hΔ : ∀ g ∈ G, ∀ x ∈ Δ, g • x ∈ Δ)
    {m : ℕ} {b v : V} (hv : v ≠ 0)
    (hline : b +ᵥ ((ZMod p ∙ v : Submodule (ZMod p) V) : Set V) ⊆ m • Δ) :
    (Module.finrank (ZMod p) V * m) • Δ = Set.univ := by
  refine nsmul_eq_univ_of_line_subset hG hΔ hv (b := b) fun c ↦ hline ?_
  have hcv : c • v ∈ ((ZMod p ∙ v : Submodule (ZMod p) V) : Set V) :=
    Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
  rw [← vadd_eq_add b (c • v)]
  exact Set.vadd_mem_vadd_set hcv

end AffineLineSumset

/-! ### 4. Prime-field zero-line and orbit sumset saturation -/

section PrimeFieldOrbitSaturation

/-- Over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), if $v \in \Delta \subseteq V$, then every scalar
multiple $c \cdot v$ ($c \in \mathbb{Z}/p\mathbb{Z}$) lies in $(p - 1) \cdot (\Delta \cup \{0\})$.
-/
theorem zmod_smul_mem_pred_nsmul_union_zero
    {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {Δ : Set V} {v : V} (hv : v ∈ Δ) (c : ZMod p) :
    c • v ∈ (p - 1) • (Δ ∪ {0}) := by
  have hcast : c • v = c.val • v := by
    nth_rw 1 [← ZMod.natCast_zmod_val c]
    rw [Nat.cast_smul_eq_nsmul]
  have hle : c.val ≤ p - 1 := by
    have hlt : c.val < p := ZMod.val_lt c
    have hp_pos : 0 < p := hp.out.pos
    omega
  rw [hcast]
  exact nsmul_subset_nsmul_of_zero_mem (Or.inr rfl) hle (Set.nsmul_mem_nsmul (Or.inl hv))

/-- Over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), if $G \le \mathrm{GL}_{\mathbb{F}_p}(V)$ acts
irreducibly on a finite-dimensional vector space $V$, then for every nonzero vector $v \in V$ the
$(\mathrm{finrank}_{\mathbb{F}_p}(V) \cdot (p - 1))$-fold sumset of $(G \cdot v) \cup \{0\}$ equals
$V$. -/
theorem finrank_mul_pred_nsmul_orbit_union_zero
    {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V]
    {G : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)}
    (hG : IsIrreducibleLinearSubgroup G) {v : V} (hv : v ≠ 0) :
    (Module.finrank (ZMod p) V * (p - 1)) • (MulAction.orbit G v ∪ {0}) = Set.univ := by
  have hInv : ∀ g ∈ G, ∀ x ∈ MulAction.orbit G v ∪ {0},
      g • x ∈ MulAction.orbit G v ∪ {0} := by
    intro g hg x hx
    rcases hx with hx_orb | rfl
    · obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hx_orb
      refine Or.inl (MulAction.mem_orbit_iff.mpr ⟨⟨g, hg⟩ * h, ?_⟩)
      exact mul_smul (⟨g, hg⟩ : G) h v
    · exact Or.inr (smul_zero g)
  refine nsmul_eq_univ_of_line_subset hG hInv hv (b := 0) fun c ↦ ?_
  simpa only [zero_add] using
    zmod_smul_mem_pred_nsmul_union_zero (MulAction.mem_orbit_self v) c

/-! ### 5. Concrete non-vacuity witnesses on $\mathrm{Fin}(2) \to \mathrm{ZMod}(3)$ -/

/-- Coordinate-swap linear equivalence $(x_0, x_1) \mapsto (x_1, x_0)$ on
$\mathrm{Fin}(2) \to \mathrm{ZMod}(3)$. -/
private def swapFinTwoZModThree : (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] (Fin 2 → ZMod 3) where
  toFun x := fun i ↦ if i = 0 then x 1 else x 0
  invFun x := fun i ↦ if i = 0 then x 1 else x 0
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv x := funext fun i ↦ by fin_cases i <;> rfl
  map_add' x y := funext fun i ↦ by fin_cases i <;> simp
  map_smul' c x := funext fun i ↦ by fin_cases i <;> simp

/-- Shear linear equivalence $(x_0, x_1) \mapsto (x_0, x_1 - a x_0)$ on
$\mathrm{Fin}(2) \to \mathrm{ZMod}(3)$. -/
private def shearFinTwoZModThree (a : ZMod 3) :
    (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] (Fin 2 → ZMod 3) where
  toFun x := fun i ↦ if i = 0 then x 0 else x 1 - a * x 0
  invFun x := fun i ↦ if i = 0 then x 0 else x 1 + a * x 0
  left_inv x := funext fun i ↦ by fin_cases i <;> simp
  right_inv x := funext fun i ↦ by fin_cases i <;> simp
  map_add' x y := funext fun i ↦ by fin_cases i <;> simp [mul_add, sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm]
  map_smul' c x := funext fun i ↦ by fin_cases i <;> simp [mul_sub, mul_left_comm]

/-- Concrete two-dimensional prime-field witness: the full general linear group
$\top \le \mathrm{GL}_2(\mathbb{F}_3)$ acts irreducibly on $\mathrm{Fin}(2) \to \mathrm{ZMod}(3)$.
-/
theorem isIrreducibleLinearSubgroup_top_fin_two_zmod_three :
    IsIrreducibleLinearSubgroup
      (⊤ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) (Fin 2 → ZMod 3))) := by
  rw [isIrreducibleLinearSubgroup_iff]
  refine ⟨⟨0, 1, fun h ↦ (by decide : (0 : ZMod 3) ≠ 1) (congrFun h 0)⟩, fun W hInv ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra! hall
      exact hW (eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot _).mpr (hall y hy))
    let e₀ : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then 0 else 1
    have he₀ : e₀ ∈ W := by
      by_cases hw_first : w 0 = 0
      · have hw_second : w 1 ≠ 0 := by
          intro hw1
          apply hw0
          ext i
          fin_cases i
          · exact hw_first
          · exact hw1
        have hswap_mem :
            LinearMap.GeneralLinearGroup.ofLinearEquiv swapFinTwoZModThree • w ∈ W :=
          hInv _ (Subgroup.mem_top _) w hwW
        have hrel : (w 1)⁻¹ •
            (LinearMap.GeneralLinearGroup.ofLinearEquiv swapFinTwoZModThree • w) = e₀ := by
          ext i
          fin_cases i <;> simp [swapFinTwoZModThree, e₀, hw_first, inv_mul_cancel₀ hw_second]
        exact hrel ▸ W.smul_mem (w 1)⁻¹ hswap_mem
      · have hshear_mem :
            LinearMap.GeneralLinearGroup.ofLinearEquiv
              (shearFinTwoZModThree (w 1 * (w 0)⁻¹)) • w ∈ W :=
          hInv _ (Subgroup.mem_top _) w hwW
        have hrel : (w 0)⁻¹ •
            (LinearMap.GeneralLinearGroup.ofLinearEquiv
              (shearFinTwoZModThree (w 1 * (w 0)⁻¹)) • w) = e₀ := by
          ext i
          fin_cases i
          · simp [shearFinTwoZModThree, e₀, inv_mul_cancel₀ hw_first]
          · simp [shearFinTwoZModThree, e₀, mul_assoc, inv_mul_cancel₀ hw_first]
        exact hrel ▸ W.smul_mem (w 0)⁻¹ hshear_mem
    have he₁ : e₁ ∈ W := by
      have hswap_e₀ :
          LinearMap.GeneralLinearGroup.ofLinearEquiv swapFinTwoZModThree • e₀ ∈ W :=
        hInv _ (Subgroup.mem_top _) e₀ he₀
      have hrel : LinearMap.GeneralLinearGroup.ofLinearEquiv swapFinTwoZModThree • e₀ = e₁ := by
        ext i
        fin_cases i <;> rfl
      exact hrel ▸ hswap_e₀
    have hx_decomp : x = x 0 • e₀ + x 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    rw [hx_decomp]
    exact W.add_mem (W.smul_mem (x 0) he₀) (W.smul_mem (x 1) he₁)

/-- Concrete non-vacuity instantiation of prime-field orbit sumset saturation on
$V = \mathrm{Fin}(2) \to \mathrm{ZMod}(3)$ ($d = 2$, $p = 3$, $d(p - 1) = 4$): for the nonzero
standard basis vector $e_0 = (1, 0)$ and $G = \top \le \mathrm{GL}_2(\mathbb{F}_3)$, the $4$-fold
sumset $4 \cdot ((G \cdot e_0) \cup \{0\})$ equals $V$. -/
theorem four_nsmul_orbit_top_fin_two_zmod_three_eq_univ :
    (4 : ℕ) •
      (MulAction.orbit
        (⊤ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) (Fin 2 → ZMod 3)))
        (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else 0) ∪ {0}) = Set.univ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e₀ : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then 1 else 0
  have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hsat :=
    finrank_mul_pred_nsmul_orbit_union_zero
      isIrreducibleLinearSubgroup_top_fin_two_zmod_three he₀
  have hrank : Module.finrank (ZMod 3) (Fin 2 → ZMod 3) * (3 - 1) = 4 := by
    rw [Module.finrank_fin_fun]
  rwa [hrank] at hsat

end PrimeFieldOrbitSaturation

end Papers.arxiv_2305_03460
