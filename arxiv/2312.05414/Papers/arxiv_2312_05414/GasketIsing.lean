module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414v2,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sierpinski Gasket Ising Partition Function Recurrence

Formalizes Sections 1.2, 1.3, and 2 of Shaosong Liu, *Fisher Zeros and its Critical Behavior
for the Ising Model on Sierpinski Gasket* (`arXiv:2312.05414v2`).

## Main declarations

- `GasketInterior`, `GasketVertex`, `gasketGraph`: recursive construction of the $n$-th stage
  Sierpinski gasket graph $\mathcal{G}_n$ with three distinct exterior corners
  `cornerU n`, `cornerV n`, `cornerW n`.
- `SpinConfig`, `edgeAlignment`, `isingHamiltonian`, `gibbsWeight`, `partitionFun`:
  ferromagnetic Ising configurations $\sigma : \mathcal{V}(\mathcal{G}_n) \to \{\pm 1\}$,
  Hamiltonian $H(\sigma)$, Gibbs weight $W_n(\sigma) = y^{\sum \sigma(v)\sigma(w)}$, and
  partition function $Z_n(y)$.
- `partialPartitionU`, `partialPartitionV`: corner-conditioned partial partition functions
  $U_n(y)$ and $V_n(y)$ with base cases, spin-flip and $S_3$ corner symmetries, total
  decomposition `partitionFun_eq_two_mul_add_six_mul` ($Z_n = 2 U_n + 6 V_n$), recurrence
  relations `partialPartitionU_succ` and `partialPartitionV_succ`, and explicit evaluations
  `partitionFun_zero`, `partitionFun_one`, and `partitionFun_two`.

## Source correspondence

- Section 1.2 (`Ising Model`): `SpinConfig`, `isingHamiltonian`, `gibbsWeight`, `partitionFun`,
  `gibbsWeight_eq_exp_neg_hamiltonian_div`.
- Section 1.3 (`Sierpinski Gasket`): `GasketInterior`,
  `GasketVertex`, `gasketGraph`, `finitePressure`.
- Section 2 (`Recursive Relation`): `partialPartitionU`, `partialPartitionV`,
  `partialPartitionU_zero`,
  `partialPartitionV_zero`, `partialPartitionU_one`, `partialPartitionV_one`,
  `partitionFun_eq_two_mul_add_six_mul`, `partialPartitionU_succ`, `partialPartitionV_succ`.
- Section 1.4 (eq. (1.3)): `partitionFun_zero`,
  `partitionFun_one`, `partitionFun_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_05414

open scoped BigOperators

section GasketGraph

/-- Interior vertices of the $n$-th stage Sierpinski gasket graph $\mathcal{G}_n$. At stage $0$
there are no interior vertices; at stage $n + 1$ the interior vertices consist of the three
inner junction vertices `Fin 3` together with the interiors of the three stage-$n$ copies. -/
@[expose] def GasketInterior : ℕ → Type
  | 0 => Empty
  | n + 1 => Fin 3 ⊕ (Fin 3 × GasketInterior n)

/-- Vertex set of the $n$-th stage Sierpinski gasket graph $\mathcal{G}_n$, decomposed into the
three exterior corner vertices `Fin 3` and the interior vertices `GasketInterior n`. -/
abbrev GasketVertex (n : ℕ) : Type := Fin 3 ⊕ GasketInterior n

/-- Finite enumeration of interior gasket vertices. -/
instance instFintypeGasketInterior : (n : ℕ) → Fintype (GasketInterior n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 =>
    let _ : Fintype (GasketInterior n) := instFintypeGasketInterior n
    inferInstanceAs (Fintype (Fin 3 ⊕ (Fin 3 × GasketInterior n)))

/-- Decidable equality on interior gasket vertices. -/
instance instDecidableEqGasketInterior : (n : ℕ) → DecidableEq (GasketInterior n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n + 1 =>
    let _ : DecidableEq (GasketInterior n) := instDecidableEqGasketInterior n
    inferInstanceAs (DecidableEq (Fin 3 ⊕ (Fin 3 × GasketInterior n)))

/-- First exterior corner vertex $u$ of $\mathcal{G}_n$. -/
@[expose] def cornerU (n : ℕ) : GasketVertex n := .inl 0

/-- Second exterior corner vertex $v$ of $\mathcal{G}_n$. -/
@[expose] def cornerV (n : ℕ) : GasketVertex n := .inl 1

/-- Third exterior corner vertex $w$ of $\mathcal{G}_n$. -/
@[expose] def cornerW (n : ℕ) : GasketVertex n := .inl 2

/-- The exterior corners $u$ and $v$ of $\mathcal{G}_n$ are distinct. -/
theorem cornerU_ne_cornerV (n : ℕ) : cornerU n ≠ cornerV n := by
  intro h; cases h

/-- The exterior corners $v$ and $w$ of $\mathcal{G}_n$ are distinct. -/
theorem cornerV_ne_cornerW (n : ℕ) : cornerV n ≠ cornerW n := by
  intro h; cases h

/-- The exterior corners $u$ and $w$ of $\mathcal{G}_n$ are distinct. -/
theorem cornerU_ne_cornerW (n : ℕ) : cornerU n ≠ cornerW n := by
  intro h; cases h

/-- Image in `GasketVertex (n + 1)` of exterior corner `k` of the `i`-th stage-$n$ copy:
copy `0` has corners `(u, a, b)`, copy `1` has `(a, v, c)`, and copy `2` has `(b, c, w)`. -/
@[expose] def subCorner {n : ℕ} (i k : Fin 3) : GasketVertex (n + 1) :=
  match i, k with
  | 0, 0 => .inl 0
  | 0, 1 => .inr (.inl 0)
  | 0, 2 => .inr (.inl 1)
  | 1, 0 => .inr (.inl 0)
  | 1, 1 => .inl 1
  | 1, 2 => .inr (.inl 2)
  | 2, 0 => .inr (.inl 1)
  | 2, 1 => .inr (.inl 2)
  | 2, 2 => .inl 2

private lemma subCorner_injective {n : ℕ} (i : Fin 3) :
    Function.Injective (subCorner (n := n) i) := by
  intro a b h
  fin_cases i <;> fin_cases a <;> fin_cases b <;> dsimp only [subCorner] at h <;>
    first | rfl | cases h

/-- Canonical vertex embedding of the `i`-th copy of $\mathcal{G}_n$ into $\mathcal{G}_{n+1}$. -/
@[expose] def copyEmbed (n : ℕ) (i : Fin 3) : GasketVertex n ↪ GasketVertex (n + 1) where
  toFun
    | .inl k => subCorner i k
    | .inr v => .inr (.inr (i, v))
  inj' := by
    intro x y h
    cases x with
    | inl k₁ =>
      cases y with
      | inl k₂ => exact congrArg Sum.inl (subCorner_injective i h)
      | inr v₂ => fin_cases i <;> fin_cases k₁ <;> dsimp only [subCorner] at h <;> cases h
    | inr v₁ =>
      cases y with
      | inl k₂ => fin_cases i <;> fin_cases k₂ <;> dsimp only [subCorner] at h <;> cases h
      | inr v₂ =>
        injection h with h₁
        injection h₁ with h₂
        exact congrArg Sum.inr (Prod.mk.inj h₂).2

/-- The $n$-th stage Sierpinski gasket simple graph $\mathcal{G}_n$: at $n = 0$ it is the
complete triangle $K_3$, and at $n + 1$ it is the union of three copies of $\mathcal{G}_n$
joined pairwise at the inner junction vertices. -/
@[expose] def gasketGraph : (n : ℕ) → SimpleGraph (GasketVertex n)
  | 0 => ⊤
  | n + 1 => ⨆ i : Fin 3, (gasketGraph n).map (copyEmbed n i)

/-- Decidable adjacency for $\mathcal{G}_n$. -/
instance instDecidableRelGasketGraphAdj : (n : ℕ) → DecidableRel (gasketGraph n).Adj
  | 0 => inferInstanceAs (DecidableRel (⊤ : SimpleGraph (GasketVertex 0)).Adj)
  | n + 1 =>
    let _ : DecidableRel (gasketGraph n).Adj := instDecidableRelGasketGraphAdj n
    fun u v ↦
      decidable_of_iff (∃ i : Fin 3, ((gasketGraph n).map (copyEmbed n i)).Adj u v)
        SimpleGraph.iSup_adj.symm

private lemma subCorner_eq_unique {n : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {k₁ l₁ k₂ l₂ : Fin 3}
    (h₁ : subCorner (n := n) i k₁ = subCorner j l₁)
    (h₂ : subCorner (n := n) i k₂ = subCorner j l₂) :
    subCorner (n := n) i k₁ = subCorner i k₂ := by
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    fin_cases k₁ <;> fin_cases l₁ <;> dsimp only [subCorner] at h₁ <;> cases h₁ <;>
    fin_cases k₂ <;> fin_cases l₂ <;> dsimp only [subCorner] at h₂ <;> first | rfl | cases h₂

private lemma copyEmbed_eq_only_corners {n : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {a b : GasketVertex n} (h : copyEmbed n i a = copyEmbed n j b) :
    ∃ k l : Fin 3, a = .inl k ∧ b = .inl l ∧ subCorner (n := n) i k = subCorner j l := by
  cases a with
  | inr v =>
    cases b with
    | inl l =>
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
        fin_cases l <;> dsimp only [copyEmbed, subCorner] at h <;> cases h
    | inr w =>
      dsimp [copyEmbed] at h
      injection h with h₁
      injection h₁ with h₂
      exact absurd (Prod.mk.inj h₂).1 hij
  | inl k =>
    cases b with
    | inr w =>
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
        fin_cases k <;> dsimp only [copyEmbed, subCorner] at h <;> cases h
    | inl l => exact ⟨k, l, rfl, rfl, h⟩

private lemma copyEmbed_overlap_unique {n : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {a₁ b₁ a₂ b₂ : GasketVertex n}
    (h₁ : copyEmbed n i a₁ = copyEmbed n j b₁)
    (h₂ : copyEmbed n i a₂ = copyEmbed n j b₂) :
    copyEmbed n i a₁ = copyEmbed n i a₂ := by
  rcases copyEmbed_eq_only_corners hij h₁ with ⟨k₁, l₁, rfl, rfl, hk₁⟩
  rcases copyEmbed_eq_only_corners hij h₂ with ⟨k₂, l₂, rfl, rfl, hk₂⟩
  exact subCorner_eq_unique hij hk₁ hk₂

private lemma disjoint_copy_map {n : ℕ} {i j : Fin 3} (hij : i ≠ j) :
    Disjoint ((gasketGraph n).map (copyEmbed n i)) ((gasketGraph n).map (copyEmbed n j)) := by
  rw [SimpleGraph.disjoint_left]
  intro x y hi hj
  rcases (SimpleGraph.map_adj (copyEmbed n i) (gasketGraph n) x y).mp hi with
    ⟨a₁, a₂, _, rfl, rfl⟩
  rcases (SimpleGraph.map_adj (copyEmbed n j) (gasketGraph n) _ _).mp hj with
    ⟨b₁, b₂, _, hb₁, hb₂⟩
  exact ((gasketGraph n).map (copyEmbed n i)).ne_of_adj hi
    (copyEmbed_overlap_unique hij hb₁.symm hb₂.symm)

end GasketGraph

section IsingModel

/-- Ferromagnetic Ising spin configuration $\sigma : \mathcal{V}(\mathcal{G}_n) \to \{\pm 1\}$,
represented by `Bool` (`true ↦ 1`, `false ↦ -1`). -/
abbrev SpinConfig (n : ℕ) : Type := GasketVertex n → Bool

/-- Spin value $\pm 1 \in \mathbb{Z}$ associated to a Boolean spin (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def spinVal : Bool → ℤ
  | true => 1
  | false => -1

/-- Spin interaction $\sigma(v)\sigma(w) \in \{\pm 1\}$ on an unordered vertex pair. -/
@[expose] def edgeSpin {n : ℕ} (σ : SpinConfig n) : Sym2 (GasketVertex n) → ℤ :=
  Sym2.lift ⟨fun v w ↦ spinVal (σ v) * spinVal (σ w),
    fun v w ↦ mul_comm (spinVal (σ v)) (spinVal (σ w))⟩

/-- Nearest-neighbor spin alignment sum $\sum_{\langle v, w \rangle \in \mathcal{E}_n}
\sigma(v)\sigma(w)$ over the edges of $\mathcal{G}_n$. -/
@[expose] def edgeAlignment (n : ℕ) (σ : SpinConfig n) : ℤ :=
  ∑ e ∈ (gasketGraph n).edgeFinset, edgeSpin σ e

/-- Ferromagnetic Ising Hamiltonian $H(\sigma) := -J \sum_{\langle v, w \rangle \in \mathcal{E}_n}
\sigma(v)\sigma(w)$ with coupling constant $J \in \mathbb{R}$. -/
@[expose] def isingHamiltonian (J : ℝ) (n : ℕ) (σ : SpinConfig n) : ℝ :=
  -J * (edgeAlignment n σ : ℝ)

/-- Gibbs weight $W_n(\sigma) := y^{\sum_{\langle v, w \rangle \in \mathcal{E}_n}
\sigma(v)\sigma(w)}$ in terms of the Boltzmann variable $y = e^{J/T} \in \mathbb{C}$. -/
@[expose] noncomputable def gibbsWeight (n : ℕ) (y : ℂ) (σ : SpinConfig n) : ℂ :=
  y ^ edgeAlignment n σ

/-- Bridge between the complex Gibbs weight `gibbsWeight` at $y = e^{J/T}$ and the Boltzmann
weight $e^{-H(\sigma)/T}$ for $T \ne 0$. -/
theorem gibbsWeight_eq_exp_neg_hamiltonian_div (J T : ℝ) (hT : T ≠ 0) (n : ℕ)
    (σ : SpinConfig n) :
    gibbsWeight n (Real.exp (J / T) : ℂ) σ =
      (Real.exp (-isingHamiltonian J n σ / T) : ℂ) := by
  rw [gibbsWeight, isingHamiltonian, ← Complex.ofReal_zpow]
  congr 1
  rw [← Real.rpow_intCast, ← Real.exp_mul]
  congr 1
  field_simp [hT]

/-- Partition function $Z_n(y) := \sum_{\sigma \in \Conf(\mathcal{G}_n)} W_n(\sigma)$. -/
@[expose] noncomputable def partitionFun (n : ℕ) (y : ℂ) : ℂ :=
  ∑ σ : SpinConfig n, gibbsWeight n y σ

/-- Finite-stage pressure $\frac{1}{4 \cdot 3^n} \log \|Z_n(y)\|$ at stage $n$. -/
@[expose] noncomputable def finitePressure (n : ℕ) (y : ℂ) : ℝ :=
  (1 / (4 * (3 : ℝ) ^ n)) * Real.log ‖partitionFun n y‖

theorem finitePressure_def (n : ℕ) (y : ℂ) :
    finitePressure n y = (1 / (4 * (3 : ℝ) ^ n)) * Real.log ‖partitionFun n y‖ := rfl

private lemma gasketGraph_succ_eq (n : ℕ) :
    gasketGraph (n + 1) =
      (gasketGraph n).map (copyEmbed n 0) ⊔
        ((gasketGraph n).map (copyEmbed n 1) ⊔ (gasketGraph n).map (copyEmbed n 2)) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  simp only [gasketGraph, ← Finset.sup_univ_eq_iSup, hu, Finset.sup_insert, Finset.sup_singleton]

private lemma edgeFinset_succ (n : ℕ) :
    (gasketGraph (n + 1)).edgeFinset =
      ((gasketGraph n).map (copyEmbed n 0)).edgeFinset ∪
        (((gasketGraph n).map (copyEmbed n 1)).edgeFinset ∪
          ((gasketGraph n).map (copyEmbed n 2)).edgeFinset) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      gasketGraph_succ_eq, SimpleGraph.sup_adj]

/-- Edge alignment sum on $\mathcal{G}_{n+1}$ decomposes into the sum of the edge alignment
sums on the three stage-$n$ copies. -/
theorem edgeAlignment_succ (n : ℕ) (σ : SpinConfig (n + 1)) :
    edgeAlignment (n + 1) σ = ∑ i : Fin 3, edgeAlignment n (σ ∘ copyEmbed n i) := by
  have hd01 : Disjoint ((gasketGraph n).map (copyEmbed n 0))
      ((gasketGraph n).map (copyEmbed n 1)) := disjoint_copy_map (by decide)
  have hd02 : Disjoint ((gasketGraph n).map (copyEmbed n 0))
      ((gasketGraph n).map (copyEmbed n 2)) := disjoint_copy_map (by decide)
  have hd12 : Disjoint ((gasketGraph n).map (copyEmbed n 1))
      ((gasketGraph n).map (copyEmbed n 2)) := disjoint_copy_map (by decide)
  have he12 : Disjoint ((gasketGraph n).map (copyEmbed n 1)).edgeFinset
      ((gasketGraph n).map (copyEmbed n 2)).edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr hd12
  have he0 : Disjoint ((gasketGraph n).map (copyEmbed n 0)).edgeFinset
      (((gasketGraph n).map (copyEmbed n 1)).edgeFinset ∪
        ((gasketGraph n).map (copyEmbed n 2)).edgeFinset) :=
    Finset.disjoint_union_right.mpr
      ⟨SimpleGraph.disjoint_edgeFinset.mpr hd01, SimpleGraph.disjoint_edgeFinset.mpr hd02⟩
  have hcopy (i : Fin 3) :
      ∑ e ∈ ((gasketGraph n).map (copyEmbed n i)).edgeFinset, edgeSpin σ e =
        edgeAlignment n (σ ∘ copyEmbed n i) := by
    rw [SimpleGraph.edgeFinset_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind
    rfl
  rw [edgeAlignment, edgeFinset_succ, Finset.sum_union he0, Finset.sum_union he12,
    hcopy 0, hcopy 1, hcopy 2, Fin.sum_univ_three]
  ring

private lemma edgeAlignment_zero_formula (b₀ b₁ b₂ : Bool) :
    edgeAlignment 0 (Sum.elim ![b₀, b₁, b₂] Empty.elim) =
      spinVal b₀ * spinVal b₁ + spinVal b₁ * spinVal b₂ + spinVal b₀ * spinVal b₂ := by
  simp only [edgeAlignment, gasketGraph]
  revert b₀ b₁ b₂
  decide

private lemma edgeAlignment_zero_odd (b₀ b₁ b₂ : Bool) :
    Odd (edgeAlignment 0 (Sum.elim ![b₀, b₁, b₂] Empty.elim)) := by
  rw [edgeAlignment_zero_formula]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

private lemma edgeAlignment_odd : ∀ (n : ℕ) (σ : SpinConfig n), Odd (edgeAlignment n σ)
  | 0, σ => by
    have hσ : σ = Sum.elim ![σ (.inl 0), σ (.inl 1), σ (.inl 2)] Empty.elim := by
      ext x
      rcases x with k | v
      · fin_cases k <;> rfl
      · exact Empty.elim v
    rw [hσ]
    exact edgeAlignment_zero_odd _ _ _
  | n + 1, σ => by
    rw [edgeAlignment_succ, Fin.sum_univ_three]
    exact ((edgeAlignment_odd n (σ ∘ copyEmbed n 0)).add_odd
      (edgeAlignment_odd n (σ ∘ copyEmbed n 1))).add_odd
      (edgeAlignment_odd n (σ ∘ copyEmbed n 2))

private lemma odd_ne_zero {k : ℤ} (hk : Odd k) : k ≠ 0 := by
  rintro rfl
  rcases hk with ⟨m, hm⟩
  omega

private lemma gibbsWeight_succ (n : ℕ) (y : ℂ) (σ : SpinConfig (n + 1)) :
    gibbsWeight (n + 1) y σ = ∏ i : Fin 3, gibbsWeight n y (σ ∘ copyEmbed n i) := by
  simp only [gibbsWeight, edgeAlignment_succ, Fin.sum_univ_three, Fin.prod_univ_three]
  by_cases hy : y = 0
  · subst hy
    have h0 := odd_ne_zero (edgeAlignment_odd (n + 1) σ)
    have h1 := odd_ne_zero (edgeAlignment_odd n (σ ∘ copyEmbed n 0))
    have h2 := odd_ne_zero (edgeAlignment_odd n (σ ∘ copyEmbed n 1))
    have h3 := odd_ne_zero (edgeAlignment_odd n (σ ∘ copyEmbed n 2))
    rw [edgeAlignment_succ, Fin.sum_univ_three] at h0
    simp [zero_zpow, h0, h1, h2, h3]
  · rw [zpow_add₀ hy, zpow_add₀ hy]

end IsingModel

section SymmetriesAndRecurrence

/-- Sum of Gibbs weights over all interior spin configurations of $\mathcal{G}_n$ with fixed
exterior corner spins `c : Fin 3 → Bool`. -/
@[expose] noncomputable def cornerSum (n : ℕ) (y : ℂ) (c : Fin 3 → Bool) : ℂ :=
  ∑ int : GasketInterior n → Bool, gibbsWeight n y (Sum.elim c int)

/-- Partial partition function $U_n(y)$ summing `gibbsWeight n y σ` over configurations with
all three exterior corners aligned ($\sigma(u) = \sigma(v) = \sigma(w) = 1$). -/
@[expose] noncomputable def partialPartitionU (n : ℕ) (y : ℂ) : ℂ :=
  ∑ σ : SpinConfig n,
    if σ (cornerU n) = true ∧ σ (cornerV n) = true ∧ σ (cornerW n) = true then
      gibbsWeight n y σ
    else 0

/-- Partial partition function $V_n(y)$ summing `gibbsWeight n y σ` over configurations with
exterior corners $\sigma(u) = \sigma(v) = 1$ and $\sigma(w) = -1$. -/
@[expose] noncomputable def partialPartitionV (n : ℕ) (y : ℂ) : ℂ :=
  ∑ σ : SpinConfig n,
    if σ (cornerU n) = true ∧ σ (cornerV n) = true ∧ σ (cornerW n) = false then
      gibbsWeight n y σ
    else 0

private lemma sum_spinConfig_eq_sum_cornerSum (n : ℕ) (f : SpinConfig n → ℂ) :
    ∑ σ : SpinConfig n, f σ =
      ∑ c : Fin 3 → Bool, ∑ int : GasketInterior n → Bool, f (Sum.elim c int) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (α := Fin 3) (β := GasketInterior n)
    (γ := Bool)) _ _ fun σ ↦ ?_
  congr 1
  ext x
  cases x <;> rfl

/-- Partition function $Z_n(y)$ equals the sum of `cornerSum n y c` over all 8 exterior corner
spin assignments `c : Fin 3 → Bool`. -/
theorem partitionFun_eq_sum_cornerSum (n : ℕ) (y : ℂ) :
    partitionFun n y = ∑ c : Fin 3 → Bool, cornerSum n y c :=
  sum_spinConfig_eq_sum_cornerSum n (gibbsWeight n y)

/-- Characterization of $U_n(y)$ as `cornerSum n y ![true, true, true]`. -/
theorem partialPartitionU_eq_cornerSum (n : ℕ) (y : ℂ) :
    partialPartitionU n y = cornerSum n y ![true, true, true] := by
  rw [partialPartitionU, sum_spinConfig_eq_sum_cornerSum, cornerSum,
    Finset.sum_eq_single ![true, true, true]]
  · refine Finset.sum_congr rfl fun int _ ↦ ?_
    simp [cornerU, cornerV, cornerW]
  · intro c _ hc
    refine Finset.sum_eq_zero fun int _ ↦ ?_
    rw [ite_eq_right_iff]
    intro ⟨h0, h1, h2⟩
    exfalso
    apply hc
    ext k
    fin_cases k <;> simp_all [cornerU, cornerV, cornerW]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Characterization of $V_n(y)$ as `cornerSum n y ![true, true, false]`. -/
theorem partialPartitionV_eq_cornerSum (n : ℕ) (y : ℂ) :
    partialPartitionV n y = cornerSum n y ![true, true, false] := by
  rw [partialPartitionV, sum_spinConfig_eq_sum_cornerSum, cornerSum,
    Finset.sum_eq_single ![true, true, false]]
  · refine Finset.sum_congr rfl fun int _ ↦ ?_
    simp [cornerU, cornerV, cornerW]
  · intro c _ hc
    refine Finset.sum_eq_zero fun int _ ↦ ?_
    rw [ite_eq_right_iff]
    intro ⟨h0, h1, h2⟩
    exfalso
    apply hc
    ext k
    fin_cases k <;> simp_all [cornerU, cornerV, cornerW]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Global $\mathbb{Z}/2\mathbb{Z}$ spin-flip invariance of the Gibbs weight:
$W_n(-\sigma) = W_n(\sigma)$. -/
theorem gibbsWeight_not (n : ℕ) (y : ℂ) (σ : SpinConfig n) :
    gibbsWeight n y (fun v ↦ !(σ v)) = gibbsWeight n y σ := by
  simp only [gibbsWeight, edgeAlignment]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ v w =>
    simp only [edgeSpin, Sym2.lift_mk]
    cases σ v <;> cases σ w <;> decide

private def boolNotEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private lemma cornerSum_not (n : ℕ) (y : ℂ) (c : Fin 3 → Bool) :
    cornerSum n y (fun k ↦ !(c k)) = cornerSum n y c := by
  rw [cornerSum, cornerSum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ boolNotEquiv) _ _ fun int ↦ ?_
  have hflip : Sum.elim (fun k ↦ !(c k)) int =
      fun x ↦ !(Sum.elim c ((Equiv.piCongrRight fun _ ↦ boolNotEquiv) int) x) := by
    ext x
    cases x with
    | inl k => rfl
    | inr v => exact (Bool.not_not (int v)).symm
  rw [hflip, gibbsWeight_not]

private def swap01Interior : (n : ℕ) → GasketInterior n → GasketInterior n
  | 0, v => Empty.elim v
  | _ + 1, .inl m => .inl (Equiv.swap 1 2 m)
  | n + 1, .inr (i, v) => .inr (Equiv.swap 0 1 i, swap01Interior n v)

private def swap12Interior : (n : ℕ) → GasketInterior n → GasketInterior n
  | 0, v => Empty.elim v
  | _ + 1, .inl m => .inl (Equiv.swap 0 1 m)
  | n + 1, .inr (i, v) => .inr (Equiv.swap 1 2 i, swap12Interior n v)

private lemma swap01Interior_involutive : ∀ {n : ℕ} (v : GasketInterior n),
    swap01Interior n (swap01Interior n v) = v
  | 0, v => Empty.elim v
  | _ + 1, .inl m => by simp only [swap01Interior, Equiv.swap_apply_self]; rfl
  | _ + 1, .inr (i, v) => by
    simp only [swap01Interior, Equiv.swap_apply_self, swap01Interior_involutive v]; rfl

private lemma swap12Interior_involutive : ∀ {n : ℕ} (v : GasketInterior n),
    swap12Interior n (swap12Interior n v) = v
  | 0, v => Empty.elim v
  | _ + 1, .inl m => by simp only [swap12Interior, Equiv.swap_apply_self]; rfl
  | _ + 1, .inr (i, v) => by
    simp only [swap12Interior, Equiv.swap_apply_self, swap12Interior_involutive v]; rfl

private def swap01Vertex (n : ℕ) : GasketVertex n → GasketVertex n :=
  Sum.map (Equiv.swap 0 1) (swap01Interior n)

private def swap12Vertex (n : ℕ) : GasketVertex n → GasketVertex n :=
  Sum.map (Equiv.swap 1 2) (swap12Interior n)

private lemma swap01Vertex_involutive (n : ℕ) : Function.Involutive (swap01Vertex n)
  | .inl k => by simp [swap01Vertex]
  | .inr v => by simp [swap01Vertex, swap01Interior_involutive v]

private lemma swap12Vertex_involutive (n : ℕ) : Function.Involutive (swap12Vertex n)
  | .inl k => by simp [swap12Vertex]
  | .inr v => by simp [swap12Vertex, swap12Interior_involutive v]

private lemma swap01Vertex_copyEmbed (n : ℕ) (i : Fin 3) (x : GasketVertex n) :
    swap01Vertex (n + 1) (copyEmbed n i x) =
      copyEmbed n (Equiv.swap 0 1 i) (swap01Vertex n x) := by
  cases x with
  | inl k => fin_cases i <;> fin_cases k <;> rfl
  | inr v => rfl

private lemma swap12Vertex_copyEmbed (n : ℕ) (i : Fin 3) (x : GasketVertex n) :
    swap12Vertex (n + 1) (copyEmbed n i x) =
      copyEmbed n (Equiv.swap 1 2 i) (swap12Vertex n x) := by
  cases x with
  | inl k => fin_cases i <;> fin_cases k <;> rfl
  | inr v => rfl

private lemma swap01Vertex_adj : (n : ℕ) → {x y : GasketVertex n} →
    (gasketGraph n).Adj (swap01Vertex n x) (swap01Vertex n y) ↔ (gasketGraph n).Adj x y
  | 0, x, y => by
    simp only [gasketGraph, SimpleGraph.top_adj, ne_eq]
    exact (swap01Vertex_involutive 0).injective.ne_iff
  | n + 1, x, y => by
    simp only [gasketGraph, SimpleGraph.iSup_adj, SimpleGraph.map_adj]
    constructor
    · rintro ⟨i, a, b, hadj, ha, hb⟩
      refine ⟨Equiv.swap 0 1 i, swap01Vertex n a, swap01Vertex n b,
        (swap01Vertex_adj n).mpr hadj, ?_, ?_⟩
      · have h := congrArg (swap01Vertex (n + 1)) ha
        rw [swap01Vertex_copyEmbed, swap01Vertex_involutive] at h
        exact h
      · have h := congrArg (swap01Vertex (n + 1)) hb
        rw [swap01Vertex_copyEmbed, swap01Vertex_involutive] at h
        exact h
    · rintro ⟨i, a, b, hadj, rfl, rfl⟩
      exact ⟨Equiv.swap 0 1 i, swap01Vertex n a, swap01Vertex n b,
        (swap01Vertex_adj n).mpr hadj, (swap01Vertex_copyEmbed n i a).symm,
        (swap01Vertex_copyEmbed n i b).symm⟩

private lemma swap12Vertex_adj : (n : ℕ) → {x y : GasketVertex n} →
    (gasketGraph n).Adj (swap12Vertex n x) (swap12Vertex n y) ↔ (gasketGraph n).Adj x y
  | 0, x, y => by
    simp only [gasketGraph, SimpleGraph.top_adj, ne_eq]
    exact (swap12Vertex_involutive 0).injective.ne_iff
  | n + 1, x, y => by
    simp only [gasketGraph, SimpleGraph.iSup_adj, SimpleGraph.map_adj]
    constructor
    · rintro ⟨i, a, b, hadj, ha, hb⟩
      refine ⟨Equiv.swap 1 2 i, swap12Vertex n a, swap12Vertex n b,
        (swap12Vertex_adj n).mpr hadj, ?_, ?_⟩
      · have h := congrArg (swap12Vertex (n + 1)) ha
        rw [swap12Vertex_copyEmbed, swap12Vertex_involutive] at h
        exact h
      · have h := congrArg (swap12Vertex (n + 1)) hb
        rw [swap12Vertex_copyEmbed, swap12Vertex_involutive] at h
        exact h
    · rintro ⟨i, a, b, hadj, rfl, rfl⟩
      exact ⟨Equiv.swap 1 2 i, swap12Vertex n a, swap12Vertex n b,
        (swap12Vertex_adj n).mpr hadj, (swap12Vertex_copyEmbed n i a).symm,
        (swap12Vertex_copyEmbed n i b).symm⟩

private def swap01Iso (n : ℕ) : gasketGraph n ≃g gasketGraph n where
  toEquiv := (swap01Vertex_involutive n).toPerm
  map_rel_iff' := swap01Vertex_adj n

private def swap12Iso (n : ℕ) : gasketGraph n ≃g gasketGraph n where
  toEquiv := (swap12Vertex_involutive n).toPerm
  map_rel_iff' := swap12Vertex_adj n

private lemma edgeAlignment_iso {n : ℕ} (φ : gasketGraph n ≃g gasketGraph n)
    (hinv : Function.Involutive φ) (σ : SpinConfig n) :
    edgeAlignment n (σ ∘ φ) = edgeAlignment n σ := by
  let f : GasketVertex n ↪ GasketVertex n := φ.toEquiv.toEmbedding
  have hedge : (gasketGraph n).edgeFinset.map f.sym2Map = (gasketGraph n).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Function.Embedding.sym2Map_apply]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact φ.map_rel_iff.mpr he'
          · exact (φ.map_rel_iff.mpr he').symm
      · intro hxy
        refine ⟨s(φ.symm x, φ.symm y), φ.map_rel_iff.mp (by simpa using hxy), ?_⟩
        simp [f]
  conv_lhs => rw [edgeAlignment, ← hedge, Finset.sum_map]
  rw [edgeAlignment]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind
  simp [f, edgeSpin, hinv _]

private def swap01InteriorEquiv (n : ℕ) :
    (GasketInterior n → Bool) ≃ (GasketInterior n → Bool) where
  toFun int v := int (swap01Interior n v)
  invFun int v := int (swap01Interior n v)
  left_inv int := by ext v; simp [swap01Interior_involutive v]
  right_inv int := by ext v; simp [swap01Interior_involutive v]

private def swap12InteriorEquiv (n : ℕ) :
    (GasketInterior n → Bool) ≃ (GasketInterior n → Bool) where
  toFun int v := int (swap12Interior n v)
  invFun int v := int (swap12Interior n v)
  left_inv int := by ext v; simp [swap12Interior_involutive v]
  right_inv int := by ext v; simp [swap12Interior_involutive v]

private lemma cornerSum_swap01 (n : ℕ) (y : ℂ) (c : Fin 3 → Bool) :
    cornerSum n y (c ∘ Equiv.swap 0 1) = cornerSum n y c := by
  rw [cornerSum, cornerSum]
  refine Fintype.sum_equiv (swap01InteriorEquiv n) _ _ fun int ↦ ?_
  have hcomp : Sum.elim (c ∘ Equiv.swap 0 1) int =
      Sum.elim c (swap01InteriorEquiv n int) ∘ swap01Iso n := by
    ext x
    rcases x with k | v <;>
      simp [swap01Iso, swap01Vertex, swap01InteriorEquiv, swap01Interior_involutive]
  rw [hcomp, gibbsWeight, edgeAlignment_iso (swap01Iso n) (swap01Vertex_involutive n),
    ← gibbsWeight]

private lemma cornerSum_swap12 (n : ℕ) (y : ℂ) (c : Fin 3 → Bool) :
    cornerSum n y (c ∘ Equiv.swap 1 2) = cornerSum n y c := by
  rw [cornerSum, cornerSum]
  refine Fintype.sum_equiv (swap12InteriorEquiv n) _ _ fun int ↦ ?_
  have hcomp : Sum.elim (c ∘ Equiv.swap 1 2) int =
      Sum.elim c (swap12InteriorEquiv n int) ∘ swap12Iso n := by
    ext x
    rcases x with k | v <;>
      simp [swap12Iso, swap12Vertex, swap12InteriorEquiv, swap12Interior_involutive]
  rw [hcomp, gibbsWeight, edgeAlignment_iso (swap12Iso n) (swap12Vertex_involutive n),
    ← gibbsWeight]

private lemma cornerSum_swap (n : ℕ) (y : ℂ) (a b : Fin 3) (d : Fin 3 → Bool) :
    cornerSum n y (d ∘ Equiv.swap a b) = cornerSum n y d := by
  have h02 : Equiv.swap (0 : Fin 3) 2 =
      Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  fin_cases a <;> fin_cases b
  · simp
  · exact cornerSum_swap01 n y d
  · change cornerSum n y (d ∘ Equiv.swap (0 : Fin 3) 2) = cornerSum n y d
    rw [h02, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc,
      ← Function.comp_assoc, cornerSum_swap01, cornerSum_swap12, cornerSum_swap01]
  · rw [Equiv.swap_comm]
    exact cornerSum_swap01 n y d
  · simp
  · exact cornerSum_swap12 n y d
  · change cornerSum n y (d ∘ Equiv.swap (2 : Fin 3) 0) = cornerSum n y d
    rw [Equiv.swap_comm, h02, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc,
      ← Function.comp_assoc, cornerSum_swap01, cornerSum_swap12, cornerSum_swap01]
  · rw [Equiv.swap_comm]
    exact cornerSum_swap12 n y d
  · simp

/-- Symmetry of the corner-conditioned sum under all $S_3$ permutations of the three exterior
corners of $\mathcal{G}_n$. -/
theorem cornerSum_perm (n : ℕ) (y : ℂ) (c : Fin 3 → Bool) (π : Equiv.Perm (Fin 3)) :
    cornerSum n y (c ∘ π) = cornerSum n y c := by
  revert c
  refine Equiv.Perm.swap_induction_on π (fun _ ↦ rfl) fun π x z _ ih c ↦ ?_
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, cornerSum_swap]

private lemma cornerSum_ttt (n : ℕ) (y : ℂ) :
    cornerSum n y ![true, true, true] = partialPartitionU n y :=
  (partialPartitionU_eq_cornerSum n y).symm

private lemma cornerSum_fff (n : ℕ) (y : ℂ) :
    cornerSum n y ![false, false, false] = partialPartitionU n y := by
  have h : (fun k : Fin 3 ↦ !(![true, true, true] k)) = ![false, false, false] := by
    ext k; fin_cases k <;> rfl
  rw [← h, cornerSum_not, cornerSum_ttt]

private lemma cornerSum_ttf (n : ℕ) (y : ℂ) :
    cornerSum n y ![true, true, false] = partialPartitionV n y :=
  (partialPartitionV_eq_cornerSum n y).symm

private lemma cornerSum_tft (n : ℕ) (y : ℂ) :
    cornerSum n y ![true, false, true] = partialPartitionV n y := by
  have h : ![true, true, false] ∘ Equiv.swap (1 : Fin 3) 2 = ![true, false, true] := by
    ext k; fin_cases k <;> rfl
  rw [← h, cornerSum_swap12, cornerSum_ttf]

private lemma cornerSum_ftt (n : ℕ) (y : ℂ) :
    cornerSum n y ![false, true, true] = partialPartitionV n y := by
  have h : ![true, false, true] ∘ Equiv.swap (0 : Fin 3) 1 = ![false, true, true] := by
    ext k; fin_cases k <;> rfl
  rw [← h, cornerSum_swap01, cornerSum_tft]

private lemma cornerSum_fft (n : ℕ) (y : ℂ) :
    cornerSum n y ![false, false, true] = partialPartitionV n y := by
  have h : (fun k : Fin 3 ↦ !(![true, true, false] k)) = ![false, false, true] := by
    ext k; fin_cases k <;> rfl
  rw [← h, cornerSum_not, cornerSum_ttf]

private lemma cornerSum_ftf (n : ℕ) (y : ℂ) :
    cornerSum n y ![false, true, false] = partialPartitionV n y := by
  have h : (fun k : Fin 3 ↦ !(![true, false, true] k)) = ![false, true, false] := by
    ext k; fin_cases k <;> rfl
  rw [← h, cornerSum_not, cornerSum_tft]

private lemma cornerSum_tff (n : ℕ) (y : ℂ) :
    cornerSum n y ![true, false, false] = partialPartitionV n y := by
  have h : (fun k : Fin 3 ↦ !(![false, true, true] k)) = ![true, false, false] := by
    ext k; fin_cases k <;> rfl
  rw [← h, cornerSum_not, cornerSum_ftt]

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℂ) :
    ∑ c : Fin 3 → Bool, f c =
      f ![true, true, true] + f ![true, true, false] +
      f ![true, false, true] + f ![true, false, false] +
      f ![false, true, true] + f ![false, true, false] +
      f ![false, false, true] + f ![false, false, false] := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun c ↦ (c 0, c 1, c 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun c ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun ⟨a, b, c⟩ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2.1, p.2.2])
      (fun c ↦ by congr 1; ext k; fin_cases k <;> rfl),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma cornerSum_zero_eq (y : ℂ) (c : Fin 3 → Bool) :
    cornerSum 0 y c = gibbsWeight 0 y (Sum.elim c Empty.elim) := by
  rw [cornerSum]
  refine Finset.sum_eq_single Empty.elim (fun int _ hint ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)
  exfalso
  apply hint
  ext v
  exact Empty.elim v

/-- Base case $U_0(y) = y^3$. -/
theorem partialPartitionU_zero (y : ℂ) : partialPartitionU 0 y = y ^ (3 : ℤ) := by
  rw [partialPartitionU_eq_cornerSum, cornerSum_zero_eq, gibbsWeight, edgeAlignment_zero_formula]
  simp only [spinVal]
  norm_num

/-- Base case $V_0(y) = y^{-1}$. -/
theorem partialPartitionV_zero (y : ℂ) : partialPartitionV 0 y = y ^ (-1 : ℤ) := by
  rw [partialPartitionV_eq_cornerSum, cornerSum_zero_eq, gibbsWeight, edgeAlignment_zero_formula]
  simp only [spinVal]
  norm_num

/-- Equation (2.4): total partition function $Z_n(y) = 2 U_n(y) + 6 V_n(y)$ for all
$n \in \mathbb{N}$ and $y \in \mathbb{C}$. -/
theorem partitionFun_eq_two_mul_add_six_mul (n : ℕ) (y : ℂ) :
    partitionFun n y = 2 * partialPartitionU n y + 6 * partialPartitionV n y := by
  rw [partitionFun_eq_sum_cornerSum, sum_fin3_bool, cornerSum_ttt, cornerSum_ttf,
    cornerSum_tft, cornerSum_tff, cornerSum_ftt, cornerSum_ftf, cornerSum_fft, cornerSum_fff]
  ring

private def subCornerSpin (ext junc : Fin 3 → Bool) (i : Fin 3) : Fin 3 → Bool :=
  match i with
  | 0 => ![ext 0, junc 0, junc 1]
  | 1 => ![junc 0, ext 1, junc 2]
  | 2 => ![junc 1, junc 2, ext 2]

private def interiorEquiv (n : ℕ) :
    (GasketInterior (n + 1) → Bool) ≃
      (Fin 3 → Bool) × (Fin 3 → GasketInterior n → Bool) where
  toFun f := (fun m ↦ f (.inl m), fun i v ↦ f (.inr (i, v)))
  invFun p
    | .inl m => p.1 m
    | .inr (i, v) => p.2 i v
  left_inv f := by ext x; rcases x with m | ⟨i, v⟩ <;> rfl
  right_inv p := rfl

private lemma cornerSum_succ_formula (n : ℕ) (y : ℂ) (ext : Fin 3 → Bool) :
    cornerSum (n + 1) y ext =
      ∑ junc : Fin 3 → Bool, ∏ i : Fin 3, cornerSum n y (subCornerSpin ext junc i) := by
  rw [cornerSum, Fintype.sum_equiv (interiorEquiv n) _
    (fun p ↦ gibbsWeight (n + 1) y (Sum.elim ext ((interiorEquiv n).symm p)))
    (fun int ↦ by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun junc _ ↦ ?_
  have hcomp (i : Fin 3) (int : Fin 3 → GasketInterior n → Bool) :
      Sum.elim ext ((interiorEquiv n).symm (junc, int)) ∘ copyEmbed n i =
        Sum.elim (subCornerSpin ext junc i) (int i) := by
    ext x
    cases x with
    | inl k =>
      fin_cases i <;> fin_cases k <;>
        dsimp [interiorEquiv, copyEmbed, subCorner, subCornerSpin] <;> rfl
    | inr v =>
      dsimp [interiorEquiv, copyEmbed]
      rfl
  simp only [cornerSum]
  have hprod :
      (∑ int : Fin 3 → GasketInterior n → Bool,
        gibbsWeight (n + 1) y (Sum.elim ext ((interiorEquiv n).symm (junc, int)))) =
      ∑ int : Fin 3 → GasketInterior n → Bool,
        ∏ i : Fin 3, gibbsWeight n y (Sum.elim (subCornerSpin ext junc i) (int i)) := by
    refine Finset.sum_congr rfl fun int _ ↦ ?_
    rw [gibbsWeight_succ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hcomp]
  rw [hprod]
  exact (Fintype.prod_sum fun i (int_i : GasketInterior n → Bool) ↦
    gibbsWeight n y (Sum.elim (subCornerSpin ext junc i) int_i)).symm

/-- Equation (2.2): recurrence relation
$U_{n+1}(y) = U_n(y)^3 + 3 U_n(y) V_n(y)^2 + 4 V_n(y)^3$. -/
theorem partialPartitionU_succ (n : ℕ) (y : ℂ) :
    partialPartitionU (n + 1) y =
      partialPartitionU n y ^ 3 + 3 * partialPartitionU n y * partialPartitionV n y ^ 2 +
        4 * partialPartitionV n y ^ 3 := by
  rw [partialPartitionU_eq_cornerSum, cornerSum_succ_formula, sum_fin3_bool]
  simp only [Fin.prod_univ_three, subCornerSpin, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    cornerSum_ttt, cornerSum_ttf, cornerSum_tft, cornerSum_tff, cornerSum_ftt, cornerSum_ftf,
    cornerSum_fft]
  ring

/-- Equation (2.3): recurrence relation
$V_{n+1}(y) = U_n(y)^2 V_n(y) + 4 U_n(y) V_n(y)^2 + 3 V_n(y)^3$. -/
theorem partialPartitionV_succ (n : ℕ) (y : ℂ) :
    partialPartitionV (n + 1) y =
      partialPartitionU n y ^ 2 * partialPartitionV n y +
        4 * partialPartitionU n y * partialPartitionV n y ^ 2 +
        3 * partialPartitionV n y ^ 3 := by
  rw [partialPartitionV_eq_cornerSum, cornerSum_succ_formula, sum_fin3_bool]
  simp only [Fin.prod_univ_three, subCornerSpin, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    cornerSum_ttt, cornerSum_ttf, cornerSum_tft, cornerSum_tff, cornerSum_ftt, cornerSum_ftf,
    cornerSum_fff]
  ring

/-- Equation (2.1): stage-$1$ partial partition function $U_1(y) = y^9 + 3y + 4y^{-3}$
for $y \ne 0$. -/
theorem partialPartitionU_one {y : ℂ} (hy : y ≠ 0) :
    partialPartitionU 1 y = y ^ (9 : ℤ) + 3 * y + 4 * y ^ (-3 : ℤ) := by
  rw [partialPartitionU_succ, partialPartitionU_zero, partialPartitionV_zero]
  have h9 : (y ^ (3 : ℤ)) ^ 3 = y ^ (9 : ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
  have h1 : y ^ (3 : ℤ) * (y ^ (-1 : ℤ)) ^ 2 = y := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hy]; norm_num
  have hm3 : (y ^ (-1 : ℤ)) ^ 3 = y ^ (-3 : ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [h9, mul_assoc 3, h1, hm3]

/-- Equation (2.1): stage-$1$ partial partition function $V_1(y) = y^5 + 4y + 3y^{-3}$
for $y \ne 0$. -/
theorem partialPartitionV_one {y : ℂ} (hy : y ≠ 0) :
    partialPartitionV 1 y = y ^ (5 : ℤ) + 4 * y + 3 * y ^ (-3 : ℤ) := by
  rw [partialPartitionV_succ, partialPartitionU_zero, partialPartitionV_zero]
  have h5 : (y ^ (3 : ℤ)) ^ 2 * y ^ (-1 : ℤ) = y ^ (5 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hy]; norm_num
  have h1 : y ^ (3 : ℤ) * (y ^ (-1 : ℤ)) ^ 2 = y := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hy]; norm_num
  have hm3 : (y ^ (-1 : ℤ)) ^ 3 = y ^ (-3 : ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [h5, mul_assoc 4, h1, hm3]

/-- Equation (1.3): explicit rational formula $Z_0(y) = \frac{2 y^4 + 6}{y}$ for $y \ne 0$. -/
theorem partitionFun_zero {y : ℂ} (hy : y ≠ 0) :
    partitionFun 0 y = (2 * y ^ 4 + 6) / y := by
  rw [partitionFun_eq_two_mul_add_six_mul, partialPartitionU_zero, partialPartitionV_zero]
  have h3 : y ^ (3 : ℤ) = y ^ 3 := zpow_ofNat y 3
  have hm1 : y ^ (-1 : ℤ) = y⁻¹ := zpow_neg_one y
  rw [h3, hm1]
  field_simp [hy]

/-- Equation (1.3): explicit rational formula
$Z_1(y) = \frac{2 (y^8 + 2 y^4 + 13)(y^4 + 1)}{y^3}$ for $y \ne 0$. -/
theorem partitionFun_one {y : ℂ} (hy : y ≠ 0) :
    partitionFun 1 y = 2 * (y ^ 8 + 2 * y ^ 4 + 13) * (y ^ 4 + 1) / y ^ 3 := by
  rw [partitionFun_eq_two_mul_add_six_mul, partialPartitionU_one hy, partialPartitionV_one hy]
  have h9 : y ^ (9 : ℤ) = y ^ 9 := zpow_ofNat y 9
  have h5 : y ^ (5 : ℤ) = y ^ 5 := zpow_ofNat y 5
  have hm3 : y ^ (-3 : ℤ) = (y ^ 3)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [h9, h5, hm3]
  field_simp [hy]
  ring

/-- Equation (1.3): explicit rational formula
$Z_2(y) = \frac{2 (y^{16} + 26 y^8 + 72 y^4 + 157)(y^8 + 7)(y^4 + 1)^3}{y^9}$ for $y \ne 0$. -/
theorem partitionFun_two {y : ℂ} (hy : y ≠ 0) :
    partitionFun 2 y =
      2 * (y ^ 16 + 26 * y ^ 8 + 72 * y ^ 4 + 157) * (y ^ 8 + 7) * (y ^ 4 + 1) ^ 3 / y ^ 9 := by
  rw [partitionFun_eq_two_mul_add_six_mul, partialPartitionU_succ 1, partialPartitionV_succ 1,
    partialPartitionU_one hy, partialPartitionV_one hy]
  have h9 : y ^ (9 : ℤ) = y ^ 9 := zpow_ofNat y 9
  have h5 : y ^ (5 : ℤ) = y ^ 5 := zpow_ofNat y 5
  have hm3 : y ^ (-3 : ℤ) = (y ^ 3)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [h9, h5, hm3]
  field_simp [hy]
  ring

end SymmetriesAndRecurrence

end Papers.arxiv_2312_05414
