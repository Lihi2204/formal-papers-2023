module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Obid Sh.
   Karshiboev, "The phase transition for the three-state SOS model with one-level competing
   interactions on the binary tree", arXiv:2307.02235 (v1), https://arxiv.org/abs/2307.02235.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02235.SOSSpecification

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Tree Subtree Decomposition and Exact Boltzmann Bridge

This module formalizes the binary-tree subtree decomposition and the exact identity linking the
finite-volume conditional Hamiltonian `\eqref{eq2}` on `ball 2 n` to the recursive subtree
Boltzmann weights used in Section 3 (`\label{recur}`, eqs. `\eqref{eq4}`–`\eqref{eq5}`) of
Muzaffar M. Rahmatullaev and Obid Sh. Karshiboev, *The phase transition for the three-state SOS
model with one-level competing interactions on the binary tree* (`arXiv:2307.02235v1`):

1. **Right-append binary-tree subtree decomposition**: decomposes `ball 2 (n + 1)` into the root
   `[]` and the two immediate branch subtrees `{x ++ [0] | x ∈ ball 2 n}` and
   `{x ++ [1] | x ∈ ball 2 n}`, giving `leftSubtreeCfg`, `rightSubtreeCfg`, `assembleBallCfg`,
   and `ballCfgSuccEquiv`.
2. **Exact Hamiltonian-Boltzmann bridge**: defines `subtreeWeight` and `subtreeBoltzmann`, proves
   `subtreeWeight_eq_subtreeBoltzmann` identifying `subtreeWeight` with
   `exp (-(β * internalHamiltonian 2 J J₁ (ball 2 n) σ)) * ∏ w : sphere 2 n, h (σ w)`, and
   deduces `exp_conditionalHamiltonian_ball_const_eq_subtreeWeight` for homogeneous exterior
   boundary conditions `σ̄ ≡ c`.

## Main declarations

- `append_singleton_mem_ball_succ`, `append_singleton_mem_sphere_succ`,
  `isNearestNeighbor_append_singleton_iff`, `isNearestNeighbor_root_append_iff`,
  `isOneLevelSecondNeighbor_append_singleton_iff`.
- `leftSubtreeCfg`, `rightSubtreeCfg`, `rootSpin`, `assembleBallCfg`, `ballCfgSuccEquiv`.
- `subtreeWeight`, `subtreeBoltzmann`, `subtreeWeight_eq_subtreeBoltzmann`,
  `exp_conditionalHamiltonian_ball_const_eq_subtreeWeight`.

## Source correspondence

- Section 3 (`\label{recur}`, eqs. `\eqref{eq2}`–`\eqref{eq5}`): `leftSubtreeCfg`,
  `rightSubtreeCfg`, `ballCfgSuccEquiv`, `subtreeWeight`, `subtreeWeight_eq_subtreeBoltzmann`,
  `exp_conditionalHamiltonian_ball_const_eq_subtreeWeight`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_02235

open Finset

section SubtreeDecomposition

public section

/-- Membership of `x ++ [a]` in `ball k (n + 1)`. -/
theorem append_singleton_mem_ball_succ {k n : ℕ} {x : SemiInfiniteCayleyVertex k}
    (hx : x ∈ ball k n) (a : Fin k) : x ++ [a] ∈ ball k (n + 1) := by
  rw [mem_ball_iff] at hx ⊢
  rw [vertexDepth_append_singleton]
  exact Nat.add_le_add_right hx 1

/-- Membership of `x ++ [a]` in `sphere k (n + 1)`. -/
theorem append_singleton_mem_sphere_succ {k n : ℕ} {x : SemiInfiniteCayleyVertex k}
    (hx : x ∈ sphere k n) (a : Fin k) : x ++ [a] ∈ sphere k (n + 1) := by
  rw [mem_sphere_iff] at hx ⊢
  rw [vertexDepth_append_singleton, hx]

/-- Nearest-neighbor characterization under right-appending child branch tags `a, b : Fin k`. -/
theorem isNearestNeighbor_append_singleton_iff {k : ℕ} (x y : SemiInfiniteCayleyVertex k)
    (a b : Fin k) :
    IsNearestNeighbor k (x ++ [a]) (y ++ [b]) ↔ a = b ∧ IsNearestNeighbor k x y := by
  simp only [isNearestNeighbor_iff]
  constructor
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · rw [← List.cons_append] at hc
      obtain ⟨rfl, h1⟩ := List.append_inj' hc rfl
      obtain rfl := (List.singleton_inj.mp h1).symm
      exact ⟨rfl, Or.inl ⟨c, rfl⟩⟩
    · rw [← List.cons_append] at hc
      obtain ⟨rfl, h1⟩ := List.append_inj' hc rfl
      obtain rfl := List.singleton_inj.mp h1
      exact ⟨rfl, Or.inr ⟨c, rfl⟩⟩
  · rintro ⟨rfl, ⟨c, rfl⟩ | ⟨c, rfl⟩⟩
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr ⟨c, rfl⟩

/-- Nearest-neighbor characterization from the root to a right-appended vertex `y ++ [b]`. -/
theorem isNearestNeighbor_root_append_iff {k : ℕ} (y : SemiInfiniteCayleyVertex k) (b : Fin k) :
    IsNearestNeighbor k (cayleyRoot k) (y ++ [b]) ↔ y = [] := by
  simp only [cayleyRoot_def, isNearestNeighbor_iff]
  constructor
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · have hlen := congrArg List.length hc
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      cases y with
      | nil => rfl
      | cons d ys => simp at hlen
    · cases hc
  · rintro rfl
    exact Or.inl ⟨b, rfl⟩

/-- One-level second-neighbor characterization under right-appending branch tags `a, b : Fin k`. -/
theorem isOneLevelSecondNeighbor_append_singleton_iff {k : ℕ}
    (x y : SemiInfiniteCayleyVertex k) (a b : Fin k) :
    IsOneLevelSecondNeighbor k (x ++ [a]) (y ++ [b]) ↔
      (a = b ∧ IsOneLevelSecondNeighbor k x y) ∨ (a ≠ b ∧ x = [] ∧ y = []) := by
  simp only [isOneLevelSecondNeighbor_iff_siblings]
  constructor
  · rintro ⟨z, c, d, hcd, hx, hy⟩
    by_cases hz : z = []
    · subst hz
      have hxa : x ++ [a] = [] ++ [c] := hx
      have hyb : y ++ [b] = [] ++ [d] := hy
      obtain ⟨rfl, ha⟩ := List.append_inj' hxa rfl
      obtain ⟨rfl, hb⟩ := List.append_inj' hyb rfl
      obtain rfl := List.singleton_inj.mp ha
      obtain rfl := List.singleton_inj.mp hb
      exact Or.inr ⟨hcd, rfl, rfl⟩
    · have hz' := List.dropLast_append_getLast hz
      have hx' : x ++ [a] = (c :: z.dropLast) ++ [z.getLast hz] := by
        rw [List.cons_append, hz', hx]
      have hy' : y ++ [b] = (d :: z.dropLast) ++ [z.getLast hz] := by
        rw [List.cons_append, hz', hy]
      obtain ⟨rfl, ha⟩ := List.append_inj' hx' rfl
      obtain ⟨rfl, hb⟩ := List.append_inj' hy' rfl
      obtain rfl := List.singleton_inj.mp ha
      obtain hba := List.singleton_inj.mp hb
      exact Or.inl ⟨hba.symm, z.dropLast, c, d, hcd, rfl, rfl⟩
  · rintro (⟨rfl, z, c, d, hcd, rfl, rfl⟩ | ⟨hab, rfl, rfl⟩)
    · exact ⟨z ++ [a], c, d, hcd, rfl, rfl⟩
    · exact ⟨[], a, b, hab, rfl, rfl⟩

/-- Left subtree restriction `x ↦ x ++ [0]` of a depth-`(n + 1)` binary-tree configuration. -/
@[expose] def leftSubtreeCfg {n : ℕ} (σ : ball 2 (n + 1) → SOSState) (x : ball 2 n) : SOSState :=
  σ ⟨x.1 ++ [(0 : Fin 2)], append_singleton_mem_ball_succ x.2 0⟩

/-- Right subtree restriction `x ↦ x ++ [1]` of a depth-`(n + 1)` binary-tree configuration. -/
@[expose] def rightSubtreeCfg {n : ℕ} (σ : ball 2 (n + 1) → SOSState) (x : ball 2 n) : SOSState :=
  σ ⟨x.1 ++ [(1 : Fin 2)], append_singleton_mem_ball_succ x.2 1⟩

/-- Root spin `σ(x⁰)` of a binary-tree ball configuration. -/
@[expose] def rootSpin {n : ℕ} (σ : ball 2 n → SOSState) : SOSState :=
  σ ⟨cayleyRoot 2, root_mem_ball 2 n⟩

/-- Assemble a depth-`(n + 1)` binary-tree configuration from its root spin `i` and its left and
right depth-`n` subtree configurations `σL, σR`. -/
@[expose] def assembleBallCfg {n : ℕ} (i : SOSState) (σL σR : ball 2 n → SOSState) :
    ball 2 (n + 1) → SOSState :=
  fun ⟨x, hx⟩ ↦
    if hx0 : x = [] then i
    else
      have hxs : x.dropLast ∈ ball 2 n := by
        rw [mem_ball_iff] at hx ⊢
        have hlen : x.dropLast.length = x.length - 1 := List.length_dropLast
        have hpos : 0 < x.length := List.length_pos_of_ne_nil hx0
        rw [vertexDepth_def] at hx ⊢
        omega
      if x.getLast hx0 = 0 then σL ⟨x.dropLast, hxs⟩ else σR ⟨x.dropLast, hxs⟩

@[simp]
theorem rootSpin_assembleBallCfg {n : ℕ} (i : SOSState) (σL σR : ball 2 n → SOSState) :
    rootSpin (assembleBallCfg i σL σR) = i :=
  rfl

@[simp]
theorem leftSubtreeCfg_assembleBallCfg {n : ℕ} (i : SOSState) (σL σR : ball 2 n → SOSState) :
    leftSubtreeCfg (assembleBallCfg i σL σR) = σL := by
  funext ⟨x, hx⟩
  simp [leftSubtreeCfg, assembleBallCfg]

@[simp]
theorem rightSubtreeCfg_assembleBallCfg {n : ℕ} (i : SOSState) (σL σR : ball 2 n → SOSState) :
    rightSubtreeCfg (assembleBallCfg i σL σR) = σR := by
  funext ⟨x, hx⟩
  simp [rightSubtreeCfg, assembleBallCfg]

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Equivalence decomposing configurations on `V_{n+1}` into `(σ(x⁰), σ_left, σ_right)`. -/
def ballCfgSuccEquiv (n : ℕ) :
    (ball 2 (n + 1) → SOSState) ≃ SOSState × (ball 2 n → SOSState) × (ball 2 n → SOSState) where
  toFun σ := (rootSpin σ, leftSubtreeCfg σ, rightSubtreeCfg σ)
  invFun p := assembleBallCfg p.1 p.2.1 p.2.2
  left_inv σ := by
    funext ⟨x, hx⟩
    by_cases hx0 : x = []
    · subst hx0
      rfl
    · simp only [assembleBallCfg, hx0, ↓reduceDIte]
      rcases fin2_eq_zero_or_one (x.getLast hx0) with h0 | h1
      · simp only [h0, ↓reduceIte, leftSubtreeCfg]
        have hEq : x.dropLast ++ [(0 : Fin 2)] = x := by
          simpa [h0] using List.dropLast_append_getLast hx0
        exact congrArg σ (Subtype.ext hEq)
      · simp only [h1, Fin.isValue, Fin.reduceEq, ↓reduceIte, rightSubtreeCfg]
        have hEq : x.dropLast ++ [(1 : Fin 2)] = x := by
          simpa [h1] using List.dropLast_append_getLast hx0
        exact congrArg σ (Subtype.ext hEq)
  right_inv p := by
    rcases p with ⟨i, σL, σR⟩
    ext1
    · rfl
    · ext1 <;> simp

@[simp]
theorem ballCfgSuccEquiv_apply (n : ℕ) (σ : ball 2 (n + 1) → SOSState) :
    ballCfgSuccEquiv n σ = (rootSpin σ, leftSubtreeCfg σ, rightSubtreeCfg σ) := by
  rw [ballCfgSuccEquiv]
  rfl

@[simp]
theorem ballCfgSuccEquiv_symm_apply (n : ℕ)
    (p : SOSState × (ball 2 n → SOSState) × (ball 2 n → SOSState)) :
    (ballCfgSuccEquiv n).symm p = assembleBallCfg p.1 p.2.1 p.2.2 := by
  rw [ballCfgSuccEquiv]
  rfl

end

end SubtreeDecomposition

section BoltzmannBridge

public section

/-- Unnormalized Boltzmann weight on the binary-tree ball `V_n` with boundary weights `h` on
`W_n` (for homogeneous boundary condition `σ̄ ≡ c`, `h(j) = exp(2 β J |j - c|)`). -/
noncomputable def subtreeWeight (β J J₁ : ℝ) (h : SOSState → ℝ) :
    (n : ℕ) → (ball 2 n → SOSState) → ℝ
  | 0, σ => h (rootSpin σ)
  | n + 1, σ =>
    let i := rootSpin σ
    let j := rootSpin (leftSubtreeCfg σ)
    let m := rootSpin (rightSubtreeCfg σ)
    Real.exp (β * J * spinDiff i j + β * J * spinDiff i m + β * J₁ * spinDiff j m) *
      subtreeWeight β J J₁ h n (leftSubtreeCfg σ) *
      subtreeWeight β J J₁ h n (rightSubtreeCfg σ)

@[simp]
theorem subtreeWeight_zero (β J J₁ : ℝ) (h : SOSState → ℝ) (σ : ball 2 0 → SOSState) :
    subtreeWeight β J J₁ h 0 σ = h (rootSpin σ) := by
  rw [subtreeWeight]

theorem subtreeWeight_assemble (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ) (i : SOSState)
    (σL σR : ball 2 n → SOSState) :
    subtreeWeight β J J₁ h (n + 1) (assembleBallCfg i σL σR) =
      Real.exp (β * J * spinDiff i (rootSpin σL) + β * J * spinDiff i (rootSpin σR) +
        β * J₁ * spinDiff (rootSpin σL) (rootSpin σR)) *
        subtreeWeight β J J₁ h n σL * subtreeWeight β J J₁ h n σR := by
  rw [subtreeWeight]
  simp only [rootSpin_assembleBallCfg, leftSubtreeCfg_assembleBallCfg,
    rightSubtreeCfg_assembleBallCfg]

/-- Direct Boltzmann expression on `ball 2 n`: `exp(-(β * internalHamiltonian))` times the
product of leaf weights `h(σ(w))` over `w ∈ sphere 2 n`. -/
noncomputable def subtreeBoltzmann (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ)
    (σ : ball 2 n → SOSState) : ℝ :=
  Real.exp (-(β * internalHamiltonian 2 J J₁ (ball 2 n) σ)) *
    ∏ w : sphere 2 n, h (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩)

theorem subtreeBoltzmann_def (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ)
    (σ : ball 2 n → SOSState) :
    subtreeBoltzmann β J J₁ h n σ =
      Real.exp (-(β * internalHamiltonian 2 J J₁ (ball 2 n) σ)) *
        ∏ w : sphere 2 n, h (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩) := by
  rw [subtreeBoltzmann]

private lemma append_singleton_inj {k : ℕ} (a : Fin k) :
    Function.Injective (fun x : SemiInfiniteCayleyVertex k ↦ x ++ [a]) :=
  fun _ _ h ↦ (List.append_inj' h rfl).1

private lemma disjoint_image_append_zero_one (s t : Finset BinaryTreeVertex) :
    Disjoint (s.image (· ++ [(0 : Fin 2)])) (t.image (· ++ [(1 : Fin 2)])) := by
  rw [Finset.disjoint_left]
  intro z hz0 hz1
  simp only [mem_image] at hz0 hz1
  rcases hz0 with ⟨x, _, rfl⟩
  rcases hz1 with ⟨y, _, hxy⟩
  have h1 := List.singleton_inj.mp (List.append_inj' hxy rfl).2
  exact absurd h1 (by decide)

private lemma ball_succ_eq_insert_union (n : ℕ) :
    ball 2 (n + 1) =
      insert (cayleyRoot 2)
        ((ball 2 n).image (· ++ [(0 : Fin 2)]) ∪ (ball 2 n).image (· ++ [(1 : Fin 2)])) := by
  ext z
  simp only [mem_insert, mem_union, mem_image, mem_ball_iff]
  constructor
  · intro hz
    by_cases hz0 : z = []
    · exact Or.inl (by simpa [cayleyRoot_def] using hz0)
    · refine Or.inr ?_
      have hdrop : vertexDepth z.dropLast ≤ n := by
        have hlen : z.dropLast.length = z.length - 1 := List.length_dropLast
        have hpos : 0 < z.length := List.length_pos_of_ne_nil hz0
        rw [vertexDepth_def] at hz ⊢
        omega
      rcases fin2_eq_zero_or_one (z.getLast hz0) with h0 | h1
      · exact Or.inl ⟨z.dropLast, hdrop, by simpa [h0] using List.dropLast_append_getLast hz0⟩
      · exact Or.inr ⟨z.dropLast, hdrop, by simpa [h1] using List.dropLast_append_getLast hz0⟩
  · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [cayleyRoot_def, vertexDepth_def]
    · rw [vertexDepth_append_singleton]; exact Nat.add_le_add_right hx 1
    · rw [vertexDepth_append_singleton]; exact Nat.add_le_add_right hx 1

private lemma root_notMem_union_append (s t : Finset BinaryTreeVertex) :
    cayleyRoot 2 ∉ (s.image (· ++ [(0 : Fin 2)]) ∪ t.image (· ++ [(1 : Fin 2)])) := by
  simp [cayleyRoot_def]

private lemma sphere_succ_eq_union (n : ℕ) :
    sphere 2 (n + 1) =
      (sphere 2 n).image (· ++ [(0 : Fin 2)]) ∪ (sphere 2 n).image (· ++ [(1 : Fin 2)]) := by
  ext z
  simp only [mem_union, mem_image, mem_sphere_iff]
  constructor
  · intro hz
    have hz0 : z ≠ [] := by
      intro hnil
      subst hnil
      simp [vertexDepth_def] at hz
    have hdrop : vertexDepth z.dropLast = n := by
      have hlen : z.dropLast.length = z.length - 1 := List.length_dropLast
      have hpos : 0 < z.length := List.length_pos_of_ne_nil hz0
      rw [vertexDepth_def] at hz ⊢
      omega
    rcases fin2_eq_zero_or_one (z.getLast hz0) with h0 | h1
    · exact Or.inl ⟨z.dropLast, hdrop, by simpa [h0] using List.dropLast_append_getLast hz0⟩
    · exact Or.inr ⟨z.dropLast, hdrop, by simpa [h1] using List.dropLast_append_getLast hz0⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [vertexDepth_append_singleton, hx]
    · simp [vertexDepth_append_singleton, hx]

private lemma sum_insert_union {α : Type*} [DecidableEq α] (a : α) (s t : Finset α)
    (ha : a ∉ s ∪ t) (hd : Disjoint s t) (f : α → ℝ) :
    ∑ x ∈ insert a (s ∪ t), f x = f a + (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [Finset.sum_insert ha, Finset.sum_union hd, add_assoc]

private lemma sum_ball_succ_prod {n : ℕ} (G : BinaryTreeVertex → BinaryTreeVertex → ℝ) :
    (∑ p ∈ ball 2 (n + 1) ×ˢ ball 2 (n + 1), G p.1 p.2) =
      G (cayleyRoot 2) (cayleyRoot 2) +
        (∑ y ∈ ball 2 n, G (cayleyRoot 2) (y ++ [(0 : Fin 2)])) +
        (∑ y ∈ ball 2 n, G (cayleyRoot 2) (y ++ [(1 : Fin 2)])) +
        ((∑ x ∈ ball 2 n, G (x ++ [(0 : Fin 2)]) (cayleyRoot 2)) +
          (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G (x ++ [(0 : Fin 2)]) (y ++ [(0 : Fin 2)])) +
          (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G (x ++ [(0 : Fin 2)]) (y ++ [(1 : Fin 2)]))) +
        ((∑ x ∈ ball 2 n, G (x ++ [(1 : Fin 2)]) (cayleyRoot 2)) +
          (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G (x ++ [(1 : Fin 2)]) (y ++ [(0 : Fin 2)])) +
          (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G (x ++ [(1 : Fin 2)]) (y ++ [(1 : Fin 2)]))) := by
  rw [Finset.sum_product, ball_succ_eq_insert_union]
  have ha := root_notMem_union_append (ball 2 n) (ball 2 n)
  have hd := disjoint_image_append_zero_one (ball 2 n) (ball 2 n)
  have hinner :
      ∀ u : BinaryTreeVertex,
        ∑ v ∈ insert (cayleyRoot 2)
            ((ball 2 n).image (· ++ [(0 : Fin 2)]) ∪ (ball 2 n).image (· ++ [(1 : Fin 2)])),
            G u v =
          G u (cayleyRoot 2) + (∑ y ∈ ball 2 n, G u (y ++ [(0 : Fin 2)])) +
            (∑ y ∈ ball 2 n, G u (y ++ [(1 : Fin 2)])) := fun u ↦ by
    rw [sum_insert_union _ _ _ ha hd,
      Finset.sum_image (fun x _ y _ h ↦ append_singleton_inj 0 h),
      Finset.sum_image (fun x _ y _ h ↦ append_singleton_inj 1 h)]
  simp_rw [hinner]
  rw [sum_insert_union _ _ _ ha hd,
    Finset.sum_image (fun x _ y _ h ↦ append_singleton_inj 0 h),
    Finset.sum_image (fun x _ y _ h ↦ append_singleton_inj 1 h)]
  simp_rw [Finset.sum_add_distrib]

private lemma internalHamiltonian_ball_succ {n : ℕ} (J J₁ : ℝ)
    (σ : ball 2 (n + 1) → SOSState) :
    internalHamiltonian 2 J J₁ (ball 2 (n + 1)) σ =
      internalHamiltonian 2 J J₁ (ball 2 n) (leftSubtreeCfg σ) +
        internalHamiltonian 2 J J₁ (ball 2 n) (rightSubtreeCfg σ) -
        (J * spinDiff (rootSpin σ) (rootSpin (leftSubtreeCfg σ)) +
          J * spinDiff (rootSpin σ) (rootSpin (rightSubtreeCfg σ)) +
          J₁ * spinDiff (rootSpin (leftSubtreeCfg σ)) (rootSpin (rightSubtreeCfg σ))) := by
  let ext : BinaryTreeVertex → SOSState :=
    fun x ↦ if hx : x ∈ ball 2 (n + 1) then σ ⟨x, hx⟩ else 0
  have hext_root : ext (cayleyRoot 2) = rootSpin σ := by
    simp [ext, rootSpin, root_mem_ball]
  have hext_L : ∀ (x : BinaryTreeVertex) (hx : x ∈ ball 2 n),
      ext (x ++ [(0 : Fin 2)]) = leftSubtreeCfg σ ⟨x, hx⟩ := by
    intro x hx
    have hx1 := append_singleton_mem_ball_succ hx 0
    simp [ext, leftSubtreeCfg, hx1]
  have hext_R : ∀ (x : BinaryTreeVertex) (hx : x ∈ ball 2 n),
      ext (x ++ [(1 : Fin 2)]) = rightSubtreeCfg σ ⟨x, hx⟩ := by
    intro x hx
    have hx1 := append_singleton_mem_ball_succ hx 1
    simp [ext, rightSubtreeCfg, hx1]
  let G1 : BinaryTreeVertex → BinaryTreeVertex → ℝ :=
    fun u v ↦ if IsNearestNeighbor 2 u v then spinDiff (ext u) (ext v) else 0
  let G2 : BinaryTreeVertex → BinaryTreeVertex → ℝ :=
    fun u v ↦ if IsOneLevelSecondNeighbor 2 u v then spinDiff (ext u) (ext v) else 0
  have hNN :
      (∑ p ∈ ball 2 (n + 1) ×ˢ ball 2 (n + 1) with IsNearestNeighbor 2 p.1 p.2,
          spinDiff (ext p.1) (ext p.2)) =
        2 * spinDiff (rootSpin σ) (rootSpin (leftSubtreeCfg σ)) +
          2 * spinDiff (rootSpin σ) (rootSpin (rightSubtreeCfg σ)) +
          (∑ p ∈ ball 2 n ×ˢ ball 2 n with IsNearestNeighbor 2 p.1 p.2,
            spinDiff (if hx : p.1 ∈ ball 2 n then leftSubtreeCfg σ ⟨p.1, hx⟩ else 0)
              (if hy : p.2 ∈ ball 2 n then leftSubtreeCfg σ ⟨p.2, hy⟩ else 0)) +
          (∑ p ∈ ball 2 n ×ˢ ball 2 n with IsNearestNeighbor 2 p.1 p.2,
            spinDiff (if hx : p.1 ∈ ball 2 n then rightSubtreeCfg σ ⟨p.1, hx⟩ else 0)
              (if hy : p.2 ∈ ball 2 n then rightSubtreeCfg σ ⟨p.2, hy⟩ else 0)) := by
    rw [Finset.sum_filter]
    change (∑ p ∈ ball 2 (n + 1) ×ˢ ball 2 (n + 1), G1 p.1 p.2) = _
    rw [sum_ball_succ_prod G1]
    have h00 : G1 (cayleyRoot 2) (cayleyRoot 2) = 0 := by
      simp [G1, isNearestNeighbor_irrefl]
    have h0L : (∑ y ∈ ball 2 n, G1 (cayleyRoot 2) (y ++ [(0 : Fin 2)])) =
        spinDiff (rootSpin σ) (rootSpin (leftSubtreeCfg σ)) := by
      have hterm :
          ∀ y ∈ ball 2 n,
            G1 (cayleyRoot 2) (y ++ [(0 : Fin 2)]) =
              if y = cayleyRoot 2 then spinDiff (rootSpin σ) (rootSpin (leftSubtreeCfg σ))
              else 0 := by
        intro y hy
        by_cases hy0 : y = cayleyRoot 2
        · subst hy0
          have hnn : IsNearestNeighbor 2 (cayleyRoot 2) (cayleyRoot 2 ++ [(0 : Fin 2)]) :=
            (isNearestNeighbor_root_append_iff [] 0).mpr rfl
          simp only [G1, hnn, ↓reduceIte]
          rw [hext_root, hext_L (cayleyRoot 2) hy]
          rfl
        · have hy0' : y ≠ [] := by simpa [cayleyRoot_def] using hy0
          simp [G1, isNearestNeighbor_root_append_iff, hy0, hy0']
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [root_mem_ball]
    have h0R : (∑ y ∈ ball 2 n, G1 (cayleyRoot 2) (y ++ [(1 : Fin 2)])) =
        spinDiff (rootSpin σ) (rootSpin (rightSubtreeCfg σ)) := by
      have hterm :
          ∀ y ∈ ball 2 n,
            G1 (cayleyRoot 2) (y ++ [(1 : Fin 2)]) =
              if y = cayleyRoot 2 then spinDiff (rootSpin σ) (rootSpin (rightSubtreeCfg σ))
              else 0 := by
        intro y hy
        by_cases hy0 : y = cayleyRoot 2
        · subst hy0
          have hnn : IsNearestNeighbor 2 (cayleyRoot 2) (cayleyRoot 2 ++ [(1 : Fin 2)]) :=
            (isNearestNeighbor_root_append_iff [] 1).mpr rfl
          simp only [G1, hnn, ↓reduceIte]
          rw [hext_root, hext_R (cayleyRoot 2) hy]
          rfl
        · have hy0' : y ≠ [] := by simpa [cayleyRoot_def] using hy0
          simp [G1, isNearestNeighbor_root_append_iff, hy0, hy0']
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [root_mem_ball]
    have hL0 : (∑ x ∈ ball 2 n, G1 (x ++ [(0 : Fin 2)]) (cayleyRoot 2)) =
        spinDiff (rootSpin σ) (rootSpin (leftSubtreeCfg σ)) := by
      have hsymm : ∀ x ∈ ball 2 n,
          G1 (x ++ [(0 : Fin 2)]) (cayleyRoot 2) = G1 (cayleyRoot 2) (x ++ [(0 : Fin 2)]) := by
        intro x _
        simp only [G1, isNearestNeighbor_comm, spinDiff_comm]
      rw [Finset.sum_congr rfl hsymm, h0L]
    have hR0 : (∑ x ∈ ball 2 n, G1 (x ++ [(1 : Fin 2)]) (cayleyRoot 2)) =
        spinDiff (rootSpin σ) (rootSpin (rightSubtreeCfg σ)) := by
      have hsymm : ∀ x ∈ ball 2 n,
          G1 (x ++ [(1 : Fin 2)]) (cayleyRoot 2) = G1 (cayleyRoot 2) (x ++ [(1 : Fin 2)]) := by
        intro x _
        simp only [G1, isNearestNeighbor_comm, spinDiff_comm]
      rw [Finset.sum_congr rfl hsymm, h0R]
    have hLR : (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G1 (x ++ [(0 : Fin 2)]) (y ++ [(1 : Fin 2)])) =
        0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      simp [G1, isNearestNeighbor_append_singleton_iff]
    have hRL : (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G1 (x ++ [(1 : Fin 2)]) (y ++ [(0 : Fin 2)])) =
        0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      simp [G1, isNearestNeighbor_append_singleton_iff]
    have hLL :
        (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G1 (x ++ [(0 : Fin 2)]) (y ++ [(0 : Fin 2)])) =
          ∑ p ∈ ball 2 n ×ˢ ball 2 n with IsNearestNeighbor 2 p.1 p.2,
            spinDiff (if hx : p.1 ∈ ball 2 n then leftSubtreeCfg σ ⟨p.1, hx⟩ else 0)
              (if hy : p.2 ∈ ball 2 n then leftSubtreeCfg σ ⟨p.2, hy⟩ else 0) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [G1, isNearestNeighbor_append_singleton_iff, true_and]
      rw [hext_L x hx, hext_L y hy]
      simp only [hx, hy, ↓reduceDIte]
    have hRR :
        (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G1 (x ++ [(1 : Fin 2)]) (y ++ [(1 : Fin 2)])) =
          ∑ p ∈ ball 2 n ×ˢ ball 2 n with IsNearestNeighbor 2 p.1 p.2,
            spinDiff (if hx : p.1 ∈ ball 2 n then rightSubtreeCfg σ ⟨p.1, hx⟩ else 0)
              (if hy : p.2 ∈ ball 2 n then rightSubtreeCfg σ ⟨p.2, hy⟩ else 0) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [G1, isNearestNeighbor_append_singleton_iff, true_and]
      rw [hext_R x hx, hext_R y hy]
      simp only [hx, hy, ↓reduceDIte]
    rw [h00, h0L, h0R, hL0, hR0, hLR, hRL, hLL, hRR]
    ring
  have h1L :
      (∑ p ∈ ball 2 (n + 1) ×ˢ ball 2 (n + 1) with IsOneLevelSecondNeighbor 2 p.1 p.2,
          spinDiff (ext p.1) (ext p.2)) =
        2 * spinDiff (rootSpin (leftSubtreeCfg σ)) (rootSpin (rightSubtreeCfg σ)) +
          (∑ p ∈ ball 2 n ×ˢ ball 2 n with IsOneLevelSecondNeighbor 2 p.1 p.2,
            spinDiff (if hx : p.1 ∈ ball 2 n then leftSubtreeCfg σ ⟨p.1, hx⟩ else 0)
              (if hy : p.2 ∈ ball 2 n then leftSubtreeCfg σ ⟨p.2, hy⟩ else 0)) +
          (∑ p ∈ ball 2 n ×ˢ ball 2 n with IsOneLevelSecondNeighbor 2 p.1 p.2,
            spinDiff (if hx : p.1 ∈ ball 2 n then rightSubtreeCfg σ ⟨p.1, hx⟩ else 0)
              (if hy : p.2 ∈ ball 2 n then rightSubtreeCfg σ ⟨p.2, hy⟩ else 0)) := by
    rw [Finset.sum_filter]
    change (∑ p ∈ ball 2 (n + 1) ×ˢ ball 2 (n + 1), G2 p.1 p.2) = _
    rw [sum_ball_succ_prod G2]
    have hnot_root : ∀ z, ¬ IsOneLevelSecondNeighbor 2 (cayleyRoot 2) z := by
      intro z hz
      obtain ⟨w, a, b, _, hnil, _⟩ := isOneLevelSecondNeighbor_iff_siblings.mp hz
      simp [cayleyRoot_def] at hnil
    have hnot_root_right : ∀ z, ¬ IsOneLevelSecondNeighbor 2 z (cayleyRoot 2) :=
      fun z hz ↦ hnot_root z (isOneLevelSecondNeighbor_comm.mp hz)
    have h00 : G2 (cayleyRoot 2) (cayleyRoot 2) = 0 := by simp [G2, hnot_root]
    have h0L : (∑ y ∈ ball 2 n, G2 (cayleyRoot 2) (y ++ [(0 : Fin 2)])) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [G2, hnot_root]
    have h0R : (∑ y ∈ ball 2 n, G2 (cayleyRoot 2) (y ++ [(1 : Fin 2)])) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [G2, hnot_root]
    have hL0 : (∑ x ∈ ball 2 n, G2 (x ++ [(0 : Fin 2)]) (cayleyRoot 2)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_; simp [G2, hnot_root_right]
    have hR0 : (∑ x ∈ ball 2 n, G2 (x ++ [(1 : Fin 2)]) (cayleyRoot 2)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_; simp [G2, hnot_root_right]
    have hLR : (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G2 (x ++ [(0 : Fin 2)]) (y ++ [(1 : Fin 2)])) =
        spinDiff (rootSpin (leftSubtreeCfg σ)) (rootSpin (rightSubtreeCfg σ)) := by
      have hterm :
          ∀ x ∈ ball 2 n,
            (∑ y ∈ ball 2 n, G2 (x ++ [(0 : Fin 2)]) (y ++ [(1 : Fin 2)])) =
              if x = cayleyRoot 2 then
                spinDiff (rootSpin (leftSubtreeCfg σ)) (rootSpin (rightSubtreeCfg σ))
              else 0 := by
        intro x hx
        have hxy :
            ∀ y ∈ ball 2 n,
              G2 (x ++ [(0 : Fin 2)]) (y ++ [(1 : Fin 2)]) =
                if x = cayleyRoot 2 ∧ y = cayleyRoot 2 then
                  spinDiff (rootSpin (leftSubtreeCfg σ)) (rootSpin (rightSubtreeCfg σ))
                else 0 := by
          intro y hy
          have h1L_iff : IsOneLevelSecondNeighbor 2 (x ++ [(0 : Fin 2)]) (y ++ [(1 : Fin 2)]) ↔
              x = cayleyRoot 2 ∧ y = cayleyRoot 2 := by
            rw [isOneLevelSecondNeighbor_append_singleton_iff]
            simp [cayleyRoot_def]
          by_cases hxy' : x = cayleyRoot 2 ∧ y = cayleyRoot 2
          · rcases hxy' with ⟨rfl, rfl⟩
            have h1L' : IsOneLevelSecondNeighbor 2 (cayleyRoot 2 ++ [(0 : Fin 2)])
                (cayleyRoot 2 ++ [(1 : Fin 2)]) :=
              h1L_iff.mpr ⟨rfl, rfl⟩
            simp only [G2, h1L', ↓reduceIte]
            rw [hext_L (cayleyRoot 2) hx, hext_R (cayleyRoot 2) hy]
            rfl
          · have h1L' : ¬ IsOneLevelSecondNeighbor 2 (x ++ [(0 : Fin 2)]) (y ++ [(1 : Fin 2)]) :=
              fun h ↦ hxy' (h1L_iff.mp h)
            simp [G2, h1L', hxy']
        rw [Finset.sum_congr rfl hxy]
        by_cases hx0 : x = cayleyRoot 2
        · simp only [hx0, true_and, ↓reduceIte, Finset.sum_ite_eq']
          simp [root_mem_ball]
        · simp [hx0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [root_mem_ball]
    have hRL : (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G2 (x ++ [(1 : Fin 2)]) (y ++ [(0 : Fin 2)])) =
        spinDiff (rootSpin (leftSubtreeCfg σ)) (rootSpin (rightSubtreeCfg σ)) := by
      have hsymm :
          ∀ x ∈ ball 2 n, ∀ y ∈ ball 2 n,
            G2 (x ++ [(1 : Fin 2)]) (y ++ [(0 : Fin 2)]) =
              G2 (y ++ [(0 : Fin 2)]) (x ++ [(1 : Fin 2)]) := by
        intro x _ y _
        simp only [G2, isOneLevelSecondNeighbor_comm, spinDiff_comm]
      rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hsymm x hx y hy,
        Finset.sum_comm, hLR]
    have hLL :
        (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G2 (x ++ [(0 : Fin 2)]) (y ++ [(0 : Fin 2)])) =
          ∑ p ∈ ball 2 n ×ˢ ball 2 n with IsOneLevelSecondNeighbor 2 p.1 p.2,
            spinDiff (if hx : p.1 ∈ ball 2 n then leftSubtreeCfg σ ⟨p.1, hx⟩ else 0)
              (if hy : p.2 ∈ ball 2 n then leftSubtreeCfg σ ⟨p.2, hy⟩ else 0) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [G2, isOneLevelSecondNeighbor_append_singleton_iff, true_and, ne_eq,
        not_true_eq_false, false_and, or_false]
      rw [hext_L x hx, hext_L y hy]
      simp only [hx, hy, ↓reduceDIte]
    have hRR :
        (∑ x ∈ ball 2 n, ∑ y ∈ ball 2 n, G2 (x ++ [(1 : Fin 2)]) (y ++ [(1 : Fin 2)])) =
          ∑ p ∈ ball 2 n ×ˢ ball 2 n with IsOneLevelSecondNeighbor 2 p.1 p.2,
            spinDiff (if hx : p.1 ∈ ball 2 n then rightSubtreeCfg σ ⟨p.1, hx⟩ else 0)
              (if hy : p.2 ∈ ball 2 n then rightSubtreeCfg σ ⟨p.2, hy⟩ else 0) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [G2, isOneLevelSecondNeighbor_append_singleton_iff, true_and, ne_eq,
        not_true_eq_false, false_and, or_false]
      rw [hext_R x hx, hext_R y hy]
      simp only [hx, hy, ↓reduceDIte]
    rw [h00, h0L, h0R, hL0, hR0, hLR, hRL, hLL, hRR]
    ring
  rw [internalHamiltonian_def, internalHamiltonian_def, internalHamiltonian_def]
  change -(J / 2) * (∑ p ∈ ball 2 (n + 1) ×ˢ ball 2 (n + 1) with IsNearestNeighbor 2 p.1 p.2,
      spinDiff (ext p.1) (ext p.2)) -
      (J₁ / 2) * (∑ p ∈ ball 2 (n + 1) ×ˢ ball 2 (n + 1) with IsOneLevelSecondNeighbor 2 p.1 p.2,
        spinDiff (ext p.1) (ext p.2)) = _
  rw [hNN, h1L]
  ring

private lemma prod_sphere_eq (n : ℕ) (f : SOSState → ℝ) (σ : ball 2 n → SOSState) :
    (∏ w : sphere 2 n, f (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩)) =
      ∏ w ∈ sphere 2 n, f (if hw : w ∈ ball 2 n then σ ⟨w, hw⟩ else 0) := by
  let F : BinaryTreeVertex → ℝ := fun w ↦ f (if hw : w ∈ ball 2 n then σ ⟨w, hw⟩ else 0)
  calc
    (∏ w : sphere 2 n, f (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩))
      = ∏ w : sphere 2 n, F w.1 := by
        refine Fintype.prod_congr _ _ fun w ↦ ?_
        simp [F, sphere_subset_ball 2 n w.2]
    _ = ∏ w ∈ sphere 2 n, F w := Finset.prod_coe_sort (sphere 2 n) F

/-- Exact equivalence between the recursive `subtreeWeight` and the direct Hamiltonian-Boltzmann
product `subtreeBoltzmann` on `ball 2 n`. -/
theorem subtreeWeight_eq_subtreeBoltzmann (β J J₁ : ℝ) (h : SOSState → ℝ) (n : ℕ)
    (σ : ball 2 n → SOSState) :
    subtreeWeight β J J₁ h n σ = subtreeBoltzmann β J J₁ h n σ := by
  induction n with
  | zero =>
    rw [subtreeWeight_zero, subtreeBoltzmann_def]
    have hint0 : internalHamiltonian 2 J J₁ (ball 2 0) σ = 0 := by
      rw [internalHamiltonian_def]
      have hball0 : ball 2 0 = {cayleyRoot 2} := by rw [ball_zero, sphere_zero]
      have hprod0 : ball 2 0 ×ˢ ball 2 0 = {(cayleyRoot 2, cayleyRoot 2)} := by
        rw [hball0]; ext p; simp
      have hnn : (({(cayleyRoot 2, cayleyRoot 2)} : Finset _).filter
          fun p ↦ IsNearestNeighbor 2 p.1 p.2) = ∅ := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_singleton, Prod.mk.injEq, Finset.notMem_empty, iff_false,
          not_and]
        rintro ⟨rfl, rfl⟩
        exact isNearestNeighbor_irrefl _
      have h1l : (({(cayleyRoot 2, cayleyRoot 2)} : Finset _).filter
          fun p ↦ IsOneLevelSecondNeighbor 2 p.1 p.2) = ∅ := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_singleton, Prod.mk.injEq, Finset.notMem_empty, iff_false,
          not_and]
        rintro ⟨rfl, rfl⟩
        exact isOneLevelSecondNeighbor_irrefl _
      dsimp only
      rw [hprod0, hnn, h1l]
      simp
    have hprod0 :
        (∏ w : sphere 2 0, h (σ ⟨w.1, sphere_subset_ball 2 0 w.2⟩)) = h (rootSpin σ) := by
      rw [prod_sphere_eq 0 h σ, sphere_zero 2, Finset.prod_singleton]
      simp [rootSpin]
    rw [hint0, mul_zero, neg_zero, Real.exp_zero, one_mul, hprod0]
  | succ n ih =>
    rw [subtreeWeight, ih (leftSubtreeCfg σ), ih (rightSubtreeCfg σ),
      subtreeBoltzmann_def, subtreeBoltzmann_def, subtreeBoltzmann_def,
      internalHamiltonian_ball_succ]
    have hprod :
        (∏ w : sphere 2 (n + 1), h (σ ⟨w.1, sphere_subset_ball 2 (n + 1) w.2⟩)) =
          (∏ w : sphere 2 n, h (leftSubtreeCfg σ ⟨w.1, sphere_subset_ball 2 n w.2⟩)) *
            (∏ w : sphere 2 n, h (rightSubtreeCfg σ ⟨w.1, sphere_subset_ball 2 n w.2⟩)) := by
      rw [prod_sphere_eq (n + 1) h σ, prod_sphere_eq n h (leftSubtreeCfg σ),
        prod_sphere_eq n h (rightSubtreeCfg σ), sphere_succ_eq_union,
        Finset.prod_union (disjoint_image_append_zero_one (sphere 2 n) (sphere 2 n)),
        Finset.prod_image (fun x _ y _ hxy ↦ append_singleton_inj 0 hxy),
        Finset.prod_image (fun x _ y _ hxy ↦ append_singleton_inj 1 hxy)]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx' := sphere_subset_ball 2 n hx
        simp [leftSubtreeCfg, hx', append_singleton_mem_ball_succ hx']
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx' := sphere_subset_ball 2 n hx
        simp [rightSubtreeCfg, hx', append_singleton_mem_ball_succ hx']
    rw [hprod]
    have hexp :
        Real.exp (-(β * (internalHamiltonian 2 J J₁ (ball 2 n) (leftSubtreeCfg σ) +
            internalHamiltonian 2 J J₁ (ball 2 n) (rightSubtreeCfg σ) -
            (J * spinDiff (rootSpin σ) (rootSpin (leftSubtreeCfg σ)) +
              J * spinDiff (rootSpin σ) (rootSpin (rightSubtreeCfg σ)) +
              J₁ * spinDiff (rootSpin (leftSubtreeCfg σ)) (rootSpin (rightSubtreeCfg σ)))))) =
          Real.exp (β * J * spinDiff (rootSpin σ) (rootSpin (leftSubtreeCfg σ)) +
              β * J * spinDiff (rootSpin σ) (rootSpin (rightSubtreeCfg σ)) +
              β * J₁ * spinDiff (rootSpin (leftSubtreeCfg σ)) (rootSpin (rightSubtreeCfg σ))) *
            Real.exp (-(β * internalHamiltonian 2 J J₁ (ball 2 n) (leftSubtreeCfg σ))) *
            Real.exp (-(β * internalHamiltonian 2 J J₁ (ball 2 n) (rightSubtreeCfg σ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring

/-- Exact identification of the Boltzmann weight under a homogeneous exterior boundary configuration
`σ̄ ≡ c` with `subtreeWeight` for `h(j) = exp(2 β J |j - c|)`. -/
theorem exp_conditionalHamiltonian_ball_const_eq_subtreeWeight (β J J₁ : ℝ) (c : SOSState)
    (n : ℕ) (σ : ball 2 n → SOSState) :
    Real.exp (-(β * conditionalHamiltonian 2 J J₁ (ball 2 n) σ (fun _ ↦ c))) =
      subtreeWeight β J J₁ (fun j ↦ Real.exp (2 * β * J * spinDiff j c)) n σ := by
  rw [subtreeWeight_eq_subtreeBoltzmann, subtreeBoltzmann_def,
    conditionalHamiltonian_eq_internalHamiltonian_sub]
  have hbdry :
      (∑ x ∈ ball 2 n, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ ball 2 n),
          spinDiff (if hx : x ∈ ball 2 n then σ ⟨x, hx⟩ else 0) c) =
        ∑ w : sphere 2 n, 2 * spinDiff (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩) c := by
    have hsplit :
        (∑ x ∈ ball 2 n, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ ball 2 n),
            spinDiff (if hx : x ∈ ball 2 n then σ ⟨x, hx⟩ else 0) c) =
          ∑ x ∈ ball 2 n,
            if x ∈ sphere 2 n then 2 * spinDiff (if hx : x ∈ ball 2 n then σ ⟨x, hx⟩ else 0) c
            else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hflt :
          (finsetNeighbors x).filter (fun y ↦ y ∉ ball 2 n) =
            if x ∈ sphere 2 n then directSuccessors x else ∅ := by
        ext y
        rw [Finset.mem_filter, mem_finsetNeighbors_notMem_ball_iff hx]
        by_cases hxs : x ∈ sphere 2 n <;> simp [hxs]
      rw [hflt]
      by_cases hxs : x ∈ sphere 2 n
      · simp [hxs, Finset.sum_const, card_directSuccessors, nsmul_eq_mul]
      · simp [hxs]
    rw [hsplit, ← Finset.sum_filter]
    have hflt_ball : (ball 2 n).filter (fun x ↦ x ∈ sphere 2 n) = sphere 2 n := by
      ext x
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hx ↦ sphere_subset_ball 2 n hx
    rw [hflt_ball]
    let F : BinaryTreeVertex → ℝ :=
      fun x ↦ 2 * spinDiff (if hx : x ∈ ball 2 n then σ ⟨x, hx⟩ else 0) c
    calc
      (∑ x ∈ sphere 2 n, F x) = ∑ w : sphere 2 n, F w.1 :=
        (Finset.sum_coe_sort (sphere 2 n) F).symm
      _ = ∑ w : sphere 2 n, 2 * spinDiff (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩) c := by
        refine Fintype.sum_congr _ _ fun w ↦ ?_
        simp [F, sphere_subset_ball 2 n w.2]
  have hm :
      (∑ w : sphere 2 n, 2 * β * J * spinDiff (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩) c) =
        β * (J * ∑ w : sphere 2 n, 2 * spinDiff (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩) c) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  have hexp_eq :
      Real.exp (-(β * (internalHamiltonian 2 J J₁ (ball 2 n) σ -
          J * ∑ w : sphere 2 n, 2 * spinDiff (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩) c))) =
        Real.exp (-(β * internalHamiltonian 2 J J₁ (ball 2 n) σ)) *
          Real.exp (∑ w : sphere 2 n,
            2 * β * J * spinDiff (σ ⟨w.1, sphere_subset_ball 2 n w.2⟩) c) := by
    rw [← Real.exp_add]
    congr 1
    rw [hm]
    ring
  rw [hbdry, hexp_eq, Real.exp_sum]

end

end BoltzmannBridge

end Papers.arxiv_2307_02235
