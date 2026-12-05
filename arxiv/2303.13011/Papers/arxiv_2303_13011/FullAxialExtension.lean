module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_13011/README.md.
-/

public import Papers.arxiv_2303_13011.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Entropy Structures of Full Axial Extension Shifts (`arXiv:2303.13011v1`, Section 3.1)

This module formalizes Section 3.1 (`banaxialextension.tex` lines 402--475) of:
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai,
*"The entropy structures of axial products on $\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1`.

## Main results

* **Theorem 3.1(1)** (`projCard_latticeBox_fullLatticeAxialExtension`,
  `latticeEntropyRatio_fullLatticeAxialExtension`, `theorem_3_1_part1`):
  for $d \ge 2$, $1 \le r \le d$, and any shift spaces
  $X_1, \dots, X_{d-r} \subseteq A^{\mathbb{N}}$,
  $$\left|\mathcal{P}\left(\mathbb{Z}_{n_1 \times \dots \times n_d},
    E^r \otimes_{i=1}^{d-r} X_i\right)\right|
    = \left|\mathcal{P}\left(\mathbb{Z}_{n_{r+1} \times \dots \times n_d},
      \otimes_{i=1}^{d-r} X_i\right)\right|^{n_1 \cdots n_r},$$
  and consequently $h(E^r \otimes_{i=1}^{d-r} X_i) = h(\otimes_{i=1}^{d-r} X_i)$.
* **Theorem 3.1(2)** (`projCard_treeBall_fullTreeAxialExtension`,
  `projCard_treeBall_one_fullTreeAxialExtension`,
  `projCard_treeBall_succ_fullTreeAxialExtension`, `theorem_3_1_part2`):
  for $d \ge 2$, $1 \le r \le d$, and shift spaces $X_1, \dots, X_{d-r} \subseteq A^{\mathbb{N}}$,
  $$\left|\mathcal{P}\left(\Delta_n, E^r \times_{i=1}^{d-r} X_i\right)\right|
    = \left|\mathcal{P}\left(\Delta_n, \times_{i=1}^{d-r} X_i\right)\right|
      \prod_{j=1}^n \left|\mathcal{P}\left(\Delta_{j-1},
        \times_{i=1}^{d-r} X_i\right)\right|^{r d^{n-j}},$$
  and consequently
  $$h(E^r \times_{i=1}^{d-r} X_i)
    = r(d-1) \sum_{j=1}^\infty
      \frac{\log \left|\mathcal{P}(\Delta_{j-1}, \times_{i=1}^{d-r} X_i)\right|}{d^{j+1}}.$$
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2303_13011

/-! ### 1. Theorem 3.1(1): Full axial extensions on $\mathbb{N}^d$ -/

private def splitLatticeCoord {d r : ℕ} (h : r ≤ d) (u : Fin r → ℕ) (v : Fin (d - r) → ℕ)
    (i : Fin d) : ℕ :=
  if hi : i.1 < r then u ⟨i.1, hi⟩ else v ⟨i.1 - r, by omega⟩

private def fstLatticeCoord {d r : ℕ} (h : r ≤ d) (g : Fin d → ℕ) (i : Fin r) : ℕ :=
  g ⟨i.1, by omega⟩

private def sndLatticeCoord {d r : ℕ} (h : r ≤ d) (g : Fin d → ℕ) (j : Fin (d - r)) : ℕ :=
  g ⟨j.1 + r, by omega⟩

private theorem fstLatticeCoord_splitLatticeCoord {d r : ℕ} (h : r ≤ d) (u : Fin r → ℕ)
    (v : Fin (d - r) → ℕ) :
    fstLatticeCoord h (splitLatticeCoord h u v) = u := by
  ext ⟨i, hi⟩; simp [fstLatticeCoord, splitLatticeCoord, hi]

private theorem sndLatticeCoord_splitLatticeCoord {d r : ℕ} (h : r ≤ d) (u : Fin r → ℕ)
    (v : Fin (d - r) → ℕ) :
    sndLatticeCoord h (splitLatticeCoord h u v) = v := by
  ext ⟨j, hj⟩
  have hnot : ¬ (j + r < r) := by omega
  simp [sndLatticeCoord, splitLatticeCoord, hnot]

private theorem splitLatticeCoord_snd {d r : ℕ} (h : r ≤ d) (u : Fin r → ℕ)
    (v : Fin (d - r) → ℕ) (j : Fin (d - r)) :
    splitLatticeCoord h u v ⟨j.1 + r, by omega⟩ = v j :=
  congrFun (sndLatticeCoord_splitLatticeCoord h u v) j

private theorem splitLatticeCoord_fst_snd {d r : ℕ} (h : r ≤ d) (g : Fin d → ℕ) :
    splitLatticeCoord h (fstLatticeCoord h g) (sndLatticeCoord h g) = g := by
  ext ⟨i, hi⟩
  by_cases hir : i < r
  · simp [splitLatticeCoord, fstLatticeCoord, hir]
  · simp only [splitLatticeCoord, hir, ↓reduceDIte, sndLatticeCoord]
    exact congrArg g (Fin.ext (by dsimp; omega))

private theorem splitLatticeCoord_update_snd {d r : ℕ} (h : r ≤ d) (u : Fin r → ℕ)
    (v : Fin (d - r) → ℕ) (j : Fin (d - r)) (m : ℕ) :
    splitLatticeCoord h u (Function.update v j m) =
      Function.update (splitLatticeCoord h u v) ⟨j.1 + r, by omega⟩ m := by
  ext ⟨i, hi⟩
  by_cases hir : i < r
  · have hne : (⟨i, hi⟩ : Fin d) ≠ ⟨j.1 + r, by omega⟩ := fun heq ↦ by
      have : i = j.1 + r := congrArg Fin.val heq; omega
    rw [Function.update_of_ne hne]; simp [splitLatticeCoord, hir]
  · by_cases hij : i - r = j.1
    · have hi' : (⟨i, hi⟩ : Fin d) = ⟨j.1 + r, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi', Function.update_self, splitLatticeCoord_snd, Function.update_self]
    · have hij' : (⟨i - r, by omega⟩ : Fin (d - r)) ≠ j := fun heq ↦ hij (congrArg Fin.val heq)
      have hi' : (⟨i, hi⟩ : Fin d) ≠ ⟨j.1 + r, by omega⟩ := fun heq ↦ by
        have : i = j.1 + r := congrArg Fin.val heq; omega
      rw [Function.update_of_ne hi']; simp [splitLatticeCoord, hir, Function.update_of_ne hij']

private theorem mem_fullLatticeAxialExtension_iff_forall_slice {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (x : (Fin d → ℕ) → A) :
    x ∈ fullLatticeAxialExtension d r X ↔
      ∀ u : Fin r → ℕ, (fun v : Fin (d - r) → ℕ ↦ x (splitLatticeCoord h u v)) ∈
        latticeAxialProduct X := by
  simp only [fullLatticeAxialExtension_def, mem_latticeAxialProduct_iff]
  constructor
  · intro hx u v j
    have hi : ¬ ((⟨j.1 + r, by omega⟩ : Fin d).1 < r) := by dsimp; omega
    have hfac : fullAxialFactors d r X ⟨j.1 + r, by omega⟩ = X j := by
      rw [fullAxialFactors_def, dite_eq_right hi]
      exact congrArg X (Fin.ext (by dsimp; omega))
    have hray : latticeRay (fun v' ↦ x (splitLatticeCoord h u v')) v j =
        latticeRay x (splitLatticeCoord h u v) ⟨j.1 + r, by omega⟩ := by
      ext k; simp only [latticeRay_apply, splitLatticeCoord_update_snd, splitLatticeCoord_snd]
    rw [hray, ← hfac]; exact hx (splitLatticeCoord h u v) ⟨j.1 + r, by omega⟩
  · intro hx g i
    rw [fullAxialFactors_def]
    split_ifs with hir
    · exact mem_univ _
    · have hslice := hx (fstLatticeCoord h g) (sndLatticeCoord h g) ⟨i.1 - r, by omega⟩
      have hray : latticeRay x g i =
          latticeRay (fun v' ↦ x (splitLatticeCoord h (fstLatticeCoord h g) v'))
            (sndLatticeCoord h g) ⟨i.1 - r, by omega⟩ := by
        ext k; simp only [latticeRay_apply]
        rw [splitLatticeCoord_update_snd, splitLatticeCoord_fst_snd]
        have hi' : (⟨i.1 - r + r, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
        dsimp [sndLatticeCoord]
        rw [hi']
      rw [hray]; exact hslice

private theorem mem_latticeBox_iff_fst_snd {d r : ℕ} (h : r ≤ d) (n g : Fin d → ℕ) :
    g ∈ latticeBox n ↔
      fstLatticeCoord h g ∈ latticeBox (fstLatticeCoord h n) ∧
        sndLatticeCoord h g ∈ latticeBox (sndLatticeCoord h n) := by
  simp only [mem_latticeBox, fstLatticeCoord, sndLatticeCoord]
  refine ⟨fun hg ↦ ⟨fun i ↦ hg ⟨i.1, by omega⟩, fun j ↦ hg ⟨j.1 + r, by omega⟩⟩, ?_⟩
  rintro ⟨h1, h2⟩ ⟨i, hi⟩
  by_cases hir : i < r
  · exact h1 ⟨i, hir⟩
  · convert h2 ⟨i - r, by omega⟩ using 2 <;> exact Fin.ext (by dsimp; omega)

private theorem splitLatticeCoord_mem_latticeBox {d r : ℕ} (h : r ≤ d) (n : Fin d → ℕ)
    {u : Fin r → ℕ} {v : Fin (d - r) → ℕ}
    (hu : u ∈ latticeBox (fstLatticeCoord h n)) (hv : v ∈ latticeBox (sndLatticeCoord h n)) :
    splitLatticeCoord h u v ∈ latticeBox n := by
  rw [mem_latticeBox_iff_fst_snd h, fstLatticeCoord_splitLatticeCoord,
    sndLatticeCoord_splitLatticeCoord]
  exact ⟨hu, hv⟩

private def latticeBoxFullExtensionEquiv {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (n : Fin d → ℕ)
    (hn : (∀ i : Fin r, 1 ≤ n ⟨i.1, by omega⟩) ∨ (latticeAxialProduct X).Nonempty) :
    admissibleBlocks (fullLatticeAxialExtension d r X) (latticeBox n) ≃
      (latticeBox (fstLatticeCoord h n) →
        admissibleBlocks (latticeAxialProduct X) (latticeBox (sndLatticeCoord h n))) where
  toFun p u :=
    ⟨fun v ↦ p.1 ⟨splitLatticeCoord h u.1 v.1, splitLatticeCoord_mem_latticeBox h n u.2 v.2⟩, by
      rcases mem_admissibleBlocks_iff.mp p.2 with ⟨x, hx, hxp⟩
      refine mem_admissibleBlocks_iff.mpr ⟨fun v ↦ x (splitLatticeCoord h u.1 v),
        (mem_fullLatticeAxialExtension_iff_forall_slice h X x).mp hx u.1, ?_⟩
      ext v
      exact congrFun hxp ⟨splitLatticeCoord h u.1 v.1,
        splitLatticeCoord_mem_latticeBox h n u.2 v.2⟩⟩
  invFun f :=
    ⟨fun g ↦
      (f ⟨fstLatticeCoord h g.1, ((mem_latticeBox_iff_fst_snd h n g.1).mp g.2).1⟩).1
        ⟨sndLatticeCoord h g.1, ((mem_latticeBox_iff_fst_snd h n g.1).mp g.2).2⟩, by
      rw [mem_admissibleBlocks_iff]
      choose y hy hyf using fun u : latticeBox (fstLatticeCoord h n) ↦
        mem_admissibleBlocks_iff.mp (f u).2
      have hne : (latticeAxialProduct X).Nonempty := by
        rcases hn with hpos | hne
        · have hu0 : (0 : Fin r → ℕ) ∈ latticeBox (fstLatticeCoord h n) :=
            mem_latticeBox.mpr fun i ↦ hpos i
          exact ⟨y ⟨0, hu0⟩, hy ⟨0, hu0⟩⟩
        · exact hne
      obtain ⟨y₀, hy₀⟩ := hne
      classical
      let x : (Fin d → ℕ) → A := fun g ↦
        if hu : fstLatticeCoord h g ∈ latticeBox (fstLatticeCoord h n) then
          y ⟨fstLatticeCoord h g, hu⟩ (sndLatticeCoord h g)
        else y₀ (sndLatticeCoord h g)
      refine ⟨x, (mem_fullLatticeAxialExtension_iff_forall_slice h X x).mpr fun u ↦ ?_, ?_⟩
      · by_cases hu : u ∈ latticeBox (fstLatticeCoord h n)
        · convert hy ⟨u, hu⟩ using 1; ext v; dsimp [x]
          simp only [fstLatticeCoord_splitLatticeCoord, sndLatticeCoord_splitLatticeCoord,
            dite_eq_left hu]
        · convert hy₀ using 1; ext v; dsimp [x]
          simp only [fstLatticeCoord_splitLatticeCoord, sndLatticeCoord_splitLatticeCoord,
            dite_eq_right hu]
      · ext g
        have hu := ((mem_latticeBox_iff_fst_snd h n g.1).mp g.2).1
        have hv := ((mem_latticeBox_iff_fst_snd h n g.1).mp g.2).2
        dsimp [x]; rw [dite_eq_left hu]
        exact congrFun (hyf ⟨fstLatticeCoord h g.1, hu⟩) ⟨sndLatticeCoord h g.1, hv⟩⟩
  left_inv p := Subtype.ext <| funext fun g ↦
    congrArg p.1 (Subtype.ext (splitLatticeCoord_fst_snd h g.1))
  right_inv f := funext fun u ↦ Subtype.ext <| funext fun v ↦ by
    dsimp
    have h1 : (⟨fstLatticeCoord h (splitLatticeCoord h u.1 v.1),
        ((mem_latticeBox_iff_fst_snd h n (splitLatticeCoord h u.1 v.1)).mp
          (splitLatticeCoord_mem_latticeBox h n u.2 v.2)).1⟩ :
        latticeBox (fstLatticeCoord h n)) = u :=
      Subtype.ext (fstLatticeCoord_splitLatticeCoord h u.1 v.1)
    have h2 : (⟨sndLatticeCoord h (splitLatticeCoord h u.1 v.1),
        ((mem_latticeBox_iff_fst_snd h n (splitLatticeCoord h u.1 v.1)).mp
          (splitLatticeCoord_mem_latticeBox h n u.2 v.2)).2⟩ :
        latticeBox (sndLatticeCoord h n)) = v :=
      Subtype.ext (sndLatticeCoord_splitLatticeCoord h u.1 v.1)
    rw [h1, h2]

/-- **Box decomposition formula for full lattice axial extensions** (`banaxialextension.tex`
line 416):
$$\left|\mathcal{P}\left(\mathbb{Z}_{n_1 \times \dots \times n_d},
  E^r \otimes_{i=1}^{d-r} X_i\right)\right|
  = \left|\mathcal{P}\left(\mathbb{Z}_{n_{r+1} \times \dots \times n_d},
    \otimes_{i=1}^{d-r} X_i\right)\right|^{n_1 \cdots n_r}.$$ -/
theorem projCard_latticeBox_fullLatticeAxialExtension {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (n : Fin d → ℕ)
    (hn : (∀ i : Fin r, 1 ≤ n ⟨i.1, by omega⟩) ∨ (latticeAxialProduct X).Nonempty) :
    projCard (latticeBox n) (fullLatticeAxialExtension d r X) =
      (projCard (latticeBox (fun j : Fin (d - r) ↦ n ⟨j.1 + r, by omega⟩))
        (latticeAxialProduct X)) ^ (∏ i : Fin r, n ⟨i.1, by omega⟩) := by
  rw [projCard_def, projCard_def, Nat.card_congr (latticeBoxFullExtensionEquiv h X n hn),
    Nat.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_latticeBox]
  rfl

/-- Cube specialization of the box decomposition formula (`banaxialextension.tex` line 416):
for any cube side length $m \ge 1$,
$|\mathcal{P}(F_m, E^r \otimes_{i=1}^{d-r} X_i)|
  = |\mathcal{P}(F_m, \otimes_{i=1}^{d-r} X_i)|^{m^r}$. -/
theorem projCard_latticeCube_fullLatticeAxialExtension {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) {m : ℕ} (hm : 1 ≤ m) :
    projCard (latticeCube d m) (fullLatticeAxialExtension d r X) =
      (projCard (latticeCube (d - r) m) (latticeAxialProduct X)) ^ (m ^ r) := by
  rw [latticeCube_def, latticeCube_def]
  simpa using projCard_latticeBox_fullLatticeAxialExtension h X (fun _ ↦ m) (Or.inl fun _ ↦ hm)

/-- For every cube side length $m \ge 1$ and $r \le d$, the normalized lattice entropy ratio of
$E^r \otimes_{i=1}^{d-r} X_i$ equals that of $\otimes_{i=1}^{d-r} X_i$
(`banaxialextension.tex` lines 419--422). -/
theorem latticeEntropyRatio_fullLatticeAxialExtension {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) {m : ℕ} (hm : 1 ≤ m) :
    latticeEntropyRatio (fullLatticeAxialExtension d r X) m =
      latticeEntropyRatio (latticeAxialProduct X) m := by
  rw [latticeEntropyRatio_def, latticeEntropyRatio_def,
    projCard_latticeCube_fullLatticeAxialExtension h X hm,
    card_latticeCube, card_latticeCube, Nat.cast_pow, Real.log_pow]
  have hmd : (m : ℝ) ^ d = (m : ℝ) ^ r * (m : ℝ) ^ (d - r) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have hmr : (m : ℝ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr (by omega))
  push_cast; rw [hmd, mul_div_mul_left _ _ hmr]

/-- **Theorem 3.1(1)** (, `banaxialextension.tex` lines 409--423):
for $r \le d$ and any shift spaces $X_1, \dots, X_{d-r} \subseteq A^{\mathbb{N}}$, the full
$r$-axial extension $E^r \otimes_{i=1}^{d-r} X_i$ has topological entropy $h$ if and only if
$\otimes_{i=1}^{d-r} X_i$ has topological entropy $h$. -/
theorem hasLatticeEntropy_fullLatticeAxialExtension_iff {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (ent : ℝ) :
    HasLatticeEntropy (fullLatticeAxialExtension d r X) ent ↔
      HasLatticeEntropy (latticeAxialProduct X) ent := by
  rw [hasLatticeEntropy_def, hasLatticeEntropy_def]
  have heq : (fun n : ℕ ↦ latticeEntropyRatio (fullLatticeAxialExtension d r X) (n + 1)) =
      fun n : ℕ ↦ latticeEntropyRatio (latticeAxialProduct X) (n + 1) :=
    funext fun n ↦
      latticeEntropyRatio_fullLatticeAxialExtension h X (Nat.succ_le_succ (Nat.zero_le n))
  rw [heq]

/-- **Theorem 3.1(1)** (, `banaxialextension.tex` line 411):
$h(E^r \otimes_{i=1}^{d-r} X_i) = h(\otimes_{i=1}^{d-r} X_i)$. -/
theorem theorem_3_1_part1 {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) :
    latticeEntropy (fullLatticeAxialExtension d r X) =
      latticeEntropy (latticeAxialProduct X) := by
  rw [latticeEntropy_def, latticeEntropy_def]
  have heq : (fun n : ℕ ↦ latticeEntropyRatio (fullLatticeAxialExtension d r X) (n + 1)) =
      fun n : ℕ ↦ latticeEntropyRatio (latticeAxialProduct X) (n + 1) :=
    funext fun n ↦
      latticeEntropyRatio_fullLatticeAxialExtension h X (Nat.succ_le_succ (Nat.zero_le n))
  rw [heq]

/-! ### 2. Theorem 3.1(2): Tree-ball decomposition and entropy of $E^r \times_{i=1}^{d-r} X_i$ -/

private def embedGen {d r : ℕ} (h : r ≤ d) (j : Fin (d - r)) : Fin d :=
  ⟨j.1 + r, by omega⟩

private def splitTreeList {d r : ℕ} (h : r ≤ d) :
    List (Fin d) → Option (List (Fin d) × Fin r) × List (Fin (d - r))
  | [] => (none, [])
  | i :: l =>
    match splitTreeList h l with
    | (none, v) =>
      if hi : i.1 < r then (some ([], ⟨i.1, hi⟩), v)
      else (none, ⟨i.1 - r, by omega⟩ :: v)
    | (some (u', a), v) => (some (i :: u', a), v)

private def combineTreeList {d r : ℕ} (h : r ≤ d) :
    Option (List (Fin d) × Fin r) × List (Fin (d - r)) → List (Fin d)
  | (none, v) => v.map (embedGen h)
  | (some (u', a), v) => u' ++ (⟨a.1, by omega⟩ :: v.map (embedGen h))

private theorem combineTreeList_splitTreeList {d r : ℕ} (h : r ≤ d) :
    ∀ l : List (Fin d), combineTreeList h (splitTreeList h l) = l
  | [] => rfl
  | i :: l => by
    dsimp [splitTreeList]
    generalize hs : splitTreeList h l = s
    rcases s with ⟨_ | ⟨u', a⟩, v⟩
    · have ih := combineTreeList_splitTreeList h l
      rw [hs] at ih; dsimp [combineTreeList] at ih
      split_ifs with hi
      · dsimp [combineTreeList]; rw [ih]
      · dsimp [combineTreeList]; rw [List.map_cons, ih]
        exact congrArg (· :: l) (Fin.ext (by dsimp [embedGen]; omega))
    · have ih := combineTreeList_splitTreeList h l
      rw [hs] at ih; dsimp [combineTreeList] at ih ⊢; rw [← ih]

private theorem splitTreeList_combineTreeList_none {d r : ℕ} (h : r ≤ d) :
    ∀ v : List (Fin (d - r)), splitTreeList h (combineTreeList h (none, v)) = (none, v)
  | [] => rfl
  | j :: v => by
    have ih := splitTreeList_combineTreeList_none h v
    dsimp [combineTreeList] at ih
    change splitTreeList h (embedGen h j :: List.map (embedGen h) v) = (none, j :: v)
    dsimp [splitTreeList]; rw [ih]
    have hnot : ¬ ((embedGen h j).1 < r) := by dsimp [embedGen]; omega
    simp only [hnot, ↓reduceDIte]
    congr 2; exact Fin.ext (by dsimp [embedGen]; omega)

private theorem splitTreeList_combineTreeList_some {d r : ℕ} (h : r ≤ d) (a : Fin r)
    (v : List (Fin (d - r))) :
    ∀ u' : List (Fin d),
      splitTreeList h (combineTreeList h (some (u', a), v)) = (some (u', a), v)
  | [] => by
    have hnone := splitTreeList_combineTreeList_none h v
    dsimp [combineTreeList] at hnone
    change splitTreeList h (⟨a.1, by omega⟩ :: List.map (embedGen h) v) = (some ([], a), v)
    dsimp [splitTreeList]; rw [hnone]; simp only [a.2, ↓reduceDIte]
  | i :: u' => by
    have ih := splitTreeList_combineTreeList_some h a v u'
    dsimp [combineTreeList] at ih ⊢; dsimp [splitTreeList]; rw [ih]

private theorem splitTreeList_combineTreeList {d r : ℕ} (h : r ≤ d) :
    ∀ x : Option (List (Fin d) × Fin r) × List (Fin (d - r)),
      splitTreeList h (combineTreeList h x) = x
  | (none, v) => splitTreeList_combineTreeList_none h v
  | (some (u', a), v) => splitTreeList_combineTreeList_some h a v u'

private def combineTree {d r : ℕ} (h : r ≤ d)
    (c : Option (FreeMonoid (Fin d) × Fin r)) (v : FreeMonoid (Fin (d - r))) :
    FreeMonoid (Fin d) :=
  FreeMonoid.ofList <|
    match c with
    | none => combineTreeList h (none, v.toList)
    | some (u', a) => combineTreeList h (some (u'.toList, a), v.toList)

private def treeCosetRoot {d r : ℕ} (h : r ≤ d) (w : FreeMonoid (Fin d)) :
    Option (FreeMonoid (Fin d) × Fin r) :=
  (splitTreeList h w.toList).1.map fun p ↦ (FreeMonoid.ofList p.1, p.2)

private def treeCosetSuffix {d r : ℕ} (h : r ≤ d) (w : FreeMonoid (Fin d)) :
    FreeMonoid (Fin (d - r)) :=
  FreeMonoid.ofList (splitTreeList h w.toList).2

private theorem combineTree_root_suffix {d r : ℕ} (h : r ≤ d) (w : FreeMonoid (Fin d)) :
    combineTree h (treeCosetRoot h w) (treeCosetSuffix h w) = w := by
  apply FreeMonoid.ext
  dsimp [combineTree, treeCosetRoot, treeCosetSuffix]
  generalize hs : splitTreeList h w.toList = s
  rcases s with ⟨_ | ⟨u', a⟩, v⟩ <;>
  · have hcomb := combineTreeList_splitTreeList h w.toList
    rw [hs] at hcomb; simpa using hcomb

private theorem treeCosetRoot_combineTree {d r : ℕ} (h : r ≤ d)
    (c : Option (FreeMonoid (Fin d) × Fin r)) (v : FreeMonoid (Fin (d - r))) :
    treeCosetRoot h (combineTree h c v) = c := by
  rcases c with _ | ⟨u', a⟩ <;>
  · dsimp [treeCosetRoot, combineTree]
    rw [FreeMonoid.toList_ofList, splitTreeList_combineTreeList]; rfl

private theorem treeCosetSuffix_combineTree {d r : ℕ} (h : r ≤ d)
    (c : Option (FreeMonoid (Fin d) × Fin r)) (v : FreeMonoid (Fin (d - r))) :
    treeCosetSuffix h (combineTree h c v) = v := by
  rcases c with _ | ⟨u', a⟩ <;>
  · dsimp [treeCosetSuffix, combineTree]
    rw [FreeMonoid.toList_ofList, splitTreeList_combineTreeList]

private theorem combineTree_mul_of_pow {d r : ℕ} (h : r ≤ d)
    (c : Option (FreeMonoid (Fin d) × Fin r)) (v : FreeMonoid (Fin (d - r)))
    (j : Fin (d - r)) (k : ℕ) :
    combineTree h c (v * (FreeMonoid.of j) ^ k) =
      combineTree h c v * (FreeMonoid.of (embedGen h j)) ^ k := by
  apply FreeMonoid.ext
  have hpow : ((FreeMonoid.of j) ^ k).toList.map (embedGen h) =
      ((FreeMonoid.of (embedGen h j)) ^ k).toList := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.map_append, ih]
      rfl
  rcases c with _ | ⟨u', a⟩ <;>
  · dsimp [combineTree, combineTreeList]; simp [List.map_append, hpow, List.append_assoc]

private theorem mem_fullTreeAxialExtension_iff_forall_coset {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (t : FreeMonoid (Fin d) → A) :
    t ∈ fullTreeAxialExtension d r X ↔
      ∀ c : Option (FreeMonoid (Fin d) × Fin r),
        (fun v : FreeMonoid (Fin (d - r)) ↦ t (combineTree h c v)) ∈ treeAxialProduct X := by
  simp only [fullTreeAxialExtension_def, mem_treeAxialProduct_iff]
  constructor
  · intro ht c v j
    have hi : ¬ ((embedGen h j).1 < r) := by dsimp [embedGen]; omega
    have hfac : fullAxialFactors d r X (embedGen h j) = X j := by
      rw [fullAxialFactors_def, dite_eq_right hi]
      exact congrArg X (Fin.ext (by dsimp [embedGen]; omega))
    have hray : treeRay (fun v' ↦ t (combineTree h c v')) v j =
        treeRay t (combineTree h c v) (embedGen h j) := by
      ext k; simp only [treeRay_apply, combineTree_mul_of_pow]
    rw [hray, ← hfac]; exact ht (combineTree h c v) (embedGen h j)
  · intro ht w i
    rw [fullAxialFactors_def]
    split_ifs with hir
    · exact mem_univ _
    · let j : Fin (d - r) := ⟨i.1 - r, by omega⟩
      have hij : embedGen h j = i := Fin.ext (by dsimp [embedGen, j]; omega)
      have hcoset := ht (treeCosetRoot h w) (treeCosetSuffix h w) j
      have hray : treeRay t w i =
          treeRay (fun v' ↦ t (combineTree h (treeCosetRoot h w) v'))
            (treeCosetSuffix h w) j := by
        ext k; simp only [treeRay_apply, combineTree_mul_of_pow, hij, combineTree_root_suffix]
      rw [hray]; exact hcoset

private theorem length_combineTree_none {d r : ℕ} (h : r ≤ d) (v : FreeMonoid (Fin (d - r))) :
    (combineTree h none v).toList.length = v.toList.length := by
  simp [combineTree, combineTreeList]

private theorem length_combineTree_some {d r : ℕ} (h : r ≤ d) (u' : FreeMonoid (Fin d))
    (a : Fin r) (v : FreeMonoid (Fin (d - r))) :
    (combineTree h (some (u', a)) v).toList.length =
      u'.toList.length + 1 + v.toList.length := by
  dsimp [combineTree, combineTreeList]
  rw [FreeMonoid.toList_ofList, List.length_append, List.length_cons, List.length_map]; omega

private theorem combineTree_none_mem_treeBall {d r : ℕ} (h : r ≤ d) {n : ℕ}
    {v : FreeMonoid (Fin (d - r))} :
    combineTree h none v ∈ treeBall d n ↔ v ∈ treeBall (d - r) n := by
  simp [mem_treeBall, length_combineTree_none]

private theorem combineTree_some_mem_treeBall {d r : ℕ} (h : r ≤ d) {n : ℕ}
    {u' : FreeMonoid (Fin d)} {a : Fin r} {v : FreeMonoid (Fin (d - r))} :
    combineTree h (some (u', a)) v ∈ treeBall d n ↔
      u' ∈ wordsLt (Fin d) n ∧ v ∈ treeBall (d - r) (n - 1 - u'.toList.length) := by
  simp only [mem_treeBall, mem_wordsLt, length_combineTree_some]; omega

private def evalTreeBallBlock {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (n : ℕ)
    (f : admissibleBlocks (treeAxialProduct X) (treeBall (d - r) n) ×
      ((p : wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r))) →
        admissibleBlocks (treeAxialProduct X)
          (treeBall (d - r) (n - 1 - p.1.1.toList.length))))
    (c : Option (FreeMonoid (Fin d) × Fin r)) (v : FreeMonoid (Fin (d - r)))
    (hw : combineTree h c v ∈ treeBall d n) : A :=
  match c with
  | none => f.1.1 ⟨v, (combineTree_none_mem_treeBall h).mp hw⟩
  | some (u', a) =>
    have hmem := (combineTree_some_mem_treeBall h).mp hw
    (f.2 ⟨(u', a), Finset.mem_product.mpr ⟨hmem.1, Finset.mem_univ a⟩⟩).1 ⟨v, hmem.2⟩

private theorem evalTreeBallBlock_congr {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (n : ℕ)
    (f : admissibleBlocks (treeAxialProduct X) (treeBall (d - r) n) ×
      ((p : wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r))) →
        admissibleBlocks (treeAxialProduct X)
          (treeBall (d - r) (n - 1 - p.1.1.toList.length))))
    {c₁ c₂ : Option (FreeMonoid (Fin d) × Fin r)}
    {v₁ v₂ : FreeMonoid (Fin (d - r))}
    (hc : c₁ = c₂) (hv : v₁ = v₂)
    (hw₁ : combineTree h c₁ v₁ ∈ treeBall d n)
    (hw₂ : combineTree h c₂ v₂ ∈ treeBall d n) :
    evalTreeBallBlock h X n f c₁ v₁ hw₁ = evalTreeBallBlock h X n f c₂ v₂ hw₂ := by
  subst hc; subst hv; rfl

private def treeBallFullExtensionToFun {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (n : ℕ)
    (q : admissibleBlocks (fullTreeAxialExtension d r X) (treeBall d n)) :
    admissibleBlocks (treeAxialProduct X) (treeBall (d - r) n) ×
      ((p : wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r))) →
        admissibleBlocks (treeAxialProduct X)
          (treeBall (d - r) (n - 1 - p.1.1.toList.length))) :=
  (⟨fun v ↦ q.1 ⟨combineTree h none v.1, (combineTree_none_mem_treeBall h).mpr v.2⟩, by
      rcases mem_admissibleBlocks_iff.mp q.2 with ⟨t, ht, hqt⟩
      refine mem_admissibleBlocks_iff.mpr ⟨fun v ↦ t (combineTree h none v),
        (mem_fullTreeAxialExtension_iff_forall_coset h X t).mp ht none, ?_⟩
      ext v; exact congrFun hqt ⟨combineTree h none v.1,
        (combineTree_none_mem_treeBall h).mpr v.2⟩⟩,
    fun p ↦
      ⟨fun v ↦ q.1 ⟨combineTree h (some p.1) v.1,
          (combineTree_some_mem_treeBall h).mpr ⟨(Finset.mem_product.mp p.2).1, v.2⟩⟩, by
        rcases mem_admissibleBlocks_iff.mp q.2 with ⟨t, ht, hqt⟩
        refine mem_admissibleBlocks_iff.mpr ⟨fun v ↦ t (combineTree h (some p.1) v),
          (mem_fullTreeAxialExtension_iff_forall_coset h X t).mp ht (some p.1), ?_⟩
        ext v; exact congrFun hqt ⟨combineTree h (some p.1) v.1,
          (combineTree_some_mem_treeBall h).mpr ⟨(Finset.mem_product.mp p.2).1, v.2⟩⟩⟩)

private def treeBallFullExtensionEquiv {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (hne : (treeAxialProduct X).Nonempty) (n : ℕ) :
    admissibleBlocks (fullTreeAxialExtension d r X) (treeBall d n) ≃
      admissibleBlocks (treeAxialProduct X) (treeBall (d - r) n) ×
        ((p : wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r))) →
          admissibleBlocks (treeAxialProduct X)
            (treeBall (d - r) (n - 1 - p.1.1.toList.length))) where
  toFun := treeBallFullExtensionToFun h X n
  invFun f :=
    ⟨fun w ↦
      evalTreeBallBlock h X n f (treeCosetRoot h w.1) (treeCosetSuffix h w.1)
        (by rw [combineTree_root_suffix]; exact w.2), by
      rw [mem_admissibleBlocks_iff]
      obtain ⟨y₀, hy₀, hy₀f⟩ := mem_admissibleBlocks_iff.mp f.1.2
      choose y hy hyf using fun p : wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r)) ↦
        mem_admissibleBlocks_iff.mp (f.2 p).2
      obtain ⟨z₀, hz₀⟩ := hne
      classical
      let evalRoot : Option (FreeMonoid (Fin d) × Fin r) → FreeMonoid (Fin (d - r)) → A
        | none, v => y₀ v
        | some p, v =>
          if hp : p ∈ wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r)) then y ⟨p, hp⟩ v
          else z₀ v
      let t : FreeMonoid (Fin d) → A := fun w ↦
        evalRoot (treeCosetRoot h w) (treeCosetSuffix h w)
      have heval : ∀ (c : Option (FreeMonoid (Fin d) × Fin r))
          (v : FreeMonoid (Fin (d - r))) (hw : combineTree h c v ∈ treeBall d n),
          evalRoot c v = evalTreeBallBlock h X n f c v hw := by
        intro c v hw
        rcases c with _ | ⟨u', a⟩
        · exact congrFun hy₀f ⟨v, (combineTree_none_mem_treeBall h).mp hw⟩
        · dsimp [evalRoot, evalTreeBallBlock]
          have hm := (combineTree_some_mem_treeBall h).mp hw
          have hp : (u', a) ∈ wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r)) :=
            Finset.mem_product.mpr ⟨hm.1, Finset.mem_univ a⟩
          rw [dite_eq_left hp]; exact congrFun (hyf ⟨(u', a), hp⟩) ⟨v, hm.2⟩
      refine ⟨t, (mem_fullTreeAxialExtension_iff_forall_coset h X t).mpr fun c ↦ ?_,
        funext fun w ↦ heval (treeCosetRoot h w.1) (treeCosetSuffix h w.1)
          (by rw [combineTree_root_suffix]; exact w.2)⟩
      rcases c with _ | p
      · convert hy₀ using 1; ext v; dsimp [t]
        rw [treeCosetRoot_combineTree, treeCosetSuffix_combineTree]
      · by_cases hp : p ∈ wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r))
        · convert hy ⟨p, hp⟩ using 1; ext v; dsimp [t]
          rw [treeCosetRoot_combineTree, treeCosetSuffix_combineTree]
          dsimp [evalRoot]; rw [dite_eq_left hp]
        · convert hz₀ using 1; ext v; dsimp [t]
          rw [treeCosetRoot_combineTree, treeCosetSuffix_combineTree]
          dsimp [evalRoot]; rw [dite_eq_right hp]⟩
  left_inv q := by
    have hleft : ∀ (c : Option (FreeMonoid (Fin d) × Fin r))
        (v : FreeMonoid (Fin (d - r))) (w : treeBall d n)
        (hcomb : combineTree h c v = w.1) (hw : combineTree h c v ∈ treeBall d n),
        evalTreeBallBlock h X n (treeBallFullExtensionToFun h X n q) c v hw = q.1 w := by
      intro c v w hcomb hw
      rcases c with _ | ⟨u', a⟩ <;> exact congrArg q.1 (Subtype.ext hcomb)
    exact Subtype.ext <| funext fun w ↦
      hleft (treeCosetRoot h w.1) (treeCosetSuffix h w.1) w
        (combineTree_root_suffix h w.1) (by rw [combineTree_root_suffix]; exact w.2)
  right_inv f := by
    refine Prod.ext (Subtype.ext (funext fun v ↦ ?_))
      (funext fun p ↦ Subtype.ext (funext fun v ↦ ?_))
    · dsimp [treeBallFullExtensionToFun]
      rw [evalTreeBallBlock_congr h X n f (treeCosetRoot_combineTree h none v.1)
        (treeCosetSuffix_combineTree h none v.1) _ ((combineTree_none_mem_treeBall h).mpr v.2)]
      rfl
    · dsimp [treeBallFullExtensionToFun]
      rcases p with ⟨⟨u', a⟩, hp⟩
      rw [evalTreeBallBlock_congr h X n f (treeCosetRoot_combineTree h (some (u', a)) v.1)
        (treeCosetSuffix_combineTree h (some (u', a)) v.1) _
        ((combineTree_some_mem_treeBall h).mpr ⟨(Finset.mem_product.mp hp).1, v.2⟩)]
      rfl

/-- **Tree-ball decomposition formula for full tree axial extensions** (`banaxialextension.tex`
line 426): for $r \le d$ and any shift spaces $X_1, \dots, X_{d-r} \subseteq A^{\mathbb{N}}$,
$$\left|\mathcal{P}\left(\Delta_n, E^r \times_{i=1}^{d-r} X_i\right)\right|
  = \left|\mathcal{P}\left(\Delta_n, \times_{i=1}^{d-r} X_i\right)\right|
    \prod_{j=1}^n \left|\mathcal{P}\left(\Delta_{j-1},
      \times_{i=1}^{d-r} X_i\right)\right|^{r d^{n-j}}.$$ -/
theorem projCard_treeBall_fullTreeAxialExtension {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (n : ℕ) :
    projCard (treeBall d n) (fullTreeAxialExtension d r X) =
      projCard (treeBall (d - r) n) (treeAxialProduct X) *
        ∏ j ∈ Finset.Icc 1 n,
          (projCard (treeBall (d - r) (j - 1)) (treeAxialProduct X)) ^ (r * d ^ (n - j)) := by
  by_cases hne : (treeAxialProduct X).Nonempty
  · rw [projCard_def, projCard_def, Nat.card_congr (treeBallFullExtensionEquiv h X hne n),
      Nat.card_prod, Nat.card_pi]
    congr 1
    rw [Finset.prod_coe_sort (wordsLt (Fin d) n ×ˢ (Finset.univ : Finset (Fin r)))
      (fun p ↦ Nat.card (admissibleBlocks (treeAxialProduct X)
        (treeBall (d - r) (n - 1 - p.1.toList.length)))),
      Finset.prod_product]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [wordsLt_def, Finset.prod_disjiUnion]
    have hrange :
        ∏ k ∈ Finset.range n,
          ∏ u' ∈ wordsOfLength (Fin d) k,
            (Nat.card (admissibleBlocks (treeAxialProduct X)
              (treeBall (d - r) (n - 1 - u'.toList.length)))) ^ r =
        ∏ k ∈ Finset.range n,
          (projCard (treeBall (d - r) (n - 1 - k)) (treeAxialProduct X)) ^ (r * d ^ k) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hcongr :
          ∏ u' ∈ wordsOfLength (Fin d) k,
            (Nat.card (admissibleBlocks (treeAxialProduct X)
              (treeBall (d - r) (n - 1 - u'.toList.length)))) ^ r =
          ∏ _u' ∈ wordsOfLength (Fin d) k,
            (projCard (treeBall (d - r) (n - 1 - k)) (treeAxialProduct X)) ^ r :=
        Finset.prod_congr rfl fun u' hu' ↦ by rw [mem_wordsOfLength.mp hu', projCard_def]
      rw [hcongr, Finset.prod_const, card_wordsOfLength, Fintype.card_fin, ← pow_mul]
    rw [hrange]
    refine Finset.prod_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk
      have h1 : n - 1 - k = n - k - 1 := by omega
      have h2 : n - (n - k) = k := by omega
      rw [h1, h2]
  · have hemp : treeAxialProduct X = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hfull : fullTreeAxialExtension d r X = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro t ht
      have h0 := (mem_fullTreeAxialExtension_iff_forall_coset h X t).mp ht none
      rw [hemp] at h0; exact h0
    rw [hfull, hemp]; simp [projCard_def, admissibleBlocks_empty]

/-- Base case $n = 1$ of the tree-ball decomposition (`banaxialextension.tex` line 431,
Figure 3):
$|\mathcal{P}(\Delta_1, E^r \times_{i=1}^{d-r} X_i)|
  = |\mathcal{P}(\Delta_1, \times_{i=1}^{d-r} X_i)|
    \cdot |\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)|^r$. -/
theorem projCard_treeBall_one_fullTreeAxialExtension {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) :
    projCard (treeBall d 1) (fullTreeAxialExtension d r X) =
      projCard (treeBall (d - r) 1) (treeAxialProduct X) *
        (projCard (treeBall (d - r) 0) (treeAxialProduct X)) ^ r := by
  rw [projCard_treeBall_fullTreeAxialExtension h X 1]; simp

/-- Inductive step from $n = k$ to $n = k + 1$ of the tree-ball decomposition
(`banaxialextension.tex` line 435). -/
theorem projCard_treeBall_succ_fullTreeAxialExtension {d r : ℕ} {A : Type*} (h : r ≤ d)
    (X : Fin (d - r) → Set (ℕ → A)) (k : ℕ) :
    projCard (treeBall d (k + 1)) (fullTreeAxialExtension d r X) =
      projCard (treeBall (d - r) (k + 1)) (treeAxialProduct X) *
        ∏ j ∈ Finset.Icc 1 (k + 1),
          (projCard (treeBall (d - r) (j - 1)) (treeAxialProduct X)) ^
            (r * d ^ (k + 1 - j)) :=
  projCard_treeBall_fullTreeAxialExtension h X (k + 1)

/-- The $\Delta_0$-counting identity in the inductive step (`banaxialextension.tex` line 433):
$r(d - r)^k + \sum_{j=1}^k r (r d^{k-j})(d - r)^{j-1} = r d^k$. -/
theorem delta_zero_count_induction_identity {d r : ℕ} (h : r ≤ d) (k : ℕ) :
    r * (d - r) ^ k +
      ∑ j ∈ Finset.Icc 1 k, r * (r * d ^ (k - j)) * (d - r) ^ (j - 1) =
        r * d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = Insert.insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel]
    have hsum :
        ∑ j ∈ Finset.Icc 1 k, r * (r * d ^ (k + 1 - j)) * (d - r) ^ (j - 1) =
          d * ∑ j ∈ Finset.Icc 1 k, r * (r * d ^ (k - j)) * (d - r) ^ (j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ']; ring
    rw [hsum]
    have hlin :
        r * (d - r) ^ (k + 1) +
          (r * r * (d - r) ^ k +
            d * ∑ j ∈ Finset.Icc 1 k, r * (r * d ^ (k - j)) * (d - r) ^ (j - 1)) =
        r * (d - r) ^ k * ((d - r) + r) +
          d * ∑ j ∈ Finset.Icc 1 k, r * (r * d ^ (k - j)) * (d - r) ^ (j - 1) := by
      rw [pow_succ']; ring
    rw [hlin, Nat.sub_add_cancel h]
    calc
      r * (d - r) ^ k * d +
          d * ∑ j ∈ Finset.Icc 1 k, r * (r * d ^ (k - j)) * (d - r) ^ (j - 1)
        = d * (r * (d - r) ^ k +
            ∑ j ∈ Finset.Icc 1 k, r * (r * d ^ (k - j)) * (d - r) ^ (j - 1)) := by ring
      _ = d * (r * d ^ k) := by rw [ih]
      _ = r * d ^ (k + 1) := by rw [pow_succ']; ring

/-- If a configuration set $Y \subseteq G \to A$ over a finite alphabet $A$ is nonempty, then
$|\mathcal{P}(F, Y)| \ge 1$ for every finite window $F$. -/
theorem one_le_projCard_of_nonempty {G A : Type*} [Finite A] (F : Finset G) {Y : Set (G → A)}
    (hY : Y.Nonempty) :
    1 ≤ projCard F Y := by
  obtain ⟨y, hy⟩ := hY
  rw [projCard_def]
  have hne : Nonempty (admissibleBlocks Y F) :=
    ⟨⟨fun g ↦ y g.1, mem_admissibleBlocks_iff.mpr ⟨y, hy, rfl⟩⟩⟩
  exact Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')

/-- For any finite window $F$ and configuration set $Y \subseteq G \to A$ over a finite alphabet
$A$, $|\mathcal{P}(F, Y)| \le |A|^{|F|}$. -/
theorem projCard_le_card_pow {G A : Type*} [Finite A] (F : Finset G) (Y : Set (G → A)) :
    projCard F Y ≤ Nat.card A ^ F.card := by
  cases nonempty_fintype A; classical
  rw [projCard_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc
    Fintype.card (admissibleBlocks Y F) ≤ Fintype.card (F → A) := Fintype.card_subtype_le _
    _ = Fintype.card A ^ F.card := by rw [Fintype.card_fun, Fintype.card_coe]

/-- For any window $F$ and configuration set $Y \subseteq G \to A$ over a finite alphabet $A$,
$0 \le \log |\mathcal{P}(F, Y)| \le |F| \log |A|$. -/
theorem log_projCard_bounds {G A : Type*} [Finite A] (F : Finset G) (Y : Set (G → A)) :
    0 ≤ Real.log (projCard F Y) ∧
      Real.log (projCard F Y) ≤ (F.card : ℝ) * Real.log (Nat.card A) := by
  refine ⟨Real.log_natCast_nonneg (projCard F Y), ?_⟩
  by_cases h0 : projCard F Y = 0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · calc
      Real.log (projCard F Y) ≤ Real.log ((Nat.card A ^ F.card : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))
          (Nat.cast_le.mpr (projCard_le_card_pow F Y))
      _ = (F.card : ℝ) * Real.log (Nat.card A) := by rw [Nat.cast_pow, Real.log_pow]

private theorem card_treeBall_sub_le {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (n : ℕ) :
    (treeBall (d - r) n).card ≤ (n + 1) * (d - 1) ^ n := by
  rw [card_treeBall]
  calc
    ∑ k ∈ Finset.range (n + 1), (d - r) ^ k
      ≤ ∑ _k ∈ Finset.range (n + 1), (d - 1) ^ n := Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        exact le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) hk)
    _ = (n + 1) * (d - 1) ^ n := by simp

private theorem card_treeBall_sub_cast_le {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (n : ℕ) :
    ((treeBall (d - r) n).card : ℝ) ≤ ((n : ℝ) + 1) * ((d : ℝ) - 1) ^ n := by
  have hnat := card_treeBall_sub_le hd hr n
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  calc
    ((treeBall (d - r) n).card : ℝ) ≤ (((n + 1) * (d - 1) ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = ((n : ℝ) + 1) * ((d : ℝ) - 1) ^ n := by push_cast; rw [hd1]

private theorem pow_le_card_treeBall (d n : ℕ) :
    d ^ n ≤ (treeBall d n).card := by
  rw [card_treeBall]
  exact Finset.single_le_sum (fun k _ ↦ Nat.zero_le (d ^ k))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))

private theorem card_treeBall_mul_sub_one {d : ℕ} (n : ℕ) :
    ((treeBall d n).card : ℝ) * ((d : ℝ) - 1) = (d : ℝ) ^ (n + 1) - 1 := by
  rw [card_treeBall, Nat.cast_sum]
  simpa using geom_sum_mul (d : ℝ) (n + 1)

private theorem summable_succ_mul_sub_one_div_pow {d : ℕ} (hd : 2 ≤ d) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * (((d : ℝ) - 1) / (d : ℝ)) ^ n) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nonneg : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) :=
    div_nonneg (by have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (by omega); linarith) hd_pos.le
  have hq_lt : ((d : ℝ) - 1) / (d : ℝ) < 1 := by rw [div_lt_iff₀ hd_pos]; linarith
  have hnorm : ‖((d : ℝ) - 1) / (d : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg hq_nonneg]; exact hq_lt
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : Summable (fun n : ℕ ↦ (((d : ℝ) - 1) / (d : ℝ)) ^ n) :=
    summable_geometric_of_lt_one hq_nonneg hq_lt
  convert h1.add h2 using 1; ext n; ring

/-- If $c_j \le k^{|\Delta_j(\mathcal{T}_{d-r})|}$ for all $j$ with $d \ge 2$ and $1 \le r$, then
$\sum_{j=0}^\infty \frac{\log(c_j)}{d^{j+2}}$ is summable. -/
theorem summable_log_div_pow_of_le_pow_card {d r k : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (c : ℕ → ℕ) (hc : ∀ j, c j ≤ k ^ (treeBall (d - r) j).card) :
    Summable (fun j : ℕ ↦ Real.log (c j) / ((d : ℝ) ^ (j + 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdom :
      Summable (fun j : ℕ ↦
        (Real.log k / (d : ℝ) ^ 2) * (((j : ℝ) + 1) * (((d : ℝ) - 1) / (d : ℝ)) ^ j)) :=
    (summable_succ_mul_sub_one_div_pow hd).mul_left (Real.log k / (d : ℝ) ^ 2)
  refine Summable.of_nonneg_of_le
    (fun j ↦ div_nonneg (Real.log_natCast_nonneg (c j)) (pow_nonneg hd_pos.le _))
    (fun j ↦ ?_) hdom
  have hdj_pos : (0 : ℝ) < (d : ℝ) ^ (j + 2) := pow_pos hd_pos (j + 2)
  have hlog_le : Real.log (c j) ≤ ((treeBall (d - r) j).card : ℝ) * Real.log k := by
    by_cases h0 : c j = 0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg k)
    · calc
        Real.log (c j) ≤ Real.log ((k ^ (treeBall (d - r) j).card : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (Nat.cast_le.mpr (hc j))
        _ = ((treeBall (d - r) j).card : ℝ) * Real.log k := by rw [Nat.cast_pow, Real.log_pow]
  calc
    Real.log (c j) / (d : ℝ) ^ (j + 2)
      ≤ (((treeBall (d - r) j).card : ℝ) * Real.log k) / (d : ℝ) ^ (j + 2) :=
        div_le_div_of_nonneg_right hlog_le hdj_pos.le
    _ ≤ ((((j : ℝ) + 1) * ((d : ℝ) - 1) ^ j) * Real.log k) / (d : ℝ) ^ (j + 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (card_treeBall_sub_cast_le hd hr j)
            (Real.log_natCast_nonneg k)) hdj_pos.le
    _ = (Real.log k / (d : ℝ) ^ 2) * (((j : ℝ) + 1) * (((d : ℝ) - 1) / (d : ℝ)) ^ j) := by
        rw [pow_add (d : ℝ) j 2, div_pow]; ring

/-- Vanishing of the top-level $(d - r)$-tree term
$\lim_{n \to \infty} \frac{\log |\mathcal{P}(\Delta_n, Y)|}{|\Delta_n(\mathcal{T}_d)|} = 0$
when $d \ge 2$ and $1 \le r \le d$ (`banaxialextension.tex` line 451). -/
theorem tendsto_log_projCard_div_card_treeBall_zero {d r : ℕ} {A : Type*} [Finite A]
    (hd : 2 ≤ d) (hr : 1 ≤ r) (Y : Set (FreeMonoid (Fin (d - r)) → A)) :
    Tendsto (fun n : ℕ ↦
      Real.log (projCard (treeBall (d - r) n) Y) / ((treeBall d n).card : ℝ))
      atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzero :
      Tendsto (fun n : ℕ ↦
        Real.log (Nat.card A) * (((n : ℝ) + 1) * (((d : ℝ) - 1) / (d : ℝ)) ^ n))
        atTop (𝓝 0) := by
    simpa using ((summable_succ_mul_sub_one_div_pow hd).tendsto_atTop_zero.const_mul
      (Real.log (Nat.card A)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun n ↦ div_nonneg (log_projCard_bounds (treeBall (d - r) n) Y).1 (Nat.cast_nonneg _))
    (fun n ↦ ?_)
  have hdn_pos : (0 : ℝ) < (d : ℝ) ^ n := pow_pos hd_pos n
  have hcard_ge : (d : ℝ) ^ n ≤ ((treeBall d n).card : ℝ) := by
    exact_mod_cast pow_le_card_treeBall d n
  calc
    Real.log (projCard (treeBall (d - r) n) Y) / ((treeBall d n).card : ℝ)
      ≤ Real.log (projCard (treeBall (d - r) n) Y) / (d : ℝ) ^ n :=
        div_le_div_of_nonneg_left (log_projCard_bounds (treeBall (d - r) n) Y).1 hdn_pos hcard_ge
    _ ≤ (((treeBall (d - r) n).card : ℝ) * Real.log (Nat.card A)) / (d : ℝ) ^ n :=
        div_le_div_of_nonneg_right (log_projCard_bounds (treeBall (d - r) n) Y).2 hdn_pos.le
    _ ≤ ((((n : ℝ) + 1) * ((d : ℝ) - 1) ^ n) * Real.log (Nat.card A)) / (d : ℝ) ^ n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (card_treeBall_sub_cast_le hd hr n)
            (Real.log_natCast_nonneg _)) hdn_pos.le
    _ = Real.log (Nat.card A) * (((n : ℝ) + 1) * (((d : ℝ) - 1) / (d : ℝ)) ^ n) := by
        rw [div_pow]; ring

/-- Summability of the full tree axial extension entropy series
$\sum_{j=0}^\infty \frac{\log |\mathcal{P}(\Delta_j, Y)|}{d^{j+2}}$ when $d \ge 2$ and
$1 \le r \le d$ (`banaxialextension.tex` line 459). -/
theorem summable_log_projCard_div_pow {d r : ℕ} {A : Type*} [Finite A]
    (hd : 2 ≤ d) (hr : 1 ≤ r) (Y : Set (FreeMonoid (Fin (d - r)) → A)) :
    Summable (fun j : ℕ ↦
      Real.log (projCard (treeBall (d - r) j) Y) / ((d : ℝ) ^ (j + 2))) :=
  summable_log_div_pow_of_le_pow_card hd hr (fun j ↦ projCard (treeBall (d - r) j) Y)
    (fun j ↦ projCard_le_card_pow (treeBall (d - r) j) Y)

private theorem log_projCard_treeBall_fullTreeAxialExtension {d r : ℕ} {A : Type*} [Finite A]
    (hd : 2 ≤ d) (h : r ≤ d) (X : Fin (d - r) → Set (ℕ → A))
    (hne : (treeAxialProduct X).Nonempty) (n : ℕ) :
    Real.log (projCard (treeBall d n) (fullTreeAxialExtension d r X)) =
      Real.log (projCard (treeBall (d - r) n) (treeAxialProduct X)) +
        (r : ℝ) * (d : ℝ) ^ (n + 1) *
          ∑ j ∈ Finset.range n,
            Real.log (projCard (treeBall (d - r) j) (treeAxialProduct X)) /
              ((d : ℝ) ^ (j + 2)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : ∀ m : ℕ, (projCard (treeBall (d - r) m) (treeAxialProduct X) : ℝ) ≠ 0 := fun m ↦
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_projCard_of_nonempty (treeBall (d - r) m) hne))
  have hpow_ne : ∀ (m e : ℕ),
      ((projCard (treeBall (d - r) m) (treeAxialProduct X) ^ e : ℕ) : ℝ) ≠ 0 := fun m e ↦ by
    rw [Nat.cast_pow]; exact pow_ne_zero e (hpos m)
  rw [projCard_treeBall_fullTreeAxialExtension h X n, Nat.cast_mul, Real.log_mul (hpos n)]
  · congr 1
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow]; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        have hpow : (d : ℝ) ^ (n + 1) = (d : ℝ) ^ (n - j) * (d : ℝ) ^ (j - 1 + 2) := by
          rw [← pow_add]; congr 1; omega
        have hdj_ne : (d : ℝ) ^ (j - 1 + 2) ≠ 0 := pow_ne_zero _ hd_ne
        push_cast; rw [hpow]; field_simp [hdj_ne]
    · intro j _; exact hpow_ne (j - 1) (r * d ^ (n - j))
  · rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpow_ne (j - 1) (r * d ^ (n - j))

private theorem tendsto_pow_succ_div_card_treeBall {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (r : ℝ) * (d : ℝ) ^ (n + 1) / ((treeBall d n).card : ℝ))
      atTop (𝓝 ((r : ℝ) * ((d : ℝ) - 1))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hinv_lt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpow : Tendsto (fun n : ℕ ↦ ((d : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hd_pos.le) hinv_lt).comp
      (tendsto_add_atTop_nat 1)
  have hdenom : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((d : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hquot :
      Tendsto (fun n : ℕ ↦ ((r : ℝ) * ((d : ℝ) - 1)) / (1 - ((d : ℝ)⁻¹) ^ (n + 1)))
        atTop (𝓝 ((r : ℝ) * ((d : ℝ) - 1))) := by
    have h0 := (tendsto_const_nhds (x := (r : ℝ) * ((d : ℝ) - 1))).div hdenom one_ne_zero
    rw [div_one] at h0; exact h0
  refine hquot.congr fun n ↦ ?_
  have hcard : ((treeBall d n).card : ℝ) * ((d : ℝ) - 1) = (d : ℝ) ^ (n + 1) - 1 :=
    card_treeBall_mul_sub_one n
  have hdn_ne : (d : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hd_pos.ne'
  have hcard_ne : ((treeBall d n).card : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ n := one_le_pow₀ (by linarith)
    have hle : (d : ℝ) ^ n ≤ ((treeBall d n).card : ℝ) := by
      exact_mod_cast pow_le_card_treeBall d n
    linarith
  have h1 : (1 : ℝ) - ((d : ℝ)⁻¹) ^ (n + 1) = ((d : ℝ) ^ (n + 1) - 1) / (d : ℝ) ^ (n + 1) := by
    rw [inv_pow, sub_div, div_self hdn_ne, one_div]
  rw [h1, ← hcard]; field_simp [hdn_ne, hcard_ne, hd1_pos.ne']

/-- **Theorem 3.1(2) — `HasTreeEntropy` form** (, `banaxialextension.tex`
lines 412, 445--461): for $d \ge 2$, $1 \le r \le d$, and any shift spaces
$X_1, \dots, X_{d-r} \subseteq A^{\mathbb{N}}$ over a finite alphabet $A$ with nonempty tree
axial product, the full $r$-axial extension $E^r \times_{i=1}^{d-r} X_i$ has tree topological
entropy
$$h(E^r \times_{i=1}^{d-r} X_i)
  = r(d - 1) \sum_{j=0}^\infty
      \frac{\log |\mathcal{P}(\Delta_j, \times_{i=1}^{d-r} X_i)|}{d^{j+2}}.$$ -/
theorem hasTreeEntropy_fullTreeAxialExtension {d r : ℕ} {A : Type*} [Finite A]
    (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (X : Fin (d - r) → Set (ℕ → A))
    (hne : (treeAxialProduct X).Nonempty) :
    HasTreeEntropy (fullTreeAxialExtension d r X)
      ((r : ℝ) * ((d : ℝ) - 1) *
        ∑' j : ℕ,
          Real.log (projCard (treeBall (d - r) j) (treeAxialProduct X)) /
            ((d : ℝ) ^ (j + 2))) := by
  rw [hasTreeEntropy_def]
  have hterm1 := tendsto_log_projCard_div_card_treeBall_zero hd hr (treeAxialProduct X)
  have hterm2 :=
    (tendsto_pow_succ_div_card_treeBall hd r).mul
      (summable_log_projCard_div_pow hd hr (treeAxialProduct X)).hasSum.tendsto_sum_nat
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [treeEntropyRatio_def, log_projCard_treeBall_fullTreeAxialExtension hd h X hne n, add_div]
  ring

/-- **Theorem 3.1(2)** (, `banaxialextension.tex` line 412, $0$-indexed series):
$$h(E^r \times_{i=1}^{d-r} X_i)
  = r(d - 1) \sum_{j=0}^\infty
      \frac{\log |\mathcal{P}(\Delta_j, \times_{i=1}^{d-r} X_i)|}{d^{j+2}}.$$ -/
theorem theorem_3_1_part2 {d r : ℕ} {A : Type*} [Finite A]
    (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (X : Fin (d - r) → Set (ℕ → A))
    (hne : (treeAxialProduct X).Nonempty) :
    treeEntropy (fullTreeAxialExtension d r X) =
      (r : ℝ) * ((d : ℝ) - 1) *
        ∑' j : ℕ,
          Real.log (projCard (treeBall (d - r) j) (treeAxialProduct X)) /
            ((d : ℝ) ^ (j + 2)) :=
  (hasTreeEntropy_fullTreeAxialExtension hd hr h X hne).treeEntropy_eq

/-- **Theorem 3.1(2)** (, `banaxialextension.tex` line 412, $1$-indexed series
matching $\sum_{j=1}^\infty \frac{\log |\mathcal{P}(\Delta_{j-1}, \times_{i=1}^{d-r} X_i)|}
{d^{j+1}}$). -/
theorem theorem_3_1_part2_one_indexed {d r : ℕ} {A : Type*} [Finite A]
    (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (X : Fin (d - r) → Set (ℕ → A))
    (hne : (treeAxialProduct X).Nonempty) :
    treeEntropy (fullTreeAxialExtension d r X) =
      (r : ℝ) * ((d : ℝ) - 1) *
        ∑' j : ℕ,
          if j = 0 then 0
          else
            Real.log (projCard (treeBall (d - r) (j - 1)) (treeAxialProduct X)) /
              ((d : ℝ) ^ (j + 1)) := by
  rw [theorem_3_1_part2 hd hr h X hne]
  congr 1
  let f : ℕ → ℝ := fun j ↦
    if j = 0 then 0
    else Real.log (projCard (treeBall (d - r) (j - 1)) (treeAxialProduct X)) / ((d : ℝ) ^ (j + 1))
  have hf : Summable f := by
    rw [← summable_nat_add_iff 1]
    simpa [f] using summable_log_projCard_div_pow hd hr (treeAxialProduct X)
  rw [hf.tsum_eq_zero_add]; simp [f]

/-- Special case $r = d$ of Theorem 3.1(2) (`banaxialextension.tex` line 447):
$h(E^d) = \log |A|$. -/
theorem treeEntropy_fullTreeAxialExtension_self {d : ℕ} {A : Type*} [Finite A] [Nonempty A]
    (hd : 2 ≤ d) (X : Fin (d - d) → Set (ℕ → A)) :
    HasTreeEntropy (fullTreeAxialExtension d d X) (Real.log (Nat.card A)) ∧
      treeEntropy (fullTreeAxialExtension d d X) = Real.log (Nat.card A) := by
  cases nonempty_fintype A; classical
  have hfull : fullTreeAxialExtension d d X = Set.univ := by
    ext t; simp only [fullTreeAxialExtension_def, mem_treeAxialProduct_iff, mem_univ, iff_true]
    intro g i; rw [fullAxialFactors_of_lt X i.2]; exact mem_univ _
  have huniv : ∀ n : ℕ,
      admissibleBlocks (Set.univ : Set (FreeMonoid (Fin d) → A)) (treeBall d n) = Set.univ := by
    intro n; ext p; simp only [mem_admissibleBlocks_iff, mem_univ, true_and, iff_true]
    refine ⟨fun w ↦ if hw : w ∈ treeBall d n then p ⟨w, hw⟩ else Classical.arbitrary A, ?_⟩
    ext w; exact dite_eq_left w.2
  have hratio : treeEntropyRatio (fullTreeAxialExtension d d X) =
      fun _ : ℕ ↦ Real.log (Nat.card A) := by
    ext n
    rw [hfull, treeEntropyRatio_def, projCard_def, huniv, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
      Nat.cast_pow, Real.log_pow]
    have hcard_ne : ((treeBall d n).card : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ n := one_le_pow₀ (by
        have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith)
      have hle : (d : ℝ) ^ n ≤ ((treeBall d n).card : ℝ) := by
        exact_mod_cast pow_le_card_treeBall d n
      linarith
    exact mul_div_cancel_left₀ (Real.log (Fintype.card A)) hcard_ne
  have hhas : HasTreeEntropy (fullTreeAxialExtension d d X) (Real.log (Nat.card A)) := by
    rw [hasTreeEntropy_def, hratio]; exact tendsto_const_nhds
  exact ⟨hhas, hhas.treeEntropy_eq⟩


end Papers.arxiv_2303_13011
