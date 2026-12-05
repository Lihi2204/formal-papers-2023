module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Maria Kosche, Tore Koß,
   Florin Manea, Stefan Siemer, "Longest Common Subsequence with Gap Constraints",
   arXiv:2304.05270, https://arxiv.org/abs/2304.05270. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Heap
public import Papers.arxiv_2304_05270.Defs
import CslibFrontier.Computability.WordRAM.InputArray
import Mathlib.Tactic.Linarith

/-!
# Shared Word-RAM Array, Matrix, and Memory-Frame Helpers

Lightweight array/matrix representation predicates and memory-framing lemmas shared across the
Word-RAM algorithm modules in `Papers.arxiv_2304_05270`.

## Main definitions

* `ArrAt`: contiguous `n`-word array stored at `[base, base + n)`.
* `MatAt`: row-major `m × n` matrix stored at `[base, base + m * n)`.
* `Tensor3At`: row-major `k × m × n` 3D array stored at `[base, base + k * m * n)`.

## Main results

* `matIdx_lt`, `matIdx_inj`, `update_mat_ne`, `modifies_mat_cell`: index injectivity and
  frame preservation for 2D row-major matrices.
* `arrAt_of_modifies`, `matAt_of_modifies`, `tensor3At_of_modifies`: disjoint-block frame
  transfer for 1D, 2D, and 3D arrays.
* `init_mem_at`, `list_foldr_max_ge`: helpers for `Data.init` memory reads and `InputAdmissible`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-- A 1D array `f : ℕ → ℕ` of length `n` stored at `[base, base + n)`. -/
public structure ArrAt (base n : ℕ) (f : ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Entry `i < n` resides at address `base + i`. -/
  get : ∀ i < n, mem (base + i) = f i

/-- A 2D row-major `m × n` matrix `M : ℕ → ℕ → ℕ` stored at `[base, base + m * n)`. -/
public structure MatAt (base m n : ℕ) (M : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Entry `(i, j)` resides at address `base + i * n + j`. -/
  get : ∀ i < m, ∀ j < n, mem (base + i * n + j) = M i j

/-- A 3D row-major `k × m × n` table stored at `[base, base + k * m * n)`. -/
public structure Tensor3At (base k m n : ℕ) (T : ℕ → ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Entry `(t, i, j)` resides at address `base + t * (m * n) + i * n + j`. -/
  get : ∀ t < k, ∀ i < m, ∀ j < n, mem (base + t * (m * n) + i * n + j) = T t i j

/-- Row-major 2D index bound `i * n + j < m * n`. -/
public theorem matIdx_lt {i j m n : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
  nlinarith

/-- Row-major 3D index bound `t * (m * n) + i * n + j < k * (m * n)`. -/
public theorem tensor3Idx_lt {t i j k m n : ℕ} (ht : t < k) (hi : i < m) (hj : j < n) :
    t * (m * n) + i * n + j < k * (m * n) := by
  have h1 : i * n + j < m * n := matIdx_lt hi hj
  have h2 : (t + 1) * (m * n) ≤ k * (m * n) := Nat.mul_le_mul_right (m * n) ht
  nlinarith

/-- Row-major 2D address injectivity. -/
public theorem matIdx_inj {b i₁ j₁ i₂ j₂ n : ℕ} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (h : b + i₁ * n + j₁ = b + i₂ * n + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h0 : i₁ * n + j₁ = i₂ * n + j₂ := by omega
  by_cases hi : i₁ = i₂
  · exact ⟨hi, by subst hi; omega⟩
  · exfalso
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have : (i₁ + 1) * n ≤ i₂ * n := Nat.mul_le_mul_right n hlt
      nlinarith
    · have : (i₂ + 1) * n ≤ i₁ * n := Nat.mul_le_mul_right n hgt
      nlinarith

/-- Updating cell `(i, j)` preserves every distinct cell `(i', j')`. -/
public theorem update_mat_ne {b i j i' j' n val : ℕ} {mem : ℕ → ℕ}
    (hj : j < n) (hj' : j' < n) (hne : i' ≠ i ∨ j' ≠ j) :
    Function.update mem (b + i * n + j) val (b + i' * n + j') = mem (b + i' * n + j') := by
  apply Function.update_of_ne
  intro hEq
  have ⟨h1, h2⟩ := matIdx_inj hj' hj hEq
  rcases hne with hni | hnj
  · exact hni h1
  · exact hnj h2

/-- Updating one cell of a block stays inside the block's footprint. -/
public theorem modifies_block_update {b len off val : ℕ} {mem : ℕ → ℕ} (hoff : off < len) :
    Modifies (Block.mk b len).footprint mem (Function.update mem (b + off) val) := by
  intro a ha
  exact Function.update_of_ne (by simp only [Block.mem_footprint, Block.Owns] at ha; omega) _ _

/-- Updating one cell of a matrix stays inside its `m * n` footprint. -/
public theorem modifies_mat_cell {b m n i j val : ℕ} {mem : ℕ → ℕ} (hi : i < m) (hj : j < n) :
    Modifies (Block.mk b (m * n)).footprint mem (Function.update mem (b + i * n + j) val) := by
  have hlt := matIdx_lt hi hj
  intro a ha
  exact Function.update_of_ne (by simp only [Block.mem_footprint, Block.Owns] at ha; omega) _ _

/-- Disjoint block modification preserves `ArrAt`. -/
public theorem arrAt_of_modifies {b₁ b₂ n len : ℕ} {f : ℕ → ℕ} {m₁ m₂ : ℕ → ℕ}
    (h1 : ArrAt b₁ n f m₁) (hdisj : b₁ + n ≤ b₂ ∨ b₂ + len ≤ b₁)
    (hmod : Modifies (Block.mk b₂ len).footprint m₁ m₂) :
    ArrAt b₁ n f m₂ :=
  ⟨fun i hi ↦ by
    rw [hmod (b₁ + i) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
    exact h1.get i hi⟩

/-- Disjoint block modification preserves `MatAt`. -/
public theorem matAt_of_modifies {b₁ b₂ m n len : ℕ} {M : ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ}
    (h1 : MatAt b₁ m n M m₁) (hdisj : b₁ + m * n ≤ b₂ ∨ b₂ + len ≤ b₁)
    (hmod : Modifies (Block.mk b₂ len).footprint m₁ m₂) :
    MatAt b₁ m n M m₂ :=
  ⟨fun i hi j hj ↦ by
    have hlt := matIdx_lt hi hj
    rw [hmod (b₁ + i * n + j) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
    exact h1.get i hi j hj⟩

/-- Disjoint block modification preserves `Tensor3At`. -/
public theorem tensor3At_of_modifies {b₁ b₂ k m n len : ℕ} {T : ℕ → ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ}
    (h1 : Tensor3At b₁ k m n T m₁) (hdisj : b₁ + k * (m * n) ≤ b₂ ∨ b₂ + len ≤ b₁)
    (hmod : Modifies (Block.mk b₂ len).footprint m₁ m₂) :
    Tensor3At b₁ k m n T m₂ :=
  ⟨fun t ht i hi j hj ↦ by
    have hlt := tensor3Idx_lt ht hi hj
    rw [hmod (b₁ + t * (m * n) + i * n + j) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
    exact h1.get t ht i hi j hj⟩

/-- Transitivity of `Modifies` on the same footprint. -/
public theorem modifies_trans {S : Finset ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h12 : Modifies S m₁ m₂) (h23 : Modifies S m₂ m₃) : Modifies S m₁ m₃ :=
  fun a ha ↦ (h23 a ha).trans (h12 a ha)

/-- Enlarging the modified footprint of a `Modifies` witness. -/
public theorem modifies_mono {b₁ len₁ b₂ len₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : Modifies (Block.mk b₁ len₁).footprint m₁ m₂)
    (hle : b₂ ≤ b₁) (hge : b₁ + len₁ ≤ b₂ + len₂) :
    Modifies (Block.mk b₂ len₂).footprint m₁ m₂ :=
  fun a ha ↦ h a (by simp only [Block.mem_footprint, Block.Owns] at ha ⊢; omega)

/-- Reading an entry from `Data.init (pre ++ rest)` when `k < rest.length`. -/
public theorem init_mem_append_getElem {r : ℕ} (pre rest : List ℕ) {k : ℕ} (hk : k < rest.length) :
    (Data.init (pre ++ rest) : Data r).mem (pre.length + 1 + k) = rest[k] := by
  rw [Data.init_mem_append]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- Zero-initialized memory past `input.length` holds `0` on any `MatAt`. -/
public theorem matAt_zero_init {r b m n : ℕ} {input : List ℕ} (hb : input.length < b) :
    MatAt b m n (fun _ _ ↦ 0) (Data.init input : Data r).mem :=
  ⟨fun _ _ _ _ ↦ Data.init_mem_of_length_lt (by omega)⟩

/-- Zero-initialized memory past `input.length` holds `0` on any `ArrAt`. -/
public theorem arrAt_zero_init {r b n : ℕ} {input : List ℕ} (hb : input.length < b) :
    ArrAt b n (fun _ ↦ 0) (Data.init input : Data r).mem :=
  ⟨fun _ _ ↦ Data.init_mem_of_length_lt (by omega)⟩

/-- Every element of a list `l : List ℕ` is bounded by `l.foldr max 0`. -/
public theorem le_foldr_max (l : List ℕ) {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.mem_cons, List.foldr_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- Length of flattening gap constraints to `[lower, upper]` pairs. -/
public theorem length_flatMap_gc (gc : List GapConstraint) :
    (gc.flatMap fun c ↦ [c.lower, c.upper]).length = 2 * gc.length := by
  induction gc with
  | nil => simp
  | cons c cs ih => simp [ih]; omega

/-- Even index in flattened gap constraints gives `lower`. -/
public theorem flatMap_gc_getElem_even (gc : List GapConstraint) {r : ℕ} (hr : r < gc.length) :
    (gc.flatMap fun c ↦ [c.lower, c.upper])[2 * r]'(by rw [length_flatMap_gc]; omega) =
      gc[r].lower := by
  induction gc generalizing r with
  | nil => simp at hr
  | cons c cs ih =>
    cases r with
    | zero => simp
    | succ r' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        Nat.mul_succ]
      exact ih (by simp at hr; omega)

/-- Odd index in flattened gap constraints gives `upper`. -/
public theorem flatMap_gc_getElem_odd (gc : List GapConstraint) {r : ℕ} (hr : r < gc.length) :
    (gc.flatMap fun c ↦ [c.lower, c.upper])[2 * r + 1]'(by rw [length_flatMap_gc]; omega) =
      gc[r].upper := by
  induction gc generalizing r with
  | nil => simp at hr
  | cons c cs ih =>
    cases r with
    | zero => simp
    | succ r' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        Nat.mul_succ]
      exact ih (by simp at hr; omega)

end Papers.arxiv_2304_05270
