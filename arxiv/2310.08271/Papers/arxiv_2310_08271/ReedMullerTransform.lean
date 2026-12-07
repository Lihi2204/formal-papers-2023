module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v2), https://arxiv.org/abs/2310.08271v2, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2310_08271.Defs

import Mathlib.Algebra.CharP.Frobenius
import TauCeti.Data.Nat.BitIndices

/-!
# Reversed-Polynomial Circulant Bridge and Reed–Muller Syndrome Transform

This module formalizes the reversed-polynomial representation and the recursive Reed–Muller
syndrome transform underlying Section V-A of Yu, Han, Yuan, and Zhang (`arXiv:2310.08271v2`):

1. **Reversed-polynomial representation**: the `ZMod 2`-linear isomorphism
   `revVecToPoly` / `revVecToPolyEquiv` mapping a binary vector $v \in \mathbb{F}_2^m$ to
   $\sum_{i=0}^{m-1} v_i x^{m-1-i} \in \mathbb{R} = \mathbb{F}_2[x]/\langle x^m + 1\rangle$,
   compatibility with `TauCeti.circLift m a *ᵥ v` (`revVecToPoly_circLift_mulVec`), and the
   zero-padded tail embedding `zeroPadTail` linking `truncCirculant m τ τ` to `TauCeti.circLift`
   (`truncCirculant_mulVec_eq_take_circLift`).
2. **Reed–Muller transform matrix $R_k$**: recursive definition `reedMullerMatrix k`, block
   recurrence `reedMullerMatrix_succ_eq_fromBlocks`, bitwise-inclusion closed form
   `reedMullerMatrix_apply`, and involutivity `reedMullerMatrix_mul_self`.
3. **Syndrome polynomial and Lemma 5**: the syndrome
   polynomial `syndromePolyP`, explicit surjective-map polynomial `rmCoeffPoly`, its vanishing,
   power-of-two, and two-term support theorems (`rmCoeffPoly_card_support_eq_two` when
   $b(i) = b(j) = 2$), and the Reed–Muller syndrome decomposition
   `syndromePolyP_eq_reedMuller_transform`.

## Main declarations

* `Papers.arxiv_2310_08271.revVecToPoly`, `Papers.arxiv_2310_08271.revVecToPolyEquiv`,
  `Papers.arxiv_2310_08271.revVecToPoly_circLift_mulVec`,
  `Papers.arxiv_2310_08271.zeroPadTail`,
  `Papers.arxiv_2310_08271.truncCirculant_mulVec_eq_take_circLift`.
* `Papers.arxiv_2310_08271.reedMullerMatrix`,
  `Papers.arxiv_2310_08271.reedMullerMatrix_succ_eq_fromBlocks`,
  `Papers.arxiv_2310_08271.reedMullerMatrix_apply`,
  `Papers.arxiv_2310_08271.reedMullerMatrix_mul_self`,
  `Papers.arxiv_2310_08271.reedMullerMatrix_mulVec_involutive`.
* `Papers.arxiv_2310_08271.syndromePolyP`, `Papers.arxiv_2310_08271.rmCoeffPoly`,
  `Papers.arxiv_2310_08271.rmCoeffPoly_two_pow`,
  `Papers.arxiv_2310_08271.rmCoeffPoly_eq_zero_of_lt_popcount`,
  `Papers.arxiv_2310_08271.rmCoeffPoly_card_support_eq_two`,
  `Papers.arxiv_2310_08271.syndromePolyP_eq_reedMuller_transform`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v2`):
  `\label{eq:24}`, Lemma 5, and the two-term
  coefficient property at `b(i) = 2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Polynomial
open scoped Matrix

/-! ### Reversed-polynomial representation and circulant multiplication -/

/-- Reversed-polynomial `ZMod 2`-linear map sending a binary vector $v \in \mathbb{F}_2^m$ to
$\sum_{i=0}^{m-1} v_i x^{m - 1 - i} \in \mathbb{R} = \mathbb{F}_2[x]/\langle x^m + 1\rangle$. -/
noncomputable def revVecToPoly (m : ℕ) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] TauCeti.BinaryCyclicRing m where
  toFun v := ∑ i : Fin m, v i • TauCeti.binaryCyclicGen m ^ (m - 1 - i.1)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Defining function equality for `revVecToPoly`. -/
theorem revVecToPoly_def (m : ℕ) :
    ⇑(revVecToPoly m) =
      fun v ↦ ∑ i : Fin m, v i • TauCeti.binaryCyclicGen m ^ (m - 1 - i.1) := by rfl

/-- Explicit sum formula for `revVecToPoly`. -/
@[simp, grind =]
theorem revVecToPoly_apply (m : ℕ) (v : Fin m → ZMod 2) :
    revVecToPoly m v = ∑ i : Fin m, v i • TauCeti.binaryCyclicGen m ^ (m - 1 - i.1) := by rfl

private theorem revVecToPoly_eq_binaryCyclicRingEquivFin_symm (m : ℕ) [NeZero m]
    (v : Fin m → ZMod 2) :
    revVecToPoly m v = (TauCeti.binaryCyclicRingEquivFin m).symm (v ∘ Fin.rev) := by
  rw [revVecToPoly_apply, TauCeti.binaryCyclicRingEquivFin_symm_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

/-- `revVecToPoly m` is bijective (`m ≠ 0`). -/
theorem revVecToPoly_bijective (m : ℕ) [NeZero m] : Function.Bijective (revVecToPoly m) := by
  have hcomp : ⇑(revVecToPoly m) =
      ⇑((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) Fin.revPerm).trans
        (TauCeti.binaryCyclicRingEquivFin m).symm) := by
    ext v
    exact revVecToPoly_eq_binaryCyclicRingEquivFin_symm m v
  rw [hcomp]
  exact LinearEquiv.bijective _

/-- Canonical `ZMod 2`-linear equivalence identifying binary vectors `Fin m → ZMod 2` with
$\mathbb{R} = \mathbb{F}_2[x]/\langle x^m + 1\rangle$ via reversed coefficients. -/
noncomputable def revVecToPolyEquiv (m : ℕ) [NeZero m] :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] TauCeti.BinaryCyclicRing m :=
  LinearEquiv.ofBijective (revVecToPoly m) (revVecToPoly_bijective m)

@[simp, grind =]
theorem revVecToPolyEquiv_apply (m : ℕ) [NeZero m] (v : Fin m → ZMod 2) :
    revVecToPolyEquiv m v = revVecToPoly m v := by rfl

@[simp, grind =]
theorem revVecToPolyEquiv_symm_apply (m : ℕ) [NeZero m] (a : TauCeti.BinaryCyclicRing m)
    (i : Fin m) :
    (revVecToPolyEquiv m).symm a i = TauCeti.binaryCyclicRingEquivFin m a (Fin.rev i) := by
  have hinj : revVecToPolyEquiv m ((revVecToPolyEquiv m).symm a) =
      revVecToPolyEquiv m (fun j ↦ TauCeti.binaryCyclicRingEquivFin m a (Fin.rev j)) := by
    rw [LinearEquiv.apply_symm_apply, revVecToPolyEquiv_apply,
      revVecToPoly_eq_binaryCyclicRingEquivFin_symm]
    have hcomp : (fun j : Fin m ↦ TauCeti.binaryCyclicRingEquivFin m a (Fin.rev j)) ∘ Fin.rev =
        TauCeti.binaryCyclicRingEquivFin m a := by
      ext j
      simp
    rw [hcomp, LinearEquiv.symm_apply_apply]
  exact congrFun ((revVecToPolyEquiv m).injective hinj) i

private theorem binaryCyclicGen_pow_mod (m k : ℕ) :
    TauCeti.binaryCyclicGen m ^ (k % m) = TauCeti.binaryCyclicGen m ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, TauCeti.binaryCyclicGen_pow_self, one_pow, one_mul]

private theorem binaryCyclicGen_pow_eq_of_zmod_eq {m a b : ℕ}
    (h : (a : ZMod m) = (b : ZMod m)) :
    TauCeti.binaryCyclicGen m ^ a = TauCeti.binaryCyclicGen m ^ b := by
  have hmod : a % m = b % m := (ZMod.natCast_eq_natCast_iff' a b m).mp h
  rw [← binaryCyclicGen_pow_mod m a, ← binaryCyclicGen_pow_mod m b, hmod]

private theorem circPermMatrix_mulVec_apply (m s : ℕ) [NeZero m]
    (v : Fin m → ZMod 2) (r : Fin m) :
    (TauCeti.circPermMatrix m s *ᵥ v) r = v ⟨(r.1 + s) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  simp only [Matrix.mulVec, dotProduct, TauCeti.circPermMatrix_apply]
  let c₀ : Fin m := ⟨(r.1 + s) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  rw [Finset.sum_eq_single c₀]
  · have hc₀ : c₀.1 % m = (r.1 + s) % m := Nat.mod_eq_of_lt c₀.2
    simp [c₀, hc₀]
  · intro c _ hc
    have hne : c.1 % m ≠ (r.1 + s) % m := by
      rw [Nat.mod_eq_of_lt c.2]
      exact fun heq ↦ hc (Fin.ext heq)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ c₀) hmem

/-- Reversed-polynomial representation intertwines multiplication by a circulant shift matrix
`TauCeti.circPermMatrix m s` with multiplication by $x^s$ in `TauCeti.BinaryCyclicRing m`. -/
theorem revVecToPoly_circPermMatrix_mulVec (m s : ℕ) [NeZero m] (v : Fin m → ZMod 2) :
    revVecToPoly m (TauCeti.circPermMatrix m s *ᵥ v) =
      TauCeti.binaryCyclicGen m ^ s * revVecToPoly m v := by
  rw [revVecToPoly_apply, revVecToPoly_apply, Finset.mul_sum]
  let shiftEquiv : Fin m ≃ Fin m :=
    { toFun := fun r ↦ ⟨(r.1 + s) % m, Nat.mod_lt _ (NeZero.pos m)⟩
      invFun := fun c ↦ ⟨(c.1 + (m - s % m)) % m, Nat.mod_lt _ (NeZero.pos m)⟩
      left_inv := fun r ↦ by
        ext
        have hs : s % m ≤ m := (Nat.mod_lt s (NeZero.pos m)).le
        have hz : (((r.1 + s) % m + (m - s % m) : ℕ) : ZMod m) = (r.1 : ZMod m) := by
          simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub hs, ZMod.natCast_self, zero_sub]
          ring
        have hmod := (ZMod.natCast_eq_natCast_iff' ((r.1 + s) % m + (m - s % m)) r.1 m).mp hz
        rwa [Nat.mod_eq_of_lt r.2] at hmod
      right_inv := fun c ↦ by
        ext
        have hs : s % m ≤ m := (Nat.mod_lt s (NeZero.pos m)).le
        have hz : (((c.1 + (m - s % m)) % m + s : ℕ) : ZMod m) = (c.1 : ZMod m) := by
          simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub hs, ZMod.natCast_self, zero_sub]
          ring
        have hmod := (ZMod.natCast_eq_natCast_iff' ((c.1 + (m - s % m)) % m + s) c.1 m).mp hz
        rwa [Nat.mod_eq_of_lt c.2] at hmod }
  refine Fintype.sum_equiv shiftEquiv _ _ fun r ↦ ?_
  rw [circPermMatrix_mulVec_apply, mul_smul_comm, ← pow_add]
  congr 1
  refine binaryCyclicGen_pow_eq_of_zmod_eq ?_
  have hr1 : 1 ≤ m := NeZero.pos m
  have hr2 : r.1 ≤ m - 1 := Nat.le_sub_one_of_lt r.2
  have hs2 : (r.1 + s) % m ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (NeZero.pos m))
  have hc1 : (shiftEquiv r).1 = (r.1 + s) % m := rfl
  rw [hc1]
  simp only [Nat.cast_add, Nat.cast_sub hr1, Nat.cast_sub hr2, Nat.cast_sub hs2,
    ZMod.natCast_self, Nat.cast_one, ZMod.natCast_mod]
  ring

/-- Reversed-polynomial representation sends circulant matrix-vector multiplication
`TauCeti.circLift m a *ᵥ v` directly to ring multiplication `a * revVecToPoly m v`
(`main_arxiv.tex:1084-1087`). -/
theorem revVecToPoly_circLift_mulVec (m : ℕ) [NeZero m]
    (a : TauCeti.BinaryCyclicRing m) (v : Fin m → ZMod 2) :
    revVecToPoly m (TauCeti.circLift m a *ᵥ v) = a * revVecToPoly m v := by
  conv_lhs => rw [TauCeti.eq_sum_binaryCyclicRingEquivFin a, TauCeti.circLift_sum_fin]
  conv_rhs => rw [TauCeti.eq_sum_binaryCyclicRingEquivFin a]
  rw [Matrix.sum_mulVec, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.smul_mulVec, map_smul, smul_mul_assoc, revVecToPoly_circPermMatrix_mulVec]

/-- Explicit inverse form of `revVecToPoly_circLift_mulVec`: circulant multiplication on vectors
equals the reversed coefficient vector of the product in `TauCeti.BinaryCyclicRing m`. -/
theorem circLift_mulVec_eq_revVecToPoly_symm (m : ℕ) [NeZero m]
    (a : TauCeti.BinaryCyclicRing m) (v : Fin m → ZMod 2) :
    TauCeti.circLift m a *ᵥ v = (revVecToPolyEquiv m).symm (a * revVecToPoly m v) := by
  rw [← revVecToPoly_circLift_mulVec m a v, ← revVecToPolyEquiv_apply,
    LinearEquiv.symm_apply_apply]

/-- Zero-padding a vector $x \in \mathbb{F}_2^{m - \tau}$ by $\tau$ trailing zeros to form
$\mathbf{x}^* = (\mathbf{x}, 0, \dots, 0) \in \mathbb{F}_2^m$ (`main_arxiv.tex:1070`). -/
def zeroPadTail (m τ : ℕ) (x : Fin (m - τ) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ if h : i.1 < m - τ then x ⟨i.1, h⟩ else 0

/-- Defining function equality for `zeroPadTail`. -/
theorem zeroPadTail_def (m τ : ℕ) (x : Fin (m - τ) → ZMod 2) :
    zeroPadTail m τ x = fun i ↦ if h : i.1 < m - τ then x ⟨i.1, h⟩ else 0 := by rfl

@[simp, grind =]
theorem zeroPadTail_apply_lt {m τ : ℕ} (x : Fin (m - τ) → ZMod 2) {i : Fin m}
    (hi : i.1 < m - τ) :
    zeroPadTail m τ x i = x ⟨i.1, hi⟩ := by
  simp [zeroPadTail, hi]

@[simp, grind =]
theorem zeroPadTail_apply_ge {m τ : ℕ} (x : Fin (m - τ) → ZMod 2) {i : Fin m}
    (hi : m - τ ≤ i.1) :
    zeroPadTail m τ x i = 0 := by
  have hnot : ¬ i.1 < m - τ := not_lt.mpr hi
  simp [zeroPadTail, hnot]

/-- Multiplying a truncated circulant `truncCirculant m τ τ a` by $x \in \mathbb{F}_2^{m-\tau}$
equals taking the first $m - \tau$ entries of `TauCeti.circLift m a *ᵥ zeroPadTail m τ x`
(`main_arxiv.tex:1071`). -/
theorem truncCirculant_mulVec_eq_take_circLift (m τ : ℕ)
    (a : TauCeti.BinaryCyclicRing m) (x : Fin (m - τ) → ZMod 2) (i : Fin (m - τ)) :
    (truncCirculant m τ τ a *ᵥ x) i =
      (TauCeti.circLift m a *ᵥ zeroPadTail m τ x) ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le m τ)⟩ := by
  simp only [Matrix.mulVec, dotProduct, truncCirculant_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun c ↦ c.1 < m - τ)]
  have hzero : (∑ c ∈ (Finset.univ : Finset (Fin m)).filter (fun c ↦ ¬ c.1 < m - τ),
      TauCeti.circLift m a ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le m τ)⟩ c *
        zeroPadTail m τ x c) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [zeroPadTail_apply_ge x (not_lt.mp (Finset.mem_filter.mp hc).2), mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (j : Fin (m - τ)) _ ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le m τ)⟩)
    ?_ ?_ ?_ ?_
  · intro j _
    simp [j.2]
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro c hc
    have hlt : c.1 < m - τ := (Finset.mem_filter.mp hc).2
    exact ⟨⟨c.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rw [zeroPadTail_apply_lt x j.2]

/-- Factoring out $\mathcal{A}_{0,0}(a)$ in a sum of truncated circulant multiplications
`\sum_j \mathcal{A}_{\tau,\tau}(a \cdot b_j) x_j` via `revVecToPoly`. -/
theorem sum_truncCirculant_mul_mulVec_eq_take_circLift {m τ : ℕ} [NeZero m] {ι : Type*}
    (s : Finset ι) (a : TauCeti.BinaryCyclicRing m) (b : ι → TauCeti.BinaryCyclicRing m)
    (x : ι → Fin (m - τ) → ZMod 2) (r : Fin (m - τ)) :
    (∑ j ∈ s, truncCirculant m τ τ (a * b j) *ᵥ x j) r =
      (TauCeti.circLift m a *ᵥ
        (revVecToPolyEquiv m).symm
          (∑ j ∈ s, b j * revVecToPoly m (zeroPadTail m τ (x j))))
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩ := by
  simp only [Finset.sum_apply]
  have hterm : ∀ j ∈ s, (truncCirculant m τ τ (a * b j) *ᵥ x j) r =
      (TauCeti.circLift m a *ᵥ
        (revVecToPolyEquiv m).symm (b j * revVecToPoly m (zeroPadTail m τ (x j))))
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le m τ)⟩ := by
    intro j _
    rw [truncCirculant_mulVec_eq_take_circLift, map_mul, ← Matrix.mulVec_mulVec,
      circLift_mulVec_eq_revVecToPoly_symm m (b j)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_apply, ← Matrix.mulVec_sum, map_sum]

/-! ### Recursive Reed–Muller transform matrix $R_k$ -/

/-- The $2^k \times 2^k$ binary Reed–Muller transform matrix $R_k$, defined recursively by
$R_0 = (1)$ and $R_{k+1} = \begin{pmatrix} R_k & R_k \\ 0 & R_k \end{pmatrix}$
(`main_arxiv.tex:1102-1111`). -/
def reedMullerMatrix : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2)
  | 0 => 1
  | k + 1 => Matrix.of fun r c ↦
      if hr : r.1 < 2 ^ k then
        if hc : c.1 < 2 ^ k then
          reedMullerMatrix k ⟨r.1, hr⟩ ⟨c.1, hc⟩
        else
          reedMullerMatrix k ⟨r.1, hr⟩ ⟨c.1 - 2 ^ k, by rw [pow_succ'] at c; omega⟩
      else
        if _ : c.1 < 2 ^ k then
          0
        else
          reedMullerMatrix k ⟨r.1 - 2 ^ k, by rw [pow_succ'] at r; omega⟩
            ⟨c.1 - 2 ^ k, by rw [pow_succ'] at c; omega⟩

/-- Base case $R_0 = (1)$ for `reedMullerMatrix`. -/
@[simp]
theorem reedMullerMatrix_zero : reedMullerMatrix 0 = 1 := by rfl

/-- Block-matrix recurrence $R_{k+1} = \begin{pmatrix} R_k & R_k \\ 0 & R_k \end{pmatrix}$
for `reedMullerMatrix` (`main_arxiv.tex:1104-1111`). -/
theorem reedMullerMatrix_succ_eq_fromBlocks (k : ℕ) :
    let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
      finSumFinEquiv.trans (finCongr (by rw [pow_succ', two_mul]))
    reedMullerMatrix (k + 1) =
      Matrix.reindex e e
        (Matrix.fromBlocks (reedMullerMatrix k) (reedMullerMatrix k) 0 (reedMullerMatrix k)) := by
  intro e
  ext r c
  obtain ⟨r', rfl⟩ := e.surjective r
  obtain ⟨c', rfl⟩ := e.surjective c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  have h_inl : ∀ i : Fin (2 ^ k), (e (Sum.inl i)).1 = i.1 := fun _ ↦ rfl
  have h_inr : ∀ i : Fin (2 ^ k), (e (Sum.inr i)).1 = 2 ^ k + i.1 := fun _ ↦ rfl
  rcases r' with r' | r' <;> rcases c' with c' | c'
  · simp [reedMullerMatrix, h_inl, r'.2, c'.2]
  · simp [reedMullerMatrix, h_inl, h_inr, r'.2, Nat.not_lt.mpr (Nat.le_add_right (2 ^ k) c'.1)]
  · simp [reedMullerMatrix, h_inl, h_inr, c'.2, Nat.not_lt.mpr (Nat.le_add_right (2 ^ k) r'.1)]
  · simp [reedMullerMatrix, h_inr, Nat.not_lt.mpr (Nat.le_add_right (2 ^ k) r'.1),
      Nat.not_lt.mpr (Nat.le_add_right (2 ^ k) c'.1)]

/-- Bitwise conjunction characterization `j &&& t = j` agrees with binary support inclusion
`Finset.equivBitIndices j ⊆ Finset.equivBitIndices t`. -/
theorem land_eq_left_iff_equivBitIndices_subset {a b : ℕ} :
    a &&& b = a ↔ Finset.equivBitIndices a ⊆ Finset.equivBitIndices b := by
  rw [← Finset.equivBitIndices.injective.eq_iff, Finset.equivBitIndices_land,
    Finset.inter_eq_left]

private theorem equivBitIndices_two_pow (t : ℕ) : Finset.equivBitIndices (2 ^ t) = {t} := by
  apply Finset.equivBitIndices.symm.injective
  simp [Finset.equivBitIndices_symm_apply]

private theorem notMem_equivBitIndices_of_lt {a k : ℕ} (ha : a < 2 ^ k) :
    k ∉ Finset.equivBitIndices a := by
  intro hmem
  have hle : 2 ^ k ≤ ∑ s ∈ Finset.equivBitIndices a, 2 ^ s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  have hsum : (∑ s ∈ Finset.equivBitIndices a, 2 ^ s) = a := by
    change Finset.equivBitIndices.symm (Finset.equivBitIndices a) = a
    exact Finset.equivBitIndices.symm_apply_apply a
  omega

private theorem equivBitIndices_add_two_pow {a k : ℕ} (ha : a < 2 ^ k) :
    Finset.equivBitIndices (a + 2 ^ k) = Finset.equivBitIndices a ∪ {k} := by
  have hk_not : k ∉ Finset.equivBitIndices a := notMem_equivBitIndices_of_lt ha
  have hdisj : Disjoint (Finset.equivBitIndices a) (Finset.equivBitIndices (2 ^ k)) := by
    rw [equivBitIndices_two_pow]
    exact Finset.disjoint_singleton_right.mpr hk_not
  have hland : a &&& 2 ^ k = 0 := Nat.disjoint_equivBitIndices_iff.mp hdisj
  rw [Nat.add_eq_lor_iff.mpr hland, Finset.equivBitIndices_lor, equivBitIndices_two_pow]

/-- Bitwise-support inclusion entry formula for `reedMullerMatrix`:
$(R_k)_{j,t} = 1$ iff $\mathrm{bits}(j) \subseteq \mathrm{bits}(t)$. -/
theorem reedMullerMatrix_apply_iff_subset (k : ℕ) (j t : Fin (2 ^ k)) :
    reedMullerMatrix k j t =
      if Finset.equivBitIndices j.1 ⊆ Finset.equivBitIndices t.1 then 1 else 0 := by
  induction k with
  | zero =>
    have hj : j = 0 := Fin.ext (by omega)
    have ht : t = 0 := Fin.ext (by omega)
    subst hj ht
    simp
  | succ k ih =>
    change (if hj : j.1 < 2 ^ k then
        if ht : t.1 < 2 ^ k then
          reedMullerMatrix k ⟨j.1, hj⟩ ⟨t.1, ht⟩
        else
          reedMullerMatrix k ⟨j.1, hj⟩ ⟨t.1 - 2 ^ k, by rw [pow_succ'] at t; omega⟩
      else
        if _ : t.1 < 2 ^ k then
          0
        else
          reedMullerMatrix k ⟨j.1 - 2 ^ k, by rw [pow_succ'] at j; omega⟩
            ⟨t.1 - 2 ^ k, by rw [pow_succ'] at t; omega⟩) =
      if Finset.equivBitIndices j.1 ⊆ Finset.equivBitIndices t.1 then 1 else 0
    by_cases hj : j.1 < 2 ^ k <;> by_cases ht : t.1 < 2 ^ k
    · simp only [hj, ht, ↓reduceDIte]
      exact ih ⟨j.1, hj⟩ ⟨t.1, ht⟩
    · simp only [hj, ht, ↓reduceDIte]
      rw [ih ⟨j.1, hj⟩ ⟨t.1 - 2 ^ k, by rw [pow_succ'] at t; omega⟩]
      have ht' : t.1 - 2 ^ k < 2 ^ k := by rw [pow_succ'] at t; omega
      have hBt : Finset.equivBitIndices t.1 = Finset.equivBitIndices (t.1 - 2 ^ k) ∪ {k} := by
        conv_lhs => rw [show t.1 = (t.1 - 2 ^ k) + 2 ^ k by omega]
        rw [equivBitIndices_add_two_pow ht']
      have hk_not : k ∉ Finset.equivBitIndices j.1 := notMem_equivBitIndices_of_lt hj
      have hiff : Finset.equivBitIndices j.1 ⊆ Finset.equivBitIndices (t.1 - 2 ^ k) ↔
          Finset.equivBitIndices j.1 ⊆ Finset.equivBitIndices t.1 := by
        rw [hBt]
        constructor
        · exact fun h ↦ h.trans Finset.subset_union_left
        · intro h x hx
          rcases Finset.mem_union.mp (h hx) with hx' | hx'
          · exact hx'
          · exfalso
            rw [Finset.mem_singleton] at hx'
            exact hk_not (hx' ▸ hx)
      exact if_congr hiff rfl rfl
    · simp only [hj, ht, ↓reduceDIte]
      have hj' : j.1 - 2 ^ k < 2 ^ k := by rw [pow_succ'] at j; omega
      have hk_j : k ∈ Finset.equivBitIndices j.1 := by
        conv_lhs => rw [show j.1 = (j.1 - 2 ^ k) + 2 ^ k by omega]
        rw [equivBitIndices_add_two_pow hj']
        exact Finset.mem_union_right _ (Finset.mem_singleton_self k)
      have hk_not : k ∉ Finset.equivBitIndices t.1 := notMem_equivBitIndices_of_lt ht
      have hnsub : ¬ Finset.equivBitIndices j.1 ⊆ Finset.equivBitIndices t.1 :=
        fun h ↦ hk_not (h hk_j)
      simp only [hnsub, ↓reduceIte]
    · simp only [hj, ht, ↓reduceDIte]
      rw [ih ⟨j.1 - 2 ^ k, by rw [pow_succ'] at j; omega⟩
        ⟨t.1 - 2 ^ k, by rw [pow_succ'] at t; omega⟩]
      have hj' : j.1 - 2 ^ k < 2 ^ k := by rw [pow_succ'] at j; omega
      have ht' : t.1 - 2 ^ k < 2 ^ k := by rw [pow_succ'] at t; omega
      have hBj : Finset.equivBitIndices j.1 = Finset.equivBitIndices (j.1 - 2 ^ k) ∪ {k} := by
        conv_lhs => rw [show j.1 = (j.1 - 2 ^ k) + 2 ^ k by omega]
        rw [equivBitIndices_add_two_pow hj']
      have hBt : Finset.equivBitIndices t.1 = Finset.equivBitIndices (t.1 - 2 ^ k) ∪ {k} := by
        conv_lhs => rw [show t.1 = (t.1 - 2 ^ k) + 2 ^ k by omega]
        rw [equivBitIndices_add_two_pow ht']
      have hkj_not : k ∉ Finset.equivBitIndices (j.1 - 2 ^ k) := notMem_equivBitIndices_of_lt hj'
      have hiff : Finset.equivBitIndices (j.1 - 2 ^ k) ⊆ Finset.equivBitIndices (t.1 - 2 ^ k) ↔
          Finset.equivBitIndices j.1 ⊆ Finset.equivBitIndices t.1 := by
        rw [hBj, hBt]
        constructor
        · exact fun h ↦ Finset.union_subset_union_left h
        · intro h x hx
          rcases Finset.mem_union.mp (h (Finset.mem_union_left _ hx)) with hx' | hx'
          · exact hx'
          · exfalso
            rw [Finset.mem_singleton] at hx'
            exact hkj_not (hx' ▸ hx)
      exact if_congr hiff rfl rfl

/-- Closed-form entry formula for the Reed–Muller transform matrix:
$(R_k)_{j,t} = 1$ iff $j \mathbin{\&} t = j$. -/
theorem reedMullerMatrix_apply (k : ℕ) (j t : Fin (2 ^ k)) :
    reedMullerMatrix k j t = if j.1 &&& t.1 = j.1 then 1 else 0 := by
  rw [reedMullerMatrix_apply_iff_subset]
  exact if_congr land_eq_left_iff_equivBitIndices_subset.symm rfl rfl

/-- Over $\mathbb{F}_2$, the Reed–Muller transform matrix $R_k$ is involutive:
$R_k^2 = I_{2^k}$. -/
@[simp]
theorem reedMullerMatrix_mul_self (k : ℕ) : reedMullerMatrix k * reedMullerMatrix k = 1 := by
  induction k with
  | zero =>
    rw [reedMullerMatrix_zero, mul_one]
  | succ k ih =>
    let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
      finSumFinEquiv.trans (finCongr (by rw [pow_succ', two_mul]))
    let B := Matrix.fromBlocks (reedMullerMatrix k) (reedMullerMatrix k) 0 (reedMullerMatrix k)
    have hrec : reedMullerMatrix (k + 1) = Matrix.reindex e e B :=
      reedMullerMatrix_succ_eq_fromBlocks k
    rw [hrec]
    change B.submatrix e.symm e.symm * B.submatrix e.symm e.symm = 1
    rw [Matrix.submatrix_mul_equiv]
    have hB : B * B = 1 := by
      dsimp only [B]
      rw [Matrix.fromBlocks_multiply]
      simp only [mul_zero, zero_mul, add_zero, zero_add, ih]
      have htwo : (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2)) + 1 = 0 := by
        ext r c
        simp [CharTwo.add_self_eq_zero]
      rw [htwo, ← Matrix.fromBlocks_one]
    change Matrix.reindex e e (B * B) = 1
    rw [hB]
    ext r c
    simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]

/-- Iterated Reed–Muller transform recovers the input vector over $\mathbb{F}_2$. -/
theorem reedMullerMatrix_mulVec_mulVec (k : ℕ) (x : Fin (2 ^ k) → ZMod 2) :
    reedMullerMatrix k *ᵥ (reedMullerMatrix k *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, reedMullerMatrix_mul_self, Matrix.one_mulVec]

/-- Involutivity of `reedMullerMatrix k *ᵥ ·` over `ZMod 2`:
$y = R_k x \iff x = R_k y$. -/
theorem reedMullerMatrix_mulVec_involutive (k : ℕ) (x y : Fin (2 ^ k) → ZMod 2) :
    y = reedMullerMatrix k *ᵥ x ↔ x = reedMullerMatrix k *ᵥ y :=
  ⟨fun h ↦ by rw [h, reedMullerMatrix_mulVec_mulVec],
   fun h ↦ by rw [h, reedMullerMatrix_mulVec_mulVec]⟩

/-- Entrywise expansion of `(reedMullerMatrix k).map (algebraMap (ZMod 2) R) *ᵥ x`. -/
theorem reedMullerMatrix_map_mulVec_apply (k : ℕ) {R : Type*} [Semiring R] [Algebra (ZMod 2) R]
    (x : Fin (2 ^ k) → R) (r : Fin (2 ^ k)) :
    ((reedMullerMatrix k).map (algebraMap (ZMod 2) R) *ᵥ x) r =
      ∑ c : Fin (2 ^ k), reedMullerMatrix k r c • x c := by
  simp [Matrix.mulVec, dotProduct, Algebra.smul_def]

/-- Over any `ZMod 2`-algebra `R`, the mapped Reed–Muller matrix squares to `1`. -/
@[simp]
theorem reedMullerMatrix_map_mul_self (k : ℕ) (R : Type*) [Semiring R] [Algebra (ZMod 2) R] :
    (reedMullerMatrix k).map (algebraMap (ZMod 2) R) *
      (reedMullerMatrix k).map (algebraMap (ZMod 2) R) = 1 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.map_apply]
  have hsum : (∑ s : Fin (2 ^ k),
      algebraMap (ZMod 2) R (reedMullerMatrix k r s) *
        algebraMap (ZMod 2) R (reedMullerMatrix k s c)) =
      algebraMap (ZMod 2) R ((reedMullerMatrix k * reedMullerMatrix k) r c) := by
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul]
  rw [hsum, reedMullerMatrix_mul_self]
  by_cases hrc : r = c
  · subst hrc; simp
  · simp [hrc]

/-- Involutivity of the Reed–Muller transform over any `ZMod 2`-algebra `R`:
$y = R_k x \iff x = R_k y$. -/
theorem reedMullerMatrix_map_mulVec_involutive (k : ℕ) {R : Type*} [Semiring R]
    [Algebra (ZMod 2) R] (x y : Fin (2 ^ k) → R) :
    y = (reedMullerMatrix k).map (algebraMap (ZMod 2) R) *ᵥ x ↔
      x = (reedMullerMatrix k).map (algebraMap (ZMod 2) R) *ᵥ y := by
  constructor <;> intro h <;>
    rw [h, Matrix.mulVec_mulVec, reedMullerMatrix_map_mul_self, Matrix.one_mulVec]

/-! ### Syndrome polynomial $P(i, \{\mathbf{x}_j^*(x)\})$ and Lemma 5 -/

/-- Syndrome polynomial $P(i, \{\mathbf{x}_j^*(x)\}_{j=0}^{2^{n_0}-1}) =
\sum_{j=0}^{2^{n_0}-1} (h_j')^i \cdot \mathbf{x}_j^*(x)$ over `TauCeti.BinaryCyclicRing m`. -/
noncomputable def syndromePolyP (m n₀ i : ℕ)
    (x : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m) : TauCeti.BinaryCyclicRing m :=
  ∑ j : Fin (2 ^ n₀),
    Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (binarySubsetPoly j.1 ^ i) *
      x j

/-- Defining sum formula for `syndromePolyP`. -/
theorem syndromePolyP_def (m n₀ i : ℕ)
    (x : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m) :
    syndromePolyP m n₀ i x =
      ∑ j : Fin (2 ^ n₀),
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
          (binarySubsetPoly j.1 ^ i) * x j := by rfl

/-- Explicit coefficient polynomial $f(i, j) \in \mathbb{F}_2[x]$ in Lemma 5,
defined as the sum of monomials $x^{\sum_{s \in \mathrm{bits}(i)} 2^s \varphi(s)}$ over all
surjections $\varphi : \mathrm{bits}(i) \twoheadrightarrow \mathrm{bits}(j)$. -/
noncomputable def rmCoeffPoly (i j : ℕ) : (ZMod 2)[X] :=
  ∑ φ : {φ : Finset.equivBitIndices i → Finset.equivBitIndices j // Function.Surjective φ},
    X ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ.1 s).1)

/-- Defining formula for `rmCoeffPoly`. -/
theorem rmCoeffPoly_def (i j : ℕ) :
    rmCoeffPoly i j =
      ∑ φ : {φ : Finset.equivBitIndices i → Finset.equivBitIndices j // Function.Surjective φ},
        X ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ.1 s).1) := by rfl

@[simp]
theorem rmCoeffPoly_zero_left (j : ℕ) : rmCoeffPoly 0 j = if j = 0 then 1 else 0 := by
  rw [rmCoeffPoly_def]
  have hI : Finset.equivBitIndices 0 = ∅ := by simp
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    have huniq : Unique
        {φ : Finset.equivBitIndices 0 → Finset.equivBitIndices 0 // Function.Surjective φ} :=
      { default := ⟨fun x ↦ x, Function.surjective_id⟩
        uniq := fun φ ↦ by
          ext s
          exact absurd (by simpa [hI] using s.2) (Finset.notMem_empty s.1) }
    rw [Fintype.sum_unique]
    have hsum0 : (∑ s : Finset.equivBitIndices 0,
        2 ^ s.1 * (huniq.default.1 s).1) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      exact absurd (by simpa [hI] using s.2) (Finset.notMem_empty s.1)
    rw [hsum0, pow_zero]
  · simp only [hj, ↓reduceIte]
    have hne : (Finset.equivBitIndices j).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hj (Finset.equivBitIndices.injective (hempty.trans hI.symm))
    obtain ⟨b, hb⟩ := hne
    have hempty : IsEmpty
        {φ : Finset.equivBitIndices 0 → Finset.equivBitIndices j // Function.Surjective φ} :=
      ⟨fun φ ↦ by
        obtain ⟨s, _⟩ := φ.2 ⟨b, hb⟩
        exact Finset.notMem_empty s.1 (by simpa [hI] using s.2)⟩
    exact Fintype.sum_empty _

@[simp]
theorem rmCoeffPoly_zero_right {i : ℕ} (hi : 0 < i) : rmCoeffPoly i 0 = 0 := by
  rw [rmCoeffPoly_def]
  have hI : (Finset.equivBitIndices i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h0 : i = 0 := Finset.equivBitIndices.injective (by simpa using hempty)
    omega
  obtain ⟨s₀, hs₀⟩ := hI
  have hempty : IsEmpty
      {φ : Finset.equivBitIndices i → Finset.equivBitIndices 0 // Function.Surjective φ} :=
    ⟨fun φ ↦ Finset.notMem_empty (φ.1 ⟨s₀, hs₀⟩).1 (by simpa using (φ.1 ⟨s₀, hs₀⟩).2)⟩
  exact Fintype.sum_empty _

/-- When $i > 0$ and $j = 2^t$, `rmCoeffPoly i (2 ^ t)` simplifies to the monomial $x^{i t}$
(`main_arxiv.tex:1119`). -/
theorem rmCoeffPoly_two_pow {i : ℕ} (hi : 0 < i) (t : ℕ) :
    rmCoeffPoly i (2 ^ t) = X ^ (i * t) := by
  rw [rmCoeffPoly_def]
  have hB : Finset.equivBitIndices (2 ^ t) = {t} := equivBitIndices_two_pow t
  have htB : t ∈ Finset.equivBitIndices (2 ^ t) := by simp [hB]
  have hI : (Finset.equivBitIndices i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h0 : i = 0 := Finset.equivBitIndices.injective (by simpa using hempty)
    omega
  obtain ⟨s₀, hs₀⟩ := hI
  have hB_uniq : ∀ b : Finset.equivBitIndices (2 ^ t), b = ⟨t, htB⟩ := fun b ↦ by
    ext
    simpa [hB] using b.2
  let huniq : Unique
      {φ : Finset.equivBitIndices i → Finset.equivBitIndices (2 ^ t) //
        Function.Surjective φ} :=
    { default := ⟨fun _ ↦ ⟨t, htB⟩, fun b ↦ ⟨⟨s₀, hs₀⟩, (hB_uniq b).symm⟩⟩
      uniq := fun φ ↦ by
        ext s
        rw [hB_uniq (φ.1 s)] }
  rw [Fintype.sum_unique]
  have hexp : (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (huniq.default.1 s).1) = i * t := by
    have h1 : (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (huniq.default.1 s).1) =
        ∑ s ∈ Finset.equivBitIndices i, 2 ^ s * t := by
      rw [← Finset.sum_coe_sort (Finset.equivBitIndices i)]
      rfl
    rw [h1, ← Finset.sum_mul]
    have hsum : (∑ s ∈ Finset.equivBitIndices i, 2 ^ s) = i := by
      change Finset.equivBitIndices.symm (Finset.equivBitIndices i) = i
      exact Finset.equivBitIndices.symm_apply_apply i
    rw [hsum]
  rw [hexp]

/-- Whenever $b(i) < b(j)$, no surjection $\mathrm{bits}(i) \twoheadrightarrow \mathrm{bits}(j)$
exists, so `rmCoeffPoly i j = 0`. -/
theorem rmCoeffPoly_eq_zero_of_lt_popcount {i j : ℕ} (hij : i.popcount < j.popcount) :
    rmCoeffPoly i j = 0 := by
  rw [rmCoeffPoly_def]
  have hempty : IsEmpty
      {φ : Finset.equivBitIndices i → Finset.equivBitIndices j // Function.Surjective φ} := by
    refine ⟨fun φ ↦ ?_⟩
    have hle := Fintype.card_le_of_surjective φ.1 φ.2
    simp only [Fintype.card_coe, ← Nat.popcount_def] at hle
    omega
  exact Fintype.sum_empty _

/-- When $b(i) = 2$ and $b(j) = 2$, `rmCoeffPoly i j` is a sum of two distinct monomials
$x^{e_1} + x^{e_2}$ with $e_1 \ne e_2$ (`main_arxiv.tex:1124`). -/
theorem rmCoeffPoly_eq_X_pow_add_X_pow_of_popcount_eq_two {i j : ℕ}
    (hi : i.popcount = 2) (hj : j.popcount = 2) :
    ∃ e₁ e₂ : ℕ, e₁ ≠ e₂ ∧ rmCoeffPoly i j = X ^ e₁ + X ^ e₂ := by
  rw [Nat.popcount_def] at hi hj
  obtain ⟨a₁, a₂, ha, hI_eq⟩ := Finset.card_eq_two.mp hi
  obtain ⟨b₁, b₂, hb, hB_eq⟩ := Finset.card_eq_two.mp hj
  have hI_ord : ∃ s₁ s₂ : ℕ, s₁ < s₂ ∧ Finset.equivBitIndices i = {s₁, s₂} := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨a₁, a₂, h, hI_eq⟩
    · exact ⟨a₂, a₁, h, by rw [hI_eq, Finset.pair_comm]⟩
  have hB_ord : ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ Finset.equivBitIndices j = {t₁, t₂} := by
    rcases lt_or_gt_of_ne hb with h | h
    · exact ⟨b₁, b₂, h, hB_eq⟩
    · exact ⟨b₂, b₁, h, by rw [hB_eq, Finset.pair_comm]⟩
  obtain ⟨s₁, s₂, hs, hI⟩ := hI_ord
  obtain ⟨t₁, t₂, ht, hB⟩ := hB_ord
  have hs₁ : s₁ ∈ Finset.equivBitIndices i := by simp [hI]
  have hs₂ : s₂ ∈ Finset.equivBitIndices i := by simp [hI]
  have ht₁ : t₁ ∈ Finset.equivBitIndices j := by simp [hB]
  have ht₂ : t₂ ∈ Finset.equivBitIndices j := by simp [hB]
  let φ₁ : Finset.equivBitIndices i → Finset.equivBitIndices j :=
    fun s ↦ if s.1 = s₁ then ⟨t₁, ht₁⟩ else ⟨t₂, ht₂⟩
  let φ₂ : Finset.equivBitIndices i → Finset.equivBitIndices j :=
    fun s ↦ if s.1 = s₁ then ⟨t₂, ht₂⟩ else ⟨t₁, ht₁⟩
  have hsurj₁ : Function.Surjective φ₁ := by
    intro b
    rcases by simpa [hB] using b.2 with hbt | hbt
    · exact ⟨⟨s₁, hs₁⟩, Subtype.ext (by simp [φ₁, hbt])⟩
    · exact ⟨⟨s₂, hs₂⟩, Subtype.ext (by simp [φ₁, hs.ne', hbt])⟩
  have hsurj₂ : Function.Surjective φ₂ := by
    intro b
    rcases by simpa [hB] using b.2 with hbt | hbt
    · exact ⟨⟨s₂, hs₂⟩, Subtype.ext (by simp [φ₂, hs.ne', hbt])⟩
    · exact ⟨⟨s₁, hs₁⟩, Subtype.ext (by simp [φ₂, hbt])⟩
  let σ₁ : {φ : Finset.equivBitIndices i → Finset.equivBitIndices j //
      Function.Surjective φ} := ⟨φ₁, hsurj₁⟩
  let σ₂ : {φ : Finset.equivBitIndices i → Finset.equivBitIndices j //
      Function.Surjective φ} := ⟨φ₂, hsurj₂⟩
  have hσ_ne : σ₁ ≠ σ₂ := by
    intro heq
    have hval := congrArg (fun σ ↦ (σ.1 ⟨s₁, hs₁⟩).1) heq
    simp [σ₁, σ₂, φ₁, φ₂] at hval
    omega
  have huniv : (Finset.univ : Finset {φ : Finset.equivBitIndices i →
      Finset.equivBitIndices j // Function.Surjective φ}) = {σ₁, σ₂} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h1 : (σ.1 ⟨s₁, hs₁⟩).1 = t₁ ∨ (σ.1 ⟨s₁, hs₁⟩).1 = t₂ := by
      simpa [hB] using (σ.1 ⟨s₁, hs₁⟩).2
    have h2 : (σ.1 ⟨s₂, hs₂⟩).1 = t₁ ∨ (σ.1 ⟨s₂, hs₂⟩).1 = t₂ := by
      simpa [hB] using (σ.1 ⟨s₂, hs₂⟩).2
    have hmemI : ∀ s : Finset.equivBitIndices i, s.1 = s₁ ∨ s.1 = s₂ := fun s ↦ by
      simpa [hI] using s.2
    rcases h1 with h1t | h1t <;> rcases h2 with h2t | h2t
    · exfalso
      obtain ⟨s, hs_eq⟩ := σ.2 ⟨t₂, ht₂⟩
      rcases hmemI s with hs_eq1 | hs_eq2
      · have hs_sub : s = ⟨s₁, hs₁⟩ := Subtype.ext hs_eq1
        rw [hs_sub] at hs_eq
        exact ht.ne (h1t ▸ congrArg Subtype.val hs_eq)
      · have hs_sub : s = ⟨s₂, hs₂⟩ := Subtype.ext hs_eq2
        rw [hs_sub] at hs_eq
        exact ht.ne (h2t ▸ congrArg Subtype.val hs_eq)
    · left
      ext s
      rcases hmemI s with hs_eq1 | hs_eq2
      · have hs_sub : s = ⟨s₁, hs₁⟩ := Subtype.ext hs_eq1
        rw [hs_sub, h1t]
        simp [σ₁, φ₁]
      · have hs_sub : s = ⟨s₂, hs₂⟩ := Subtype.ext hs_eq2
        rw [hs_sub, h2t]
        simp [σ₁, φ₁, hs.ne']
    · right
      ext s
      rcases hmemI s with hs_eq1 | hs_eq2
      · have hs_sub : s = ⟨s₁, hs₁⟩ := Subtype.ext hs_eq1
        rw [hs_sub, h1t]
        simp [σ₂, φ₂]
      · have hs_sub : s = ⟨s₂, hs₂⟩ := Subtype.ext hs_eq2
        rw [hs_sub, h2t]
        simp [σ₂, φ₂, hs.ne']
    · exfalso
      obtain ⟨s, hs_eq⟩ := σ.2 ⟨t₁, ht₁⟩
      rcases hmemI s with hs_eq1 | hs_eq2
      · have hs_sub : s = ⟨s₁, hs₁⟩ := Subtype.ext hs_eq1
        rw [hs_sub] at hs_eq
        exact ht.ne' (h1t ▸ congrArg Subtype.val hs_eq)
      · have hs_sub : s = ⟨s₂, hs₂⟩ := Subtype.ext hs_eq2
        rw [hs_sub] at hs_eq
        exact ht.ne' (h2t ▸ congrArg Subtype.val hs_eq)
  have hunivI : (Finset.univ : Finset (Finset.equivBitIndices i)) =
      {⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩} := by
    ext s
    simpa [Subtype.ext_iff, hI] using s.2
  have hs_sub_ne : (⟨s₁, hs₁⟩ : Finset.equivBitIndices i) ≠ ⟨s₂, hs₂⟩ := by
    simp [Subtype.ext_iff, hs.ne]
  have hexp₁ : (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (σ₁.1 s).1) =
      2 ^ s₁ * t₁ + 2 ^ s₂ * t₂ := by
    rw [hunivI, Finset.sum_pair hs_sub_ne]
    simp [σ₁, φ₁, hs.ne']
  have hexp₂ : (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (σ₂.1 s).1) =
      2 ^ s₁ * t₂ + 2 ^ s₂ * t₁ := by
    rw [hunivI, Finset.sum_pair hs_sub_ne]
    simp [σ₂, φ₂, hs.ne']
  have hlt_exp : 2 ^ s₁ * t₂ + 2 ^ s₂ * t₁ < 2 ^ s₁ * t₁ + 2 ^ s₂ * t₂ := by
    have hpow_lt : 2 ^ s₁ < 2 ^ s₂ := Nat.pow_lt_pow_right (by omega) hs
    have hprod : 0 < (2 ^ s₂ - 2 ^ s₁) * (t₂ - t₁) :=
      Nat.mul_pos (Nat.sub_pos_of_lt hpow_lt) (Nat.sub_pos_of_lt ht)
    zify [hpow_lt.le, ht.le] at hprod ⊢
    linarith
  refine ⟨2 ^ s₁ * t₁ + 2 ^ s₂ * t₂, 2 ^ s₁ * t₂ + 2 ^ s₂ * t₁, hlt_exp.ne', ?_⟩
  rw [rmCoeffPoly_def]
  change (∑ σ ∈ (Finset.univ : Finset {φ : Finset.equivBitIndices i →
      Finset.equivBitIndices j // Function.Surjective φ}),
      X ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (σ.1 s).1)) = _
  rw [huniv, Finset.sum_pair hσ_ne, hexp₁, hexp₂]

/-- **Two-term theorem** (`main_arxiv.tex:1124`): when $b(i) = 2$ and $b(j) = 2$, the polynomial
coefficient `rmCoeffPoly i j` contains exactly two nonzero monomial terms. -/
theorem rmCoeffPoly_card_support_eq_two {i j : ℕ} (hi : i.popcount = 2) (hj : j.popcount = 2) :
    (rmCoeffPoly i j).support.card = 2 := by
  obtain ⟨e₁, e₂, hne, heq⟩ := rmCoeffPoly_eq_X_pow_add_X_pow_of_popcount_eq_two hi hj
  rw [heq]
  have hsupp : (X ^ e₁ + X ^ e₂ : (ZMod 2)[X]).support = {e₁, e₂} := by
    ext k
    simp only [Polynomial.mem_support_iff, coeff_add, coeff_X_pow, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hk₁ : k = e₁
    · subst hk₁; simp [hne]
    · by_cases hk₂ : k = e₂
      · subst hk₂; simp [hk₁]
      · simp [hk₁, hk₂]
  rw [hsupp, Finset.card_pair hne]

private theorem sum_X_pow_two_pow (S : Finset ℕ) (s : ℕ) :
    (∑ t ∈ S, (X : (ZMod 2)[X]) ^ t) ^ (2 ^ s) = ∑ t ∈ S, (X : (ZMod 2)[X]) ^ (2 ^ s * t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [zero_pow (Nat.two_pow_pos s).ne']
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow _ _ 2, ih, ← pow_mul,
      mul_comm a (2 ^ s)]

private theorem sum_X_pow_pow_of_subset {i : ℕ} {S B : Finset ℕ} (hSB : S ⊆ B) :
    (∑ t ∈ S, (X : (ZMod 2)[X]) ^ t) ^ i =
      ∑ φ : Finset.equivBitIndices i → B,
        if ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S then
          (X : (ZMod 2)[X]) ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ s).1)
        else 0 := by
  have hi_sum : (∑ s ∈ Finset.equivBitIndices i, 2 ^ s) = i := by
    change Finset.equivBitIndices.symm (Finset.equivBitIndices i) = i
    exact Finset.equivBitIndices.symm_apply_apply i
  calc
    (∑ t ∈ S, (X : (ZMod 2)[X]) ^ t) ^ i
        = (∑ t ∈ S, (X : (ZMod 2)[X]) ^ t) ^ (∑ s ∈ Finset.equivBitIndices i, 2 ^ s) := by
          rw [hi_sum]
    _ = ∏ s : Finset.equivBitIndices i,
          (∑ t ∈ S, (X : (ZMod 2)[X]) ^ t) ^ (2 ^ s.1) := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_coe_sort (Finset.equivBitIndices i)]
    _ = ∏ s : Finset.equivBitIndices i,
          (∑ t : B, if t.1 ∈ S then (X : (ZMod 2)[X]) ^ (2 ^ s.1 * t.1) else 0) := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [sum_X_pow_two_pow, ← Finset.sum_filter]
          refine Finset.sum_bij (fun t ht ↦ (⟨t, hSB ht⟩ : B)) ?_ ?_ ?_ ?_
          · intro t ht
            simp [ht]
          · intro t₁ _ t₂ _ heq
            exact congrArg Subtype.val heq
          · intro b hb
            exact ⟨b.1, (Finset.mem_filter.mp hb).2, Subtype.ext rfl⟩
          · intro t _
            rfl
    _ = ∑ φ : Finset.equivBitIndices i → B,
          ∏ s : Finset.equivBitIndices i,
            if (φ s).1 ∈ S then (X : (ZMod 2)[X]) ^ (2 ^ s.1 * (φ s).1) else 0 := by
          exact Fintype.prod_sum _
    _ = ∑ φ : Finset.equivBitIndices i → B,
          if ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S then
            (X : (ZMod 2)[X]) ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ s).1)
          else 0 := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          by_cases hφ : ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hφ h)]
            rw [← Finset.prod_pow_eq_pow_sum Finset.univ
              (fun s : Finset.equivBitIndices i ↦ 2 ^ s.1 * (φ s).1) (X : (ZMod 2)[X])]
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hφ s) h)]
          · simp only [hφ, ↓reduceIte]
            obtain ⟨s₀, hs₀⟩ := not_forall.mp hφ
            exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])

private theorem sum_powerset_sum_X_pow_eq (i : ℕ) (B : Finset ℕ) :
    (∑ S ∈ B.powerset, (∑ t ∈ S, (X : (ZMod 2)[X]) ^ t) ^ i) =
      ∑ φ : {φ : Finset.equivBitIndices i → B // Function.Surjective φ},
        X ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ.1 s).1) := by
  classical
  have h1 : (∑ S ∈ B.powerset, (∑ t ∈ S, (X : (ZMod 2)[X]) ^ t) ^ i) =
      ∑ φ : Finset.equivBitIndices i → B,
        ((B.powerset.filter fun S ↦ ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S).card : ℕ) •
          (X : (ZMod 2)[X]) ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ s).1) := by
    calc
      (∑ S ∈ B.powerset, (∑ t ∈ S, (X : (ZMod 2)[X]) ^ t) ^ i)
          = ∑ S ∈ B.powerset, ∑ φ : Finset.equivBitIndices i → B,
              if ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S then
                (X : (ZMod 2)[X]) ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ s).1)
              else 0 := Finset.sum_congr rfl fun S hS ↦
            sum_X_pow_pow_of_subset (Finset.mem_powerset.mp hS)
      _ = ∑ φ : Finset.equivBitIndices i → B, ∑ S ∈ B.powerset,
            if ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S then
              (X : (ZMod 2)[X]) ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ s).1)
            else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun φ _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const]
  rw [h1]
  have hcard : ∀ φ : Finset.equivBitIndices i → B,
      (B.powerset.filter fun S ↦ ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S).card =
        2 ^ (B \ (Finset.univ : Finset (Finset.equivBitIndices i)).image
          (fun s ↦ (φ s).1)).card := by
    intro φ
    let Rφ : Finset ℕ :=
      (Finset.univ : Finset (Finset.equivBitIndices i)).image (fun s ↦ (φ s).1)
    have hRφ_sub : Rφ ⊆ B := by
      intro x hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      exact (φ s).2
    have hbij :
        (B.powerset.filter fun S ↦ ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S).card =
          (B \ Rφ).powerset.card := by
      refine Finset.card_nbij' (fun S ↦ S \ Rφ) (fun T ↦ Rφ ∪ T) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl Rφ)
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_powerset, Finset.mem_filter] at hT ⊢
        refine ⟨Finset.union_subset hRφ_sub (hT.trans Finset.sdiff_subset), fun s ↦ ?_⟩
        exact Finset.mem_union_left T (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      · intro S hS
        have hsub : Rφ ⊆ S := by
          intro x hx
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hS).2 s
        exact Finset.union_sdiff_of_subset hsub
      · intro T hT
        have hdisj : Disjoint Rφ T := by
          rw [Finset.disjoint_left]
          intro x hxR hxT
          exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hxT)).2 hxR
        exact Finset.union_sdiff_cancel_left hdisj
    rw [hbij, Finset.card_powerset]
  have hterm : ∀ φ : Finset.equivBitIndices i → B,
      ((B.powerset.filter fun S ↦ ∀ s : Finset.equivBitIndices i, (φ s).1 ∈ S).card : ℕ) •
          (X : (ZMod 2)[X]) ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ s).1) =
        if Function.Surjective φ then
          (X : (ZMod 2)[X]) ^ (∑ s : Finset.equivBitIndices i, 2 ^ s.1 * (φ s).1)
        else 0 := by
    intro φ
    rw [hcard φ]
    by_cases hsurj : Function.Surjective φ
    · have hempty : B \ (Finset.univ : Finset (Finset.equivBitIndices i)).image
          (fun s ↦ (φ s).1) = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro b hb
        obtain ⟨s, hs⟩ := hsurj ⟨b, hb⟩
        exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, congrArg Subtype.val hs⟩
      rw [hempty, Finset.card_empty, pow_zero, one_nsmul,
        ite_eq_left_iff.mpr (fun h ↦ absurd hsurj h)]
    · have hne : (B \ (Finset.univ : Finset (Finset.equivBitIndices i)).image
          (fun s ↦ (φ s).1)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
        intro hsub
        apply hsurj
        intro b
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hsub b.2)
        exact ⟨s, Subtype.ext hs⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsurj), hk, pow_succ, mul_nsmul', two_nsmul,
        CharTwo.add_self_eq_zero, smul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun (φ : {φ : Finset.equivBitIndices i → B // Function.Surjective φ}) _ ↦ φ.1)
    ?_ ?_ ?_ ?_
  · intro φ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.2⟩
  · intro φ₁ _ φ₂ _ heq
    exact Subtype.ext heq
  · intro φ hφ
    exact ⟨⟨φ, (Finset.mem_filter.mp hφ).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

private theorem sum_filter_subset_binarySubsetPoly_pow (n₀ i : ℕ) (j : Fin (2 ^ n₀)) :
    (∑ k : Fin (2 ^ n₀),
      if Finset.equivBitIndices k.1 ⊆ Finset.equivBitIndices j.1 then
        binarySubsetPoly k.1 ^ i
      else 0) = rmCoeffPoly i j.1 := by
  rw [← Finset.sum_filter, rmCoeffPoly_def,
    ← sum_powerset_sum_X_pow_eq i (Finset.equivBitIndices j.1)]
  symm
  refine Finset.sum_bij
    (fun (S : Finset ℕ) hS ↦
      (⟨Finset.equivBitIndices.symm S, by
        have hsub : S ⊆ Finset.equivBitIndices j.1 := Finset.mem_powerset.mp hS
        have hle : Finset.equivBitIndices.symm S ≤ j.1 := by
          rw [Finset.equivBitIndices_symm_apply]
          have hj_eq : j.1 = ∑ t ∈ Finset.equivBitIndices j.1, 2 ^ t := by
            rw [← Finset.equivBitIndices_symm_apply, Finset.equivBitIndices.symm_apply_apply]
          rw [hj_eq]
          exact Finset.sum_le_sum_of_subset hsub
        exact lt_of_le_of_lt hle j.2⟩ : Fin (2 ^ n₀)))
    ?_ ?_ ?_ ?_
  · intro S hS
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.equivBitIndices.apply_symm_apply] using Finset.mem_powerset.mp hS
  · intro S₁ _ S₂ _ heq
    exact Finset.equivBitIndices.symm.injective (congrArg Fin.val heq)
  · intro k hk
    exact ⟨Finset.equivBitIndices k.1,
      Finset.mem_powerset.mpr (Finset.mem_filter.mp hk).2,
      Fin.ext (Finset.equivBitIndices.symm_apply_apply k.1)⟩
  · intro S _
    rw [binarySubsetPoly_def, Finset.equivBitIndices.apply_symm_apply]

/-- Master expansion of `syndromePolyP m n₀ i x` in terms of the Reed–Muller transformed vector
$y = R_{n_0} x$ and the explicit coefficient polynomials `rmCoeffPoly i j`. -/
theorem syndromePolyP_eq_sum_rmCoeffPoly (m n₀ i : ℕ)
    (x : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m) :
    let y := (reedMullerMatrix n₀).map (algebraMap (ZMod 2) (TauCeti.BinaryCyclicRing m)) *ᵥ x
    syndromePolyP m n₀ i x =
      ∑ j : Fin (2 ^ n₀),
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (rmCoeffPoly i j.1) *
          y j := by
  intro y
  have hx : x = (reedMullerMatrix n₀).map
      (algebraMap (ZMod 2) (TauCeti.BinaryCyclicRing m)) *ᵥ y :=
    (reedMullerMatrix_map_mulVec_involutive n₀ x y).mp rfl
  rw [syndromePolyP_def]
  conv_lhs =>
    enter [2, k, 2]
    rw [hx, reedMullerMatrix_map_mulVec_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ k : Fin (2 ^ n₀),
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
          (binarySubsetPoly k.1 ^ i) * (reedMullerMatrix n₀ k j • y j) =
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
          (if Finset.equivBitIndices k.1 ⊆ Finset.equivBitIndices j.1 then
            binarySubsetPoly k.1 ^ i
          else 0) * y j := by
    intro k
    rw [reedMullerMatrix_apply_iff_subset]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_mul, ← map_sum, sum_filter_subset_binarySubsetPoly_pow]

/-- Base case $b(i) = 0$ of Lemma 5: $P(0, \mathbf{x}^*) = \mathbf{y}_0$. -/
theorem syndromePolyP_eq_reedMuller_transform_zero (m n₀ : ℕ)
    (x : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m) :
    let y := (reedMullerMatrix n₀).map (algebraMap (ZMod 2) (TauCeti.BinaryCyclicRing m)) *ᵥ x
    syndromePolyP m n₀ 0 x = y 0 := by
  intro y
  dsimp only [y]
  rw [syndromePolyP_eq_sum_rmCoeffPoly]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ n₀))]
  · simp only [Fin.val_zero, rmCoeffPoly_zero_left, ↓reduceIte, map_one, one_mul]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [rmCoeffPoly_zero_left, hj0]
  · intro hmem
    exact absurd (Finset.mem_univ (0 : Fin (2 ^ n₀))) hmem

/-- Positive case $b(i) \ge 1$ of Lemma 5 indexed over `Fin (2 ^ n₀)`:
$P(i, \mathbf{x}^*) = \sum_{j=0}^{n_0-1} x^{ij} \mathbf{y}_{2^j} +
\sum_{1 < b(j) \le b(i)} f(i,j) \mathbf{y}_j$. -/
theorem syndromePolyP_eq_reedMuller_transform_pos (m n₀ : ℕ) {i : ℕ} (hi : 1 ≤ i.popcount)
    (x : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m) :
    let y := (reedMullerMatrix n₀).map (algebraMap (ZMod 2) (TauCeti.BinaryCyclicRing m)) *ᵥ x
    syndromePolyP m n₀ i x =
      (∑ j : Fin n₀,
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (i * j.1)) *
          y ⟨2 ^ j.1, Nat.pow_lt_pow_right (by omega) j.2⟩) +
      ∑ j ∈ (Finset.univ : Finset (Fin (2 ^ n₀))).filter
          (fun j ↦ 1 < j.1.popcount ∧ j.1.popcount ≤ i.popcount),
        Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (rmCoeffPoly i j.1) *
          y j := by
  intro y
  have hi_pos : 0 < i := Nat.popcount_pos_iff.mp hi
  rw [syndromePolyP_eq_sum_rmCoeffPoly]
  let f : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m := fun j ↦
    Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (rmCoeffPoly i j.1) * y j
  change (∑ j : Fin (2 ^ n₀), f j) = _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 ^ n₀)))
    (fun j ↦ j.1.popcount ≤ i.popcount)]
  have hgt_zero : (∑ j ∈ (Finset.univ : Finset (Fin (2 ^ n₀))).filter
      (fun j ↦ ¬ j.1.popcount ≤ i.popcount), f j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : i.popcount < j.1.popcount := Nat.lt_of_not_le (Finset.mem_filter.mp hj).2
    simp [f, rmCoeffPoly_eq_zero_of_lt_popcount hlt]
  rw [hgt_zero, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin (2 ^ n₀))).filter (fun j ↦ j.1.popcount ≤ i.popcount))
    (fun j ↦ j.1.popcount ≤ 1)]
  have hpart1 : ((Finset.univ : Finset (Fin (2 ^ n₀))).filter
      (fun j ↦ j.1.popcount ≤ i.popcount)).filter (fun j ↦ j.1.popcount ≤ 1) =
      (Finset.univ : Finset (Fin (2 ^ n₀))).filter (fun j ↦ j.1.popcount ≤ 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hi, h⟩⟩
  have hpart2 : ((Finset.univ : Finset (Fin (2 ^ n₀))).filter
      (fun j ↦ j.1.popcount ≤ i.popcount)).filter (fun j ↦ ¬ j.1.popcount ≤ 1) =
      (Finset.univ : Finset (Fin (2 ^ n₀))).filter
        (fun j ↦ 1 < j.1.popcount ∧ j.1.popcount ≤ i.popcount) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_le]
    tauto
  rw [hpart1, hpart2]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin (2 ^ n₀))).filter (fun j ↦ j.1.popcount ≤ 1))
    (fun j ↦ j.1.popcount = 0)]
  have hzero_term : (∑ j ∈ ((Finset.univ : Finset (Fin (2 ^ n₀))).filter
      (fun j ↦ j.1.popcount ≤ 1)).filter (fun j ↦ j.1.popcount = 0), f j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j.1 = 0 := Nat.popcount_eq_zero_iff.mp (Finset.mem_filter.mp hj).2
    simp [f, hj0, rmCoeffPoly_zero_right hi_pos]
  rw [hzero_term, zero_add]
  have hpop1 : ((Finset.univ : Finset (Fin (2 ^ n₀))).filter
      (fun j ↦ j.1.popcount ≤ 1)).filter (fun j ↦ j.1.popcount ≠ 0) =
      (Finset.univ : Finset (Fin (2 ^ n₀))).filter (fun j ↦ j.1.popcount = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hpop1]
  symm
  refine Finset.sum_bij
    (fun (t : Fin n₀) _ ↦ ⟨2 ^ t.1, Nat.pow_lt_pow_right (by omega) t.2⟩) ?_ ?_ ?_ ?_
  · intro t _
    simp [Nat.popcount_two_pow]
  · intro t₁ _ t₂ _ heq
    ext
    exact Nat.pow_right_injective (by omega : 1 < 2) (congrArg Fin.val heq)
  · intro j hj
    obtain ⟨t, ht⟩ := Nat.popcount_eq_one_iff.mp (Finset.mem_filter.mp hj).2
    have ht_lt : t < n₀ :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (ht ▸ j.2)
    exact ⟨⟨t, ht_lt⟩, Finset.mem_univ _, Fin.ext ht.symm⟩
  · intro t _
    dsimp only [f]
    rw [rmCoeffPoly_two_pow hi_pos t.1]

/-- **Lemma 5** (`\label{eq:28}`, `main_arxiv.tex:1100-1128`): Reed–Muller syndrome
decomposition of $P(i, \{\mathbf{x}_j^*(x)\}_{j=0}^{2^{n_0}-1})$ in terms of
$\mathbf{y} = R_{n_0} \mathbf{x}^*$. -/
theorem syndromePolyP_eq_reedMuller_transform (m n₀ i : ℕ)
    (x : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m) :
    let y := (reedMullerMatrix n₀).map (algebraMap (ZMod 2) (TauCeti.BinaryCyclicRing m)) *ᵥ x
    syndromePolyP m n₀ i x =
      if i.popcount = 0 then y 0
      else
        (∑ j : Fin n₀,
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (i * j.1)) *
            y ⟨2 ^ j.1, Nat.pow_lt_pow_right (by omega) j.2⟩) +
        ∑ j ∈ ((Finset.range (2 ^ n₀)).filter
            (fun j ↦ 1 < j.popcount ∧ j.popcount ≤ i.popcount)).attach,
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
            (rmCoeffPoly i j.1) *
            y ⟨j.1, Finset.mem_range.mp (Finset.mem_filter.mp j.2).1⟩ := by
  intro y
  by_cases hi : i.popcount = 0
  · simp only [hi, ↓reduceIte]
    have hi0 : i = 0 := Nat.popcount_eq_zero_iff.mp hi
    subst hi0
    exact syndromePolyP_eq_reedMuller_transform_zero m n₀ x
  · have hi1 : 1 ≤ i.popcount := Nat.one_le_iff_ne_zero.mpr hi
    simp only [hi, ↓reduceIte]
    rw [syndromePolyP_eq_reedMuller_transform_pos m n₀ hi1 x]
    congr 1
    symm
    refine Finset.sum_bij
      (fun (j : {k // k ∈ (Finset.range (2 ^ n₀)).filter
        (fun k ↦ 1 < k.popcount ∧ k.popcount ≤ i.popcount)}) _ ↦
          (⟨j.1, Finset.mem_range.mp (Finset.mem_filter.mp j.2).1⟩ : Fin (2 ^ n₀)))
      ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp j.2).2⟩
    · intro j₁ _ j₂ _ heq
      exact Subtype.ext (congrArg Fin.val heq)
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hj'⟩⟩,
        Finset.mem_attach _ _, Fin.ext rfl⟩
    · intro _ _
      rfl

/-- **Lemma 5** (`\label{eq:28}`, `i ∈ [0, r)` form): Reed–Muller syndrome decomposition for every
row index `i : Fin r`. -/
theorem syndromePolyP_eq_reedMuller_transform_fin (m n₀ r : ℕ)
    (x : Fin (2 ^ n₀) → TauCeti.BinaryCyclicRing m) (i : Fin r) :
    let y := (reedMullerMatrix n₀).map (algebraMap (ZMod 2) (TauCeti.BinaryCyclicRing m)) *ᵥ x
    syndromePolyP m n₀ i.1 x =
      if i.1.popcount = 0 then y 0
      else
        (∑ j : Fin n₀,
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X])) (X ^ (i.1 * j.1)) *
            y ⟨2 ^ j.1, Nat.pow_lt_pow_right (by omega) j.2⟩) +
        ∑ j ∈ ((Finset.range (2 ^ n₀)).filter
            (fun j ↦ 1 < j.popcount ∧ j.popcount ≤ i.1.popcount)).attach,
          Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
            (rmCoeffPoly i.1 j.1) *
            y ⟨j.1, Finset.mem_range.mp (Finset.mem_filter.mp j.2).1⟩ :=
  syndromePolyP_eq_reedMuller_transform m n₀ i.1 x

end Papers.arxiv_2310_08271
