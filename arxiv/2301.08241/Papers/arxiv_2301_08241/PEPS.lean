module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v3), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.GenericWielandt

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Generic Injectivity of 2D Projected Entangled Pair States (PEPS)

This module formalizes the 2D PEPS definitions, string-bond tensor construction, and generic
boundary-to-bulk injectivity theorem in Section 5.2 (Theorem 2, `cor:generic_L_PEPS`) of Yifan Jia
and Ángela Capel, *A generic quantum Wielandt's inequality* (`arXiv:2301.08241v3`), proved under
standard Lean axioms:

- `PEPS2DTensor`, `PEPS2DBdryIdx`, `pepsRectContract`, `pepsRectGamma2D`, `pepsSquareContract`,
  `pepsSquareGamma2D`, `pepsTorusState2D`, `IsNormalPEPS2D`, `pepsInjectivityIndex2D`: rank-5
  translation-invariant 2D PEPS tensors, rectangular and square boundary-to-bulk contraction maps
  `Γ_L`, periodic torus states, normality, and the injectivity index.
- `stringBondTensor2D`, `pepsSquareContract_stringBond_embedGrid`,
  `injective_pepsSquareGamma2D_stringBond`: 2D string-bond PEPS tensor built from vertical and
  horizontal matrix tuples `B_v, B_h : Fin d → Matrix (Fin n) (Fin n) ℂ` (`d ^ 2 ≤ g`), exact
  row-and-column Kronecker factorization of `Γ_L`, and injectivity whenever `wordSpan B_v L = ⊤`
  and `wordSpan B_h L = ⊤`.
- `exists_pepsSquareGamma2D_injective`, `generic_pepsSquareGamma2D_injective`: constructive
  existence of an injective 2D PEPS tensor and Lebesgue nullity of the non-injective locus of
  `pepsSquareGamma2D (L := L)` for `4 ≤ g`, `1 ≤ n`, and `2 * Nat.clog (Nat.sqrt g) n ≤ L`.

See `Papers.arxiv_2301_08241.PEPSParentHamiltonian` for the 2D local parent Hamiltonian and
unique ground state theorem, and `Papers.arxiv_2301_08241.PEPSHighDim` for Corollary 3 and
Remark 1 in arbitrary dimension `m`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

open MeasureTheory

section PEPS2DDefinitions

/-- A translation-invariant 2D PEPS rank-5 tensor `A.coeff k l r u d : ℂ` with physical dimension
`g` (`k : Fin g`) and virtual bond dimension `n` (`l, r, u, d : Fin n` for left, right, up,
down). -/
@[ext]
structure PEPS2DTensor (g n : ℕ) : Type where
  /-- Tensor entry `A^{k}_{l, r, u, d}` indexed by physical index `k : Fin g` and virtual bond
  indices `l, r, u, d : Fin n`. -/
  coeff : Fin g → Fin n → Fin n → Fin n → Fin n → ℂ

/-- Boundary virtual index configurations `(vL, vR, vU, vD)` on the four sides of an `L₁ × L₂`
rectangular grid with bond dimension `n`. -/
abbrev PEPS2DBdryIdx (n L₁ L₂ : ℕ) : Type :=
  (Fin L₁ → Fin n) × (Fin L₁ → Fin n) × (Fin L₂ → Fin n) × (Fin L₂ → Fin n)

/-- Rectangular `L₁ × L₂` boundary-to-bulk contraction kernel: given boundary virtual indices
`b = (vL, vR, vU, vD)` and bulk physical configuration `σ : Fin L₁ × Fin L₂ → Fin g`, sums the
product of tensor entries over all internal horizontal and vertical bond assignments matching
`b`. -/
def pepsRectContract {g n L₁ L₂ : ℕ} (A : PEPS2DTensor g n)
    (b : PEPS2DBdryIdx n L₁ L₂) (σ : Fin L₁ × Fin L₂ → Fin g) : ℂ :=
  ∑ h : Fin L₁ × Fin (L₂ + 1) → Fin n, ∑ v : Fin (L₁ + 1) × Fin L₂ → Fin n,
    if (∀ i : Fin L₁, h (i, 0) = b.1 i ∧ h (i, Fin.last L₂) = b.2.1 i) ∧
       (∀ j : Fin L₂, v (0, j) = b.2.2.1 j ∧ v (Fin.last L₁, j) = b.2.2.2 j) then
      ∏ i : Fin L₁, ∏ j : Fin L₂,
        A.coeff (σ (i, j)) (h (i, j.castSucc)) (h (i, j.succ)) (v (i.castSucc, j)) (v (i.succ, j))
    else 0

/-- The rectangular `L₁ × L₂` boundary-to-bulk linear map `Γ_{L₁, L₂}`. -/
def pepsRectGamma2D {g n L₁ L₂ : ℕ} (A : PEPS2DTensor g n) :
    (PEPS2DBdryIdx n L₁ L₂ → ℂ) →ₗ[ℂ] ((Fin L₁ × Fin L₂ → Fin g) → ℂ) where
  toFun X σ := ∑ b : PEPS2DBdryIdx n L₁ L₂, X b * pepsRectContract A b σ
  map_add' X Y := by ext σ; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by ext σ; simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Square `L × L` boundary-to-bulk contraction kernel. -/
def pepsSquareContract {g n L : ℕ} (A : PEPS2DTensor g n)
    (b : (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n))
    (σ : Fin L × Fin L → Fin g) : ℂ :=
  pepsRectContract A b σ

theorem pepsRectContract_def {g n L₁ L₂ : ℕ} (A : PEPS2DTensor g n)
    (b : PEPS2DBdryIdx n L₁ L₂) (σ : Fin L₁ × Fin L₂ → Fin g) :
    pepsRectContract A b σ =
      ∑ h : Fin L₁ × Fin (L₂ + 1) → Fin n, ∑ v : Fin (L₁ + 1) × Fin L₂ → Fin n,
        if (∀ i : Fin L₁, h (i, 0) = b.1 i ∧ h (i, Fin.last L₂) = b.2.1 i) ∧
           (∀ j : Fin L₂, v (0, j) = b.2.2.1 j ∧ v (Fin.last L₁, j) = b.2.2.2 j) then
          ∏ i : Fin L₁, ∏ j : Fin L₂,
            A.coeff (σ (i, j)) (h (i, j.castSucc)) (h (i, j.succ))
              (v (i.castSucc, j)) (v (i.succ, j))
        else 0 :=
  rfl

theorem pepsSquareContract_def {g n L : ℕ} (A : PEPS2DTensor g n)
    (b : (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n))
    (σ : Fin L × Fin L → Fin g) :
    pepsSquareContract A b σ = pepsRectContract A b σ :=
  rfl

/-- The square `L × L` boundary-to-bulk linear map `Γ_L : (ℂ^n)^{⊗ 4L} → (ℂ^g)^{⊗ L^2}`. -/
def pepsSquareGamma2D {g n L : ℕ} (A : PEPS2DTensor g n) :
    ((Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n) → ℂ) →ₗ[ℂ]
      ((Fin L × Fin L → Fin g) → ℂ) :=
  pepsRectGamma2D A

@[simp]
theorem pepsSquareGamma2D_apply {g n L : ℕ} (A : PEPS2DTensor g n)
    (X : (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n) → ℂ)
    (σ : Fin L × Fin L → Fin g) :
    pepsSquareGamma2D A X σ = ∑ b, X b * pepsSquareContract A b σ := rfl

/-- Translation-invariant 2D PEPS amplitude on an `L₁ × L₂` periodic torus. -/
def pepsTorusState2D {g n L₁ L₂ : ℕ} (A : PEPS2DTensor g n)
    (σ : Fin L₁ × Fin L₂ → Fin g) : ℂ :=
  ∑ h : Fin L₁ × Fin L₂ → Fin n, ∑ v : Fin L₁ × Fin L₂ → Fin n,
    ∏ i : Fin L₁, ∏ j : Fin L₂,
      let jNext : Fin L₂ := if hL₂ : 0 < L₂ then ⟨(j.1 + 1) % L₂, Nat.mod_lt _ hL₂⟩ else j
      let iNext : Fin L₁ := if hL₁ : 0 < L₁ then ⟨(i.1 + 1) % L₁, Nat.mod_lt _ hL₁⟩ else i
      A.coeff (σ (i, j)) (h (i, j)) (h (i, jNext)) (v (i, j)) (v (iNext, j))

/-- A 2D PEPS tensor `A` is *normal* if `pepsSquareGamma2D (L := L) A` is injective for some
`L ≥ 1`. -/
def IsNormalPEPS2D {g n : ℕ} (A : PEPS2DTensor g n) : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ Function.Injective (pepsSquareGamma2D (L := L) A)

/-- The *injectivity index* `i(A)` of a 2D PEPS tensor `A`: the least `L ≥ 1` such that
`pepsSquareGamma2D (L := L) A` is injective (defaulting to `0` when `¬ IsNormalPEPS2D A`). -/
def pepsInjectivityIndex2D {g n : ℕ} (A : PEPS2DTensor g n) : ℕ :=
  sInf {L : ℕ | 1 ≤ L ∧ Function.Injective (pepsSquareGamma2D (L := L) A)}

theorem IsNormalPEPS2D.injective_pepsInjectivityIndex2D {g n : ℕ} {A : PEPS2DTensor g n}
    (hA : IsNormalPEPS2D A) :
    1 ≤ pepsInjectivityIndex2D A ∧
      Function.Injective (pepsSquareGamma2D (L := pepsInjectivityIndex2D A) A) := by
  rcases hA with ⟨L₀, h1, h2⟩
  exact Nat.sInf_mem (s := {L : ℕ | 1 ≤ L ∧ Function.Injective (pepsSquareGamma2D (L := L) A)})
    ⟨L₀, h1, h2⟩

theorem pepsInjectivityIndex2D_le {g n L : ℕ} {A : PEPS2DTensor g n}
    (hL : 1 ≤ L) (hinj : Function.Injective (pepsSquareGamma2D (L := L) A)) :
    IsNormalPEPS2D A ∧ pepsInjectivityIndex2D A ≤ L :=
  ⟨⟨L, hL, hinj⟩, Nat.sInf_le ⟨hL, hinj⟩⟩

end PEPS2DDefinitions

section StringBond2D

/-- Contraction of a 1D open-boundary chain of `L` matrices `B (w t)` with left boundary `u` and
right boundary `v` equals the `(u, v)` entry of `wordProd B w`. -/
theorem lineContraction_eq_wordProd {d n L : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℂ) (w : Fin L → Fin d) (u v : Fin n) :
    (∑ f : Fin (L + 1) → Fin n,
      if f 0 = u ∧ f (Fin.last L) = v then
        ∏ t : Fin L, B (w t) (f t.castSucc) (f t.succ)
      else 0) = (wordProd B w) u v := by
  classical
  induction L generalizing u with
  | zero =>
    have huniq : ∀ f : Fin 1 → Fin n, f = fun _ ↦ f 0 := fun f ↦ funext fun i ↦ by
      rw [Subsingleton.elim i 0]
    rw [Fintype.sum_eq_single (fun _ : Fin 1 ↦ u) (fun f hf ↦
      ite_eq_right_iff.mpr fun ⟨h0, _⟩ ↦ False.elim (hf (by rw [huniq f, h0])))]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, wordProd_zero, Matrix.one_apply]
    by_cases huv : u = v <;> simp [huv]
  | succ L ih =>
    let e : (Fin (L + 2) → Fin n) ≃ Fin n × (Fin (L + 1) → Fin n) :=
      { toFun := fun f ↦ (f 0, fun t ↦ f t.succ)
        invFun := fun p ↦ Fin.cons (α := fun _ ↦ Fin n) p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ Prod.ext rfl rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin n) (g : Fin (L + 1) → Fin n),
        (if (Fin.cons (α := fun _ ↦ Fin n) a g) 0 = u ∧
            (Fin.cons (α := fun _ ↦ Fin n) a g) (Fin.last (L + 1)) = v then
          ∏ t : Fin (L + 1),
            B (w t) ((Fin.cons (α := fun _ ↦ Fin n) a g) t.castSucc)
              ((Fin.cons (α := fun _ ↦ Fin n) a g) t.succ)
        else 0) =
        (if a = u then 1 else 0) * (B (w 0) a (g 0) *
          if True ∧ g (Fin.last L) = v then
            ∏ t : Fin L, B (w t.succ) (g t.castSucc) (g t.succ)
          else 0) := by
      intro a g
      have hlast :
          (Fin.cons (α := fun _ ↦ Fin n) a g) (Fin.last (L + 1)) = g (Fin.last L) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      rw [Fin.cons_zero, hlast, Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, true_and]
      by_cases ha : a = u <;> by_cases hv : g (Fin.last L) = v <;> simp [ha, hv]
    simp only [hsplit, ← Finset.mul_sum]
    rw [Finset.sum_eq_single u (fun a _ ha ↦ by simp [ha]) (by simp)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    have hfib : (∑ g : Fin (L + 1) → Fin n, B (w 0) u (g 0) *
        if True ∧ g (Fin.last L) = v then
          ∏ t : Fin L, B (w t.succ) (g t.castSucc) (g t.succ)
        else 0) =
        ∑ m : Fin n, B (w 0) u m *
          ∑ g : Fin (L + 1) → Fin n,
            if g 0 = m ∧ g (Fin.last L) = v then
              ∏ t : Fin L, B (w t.succ) (g t.castSucc) (g t.succ)
            else 0 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_eq_single (g 0) (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]; simp
    rw [hfib]; simp_rw [ih (fun t ↦ w t.succ)]; rw [wordProd_succ, Matrix.mul_apply]

/-- The 2D string-bond PEPS tensor (`fig:string-bond-PEPS`) built from vertical matrices `B_v` and
horizontal matrices `B_h`: for `k < d ^ 2` with `k = i_k * d + j_k`, sets
`A.coeff k l r u d' = B_h j_k l r * B_v i_k u d'`, and `0` for `k ≥ d ^ 2`. -/
def stringBondTensor2D {g n d : ℕ}
    (B_v B_h : Fin d → Matrix (Fin n) (Fin n) ℂ) : PEPS2DTensor g n :=
  ⟨fun k l r u d' ↦
    if hk : k.1 < d ^ 2 then
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
      let ik : Fin d := ⟨k.1 / d, (Nat.div_lt_iff_lt_mul hd0).mpr (by simpa [sq] using hk)⟩
      let jk : Fin d := ⟨k.1 % d, Nat.mod_lt _ hd0⟩
      B_h jk l r * B_v ik u d'
    else 0⟩

theorem stringBondTensor2D_apply {g n d : ℕ}
    (B_v B_h : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin g) (l r u d' : Fin n) :
    (stringBondTensor2D (g := g) B_v B_h).coeff k l r u d' =
      if hk : k.1 < d ^ 2 then
        have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
        let ik : Fin d := ⟨k.1 / d, (Nat.div_lt_iff_lt_mul hd0).mpr (by simpa [sq] using hk)⟩
        let jk : Fin d := ⟨k.1 % d, Nat.mod_lt _ hd0⟩
        B_h jk l r * B_v ik u d'
      else 0 := rfl

/-- Embeds a pair of `d`-ary grids `(w_v, w_h)` into the active `d ^ 2` physical states of
`Fin g` via `(w_v p).1 * d + (w_h p).1`. -/
def embedGrid2D {g d L₁ L₂ : ℕ} (hd : d ^ 2 ≤ g)
    (w_v w_h : Fin L₁ × Fin L₂ → Fin d) : Fin L₁ × Fin L₂ → Fin g :=
  fun p ↦ ⟨(w_v p).1 * d + (w_h p).1, by
    have h1 : (w_v p).1 * d + (w_h p).1 < d ^ 2 := by
      have hv : (w_v p).1 + 1 ≤ d := (w_v p).2
      have hh : (w_h p).1 < d := (w_h p).2
      nlinarith [sq d]
    exact lt_of_lt_of_le h1 hd⟩

theorem embedGrid2D_apply {g d L₁ L₂ : ℕ} (hd : d ^ 2 ≤ g)
    (w_v w_h : Fin L₁ × Fin L₂ → Fin d) (p : Fin L₁ × Fin L₂) :
    (embedGrid2D hd w_v w_h p).1 = (w_v p).1 * d + (w_h p).1 := rfl

private lemma stringBondTensor2D_embedGrid2D {g n d L₁ L₂ : ℕ}
    (B_v B_h : Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : d ^ 2 ≤ g)
    (w_v w_h : Fin L₁ × Fin L₂ → Fin d) (p : Fin L₁ × Fin L₂) (l r u d' : Fin n) :
    (stringBondTensor2D B_v B_h).coeff (embedGrid2D hd w_v w_h p) l r u d' =
      B_h (w_h p) l r * B_v (w_v p) u d' := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (w_v p).2
  have hk : (embedGrid2D hd w_v w_h p).1 < d ^ 2 := by
    dsimp [embedGrid2D]
    have hv : (w_v p).1 + 1 ≤ d := (w_v p).2
    have hh : (w_h p).1 < d := (w_h p).2
    nlinarith [sq d]
  dsimp [stringBondTensor2D]; rw [dite_eq_left hk]
  have hik : (⟨(embedGrid2D hd w_v w_h p).1 / d,
      (Nat.div_lt_iff_lt_mul hd0).mpr (by simpa [sq] using hk)⟩ : Fin d) = w_v p := by
    ext; dsimp [embedGrid2D]; rw [mul_comm (w_v p).1 d]
    rw [Nat.mul_add_div hd0, Nat.div_eq_of_lt (w_h p).2, add_zero]
  have hjk : (⟨(embedGrid2D hd w_v w_h p).1 % d, Nat.mod_lt _ hd0⟩ : Fin d) = w_h p := by
    ext; dsimp [embedGrid2D]; rw [mul_comm (w_v p).1 d]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (w_h p).2]
  rw [hik, hjk]

/-- Exact tensor factorization of the 2D string-bond contraction: on any active configuration
`embedGrid2D hd w_v w_h`, `pepsSquareContract` factors into the product of horizontal row
word products and vertical column word products. -/
theorem pepsSquareContract_stringBond_embedGrid {g n d L : ℕ}
    (B_v B_h : Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : d ^ 2 ≤ g)
    (b : (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n) × (Fin L → Fin n))
    (w_v w_h : Fin L × Fin L → Fin d) :
    pepsSquareContract (stringBondTensor2D B_v B_h) b (embedGrid2D hd w_v w_h) =
      (∏ i : Fin L, wordProd B_h (fun j ↦ w_h (i, j)) (b.1 i) (b.2.1 i)) *
      (∏ j : Fin L, wordProd B_v (fun i ↦ w_v (i, j)) (b.2.2.1 j) (b.2.2.2 j)) := by
  classical
  dsimp [pepsSquareContract, pepsRectContract]
  simp_rw [stringBondTensor2D_embedGrid2D, Finset.prod_mul_distrib]
  have hterm : ∀ (h : Fin L × Fin (L + 1) → Fin n) (v : Fin (L + 1) × Fin L → Fin n),
      (if (∀ i : Fin L, h (i, 0) = b.1 i ∧ h (i, Fin.last L) = b.2.1 i) ∧
          (∀ j : Fin L, v (0, j) = b.2.2.1 j ∧ v (Fin.last L, j) = b.2.2.2 j) then
        (∏ i : Fin L, ∏ j : Fin L, B_h (w_h (i, j)) (h (i, j.castSucc)) (h (i, j.succ))) *
        (∏ i : Fin L, ∏ j : Fin L, B_v (w_v (i, j)) (v (i.castSucc, j)) (v (i.succ, j)))
      else 0) =
      (∏ i : Fin L, if h (i, 0) = b.1 i ∧ h (i, Fin.last L) = b.2.1 i then
        ∏ j : Fin L, B_h (w_h (i, j)) (h (i, j.castSucc)) (h (i, j.succ)) else 0) *
      (∏ j : Fin L, if v (0, j) = b.2.2.1 j ∧ v (Fin.last L, j) = b.2.2.2 j then
        ∏ i : Fin L, B_v (w_v (i, j)) (v (i.castSucc, j)) (v (i.succ, j)) else 0) := by
    intro h v
    by_cases h1 : (∀ i : Fin L, h (i, 0) = b.1 i ∧ h (i, Fin.last L) = b.2.1 i) ∧
        (∀ j : Fin L, v (0, j) = b.2.2.1 j ∧ v (Fin.last L, j) = b.2.2.2 j)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
      congr 1
      · exact Finset.prod_congr rfl fun i _ ↦ (ite_eq_left_iff.mpr fun hn ↦ absurd (h1.1 i) hn).symm
      · rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun j _ ↦ (ite_eq_left_iff.mpr fun hn ↦ absurd (h1.2 j) hn).symm
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h1)]
      by_cases hh : ∀ i : Fin L, h (i, 0) = b.1 i ∧ h (i, Fin.last L) = b.2.1 i
      · have hv : ¬ ∀ j : Fin L, v (0, j) = b.2.2.1 j ∧ v (Fin.last L, j) = b.2.2.2 j :=
          fun hv ↦ h1 ⟨hh, hv⟩
        rw [not_forall] at hv; rcases hv with ⟨j₀, hj₀⟩
        exact (mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j₀) (Finset.mem_univ j₀)
          (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hj₀))).symm
      · rw [not_forall] at hh; rcases hh with ⟨i₀, hi₀⟩
        exact (mul_eq_zero_of_left (Finset.prod_eq_zero (i := i₀) (Finset.mem_univ i₀)
          (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hi₀)) _).symm
  simp_rw [hterm, ← Fintype.sum_mul_sum]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.curry (Fin L) (Fin (L + 1)) (Fin n)).symm]
    refine (Fintype.prod_sum fun (i : Fin L) (row : Fin (L + 1) → Fin n) ↦
      if row 0 = b.1 i ∧ row (Fin.last L) = b.2.1 i then
        ∏ j : Fin L, B_h (w_h (i, j)) (row j.castSucc) (row j.succ)
      else 0).symm.trans ?_
    exact Finset.prod_congr rfl fun i _ ↦
      lineContraction_eq_wordProd B_h (fun j ↦ w_h (i, j)) (b.1 i) (b.2.1 i)
  · rw [← Equiv.sum_comp ((Equiv.curry (Fin L) (Fin (L + 1)) (Fin n)).symm.trans
      (Equiv.piCongrLeft (fun _ ↦ Fin n) (Equiv.prodComm (Fin L) (Fin (L + 1)))))]
    refine (Fintype.prod_sum fun (j : Fin L) (col : Fin (L + 1) → Fin n) ↦
      if col 0 = b.2.2.1 j ∧ col (Fin.last L) = b.2.2.2 j then
        ∏ i : Fin L, B_v (w_v (i, j)) (col i.castSucc) (col i.succ)
      else 0).symm.trans ?_
    exact Finset.prod_congr rfl fun j _ ↦
      lineContraction_eq_wordProd B_v (fun i ↦ w_v (i, j)) (b.2.2.1 j) (b.2.2.2 j)

private lemma exists_word_combo_of_wordSpan_eq_top {d n L : ℕ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℂ} (hB : wordSpan B L = ⊤) (u v : Fin n) :
    ∃ (S : Finset (Fin L → Fin d)) (c : (Fin L → Fin d) → ℂ),
      ∑ w ∈ S, c w • wordProd B w = Matrix.single u v 1 := by
  classical
  have hmem : Matrix.single u v (1 : ℂ) ∈ wordSpan B L := hB ▸ Submodule.mem_top
  rw [wordSpan_def, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨f, hf⟩
  refine ⟨f.support, fun w ↦ f w, ?_⟩
  simpa [Finsupp.sum] using hf

/-- Multilinear evaluation vanishes when each factor is a linear combination of spanning words. -/
theorem multilinear_word_vanish {d n L : ℕ} {κ : Type*} [Finite κ] [DecidableEq κ]
    {B : κ → Fin d → Matrix (Fin n) (Fin n) ℂ} (hB : ∀ k, wordSpan (B k) L = ⊤)
    (P : (κ → Matrix (Fin n) (Fin n) ℂ) → ℂ)
    (hP_word : ∀ w : κ → Fin L → Fin d, P (fun k ↦ wordProd (B k) (w k)) = 0)
    (hP_lin : ∀ (k₀ : κ) (M : κ → Matrix (Fin n) (Fin n) ℂ)
      (S : Finset (Fin L → Fin d)) (c : (Fin L → Fin d) → ℂ),
      ∑ u ∈ S, c u • wordProd (B k₀) u = M k₀ →
      P M = ∑ u ∈ S, c u * P (Function.update M k₀ (wordProd (B k₀) u)))
    (uv : κ → Fin n × Fin n) :
    P (fun k ↦ Matrix.single (uv k).1 (uv k).2 1) = 0 := by
  let _ : Fintype κ := Fintype.ofFinite κ
  classical
  have hgen : ∀ (s : Finset κ) (M : κ → Matrix (Fin n) (Fin n) ℂ)
      (S : κ → Finset (Fin L → Fin d)) (c : κ → (Fin L → Fin d) → ℂ),
      (∀ k ∈ s, ∑ u ∈ S k, c k u • wordProd (B k) u = M k) →
      (∀ k ∉ s, ∃ u : Fin L → Fin d, M k = wordProd (B k) u) →
      P M = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro M _ _ _ hOut
      choose w hw using hOut
      have hM : M = fun k ↦ wordProd (B k) (w k (Finset.notMem_empty k)) :=
        funext fun k ↦ hw k (Finset.notMem_empty k)
      rw [hM]; exact hP_word _
    | @insert k₀ s hk₀ ih =>
      intro M S c hIn hOut
      rw [hP_lin k₀ M (S k₀) (c k₀) (hIn k₀ (Finset.mem_insert_self k₀ s))]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [ih (Function.update M k₀ (wordProd (B k₀) u)) S c
        (fun k hk ↦ by
          rw [Function.update_of_ne (fun h : k = k₀ ↦ hk₀ (h ▸ hk))]
          exact hIn k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ by
          by_cases h : k = k₀
          · exact ⟨u, by simp [h]⟩
          · rw [Function.update_of_ne h]
            exact hOut k fun hks ↦ (Finset.mem_insert.mp hks).elim h hk), mul_zero]
  choose S c hSc using fun k : κ ↦
    exists_word_combo_of_wordSpan_eq_top (hB k) (uv k).1 (uv k).2
  exact hgen Finset.univ (fun k ↦ Matrix.single (uv k).1 (uv k).2 1) S c
    (fun k _ ↦ hSc k) (fun k hk ↦ absurd (Finset.mem_univ k) hk)

/-- Injectivity of `pepsSquareGamma2D` for a 2D string-bond PEPS tensor when both vertical and
horizontal matrix families span `Matrix (Fin n) (Fin n) ℂ` at length `L`. -/
theorem injective_pepsSquareGamma2D_stringBond {g n d L : ℕ}
    {B_v B_h : Fin d → Matrix (Fin n) (Fin n) ℂ} (hd : d ^ 2 ≤ g)
    (hv : wordSpan B_v L = ⊤) (hh : wordSpan B_h L = ⊤) :
    Function.Injective
      (pepsSquareGamma2D (g := g) (L := L) (stringBondTensor2D (g := g) B_v B_h)) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro X hX; rw [LinearMap.mem_ker] at hX; ext b₀
  let Bfam : Fin L ⊕ Fin L → Fin d → Matrix (Fin n) (Fin n) ℂ :=
    Sum.elim (fun _ ↦ B_h) (fun _ ↦ B_v)
  let P : ((Fin L ⊕ Fin L) → Matrix (Fin n) (Fin n) ℂ) → ℂ := fun M ↦
    ∑ b, X b * ((∏ i : Fin L, M (Sum.inl i) (b.1 i) (b.2.1 i)) *
      (∏ j : Fin L, M (Sum.inr j) (b.2.2.1 j) (b.2.2.2 j)))
  have hP0 := multilinear_word_vanish (B := Bfam)
    (fun k ↦ by cases k with | inl _ => exact hh | inr _ => exact hv) P
    (fun w ↦ by
      have h0 := congr_fun hX
        (embedGrid2D hd (fun p ↦ w (Sum.inr p.2) p.1) (fun p ↦ w (Sum.inl p.1) p.2))
      simpa [P, Bfam, pepsSquareGamma2D_apply, pepsSquareContract_stringBond_embedGrid] using h0)
    (fun k₀ M S c hsum ↦ by
      dsimp [P]
      have hterm : ∀ b,
          X b * ((∏ i : Fin L, M (Sum.inl i) (b.1 i) (b.2.1 i)) *
            (∏ j : Fin L, M (Sum.inr j) (b.2.2.1 j) (b.2.2.2 j))) =
          ∑ u ∈ S, c u * (X b *
            ((∏ i : Fin L,
                Function.update M k₀ (wordProd (Bfam k₀) u) (Sum.inl i) (b.1 i) (b.2.1 i)) *
              (∏ j : Fin L, Function.update M k₀ (wordProd (Bfam k₀) u) (Sum.inr j)
                (b.2.2.1 j) (b.2.2.2 j)))) := by
        intro b
        cases k₀ with
        | inl i₀ =>
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i ↦ M (Sum.inl i) (b.1 i) (b.2.1 i)) (Finset.mem_univ i₀)]
          have hhi : M (Sum.inl i₀) (b.1 i₀) (b.2.1 i₀) =
              ∑ u ∈ S, c u * wordProd (Bfam (Sum.inl i₀)) u (b.1 i₀) (b.2.1 i₀) := by
            rw [← hsum]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hhi, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i ↦ Function.update M (Sum.inl i₀) (wordProd (Bfam (Sum.inl i₀)) u)
              (Sum.inl i) (b.1 i) (b.2.1 i)) (Finset.mem_univ i₀), Function.update_self]
          have e1 : (∏ i ∈ Finset.univ.erase i₀,
              Function.update M (Sum.inl i₀) (wordProd (Bfam (Sum.inl i₀)) u) (Sum.inl i)
                (b.1 i) (b.2.1 i)) =
              ∏ i ∈ Finset.univ.erase i₀, M (Sum.inl i) (b.1 i) (b.2.1 i) :=
            Finset.prod_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne (by simp [Finset.ne_of_mem_erase hi])]
          have e2 : (∏ j : Fin L,
              Function.update M (Sum.inl i₀) (wordProd (Bfam (Sum.inl i₀)) u) (Sum.inr j)
                (b.2.2.1 j) (b.2.2.2 j)) =
              ∏ j : Fin L, M (Sum.inr j) (b.2.2.1 j) (b.2.2.2 j) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne (by simp)]
          rw [e1, e2]; ring
        | inr j₀ =>
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j ↦ M (Sum.inr j) (b.2.2.1 j) (b.2.2.2 j)) (Finset.mem_univ j₀)]
          have hhj : M (Sum.inr j₀) (b.2.2.1 j₀) (b.2.2.2 j₀) =
              ∑ u ∈ S, c u * wordProd (Bfam (Sum.inr j₀)) u (b.2.2.1 j₀) (b.2.2.2 j₀) := by
            rw [← hsum]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hhj, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j ↦ Function.update M (Sum.inr j₀) (wordProd (Bfam (Sum.inr j₀)) u)
              (Sum.inr j) (b.2.2.1 j) (b.2.2.2 j)) (Finset.mem_univ j₀), Function.update_self]
          have e1 : (∏ i : Fin L,
              Function.update M (Sum.inr j₀) (wordProd (Bfam (Sum.inr j₀)) u) (Sum.inl i)
                (b.1 i) (b.2.1 i)) =
              ∏ i : Fin L, M (Sum.inl i) (b.1 i) (b.2.1 i) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [Function.update_of_ne (by simp)]
          have e2 : (∏ j ∈ Finset.univ.erase j₀,
              Function.update M (Sum.inr j₀) (wordProd (Bfam (Sum.inr j₀)) u) (Sum.inr j)
                (b.2.2.1 j) (b.2.2.2 j)) =
              ∏ j ∈ Finset.univ.erase j₀, M (Sum.inr j) (b.2.2.1 j) (b.2.2.2 j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (by simp [Finset.ne_of_mem_erase hj])]
          rw [e1, e2]; ring
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm)
    (Sum.elim (fun i ↦ (b₀.1 i, b₀.2.1 i)) (fun j ↦ (b₀.2.2.1 j, b₀.2.2.2 j)))
  have heval : P (fun k ↦ Matrix.single
      ((Sum.elim (fun i ↦ (b₀.1 i, b₀.2.1 i)) (fun j ↦ (b₀.2.2.1 j, b₀.2.2.2 j))) k).1
      ((Sum.elim (fun i ↦ (b₀.1 i, b₀.2.1 i)) (fun j ↦ (b₀.2.2.1 j, b₀.2.2.2 j))) k).2 1) =
      X b₀ := by
    dsimp [P]; rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb
      by_cases h1 : ∀ i : Fin L, b.1 i = b₀.1 i ∧ b.2.1 i = b₀.2.1 i
      · have h2 : ¬ ∀ j : Fin L, b.2.2.1 j = b₀.2.2.1 j ∧ b.2.2.2 j = b₀.2.2.2 j := fun h2 ↦
          hb (Prod.ext (funext fun i ↦ (h1 i).1)
            (Prod.ext (funext fun i ↦ (h1 i).2)
              (Prod.ext (funext fun j ↦ (h2 j).1) (funext fun j ↦ (h2 j).2))))
        rw [not_forall] at h2; rcases h2 with ⟨j₀, hj₀⟩
        have hz :
            Matrix.single (b₀.2.2.1 j₀) (b₀.2.2.2 j₀) (1 : ℂ) (b.2.2.1 j₀) (b.2.2.2 j₀) = 0 := by
          simp only [Matrix.single_apply, ite_eq_right_iff]
          intro h; exact absurd ⟨h.1.symm, h.2.symm⟩ hj₀
        have hp0 : (∏ j : Fin L,
            Matrix.single (b₀.2.2.1 j) (b₀.2.2.2 j) (1 : ℂ) (b.2.2.1 j) (b.2.2.2 j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) hz
        exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hp0)
      · rw [not_forall] at h1; rcases h1 with ⟨i₀, hi₀⟩
        have hz :
            Matrix.single (b₀.1 i₀) (b₀.2.1 i₀) (1 : ℂ) (b.1 i₀) (b.2.1 i₀) = 0 := by
          simp only [Matrix.single_apply, ite_eq_right_iff]
          intro h; exact absurd ⟨h.1.symm, h.2.symm⟩ hi₀
        have hp0 : (∏ i : Fin L,
            Matrix.single (b₀.1 i) (b₀.2.1 i) (1 : ℂ) (b.1 i) (b.2.1 i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hz
        exact mul_eq_zero_of_right _ (mul_eq_zero_of_left hp0 _)
    · intro h; exact absurd (Finset.mem_univ b₀) h
  rwa [heval] at hP0

end StringBond2D

section GenericPEPS2D

/-- General linear algebra lemma: if `M : Matrix ι κ ℂ` has injective `mulVec`, then there
exist `Fintype.card κ` rows `cols : κ → ι` forming an invertible square submatrix. -/
theorem exists_row_submatrix_det_ne_zero_of_mulVec_injective
    {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι κ ℂ} (hinj : Function.Injective M.mulVec) :
    ∃ cols : κ → ι, (Matrix.of fun k₁ k₂ ↦ M (cols k₁) k₂).det ≠ 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin_range : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Fintype.card κ := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective M.mulVecLin hinj),
      Module.finrank_fintype_fun_eq_card]
  have hspan_rows : Submodule.span ℂ (Set.range (fun i : ι ↦ M i)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have htr : M.transpose.rank = Fintype.card κ := by
      rw [Matrix.rank_transpose, Matrix.rank, hfin_range]
    rw [Matrix.rank_eq_finrank_span_cols] at htr
    have hcols : Set.range M.transpose.col = Set.range (fun i : ι ↦ M i) := by
      ext v; constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    rw [hcols] at htr; rw [htr, Module.finrank_fintype_fun_eq_card]
  obtain ⟨s, hs_sub, hsp, hli⟩ := exists_linearIndependent ℂ (Set.range (fun i : ι ↦ M i))
  have hsp_top : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : s → κ → ℂ)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsp, hspan_rows]
  let b : Module.Basis s ℂ (κ → ℂ) := Module.Basis.mk hli hsp_top
  let _ : Finite s := ((Set.finite_range (fun i : ι ↦ M i)).subset hs_sub).to_subtype
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Fintype.card κ := by
    have hb := Module.finrank_eq_card_basis (R := ℂ) b
    rw [Module.finrank_fintype_fun_eq_card] at hb; exact hb.symm
  let e : κ ≃ s := Fintype.equivOfCardEq hcard.symm
  choose cols hcols using fun k : κ ↦ hs_sub (e k).2
  refine ⟨cols, ?_⟩
  let N : Matrix κ κ ℂ := Matrix.of fun k₁ k₂ ↦ M (cols k₁) k₂
  have hli_N : LinearIndependent ℂ (fun k₁ : κ ↦ N k₁) := by
    have hN : (fun k₁ : κ ↦ N k₁) = (fun s' : s ↦ (s' : κ → ℂ)) ∘ e :=
      funext fun k₁ ↦ hcols k₁
    rw [hN, ← Module.Basis.coe_mk hli hsp_top]
    exact b.linearIndependent.comp e e.injective
  have hmulVec_tr : Function.Injective N.transpose.mulVec := by
    intro c₁ c₂ h
    have h0 : N.transpose.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hlin : ∑ k₁ : κ, (c₁ - c₂) k₁ • N k₁ = 0 := by
      ext k₂; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun h0 k₂
    exact funext fun k₁ ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_N (c₁ - c₂) hlin k₁)
  have hdet_tr : N.transpose.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (hmulVec_tr (hv0.trans (Matrix.mulVec_zero N.transpose).symm))
  simpa [Matrix.det_transpose] using hdet_tr

/-- The `n ^ (4 * L) × n ^ (4 * L)` minor matrix of `pepsSquareGamma2D (L := L) A` selected by
`cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g)`. -/
def pepsSquareMinorMatrix {g n L : ℕ} (A : PEPS2DTensor g n)
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g)) :
    Matrix (PEPS2DBdryIdx n L L) (PEPS2DBdryIdx n L L) ℂ :=
  Matrix.of fun b₁ b₂ ↦ pepsSquareContract A b₂ (cols b₁)

theorem pepsSquareMinorMatrix_apply {g n L : ℕ} (A : PEPS2DTensor g n)
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g))
    (b₁ b₂ : PEPS2DBdryIdx n L L) :
    pepsSquareMinorMatrix A cols b₁ b₂ = pepsSquareContract A b₂ (cols b₁) := rfl

/-- Nonvanishing of `(pepsSquareMinorMatrix A cols).det` implies injectivity of
`pepsSquareGamma2D (L := L) A`. -/
theorem injective_pepsSquareGamma2D_of_minor_det_ne_zero {g n L : ℕ}
    {A : PEPS2DTensor g n} {cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g)}
    (hdet : (pepsSquareMinorMatrix A cols).det ≠ 0) :
    Function.Injective (pepsSquareGamma2D (L := L) A) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro X hX; rw [LinearMap.mem_ker] at hX
  have hmul : (pepsSquareMinorMatrix A cols).mulVec X = 0 := by
    ext b₁
    simpa [pepsSquareMinorMatrix, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hX (cols b₁)
  by_contra hX0
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨X, hX0, hmul⟩)

/-- Coordinate flattening equivalence between `PEPS2DTensor g n` and
`Fin g × Fin n × Fin n × Fin n × Fin n → ℂ`. -/
def peps2DCoordEquiv (g n : ℕ) :
    PEPS2DTensor g n ≃ (Fin g × Fin n × Fin n × Fin n × Fin n → ℂ) where
  toFun A p := A.coeff p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  invFun x := ⟨fun k l r u d ↦ x (k, l, r, u, d)⟩
  left_inv A := by ext k l r u d; rfl
  right_inv x := by ext ⟨k, l, r, u, d⟩; rfl

theorem peps2DCoordEquiv_apply (g n : ℕ) (A : PEPS2DTensor g n)
    (p : Fin g × Fin n × Fin n × Fin n × Fin n) :
    peps2DCoordEquiv g n A p = A.coeff p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := rfl

/-- Product `MeasurableSpace` instance on `PEPS2DTensor g n` induced via `peps2DCoordEquiv g n`. -/
instance instMeasurableSpacePEPS2DTensor (g n : ℕ) : MeasurableSpace (PEPS2DTensor g n) :=
  MeasurableSpace.comap (peps2DCoordEquiv g n) inferInstance

/-- Product Lebesgue `MeasureSpace` instance on `PEPS2DTensor g n` induced via
`peps2DCoordEquiv g n`. -/
instance instMeasureSpacePEPS2DTensor (g n : ℕ) : MeasureSpace (PEPS2DTensor g n) where
  volume := Measure.comap (peps2DCoordEquiv g n) volume

/-- Flattening `PEPS2DTensor g n` into coordinates preserves product Lebesgue measure. -/
theorem volume_preserving_peps2DCoordEquiv (g n : ℕ) :
    MeasurePreserving (peps2DCoordEquiv g n) volume volume := by
  let e := peps2DCoordEquiv g n
  have hemb : MeasurableEmbedding e :=
    { injective := e.injective
      measurable := comap_measurable e
      measurableSet_image' := fun s hs ↦ by
        rcases hs with ⟨t, ht, rfl⟩
        rwa [e.image_preimage] }
  refine ⟨hemb.measurable, ?_⟩
  exact (hemb.map_comap volume).trans (by simp [e.surjective.range_eq])

/-- Multivariate determinant polynomial of `pepsSquareMinorMatrix` in
`MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ`. -/
def pepsSquareMinorDetPoly {g n L : ℕ}
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g)) :
    MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ :=
  (Matrix.of fun b₁ b₂ ↦
    ∑ h : Fin L × Fin (L + 1) → Fin n, ∑ v : Fin (L + 1) × Fin L → Fin n,
      if (∀ i : Fin L, h (i, 0) = b₂.1 i ∧ h (i, Fin.last L) = b₂.2.1 i) ∧
         (∀ j : Fin L, v (0, j) = b₂.2.2.1 j ∧ v (Fin.last L, j) = b₂.2.2.2 j) then
        ∏ i : Fin L, ∏ j : Fin L,
          MvPolynomial.X (cols b₁ (i, j), h (i, j.castSucc), h (i, j.succ),
            v (i.castSucc, j), v (i.succ, j))
      else 0).det

/-- Evaluating `pepsSquareMinorDetPoly cols` at `peps2DCoordEquiv g n A` yields
`(pepsSquareMinorMatrix A cols).det`. -/
theorem aeval_pepsSquareMinorDetPoly {g n L : ℕ}
    (cols : PEPS2DBdryIdx n L L → (Fin L × Fin L → Fin g)) (A : PEPS2DTensor g n) :
    MvPolynomial.aeval (peps2DCoordEquiv g n A) (pepsSquareMinorDetPoly cols) =
      (pepsSquareMinorMatrix A cols).det := by
  let φ : MvPolynomial (Fin g × Fin n × Fin n × Fin n × Fin n) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (peps2DCoordEquiv g n A)
  change φ (pepsSquareMinorDetPoly cols) = (pepsSquareMinorMatrix A cols).det
  unfold pepsSquareMinorDetPoly; rw [AlgHom.map_det]; congr 1; ext b₁ b₂
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    pepsSquareMinorMatrix, pepsSquareContract, pepsRectContract, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hb
  · simp [φ, map_prod, peps2DCoordEquiv]
  · exact map_zero φ

/-- Existence of a `d`-tuple of `n × n` matrices spanning `Matrix (Fin n) (Fin n) ℂ` at any word
length `L ≥ 2 * Nat.clog d n` (`2 ≤ d`, `1 ≤ n`). -/
theorem exists_spanning_tuple_of_ge {d n L : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hL : 2 * Nat.clog d n ≤ L) :
    ∃ B : Fin d → Matrix (Fin n) (Fin n) ℂ, wordSpan B L = ⊤ := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · let B₁ : Fin d → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    refine ⟨B₁, ?_⟩
    rw [eq_top_iff]; intro M _
    let w₀ : Fin L → Fin d := fun _ ↦ ⟨0, by omega⟩
    have hM : M = M 0 0 • wordProd B₁ w₀ := by
      ext i j; fin_cases i; fin_cases j
      have h1 : ∀ k : ℕ, wordProd B₁ (fun _ : Fin k ↦ (⟨0, by omega⟩ : Fin d)) = 1 := by
        intro k; induction k with
        | zero => simp [wordProd_zero]
        | succ k ih => rw [wordProd_succ, ih, mul_one]
      simp [w₀, h1 L]
    rw [hM]; exact Submodule.smul_mem _ _ (wordProd_mem_wordSpan B₁ w₀)
  · obtain ⟨B, hB⟩ := exists_wordSpan_eq_top_two_mul_clog hd hn
    have hk_pos : 1 ≤ 2 * Nat.clog d n := by
      have hc : 1 ≤ Nat.clog d n := by
        by_contra h0; rw [show Nat.clog d n = 0 by omega] at hB
        have hfin : Module.finrank ℂ (wordSpan B 0) ≤ 1 := by
          rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
        rw [hB, finrank_top, Module.finrank_matrix, Fintype.card_fin,
          Module.finrank_self, mul_one] at hfin; nlinarith
      omega
    exact ⟨B, wordSpan_eq_top_of_ge hk_pos hB hL⟩

/-- Constructive existence of a 2D PEPS tensor `A₀ : PEPS2DTensor g n` with injective
`pepsSquareGamma2D (L := L)` for all `4 ≤ g`, `1 ≤ n`, and `2 * Nat.clog (Nat.sqrt g) n ≤ L`. -/
theorem exists_pepsSquareGamma2D_injective {g n L : ℕ} (hg : 4 ≤ g) (hn : 1 ≤ n)
    (hL : 2 * Nat.clog (Nat.sqrt g) n ≤ L) :
    ∃ A₀ : PEPS2DTensor g n, Function.Injective (pepsSquareGamma2D (L := L) A₀) := by
  set d := Nat.sqrt g
  have hd2 : 2 ≤ d := Nat.le_sqrt.mpr (by omega)
  have hdsq : d ^ 2 ≤ g := by simpa [sq] using Nat.sqrt_le g
  obtain ⟨B, hBL⟩ := exists_spanning_tuple_of_ge hd2 hn hL
  exact ⟨stringBondTensor2D B B, injective_pepsSquareGamma2D_stringBond hdsq hBL hBL⟩

/-- Generic injectivity of the 2D square PEPS boundary-to-bulk contraction map `pepsSquareGamma2D`:
for `4 ≤ g`, `1 ≤ n`, and `2 * Nat.clog (Nat.sqrt g) n ≤ L`, the set of 2D PEPS tensors
`A : PEPS2DTensor g n` for which `pepsSquareGamma2D (L := L) A` fails to be injective has Lebesgue
measure zero. -/
theorem generic_pepsSquareGamma2D_injective {g n L : ℕ} (hg : 4 ≤ g) (hn : 1 ≤ n)
    (hL : 2 * Nat.clog (Nat.sqrt g) n ≤ L) :
    volume {A : PEPS2DTensor g n | ¬ Function.Injective (pepsSquareGamma2D (L := L) A)} = 0 := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_pepsSquareGamma2D_injective hg hn hL
  let M₀ : Matrix (Fin L × Fin L → Fin g) (PEPS2DBdryIdx n L L) ℂ :=
    Matrix.of fun σ b ↦ pepsSquareContract A₀ b σ
  have hM₀_inj : Function.Injective M₀.mulVec := by
    intro X₁ X₂ hX
    exact hA₀ (funext fun σ ↦ by
      simpa [M₀, pepsSquareGamma2D_apply, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hX σ)
  obtain ⟨cols, hdet₀⟩ := exists_row_submatrix_det_ne_zero_of_mulVec_injective hM₀_inj
  have hpoly_ne : pepsSquareMinorDetPoly cols ≠ 0 := by
    intro h0; have hev := aeval_pepsSquareMinorDetPoly cols A₀
    rw [h0, map_zero] at hev; exact hdet₀ hev.symm
  have hnull : volume {A : PEPS2DTensor g n |
        MvPolynomial.aeval (peps2DCoordEquiv g n A) (pepsSquareMinorDetPoly cols) = 0} = 0 :=
    (volume_preserving_peps2DCoordEquiv g n).preimage_null
      (volume_setOf_mvPolynomial_aeval_eq_zero_complex hpoly_ne)
  refine measure_mono_null (fun A hA ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, aeval_pepsSquareMinorDetPoly] at hA ⊢
  by_contra hdet; exact hA (injective_pepsSquareGamma2D_of_minor_det_ne_zero hdet)

end GenericPEPS2D

end Papers.arxiv_2301_08241
