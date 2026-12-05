module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2301_08574.Basic

import Mathlib.Tactic

/-!
# Root System, Partial Order, and Bilinear Form of `gl_{M|N}`

This module formalizes the second half of Section 2 of A. V. Razumov, *"On Poincaré-Birkhoff-Witt
basis of quantum general linear superalgebra"* (`arXiv:2301.08574v1`): simple roots `α_k`, the
root system `Δ`, positive roots `Δ_+`, the strict partial order `≺` on `k^*`, and the
nondegenerate symmetric bilinear form `(· | ·)` satisfying `(\ref{bfa})`–`(\ref{bfb})`.

## Main declarations

- `simpleRoot`, `posRoots`, `simpleRoots`, `rootSystem`: simple roots `α_k = Ξ_k - Ξ_{k+1}` and
  root sets `Π ⊆ Δ_+ ⊆ Δ ⊆ k^*`, plus the repaired telescope identity
  `α_{ij} = ∑_{k=i}^{j-1} α_k`.
- `ltWeight`, `instIsStrictOrderLtWeight`: strict partial order `β ≺ α` on `k^*`.
- `bilinForm`, `bilinForm_isSymm`, `bilinForm_nondegenerate`, `bilinForm_rootVec`: symmetric
  nondegenerate bilinear form `(Ξ_i | Ξ_j) = d_i δ_{ij}` and relations `(\ref{bfa})`–`(\ref{bfb})`.

## Source correspondence

- `arXiv.tex`, Section 2 (`\label{s:2}`, lines 119–159).

## Formalization Notes

- In `arXiv.tex` line 137 (`arXiv:2301.08574v1`), `\alpha_{ij}` is written as `\sum_{k=1}^{j-1}`
  rather than `\sum_{k=i}^{j-1}`; the repaired identity is `rootVec_eq_sum_simpleRoot`.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-- Simple root `α_k = Ξ_k - Ξ_{k+1}` for `k : Fin (M + N - 1)`. -/
noncomputable def simpleRoot (M N : ℕ) (k : Fin (M + N - 1)) : Module.Dual ℂ (Cartan M N) :=
  rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩

theorem simpleRoot_def (M N : ℕ) (k : Fin (M + N - 1)) :
    simpleRoot M N k = rootVec M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := rfl

@[simp] theorem simpleRoot_apply (M N : ℕ) (k : Fin (M + N - 1)) (X : Cartan M N) :
    simpleRoot M N k X =
      (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ -
        (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ :=
  rootVec_apply M N ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ X

/-- Repaired telescope identity (`arXiv.tex` line 137):
`α_{ij} = ∑_{k = i}^{j - 1} α_k` for `i < j`. -/
theorem rootVec_eq_sum_simpleRoot (M N : ℕ) {i j : Fin (M + N)} (hij : i < j) :
    rootVec M N i j =
      ∑ k : Fin (M + N - 1),
        if i.val ≤ k.val ∧ k.val < j.val then simpleRoot M N k else 0 := by
  ext X
  rw [LinearMap.sum_apply, rootVec_apply]
  have hlen : i.val < j.val := hij
  have hjlt : j.val < M + N := j.isLt
  have hid : ∀ k : Fin (M + N - 1),
      (if i.val ≤ k.val ∧ k.val < j.val then simpleRoot M N k else 0) X =
        if i.val ≤ k.val ∧ k.val < j.val then simpleRoot M N k X else 0 := fun k ↦ by
    split_ifs <;> rfl
  simp_rw [hid, simpleRoot_apply]
  let d : ℕ := j.val - i.val
  have hj_eq : j.val = i.val + d := by omega
  have hsum : ∀ (n : ℕ) (_ : i.val + n ≤ j.val),
      (∑ k : Fin (M + N - 1),
        if i.val ≤ k.val ∧ k.val < i.val + n then
          (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ -
            (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
              ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
        else 0) =
        (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) i i -
          (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
            ⟨i.val + n, by omega⟩ ⟨i.val + n, by omega⟩ := by
    intro n hn
    induction n with
    | zero =>
      simp only [Nat.add_zero, Fin.eta, sub_self]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · omega
      · rfl
    | succ n ih =>
      have hn' : i.val + n ≤ j.val := by omega
      have ih' := ih hn'
      let idx : Fin (M + N - 1) := ⟨i.val + n, by omega⟩
      have hsplit : (∑ k : Fin (M + N - 1),
          if i.val ≤ k.val ∧ k.val < i.val + (n + 1) then
            (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ -
              (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
                ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
          else 0) =
          (∑ k : Fin (M + N - 1),
            if i.val ≤ k.val ∧ k.val < i.val + n then
              (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ -
                (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
                  ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
            else 0) +
            ((X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
                ⟨i.val + n, by omega⟩ ⟨i.val + n, by omega⟩ -
              (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
                ⟨i.val + n + 1, by omega⟩ ⟨i.val + n + 1, by omega⟩) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        have hidx1 : (if i.val ≤ idx.val ∧ idx.val < i.val + (n + 1) then
            (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨idx.val, by omega⟩ ⟨idx.val, by omega⟩ -
              (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
                ⟨idx.val + 1, by omega⟩ ⟨idx.val + 1, by omega⟩
            else 0) =
            (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
              ⟨i.val + n, by omega⟩ ⟨i.val + n, by omega⟩ -
            (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
              ⟨i.val + n + 1, by omega⟩ ⟨i.val + n + 1, by omega⟩ := by
          have hcond : i.val ≤ idx.val ∧ idx.val < i.val + (n + 1) := by dsimp [idx]; omega
          simp [idx, hcond]
        have hidx2 : (if i.val ≤ idx.val ∧ idx.val < i.val + n then
            (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨idx.val, by omega⟩ ⟨idx.val, by omega⟩ -
              (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
                ⟨idx.val + 1, by omega⟩ ⟨idx.val + 1, by omega⟩
            else 0) = 0 := by
          split_ifs with hfalse
          · dsimp [idx] at hfalse; omega
          · rfl
        rw [hidx1, hidx2, zero_add]
        have hrest : Finset.sum (Finset.univ.erase idx) (fun k : Fin (M + N - 1) ↦
            if i.val ≤ k.val ∧ k.val < i.val + (n + 1) then
              (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ -
                (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
                  ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
            else 0) =
            Finset.sum (Finset.univ.erase idx) (fun k : Fin (M + N - 1) ↦
              if i.val ≤ k.val ∧ k.val < i.val + n then
                (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ -
                  (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)
                    ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
              else 0) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : k.val ≠ i.val + n := fun heq ↦
            (Finset.mem_erase.mp hk).1 (Fin.ext (by dsimp [idx]; exact heq))
          by_cases hk1 : i.val ≤ k.val ∧ k.val < i.val + n
          · have hk2 : i.val ≤ k.val ∧ k.val < i.val + (n + 1) := ⟨hk1.1, by omega⟩
            simp [hk1, hk2]
          · have hk2 : ¬ (i.val ≤ k.val ∧ k.val < i.val + (n + 1)) := by omega
            simp [hk1, hk2]
        rw [hrest]
        ring
      rw [hsplit, ih']
      have hFin : (⟨i.val + (n + 1), by omega⟩ : Fin (M + N)) = ⟨i.val + n + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hFin]
      ring
  have hmain := hsum d (by omega)
  have hjFin : (⟨i.val + d, by omega⟩ : Fin (M + N)) = j := Fin.ext (by dsimp; omega)
  have h1 : (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨i.val + d, by omega⟩
      ⟨i.val + d, by omega⟩ = (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) j j :=
    congrArg (fun p : Fin (M + N) ↦ (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) p p) hjFin
  have h2 : (∑ k : Fin (M + N - 1),
      if i.val ≤ k.val ∧ k.val < i.val + d then
        (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ -
          (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      else 0) =
      ∑ k : Fin (M + N - 1),
        if i.val ≤ k.val ∧ k.val < j.val then
          (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ -
            (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
        else 0 := by
    simp only [hj_eq]
  rw [h2, h1] at hmain
  exact hmain.symm

/-- Positive root set `Δ_+` of `gl_{M|N}`. -/
def posRoots (M N : ℕ) : Set (Module.Dual ℂ (Cartan M N)) :=
  {α | ∃ i j : Fin (M + N), i < j ∧ α = rootVec M N i j}

theorem mem_posRoots_iff (M N : ℕ) (α : Module.Dual ℂ (Cartan M N)) :
    α ∈ posRoots M N ↔ ∃ i j : Fin (M + N), i < j ∧ α = rootVec M N i j := Iff.rfl

/-- Simple root set `Π` of `gl_{M|N}`. -/
noncomputable def simpleRoots (M N : ℕ) : Set (Module.Dual ℂ (Cartan M N)) :=
  Set.range (simpleRoot M N)

theorem mem_simpleRoots_iff (M N : ℕ) (α : Module.Dual ℂ (Cartan M N)) :
    α ∈ simpleRoots M N ↔ ∃ k : Fin (M + N - 1), simpleRoot M N k = α := Iff.rfl

/-- Root system `Δ` of `gl_{M|N}`. -/
def rootSystem (M N : ℕ) : Set (Module.Dual ℂ (Cartan M N)) :=
  {α | ∃ i j : Fin (M + N), i ≠ j ∧ α = rootVec M N i j}

theorem mem_rootSystem_iff (M N : ℕ) (α : Module.Dual ℂ (Cartan M N)) :
    α ∈ rootSystem M N ↔ ∃ i j : Fin (M + N), i ≠ j ∧ α = rootVec M N i j := Iff.rfl

/-- Positive roots belong to `posRoots M N`. -/
theorem rootVec_mem_posRoots {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rootVec M N i j ∈ posRoots M N := ⟨i, j, hij, rfl⟩

/-- Every simple root is a positive root. -/
theorem simpleRoot_mem_posRoots (M N : ℕ) (k : Fin (M + N - 1)) :
    simpleRoot M N k ∈ posRoots M N :=
  ⟨⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩, by simp [Fin.lt_def], rfl⟩

/-- Strict partial order `≺` on `k^*`: `β ≺ α` iff `α - β` is a nonempty sum of positive roots. -/
def ltWeight (M N : ℕ) (β α : Module.Dual ℂ (Cartan M N)) : Prop :=
  α - β ∈ AddSubsemigroup.closure (posRoots M N)

theorem ltWeight_def (M N : ℕ) (β α : Module.Dual ℂ (Cartan M N)) :
    ltWeight M N β α = (α - β ∈ AddSubsemigroup.closure (posRoots M N)) := rfl

private noncomputable def weightHeight (M N : ℕ) (α : Module.Dual ℂ (Cartan M N)) : ℝ :=
  ∑ i : Fin (M + N), ((M + N - i.val : ℕ) : ℝ) * (α (cartanUnit M N i)).re

private lemma weightHeight_add (M N : ℕ) (α β : Module.Dual ℂ (Cartan M N)) :
    weightHeight M N (α + β) = weightHeight M N α + weightHeight M N β := by
  simp only [weightHeight, LinearMap.add_apply, Complex.add_re, mul_add, Finset.sum_add_distrib]

private lemma weightHeight_posRoot {M N : ℕ} {α : Module.Dual ℂ (Cartan M N)}
    (hα : α ∈ posRoots M N) : 0 < weightHeight M N α := by
  obtain ⟨i, j, hij, rfl⟩ := hα
  have hsum : weightHeight M N (rootVec M N i j) =
      ((M + N - i.val : ℕ) : ℝ) - ((M + N - j.val : ℕ) : ℝ) := by
    simp only [weightHeight, rootVec_apply, coe_cartanUnit, matUnit_apply, and_self,
      Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
    have hre : ∀ a : Fin (M + N), ∑ r : Fin (M + N),
        ((M + N - r.val : ℕ) : ℝ) * (if r = a then (1 : ℂ) else 0).re =
          ((M + N - a.val : ℕ) : ℝ) := fun a ↦ by
      rw [Finset.sum_eq_single a]
      · simp
      · intro r _ hra; simp [hra]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hre i, hre j]
  rw [hsum]
  have hij' : i.val < j.val := hij
  have hjlt : j.val < M + N := j.isLt
  have hsub : (M + N - j.val : ℕ) < M + N - i.val := by omega
  have hreal : ((M + N - j.val : ℕ) : ℝ) < ((M + N - i.val : ℕ) : ℝ) := Nat.cast_lt.mpr hsub
  linarith

private lemma weightHeight_pos_of_mem_closure {M N : ℕ} {α : Module.Dual ℂ (Cartan M N)}
    (hα : α ∈ AddSubsemigroup.closure (posRoots M N)) : 0 < weightHeight M N α := by
  induction hα using AddSubsemigroup.closure_induction with
  | mem _ hx => exact weightHeight_posRoot hx
  | add x y _ _ hx hy =>
    rw [weightHeight_add]
    exact add_pos hx hy

/-- `ltWeight M N` is a strict partial order on `k^*`. -/
scoped instance instIsStrictOrderLtWeight (M N : ℕ) :
    IsStrictOrder (Module.Dual ℂ (Cartan M N)) (ltWeight M N) where
  irrefl α h := by
    rw [ltWeight_def, sub_self] at h
    have hpos := weightHeight_pos_of_mem_closure h
    have hzero : weightHeight M N (0 : Module.Dual ℂ (Cartan M N)) = 0 := by
      simp [weightHeight]
    linarith
  trans α β γ hab hbc := by
    rw [ltWeight_def] at hab hbc ⊢
    rw [show γ - α = (γ - β) + (β - α) by abel]
    exact AddSubsemigroup.add_mem _ hbc hab

/-- Every positive root satisfies `0 ≺ α_{ij}`. -/
theorem zero_ltWeight_rootVec {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    ltWeight M N 0 (rootVec M N i j) := by
  rw [ltWeight_def, sub_zero]
  exact AddSubsemigroup.subset_closure (rootVec_mem_posRoots hij)

/-- Every negative root satisfies `-α_{ij} ≺ 0`. -/
theorem neg_rootVec_ltWeight_zero {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    ltWeight M N (-rootVec M N i j) 0 := by
  rw [ltWeight_def, zero_sub, neg_neg]
  exact AddSubsemigroup.subset_closure (rootVec_mem_posRoots hij)

/-- Symmetric nondegenerate bilinear form `(· | ·)` on `k^*` defined by
`(Ξ_i | Ξ_j) = d_i δ_{ij}`. -/
noncomputable def bilinForm (M N : ℕ) :
    LinearMap.BilinForm ℂ (Module.Dual ℂ (Cartan M N)) :=
  LinearMap.mk₂ ℂ
    (fun α β ↦ ∑ i : Fin (M + N), (dIdx M i : ℂ) * α (cartanUnit M N i) * β (cartanUnit M N i))
    (fun α₁ α₂ β ↦ by
      simp only [LinearMap.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c α β ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)
    (fun α β₁ β₂ ↦ by
      simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c α β ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)

theorem bilinForm_apply (M N : ℕ) (α β : Module.Dual ℂ (Cartan M N)) :
    bilinForm M N α β =
      ∑ i : Fin (M + N),
        (dIdx M i : ℂ) * α (cartanUnit M N i) * β (cartanUnit M N i) := rfl

/-- `bilinForm M N` is symmetric. -/
theorem bilinForm_isSymm (M N : ℕ) : (bilinForm M N).IsSymm := by
  refine ⟨fun α β ↦ ?_⟩
  simp only [bilinForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `bilinForm M N` is nondegenerate. -/
theorem bilinForm_nondegenerate (M N : ℕ) : (bilinForm M N).Nondegenerate := by
  have hL : (bilinForm M N).SeparatingLeft := by
    intro α hα
    ext X
    have hcoord : ∀ i : Fin (M + N), α (cartanUnit M N i) = 0 := fun i ↦ by
      have hi := hα (dualBasis M N i)
      rw [bilinForm_apply] at hi
      have hterm : (∑ r : Fin (M + N),
          (dIdx M r : ℂ) * α (cartanUnit M N r) * dualBasis M N i (cartanUnit M N r)) =
          (dIdx M i : ℂ) * α (cartanUnit M N i) := by
        simp only [dualBasis_cartanUnit, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hri
          split_ifs with h
          · exact absurd h.symm hri
          · rfl
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      rw [hterm] at hi
      exact (mul_eq_zero.mp hi).resolve_left (dIdx_cast_ne_zero M i)
    have hX : X = ∑ i : Fin (M + N),
        ((X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) i i) • cartanUnit M N i :=
      (TauCeti.sum_smul_diagonalCartanBasis X).symm
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, smul_eq_mul, hcoord, mul_zero, Finset.sum_const_zero,
      LinearMap.zero_apply]
  refine ⟨hL, fun β hβ ↦ hL β fun α ↦ ?_⟩
  rw [(bilinForm_isSymm M N).eq β α]
  exact hβ α

/-- Equation `(Ξ_i | Ξ_j) = d_i δ_{ij}`. -/
@[simp] theorem bilinForm_dualBasis (M N : ℕ) (i j : Fin (M + N)) :
    bilinForm M N (dualBasis M N i) (dualBasis M N j) =
      if i = j then (dIdx M i : ℂ) else 0 := by
  rw [bilinForm_apply]
  simp only [dualBasis_cartanUnit, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  · intro r _ hri
    simp [hri.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Inner product formula (`arXiv.tex` line 151):
`(α_{ij} | α_{mn}) = d_i δ_{im} - d_j δ_{jm} - d_i δ_{in} + d_j δ_{jn}`. -/
theorem bilinForm_rootVec (M N : ℕ) (i j m n : Fin (M + N)) :
    bilinForm M N (rootVec M N i j) (rootVec M N m n) =
      (if i = m then (dIdx M i : ℂ) else 0) - (if j = m then (dIdx M j : ℂ) else 0) -
        (if i = n then (dIdx M i : ℂ) else 0) + (if j = n then (dIdx M j : ℂ) else 0) := by
  simp only [rootVec_eq_sub, map_sub, LinearMap.sub_apply, bilinForm_dualBasis]
  ring

/-- Equation `(\ref{bfa})`, part 1: `(α_{ij} | α_{jn}) = -d_j` for `i < j < n`. -/
theorem bilin_bfa_left (M N : ℕ) {i j n : Fin (M + N)} (hij : i < j) (hjn : j < n) :
    bilinForm M N (rootVec M N i j) (rootVec M N j n) = -(dIdx M j : ℂ) := by
  rw [bilinForm_rootVec]
  have him : i ≠ j := hij.ne
  have hin : i ≠ n := (hij.trans hjn).ne
  have hjn' : j ≠ n := hjn.ne
  simp [him, hin, hjn']

/-- Equation `(\ref{bfa})`, part 2: `(α_{ij} | α_{mi}) = -d_i` for `m < i < j`. -/
theorem bilin_bfa_right (M N : ℕ) {m i j : Fin (M + N)} (hmi : m < i) (hij : i < j) :
    bilinForm M N (rootVec M N i j) (rootVec M N m i) = -(dIdx M i : ℂ) := by
  rw [bilinForm_rootVec]
  have him : i ≠ m := hmi.ne'
  have hjm : j ≠ m := (hmi.trans hij).ne'
  have hji : j ≠ i := hij.ne'
  simp [him, hjm, hji]

/-- Equation `(\ref{bfb})`, part 1: `(α_{ij} | α_{in}) = d_i` for `j ≠ n`. -/
theorem bilin_bfb_left (M N : ℕ) {i j n : Fin (M + N)} (hij : i < j) (hin : i < n)
    (hjn : j ≠ n) :
    bilinForm M N (rootVec M N i j) (rootVec M N i n) = (dIdx M i : ℂ) := by
  rw [bilinForm_rootVec]
  simp [hij.ne', hin.ne, hjn]

/-- Equation `(\ref{bfb})`, part 2: `(α_{ij} | α_{ij}) = d_i + d_j` for `i < j`. -/
theorem bilin_bfb_self (M N : ℕ) {i j : Fin (M + N)} (hij : i < j) :
    bilinForm M N (rootVec M N i j) (rootVec M N i j) = (dIdx M i : ℂ) + (dIdx M j : ℂ) := by
  rw [bilinForm_rootVec]
  simp [hij.ne, hij.ne']

/-- Equation `(\ref{bfb})`, part 3: `(α_{ij} | α_{mj}) = d_j` for `i ≠ m`. -/
theorem bilin_bfb_right (M N : ℕ) {i j m : Fin (M + N)} (hij : i < j) (hmj : m < j)
    (him : i ≠ m) :
    bilinForm M N (rootVec M N i j) (rootVec M N m j) = (dIdx M j : ℂ) := by
  rw [bilinForm_rootVec]
  simp [him, hmj.ne', hij.ne]

/-- Disjoint root pairs are orthogonal (`arXiv.tex` line 158). -/
theorem bilin_eq_zero_of_disjoint (M N : ℕ) {i j m n : Fin (M + N)}
    (him : i ≠ m) (hin : i ≠ n) (hjm : j ≠ m) (hjn : j ≠ n) :
    bilinForm M N (rootVec M N i j) (rootVec M N m n) = 0 := by
  rw [bilinForm_rootVec]
  simp [him, hin, hjm, hjn]

end Papers.arxiv_2301_08574
