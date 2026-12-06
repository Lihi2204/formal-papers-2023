module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_13011.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Entropy Structure of Axial Products on $\mathbb{N}^2$ and $\mathcal{T}_2$ (`arXiv:2303.13011v1`)

This module formalizes Section 2.1 (`banaxialextension.tex` lines 271--382, Theorem 2.1) of:
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai,
*"The entropy structures of axial products on $\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1`.
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2303_13011

/-! ### 1. Cycle-branching transition matrix $A_{m,n}$ and phase projection -/

/-- The $(2^m + n - 1) \times (2^m + n - 1)$ cycle-branching transition matrix $A_{m,n}$ from
the proof of Theorem 2.1 (`banaxialextension.tex` lines 287--295, Figure 1 `mncycle.png`). -/
@[nolint defsWithUnderscore]
def cycleBranchMatrix (m n : ℕ) :
    Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ :=
  Matrix.of fun i j ↦
    if n = 1 then 1
    else if (i.1 < 2 ^ m ∧ j.1 = 2 ^ m) ∨
        (2 ^ m ≤ i.1 ∧ i.1 < 2 ^ m + n - 2 ∧ j.1 = i.1 + 1) ∨
        (i.1 = 2 ^ m + n - 2 ∧ j.1 < 2 ^ m) then 1
    else 0

theorem cycleBranchMatrix_def (m n : ℕ) :
    cycleBranchMatrix m n =
      Matrix.of fun i j ↦
        if n = 1 then 1
        else if (i.1 < 2 ^ m ∧ j.1 = 2 ^ m) ∨
            (2 ^ m ≤ i.1 ∧ i.1 < 2 ^ m + n - 2 ∧ j.1 = i.1 + 1) ∨
            (i.1 = 2 ^ m + n - 2 ∧ j.1 < 2 ^ m) then 1
        else 0 := by rfl

@[simp]
theorem cycleBranchMatrix_apply (m n : ℕ) (i j : Fin (2 ^ m + n - 1)) :
    cycleBranchMatrix m n i j =
      if n = 1 then 1
      else if (i.1 < 2 ^ m ∧ j.1 = 2 ^ m) ∨
          (2 ^ m ≤ i.1 ∧ i.1 < 2 ^ m + n - 2 ∧ j.1 = i.1 + 1) ∨
          (i.1 = 2 ^ m + n - 2 ∧ j.1 < 2 ^ m) then 1
      else 0 := by rfl

theorem isZeroOne_cycleBranchMatrix (m n : ℕ) : (cycleBranchMatrix m n).IsZeroOne := by
  intro i j; rw [cycleBranchMatrix_apply]; split_ifs <;> simp

/-- The cyclic phase projection mapping states $\{0, \dots, 2^m - 1\}$ to phase `0 : ZMod n`
and cycle states $2^m + p$ ($0 \le p < n - 1$) to phase `(p + 1 : ZMod n)`
(`banaxialextension.tex` lines 289--294, Figure 1). -/
@[nolint defsWithUnderscore]
def cycleBranchPhase (m n : ℕ) (i : Fin (2 ^ m + n - 1)) : ZMod n :=
  if i.1 < 2 ^ m then (0 : ZMod n) else ((i.1 - 2 ^ m + 1 : ℕ) : ZMod n)

theorem cycleBranchPhase_def (m n : ℕ) (i : Fin (2 ^ m + n - 1)) :
    cycleBranchPhase m n i =
      if i.1 < 2 ^ m then (0 : ZMod n) else ((i.1 - 2 ^ m + 1 : ℕ) : ZMod n) := by rfl

@[simp]
theorem cycleBranchPhase_of_lt (m n : ℕ) {i : Fin (2 ^ m + n - 1)} (hi : i.1 < 2 ^ m) :
    cycleBranchPhase m n i = 0 := by
  rw [cycleBranchPhase_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

@[simp]
theorem cycleBranchPhase_of_ge (m n : ℕ) {i : Fin (2 ^ m + n - 1)} (hi : 2 ^ m ≤ i.1) :
    cycleBranchPhase m n i = ((i.1 - 2 ^ m + 1 : ℕ) : ZMod n) := by
  rw [cycleBranchPhase_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)]

theorem val_cycleBranchPhase (m n : ℕ) (i : Fin (2 ^ m + n - 1)) :
    (cycleBranchPhase m n i).val = if i.1 < 2 ^ m then 0 else i.1 - 2 ^ m + 1 := by
  have hi_lt : i.1 < 2 ^ m + n - 1 := i.2
  split_ifs with hi
  · rw [cycleBranchPhase_of_lt m n hi, ZMod.val_zero]
  · rw [cycleBranchPhase_of_ge m n (not_lt.mp hi), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem cycleBranchPhase_eq_zero_iff (m n : ℕ) [NeZero n] (i : Fin (2 ^ m + n - 1)) :
    cycleBranchPhase m n i = 0 ↔ i.1 < 2 ^ m := by
  rw [← (ZMod.val_injective n).eq_iff, ZMod.val_zero, val_cycleBranchPhase]
  split_ifs with hi <;> simp [hi]

/-- Key phase characterization of transitions in `cycleBranchMatrix m n`:
$A_{i, j} = 1$ if and only if the phase advances by $+1 \pmod n$
(`banaxialextension.tex` lines 289--295). -/
theorem cycleBranchMatrix_eq_one_iff_phase (m n : ℕ) [NeZero n]
    (i j : Fin (2 ^ m + n - 1)) :
    cycleBranchMatrix m n i j = 1 ↔
      cycleBranchPhase m n j = cycleBranchPhase m n i + 1 := by
  have hn : 0 < n := NeZero.pos n
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hi_lt : i.1 < 2 ^ m + n - 1 := i.2
  have hj_lt : j.1 < 2 ^ m + n - 1 := j.2
  rw [cycleBranchMatrix_apply]
  by_cases hn1 : n = 1
  · subst hn1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact iff_of_true rfl (Subsingleton.elim _ _)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
    have hn2 : 2 ≤ n := by omega
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not]
    rw [← (ZMod.val_injective n).eq_iff, val_cycleBranchPhase m n j, ZMod.val_add,
      val_cycleBranchPhase m n i, ZMod.val_one'' hn1]
    by_cases hi1 : i.1 < 2 ^ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi1 h, Nat.mod_eq_of_lt hn2]
      by_cases hj1 : j.1 < 2 ^ m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1 h]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
      by_cases hi2 : i.1 < 2 ^ m + n - 2
      · rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hj1 : j.1 < 2 ^ m
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1 h]; omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1]; omega
      · have hmod : (i.1 - 2 ^ m + 1 + 1) % n = 0 := by
          have : i.1 - 2 ^ m + 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [hmod]
        by_cases hj1 : j.1 < 2 ^ m
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1 h]; omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1]; omega

/-- Canonical representative state in `Fin (2 ^ m + n - 1)` for each phase `p : ZMod n`. -/
@[nolint defsWithUnderscore]
def canonicalPhaseState (m n : ℕ) [NeZero n] (p : ZMod n) : Fin (2 ^ m + n - 1) :=
  ⟨if p.val = 0 then 0 else 2 ^ m + p.val - 1, by
    have hn : 0 < n := NeZero.pos n
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hp : p.val < n := ZMod.val_lt p
    split_ifs <;> omega⟩

@[simp]
theorem cycleBranchPhase_canonicalPhaseState (m n : ℕ) [NeZero n] (p : ZMod n) :
    cycleBranchPhase m n (canonicalPhaseState m n p) = p := by
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  apply ZMod.val_injective n
  rw [val_cycleBranchPhase, canonicalPhaseState]; dsimp only
  split_ifs with h1 h2 h2 <;> omega

theorem eq_of_cycleBranchPhase_eq_of_ne_zero {m n : ℕ} [NeZero n]
    {i j : Fin (2 ^ m + n - 1)} (hp : cycleBranchPhase m n i ≠ 0)
    (hij : cycleBranchPhase m n i = cycleBranchPhase m n j) :
    i = j := by
  have hi : ¬ i.1 < 2 ^ m := by rwa [← cycleBranchPhase_eq_zero_iff m n i]
  have hj : ¬ j.1 < 2 ^ m := by rw [← cycleBranchPhase_eq_zero_iff m n j, ← hij]; exact hp
  have hval := congrArg ZMod.val hij
  rw [val_cycleBranchPhase, val_cycleBranchPhase,
    ite_eq_right_iff.mpr fun h ↦ absurd h hi,
    ite_eq_right_iff.mpr fun h ↦ absurd h hj] at hval
  ext; omega

theorem card_cycleBranchPhase_fiber (m n : ℕ) [NeZero n] (p : ZMod n) :
    Fintype.card {i : Fin (2 ^ m + n - 1) // cycleBranchPhase m n i = p} =
      if p = 0 then 2 ^ m else 1 := by
  have hn : 0 < n := NeZero.pos n
  split_ifs with hp
  · subst hp
    let e : {i : Fin (2 ^ m + n - 1) // cycleBranchPhase m n i = 0} ≃ Fin (2 ^ m) :=
      { toFun := fun s ↦ ⟨s.1.1, (cycleBranchPhase_eq_zero_iff m n s.1).mp s.2⟩
        invFun := fun r ↦
          ⟨⟨r.1, by have hr := r.2; omega⟩,
            (cycleBranchPhase_eq_zero_iff m n ⟨r.1, by have hr := r.2; omega⟩).mpr r.2⟩
        left_inv := fun s ↦ by ext; rfl
        right_inv := fun r ↦ by ext; rfl }
    exact (Fintype.card_congr e).trans (Fintype.card_fin (2 ^ m))
  · let _ : Unique {i : Fin (2 ^ m + n - 1) // cycleBranchPhase m n i = p} :=
      { default := ⟨canonicalPhaseState m n p, cycleBranchPhase_canonicalPhaseState m n p⟩
        uniq := fun s ↦ Subtype.ext (eq_of_cycleBranchPhase_eq_of_ne_zero
          (by rw [s.2]; exact hp)
          (s.2.trans (cycleBranchPhase_canonicalPhaseState m n p).symm)) }
    exact Fintype.card_unique

theorem exists_admissibleWordsBetween_cycleBranchMatrix (m n : ℕ) [NeZero n]
    (a b : Fin (2 ^ m + n - 1)) {k : ℕ} (hk : 1 ≤ k)
    (hphase : (k : ZMod n) = cycleBranchPhase m n b - cycleBranchPhase m n a) :
    (admissibleWordsBetween (cycleBranchMatrix m n) k a b).Nonempty := by
  let w : Fin (k + 1) → Fin (2 ^ m + n - 1) := fun t ↦
    if t.1 = 0 then a
    else if t.1 = k then b
    else canonicalPhaseState m n (cycleBranchPhase m n a + (t.1 : ZMod n))
  have hw_phase : ∀ t : Fin (k + 1),
      cycleBranchPhase m n (w t) = cycleBranchPhase m n a + (t.1 : ZMod n) := by
    intro t; dsimp [w]; split_ifs with ht0 htk
    · simp [ht0]
    · rw [htk, hphase, add_sub_cancel]
    · exact cycleBranchPhase_canonicalPhaseState m n _
  refine ⟨w, (mem_admissibleWordsBetween_iff.trans (and_congr_left' mem_admissibleWords_iff)).mpr
    ⟨fun t ↦ ?_, by dsimp [w], ?_⟩⟩
  · rw [cycleBranchMatrix_eq_one_iff_phase, hw_phase t.succ, hw_phase t.castSucc,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_assoc]
  · dsimp [w]
    have hk0 : k ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- `cycleBranchMatrix m n` is irreducible for all `m` and `n ≥ 1`. -/
theorem isIrreducibleNat_cycleBranchMatrix (m n : ℕ) [NeZero n] :
    (cycleBranchMatrix m n).IsIrreducibleNat := by
  have hn : 0 < n := NeZero.pos n
  rw [Matrix.isIrreducibleNat_iff]
  intro a b
  let δ := (cycleBranchPhase m n b - cycleBranchPhase m n a).val
  refine ⟨n + δ, by omega, ?_⟩
  rw [natPow_pos_iff_admissibleWordsBetween_nonempty (isZeroOne_cycleBranchMatrix m n)]
  refine exists_admissibleWordsBetween_cycleBranchMatrix m n a b (by omega) ?_
  dsimp [δ]; rw [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]

/-! ### 2. Rectangle complexity and entropy of $X_{m,n} \otimes X_{m,n}$ on $\mathbb{N}^2$ -/

/-- The one-sided topological Markov shift $X_{m,n} = X_{A_{m,n}}$ associated to
`cycleBranchMatrix m n` (`banaxialextension.tex` line 287). -/
@[nolint defsWithUnderscore]
def cycleBranchShift (m n : ℕ) : Subshift (Fin (2 ^ m + n - 1)) ℕ :=
  oneSidedMarkovShift (cycleBranchMatrix m n)

theorem cycleBranchShift_def (m n : ℕ) :
    cycleBranchShift m n = oneSidedMarkovShift (cycleBranchMatrix m n) := by rfl

@[simp]
theorem mem_cycleBranchShift_iff (m n : ℕ) [NeZero n]
    {x : ℕ → Fin (2 ^ m + n - 1)} :
    x ∈ cycleBranchShift m n ↔
      ∀ k : ℕ, cycleBranchPhase m n (x (k + 1)) = cycleBranchPhase m n (x k) + 1 := by
  rw [cycleBranchShift_def, mem_oneSidedMarkovShift_iff]
  exact forall_congr' fun k ↦ cycleBranchMatrix_eq_one_iff_phase m n (x k) (x (k + 1))

theorem mem_isotropicLatticeAxialProduct_cycleBranchShift_iff (m n : ℕ) [NeZero n]
    {x : (Fin 2 → ℕ) → Fin (2 ^ m + n - 1)} :
    x ∈ isotropicLatticeAxialProduct 2 (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1))) ↔
      ∀ g : Fin 2 → ℕ,
        cycleBranchPhase m n (x g) =
          cycleBranchPhase m n (x 0) + ((g 0 + g 1 : ℕ) : ZMod n) := by
  rw [isotropicLatticeAxialProduct_def, mem_latticeAxialProduct_iff]
  simp only [SetLike.mem_coe, mem_cycleBranchShift_iff, latticeRay_apply]
  constructor
  · intro hx g
    have hstep0 : ∀ a b : ℕ,
        cycleBranchPhase m n (x ![a + 1, b]) = cycleBranchPhase m n (x ![a, b]) + 1 := by
      intro a b; have h := hx ![a, b] 0 0
      have h1 : Function.update (![a, b] : Fin 2 → ℕ) 0 (![a, b] 0 + (0 + 1)) = ![a + 1, b] := by
        ext i; fin_cases i <;> rfl
      have h0 : Function.update (![a, b] : Fin 2 → ℕ) 0 (![a, b] 0 + 0) = ![a, b] := by
        ext i; fin_cases i <;> rfl
      rwa [h1, h0] at h
    have hstep1 : ∀ a b : ℕ,
        cycleBranchPhase m n (x ![a, b + 1]) = cycleBranchPhase m n (x ![a, b]) + 1 := by
      intro a b; have h := hx ![a, b] 1 0
      have h1 : Function.update (![a, b] : Fin 2 → ℕ) 1 (![a, b] 1 + (0 + 1)) = ![a, b + 1] := by
        ext i; fin_cases i <;> rfl
      have h0 : Function.update (![a, b] : Fin 2 → ℕ) 1 (![a, b] 1 + 0) = ![a, b] := by
        ext i; fin_cases i <;> rfl
      rwa [h1, h0] at h
    have hind0 : ∀ a : ℕ,
        cycleBranchPhase m n (x ![a, 0]) = cycleBranchPhase m n (x ![0, 0]) + (a : ZMod n) := by
      intro a; induction a with
      | zero => simp
      | succ a ih => rw [hstep0 a 0, ih, Nat.cast_add, Nat.cast_one, add_assoc]
    have hind1 : ∀ a b : ℕ,
        cycleBranchPhase m n (x ![a, b]) =
          cycleBranchPhase m n (x ![0, 0]) + ((a + b : ℕ) : ZMod n) := by
      intro a b; induction b with
      | zero => simpa using hind0 a
      | succ b ih => rw [hstep1 a b, ih]; push_cast; ring
    have hg : g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
    have h0 : (0 : Fin 2 → ℕ) = ![0, 0] := by ext i; fin_cases i <;> rfl
    have h := hind1 (g 0) (g 1); rwa [← hg, ← h0] at h
  · intro hx g i k
    rw [hx (Function.update g i (g i + (k + 1))), hx (Function.update g i (g i + k))]
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Function.update_self]
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [Function.update_of_ne hne01, Function.update_of_ne hne01.symm]
      push_cast; ring

private def rectZeroPhaseCount (n M K : ℕ) (p₀ : ZMod n) : ℕ :=
  ((latticeRect2D M K).filter fun g ↦ p₀ + ((g 0 + g 1 : ℕ) : ZMod n) = 0).card

private theorem mem_admissibleBlocks_latticeRect2D_cycleBranch_iff (m n : ℕ) [NeZero n]
    {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {u : latticeRect2D M K → Fin (2 ^ m + n - 1)} :
    u ∈ admissibleBlocks
        (isotropicLatticeAxialProduct 2
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1))))
        (latticeRect2D M K) ↔
      ∀ g : latticeRect2D M K,
        cycleBranchPhase m n (u g) =
          cycleBranchPhase m n (u ⟨0, mem_latticeRect2D.mpr ⟨hM, hK⟩⟩) +
            ((g.1 0 + g.1 1 : ℕ) : ZMod n) := by
  have h0 : (0 : Fin 2 → ℕ) ∈ latticeRect2D M K := mem_latticeRect2D.mpr ⟨hM, hK⟩
  rw [mem_admissibleBlocks_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ g
    exact (mem_isotropicLatticeAxialProduct_cycleBranchShift_iff m n).mp hx g.1
  · intro hu
    let p₀ := cycleBranchPhase m n (u ⟨0, h0⟩)
    let x : (Fin 2 → ℕ) → Fin (2 ^ m + n - 1) := fun g ↦
      if hg : g ∈ latticeRect2D M K then u ⟨g, hg⟩
      else canonicalPhaseState m n (p₀ + ((g 0 + g 1 : ℕ) : ZMod n))
    have hx_phase : ∀ g : Fin 2 → ℕ,
        cycleBranchPhase m n (x g) = p₀ + ((g 0 + g 1 : ℕ) : ZMod n) := by
      intro g; dsimp [x]; split_ifs with hg
      · exact hu ⟨g, hg⟩
      · exact cycleBranchPhase_canonicalPhaseState m n _
    refine ⟨x, (mem_isotropicLatticeAxialProduct_cycleBranchShift_iff m n).mpr fun g ↦ ?_, ?_⟩
    · rw [hx_phase g, hx_phase 0]; simp
    · funext g; dsimp only [x]; split_ifs with hg
      · rfl
      · exact absurd g.2 hg

private theorem projCard_latticeRect2D_eq_sum_pow (m n : ℕ) [NeZero n]
    {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) :
    projCard (latticeRect2D M K)
        (isotropicLatticeAxialProduct 2
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))) =
      ∑ p₀ : ZMod n, (2 ^ m) ^ (rectZeroPhaseCount n M K p₀) := by
  classical
  have h0 : (0 : Fin 2 → ℕ) ∈ latticeRect2D M K := mem_latticeRect2D.mpr ⟨hM, hK⟩
  rw [projCard_def, Nat.card_eq_fintype_card,
    ← Fintype.card_congr
      (Equiv.sigmaFiberEquiv fun u : admissibleBlocks
        (isotropicLatticeAxialProduct 2
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1))))
        (latticeRect2D M K) ↦ cycleBranchPhase m n (u.1 ⟨0, h0⟩)),
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
  let FiberFamily :=
    ∀ g : latticeRect2D M K,
      {s : Fin (2 ^ m + n - 1) //
        cycleBranchPhase m n s = p₀ + ((g.1 0 + g.1 1 : ℕ) : ZMod n)}
  let e : {u : admissibleBlocks
      (isotropicLatticeAxialProduct 2
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1))))
      (latticeRect2D M K) // cycleBranchPhase m n (u.1 ⟨0, h0⟩) = p₀} ≃ FiberFamily :=
    { toFun := fun ⟨u, hp₀⟩ g ↦
        ⟨u.1 g, by
          have hg := (mem_admissibleBlocks_latticeRect2D_cycleBranch_iff m n hM hK).mp u.2 g
          rwa [hp₀] at hg⟩
      invFun := fun f ↦
        have h0_eq : cycleBranchPhase m n (f ⟨0, h0⟩).1 = p₀ := by simpa using (f ⟨0, h0⟩).2
        ⟨⟨fun g ↦ (f g).1,
          (mem_admissibleBlocks_latticeRect2D_cycleBranch_iff m n hM hK).mpr fun g ↦ by
            rw [(f g).2, h0_eq]⟩, h0_eq⟩
      left_inv := fun ⟨u, _⟩ ↦ by ext g; rfl
      right_inv := fun f ↦ by ext g; rfl }
  rw [Fintype.card_congr e]; dsimp [FiberFamily]; rw [Fintype.card_pi]
  simp only [card_cycleBranchPhase_fiber]
  rw [Finset.prod_coe_sort (latticeRect2D M K)
    (fun g ↦ if p₀ + ((g 0 + g 1 : ℕ) : ZMod n) = 0 then 2 ^ m else 1),
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, rectZeroPhaseCount]

private theorem card_filter_range_mul_zmod_eq (n k : ℕ) [NeZero n] (q : ZMod n) :
    ((Finset.range (k * n)).filter fun a : ℕ ↦ (a : ZMod n) = q).card = k := by
  have hn : 0 < n := NeZero.pos n
  have hq : q.val < n := ZMod.val_lt q
  have hbij :
      Finset.image (fun t : ℕ ↦ t * n + q.val) (Finset.range k) =
        (Finset.range (k * n)).filter fun a : ℕ ↦ (a : ZMod n) = q := by
    ext a; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨by nlinarith, ?_⟩
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        ZMod.natCast_zmod_val]
    · rintro ⟨ha, hqa⟩
      refine ⟨a / n, Nat.div_lt_of_lt_mul (by linarith), ?_⟩
      have hmod : a % n = q.val := by
        have := congrArg ZMod.val hqa; rwa [ZMod.val_natCast] at this
      have hdiv := Nat.div_add_mod a n; nlinarith
  rw [← hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ by nlinarith), Finset.card_range]

private theorem card_filter_range_zmod_bounds (n L : ℕ) [NeZero n] (q : ZMod n) :
    L / n ≤ ((Finset.range L).filter fun a : ℕ ↦ (a : ZMod n) = q).card ∧
      ((Finset.range L).filter fun a : ℕ ↦ (a : ZMod n) = q).card ≤ L / n + 1 := by
  have hn : 0 < n := NeZero.pos n
  have hq : q.val < n := ZMod.val_lt q
  constructor
  · have hsub :
        Finset.image (fun t : ℕ ↦ t * n + q.val) (Finset.range (L / n)) ⊆
          (Finset.range L).filter fun a : ℕ ↦ (a : ZMod n) = q := by
      intro a; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      rintro ⟨t, ht, rfl⟩
      have htn : (t + 1) * n ≤ L :=
        le_trans (Nat.mul_le_mul_right n ht) (Nat.div_mul_le_self L n)
      refine ⟨by nlinarith, ?_⟩
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        ZMod.natCast_zmod_val]
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ by nlinarith),
      Finset.card_range] at hcard
  · have hsub :
        Finset.image (fun a : ℕ ↦ a / n)
          ((Finset.range L).filter fun a : ℕ ↦ (a : ZMod n) = q) ⊆
          Finset.range (L / n + 1) := by
      intro t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      rintro ⟨a, ⟨ha, _⟩, rfl⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt ha))
    have hinj : Set.InjOn (fun a : ℕ ↦ a / n)
        ↑((Finset.range L).filter fun a : ℕ ↦ (a : ZMod n) = q) := by
      intro a₁ ha₁ a₂ ha₂ hdiv
      simp only [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      have hm₁ : a₁ % n = q.val := by
        have := congrArg ZMod.val ha₁.2; rwa [ZMod.val_natCast] at this
      have hm₂ : a₂ % n = q.val := by
        have := congrArg ZMod.val ha₂.2; rwa [ZMod.val_natCast] at this
      have hd₁ := Nat.div_add_mod a₁ n
      have hd₂ := Nat.div_add_mod a₂ n
      have hdiv_eq : a₁ / n = a₂ / n := hdiv
      rw [hdiv_eq, hm₁] at hd₁; rw [hm₂] at hd₂
      exact hd₁.symm.trans hd₂
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard

private theorem rectZeroPhaseCount_eq_sum (n M K : ℕ) (p₀ : ZMod n) :
    rectZeroPhaseCount n M K p₀ =
      ∑ b ∈ Finset.range K,
        ((Finset.range M).filter fun a : ℕ ↦ (a : ZMod n) = -p₀ - (b : ZMod n)).card := by
  rw [rectZeroPhaseCount]
  let e : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
    { toFun := fun g ↦ (g 0, g 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ rfl }
  have hmap :
      ((latticeRect2D M K).filter fun g ↦ p₀ + ((g 0 + g 1 : ℕ) : ZMod n) = 0).map
          e.toEmbedding =
        (Finset.range M ×ˢ Finset.range K).filter
          fun p : ℕ × ℕ ↦ (p.1 : ZMod n) = -p₀ - (p.2 : ZMod n) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, mem_latticeRect2D,
      Finset.mem_product, Finset.mem_range, e]
    refine and_congr_right fun _ ↦ ?_
    change p₀ + ((a + b : ℕ) : ZMod n) = 0 ↔ (a : ZMod n) = -p₀ - (b : ZMod n)
    rw [Nat.cast_add]; constructor <;> intro h <;> linear_combination h
  rw [← Finset.card_map e.toEmbedding, hmap, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.card_filter]

/-- Exact rectangle complexity of $X_{m,n} \otimes X_{m,n}$ on $\mathbb{Z}_{kn \times k}$
(`banaxialextension.tex` lines 305--314):
$|\mathcal{P}(\mathbb{Z}_{kn \times k}, X_{m,n} \otimes X_{m,n})| = n (2^m)^{k^2}$. -/
theorem projCard_latticeRect2D_cycleBranch (m n k : ℕ) [NeZero n] (hk : 1 ≤ k) :
    projCard (latticeRect2D (k * n) k)
        (isotropicLatticeAxialProduct 2
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))) =
      n * (2 ^ m) ^ (k ^ 2) := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [projCard_latticeRect2D_eq_sum_pow m n (by nlinarith) hk]
  have hcount : ∀ p₀ : ZMod n, rectZeroPhaseCount n (k * n) k p₀ = k ^ 2 := by
    intro p₀; rw [rectZeroPhaseCount_eq_sum]
    simp only [card_filter_range_mul_zmod_eq, Finset.sum_const, Finset.card_range,
      smul_eq_mul, sq]
  simp [hcount, ZMod.card]

private theorem projCard_latticeCube_cycleBranch_bounds (m n L : ℕ) [NeZero n] (hL : 1 ≤ L) :
    n * (2 ^ m) ^ (L * (L / n)) ≤
      projCard (latticeCube 2 L)
        (isotropicLatticeAxialProduct 2
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))) ∧
    projCard (latticeCube 2 L)
        (isotropicLatticeAxialProduct 2
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))) ≤
      n * (2 ^ m) ^ (L * (L / n + 1)) := by
  have hcube : latticeCube 2 L = latticeRect2D L L := by ext g; simp [Fin.forall_fin_two]
  rw [hcube, projCard_latticeRect2D_eq_sum_pow m n hL hL]
  have hbounds : ∀ p₀ : ZMod n,
      L * (L / n) ≤ rectZeroPhaseCount n L L p₀ ∧
        rectZeroPhaseCount n L L p₀ ≤ L * (L / n + 1) := by
    intro p₀; rw [rectZeroPhaseCount_eq_sum]
    refine ⟨le_trans (by simp) (Finset.sum_le_sum fun b _ ↦
        (card_filter_range_zmod_bounds n L _).1),
      le_trans (Finset.sum_le_sum fun b _ ↦
        (card_filter_range_zmod_bounds n L _).2) (by simp)⟩
  refine ⟨le_trans (by simp [ZMod.card])
      (Finset.sum_le_sum fun p₀ _ ↦
        Nat.pow_le_pow_right Nat.one_le_two_pow (hbounds p₀).1),
    le_trans (Finset.sum_le_sum fun p₀ _ ↦
      Nat.pow_le_pow_right Nat.one_le_two_pow (hbounds p₀).2) (by simp [ZMod.card])⟩

private theorem tendsto_nat_div_div_self (n : ℕ) [NeZero n] :
    Tendsto (fun L : ℕ ↦ (((L + 1) / n : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv : Tendsto (fun L : ℕ ↦ 1 / ((L + 1 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlow :
      Tendsto (fun L : ℕ ↦ (1 / (n : ℝ)) - 1 / ((L + 1 : ℕ) : ℝ))
        atTop (𝓝 (1 / (n : ℝ))) := by simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun L ↦ ?_) (fun L ↦ ?_)
  · have hL : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have h1 : L + 1 < (L + 1) / n * n + n := Nat.lt_div_mul_add (NeZero.pos n)
    have h2 : ((L + 1 : ℕ) : ℝ) ≤ (((L + 1) / n : ℕ) : ℝ) * (n : ℝ) + (n : ℝ) := by
      exact_mod_cast le_of_lt h1
    have h3 : ((L + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ (((L + 1) / n : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]; linarith
    have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hL)
    have h5 : (((L + 1 : ℕ) : ℝ) / (n : ℝ) - 1) / ((L + 1 : ℕ) : ℝ) =
        1 / (n : ℝ) - 1 / ((L + 1 : ℕ) : ℝ) := by
      rw [sub_div, div_right_comm, div_self (ne_of_gt hL)]
    rwa [h5] at h4
  · have hL : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hle : (((L + 1) / n : ℕ) : ℝ) * (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (L + 1) n
    rw [div_le_div_iff₀ hL hn_pos]; linarith

/-- Topological entropy of $X_{m,n} \otimes X_{m,n}$ on $\mathbb{N}^2$ equals
$\frac{m \log 2}{n}$ (`banaxialextension.tex` lines 316--322). -/
theorem hasLatticeEntropy_isotropic_cycleBranch (m n : ℕ) [NeZero n] :
    HasLatticeEntropy
      (isotropicLatticeAxialProduct 2
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1))))
      ((m : ℝ) * Real.log 2 / (n : ℝ)) := by
  rw [hasLatticeEntropy_def]
  have hn_pos : 0 < n := NeZero.pos n
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let f_low : ℕ → ℝ := fun L ↦
    (((L + 1) / n : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.log 2)
  let f_high : ℕ → ℝ := fun L ↦
    Real.log (n : ℝ) * (1 / ((L + 1 : ℕ) : ℝ)) ^ 2 +
      ((((L + 1) / n : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) + 1 / ((L + 1 : ℕ) : ℝ)) *
        ((m : ℝ) * Real.log 2)
  have hlim_low : Tendsto f_low atTop (𝓝 ((m : ℝ) * Real.log 2 / (n : ℝ))) := by
    have h := (tendsto_nat_div_div_self n).mul
      (tendsto_const_nhds (x := (m : ℝ) * Real.log 2))
    simpa [f_low, div_eq_inv_mul, mul_comm, mul_left_comm] using h
  have hlim_high : Tendsto f_high atTop (𝓝 ((m : ℝ) * Real.log 2 / (n : ℝ))) := by
    have hinv : Tendsto (fun L : ℕ ↦ 1 / ((L + 1 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 : Tendsto (fun L : ℕ ↦ Real.log (n : ℝ) * (1 / ((L + 1 : ℕ) : ℝ)) ^ 2)
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul (hinv.pow 2)
    have h2 : Tendsto
        (fun L : ℕ ↦
          ((((L + 1) / n : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) + 1 / ((L + 1 : ℕ) : ℝ)) *
            ((m : ℝ) * Real.log 2))
        atTop (𝓝 ((m : ℝ) * Real.log 2 / (n : ℝ))) := by
      have := ((tendsto_nat_div_div_self n).add hinv).mul
        (tendsto_const_nhds (x := (m : ℝ) * Real.log 2))
      simpa [div_eq_inv_mul, mul_comm, mul_left_comm] using this
    simpa [f_high] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low hlim_high
    (fun L ↦ ?_) (fun L ↦ ?_)
  · have hL1 : 1 ≤ L + 1 := Nat.succ_le_succ (Nat.zero_le L)
    have hb := (projCard_latticeCube_cycleBranch_bounds m n (L + 1) hL1).1
    have hpow_pos : (0 : ℝ) < (((2 ^ m) ^ ((L + 1) * ((L + 1) / n)) : ℕ) : ℝ) := by positivity
    have hle_nat := le_trans (Nat.le_mul_of_pos_left _ hn_pos) hb
    have hlog := Real.log_le_log hpow_pos (Nat.cast_le.mpr hle_nat)
    rw [latticeEntropyRatio_def, card_latticeCube]
    push_cast at hlog ⊢; rw [Real.log_pow, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ 2)
    refine le_trans ?_ hdiv
    dsimp [f_low]; push_cast; field_simp; ring_nf; exact le_rfl
  · have hL1 : 1 ≤ L + 1 := Nat.succ_le_succ (Nat.zero_le L)
    have hb := (projCard_latticeCube_cycleBranch_bounds m n (L + 1) hL1).2
    have hb1 := (projCard_latticeCube_cycleBranch_bounds m n (L + 1) hL1).1
    have hcard_pos :
        (0 : ℝ) <
          (projCard (latticeCube 2 (L + 1))
            (isotropicLatticeAxialProduct 2
              (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))) : ℝ) := by
      have : 0 < n * (2 ^ m) ^ ((L + 1) * ((L + 1) / n)) := by positivity
      exact Nat.cast_pos.mpr (lt_of_lt_of_le this hb1)
    have hlog := Real.log_le_log hcard_pos (Nat.cast_le.mpr hb)
    rw [latticeEntropyRatio_def, card_latticeCube]
    push_cast at hlog ⊢
    rw [Real.log_mul (ne_of_gt hn_real) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ 2)
    refine le_trans hdiv ?_
    dsimp [f_high]; push_cast; field_simp; ring_nf; exact le_rfl

theorem latticeEntropy_isotropic_cycleBranch (m n : ℕ) [NeZero n] :
    latticeEntropy
        (isotropicLatticeAxialProduct 2
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))) =
      (m : ℝ) * Real.log 2 / (n : ℝ) :=
  (hasLatticeEntropy_isotropic_cycleBranch m n).latticeEntropy_eq

theorem hasLatticeEntropy_nonneg {d : ℕ} {A : Type*} [Finite A]
    {X : Set ((Fin d → ℕ) → A)} (hX : X.Nonempty) {h : ℝ}
    (hent : HasLatticeEntropy X h) :
    0 ≤ h := by
  have _ : Fintype A := Fintype.ofFinite A
  rw [hasLatticeEntropy_def] at hent
  refine ge_of_tendsto' hent fun n ↦ ?_
  rw [latticeEntropyRatio_def]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rcases hX with ⟨x, hx⟩
  have hmem : (fun g : latticeCube d (n + 1) ↦ x g.1) ∈
      admissibleBlocks X (latticeCube d (n + 1)) :=
    mem_admissibleBlocks_iff.mpr ⟨x, hx, rfl⟩
  have hpos : 1 ≤ projCard (latticeCube d (n + 1)) X := by
    rw [projCard_def]
    exact Nat.succ_le_of_lt (@Nat.card_pos _ ⟨⟨_, hmem⟩⟩ _)
  exact_mod_cast hpos

theorem closure_pos_nat_rat_mul_eq_Ici {c : ℝ} (hc : 0 < c) :
    closure {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ n : ℕ, 1 ≤ n ∧ x = (m : ℝ) * c / (n : ℝ)} =
      Set.Ici 0 := by
  apply Set.Subset.antisymm
  · rw [isClosed_Ici.closure_subset_iff]
    rintro _ ⟨m, _, n, _, rfl⟩
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) (le_of_lt hc)) (Nat.cast_nonneg n)
  · intro y hy
    rw [Set.mem_Ici] at hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * c / ε)
    have hn1 : 1 ≤ n := by
      by_contra h
      have hn0 : n = 0 := by omega
      subst hn0
      have : 0 < 2 * c / ε := by positivity
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hstep : c / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]; have := (div_lt_iff₀ hε).mp hn; linarith
    let m := Nat.floor (y * (n : ℝ) / c) + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    refine ⟨(m : ℝ) * c / (n : ℝ), ⟨m, hm1, n, hn1, rfl⟩, ?_⟩
    rw [Real.dist_eq]
    have hfl_le : (Nat.floor (y * (n : ℝ) / c) : ℝ) ≤ y * (n : ℝ) / c :=
      Nat.floor_le (by positivity)
    have hlt_fl : y * (n : ℝ) / c < (Nat.floor (y * (n : ℝ) / c) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hm_cast : (m : ℝ) = (Nat.floor (y * (n : ℝ) / c) : ℝ) + 1 := by
      dsimp [m]; push_cast; rfl
    have hlow : y < (m : ℝ) * c / (n : ℝ) := by
      rw [hm_cast, lt_div_iff₀ hn_pos]; have := (div_lt_iff₀ hc).mp hlt_fl; linarith
    have hhigh : (m : ℝ) * c / (n : ℝ) ≤ y + c / (n : ℝ) := by
      rw [hm_cast, add_mul, add_div, one_mul, add_le_add_iff_right, div_le_iff₀ hn_pos]
      have := (le_div_iff₀ hc).mp hfl_le; linarith
    rw [abs_of_neg (by linarith)]; linarith

theorem mul_log_two_div_mem_isotropicLatticeExtensionEntropySet (m n : ℕ) (hn : 1 ≤ n) :
    (m : ℝ) * Real.log 2 / (n : ℝ) ∈ isotropicLatticeExtensionEntropySet 2 0 := by
  have : NeZero n := ⟨by omega⟩
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [isotropicLatticeExtensionEntropySet_def]
  refine ⟨2 ^ m + n - 1, by omega, cycleBranchMatrix m n, isZeroOne_cycleBranchMatrix m n, ?_⟩
  have hfull :
      fullLatticeAxialExtension 2 0
          (fun _ ↦ (oneSidedMarkovShift (cycleBranchMatrix m n) :
            Set (ℕ → Fin (2 ^ m + n - 1)))) =
        isotropicLatticeAxialProduct 2
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1))) := by
    rw [fullLatticeAxialExtension_def, isotropicLatticeAxialProduct_def]
    congr 1; ext i
    rw [fullAxialFactors_of_le _ (Nat.zero_le _), cycleBranchShift_def]
  rw [hfull]
  refine ⟨⟨fun g ↦ canonicalPhaseState m n (((g 0 + g 1 : ℕ) : ZMod n)), ?_⟩,
    hasLatticeEntropy_isotropic_cycleBranch m n⟩
  rw [mem_isotropicLatticeAxialProduct_cycleBranchShift_iff]; intro g; simp

theorem isotropicLatticeExtensionEntropySet_subset (d r : ℕ) :
    isotropicLatticeExtensionEntropySet d r ⊆ latticeExtensionEntropySet d r := by
  intro h hh
  rw [isotropicLatticeExtensionEntropySet_def] at hh
  rw [latticeExtensionEntropySet_def]
  rcases hh with ⟨k, hk, M, hM, hne, hent⟩
  exact ⟨k, hk, fun _ ↦ M, fun _ ↦ hM, hne, hent⟩

/-- **Theorem 2.1, Part 1** (`banaxialextension.tex` lines 283, 323):
$\overline{\mathbf{H}_i^{2,0}} = [0, \infty)$. -/
theorem closure_isotropicLatticeExtensionEntropySet_two_zero :
    closure (isotropicLatticeExtensionEntropySet 2 0) = Set.Ici (0 : ℝ) := by
  apply Set.Subset.antisymm
  · rw [isClosed_Ici.closure_subset_iff]
    intro h hh; rw [isotropicLatticeExtensionEntropySet_def] at hh
    rcases hh with ⟨k, _, M, _, hne, hent⟩
    exact hasLatticeEntropy_nonneg hne hent
  · rw [← closure_pos_nat_rat_mul_eq_Ici (Real.log_pos one_lt_two)]
    refine closure_mono ?_
    rintro _ ⟨m, _, n, hn, rfl⟩
    exact mul_log_two_div_mem_isotropicLatticeExtensionEntropySet m n hn

/-- **Theorem 2.1, Part 2** (`banaxialextension.tex` lines 283, 325--326):
$\overline{\mathbf{H}^{2,0}} = [0, \infty)$. -/
theorem closure_latticeExtensionEntropySet_two_zero :
    closure (latticeExtensionEntropySet 2 0) = Set.Ici (0 : ℝ) := by
  apply Set.Subset.antisymm
  · rw [isClosed_Ici.closure_subset_iff]
    intro h hh; rw [latticeExtensionEntropySet_def] at hh
    rcases hh with ⟨k, _, M, _, hne, hent⟩
    exact hasLatticeEntropy_nonneg hne hent
  · rw [← closure_isotropicLatticeExtensionEntropySet_two_zero]
    exact closure_mono (isotropicLatticeExtensionEntropySet_subset 2 0)

/-! ### 3. Anisotropic tree axial product $X_{m,n} \times X_I$ on $\mathcal{T}_2$ -/

/-- Level-$k$ phase count recurrence $a_k^p(j)$ on the binary tree sphere $\mathcal{T}_k$
starting from root phase $j \in \mathrm{ZMod}\ n$ (`banaxialextension.tex` lines 330--350,
Equation (331), Figure 2 `recurrsive1.png`). -/
@[nolint defsWithUnderscore]
def treePhaseCount (n : ℕ) : ℕ → ZMod n → ZMod n → ℕ
  | 0, j, p => if p = j then 1 else 0
  | k + 1, j, p => treePhaseCount n k j p + treePhaseCount n k j (p - 1)

@[simp]
theorem treePhaseCount_zero (n : ℕ) (j p : ZMod n) :
    treePhaseCount n 0 j p = if p = j then 1 else 0 := by rfl

@[simp]
theorem treePhaseCount_succ (n k : ℕ) (j p : ZMod n) :
    treePhaseCount n (k + 1) j p = treePhaseCount n k j p + treePhaseCount n k j (p - 1) := by rfl

theorem treePhaseCount_eq_sub (n k : ℕ) (j p : ZMod n) :
    treePhaseCount n k j p = treePhaseCount n k 0 (p - j) := by
  induction k generalizing p with
  | zero => simp [sub_eq_zero]
  | succ k ih => rw [treePhaseCount_succ, treePhaseCount_succ, ih p, ih (p - 1), sub_right_comm]

/-- The $n \times n$ cyclic-Pascal transition matrix $I + C_n$ governing Equation (331)
(`banaxialextension.tex` lines 331--349). -/
@[nolint defsWithUnderscore]
def cyclicPascalMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) ℕ :=
  (1 : Matrix (ZMod n) (ZMod n) ℕ) +
    Matrix.of fun p q : ZMod n ↦ if q = p - 1 then 1 else 0

theorem cyclicPascalMatrix_def (n : ℕ) :
    cyclicPascalMatrix n =
      (1 : Matrix (ZMod n) (ZMod n) ℕ) +
        Matrix.of fun p q : ZMod n ↦ if q = p - 1 then 1 else 0 := by rfl

theorem treePhaseCount_succ_eq_mulVec (n k : ℕ) [NeZero n] (j : ZMod n) :
    (fun p : ZMod n ↦ treePhaseCount n (k + 1) j p) =
      (cyclicPascalMatrix n).mulVec (fun p : ZMod n ↦ treePhaseCount n k j p) := by
  rw [cyclicPascalMatrix, Matrix.add_mulVec, Matrix.one_mulVec]
  ext p; simp [Matrix.mulVec, dotProduct]

/-- Number of occurrences of generator `0 : Fin 2` in a tree word $w \in \mathcal{T}_2$. -/
@[nolint defsWithUnderscore]
def treeZeroCount (w : FreeMonoid (Fin 2)) : ℕ :=
  (w.toList.filter (· == (0 : Fin 2))).length

theorem treeZeroCount_def (w : FreeMonoid (Fin 2)) :
    treeZeroCount w = (w.toList.filter (· == (0 : Fin 2))).length := by rfl

@[simp]
theorem treeZeroCount_one : treeZeroCount 1 = 0 := by rfl

@[simp]
theorem treeZeroCount_mul_of_zero (w : FreeMonoid (Fin 2)) :
    treeZeroCount (w * FreeMonoid.of 0) = treeZeroCount w + 1 := by
  simp [treeZeroCount, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.filter_append]

@[simp]
theorem treeZeroCount_mul_of_one (w : FreeMonoid (Fin 2)) :
    treeZeroCount (w * FreeMonoid.of 1) = treeZeroCount w := by
  simp [treeZeroCount, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.filter_append]

@[simp]
theorem treeZeroCount_of_zero_mul (w : FreeMonoid (Fin 2)) :
    treeZeroCount (FreeMonoid.of 0 * w) = treeZeroCount w + 1 := by
  simp [treeZeroCount, FreeMonoid.toList_mul, FreeMonoid.toList_of, Nat.add_comm]

@[simp]
theorem treeZeroCount_of_one_mul (w : FreeMonoid (Fin 2)) :
    treeZeroCount (FreeMonoid.of 1 * w) = treeZeroCount w := by
  simp [treeZeroCount, FreeMonoid.toList_mul, FreeMonoid.toList_of]

theorem card_filter_treeSphere_eq_treePhaseCount (n k : ℕ) (j p : ZMod n) :
    ((treeSphere 2 k).filter fun w ↦ j + (treeZeroCount w : ZMod n) = p).card =
      treePhaseCount n k j p := by
  induction k generalizing p with
  | zero =>
    rw [treeSphere_def, wordsOfLength_zero, treePhaseCount_zero, Finset.filter_singleton]
    simp only [treeZeroCount_one, Nat.cast_zero, add_zero]
    by_cases h : j = p
    · subst h; simp
    · have hne : p ≠ j := Ne.symm h
      simp [h, hne]
  | succ k ih =>
    rw [treeSphere_def, wordsOfLength_succ, Finset.filter_disjiUnion, Finset.card_disjiUnion,
      Fin.sum_univ_two, treePhaseCount_succ]
    have h0 :
        (((wordsOfLength (Fin 2) k).map (mulLeftEmbedding (FreeMonoid.of 0))).filter
            fun w ↦ j + (treeZeroCount w : ZMod n) = p) =
          ((treeSphere 2 k).filter
            fun w ↦ j + (treeZeroCount w : ZMod n) = p - 1).map
            (mulLeftEmbedding (FreeMonoid.of 0)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_map, mulLeftEmbedding_apply, treeSphere_def]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hphase⟩
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        rw [treeZeroCount_of_zero_mul, Nat.cast_add, Nat.cast_one] at hphase
        linear_combination hphase
      · rintro ⟨u, ⟨hu, hphase⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rw [treeZeroCount_of_zero_mul, Nat.cast_add, Nat.cast_one, ← add_assoc,
          hphase, sub_add_cancel]
    have h1 :
        (((wordsOfLength (Fin 2) k).map (mulLeftEmbedding (FreeMonoid.of 1))).filter
            fun w ↦ j + (treeZeroCount w : ZMod n) = p) =
          ((treeSphere 2 k).filter
            fun w ↦ j + (treeZeroCount w : ZMod n) = p).map
            (mulLeftEmbedding (FreeMonoid.of 1)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_map, mulLeftEmbedding_apply, treeSphere_def]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hphase⟩
        rw [treeZeroCount_of_one_mul] at hphase; exact ⟨u, ⟨hu, hphase⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hphase⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by rw [treeZeroCount_of_one_mul, hphase]⟩
    rw [h0, h1, Finset.card_map, Finset.card_map, ih (p - 1), ih p, add_comm]

theorem sum_treePhaseCount (n k : ℕ) [NeZero n] (j : ZMod n) :
    (∑ p : ZMod n, treePhaseCount n k j p) = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [treePhaseCount_succ, Finset.sum_add_distrib]
    have hshift :
        (∑ p : ZMod n, treePhaseCount n k j (p - 1)) =
          ∑ p : ZMod n, treePhaseCount n k j p :=
      Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun _ ↦ rfl
    rw [hshift, ih, pow_succ, mul_two]

theorem mem_treeAxialProduct2D_cycleBranch_one_iff (m n : ℕ) [NeZero n]
    {t : FreeMonoid (Fin 2) → Fin (2 ^ m + n - 1)} :
    t ∈ treeAxialProduct2D
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
        (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
          Set (ℕ → Fin (2 ^ m + n - 1))) ↔
      (∀ g : FreeMonoid (Fin 2),
        cycleBranchPhase m n (t (g * FreeMonoid.of 0)) = cycleBranchPhase m n (t g) + 1) ∧
      (∀ g : FreeMonoid (Fin 2), t (g * FreeMonoid.of 1) = t g) := by
  rw [treeAxialProduct2D_def, mem_treeAxialProduct_iff]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    SetLike.mem_coe, mem_cycleBranchShift_iff, mem_oneSidedMarkovShift_iff, treeRay_apply,
    forall_and]
  have h1_eq : ∀ a b : Fin (2 ^ m + n - 1),
      (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) a b = 1 ↔ b = a := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · have hba : b ≠ a := Ne.symm h
      simp [Matrix.one_apply_ne h, hba]
  simp only [h1_eq, treeRay_apply]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun g ↦ by simpa using h0 g 0, fun g ↦ by simpa using h1 g 0⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun g k ↦ ?_, fun g k ↦ ?_⟩
    · rw [pow_succ, ← mul_assoc]; exact h0 (g * (FreeMonoid.of 0) ^ k)
    · rw [pow_succ, ← mul_assoc]; exact h1 (g * (FreeMonoid.of 1) ^ k)

private theorem treeAxialProduct2D_cycleBranch_one_phase_and_pad (m n : ℕ) [NeZero n]
    {t : FreeMonoid (Fin 2) → Fin (2 ^ m + n - 1)}
    (ht : t ∈ treeAxialProduct2D
      (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
      (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
        Set (ℕ → Fin (2 ^ m + n - 1)))) :
    (∀ w : FreeMonoid (Fin 2),
      cycleBranchPhase m n (t w) =
        cycleBranchPhase m n (t 1) + (treeZeroCount w : ZMod n)) ∧
    (∀ (w : FreeMonoid (Fin 2)) (r : ℕ), t (w * (FreeMonoid.of 1) ^ r) = t w) := by
  rcases (mem_treeAxialProduct2D_cycleBranch_one_iff m n).mp ht with ⟨h0, h1⟩
  have hpad : ∀ (w : FreeMonoid (Fin 2)) (r : ℕ), t (w * (FreeMonoid.of 1) ^ r) = t w := by
    intro w r; induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ← mul_assoc, h1, ih]
  have hgen : ∀ (l : List (Fin 2)) (g : FreeMonoid (Fin 2)),
      cycleBranchPhase m n (t (g * FreeMonoid.ofList l)) =
        cycleBranchPhase m n (t g) + (treeZeroCount (FreeMonoid.ofList l) : ZMod n) := by
    intro l; induction l with
    | nil =>
      intro g
      have h1_eq : FreeMonoid.ofList ([] : List (Fin 2)) = 1 := rfl
      rw [h1_eq, mul_one, treeZeroCount_one, Nat.cast_zero, add_zero]
    | cons a l ih =>
      intro g
      have hcons : FreeMonoid.ofList (a :: l) = FreeMonoid.of a * FreeMonoid.ofList l := rfl
      rw [hcons, ← mul_assoc, ih (g * FreeMonoid.of a)]
      fin_cases a
      · simp only [Fin.zero_eta, h0 g, treeZeroCount_of_zero_mul, Nat.cast_add, Nat.cast_one]
        ring
      · simp only [Fin.mk_one, h1 g, treeZeroCount_of_one_mul]
  exact ⟨fun w ↦ by simpa using hgen w.toList 1, hpad⟩

private def projToTreeSphere (k : ℕ) (w : FreeMonoid (Fin 2)) : treeSphere 2 k :=
  ⟨FreeMonoid.ofList (w.toList.take k ++ List.replicate (k - w.toList.length) 1), by
    rw [mem_treeSphere, FreeMonoid.toList_ofList, List.length_append, List.length_take,
      List.length_replicate]; omega⟩

private theorem projToTreeSphere_eq_mul_pow {k : ℕ} {w : FreeMonoid (Fin 2)}
    (hw : w ∈ treeBall 2 k) :
    (projToTreeSphere k w).1 = w * (FreeMonoid.of 1) ^ (k - w.toList.length) := by
  have hlen : w.toList.length ≤ k := mem_treeBall.mp hw
  apply FreeMonoid.ext_iff.mpr
  rw [projToTreeSphere, FreeMonoid.toList_ofList, List.take_of_length_le hlen,
    FreeMonoid.toList_mul]
  congr 1
  induction (k - w.toList.length) with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ← ih, List.replicate_succ]; rfl

private theorem projToTreeSphere_of_mem_treeSphere {k : ℕ} (s : treeSphere 2 k) :
    projToTreeSphere k s.1 = s := by
  have hlen : s.1.toList.length = k := mem_treeSphere.mp s.2
  ext1; apply FreeMonoid.ext_iff.mpr; simp [projToTreeSphere, hlen]

private theorem projToTreeSphere_mul_of_one (k : ℕ) (w : FreeMonoid (Fin 2)) :
    projToTreeSphere k (w * FreeMonoid.of 1) = projToTreeSphere k w := by
  ext1; apply FreeMonoid.ext_iff.mpr
  simp only [projToTreeSphere, FreeMonoid.toList_ofList, FreeMonoid.toList_mul,
    FreeMonoid.toList_of]
  by_cases h : w.toList.length < k
  · have hle : (w.toList ++ [1]).length ≤ k := by simp; omega
    rw [List.take_of_length_le hle, List.take_of_length_le (le_of_lt h), List.append_assoc]
    congr 1; simp only [List.length_append, List.length_singleton]
    have hsub : k - w.toList.length = 1 + (k - (w.toList.length + 1)) := by omega
    rw [hsub, List.replicate_add]; rfl
  · have hge : k ≤ w.toList.length := not_lt.mp h
    simp only [List.length_append, List.length_singleton]
    have hsub1 : k - (w.toList.length + 1) = 0 := by omega
    have hsub2 : k - w.toList.length = 0 := by omega
    rw [List.take_append_of_le_length hge, hsub1, hsub2]

private def AllOnesAfter (k : ℕ) (w : FreeMonoid (Fin 2)) : Prop :=
  ∀ x ∈ w.toList.drop k, x = (1 : Fin 2)

private theorem allOnesAfter_mul_of_one_iff (k : ℕ) (w : FreeMonoid (Fin 2)) :
    AllOnesAfter k (w * FreeMonoid.of 1) ↔ AllOnesAfter k w := by
  simp only [AllOnesAfter, FreeMonoid.toList_mul, FreeMonoid.toList_of]
  by_cases h : w.toList.length < k
  · have h1 : (w.toList ++ [1]).drop k = [] := List.drop_eq_nil_of_le (by simp; omega)
    have h2 : w.toList.drop k = [] := List.drop_eq_nil_of_le (le_of_lt h)
    simp [h1, h2]
  · rw [List.drop_append_of_le_length (not_lt.mp h)]; simp

private theorem treeZeroCount_projToTreeSphere_of_allOnesAfter {k : ℕ} {w : FreeMonoid (Fin 2)}
    (hw : AllOnesAfter k w) :
    treeZeroCount (projToTreeSphere k w).1 = treeZeroCount w := by
  have hrep : ∀ r : ℕ, (List.replicate r (1 : Fin 2)).filter (· == (0 : Fin 2)) = [] := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, ih]
  have hdrop : (w.toList.drop k).filter (· == (0 : Fin 2)) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha; rw [hw a ha]; decide
  rw [treeZeroCount_def, treeZeroCount_def, projToTreeSphere, FreeMonoid.toList_ofList,
    List.filter_append, hrep, List.append_nil]
  conv_rhs => rw [← List.take_append_drop k w.toList, List.filter_append, hdrop, List.append_nil]

private theorem exists_treeAxialProduct2D_extension_of_sphere (m n k : ℕ) [NeZero n]
    (j : ZMod n) (v : treeSphere 2 k → Fin (2 ^ m + n - 1))
    (hv : ∀ s : treeSphere 2 k,
      cycleBranchPhase m n (v s) = j + (treeZeroCount s.1 : ZMod n)) :
    ∃ t ∈ treeAxialProduct2D
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
        (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
          Set (ℕ → Fin (2 ^ m + n - 1))),
      cycleBranchPhase m n (t 1) = j ∧
      ∀ w : treeBall 2 k, t w.1 = v (projToTreeSphere k w.1) := by
  classical
  let t : FreeMonoid (Fin 2) → Fin (2 ^ m + n - 1) := fun w ↦
    if AllOnesAfter k w then v (projToTreeSphere k w)
    else canonicalPhaseState m n (j + (treeZeroCount w : ZMod n))
  have ht_phase : ∀ w : FreeMonoid (Fin 2),
      cycleBranchPhase m n (t w) = j + (treeZeroCount w : ZMod n) := by
    intro w; dsimp [t]; split_ifs with hw
    · rw [hv (projToTreeSphere k w), treeZeroCount_projToTreeSphere_of_allOnesAfter hw]
    · exact cycleBranchPhase_canonicalPhaseState m n _
  refine ⟨t, (mem_treeAxialProduct2D_cycleBranch_one_iff m n).mpr ⟨fun g ↦ ?_, fun g ↦ ?_⟩,
    by simpa using ht_phase 1, fun w ↦ ?_⟩
  · rw [ht_phase (g * FreeMonoid.of 0), ht_phase g, treeZeroCount_mul_of_zero,
      Nat.cast_add, Nat.cast_one, add_assoc]
  · dsimp [t]
    simp only [allOnesAfter_mul_of_one_iff, projToTreeSphere_mul_of_one,
      treeZeroCount_mul_of_one]
  · have hlen : w.1.toList.length ≤ k := mem_treeBall.mp w.2
    have hall : AllOnesAfter k w.1 := by simp [AllOnesAfter, List.drop_eq_nil_of_le hlen]
    dsimp [t]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]

/-- **Equation (360)** (`banaxialextension.tex` line 360):
$|\mathcal{P}(\Delta_k, X_{m,n} \times X_I)| =
\sum_{j \in \mathrm{ZMod}\ n} (2^m)^{a_k^{\{1, \dots, 2^m\}}(j)}$. -/
theorem projCard_treeBall_cycleBranch_one (m n k : ℕ) [NeZero n] :
    projCard (treeBall 2 k)
        (treeAxialProduct2D
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
          (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
            Set (ℕ → Fin (2 ^ m + n - 1)))) =
      ∑ j : ZMod n, (2 ^ m) ^ (treePhaseCount n k j 0) := by
  classical
  let T := treeAxialProduct2D
    (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
    (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
      Set (ℕ → Fin (2 ^ m + n - 1)))
  have h1 : (1 : FreeMonoid (Fin 2)) ∈ treeBall 2 k := one_mem_treeBall 2 k
  rw [projCard_def, Nat.card_eq_fintype_card,
    ← Fintype.card_congr
      (Equiv.sigmaFiberEquiv fun u : admissibleBlocks T (treeBall 2 k) ↦
        cycleBranchPhase m n (u.1 ⟨1, h1⟩)),
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let SphereFamily :=
    ∀ s : treeSphere 2 k,
      {q : Fin (2 ^ m + n - 1) //
        cycleBranchPhase m n q = j + (treeZeroCount s.1 : ZMod n)}
  have hsub : ∀ s : treeSphere 2 k, s.1 ∈ treeBall 2 k := fun s ↦
    mem_treeBall.mpr (le_of_eq (mem_treeSphere.mp s.2))
  let e : {u : admissibleBlocks T (treeBall 2 k) //
      cycleBranchPhase m n (u.1 ⟨1, h1⟩) = j} ≃ SphereFamily :=
    { toFun := fun ⟨u, hj⟩ s ↦
        ⟨u.1 ⟨s.1, hsub s⟩, by
          rcases mem_admissibleBlocks_iff.mp u.2 with ⟨t, ht, htu⟩
          have hphase := (treeAxialProduct2D_cycleBranch_one_phase_and_pad m n ht).1 s.1
          have ht1 : t 1 = u.1 ⟨1, h1⟩ := congrFun htu ⟨1, h1⟩
          have hts : t s.1 = u.1 ⟨s.1, hsub s⟩ := congrFun htu ⟨s.1, hsub s⟩
          rw [← hts, hphase, ht1, hj]⟩
      invFun := fun f ↦
        have hex := exists_treeAxialProduct2D_extension_of_sphere m n k j
          (fun s ↦ (f s).1) (fun s ↦ (f s).2)
        ⟨⟨fun w ↦ (f (projToTreeSphere k w.1)).1, by
          rcases hex with ⟨t, ht, _, htw⟩
          exact mem_admissibleBlocks_iff.mpr ⟨t, ht, funext htw⟩⟩, by
          rcases hex with ⟨t, _, ht1, htw⟩
          dsimp; rw [← htw ⟨1, h1⟩, ht1]⟩
      left_inv := fun ⟨u, hj⟩ ↦ by
        rcases mem_admissibleBlocks_iff.mp u.2 with ⟨t, ht, htu⟩
        have hpad := (treeAxialProduct2D_cycleBranch_one_phase_and_pad m n ht).2
        ext w
        have hproj := projToTreeSphere_eq_mul_pow w.2
        have htw : u.1 w = t w.1 := (congrFun htu w).symm
        have htp : u.1 ⟨(projToTreeSphere k w.1).1, hsub (projToTreeSphere k w.1)⟩ =
            t (projToTreeSphere k w.1).1 :=
          (congrFun htu ⟨(projToTreeSphere k w.1).1, hsub (projToTreeSphere k w.1)⟩).symm
        change (u.1 ⟨(projToTreeSphere k w.1).1, hsub (projToTreeSphere k w.1)⟩ : ℕ) = (u.1 w : ℕ)
        rw [htp, htw, hproj, hpad]
      right_inv := fun f ↦ by ext s; dsimp; rw [projToTreeSphere_of_mem_treeSphere s] }
  rw [Fintype.card_congr e]; dsimp [SphereFamily]; rw [Fintype.card_pi]
  simp only [card_cycleBranchPhase_fiber]
  rw [Finset.prod_coe_sort (treeSphere 2 k)
    (fun s ↦ if j + (treeZeroCount s : ZMod n) = 0 then 2 ^ m else 1),
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    card_filter_treeSphere_eq_treePhaseCount]

private def phaseProb (n k : ℕ) (p : ZMod n) : ℝ :=
  (treePhaseCount n k 0 p : ℝ) / (2 : ℝ) ^ k

private def avgStep {n : ℕ} (f : ZMod n → ℝ) (p : ZMod n) : ℝ :=
  (f p + f (p - 1)) / 2

private theorem phaseProb_succ (n k : ℕ) (p : ZMod n) :
    phaseProb n (k + 1) p = avgStep (phaseProb n k) p := by
  dsimp [phaseProb, avgStep]; rw [treePhaseCount_succ, Nat.cast_add, pow_succ]; ring

private theorem phaseProb_add (n k r : ℕ) :
    phaseProb n (k + r) = avgStep^[r] (phaseProb n k) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ← ih]; ext p; exact phaseProb_succ n (k + r) p

private theorem sum_phaseProb (n k : ℕ) [NeZero n] :
    (∑ p : ZMod n, phaseProb n k p) = 1 := by
  dsimp [phaseProb]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_treePhaseCount,
    Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

private theorem avgStep_iterate_ge {n : ℕ} {f : ZMod n → ℝ} {m : ℝ}
    (hm : ∀ p, m ≤ f p) (r : ℕ) (p : ZMod n) :
    m ≤ (avgStep^[r] f) p := by
  induction r generalizing p with
  | zero => exact hm p
  | succ r ih => simp only [Function.iterate_succ_apply', avgStep]; linarith [ih p, ih (p - 1)]

private theorem avgStep_iterate_le {n : ℕ} {f : ZMod n → ℝ} {M : ℝ}
    (hM : ∀ p, f p ≤ M) (r : ℕ) (p : ZMod n) :
    (avgStep^[r] f) p ≤ M := by
  induction r generalizing p with
  | zero => exact hM p
  | succ r ih => simp only [Function.iterate_succ_apply', avgStep]; linarith [ih p, ih (p - 1)]

private theorem avgStep_iterate_shift_ge {n : ℕ} {f : ZMod n → ℝ} {m : ℝ}
    (hm : ∀ p, m ≤ f p) (a : ℕ) (q₀ : ZMod n) :
    m + (1 / 2 : ℝ) ^ a * (f q₀ - m) ≤ (avgStep^[a] f) (q₀ + (a : ZMod n)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, ← add_assoc, avgStep,
      add_sub_cancel_right, pow_succ']
    linarith [avgStep_iterate_ge hm a (q₀ + (a : ZMod n) + 1)]

private theorem avgStep_iterate_stay_ge {n : ℕ} {f : ZMod n → ℝ} {m : ℝ}
    (hm : ∀ p, m ≤ f p) (b : ℕ) (q : ZMod n) :
    m + (1 / 2 : ℝ) ^ b * (f q - m) ≤ (avgStep^[b] f) q := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', avgStep, pow_succ']
    linarith [avgStep_iterate_ge hm b (q - 1)]

private theorem avgStep_iterate_pred_ge {n : ℕ} [NeZero n] {f : ZMod n → ℝ} {m : ℝ}
    (hm : ∀ p, m ≤ f p) (p q₀ : ZMod n) :
    m + (1 / 2 : ℝ) ^ (n - 1) * (f q₀ - m) ≤ (avgStep^[n - 1] f) p := by
  let a := (p - q₀).val
  have ha : a < n := ZMod.val_lt (p - q₀)
  let b := n - 1 - a
  have hba : b + a = n - 1 := by omega
  have hqp : q₀ + (a : ZMod n) = p := by dsimp [a]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
  rw [← hba, Function.iterate_add_apply, ← hqp]
  have h1 := avgStep_iterate_stay_ge (avgStep_iterate_ge hm a) b (q₀ + (a : ZMod n))
  have h2 := avgStep_iterate_shift_ge hm a q₀
  have hpow : (1 / 2 : ℝ) ^ (b + a) * (f q₀ - m) =
      (1 / 2 : ℝ) ^ b * ((1 / 2 : ℝ) ^ a * (f q₀ - m)) := by rw [pow_add]; ring
  rw [hpow]
  have hmul : (1 / 2 : ℝ) ^ b * ((1 / 2 : ℝ) ^ a * (f q₀ - m)) ≤
      (1 / 2 : ℝ) ^ b * ((avgStep^[a] f) (q₀ + (a : ZMod n)) - m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

private def phaseProbMin (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (phaseProb n k)

private def phaseProbMax (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (phaseProb n k)

private def phaseProbOsc (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  phaseProbMax n k - phaseProbMin n k

private theorem phaseProb_bounds (n : ℕ) [NeZero n] (k : ℕ) (p : ZMod n) :
    phaseProbMin n k ≤ phaseProb n k p ∧ phaseProb n k p ≤ phaseProbMax n k :=
  ⟨Finset.inf'_le _ (Finset.mem_univ p), Finset.le_sup' _ (Finset.mem_univ p)⟩

private theorem phaseProbMin_le_inv_le_phaseProbMax (n : ℕ) [NeZero n] (k : ℕ) :
    phaseProbMin n k ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ phaseProbMax n k := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum := sum_phaseProb n k
  have hlow : (n : ℝ) * phaseProbMin n k ≤ 1 := by
    calc
      (n : ℝ) * phaseProbMin n k = ∑ _p : ZMod n, phaseProbMin n k := by simp [ZMod.card]
      _ ≤ ∑ p : ZMod n, phaseProb n k p :=
        Finset.sum_le_sum fun p _ ↦ (phaseProb_bounds n k p).1
      _ = 1 := hsum
  have hhigh : 1 ≤ (n : ℝ) * phaseProbMax n k := by
    calc
      1 = ∑ p : ZMod n, phaseProb n k p := hsum.symm
      _ ≤ ∑ _p : ZMod n, phaseProbMax n k :=
        Finset.sum_le_sum fun p _ ↦ (phaseProb_bounds n k p).2
      _ = (n : ℝ) * phaseProbMax n k := by simp [ZMod.card]
  exact ⟨(le_div_iff₀ hn).mpr (by linarith), (div_le_iff₀ hn).mpr (by linarith)⟩

private theorem phaseProbOsc_add_le (n : ℕ) [NeZero n] (k r : ℕ) :
    phaseProbOsc n (k + r) ≤ phaseProbOsc n k := by
  have hmin : phaseProbMin n k ≤ phaseProbMin n (k + r) := by
    unfold phaseProbMin; rw [Finset.le_inf'_iff]; intro p _; rw [phaseProb_add]
    exact avgStep_iterate_ge (fun q ↦ (phaseProb_bounds n k q).1) r p
  have hmax : phaseProbMax n (k + r) ≤ phaseProbMax n k := by
    unfold phaseProbMax; rw [Finset.sup'_le_iff]; intro p _; rw [phaseProb_add]
    exact avgStep_iterate_le (fun q ↦ (phaseProb_bounds n k q).2) r p
  dsimp [phaseProbOsc]; linarith

private theorem phaseProbOsc_contract (n : ℕ) [NeZero n] (k : ℕ) :
    phaseProbOsc n (k + (n - 1)) ≤ (1 - (1 / 2 : ℝ) ^ (n - 1)) * phaseProbOsc n k := by
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (phaseProb n k)
  have hq₀_eq : phaseProb n k q₀ = phaseProbMax n k := hq₀.symm
  have hmin : phaseProbMin n k + (1 / 2 : ℝ) ^ (n - 1) * phaseProbOsc n k ≤
      phaseProbMin n (k + (n - 1)) := by
    conv_rhs => unfold phaseProbMin
    rw [Finset.le_inf'_iff]; intro p _; rw [phaseProb_add]
    have h := avgStep_iterate_pred_ge (fun q ↦ (phaseProb_bounds n k q).1) p q₀
    rwa [hq₀_eq] at h
  have hmax : phaseProbMax n (k + (n - 1)) ≤ phaseProbMax n k := by
    conv_lhs => unfold phaseProbMax
    rw [Finset.sup'_le_iff]; intro p _; rw [phaseProb_add]
    exact avgStep_iterate_le (fun q ↦ (phaseProb_bounds n k q).2) (n - 1) p
  dsimp [phaseProbOsc] at hmin ⊢; linarith

private theorem phaseProbOsc_zero_le_one (n : ℕ) [NeZero n] :
    phaseProbOsc n 0 ≤ 1 := by
  have hmin : 0 ≤ phaseProbMin n 0 := by
    unfold phaseProbMin; rw [Finset.le_inf'_iff]; intro p _; dsimp [phaseProb]; positivity
  have hmax : phaseProbMax n 0 ≤ 1 := by
    unfold phaseProbMax; rw [Finset.sup'_le_iff]; intro p _
    dsimp [phaseProb]; rw [treePhaseCount_zero]; split_ifs <;> norm_num
  dsimp [phaseProbOsc]; linarith

private theorem tendsto_phaseProbOsc_zero (n : ℕ) [NeZero n] :
    Tendsto (phaseProbOsc n) atTop (𝓝 0) := by
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1
    have hzero : ∀ k, phaseProbOsc 1 k = 0 := by
      intro k
      obtain ⟨p₁, _, hp₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (phaseProb 1 k)
      obtain ⟨p₂, _, hp₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (phaseProb 1 k)
      dsimp [phaseProbOsc, phaseProbMin, phaseProbMax]
      rw [hp₁, hp₂, Subsingleton.elim p₁ p₂, sub_self]
    have hfn : phaseProbOsc 1 = fun _ ↦ (0 : ℝ) := funext hzero
    rw [hfn]; exact tendsto_const_nhds
  · let N := n - 1
    have hN : 0 < N := by omega
    let ρ : ℝ := 1 - (1 / 2 : ℝ) ^ N
    have hρ_nonneg : 0 ≤ ρ := by
      dsimp [ρ]
      have : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hρ_lt_one : ρ < 1 := by
      dsimp [ρ]; have : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
      linarith
    have hmul_le : ∀ q : ℕ, phaseProbOsc n (q * N) ≤ ρ ^ q := by
      intro q; induction q with
      | zero => simpa using phaseProbOsc_zero_le_one n
      | succ q ih =>
        have hstep : (q + 1) * N = q * N + (n - 1) := by dsimp [N]; ring
        rw [hstep, pow_succ']
        exact le_trans (phaseProbOsc_contract n (q * N))
          (mul_le_mul_of_nonneg_left ih hρ_nonneg)
    have hdiv_atTop : Tendsto (fun k : ℕ ↦ k / N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b * N, fun k hk ↦ (Nat.le_div_iff_mul_le hN).mpr hk⟩
    have hlim : Tendsto (fun k : ℕ ↦ ρ ^ (k / N)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).comp hdiv_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ ?_) (fun k ↦ ?_)
    · have := phaseProbMin_le_inv_le_phaseProbMax n k
      dsimp [phaseProbOsc]; linarith
    · have hdiv : k = k / N * N + k % N := (Nat.div_add_mod' k N).symm
      calc
        phaseProbOsc n k = phaseProbOsc n (k / N * N + k % N) := by rw [← hdiv]
        _ ≤ phaseProbOsc n (k / N * N) := phaseProbOsc_add_le n (k / N * N) (k % N)
        _ ≤ ρ ^ (k / N) := hmul_le (k / N)

/-- Asymptotic equipartition of the tree phase recurrence (`banaxialextension.tex` line 363):
$\lim_{k \to \infty} \frac{a_k^p(j)}{2^k} = \frac{1}{n}$ for all $j, p \in \mathrm{ZMod}\ n$. -/
theorem tendsto_treePhaseCount_div_two_pow (n : ℕ) [NeZero n] (j p : ZMod n) :
    Tendsto (fun k : ℕ ↦ (treePhaseCount n k j p : ℝ) / (2 : ℝ) ^ k)
      atTop (𝓝 (1 / (n : ℝ))) := by
  have heq : (fun k : ℕ ↦ (treePhaseCount n k j p : ℝ) / (2 : ℝ) ^ k) =
      fun k : ℕ ↦ phaseProb n k (p - j) := by
    ext k; dsimp [phaseProb]; rw [treePhaseCount_eq_sub]
  rw [heq]
  have hlow : Tendsto (fun k : ℕ ↦ 1 / (n : ℝ) - phaseProbOsc n k)
      atTop (𝓝 (1 / (n : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_phaseProbOsc_zero n)
  have hhigh : Tendsto (fun k : ℕ ↦ 1 / (n : ℝ) + phaseProbOsc n k)
      atTop (𝓝 (1 / (n : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_phaseProbOsc_zero n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun k ↦ ?_) (fun k ↦ ?_)
  · have hb := phaseProb_bounds n k (p - j)
    have hm := phaseProbMin_le_inv_le_phaseProbMax n k
    dsimp [phaseProbOsc]; linarith
  · have hb := phaseProb_bounds n k (p - j)
    have hm := phaseProbMin_le_inv_le_phaseProbMax n k
    dsimp [phaseProbOsc]; linarith

private theorem tendsto_two_pow_div_two_pow_succ_sub_one :
    Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) - 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hdenom : Tendsto (fun k : ℕ ↦ (2 : ℝ) - (1 / 2 : ℝ) ^ k) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.sub hinv
  have hquot : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((2 : ℝ) - (1 / 2 : ℝ) ^ k))
      atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds.div hdenom (by norm_num)
  refine hquot.congr fun k ↦ ?_
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h12 : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
  rw [h12, pow_succ]; field_simp

/-- Topological entropy of $X_{m,n} \times X_I$ on $\mathcal{T}_2$ equals
$\frac{m \log 2}{2 n}$ (`banaxialextension.tex` lines 364--369). -/
theorem hasTreeEntropy_cycleBranch_one (m n : ℕ) [NeZero n] :
    HasTreeEntropy
      (treeAxialProduct2D
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
        (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
          Set (ℕ → Fin (2 ^ m + n - 1))))
      ((m : ℝ) * Real.log 2 / (2 * (n : ℝ))) := by
  rw [hasTreeEntropy_def]
  have hn_pos : 0 < n := NeZero.pos n
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let f_low : ℕ → ℝ := fun k ↦
    ((2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) - 1)) * phaseProb n k 0 * ((m : ℝ) * Real.log 2)
  let f_high : ℕ → ℝ := fun k ↦
    Real.log (n : ℝ) * ((2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) - 1)) * (1 / 2 : ℝ) ^ k +
      ((2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) - 1)) *
        (1 / (n : ℝ) + phaseProbOsc n k) * ((m : ℝ) * Real.log 2)
  have hlim_low : Tendsto f_low atTop (𝓝 ((m : ℝ) * Real.log 2 / (2 * (n : ℝ)))) := by
    have hprob : Tendsto (fun k : ℕ ↦ phaseProb n k 0) atTop (𝓝 (1 / (n : ℝ))) := by
      simpa [phaseProb] using tendsto_treePhaseCount_div_two_pow n 0 0
    have h := (tendsto_two_pow_div_two_pow_succ_sub_one.mul hprob).mul
      (tendsto_const_nhds (x := (m : ℝ) * Real.log 2))
    convert h using 2; ring
  have hlim_high : Tendsto f_high atTop (𝓝 ((m : ℝ) * Real.log 2 / (2 * (n : ℝ)))) := by
    have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have h1 : Tendsto
        (fun k : ℕ ↦
          Real.log (n : ℝ) * ((2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) - 1)) * (1 / 2 : ℝ) ^ k)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul tendsto_two_pow_div_two_pow_succ_sub_one).mul hpow0
    have hosc : Tendsto (fun k : ℕ ↦ 1 / (n : ℝ) + phaseProbOsc n k)
        atTop (𝓝 (1 / (n : ℝ))) := by
      simpa using tendsto_const_nhds.add (tendsto_phaseProbOsc_zero n)
    have h2 : Tendsto
        (fun k : ℕ ↦
          ((2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) - 1)) *
            (1 / (n : ℝ) + phaseProbOsc n k) * ((m : ℝ) * Real.log 2))
        atTop (𝓝 ((m : ℝ) * Real.log 2 / (2 * (n : ℝ)))) := by
      have := (tendsto_two_pow_div_two_pow_succ_sub_one.mul hosc).mul
        (tendsto_const_nhds (x := (m : ℝ) * Real.log 2))
      convert this using 2; ring
    simpa [f_high] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low hlim_high
    (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [treeEntropyRatio_def, projCard_treeBall_cycleBranch_one, card_treeBall_two]
    have h1_le : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hdenom_pos : (0 : ℝ) < ((2 ^ (k + 1) - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ (k + 1) - 1 := by
        have := Nat.one_le_two_pow (n := k); rw [pow_succ']; omega
      exact_mod_cast this
    have hle_sum :
        (2 ^ m) ^ (treePhaseCount n k 0 0) ≤
          ∑ j : ZMod n, (2 ^ m) ^ (treePhaseCount n k j 0) :=
      Finset.single_le_sum (f := fun j : ZMod n ↦ (2 ^ m) ^ (treePhaseCount n k j 0))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : ZMod n))
    have hlog := Real.log_le_log (by positivity) (Nat.cast_le.mpr hle_sum)
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hdenom_pos)
    refine le_trans ?_ hdiv
    rw [Nat.cast_sub h1_le]; push_cast; rw [Real.log_pow, Real.log_pow]
    dsimp [f_low, phaseProb]
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring_nf; exact le_rfl
  · rw [treeEntropyRatio_def, projCard_treeBall_cycleBranch_one, card_treeBall_two]
    have h1_le : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hdenom_pos : (0 : ℝ) < ((2 ^ (k + 1) - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ (k + 1) - 1 := by
        have := Nat.one_le_two_pow (n := k); rw [pow_succ']; omega
      exact_mod_cast this
    have hsum_pos : (0 : ℝ) < ((∑ j : ZMod n, (2 ^ m) ^ (treePhaseCount n k j 0) : ℕ) : ℝ) := by
      have hle_sum :
          (2 ^ m) ^ (treePhaseCount n k 0 0) ≤
            ∑ j : ZMod n, (2 ^ m) ^ (treePhaseCount n k j 0) :=
        Finset.single_le_sum (f := fun j : ZMod n ↦ (2 ^ m) ^ (treePhaseCount n k j 0))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : ZMod n))
      have : 0 < (2 ^ m) ^ (treePhaseCount n k 0 0) := by positivity
      exact Nat.cast_pos.mpr (lt_of_lt_of_le this hle_sum)
    let M_nat := Finset.univ.sup' Finset.univ_nonempty (fun p : ZMod n ↦ treePhaseCount n k 0 p)
    have hsum_nat :
        (∑ j : ZMod n, (2 ^ m) ^ (treePhaseCount n k j 0)) ≤ n * (2 ^ m) ^ M_nat := by
      calc
        (∑ j : ZMod n, (2 ^ m) ^ (treePhaseCount n k j 0))
          ≤ ∑ _j : ZMod n, (2 ^ m) ^ M_nat := Finset.sum_le_sum fun j _ ↦ by
            apply Nat.pow_le_pow_right Nat.one_le_two_pow
            have hsub : treePhaseCount n k j 0 = treePhaseCount n k 0 (-j) := by
              simpa using treePhaseCount_eq_sub n k j 0
            rw [hsub]
            exact Finset.le_sup' (fun p : ZMod n ↦ treePhaseCount n k 0 p) (Finset.mem_univ (-j))
        _ = n * (2 ^ m) ^ M_nat := by simp [ZMod.card]
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun p : ZMod n ↦ treePhaseCount n k 0 p)
    have hM_le : (M_nat : ℝ) ≤ (2 : ℝ) ^ k * (1 / (n : ℝ) + phaseProbOsc n k) := by
      have hb := (phaseProb_bounds n k p₀).2
      have hm := (phaseProbMin_le_inv_le_phaseProbMax n k).1
      have hosc : phaseProb n k p₀ ≤ 1 / (n : ℝ) + phaseProbOsc n k := by
        dsimp [phaseProbOsc]; linarith
      dsimp [M_nat]; rw [hp₀]; dsimp [phaseProb] at hosc
      exact (div_le_iff₀' (by positivity)).mp hosc
    have hlog := Real.log_le_log hsum_pos (Nat.cast_le.mpr hsum_nat)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (ne_of_gt hn_real) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have hlog2 := le_trans hlog
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ (m : ℝ) * Real.log 2)))
    have hdiv := div_le_div_of_nonneg_right hlog2 (le_of_lt hdenom_pos)
    refine le_trans hdiv ?_
    rw [Nat.cast_sub h1_le]; push_cast; dsimp [f_high]
    have h12 : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h12]
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring_nf; exact le_rfl

theorem treeEntropy_cycleBranch_one (m n : ℕ) [NeZero n] :
    treeEntropy
        (treeAxialProduct2D
          (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
          (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
            Set (ℕ → Fin (2 ^ m + n - 1)))) =
      (m : ℝ) * Real.log 2 / (2 * (n : ℝ)) :=
  (hasTreeEntropy_cycleBranch_one m n).treeEntropy_eq

theorem hasTreeEntropy_nonneg {d : ℕ} {A : Type*} [Finite A]
    {T : Set (FreeMonoid (Fin d) → A)} (hT : T.Nonempty) {h : ℝ}
    (hent : HasTreeEntropy T h) :
    0 ≤ h := by
  have _ : Fintype A := Fintype.ofFinite A
  rw [hasTreeEntropy_def] at hent
  refine ge_of_tendsto' hent fun n ↦ ?_
  rw [treeEntropyRatio_def]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rcases hT with ⟨t, ht⟩
  have hmem : (fun g : treeBall d n ↦ t g.1) ∈ admissibleBlocks T (treeBall d n) :=
    mem_admissibleBlocks_iff.mpr ⟨t, ht, rfl⟩
  have hpos : 1 ≤ projCard (treeBall d n) T := by
    rw [projCard_def]
    exact Nat.succ_le_of_lt (@Nat.card_pos _ ⟨⟨_, hmem⟩⟩ _)
  exact_mod_cast hpos

theorem mul_log_two_div_two_mul_mem_treeExtensionEntropySet (m n : ℕ) (hn : 1 ≤ n) :
    (m : ℝ) * Real.log 2 / (2 * (n : ℝ)) ∈ treeExtensionEntropySet 2 0 := by
  have : NeZero n := ⟨by omega⟩
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [treeExtensionEntropySet_def]
  let M : Fin 2 → Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ :=
    ![cycleBranchMatrix m n, 1]
  refine ⟨2 ^ m + n - 1, by omega, M, ?_, ?_⟩
  · intro i; fin_cases i
    · exact isZeroOne_cycleBranchMatrix m n
    · exact Matrix.IsZeroOne.one
  · have hfull :
        fullTreeAxialExtension 2 0
            (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin (2 ^ m + n - 1)))) =
          treeAxialProduct2D
            (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
            (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
              Set (ℕ → Fin (2 ^ m + n - 1))) := by
      rw [fullTreeAxialExtension_def, treeAxialProduct2D_def]
      congr 1; ext i; rw [fullAxialFactors_of_le _ (Nat.zero_le _)]
      fin_cases i <;> simp [M, cycleBranchShift_def]
    rw [hfull]
    refine ⟨⟨fun w ↦ canonicalPhaseState m n (treeZeroCount w : ZMod n), ?_⟩,
      hasTreeEntropy_cycleBranch_one m n⟩
    rw [mem_treeAxialProduct2D_cycleBranch_one_iff]
    refine ⟨fun g ↦ by simp, fun g ↦ by simp⟩

/-- **Theorem 2.1, Part 3** (`banaxialextension.tex` lines 283, 370):
$\overline{\mathcal{H}^{2,0}} = [0, \infty)$. -/
theorem closure_treeExtensionEntropySet_two_zero :
    closure (treeExtensionEntropySet 2 0) = Set.Ici (0 : ℝ) := by
  apply Set.Subset.antisymm
  · rw [isClosed_Ici.closure_subset_iff]
    intro h hh; rw [treeExtensionEntropySet_def] at hh
    rcases hh with ⟨k, _, M, _, hne, hent⟩
    exact hasTreeEntropy_nonneg hne hent
  · have hc : 0 < Real.log 2 / 2 := div_pos (Real.log_pos one_lt_two) zero_lt_two
    rw [← closure_pos_nat_rat_mul_eq_Ici hc]
    refine closure_mono ?_
    rintro _ ⟨m, _, n, hn, rfl⟩
    have heq : (m : ℝ) * (Real.log 2 / 2) / (n : ℝ) = (m : ℝ) * Real.log 2 / (2 * (n : ℝ)) := by
      ring
    rw [heq]
    exact mul_log_two_div_two_mul_mem_treeExtensionEntropySet m n hn

end Papers.arxiv_2303_13011

end
