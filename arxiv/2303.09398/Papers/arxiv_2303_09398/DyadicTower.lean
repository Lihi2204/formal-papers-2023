module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v2), https://arxiv.org/abs/2303.09398v2.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_09398.BlockConstructions

/-!
# Dyadic Multipermutation Cycle Matrix Tower

This module formalizes the recursive dyadic cycle matrix construction and concrete matrix
benchmarks from Section 5 (*Construction of multi-permutation solutions*) of Arpan Kanrar and
Saikat Panja, *Cycle matrices: A combinatorial approach to the solutions of Quantum Yang-Baxter
Equations* (`arXiv:2303.09398v2`), under standard Lean axioms:

- **Size-cast transport (`CycleMatrix.cast`, `CycleMatrix.castCycleSetEquiv`)**: transport along
  `finCongr`, conjugation of row permutations and automorphisms, invariance of multipermutation
  level, and round-trip recovery of cycle sets from `toYBESolution`.
- **Dyadic half-swap permutation (`dyadicHalfSwap`)**: the involutive permutation
  $\sigma_{2^m} = \prod_{i=1}^{2^{m-1}} (i, i + 2^{m-1})$ on `Fin (2 ^ m)`, coordinate formulas,
  and factorization as a product of disjoint transpositions.
- **Recursive dyadic tower (`multipermTowerWithAut`, `multipermTower`, `dyadicMultipermMatrix`)**:
  the $2^m \times 2^m$ cycle matrix tower $X_{2^m}$ built recursively from $X_2$ via
  `CycleMatrix.unionAut` along $\sigma_{2^m}$, block-coordinate formulas, and benchmarks for
  $X_{2^2}$ and $X_{2^3}$.
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

/-! ### Size-Cast Transport for `CycleMatrix` and `toYBESolution` Cycle Set Bridge -/

namespace CycleMatrix

section Cast

/-- Transport an $n_1 \times n_1$ cycle matrix along a size equality `h : n₁ = n₂` via
`finCongr h`. -/
@[expose, nolint defsWithUnderscore]
def cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁) : CycleMatrix n₂ where
  toMatrix := Matrix.of fun i j ↦ finCongr h (M ((finCongr h).symm i) ((finCongr h).symm j))
  isCycleMatrix' := by subst h; exact M.isCycleMatrix

lemma cast_def {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁) :
    (M.cast h).toMatrix =
      Matrix.of fun i j ↦ finCongr h (M ((finCongr h).symm i) ((finCongr h).symm j)) := rfl

@[simp, grind =] lemma cast_apply {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁)
    (i j : Fin n₂) :
    M.cast h i j = finCongr h (M ((finCongr h).symm i) ((finCongr h).symm j)) := rfl

@[simp, grind =] lemma val_cast_apply {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁)
    (i j : Fin n₂) :
    (M.cast h i j).val = (M ((finCongr h).symm i) ((finCongr h).symm j)).val := rfl

@[simp, grind =] theorem cast_rfl {n : ℕ} (M : CycleMatrix n) : M.cast rfl = M :=
  ext fun _ _ ↦ rfl

@[simp, grind =] theorem cast_cast {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
    (M : CycleMatrix n₁) : (M.cast h₁).cast h₂ = M.cast (h₁.trans h₂) :=
  ext fun _ _ ↦ rfl

/-- Row permutations of `M.cast h` are conjugate to those of `M` via `finCongr h`. -/
theorem rowPerm_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁) (i : Fin n₂) :
    (M.cast h).rowPerm i = (finCongr h).permCongr (M.rowPerm ((finCongr h).symm i)) :=
  Equiv.ext fun j ↦ by
    change finCongr h (M ((finCongr h).symm i) ((finCongr h).symm j)) =
      finCongr h (M ((finCongr h).symm i) ((finCongr h).symm j))
    rfl

/-- Conjugating a permutation by `finCongr h` preserves `CycleMatrix.IsAutPerm` under
`CycleMatrix.cast h`. -/
@[grind =] theorem isAutPerm_cast_iff {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁)
    (α : Equiv.Perm (Fin n₁)) :
    (M.cast h).IsAutPerm ((finCongr h).permCongr α) ↔ M.IsAutPerm α := by
  subst h; exact Iff.rfl

/-- Canonical cycle set isomorphism from `(M.cast h).toCycleSet` to `M.toCycleSet` induced by
`(finCongr h).symm`. -/
@[nolint defsWithUnderscore]
noncomputable def castCycleSetEquiv {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁) :
    @CycleSetEquiv (Fin n₂) (Fin n₁) (M.cast h).toCycleSet M.toCycleSet :=
  let _ : CycleSet (Fin n₂) := (M.cast h).toCycleSet
  let _ : CycleSet (Fin n₁) := M.toCycleSet
  ⟨(finCongr h).symm, fun i j ↦ by
    change (finCongr h).symm (M.cast h i j) = M ((finCongr h).symm i) ((finCongr h).symm j)
    rw [cast_apply, Equiv.symm_apply_apply]⟩

lemma castCycleSetEquiv_def {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁) :
    (@CycleSetEquiv.toEquiv (Fin n₂) (Fin n₁) (M.cast h).toCycleSet M.toCycleSet
      (M.castCycleSetEquiv h)) = (finCongr h).symm := by rfl

@[simp, grind =] lemma castCycleSetEquiv_apply {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁)
    (i : Fin n₂) : M.castCycleSetEquiv h i = (finCongr h).symm i := by rfl

@[simp, grind =] lemma castCycleSetEquiv_symm_apply {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁)
    (i : Fin n₁) : (@CycleSetEquiv.symm (Fin n₂) (Fin n₁) (M.cast h).toCycleSet M.toCycleSet
      (M.castCycleSetEquiv h)) i = finCongr h i := by rfl

/-- `CycleMatrix.IsMultipermutationOfLevel` is invariant under `CycleMatrix.cast`. -/
@[grind =] theorem isMultipermutationOfLevel_cast_iff {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (M : CycleMatrix n₁) (r : ℕ) :
    (M.cast h).IsMultipermutationOfLevel r ↔ M.IsMultipermutationOfLevel r :=
  @CycleSet.isMultipermutationOfLevel_congr (Fin n₂) (Fin n₁)
    (M.cast h).toCycleSet inferInstance M.toCycleSet inferInstance (M.castCycleSetEquiv h) r

/-- `CycleMatrix.multipermLevel` is invariant under `CycleMatrix.cast`. -/
@[grind =] theorem multipermLevel_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (M : CycleMatrix n₁) :
    (M.cast h).multipermLevel = M.multipermLevel :=
  @CycleSet.multipermLevel_congr (Fin n₂) (Fin n₁)
    (M.cast h).toCycleSet inferInstance M.toCycleSet inferInstance (M.castCycleSetEquiv h)

/-- Round-trip identity recovering `M.toNondegenerateCycleSet` from `M.toYBESolution`. -/
@[simp, grind =] theorem toYBESolution_toNondegenerateCycleSet {n : ℕ} (M : CycleMatrix n) :
    M.toYBESolution.toNondegenerateCycleSet = M.toNondegenerateCycleSet := by
  rw [toYBESolution_def, ← NondegenerateCycleSet.equivInvolutiveNondegenerateYBE_apply,
    ← NondegenerateCycleSet.equivInvolutiveNondegenerateYBE_symm_apply]
  exact (NondegenerateCycleSet.equivInvolutiveNondegenerateYBE (Fin n)).symm_apply_apply _

/-- Round-trip identity recovering `M.toCycleSet` from `M.toYBESolution`. -/
@[grind =] theorem toYBESolution_toCycleSet {n : ℕ} (M : CycleMatrix n) :
    M.toYBESolution.toNondegenerateCycleSet.toCycleSet = M.toCycleSet := by
  rw [toYBESolution_toNondegenerateCycleSet, toNondegenerateCycleSet_toCycleSet]

end Cast

end CycleMatrix

/-! ### Dyadic Half-Swap Permutation $\sigma_{2^m}$ on `Fin (2 ^ m)` -/

section DyadicHalfSwap

private lemma two_pow_add_self (k : ℕ) : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_two]

private lemma sub_two_pow_lt {m x : ℕ} (hx : x < 2 ^ (m + 1)) : x - 2 ^ m < 2 ^ m := by
  have h : x < 2 ^ m + 2 ^ m := hx.trans_eq (two_pow_add_self m).symm; omega

private lemma lt_two_pow_succ_of_lt {m x : ℕ} (hx : x < 2 ^ m) : x < 2 ^ (m + 1) :=
  hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))

private lemma add_two_pow_lt_succ {m x : ℕ} (hx : x < 2 ^ m) : x + 2 ^ m < 2 ^ (m + 1) :=
  (Nat.add_lt_add_right hx (2 ^ m)).trans_eq (two_pow_add_self m)

/-- The dyadic half-swap permutation $\sigma_{2^m}$ on `Fin (2 ^ m)`: equal to `1` for $m = 0$, and
for $m = k + 1$ swapping the two contiguous blocks of length $2^k$ via
`Equiv.sumComm (Fin (2 ^ k)) (Fin (2 ^ k))`. -/
@[expose, nolint defsWithUnderscore]
def dyadicHalfSwap : ∀ m : ℕ, Equiv.Perm (Fin (2 ^ m))
  | 0 => 1
  | k + 1 =>
    (finCongr ((mul_two (2 ^ k)).symm.trans (pow_succ 2 k).symm)).permCongr
      (finSumFinEquiv.permCongr (Equiv.sumComm (Fin (2 ^ k)) (Fin (2 ^ k))))

@[simp, grind =] lemma dyadicHalfSwap_zero : dyadicHalfSwap 0 = 1 := rfl

/-- Definitional block-swap representation of `dyadicHalfSwap (k + 1)` along any proof
`h : 2 ^ k + 2 ^ k = 2 ^ (k + 1)`. -/
lemma dyadicHalfSwap_succ_def (k : ℕ) (h : 2 ^ k + 2 ^ k = 2 ^ (k + 1)) :
    dyadicHalfSwap (k + 1) =
      (finCongr h).permCongr
        (finSumFinEquiv.permCongr (Equiv.sumComm (Fin (2 ^ k)) (Fin (2 ^ k)))) := rfl

/-- On `Fin 2`, `dyadicHalfSwap 1` is the transposition `Equiv.swap 0 1`. -/
theorem dyadicHalfSwap_one : dyadicHalfSwap 1 = Equiv.swap 0 1 := by decide

/-- Explicit piecewise index formula for `dyadicHalfSwap (k + 1)`: elements in `[0, 2 ^ k)` are
shifted up by `2 ^ k`, and elements in `[2 ^ k, 2 ^ (k + 1))` are shifted down by `2 ^ k`. -/
@[simp, grind =] theorem val_dyadicHalfSwap_succ (k : ℕ) (j : Fin (2 ^ (k + 1))) :
    (dyadicHalfSwap (k + 1) j).val =
      if j.val < 2 ^ k then j.val + 2 ^ k else j.val - 2 ^ k := by
  let e := finCongr (two_pow_add_self k)
  have hval_e : ∀ x : Fin (2 ^ k + 2 ^ k), (e x).val = x.val := fun _ ↦ rfl
  have hval_symm : (e.symm j).val = j.val := rfl
  change (e (finSumFinEquiv (Equiv.sumComm (Fin (2 ^ k)) (Fin (2 ^ k))
    (finSumFinEquiv.symm (e.symm j))))).val = _
  by_cases hj : j.val < 2 ^ k
  · have hej : e.symm j = Fin.castAdd (2 ^ k) ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hej, finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
      finSumFinEquiv_apply_right, hval_e, Fin.val_natAdd, add_comm]
    simp only [hj, ↓reduceIte]
  · have hej : e.symm j = Fin.natAdd (2 ^ k) ⟨j.val - 2 ^ k, sub_two_pow_lt j.isLt⟩ := by
      rw [Fin.ext_iff, hval_symm, Fin.val_natAdd]; dsimp only; omega
    rw [hej, finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
      finSumFinEquiv_apply_left, hval_e, Fin.val_castAdd]
    simp only [hj, ↓reduceIte]

/-- Modular translation formula `(dyadicHalfSwap (k + 1) j).val = (j.val + 2 ^ k) % 2 ^ (k + 1)`. -/
theorem val_dyadicHalfSwap_succ_eq_mod (k : ℕ) (j : Fin (2 ^ (k + 1))) :
    (dyadicHalfSwap (k + 1) j).val = (j.val + 2 ^ k) % 2 ^ (k + 1) := by
  rw [val_dyadicHalfSwap_succ]
  have hlt := j.isLt
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := (two_pow_add_self k).symm
  split_ifs with hj
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hsub : j.val + 2 ^ k = 2 ^ (k + 1) + (j.val - 2 ^ k) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma list_prod_perm_apply_eq_self {α : Type*} :
    ∀ (l : List (Equiv.Perm α)) (x : α), (∀ σ ∈ l, σ x = x) → l.prod x = x
  | [], _, _ => rfl
  | σ :: tl, x, h => by
    rw [List.prod_cons, Equiv.Perm.mul_apply,
      list_prod_perm_apply_eq_self tl x fun τ hτ ↦ h τ (List.mem_cons_of_mem σ hτ),
      h σ List.mem_cons_self]

private lemma list_map_prod_perm_apply {ι α : Type*} {f : ι → Equiv.Perm α} {x : α} {i₀ : ι} :
    ∀ {l : List ι}, l.Nodup → i₀ ∈ l →
      (∀ i ∈ l, i ≠ i₀ → f i x = x ∧ f i (f i₀ x) = f i₀ x) →
      (l.map f).prod x = f i₀ x
  | [], _, hmem, _ => absurd hmem List.not_mem_nil
  | a :: tl, hnd, hmem, hfix => by
    obtain ⟨hanot, hnd_tl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    by_cases ha : a = i₀
    · subst ha
      have htl : (tl.map f).prod x = x :=
        list_prod_perm_apply_eq_self (tl.map f) x fun σ hσ ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hσ
          exact (hfix i (List.mem_cons_of_mem a hi) (fun h ↦ hanot (h ▸ hi))).1
      rw [htl]
    · rw [list_map_prod_perm_apply hnd_tl
        ((List.mem_cons.mp hmem).resolve_left (Ne.symm ha))
        (fun i hi hne ↦ hfix i (List.mem_cons_of_mem a hi) hne)]
      exact (hfix a List.mem_cons_self ha).2

/-- Product-of-disjoint-transpositions representation
$\sigma_{2^{k+1}} = \prod_{i=0}^{2^k - 1} (i, i + 2^k)$ of `dyadicHalfSwap (k + 1)`. -/
theorem dyadicHalfSwap_succ_eq_prod_swap (k : ℕ) :
    dyadicHalfSwap (k + 1) =
      ((List.finRange (2 ^ k)).map fun i : Fin (2 ^ k) ↦
        Equiv.swap
          ⟨i.val, i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩
          ⟨i.val + 2 ^ k, (Nat.add_lt_add_right i.isLt (2 ^ k)).trans_eq
            ((mul_two (2 ^ k)).symm.trans (pow_succ 2 k).symm)⟩).prod := by
  classical
  let f : Fin (2 ^ k) → Equiv.Perm (Fin (2 ^ (k + 1))) := fun i ↦
    Equiv.swap
      ⟨i.val, i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩
      ⟨i.val + 2 ^ k, (Nat.add_lt_add_right i.isLt (2 ^ k)).trans_eq
        ((mul_two (2 ^ k)).symm.trans (pow_succ 2 k).symm)⟩
  refine Equiv.ext fun j ↦ ?_
  let i₀ : Fin (2 ^ k) := ⟨j.val % 2 ^ k, Nat.mod_lt j.val (Nat.two_pow_pos k)⟩
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := (two_pow_add_self k).symm
  have hj_lt := j.isLt
  have hfi₀ : f i₀ j = dyadicHalfSwap (k + 1) j := by
    refine Fin.ext ?_
    rw [val_dyadicHalfSwap_succ]
    by_cases hj : j.val < 2 ^ k
    · have hj_eq : j = ⟨i₀.val, lt_two_pow_succ_of_lt i₀.isLt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hj).symm
      simp only [hj, ↓reduceIte]; dsimp only [f]; rw [hj_eq, Equiv.swap_apply_left]
    · have hmod : j.val % 2 ^ k = j.val - 2 ^ k := by
        have hsub : j.val = 2 ^ k + (j.val - 2 ^ k) := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hj_eq : j = ⟨i₀.val + 2 ^ k, add_two_pow_lt_succ i₀.isLt⟩ :=
        Fin.ext (by dsimp only [i₀]; omega)
      simp only [hj, ↓reduceIte]; dsimp only [f]; rw [hj_eq, Equiv.swap_apply_right]
      dsimp only; omega
  have hfix : ∀ (i : Fin (2 ^ k)) (x : Fin (2 ^ (k + 1))), i.val ≠ x.val % 2 ^ k → f i x = x := by
    intro i x hne_mod
    have hi_lt := i.isLt
    have hx_lt := x.isLt
    by_cases hx : x.val < 2 ^ k
    · rw [Nat.mod_eq_of_lt hx] at hne_mod
      exact Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (by dsimp only [f]; omega))
        (Fin.ne_of_val_ne (by dsimp only [f]; omega))
    · have hmod : x.val % 2 ^ k = x.val - 2 ^ k := by
        have hsub : x.val = 2 ^ k + (x.val - 2 ^ k) := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hne_mod
      exact Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (by dsimp only [f]; omega))
        (Fin.ne_of_val_ne (by dsimp only [f]; omega))
  symm
  rw [← hfi₀]
  refine list_map_prod_perm_apply (List.nodup_finRange (2 ^ k)) (List.mem_finRange i₀)
    fun i _ hne ↦ ⟨hfix i j fun h ↦ hne (Fin.ext h), ?_⟩
  rw [hfi₀]
  refine hfix i (dyadicHalfSwap (k + 1) j) fun h ↦ hne (Fin.ext (h.trans ?_))
  rw [val_dyadicHalfSwap_succ]
  dsimp only [i₀]
  by_cases hj : j.val < 2 ^ k
  · simp only [hj, ↓reduceIte, Nat.add_mod_right]
  · simp only [hj, ↓reduceIte]
    have hsub : j.val = 2 ^ k + (j.val - 2 ^ k) := by omega
    conv_rhs => rw [hsub, Nat.add_mod_left]

/-- Every `dyadicHalfSwap m` is involutive. -/
theorem involutive_dyadicHalfSwap (m : ℕ) : Function.Involutive (dyadicHalfSwap m) := by
  rcases m with _ | k; · intro _; rfl
  intro j; refine Fin.ext ?_
  rw [val_dyadicHalfSwap_succ, val_dyadicHalfSwap_succ]
  have hlt := j.isLt
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := (two_pow_add_self k).symm
  split_ifs <;> omega

@[simp, grind =] theorem dyadicHalfSwap_apply_apply (m : ℕ) (j : Fin (2 ^ m)) :
    dyadicHalfSwap m (dyadicHalfSwap m j) = j := involutive_dyadicHalfSwap m j

@[simp, grind =] theorem dyadicHalfSwap_mul_self (m : ℕ) :
    dyadicHalfSwap m * dyadicHalfSwap m = 1 := Equiv.ext (involutive_dyadicHalfSwap m)

@[simp, grind =] theorem dyadicHalfSwap_inv (m : ℕ) :
    (dyadicHalfSwap m)⁻¹ = dyadicHalfSwap m := inv_eq_iff_mul_eq_one.mpr (dyadicHalfSwap_mul_self m)

@[simp, grind =] theorem dyadicHalfSwap_symm (m : ℕ) :
    (dyadicHalfSwap m).symm = dyadicHalfSwap m := dyadicHalfSwap_inv m

/-- For every $m \ge 1$, `dyadicHalfSwap m` is distinct from the identity permutation. -/
theorem dyadicHalfSwap_ne_one {m : ℕ} (hm : 1 ≤ m) : dyadicHalfSwap m ≠ 1 := by
  rcases m with _ | k; · omega
  intro h
  have h0 := congr_arg Fin.val (Equiv.congr_fun h ⟨0, Nat.two_pow_pos (k + 1)⟩)
  have hk := Nat.two_pow_pos k
  rw [val_dyadicHalfSwap_succ] at h0
  simp only [Fin.val_mk, hk, ↓reduceIte, Equiv.Perm.coe_one, id_eq] at h0; omega

end DyadicHalfSwap

/-! ### Recursive Dyadic Cycle Matrix Tower $X_{2^m}$ -/

section DyadicTower

/-- The half-swap transposition $\sigma_2 = \mathrm{dyadicHalfSwap}\;1$ is an automorphism of the
$2 \times 2$ trivial cycle matrix $X_2 = \mathrm{CycleMatrix.trivial}\;2$. -/
theorem isAutPerm_dyadicHalfSwap_trivial_two :
    (CycleMatrix.trivial 2).IsAutPerm (dyadicHalfSwap 1) := by
  rw [CycleMatrix.isAutPerm_iff]
  intro _ _
  rfl

/-- Bundled recursive dyadic cycle matrix of size $2^{k+1}$ paired with the proof that
`dyadicHalfSwap (k + 1)` is an automorphism. -/
@[expose, nolint defsWithUnderscore]
def multipermTowerWithAut :
    ∀ k : ℕ, {M : CycleMatrix (2 ^ (k + 1)) // M.IsAutPerm (dyadicHalfSwap (k + 1))}
  | 0 => ⟨CycleMatrix.trivial 2, isAutPerm_dyadicHalfSwap_trivial_two⟩
  | k + 1 =>
    let prev := multipermTowerWithAut k
    ⟨(prev.1.unionAut prev.1 (dyadicHalfSwap (k + 1)) (dyadicHalfSwap (k + 1))
        prev.2 prev.2).cast ((mul_two (2 ^ (k + 1))).symm.trans (pow_succ 2 (k + 1)).symm), by
      rw [dyadicHalfSwap_succ_def (k + 1) (two_pow_add_self (k + 1)),
        CycleMatrix.isAutPerm_cast_iff]
      exact CycleMatrix.isAutPerm_unionAut_sumComm prev.1 (dyadicHalfSwap (k + 1)) prev.2⟩

/-- Recursive dyadic tower of cycle matrices of size $2^{k+1}$: `multipermTower 0` is the
$2 \times 2$ trivial cycle matrix $X_2$, and `multipermTower (k + 1)` doubles `multipermTower k`
via `CycleMatrix.unionAut` along `dyadicHalfSwap (k + 1)`. -/
@[expose, nolint defsWithUnderscore]
def multipermTower (k : ℕ) : CycleMatrix (2 ^ (k + 1)) := (multipermTowerWithAut k).1

lemma multipermTower_def (k : ℕ) : multipermTower k = (multipermTowerWithAut k).1 := rfl

/-- For every $k \in \mathbb{N}$, `dyadicHalfSwap (k + 1)` is an automorphism of
`multipermTower k`. -/
theorem isAutPerm_dyadicHalfSwap_multipermTower (k : ℕ) :
    (multipermTower k).IsAutPerm (dyadicHalfSwap (k + 1)) := (multipermTowerWithAut k).2

@[simp, grind =] lemma multipermTower_zero : multipermTower 0 = CycleMatrix.trivial 2 := rfl

/-- Definitional recursive step expressing `multipermTower (k + 1)` as the size-casted $2 \times 2$
automorphism-coupled union of `multipermTower k` with itself along `dyadicHalfSwap (k + 1)`. -/
lemma multipermTower_succ_def (k : ℕ) (h : 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2))
    (hα : (multipermTower k).IsAutPerm (dyadicHalfSwap (k + 1))) :
    multipermTower (k + 1) = ((multipermTower k).unionAut (multipermTower k)
      (dyadicHalfSwap (k + 1)) (dyadicHalfSwap (k + 1)) hα hα).cast h := rfl

/-- Coordinate value of `multipermTower (k + 1)` in the top-left $2^{k+1} \times 2^{k+1}$ block. -/
theorem val_multipermTower_succ_lt_lt (k : ℕ) {i j : Fin (2 ^ (k + 2))}
    (hi : i.val < 2 ^ (k + 1)) (hj : j.val < 2 ^ (k + 1)) :
    (multipermTower (k + 1) i j).val = (multipermTower k ⟨i.val, hi⟩ ⟨j.val, hj⟩).val := by
  let h := two_pow_add_self (k + 1)
  rw [multipermTower_succ_def k h (isAutPerm_dyadicHalfSwap_multipermTower k),
    CycleMatrix.val_cast_apply]
  have hi' : (finCongr h).symm i = Fin.castAdd (2 ^ (k + 1)) ⟨i.val, hi⟩ := Fin.ext rfl
  have hj' : (finCongr h).symm j = Fin.castAdd (2 ^ (k + 1)) ⟨j.val, hj⟩ := Fin.ext rfl
  rw [hi', hj', CycleMatrix.unionAut_castAdd_castAdd, Fin.val_castAdd]

/-- Coordinate value of `multipermTower (k + 1)` in the top-right $2^{k+1} \times 2^{k+1}$
block. -/
theorem val_multipermTower_succ_lt_ge (k : ℕ) {i j : Fin (2 ^ (k + 2))}
    (hi : i.val < 2 ^ (k + 1)) (hj : 2 ^ (k + 1) ≤ j.val) :
    (multipermTower (k + 1) i j).val = (dyadicHalfSwap (k + 1)
      ⟨j.val - 2 ^ (k + 1), Nat.sub_lt_left_of_lt_add hj
        (j.isLt.trans_eq ((pow_succ 2 (k + 1)).trans (mul_two (2 ^ (k + 1)))))⟩).val +
      2 ^ (k + 1) := by
  let h := two_pow_add_self (k + 1)
  have hval_j : ((finCongr h).symm j).val = j.val := rfl
  rw [multipermTower_succ_def k h (isAutPerm_dyadicHalfSwap_multipermTower k),
    CycleMatrix.val_cast_apply]
  have hi' : (finCongr h).symm i = Fin.castAdd (2 ^ (k + 1)) ⟨i.val, hi⟩ := Fin.ext rfl
  have hj' : (finCongr h).symm j =
      Fin.natAdd (2 ^ (k + 1)) ⟨j.val - 2 ^ (k + 1), sub_two_pow_lt j.isLt⟩ := by
    rw [Fin.ext_iff, hval_j, Fin.val_natAdd]; dsimp only; omega
  rw [hi', hj', CycleMatrix.unionAut_castAdd_natAdd, Fin.val_natAdd, add_comm]

/-- Coordinate value of `multipermTower (k + 1)` in the bottom-left $2^{k+1} \times 2^{k+1}$
block. -/
theorem val_multipermTower_succ_ge_lt (k : ℕ) {i j : Fin (2 ^ (k + 2))}
    (hi : 2 ^ (k + 1) ≤ i.val) (hj : j.val < 2 ^ (k + 1)) :
    (multipermTower (k + 1) i j).val = (dyadicHalfSwap (k + 1) ⟨j.val, hj⟩).val := by
  let h := two_pow_add_self (k + 1)
  have hval_i : ((finCongr h).symm i).val = i.val := rfl
  rw [multipermTower_succ_def k h (isAutPerm_dyadicHalfSwap_multipermTower k),
    CycleMatrix.val_cast_apply]
  have hi' : (finCongr h).symm i =
      Fin.natAdd (2 ^ (k + 1)) ⟨i.val - 2 ^ (k + 1), sub_two_pow_lt i.isLt⟩ := by
    rw [Fin.ext_iff, hval_i, Fin.val_natAdd]; dsimp only; omega
  have hj' : (finCongr h).symm j = Fin.castAdd (2 ^ (k + 1)) ⟨j.val, hj⟩ := Fin.ext rfl
  rw [hi', hj', CycleMatrix.unionAut_natAdd_castAdd, Fin.val_castAdd]

/-- Coordinate value of `multipermTower (k + 1)` in the bottom-right $2^{k+1} \times 2^{k+1}$
block. -/
theorem val_multipermTower_succ_ge_ge (k : ℕ) {i j : Fin (2 ^ (k + 2))}
    (hi : 2 ^ (k + 1) ≤ i.val) (hj : 2 ^ (k + 1) ≤ j.val) :
    (multipermTower (k + 1) i j).val = (multipermTower k
      ⟨i.val - 2 ^ (k + 1), Nat.sub_lt_left_of_lt_add hi
        (i.isLt.trans_eq ((pow_succ 2 (k + 1)).trans (mul_two (2 ^ (k + 1)))))⟩
      ⟨j.val - 2 ^ (k + 1), Nat.sub_lt_left_of_lt_add hj
        (j.isLt.trans_eq ((pow_succ 2 (k + 1)).trans (mul_two (2 ^ (k + 1)))))⟩).val +
      2 ^ (k + 1) := by
  let h := two_pow_add_self (k + 1)
  have hval_i : ((finCongr h).symm i).val = i.val := rfl
  have hval_j : ((finCongr h).symm j).val = j.val := rfl
  rw [multipermTower_succ_def k h (isAutPerm_dyadicHalfSwap_multipermTower k),
    CycleMatrix.val_cast_apply]
  have hi' : (finCongr h).symm i =
      Fin.natAdd (2 ^ (k + 1)) ⟨i.val - 2 ^ (k + 1), sub_two_pow_lt i.isLt⟩ := by
    rw [Fin.ext_iff, hval_i, Fin.val_natAdd]; dsimp only; omega
  have hj' : (finCongr h).symm j =
      Fin.natAdd (2 ^ (k + 1)) ⟨j.val - 2 ^ (k + 1), sub_two_pow_lt j.isLt⟩ := by
    rw [Fin.ext_iff, hval_j, Fin.val_natAdd]; dsimp only; omega
  rw [hi', hj', CycleMatrix.unionAut_natAdd_natAdd, Fin.val_natAdd, add_comm]

/-- The $m$-indexed dyadic cycle matrix $X_{2^m}$ on `Fin (2 ^ m)`: equal to `CycleMatrix.trivial 1`
at $m = 0$ and `multipermTower k` at $m = k + 1$ (so $X_2 = \mathrm{trivial}\;2$ at $m = 1$). -/
@[expose, nolint defsWithUnderscore]
def dyadicMultipermMatrix : ∀ m : ℕ, CycleMatrix (2 ^ m)
  | 0 => CycleMatrix.trivial 1
  | k + 1 => multipermTower k

@[simp, grind =] lemma dyadicMultipermMatrix_zero :
    dyadicMultipermMatrix 0 = CycleMatrix.trivial 1 := rfl

@[simp, grind =] lemma dyadicMultipermMatrix_succ (k : ℕ) :
    dyadicMultipermMatrix (k + 1) = multipermTower k := rfl

/-- At $m = 1$, `dyadicMultipermMatrix 1` is the $2 \times 2$ trivial cycle matrix $X_2$. -/
theorem dyadicMultipermMatrix_one : dyadicMultipermMatrix 1 = CycleMatrix.trivial 2 := rfl

/-- For every $m \in \mathbb{N}$, `dyadicHalfSwap m` is an automorphism of
`dyadicMultipermMatrix m`. -/
theorem isAutPerm_dyadicHalfSwap_dyadicMultipermMatrix :
    ∀ m : ℕ, (dyadicMultipermMatrix m).IsAutPerm (dyadicHalfSwap m)
  | 0 => fun _ _ ↦ rfl
  | k + 1 => isAutPerm_dyadicHalfSwap_multipermTower k

/-- Block recursion formula expressing $X_{2^{m+1}}$ (`dyadicMultipermMatrix (m + 1)`) for any
$m \ge 1$ and proof `h : 2 ^ m + 2 ^ m = 2 ^ (m + 1)` as the $2 \times 2$ coupled union of
$X_{2^m}$ with itself along $\sigma_{2^m}$. -/
theorem dyadicMultipermMatrix_succ_eq_cast_unionAut {m : ℕ} (hm : 1 ≤ m)
    (h : 2 ^ m + 2 ^ m = 2 ^ (m + 1)) :
    dyadicMultipermMatrix (m + 1) = ((dyadicMultipermMatrix m).unionAut (dyadicMultipermMatrix m)
      (dyadicHalfSwap m) (dyadicHalfSwap m) (isAutPerm_dyadicHalfSwap_dyadicMultipermMatrix m)
      (isAutPerm_dyadicHalfSwap_dyadicMultipermMatrix m)).cast h := by
  rcases m with _ | k; · omega
  rfl

/-- Canonical $2 \times 2$ block recursion for `dyadicMultipermMatrix (m + 1)` for every
$m \ge 1$. -/
theorem dyadicMultipermMatrix_succ_block_eq {m : ℕ} (hm : 1 ≤ m) :
    dyadicMultipermMatrix (m + 1) = ((dyadicMultipermMatrix m).unionAut (dyadicMultipermMatrix m)
      (dyadicHalfSwap m) (dyadicHalfSwap m) (isAutPerm_dyadicHalfSwap_dyadicMultipermMatrix m)
      (isAutPerm_dyadicHalfSwap_dyadicMultipermMatrix m)).cast (by rw [pow_succ, mul_two]) :=
  dyadicMultipermMatrix_succ_eq_cast_unionAut hm _

end DyadicTower

/-! ### Explicit $4 \times 4$ and $8 \times 8$ Benchmarks -/

section Benchmarks

/-- Explicit $0$-indexed $4 \times 4$ matrix of $X_{2^2}$ (`dyadicMultipermMatrix 2`) on `Fin 4`. -/
theorem dyadicMultipermMatrix_two_toMatrix_eq : (dyadicMultipermMatrix 2).toMatrix =
    Matrix.of ![![0, 1, 3, 2], ![0, 1, 3, 2], ![1, 0, 2, 3], ![1, 0, 2, 3]] := by decide

/-- Explicit $1$-indexed $4 \times 4$ integer matrix of $X_{2^2}$ (`dyadicMultipermMatrix 2`) over
$U_4 = \{1, 2, 3, 4\}$. -/
theorem dyadicMultipermMatrix_two_intMatrix_eq : (dyadicMultipermMatrix 2).intMatrix =
    Matrix.of ![![1, 2, 4, 3], ![1, 2, 4, 3], ![2, 1, 3, 4], ![2, 1, 3, 4]] := by decide

/-- Explicit $0$-indexed $8 \times 8$ matrix of $X_{2^3}$ (`dyadicMultipermMatrix 3`) on `Fin 8`. -/
theorem dyadicMultipermMatrix_three_toMatrix_eq : (dyadicMultipermMatrix 3).toMatrix =
    Matrix.of ![![0, 1, 3, 2, 6, 7, 4, 5], ![0, 1, 3, 2, 6, 7, 4, 5],
      ![1, 0, 2, 3, 6, 7, 4, 5], ![1, 0, 2, 3, 6, 7, 4, 5],
      ![2, 3, 0, 1, 4, 5, 7, 6], ![2, 3, 0, 1, 4, 5, 7, 6],
      ![2, 3, 0, 1, 5, 4, 6, 7], ![2, 3, 0, 1, 5, 4, 6, 7]] := by decide

/-- Explicit $1$-indexed $8 \times 8$ integer matrix of $X_{2^3}$ (`dyadicMultipermMatrix 3`) over
$U_8 = \{1, \ldots, 8\}$. -/
theorem dyadicMultipermMatrix_three_intMatrix_eq : (dyadicMultipermMatrix 3).intMatrix =
    Matrix.of ![![1, 2, 4, 3, 7, 8, 5, 6], ![1, 2, 4, 3, 7, 8, 5, 6],
      ![2, 1, 3, 4, 7, 8, 5, 6], ![2, 1, 3, 4, 7, 8, 5, 6],
      ![3, 4, 1, 2, 5, 6, 8, 7], ![3, 4, 1, 2, 5, 6, 8, 7],
      ![3, 4, 1, 2, 6, 5, 7, 8], ![3, 4, 1, 2, 6, 5, 7, 8]] := by decide

end Benchmarks

end Papers.arxiv_2303_09398
