module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengfa Liu, Hongbo Li, "Large-Plaintext
   Functional Bootstrapping in FHE with Small Bootstrapping Keys", arXiv:2310.12441 (v1),
   https://arxiv.org/abs/2310.12441. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2310_12441.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monic Monomial Permutation Matrices, Cyclic Block Powers, and Indicator Vectors

Core Section 3 carriers and cyclic-block power formulas for `arXiv:2310.12441v1`: monic monomials
over `𝔽 = ℚ[X] / (X ^ N + 1)`, explicit `mmpmMatrix` presentation, the subgroup `MMPM_r` of
`GL (Fin r) (NegacyclicField N)`, cyclic-group representations `Φ : ℤ_{q'} →* MMPM_r`, cyclic
shift blocks `cyclicMonomialMatrix`, Lemma 3 (Eq. (3.6)) and full-cycle identity (Eq. (3.9)),
the canonical `BootMMPM` generator matrix (Eq. (3.11)), and the monic monomial indicator vector
set `MMIV_r`. All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.IsMonicMonomial`, `Papers.arxiv_2310_12441.mmpmMatrix`,
  `Papers.arxiv_2310_12441.IsMMPMMatrix`, `Papers.arxiv_2310_12441.mmpmSubgroup`,
  `Papers.arxiv_2310_12441.mmpmRepMatrix`: monic monomial permutation matrices and subgroup
  `MMPM_r ≤ GL (Fin r) (NegacyclicField N)`.
- `Papers.arxiv_2310_12441.cyclicPredPerm`, `Papers.arxiv_2310_12441.cyclicMonomialMatrix`,
  `Papers.arxiv_2310_12441.cyclicMonomialMatrix_pow`,
  `Papers.arxiv_2310_12441.cyclicMonomialMatrix_pow_dim`: cyclic-block matrices and Lemma 3.
- `Papers.arxiv_2310_12441.stdBootMatrix`, `Papers.arxiv_2310_12441.stdBootRingMatrix`,
  `Papers.arxiv_2310_12441.MMIV`: standard `BootMMPM` generator matrices and indicator set
  `MMIV_r`.

## Source correspondence

- `Large-Plaintext.tex:844-870, 951-977, 997-1003, 1031-1040, 1075-1081` (Eq. (3.2),
  Lemma 3 / Eq. (3.6), Eq. (3.9), Eq. (3.11)).
-/

public section

namespace Papers.arxiv_2310_12441

open Matrix

/-- An element of `NegacyclicField N` is a monic monomial if it lies in `{x ^ u | u ∈ Fin (2N)}`
(`Large-Plaintext.tex:849-861`). -/
def IsMonicMonomial (N : ℕ) (a : NegacyclicField N) : Prop :=
  ∃ u : Fin (2 * N), a = (negacyclicGen ℚ N) ^ (u : ℕ)

theorem isMonicMonomial_def (N : ℕ) (a : NegacyclicField N) :
    IsMonicMonomial N a = ∃ u : Fin (2 * N), a = (negacyclicGen ℚ N) ^ (u : ℕ) := by rfl

@[simp]
theorem isMonicMonomial_iff {N : ℕ} {a : NegacyclicField N} :
    IsMonicMonomial N a ↔ ∃ u : Fin (2 * N), a = (negacyclicGen ℚ N) ^ (u : ℕ) := by rfl

/-- Explicit `r × r` monic monomial permutation matrix `(x ^ (u_i) δ_{i, φ(j)})`
(`\label{BP:1}`, `Large-Plaintext.tex:856-862`). -/
noncomputable def mmpmMatrix (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N))
    (φ : Equiv.Perm (Fin r)) : Matrix (Fin r) (Fin r) (NegacyclicField N) :=
  Matrix.of fun i j ↦ if i = φ j then (negacyclicGen ℚ N) ^ (u i : ℕ) else 0

theorem mmpmMatrix_def (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N))
    (φ : Equiv.Perm (Fin r)) :
    mmpmMatrix N u φ =
      Matrix.of fun i j ↦ if i = φ j then (negacyclicGen ℚ N) ^ (u i : ℕ) else 0 := by rfl

@[simp]
theorem mmpmMatrix_apply (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N))
    (φ : Equiv.Perm (Fin r)) (i j : Fin r) :
    mmpmMatrix N u φ i j = if i = φ j then (negacyclicGen ℚ N) ^ (u i : ℕ) else 0 := by rfl

/-- Row-and-column characterization of an `r × r` monic monomial permutation matrix: every row
and every column has a unique nonzero entry, and that nonzero entry is a monic monomial
(`Large-Plaintext.tex:849-852`). -/
def IsMMPMMatrix (N r : ℕ) (A : Matrix (Fin r) (Fin r) (NegacyclicField N)) : Prop :=
  (∀ i : Fin r, ∃! j : Fin r, A i j ≠ 0) ∧
    (∀ j : Fin r, ∃! i : Fin r, A i j ≠ 0) ∧
    ∀ i j : Fin r, A i j ≠ 0 → IsMonicMonomial N (A i j)

theorem isMMPMMatrix_def (N r : ℕ) (A : Matrix (Fin r) (Fin r) (NegacyclicField N)) :
    IsMMPMMatrix N r A =
      ((∀ i : Fin r, ∃! j : Fin r, A i j ≠ 0) ∧
        (∀ j : Fin r, ∃! i : Fin r, A i j ≠ 0) ∧
        ∀ i j : Fin r, A i j ≠ 0 → IsMonicMonomial N (A i j)) := by rfl

/-- Product of two `mmpmMatrix` elements is an `mmpmMatrix`. -/
theorem mmpmMatrix_mul (N : ℕ) [hN : Fact (IsPowerOfTwo N)] {r : ℕ}
    (u v : Fin r → Fin (2 * N)) (φ ψ : Equiv.Perm (Fin r)) :
    mmpmMatrix N u φ * mmpmMatrix N v ψ =
      mmpmMatrix N
        (fun i ↦ ⟨((u i : ℕ) + (v (φ.symm i) : ℕ)) % (2 * N),
          Nat.mod_lt _ (by linarith [hN.out.pos])⟩)
        (φ * ψ) := by
  ext i j
  simp only [Matrix.mul_apply, mmpmMatrix_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (ψ j)]
  · by_cases hi : i = φ (ψ j)
    · subst hi
      simp only [↓reduceIte, Equiv.symm_apply_apply, ← pow_add]
      exact (negacyclicFieldGen_pow_eq_iff N).mpr (Nat.mod_modEq _ _).symm
    · simp [hi]
  · intro k _ hk
    simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Identity matrix is `mmpmMatrix` with `u = 0` and `φ = 1`. -/
theorem mmpmMatrix_zero_one (N : ℕ) [hN : Fact (IsPowerOfTwo N)] (r : ℕ) :
    mmpmMatrix N (fun _ ↦ ⟨0, by linarith [hN.out.pos]⟩) (1 : Equiv.Perm (Fin r)) = 1 := by
  ext i j
  simp [mmpmMatrix_apply, Matrix.one_apply]

/-- Equivalence between `IsMMPMMatrix` and the explicit `mmpmMatrix` presentation. -/
theorem isMMPMMatrix_iff_exists_mmpmMatrix (N r : ℕ) [hN : Fact (IsPowerOfTwo N)]
    (A : Matrix (Fin r) (Fin r) (NegacyclicField N)) :
    IsMMPMMatrix N r A ↔
      ∃ (u : Fin r → Fin (2 * N)) (φ : Equiv.Perm (Fin r)), A = mmpmMatrix N u φ := by
  classical
  constructor
  · rintro ⟨hrow, hcol, hmon⟩
    let φFun : Fin r → Fin r := fun j ↦ (hcol j).choose
    have hφ_spec : ∀ j, A (φFun j) j ≠ 0 ∧ ∀ i, A i j ≠ 0 → i = φFun j :=
      fun j ↦ (hcol j).choose_spec
    let ψFun : Fin r → Fin r := fun i ↦ (hrow i).choose
    have hψ_spec : ∀ i, A i (ψFun i) ≠ 0 ∧ ∀ j, A i j ≠ 0 → j = ψFun i :=
      fun i ↦ (hrow i).choose_spec
    have hleft : ∀ j, ψFun (φFun j) = j :=
      fun j ↦ ((hψ_spec (φFun j)).2 j (hφ_spec j).1).symm
    have hright : ∀ i, φFun (ψFun i) = i :=
      fun i ↦ ((hφ_spec (ψFun i)).2 i (hψ_spec i).1).symm
    let φ : Equiv.Perm (Fin r) :=
      { toFun := φFun
        invFun := ψFun
        left_inv := hleft
        right_inv := hright }
    have hu : ∀ i : Fin r, ∃ u : Fin (2 * N), A i (ψFun i) = (negacyclicGen ℚ N) ^ (u : ℕ) :=
      fun i ↦ hmon i (ψFun i) (hψ_spec i).1
    refine ⟨fun i ↦ (hu i).choose, φ, ?_⟩
    ext i j
    simp only [mmpmMatrix_apply]
    by_cases hij : i = φ j
    · subst hij
      simp only [↓reduceIte, φ, Equiv.coe_fn_mk]
      exact (congrArg (A (φFun j)) (hleft j).symm).trans (hu (φFun j)).choose_spec
    · simp only [hij, ↓reduceIte]
      by_contra hnz
      exact hij ((hφ_spec j).2 i hnz)
  · rintro ⟨u, φ, rfl⟩
    have hx_ne : ∀ k : ℕ, (negacyclicGen ℚ N) ^ k ≠ 0 := negacyclicFieldGen_pow_ne_zero N
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine ⟨φ.symm i, by simp [hx_ne], fun j hj ↦ ?_⟩
      by_contra hne
      have hij : i ≠ φ j := fun h ↦ hne (by rw [h, Equiv.symm_apply_apply])
      simp [hij] at hj
    · intro j
      refine ⟨φ j, by simp [hx_ne], fun i hi ↦ ?_⟩
      by_contra hne
      simp [hne] at hi
    · intro i j hij
      by_cases h : i = φ j
      · exact ⟨u i, by simp [h]⟩
      · simp [h] at hij

/-- Explicit unit element in `GL (Fin r) (NegacyclicField N)` built from `u` and `φ`. -/
noncomputable def mmpmGL (N : ℕ) [hN : Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) (φ : Equiv.Perm (Fin r)) :
    GL (Fin r) (NegacyclicField N) :=
  let uInv : Fin r → Fin (2 * N) :=
    fun i ↦ ⟨(2 * N - (u (φ i) : ℕ)) % (2 * N), Nat.mod_lt _ (by linarith [hN.out.pos])⟩
  { val := mmpmMatrix N u φ
    inv := mmpmMatrix N uInv φ.symm
    val_inv := by
      rw [mmpmMatrix_mul, ← mmpmMatrix_zero_one N r]
      congr 1
      · funext i
        ext
        simp only [uInv, Equiv.apply_symm_apply]
        have hlt : (u i : ℕ) < 2 * N := (u i).isLt
        have hmod : ((u i : ℕ) + (2 * N - (u i : ℕ)) % (2 * N)) % (2 * N) =
            ((u i : ℕ) + (2 * N - (u i : ℕ))) % (2 * N) :=
          (Nat.mod_modEq (2 * N - (u i : ℕ)) (2 * N)).add_left (u i : ℕ)
        rw [hmod, show (u i : ℕ) + (2 * N - (u i : ℕ)) = 2 * N by omega, Nat.mod_self]
      · exact mul_inv_cancel φ
    inv_val := by
      rw [mmpmMatrix_mul, ← mmpmMatrix_zero_one N r]
      congr 1
      · funext i
        ext
        simp only [uInv, Equiv.symm_symm]
        have hlt : (u (φ i) : ℕ) < 2 * N := (u (φ i)).isLt
        rw [Nat.mod_add_mod, show 2 * N - (u (φ i) : ℕ) + (u (φ i) : ℕ) = 2 * N by omega,
          Nat.mod_self]
      · exact inv_mul_cancel φ }

@[simp]
theorem mmpmGL_val (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) (φ : Equiv.Perm (Fin r)) :
    (mmpmGL N u φ : Matrix (Fin r) (Fin r) (NegacyclicField N)) = mmpmMatrix N u φ := by rfl

/-- Subgroup `MMPM_r ≤ GL (Fin r) (NegacyclicField N)` of all `r × r` monic monomial permutation
matrices (`Large-Plaintext.tex:849-853`). -/
noncomputable def mmpmSubgroup (N r : ℕ) [hN : Fact (IsPowerOfTwo N)] :
    Subgroup (GL (Fin r) (NegacyclicField N)) where
  carrier := {g | IsMMPMMatrix N r g.val}
  one_mem' := (isMMPMMatrix_iff_exists_mmpmMatrix N r 1).mpr
    ⟨fun _ ↦ ⟨0, by linarith [hN.out.pos]⟩, 1, (mmpmMatrix_zero_one N r).symm⟩
  mul_mem' {a b} ha hb := by
    rcases (isMMPMMatrix_iff_exists_mmpmMatrix N r a.val).mp ha with ⟨ua, φa, haeq⟩
    rcases (isMMPMMatrix_iff_exists_mmpmMatrix N r b.val).mp hb with ⟨ub, φb, hbeq⟩
    rw [Set.mem_ofPred_eq, Units.val_mul, haeq, hbeq, mmpmMatrix_mul]
    exact (isMMPMMatrix_iff_exists_mmpmMatrix N r _).mpr ⟨_, _, rfl⟩
  inv_mem' {a} ha := by
    rcases (isMMPMMatrix_iff_exists_mmpmMatrix N r a.val).mp ha with ⟨u, φ, haeq⟩
    have ha_gl : a = mmpmGL N u φ := Units.ext haeq
    rw [Set.mem_ofPred_eq, ha_gl]
    exact (isMMPMMatrix_iff_exists_mmpmMatrix N r _).mpr ⟨_, φ.symm, rfl⟩

@[simp]
theorem mem_mmpmSubgroup_iff {N r : ℕ} [Fact (IsPowerOfTwo N)]
    {g : GL (Fin r) (NegacyclicField N)} :
    g ∈ mmpmSubgroup N r ↔ IsMMPMMatrix N r g.val := by rfl

/-- Underlying `r × r` matrix of a representation
`Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r` evaluated at `k ∈ ZMod q'`. -/
noncomputable def mmpmRepMatrix {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r) (k : ZMod q') :
    Matrix (Fin r) (Fin r) (NegacyclicField N) :=
  ((Φ (Multiplicative.ofAdd k) : mmpmSubgroup N r) : GL (Fin r) (NegacyclicField N)).val

theorem mmpmRepMatrix_def {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r) (k : ZMod q') :
    mmpmRepMatrix Φ k =
      ((Φ (Multiplicative.ofAdd k) : mmpmSubgroup N r) :
        GL (Fin r) (NegacyclicField N)).val := by rfl

@[simp]
theorem mmpmRepMatrix_zero {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r) :
    mmpmRepMatrix Φ 0 = 1 := by
  simp [mmpmRepMatrix_def]

@[simp]
theorem mmpmRepMatrix_add {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r) (a b : ZMod q') :
    mmpmRepMatrix Φ (a + b) = mmpmRepMatrix Φ a * mmpmRepMatrix Φ b := by
  simp [mmpmRepMatrix_def, ofAdd_add, map_mul]

@[simp]
theorem mmpmRepMatrix_natCast {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r) (m : ℕ) :
    mmpmRepMatrix Φ (m : ZMod q') = (mmpmRepMatrix Φ 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, mmpmRepMatrix_add, ih, pow_succ]

/-- Cyclic predecessor shift `τ(i) = (i - 1) mod r` on `Fin r` (`Large-Plaintext.tex:952-953`). -/
def cyclicPredPerm (r : ℕ) : Equiv.Perm (Fin r) where
  toFun i := ⟨(i.val + r - 1) % r, Nat.mod_lt _ i.pos⟩
  invFun i := ⟨(i.val + 1) % r, Nat.mod_lt _ i.pos⟩
  left_inv i := by
    ext
    dsimp
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show r - 1 < r by omega),
        show r - 1 + 1 = r by omega, Nat.mod_self]
    · have h1 : (i.val + r - 1) % r = i.val - 1 := by
        rw [show i.val + r - 1 = (i.val - 1) + r by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    dsimp
    have hi := i.isLt
    by_cases hlast : i.val + 1 = r
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show r - 1 < r by omega)]
      omega
    · have hlt : i.val + 1 < r := by omega
      rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + r - 1 = i.val + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]

@[simp]
theorem cyclicPredPerm_apply {r : ℕ} (i : Fin r) :
    (cyclicPredPerm r i : ℕ) = (i.val + r - 1) % r := by rfl

@[simp]
theorem cyclicPredPerm_symm_apply {r : ℕ} (i : Fin r) :
    ((cyclicPredPerm r).symm i : ℕ) = (i.val + 1) % r := by rfl

/-- Iterating `τ` `l` times computes `(i - l) mod r`. -/
theorem cyclicPredPerm_iterate_val {r : ℕ} (l : ℕ) (i : Fin r) :
    (((cyclicPredPerm r)^[l] i : Fin r) : ℕ) = (i.val + l * (r - 1)) % r := by
  have hr : 0 < r := i.pos
  induction l generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [cyclicPredPerm_apply]
    have h1 : (i.val + r - 1) % r + l * (r - 1) ≡ i.val + (r - 1) + l * (r - 1) [MOD r] := by
      rw [show i.val + r - 1 = i.val + (r - 1) by omega]
      exact (Nat.mod_modEq _ r).add_right _
    rw [h1]
    congr 1
    ring

/-- Cyclic-block monic monomial matrix `(x ^ (u_i) δ_{τ(i), j})` (`\label{form:Ak}`,
`Large-Plaintext.tex:877-885, 951-953`). -/
noncomputable def cyclicMonomialMatrix (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N)) :
    Matrix (Fin r) (Fin r) (NegacyclicField N) :=
  mmpmMatrix N u (cyclicPredPerm r).symm

theorem cyclicMonomialMatrix_def (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N)) :
    cyclicMonomialMatrix N u = mmpmMatrix N u (cyclicPredPerm r).symm := by rfl

@[simp]
theorem cyclicMonomialMatrix_apply (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N)) (i j : Fin r) :
    cyclicMonomialMatrix N u i j =
      if cyclicPredPerm r i = j then (negacyclicGen ℚ N) ^ (u i : ℕ) else 0 := by
  simp only [cyclicMonomialMatrix_def, mmpmMatrix_apply]
  have hiff : (i = (cyclicPredPerm r).symm j) ↔ (cyclicPredPerm r i = j) :=
    Equiv.eq_symm_apply (cyclicPredPerm r)
  simp [hiff]

/-- Exact `l`-th power formula for a cyclic-block monic monomial matrix (`\label{order:0}`,
`Large-Plaintext.tex:951-959`). -/
theorem cyclicMonomialMatrix_pow (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N))
    (l : ℕ) (i j : Fin r) :
    (cyclicMonomialMatrix N u ^ l) i j =
      if (cyclicPredPerm r)^[l] i = j then
        (negacyclicGen ℚ N) ^ (∑ t : Fin l, (u ((cyclicPredPerm r)^[(t : ℕ)] i) : ℕ))
      else 0 := by
  induction l generalizing i j with
  | zero =>
    simp [Matrix.one_apply]
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single ((cyclicPredPerm r)^[l] i)]
    · simp only [ih, ↓reduceIte, cyclicMonomialMatrix_apply, Function.iterate_succ_apply']
      split_ifs with h
      · rw [← pow_add, Fin.sum_univ_castSucc]
        simp
      · simp
    · intro v _ hv
      rw [ih i v]
      simp [hv.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- After `r` steps, `τ^[r]` is the identity permutation on `Fin r`. -/
@[simp]
theorem cyclicPredPerm_iterate_dim (r : ℕ) : (cyclicPredPerm r)^[r] = id := by
  funext i
  ext
  rw [cyclicPredPerm_iterate_val]
  have hmul : i.val + r * (r - 1) = i.val + (r - 1) * r := by ring
  rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  rfl

/-- Full-cycle power identity `A ^ r = x ^ (∑_i u_i) • I_r` (`\label{A:rtimes}`,
`Large-Plaintext.tex:997-1001`). -/
theorem cyclicMonomialMatrix_pow_dim (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N)) :
    cyclicMonomialMatrix N u ^ r =
      ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) •
        (1 : Matrix (Fin r) (Fin r) (NegacyclicField N)) := by
  ext i j
  rw [cyclicMonomialMatrix_pow, cyclicPredPerm_iterate_dim, id_eq]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hij
  · congr 1
    have hbij : Function.Bijective (fun t : Fin r ↦ (cyclicPredPerm r)^[(t : ℕ)] i) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, rfl⟩
      dsimp at hab
      have ha := cyclicPredPerm_iterate_val (a : ℕ) i
      have hb := cyclicPredPerm_iterate_val (b : ℕ) i
      rw [hab] at ha
      have hmod : i.val + (a : ℕ) * (r - 1) ≡ i.val + (b : ℕ) * (r - 1) [MOD r] :=
        ha.symm.trans hb
      have hsub := Nat.ModEq.add_left_cancel' i.val hmod
      have hneg : ∀ m : ℕ, m * (r - 1) + m ≡ 0 [MOD r] := fun m ↦ by
        have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel i.pos
        calc m * (r - 1) + m = m * (r - 1 + 1) := by ring
          _ = m * r := by rw [hr1]
          _ ≡ 0 [MOD r] := by simp [Nat.ModEq]
      have hab_mod : (a : ℕ) ≡ (b : ℕ) [MOD r] := by
        have h1 := hsub.add_right ((a : ℕ) + (b : ℕ))
        have h2 : (a : ℕ) * (r - 1) + ((a : ℕ) + (b : ℕ)) =
            ((a : ℕ) * (r - 1) + (a : ℕ)) + (b : ℕ) := by ring
        have h3 : (b : ℕ) * (r - 1) + ((a : ℕ) + (b : ℕ)) =
            ((b : ℕ) * (r - 1) + (b : ℕ)) + (a : ℕ) := by ring
        rw [h2, h3] at h1
        have ha0 := (hneg (a : ℕ)).add_right (b : ℕ)
        have hb0 := (hneg (b : ℕ)).add_right (a : ℕ)
        simp only [zero_add] at ha0 hb0
        exact (hb0.symm.trans h1.symm).trans ha0
      ext
      simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hab_mod
    exact Fintype.sum_bijective _ hbij _ (fun k ↦ (u k : ℕ)) (fun _ ↦ rfl)
  · rfl

/-- Standard `BootMMPM` exponent vector `(1, 0, ..., 0)`. -/
def stdBootExponents (N r : ℕ) [hN : Fact (IsPowerOfTwo N)] : Fin r → Fin (2 * N) :=
  fun i ↦ if (i : ℕ) = 0 then ⟨1, by linarith [hN.out.pos]⟩ else ⟨0, by linarith [hN.out.pos]⟩

theorem stdBootExponents_def (N r : ℕ) [hN : Fact (IsPowerOfTwo N)] (i : Fin r) :
    stdBootExponents N r i =
      if (i : ℕ) = 0 then ⟨1, by linarith [hN.out.pos]⟩ else ⟨0, by linarith [hN.out.pos]⟩ := by
  rfl

/-- Standard `BootMMPM` generator matrix `[0, x; I_{r - 1}, 0]` over `NegacyclicField N`
(`\label{ex:BP}`, `Large-Plaintext.tex:1033-1040`). -/
noncomputable def stdBootMatrix (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    Matrix (Fin r) (Fin r) (NegacyclicField N) :=
  cyclicMonomialMatrix N (stdBootExponents N r)

theorem stdBootMatrix_def (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    stdBootMatrix N r = cyclicMonomialMatrix N (stdBootExponents N r) := by rfl

/-- Standard `BootMMPM` generator matrix `[0, x; I_{r - 1}, 0]` over any `NegacyclicRing R N`
(used directly over `ℛ_N` and `ℛ_{N, Q}` in Section 4). -/
noncomputable def stdBootRingMatrix (R : Type*) [CommRing R] (N r : ℕ) :
    Matrix (Fin r) (Fin r) (NegacyclicRing R N) :=
  Matrix.of fun i j ↦
    if cyclicPredPerm r i = j then
      if (i : ℕ) = 0 then negacyclicGen R N else 1
    else 0

theorem stdBootRingMatrix_def (R : Type*) [CommRing R] (N r : ℕ) :
    stdBootRingMatrix R N r =
      Matrix.of fun i j ↦
        if cyclicPredPerm r i = j then
          if (i : ℕ) = 0 then negacyclicGen R N else 1
        else 0 := by rfl

@[simp]
theorem stdBootRingMatrix_apply (R : Type*) [CommRing R] (N r : ℕ) (i j : Fin r) :
    stdBootRingMatrix R N r i j =
      if cyclicPredPerm r i = j then
        if (i : ℕ) = 0 then negacyclicGen R N else 1
      else 0 := by rfl

/-- Set `MMIV_r = {x ^ i • e_j | i ∈ Fin (2N), j ∈ Fin r}` of monic monomial indicator vectors
(`Large-Plaintext.tex:1075-1080`). -/
def MMIV (N r : ℕ) : Set (Fin r → NegacyclicField N) :=
  {v | ∃ (i : Fin (2 * N)) (j : Fin r),
    v = ((negacyclicGen ℚ N) ^ (i : ℕ)) • Pi.single j (1 : NegacyclicField N)}

theorem mmiv_def (N r : ℕ) :
    MMIV N r =
      {v | ∃ (i : Fin (2 * N)) (j : Fin r),
        v = ((negacyclicGen ℚ N) ^ (i : ℕ)) • Pi.single j (1 : NegacyclicField N)} := by rfl

@[simp]
theorem mem_mmiv_iff {N r : ℕ} {v : Fin r → NegacyclicField N} :
    v ∈ MMIV N r ↔
      ∃ (i : Fin (2 * N)) (j : Fin r),
        v = ((negacyclicGen ℚ N) ^ (i : ℕ)) • Pi.single j (1 : NegacyclicField N) := by rfl

end Papers.arxiv_2310_12441
