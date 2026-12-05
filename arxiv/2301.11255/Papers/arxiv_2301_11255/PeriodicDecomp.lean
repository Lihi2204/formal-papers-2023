module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs
public import Papers.arxiv_2301_11255.Mean
public import Papers.arxiv_2301_11255.Dilation

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Periodic Decomposition Theorems and $d$-Independent Tiles in $\mathbb{Z}^d$

Formalizes the periodic decomposition theorem (Theorem 3.1), its higher-level generalization
(Theorem 8.2), the periodic decomposition for $k$ independent tiles (Theorem 1.1), and the
periodicity and finiteness theorem for $d$ independent tiles in $\mathbb{Z}^d$ (Theorem 1.2)
from Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint co-tiles in
$\mathbb{Z}^d$* (`arXiv:2301.11255`, Discrete Analysis 2024:13).

## Main declarations

- `tupleFinset`, `mem_tupleFinset_iff`, `card_tupleFinset`,
  `rank_closure_smul_eq_of_linearIndependent`.
- `level_ell_structure_theorem`, `level_ell_structure_theorem_max_level`,
  `not_literal_level_ell_structure_theorem_const`.
- `periodic_decomposition_theorem` (Theorem 3.1), `periodic_decomposition` (Theorem 1.1).
- `level_ell_d_independent_periodic`, `d_independent_tiles_int_periodic`,
  `d_independent_tiles_periodic`, `d_independent_tiles_finite_coTiles`, `d_independent_tiles`
  (Theorem 1.2).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255`):
- **Section 1**: `\label{thm:periodic_decomposition}`, `\label{thm:d_independent_tiles}`
  (lines 236–246).
- **Section 3**: `\label{thm:structure_theorem}` and proofs of Theorems 3.1, 1.1, and 1.2
  (lines 615–749).
- **Section 8.3**: `\label{thm:level_ell_structure_theorem}` (lines 1367–1396).

## Formalization Notes

- **Theorem 8.2 (`\label{thm:level_ell_structure_theorem}`, Section 8.3, `arXiv:2301.11255`
  lines 1372–1393)**: Three typographical slips appear in the displayed formulas:
  (1) in item (a) the sum index is written $v_{i+1} \in F_{i+1}$ rather than
  $v_{i+1} \in F_{i+1}^*$;
  (2) in item (b) the constant term is written
  $\sum_{j=1}^i (-1)^{j-1} (\prod_{t=1}^j \ell_t)(\prod_{s=1}^{j-1} |F_s|)$ rather than
  $\sum_{j=1}^i (-1)^{j-1} \ell_j \prod_{s=1}^{j-1} (|F_s| - 1)$
  (for $d = 1$, $k = 2$, $F_1 = F_2 = \{0, 1\}$, $\ell_1 = \ell_2 = 2$, $f \equiv 1$, the
  literal constant evaluates to $-6$, giving $1 + (-6) = -5 \neq 1$; see
  `not_literal_level_ell_structure_theorem_const`);
  (3) in item (c) the index on $\ell_k$ in $\max_{1 \le i \le k} \ell_k$ is a typo for $\ell_i$,
  and when $\ell_j = 0$ for all $j$ the factor $\max_j \ell_j = 0$ degenerates $q$ to $1$.
  `level_ell_structure_theorem` proves the sharp corrected statement for all
  $\ell : \mathrm{Fin}\,k \to \mathbb{N}$ with
  $q = \mathrm{primeProdLe}((\max f - \min f) \max_j |F_j|)$, and
  `level_ell_structure_theorem_max_level` recovers the $\max_j \ell_j$ bound whenever
  $\exists j, 1 \le \ell_j$.
-/

@[expose] public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise

/-! ### 1. Punctured tuple finsets and `ℤ`-rank of dilated independent spans -/

section TupleAndRank

/-- The finite set of punctured tuples `F_0^* × ⋯ × F_i^*`, represented as functions
`v : Fin (i.1 + 1) → Γ` with `v t ∈ puncturedTile (F ⟨t.1, …⟩)` for all `t`. -/
noncomputable def tupleFinset {Γ : Type*} [Zero Γ] {k : ℕ}
    (F : Fin k → Finset Γ) (i : Fin k) : Finset (Fin (i.1 + 1) → Γ) :=
  Fintype.piFinset fun t : Fin (i.1 + 1) ↦ puncturedTile (F ⟨t.1, by omega⟩)
theorem tupleFinset_def {Γ : Type*} [Zero Γ] {k : ℕ} (F : Fin k → Finset Γ) (i : Fin k) :
    tupleFinset F i =
      Fintype.piFinset fun t : Fin (i.1 + 1) ↦ puncturedTile (F ⟨t.1, by omega⟩) := rfl

@[simp, grind =]
theorem mem_tupleFinset_iff {Γ : Type*} [Zero Γ] {k : ℕ}
    {F : Fin k → Finset Γ} {i : Fin k} {v : Fin (i.1 + 1) → Γ} :
    v ∈ tupleFinset F i ↔ ∀ t : Fin (i.1 + 1), v t ∈ puncturedTile (F ⟨t.1, by omega⟩) :=
  Fintype.mem_piFinset

theorem card_tupleFinset {Γ : Type*} [Zero Γ] {k : ℕ} (F : Fin k → Finset Γ) (i : Fin k) :
    (tupleFinset F i).card = ∏ t : Fin (i.1 + 1), (puncturedTile (F ⟨t.1, by omega⟩)).card :=
  Fintype.card_piFinset _

private def snocEquiv (n : ℕ) (α : Type*) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := Prod.ext (funext fun s ↦ by simp [Fin.init]) (by simp)
  right_inv f := Fin.snoc_init_self f

private theorem sum_tupleFinset_zero {Γ M : Type*} [Zero Γ] [AddCommMonoid M] {k : ℕ}
    (hk : 0 < k) (F : Fin k → Finset Γ) (g : (Fin 1 → Γ) → M) :
    ∑ v ∈ tupleFinset F ⟨0, hk⟩, g v = ∑ u ∈ puncturedTile (F ⟨0, hk⟩), g (fun _ ↦ u) :=
  Finset.sum_bij (fun v _ ↦ v 0) (fun _ hv ↦ mem_tupleFinset_iff.mp hv 0)
    (fun _ _ _ _ h ↦ funext fun t ↦ by fin_cases t; exact h)
    (fun u hu ↦ ⟨fun _ ↦ u, mem_tupleFinset_iff.mpr fun t ↦ by fin_cases t; exact hu, rfl⟩)
    (fun _ _ ↦ congrArg g (funext fun t ↦ by fin_cases t; rfl))

private theorem sum_tupleFinset_succ {Γ M : Type*} [Zero Γ] [AddCommMonoid M] {k : ℕ}
    (F : Fin k → Finset Γ) (i : Fin k) (hi : i.1 + 1 < k)
    (g : (Fin (i.1 + 1 + 1) → Γ) → M) :
    ∑ v' ∈ tupleFinset F ⟨i.1 + 1, hi⟩, g v' =
      ∑ v ∈ tupleFinset F i, ∑ u ∈ puncturedTile (F ⟨i.1 + 1, hi⟩), g (Fin.snoc v u) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun v' _ ↦ (Fin.init v', v' (Fin.last (i.1 + 1))))
    (fun v' hv' ↦ Finset.mem_product.mpr ⟨mem_tupleFinset_iff.mpr fun t ↦ by
      simpa [Fin.init] using mem_tupleFinset_iff.mp hv' t.castSucc,
      by simpa using mem_tupleFinset_iff.mp hv' (Fin.last (i.1 + 1))⟩)
    (fun v₁ _ v₂ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, h1, h2])
    (fun ⟨v, u⟩ hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hv, hu⟩
      exact ⟨Fin.snoc v u, mem_tupleFinset_iff.mpr fun t ↦ Fin.lastCases (by simpa using hu)
        (fun s ↦ by simpa using mem_tupleFinset_iff.mp hv s) t,
        Prod.ext (funext fun s ↦ by simp [Fin.init]) (by simp)⟩)
    (fun v' _ ↦ by simp only [Fin.snoc_init_self])

/-- In any abelian group `Γ`, scaling a `ℤ`-linearly independent `k`-tuple `v` by a positive
integer `q` generates an additive subgroup of `ℤ`-rank `k`. -/
theorem rank_closure_smul_eq_of_linearIndependent {Γ : Type*} [AddCommGroup Γ]
    {k q : ℕ} (hq : q ≠ 0) {v : Fin k → Γ}
    (hv : LinearIndependent ℤ v) :
    Module.rank ℤ (AddSubgroup.closure (Set.range fun t : Fin k ↦ (q : ℤ) • v t)) =
      (k : Cardinal) := by
  let u : Fin k → Γ := fun t ↦ (q : ℤ) • v t
  have hu : LinearIndependent ℤ u := Fintype.linearIndependent_iff.mpr fun g hg t ↦ by
    have hlin : ∑ s : Fin k, (g s * (q : ℤ)) • v s = 0 := by simpa only [u, mul_smul] using hg
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hlin t)).resolve_right
      (Int.natCast_ne_zero.mpr hq)
  have hsub : (AddSubgroup.closure (Set.range u)).toIntSubmodule =
      Submodule.span ℤ (Set.range u) :=
    le_antisymm
      (fun _ hx ↦ ((AddSubgroup.closure_le (Submodule.span ℤ (Set.range u)).toAddSubgroup).mpr
        Submodule.subset_span) hx)
      (Submodule.span_le.mpr AddSubgroup.subset_closure)
  change Module.rank ℤ (AddSubgroup.closure (Set.range u)).toIntSubmodule = (k : Cardinal)
  rw [(LinearEquiv.ofEq _ _ hsub).rank_eq]
  simpa [Cardinal.mk_fintype] using (Module.Basis.span hu).mk_eq_rank.symm

private theorem closure_smul_le_of_dvd {Γ ι : Type*} [AddCommGroup Γ] {q₁ q₂ : ℕ}
    (hdvd : q₁ ∣ q₂) (v : ι → Γ) :
    AddSubgroup.closure (Set.range fun t ↦ (q₂ : ℤ) • v t) ≤
      AddSubgroup.closure (Set.range fun t ↦ (q₁ : ℤ) • v t) := by
  obtain ⟨c, rfl⟩ := hdvd
  refine (AddSubgroup.closure_le _).mpr fun _ ⟨t, ht⟩ ↦ ?_
  rw [← ht]; dsimp only
  rw [show ((q₁ * c : ℕ) : ℤ) • v t = (c : ℤ) • ((q₁ : ℤ) • v t) by
    rw [Nat.cast_mul, mul_comm, mul_smul]]
  exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self t)) (c : ℤ)

end TupleAndRank

/-! ### 2. Cesàro approximants and the shared level-`ℓ` structure core -/

section StructureCore

private noncomputable def approxPhi {k d : ℕ} (q : ℕ) (f : (Fin d → ℤ) → ℤ)
    (m : ℕ) (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)) (w : Fin d → ℤ) : ℝ :=
  ((m : ℝ)⁻¹ ^ (i.1 + 1)) * ∑ n : Fin (i.1 + 1) → Fin m,
    (f (w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ)

private theorem approxPhi_mem_Icc {k d : ℕ} (q : ℕ) {f : (Fin d → ℤ) → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) {m : ℕ} (hm : 1 ≤ m) (i : Fin k)
    (v : Fin (i.1 + 1) → (Fin d → ℤ)) (w : Fin d → ℤ) :
    approxPhi q f m i v w ∈ Set.Icc (intRangeMin f hbdd : ℝ) (intRangeMax f hbdd : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : 0 ≤ (m : ℝ)⁻¹ ^ (i.1 + 1) := by positivity
  have hcard : ((Finset.univ : Finset (Fin (i.1 + 1) → Fin m)).card : ℝ) =
      (m : ℝ) ^ (i.1 + 1) := by simp [Fintype.card_pi, Finset.prod_const]
  have hcan : (m : ℝ)⁻¹ ^ (i.1 + 1) * (m : ℝ) ^ (i.1 + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hm0, one_pow]
  let g : (Fin (i.1 + 1) → Fin m) → ℝ :=
    fun n ↦ (f (w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ)
  have hlo := Finset.sum_le_sum (s := Finset.univ) (f := fun _ ↦ (intRangeMin f hbdd : ℝ))
    (g := g) fun _ _ ↦ Int.cast_le (R := ℝ).mpr (intRangeMin_le hbdd _)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (f := g)
    (g := fun _ ↦ (intRangeMax f hbdd : ℝ)) fun _ _ ↦
      Int.cast_le (R := ℝ).mpr (le_intRangeMax hbdd _)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlo hhi; rw [Set.mem_Icc, approxPhi]
  exact ⟨by simpa only [← mul_assoc, hcan, one_mul, g] using mul_le_mul_of_nonneg_left hlo hpow,
    by simpa only [← mul_assoc, hcan, one_mul, g] using mul_le_mul_of_nonneg_left hhi hpow⟩

private theorem avg_dilation_punctured {k d : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (h0 : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) {ℓ : Fin k → ℕ} {f : (Fin d → ℤ) → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ))
    {q : ℕ} (hq : ∀ j : Fin k, primeProdLe (intRangeDiam f hbdd * (F j).card) ∣ q)
    {m : ℕ} (hm : 1 ≤ m) (j : Fin k) (x : Fin d → ℤ) :
    (f x : ℝ) = (ℓ j : ℝ) - ∑ u ∈ puncturedTile (F j),
      (m : ℝ)⁻¹ * ∑ n : Fin m, (f (x - (1 + n.1.succ * q) • u) : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ n : Fin m, (f x : ℝ) = (ℓ j : ℝ) -
      ∑ u ∈ puncturedTile (F j), (f (x - (1 + n.1.succ * q) • u) : ℝ) := fun n ↦ by
    let r := 1 + n.1.succ * q
    have hmod : r ≡ 1 [MOD primeProdLe (intRangeDiam f hbdd * (F j).card)] :=
      (show r ≡ 1 [MOD q] by rw [Nat.ModEq, Nat.add_mul_mod_self_right]).of_dvd (hq j)
    have hdil := congrFun (dilation_lemma_torsionFree hbdd (hconv j) (by omega) hmod) x
    have hcop : Nat.Coprime r (torsionOrderProd (F j)) := by
      rw [torsionOrderProd_eq_one_of_torsionFree]; exact Nat.coprime_one_right r
    rw [finsetIndConv_dilateTile_eq_sum (by omega) hcop] at hdil
    have hins : @insert (Fin d → ℤ) _ _ 0 (puncturedTile (F j)) = F j := by
      classical ext y; simp only [Finset.mem_insert, mem_puncturedTile_iff]
      exact ⟨fun h ↦ h.elim (fun hy ↦ hy ▸ h0 j) And.left,
        fun hy ↦ by by_cases hy0 : y = 0 <;> tauto⟩
    have hsplit : ∑ v ∈ F j, f (x - r • v) = f x + ∑ u ∈ puncturedTile (F j), f (x - r • u) := by
      classical conv_lhs => rw [← hins]
      rw [Finset.sum_insert (zero_notMem_puncturedTile (F j)), smul_zero, sub_zero]
    rw [hsplit] at hdil; have hreal : (f x : ℝ) + ∑ u ∈ puncturedTile (F j),
      (f (x - r • u) : ℝ) = (ℓ j : ℝ) := by exact_mod_cast hdil
    linarith
  have havg : (m : ℝ)⁻¹ * ∑ _ : Fin m, (f x : ℝ) = (f x : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hm0]
  rw [← havg, Finset.sum_congr rfl fun n _ ↦ hpt n, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm0,
    Finset.sum_comm, Finset.mul_sum]

private theorem approxPhi_base {k d : ℕ} (hk : 0 < k) {F : Fin k → Finset (Fin d → ℤ)}
    (h0 : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) {ℓ : Fin k → ℕ} {f : (Fin d → ℤ) → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ))
    {q : ℕ} (hq : ∀ j : Fin k, primeProdLe (intRangeDiam f hbdd * (F j).card) ∣ q)
    {m : ℕ} (hm : 1 ≤ m) (w : Fin d → ℤ) :
    (f w : ℝ) = (ℓ ⟨0, hk⟩ : ℝ) -
      ∑ v ∈ tupleFinset F ⟨0, hk⟩, approxPhi q f m ⟨0, hk⟩ v w := by
  rw [avg_dilation_punctured h0 hbdd hconv hq hm ⟨0, hk⟩ w, sum_tupleFinset_zero hk]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [approxPhi, pow_one]; congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)).symm _ _ fun _ ↦ by simp

private theorem approxPhi_rec {k d : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (h0 : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) {ℓ : Fin k → ℕ} {f : (Fin d → ℤ) → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ))
    {q : ℕ} (hq : ∀ j : Fin k, primeProdLe (intRangeDiam f hbdd * (F j).card) ∣ q)
    {m : ℕ} (hm : 1 ≤ m) (i : Fin k) (hi : i.1 + 1 < k)
    (v : Fin (i.1 + 1) → (Fin d → ℤ)) (w : Fin d → ℤ) :
    approxPhi q f m i v w = (ℓ ⟨i.1 + 1, hi⟩ : ℝ) -
      ∑ u ∈ puncturedTile (F ⟨i.1 + 1, hi⟩),
        approxPhi q f m ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [approxPhi, Finset.sum_congr rfl fun _ _ ↦
      avg_dilation_punctured h0 hbdd hconv hq hm ⟨i.1 + 1, hi⟩ _,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_sub]
  rw [show (m : ℝ)⁻¹ ^ (i.1 + 1) * ((m : ℝ) ^ (i.1 + 1) * (ℓ ⟨i.1 + 1, hi⟩ : ℝ)) =
      (ℓ ⟨i.1 + 1, hi⟩ : ℝ) by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hm0, one_pow, one_mul],
    Finset.sum_comm, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [approxPhi, ← Finset.mul_sum, ← mul_assoc, ← pow_succ, ← Fintype.sum_prod_type']
  exact congrArg _ <| Fintype.sum_equiv (snocEquiv (i.1 + 1) (Fin m)) _ _ fun ⟨n, n'⟩ ↦ by
    congr 2; rw [sub_sub]; congr 1; symm; rw [Fin.sum_univ_castSucc]; simp [snocEquiv]

private theorem approxPhi_telescope {k d : ℕ} (q : ℕ) {f : (Fin d → ℤ) → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) {m : ℕ} (hm : 1 ≤ m) (i : Fin k)
    (v : Fin (i.1 + 1) → (Fin d → ℤ)) (t₀ : Fin (i.1 + 1)) (w : Fin d → ℤ) :
    |approxPhi q f m i v (w + (q : ℤ) • v t₀) - approxPhi q f m i v w| ≤
      (m : ℝ)⁻¹ * (intRangeDiam f hbdd : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : 0 ≤ (m : ℝ)⁻¹ ^ (i.1 + 1) := by positivity
  rw [approxPhi, approxPhi, ← mul_sub, abs_mul, abs_of_nonneg hpow]
  let e := Equiv.piSplitAt t₀ (fun _ : Fin (i.1 + 1) ↦ Fin m)
  let term (x : Fin d → ℤ) (a : Fin m) (r : {t : Fin (i.1 + 1) // t ≠ t₀} → Fin m) : ℝ :=
    (f (x - ∑ t : Fin (i.1 + 1), (1 + (e.symm (a, r) t).1.succ * q) • v t) : ℝ)
  have hsplit : ∀ x : Fin d → ℤ,
      (∑ n : Fin (i.1 + 1) → Fin m,
        (f (x - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ)) =
      ∑ r, ∑ a, term x a r := fun x ↦
    (Fintype.sum_equiv e (fun n ↦ (f (x - ∑ t, (1 + (n t).1.succ * q) • v t) : ℝ))
      (fun p ↦ term x p.1 p.2) fun _ ↦ by simp [term]).trans (Fintype.sum_prod_type_right _)
  rw [hsplit, hsplit, ← Finset.sum_sub_distrib]
  have htele : ∀ r, |(∑ a, term (w + (q : ℤ) • v t₀) a r) - (∑ a, term w a r)| ≤
      (intRangeDiam f hbdd : ℝ) := fun r ↦ by
    let rest : Fin d → ℤ := ∑ t ∈ Finset.univ.erase t₀,
      (1 + (if h : t = t₀ then 0 else (r ⟨t, h⟩).1.succ) * q) • v t
    let g : ℕ → ℝ := fun a ↦ (f (w - rest - (1 + a * q) • v t₀) : ℝ)
    have hsum_eq : ∀ a : Fin m,
        ∑ t : Fin (i.1 + 1), (1 + (e.symm (a, r) t).1.succ * q) • v t =
        (1 + (a.1 + 1) * q) • v t₀ + rest := fun a ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
      refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun t ht ↦ ?_)
      have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht; simp [e, hne]
    have h1 : (∑ a, term (w + (q : ℤ) • v t₀) a r) = ∑ a ∈ Finset.range m, g a := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [term, hsum_eq a, g]; congr 2
      rw [show (1 + (a.1 + 1) * q) • v t₀ = (1 + a.1 * q) • v t₀ + (q : ℤ) • v t₀ by
        rw [Nat.succ_mul, ← add_assoc, add_nsmul, natCast_zsmul]]; abel
    have h2 : (∑ a, term w a r) = ∑ a ∈ Finset.range m, g (a + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [term, hsum_eq a, g]; congr 2; abel
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub' g m, abs_le]
    have hdiff : (intRangeMax f hbdd : ℝ) - (intRangeMin f hbdd : ℝ) =
        (intRangeDiam f hbdd : ℝ) := by exact_mod_cast intRangeMax_sub_intRangeMin f hbdd
    have hlo : ∀ n, (intRangeMin f hbdd : ℝ) ≤ g n :=
      fun _ ↦ Int.cast_le.mpr (intRangeMin_le hbdd _)
    have hhi : ∀ n, g n ≤ (intRangeMax f hbdd : ℝ) :=
      fun _ ↦ Int.cast_le.mpr (le_intRangeMax hbdd _)
    exact ⟨by linarith [hlo 0, hhi m], by linarith [hhi 0, hlo m]⟩
  have hcard : Fintype.card ({t : Fin (i.1 + 1) // t ≠ t₀} → Fin m) = m ^ i.1 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique, Nat.add_sub_cancel]
  have hsum_le : |∑ r, ((∑ a, term (w + (q : ℤ) • v t₀) a r) - (∑ a, term w a r))| ≤
      (m : ℝ) ^ i.1 * (intRangeDiam f hbdd : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] using
        Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ htele r
  refine (mul_le_mul_of_nonneg_left hsum_le hpow).trans_eq ?_
  rw [pow_succ, show (m : ℝ)⁻¹ ^ i.1 * (m : ℝ)⁻¹ * ((m : ℝ) ^ i.1 * (intRangeDiam f hbdd : ℝ)) =
    ((m : ℝ)⁻¹ * (m : ℝ)) ^ i.1 * ((m : ℝ)⁻¹ * (intRangeDiam f hbdd : ℝ)) by rw [mul_pow]; ring,
    inv_mul_cancel₀ hm0, one_pow, one_mul]

private theorem approxPhi_conv {k d : ℕ} (q : ℕ) {F : Fin k → Finset (Fin d → ℤ)}
    {ℓ : Fin k → ℕ} {f : (Fin d → ℤ) → ℤ}
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ))
    {m : ℕ} (hm : 1 ≤ m) (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ))
    (j : Fin k) (w : Fin d → ℤ) :
    finsetIndConv (F j) (approxPhi q f m i v) w = (ℓ j : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finsetIndConv_apply]; simp only [approxPhi, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ n : Fin (i.1 + 1) → Fin m,
      ∑ y ∈ F j, (f (w - y - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ) =
      (ℓ j : ℝ) := fun n ↦ by
    have hr : ∑ y ∈ F j,
        (f ((w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) - y) : ℝ) =
        (ℓ j : ℝ) := by
      exact_mod_cast congrFun (hconv j) (w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t)
    rw [← hr]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_right_comm]
  rw [Finset.sum_congr rfl fun n _ ↦ hinner n, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hm0, one_pow, one_mul]

private theorem decomp_of_base_and_rec {k d : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (h0 : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) {ℓ : Fin k → ℕ} {f : (Fin d → ℤ) → ℤ}
    {φ : ∀ i : Fin k, (Fin (i.1 + 1) → (Fin d → ℤ)) → (Fin d → ℤ) → ℝ}
    (hbase : ∀ (hk : 0 < k) (w : Fin d → ℤ),
      (f w : ℝ) = (ℓ ⟨0, hk⟩ : ℝ) - ∑ v ∈ tupleFinset F ⟨0, hk⟩, φ ⟨0, hk⟩ v w)
    (hrec : ∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → (Fin d → ℤ)) (w : Fin d → ℤ),
      φ i v w = (ℓ ⟨i.1 + 1, hi⟩ : ℝ) -
        ∑ u ∈ puncturedTile (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w) :
    ∀ (n : ℕ) (hn : n < k),
      (fun w ↦ (f w : ℝ)) =
        (-1 : ℝ) ^ (n + 1) • (∑ v ∈ tupleFinset F ⟨n, hn⟩, φ ⟨n, hn⟩ v) +
          fun _ ↦ ∑ j : Fin (n + 1), (-1 : ℝ) ^ j.1 * (ℓ ⟨j.1, by omega⟩ : ℝ) *
            ∏ s : Fin j.1, ((F ⟨s.1, by omega⟩).card - 1 : ℝ) := by
  intro n; induction n with
  | zero =>
    intro hk; ext w
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, zero_add, pow_one,
      neg_one_mul]
    rw [show (∑ j : Fin (0 + 1), (-1 : ℝ) ^ j.1 * (ℓ ⟨j.1, by omega⟩ : ℝ) *
        ∏ s : Fin j.1, ((F ⟨s.1, by omega⟩).card - 1 : ℝ)) = (ℓ ⟨0, hk⟩ : ℝ) by
      rw [Fin.sum_univ_one]; simp]
    linarith [hbase hk w]
  | succ n ih =>
    intro hn; ext w
    have hw := congrFun (ih (Nat.lt_of_succ_lt hn)) w
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hw ⊢
    rw [Fin.sum_univ_castSucc]
    have hsum_rec : (∑ v ∈ tupleFinset F ⟨n, Nat.lt_of_succ_lt hn⟩,
        φ ⟨n, Nat.lt_of_succ_lt hn⟩ v w) =
        (∏ s : Fin (n + 1), ((F ⟨s.1, by omega⟩).card - 1 : ℝ)) * (ℓ ⟨n + 1, hn⟩ : ℝ) -
        ∑ v' ∈ tupleFinset F ⟨n + 1, hn⟩, φ ⟨n + 1, hn⟩ v' w := by
      rw [Finset.sum_congr rfl fun v _ ↦ hrec ⟨n, Nat.lt_of_succ_lt hn⟩ hn v w,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← sum_tupleFinset_succ F ⟨n, Nat.lt_of_succ_lt hn⟩ hn (fun v' ↦ φ ⟨n + 1, hn⟩ v' w),
        card_tupleFinset]
      congr 2; push_cast; refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [card_puncturedTile_of_zero_mem (h0 ⟨s.1, by omega⟩),
        Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0 ⟨s.1, by omega⟩⟩), Nat.cast_one]
    rw [hw, hsum_rec]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [show (-1 : ℝ) ^ (n + 1 + 1) = -((-1 : ℝ) ^ (n + 1)) by rw [pow_succ]; ring]; ring

private theorem level_ell_structure_core {k d : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (h0 : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) {ℓ : Fin k → ℕ}
    {f : (Fin d → ℤ) → ℤ} (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ))
    {q : ℕ} (hq : ∀ j : Fin k, primeProdLe (intRangeDiam f hbdd * (F j).card) ∣ q) :
    ∃ φ : ∀ i : Fin k, (Fin (i.1 + 1) → (Fin d → ℤ)) → (Fin d → ℤ) → ℝ,
      (∀ i v w, (intRangeMin f hbdd : ℝ) ≤ φ i v w ∧ φ i v w ≤ (intRangeMax f hbdd : ℝ)) ∧
      (∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → (Fin d → ℤ)),
        φ i v = fun w ↦ (ℓ ⟨i.1 + 1, hi⟩ : ℝ) -
          ∑ u ∈ puncturedTile (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w) ∧
      (∀ i : Fin k, (fun w ↦ (f w : ℝ)) =
        (-1 : ℝ) ^ (i.1 + 1) • (∑ v ∈ tupleFinset F i, φ i v) +
          fun _ ↦ ∑ j : Fin (i.1 + 1), (-1 : ℝ) ^ j.1 * (ℓ ⟨j.1, by omega⟩ : ℝ) *
            ∏ s : Fin j.1, ((F ⟨s.1, by omega⟩).card - 1 : ℝ)) ∧
      (∀ (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)),
        AddSubgroup.closure (Set.range fun t : Fin (i.1 + 1) ↦ (q : ℤ) • v t) ≤
          funcStabilizer (φ i v)) ∧
      (∀ (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)) (j : Fin k),
        finsetIndConv (F j) (φ i v) = (fun _ ↦ (ℓ j : ℝ)) ∧
          HasMean (φ i v) ((ℓ j : ℝ) / ((F j).card : ℝ))) := by
  let Idx := Σ i : Fin k, (Fin (i.1 + 1) → (Fin d → ℤ)) × (Fin d → ℤ)
  let K : Set (Idx → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.Icc (intRangeMin f hbdd : ℝ) (intRangeMax f hbdd : ℝ)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨x, hxK, ψ, hψ_mono, hψ_lim⟩ :=
    hK.isSeqCompact (x := fun N p ↦ approxPhi q f (N + 1) p.1 p.2.1 p.2.2)
      fun N p _ ↦ approxPhi_mem_Icc q hbdd (Nat.le_add_left 1 N) p.1 p.2.1 p.2.2
  let φ : ∀ i : Fin k, (Fin (i.1 + 1) → (Fin d → ℤ)) → (Fin d → ℤ) → ℝ :=
    fun i v w ↦ x ⟨i, v, w⟩
  have hlim : ∀ i v w,
      Tendsto (fun N ↦ approxPhi q f (ψ N + 1) i v w) atTop (nhds (φ i v w)) :=
    fun i v w ↦ (tendsto_pi_nhds.mp hψ_lim) ⟨i, v, w⟩
  have hrange : ∀ i v w,
      (intRangeMin f hbdd : ℝ) ≤ φ i v w ∧ φ i v w ≤ (intRangeMax f hbdd : ℝ) :=
    fun i v w ↦ hxK ⟨i, v, w⟩ (Set.mem_univ _)
  have hbase : ∀ (hk : 0 < k) (w : Fin d → ℤ),
      (f w : ℝ) = (ℓ ⟨0, hk⟩ : ℝ) - ∑ v ∈ tupleFinset F ⟨0, hk⟩, φ ⟨0, hk⟩ v w := fun hk w ↦
    tendsto_nhds_unique
      (tendsto_const_nhds.congr fun N ↦
        approxPhi_base hk h0 hbdd hconv hq (Nat.le_add_left 1 (ψ N)) w)
      (tendsto_const_nhds.sub (tendsto_finsetSum _ fun v _ ↦ hlim ⟨0, hk⟩ v w))
  have hrec : ∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → (Fin d → ℤ)) (w : Fin d → ℤ),
      φ i v w = (ℓ ⟨i.1 + 1, hi⟩ : ℝ) -
        ∑ u ∈ puncturedTile (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w :=
    fun i hi v w ↦ tendsto_nhds_unique
      ((hlim i v w).congr fun N ↦
        approxPhi_rec h0 hbdd hconv hq (Nat.le_add_left 1 (ψ N)) i hi v w)
      (tendsto_const_nhds.sub
        (tendsto_finsetSum _ fun u _ ↦ hlim ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w))
  refine ⟨φ, hrange, fun i hi v ↦ funext fun w ↦ hrec i hi v w,
    fun i ↦ decomp_of_base_and_rec h0 hbase hrec i.1 i.2, fun i v ↦ ?_, fun i v j ↦ ?_⟩
  · refine (AddSubgroup.closure_le _).mpr fun _ ⟨t₀, ht₀⟩ w ↦ ?_
    rw [← ht₀]
    have hψ_top : Tendsto (fun N : ℕ ↦ ((ψ N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hψ_mono.tendsto_atTop)
    have hbd0 : Tendsto (fun N : ℕ ↦ ((ψ N + 1 : ℕ) : ℝ)⁻¹ * (intRangeDiam f hbdd : ℝ))
        atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hψ_top).mul_const (intRangeDiam f hbdd : ℝ)
    exact sub_eq_zero.mp <| abs_nonpos_iff.mp <|
      le_of_tendsto_of_tendsto (((hlim i v (w + (q : ℤ) • v t₀)).sub (hlim i v w)).abs) hbd0
        (Eventually.of_forall fun N ↦
          approxPhi_telescope q hbdd (Nat.le_add_left 1 (ψ N)) i v t₀ w)
  · have hconv_φ : finsetIndConv (F j) (φ i v) = fun _ ↦ (ℓ j : ℝ) := funext fun w ↦
      tendsto_nhds_unique (tendsto_finsetSum _ fun y _ ↦ hlim i v (w - y))
        (tendsto_const_nhds.congr fun N ↦
          (approxPhi_conv q hconv (Nat.le_add_left 1 (ψ N)) i v j w).symm)
    have hbdd_φ : Bornology.IsBounded (Set.range (φ i v)) :=
      (Metric.isBounded_Icc (intRangeMin f hbdd : ℝ) (intRangeMax f hbdd : ℝ)).subset
        fun _ ⟨w, hw⟩ ↦ hw ▸ hrange i v w
    exact ⟨hconv_φ, hasMean_div_card_of_finsetIndConv_eq_const ⟨0, h0 j⟩ hbdd_φ hconv_φ⟩

/-- Higher-level periodic decomposition theorem: for tiles `F : Fin k → Finset (Fin d → ℤ)` with
`0 ∈ F j`, levels `ℓ : Fin k → ℕ`, and bounded `f : (Fin d → ℤ) → ℤ` with `1_{F j} * f = ℓ j`,
constructs `φ i v : (Fin d → ℤ) → [min f, max f]` satisfying punctured recursion, alternating-sum
decomposition with constant `∑_{j=0}^i (-1)^j ℓ_j ∏_{s < j} (|F_s| - 1)`, stabilizer inclusion
with `q = primeProdLe (intRangeDiam f hbdd * max_j |F j|)`, and tiling equations with means. -/
theorem level_ell_structure_theorem {k d : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (h0 : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) {ℓ : Fin k → ℕ}
    {f : (Fin d → ℤ) → ℤ} (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ)) :
    let q : ℕ := primeProdLe (intRangeDiam f hbdd * Finset.univ.sup fun j : Fin k ↦ (F j).card)
    ∃ φ : ∀ i : Fin k, (Fin (i.1 + 1) → (Fin d → ℤ)) → (Fin d → ℤ) → ℝ,
      (∀ i v w, (intRangeMin f hbdd : ℝ) ≤ φ i v w ∧ φ i v w ≤ (intRangeMax f hbdd : ℝ)) ∧
      (∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → (Fin d → ℤ)),
        φ i v = fun w ↦ (ℓ ⟨i.1 + 1, hi⟩ : ℝ) -
          ∑ u ∈ puncturedTile (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w) ∧
      (∀ i : Fin k, (fun w ↦ (f w : ℝ)) =
        (-1 : ℝ) ^ (i.1 + 1) • (∑ v ∈ tupleFinset F i, φ i v) +
          fun _ ↦ ∑ j : Fin (i.1 + 1), (-1 : ℝ) ^ j.1 * (ℓ ⟨j.1, by omega⟩ : ℝ) *
            ∏ s : Fin j.1, ((F ⟨s.1, by omega⟩).card - 1 : ℝ)) ∧
      (∀ (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)),
        AddSubgroup.closure (Set.range fun t : Fin (i.1 + 1) ↦ (q : ℤ) • v t) ≤
          funcStabilizer (φ i v)) ∧
      (∀ (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)) (j : Fin k),
        finsetIndConv (F j) (φ i v) = (fun _ ↦ (ℓ j : ℝ)) ∧
          HasMean (φ i v) ((ℓ j : ℝ) / ((F j).card : ℝ))) :=
  level_ell_structure_core h0 hbdd hconv fun j ↦
    primeProdLe_dvd_primeProdLe (Nat.mul_le_mul_left _
      (Finset.le_sup (f := fun s : Fin k ↦ (F s).card) (Finset.mem_univ j)))

/-- Corollary of `level_ell_structure_theorem` with the coarser period
`q' = primeProdLe ((sup ℓ) * intRangeDiam f hbdd * max_j |F j|)` whenever at least one level
`ℓ j` is positive. -/
theorem level_ell_structure_theorem_max_level {k d : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (h0 : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) {ℓ : Fin k → ℕ} (hℓ : ∃ j : Fin k, 1 ≤ ℓ j)
    {f : (Fin d → ℤ) → ℤ} (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ)) :
    let q' : ℕ := primeProdLe
      ((Finset.univ.sup ℓ) * intRangeDiam f hbdd * Finset.univ.sup fun j : Fin k ↦ (F j).card)
    ∃ φ : ∀ i : Fin k, (Fin (i.1 + 1) → (Fin d → ℤ)) → (Fin d → ℤ) → ℝ,
      (∀ i v w, (intRangeMin f hbdd : ℝ) ≤ φ i v w ∧ φ i v w ≤ (intRangeMax f hbdd : ℝ)) ∧
      (∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → (Fin d → ℤ)),
        φ i v = fun w ↦ (ℓ ⟨i.1 + 1, hi⟩ : ℝ) -
          ∑ u ∈ puncturedTile (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w) ∧
      (∀ i : Fin k, (fun w ↦ (f w : ℝ)) =
        (-1 : ℝ) ^ (i.1 + 1) • (∑ v ∈ tupleFinset F i, φ i v) +
          fun _ ↦ ∑ j : Fin (i.1 + 1), (-1 : ℝ) ^ j.1 * (ℓ ⟨j.1, by omega⟩ : ℝ) *
            ∏ s : Fin j.1, ((F ⟨s.1, by omega⟩).card - 1 : ℝ)) ∧
      (∀ (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)),
        AddSubgroup.closure (Set.range fun t : Fin (i.1 + 1) ↦ (q' : ℤ) • v t) ≤
          funcStabilizer (φ i v)) ∧
      (∀ (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)) (j : Fin k),
        finsetIndConv (F j) (φ i v) = (fun _ ↦ (ℓ j : ℝ)) ∧
          HasMean (φ i v) ((ℓ j : ℝ) / ((F j).card : ℝ))) := by
  obtain ⟨j₀, hj₀⟩ := hℓ
  have hsup : 1 ≤ Finset.univ.sup ℓ := hj₀.trans (Finset.le_sup (Finset.mem_univ j₀))
  refine level_ell_structure_core h0 hbdd hconv fun j ↦ primeProdLe_dvd_primeProdLe ?_
  simpa only [one_mul] using Nat.mul_le_mul (Nat.mul_le_mul_right (intRangeDiam f hbdd) hsup)
    (Finset.le_sup (f := fun s : Fin k ↦ (F s).card) (Finset.mem_univ j))

/-- Counterexample showing that for `d = 1`, `k = 2`, `F₁ = F₂ = {0, 1}`, `ℓ₁ = ℓ₂ = 2`, and
`f ≡ 1`, no family `φ` taking values in `[1, 1]` satisfies the unpunctured product-of-levels
constant term `-6`. -/
theorem not_literal_level_ell_structure_theorem_const :
    let F : Fin 2 → Finset (Fin 1 → ℤ) := fun _ ↦ {![0], ![1]}
    let ℓ : Fin 2 → ℕ := fun _ ↦ 2
    let f : (Fin 1 → ℤ) → ℤ := fun _ ↦ 1
    (∀ j : Fin 2, (0 : Fin 1 → ℤ) ∈ F j) ∧
    Bornology.IsBounded (Set.range f) ∧
    (∀ j : Fin 2, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ)) ∧
    ¬ ∃ φ : (Fin 2 → Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ,
      (∀ v w, (1 : ℝ) ≤ φ v w ∧ φ v w ≤ (1 : ℝ)) ∧
      (fun w ↦ (f w : ℝ)) =
        (-1 : ℝ) ^ (2 : ℕ) • (∑ v ∈ tupleFinset F ⟨1, by decide⟩, φ v) +
          fun _ ↦ ∑ j : Fin 2, (-1 : ℝ) ^ j.1 *
            (∏ t : Fin (j.1 + 1), (ℓ ⟨t.1, by omega⟩ : ℝ)) *
            (∏ s : Fin j.1, ((F ⟨s.1, by omega⟩).card : ℝ)) := by
  dsimp only
  have hzero : (0 : Fin 1 → ℤ) = ![0] := by ext i; fin_cases i; rfl
  have hF_card : (({![0], ![1]} : Finset (Fin 1 → ℤ))).card = 2 :=
    Finset.card_pair fun h ↦ by have := congrFun h 0; norm_num at this
  refine ⟨fun _ ↦ by simp [hzero], (Metric.isBounded_Icc (1 : ℤ) 1).subset fun _ ⟨_, h⟩ ↦
    h ▸ ⟨le_rfl, le_rfl⟩, fun _ ↦ by ext x; simp [finsetIndConv_apply, hF_card], ?_⟩
  rintro ⟨φ, hφ_range, hEq⟩
  have hEq0 := congrFun hEq 0
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Int.cast_one] at hEq0
  have hconst : (∑ j : Fin 2, (-1 : ℝ) ^ j.1 * (∏ t : Fin (j.1 + 1), ((2 : ℕ) : ℝ)) *
      (∏ s : Fin j.1, (({![0], ![1]} : Finset (Fin 1 → ℤ)).card : ℝ))) = -6 := by
    rw [Fin.sum_univ_two]; simp [hF_card]; norm_num
  have hcard_tup : (tupleFinset (fun _ : Fin 2 ↦ ({![0], ![1]} : Finset (Fin 1 → ℤ)))
      ⟨1, by decide⟩).card = 1 := by
    rw [card_tupleFinset]
    exact Finset.prod_eq_one fun _ _ ↦ by
      rw [card_puncturedTile_of_zero_mem (by simp [hzero]), hF_card]; rfl
  have hsum : (∑ v ∈ tupleFinset (fun _ : Fin 2 ↦ ({![0], ![1]} : Finset (Fin 1 → ℤ)))
      ⟨1, by decide⟩, φ v 0) = 1 := by
    rw [Finset.sum_congr rfl fun v _ ↦ le_antisymm (hφ_range v 0).2 (hφ_range v 0).1,
      Finset.sum_const, hcard_tup, one_smul]
  rw [hconst, hsum] at hEq0; norm_num at hEq0

end StructureCore

/-! ### 3. Periodic decomposition theorem (Theorem 3.1, `thm:structure_theorem`) -/

section Theorem3_1

/-- Level-`1` periodic decomposition theorem: specialization of `level_ell_structure_theorem` to
level `1`, where all tiles share cardinality `S = max_j |F j|`, the constant term is
`∑_{j=0}^i (-(S - 1))^j`, and each `φ i v` satisfies `1_{F j} * φ i v = 1` and has mean `S⁻¹`. -/
theorem periodic_decomposition_theorem {k d : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (h0 : ∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) {f : (Fin d → ℤ) → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = 1) :
    let S : ℕ := Finset.univ.sup fun j : Fin k ↦ (F j).card
    let q : ℕ := primeProdLe (intRangeDiam f hbdd * S)
    (∀ j : Fin k, (F j).card = S) ∧
    ∃ φ : ∀ i : Fin k, (Fin (i.1 + 1) → (Fin d → ℤ)) → (Fin d → ℤ) → ℝ,
      (∀ i v w, (intRangeMin f hbdd : ℝ) ≤ φ i v w ∧ φ i v w ≤ (intRangeMax f hbdd : ℝ)) ∧
      (∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → (Fin d → ℤ)),
        φ i v = fun w ↦ (1 : ℝ) -
          ∑ u ∈ puncturedTile (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w) ∧
      (∀ i : Fin k, (fun w ↦ (f w : ℝ)) =
        (-1 : ℝ) ^ (i.1 + 1) • (∑ v ∈ tupleFinset F i, φ i v) +
          fun _ ↦ ∑ j : Fin (i.1 + 1), (-((S : ℝ) - 1)) ^ j.1) ∧
      (∀ (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)),
        AddSubgroup.closure (Set.range fun t : Fin (i.1 + 1) ↦ (q : ℤ) • v t) ≤
          funcStabilizer (φ i v)) ∧
      (∀ (i : Fin k) (v : Fin (i.1 + 1) → (Fin d → ℤ)) (j : Fin k),
        finsetIndConv (F j) (φ i v) = 1 ∧ HasMean (φ i v) (S : ℝ)⁻¹) := by
  intro S q
  have hconv_real : ∀ j : Fin k, finsetIndConv (F j) (fun w ↦ (f w : ℝ)) = 1 := fun j ↦ by
    ext w; have h := congrFun (hconv j) w; rw [finsetIndConv_apply, Pi.one_apply] at h ⊢
    exact_mod_cast h
  have hS : ∀ j : Fin k, (F j).card = S := fun j ↦ le_antisymm
    (Finset.le_sup (f := fun s : Fin k ↦ (F s).card) (Finset.mem_univ j))
    (Finset.sup_le fun j' _ ↦ (card_eq_of_finsetIndConv_eq_one
      (isBounded_range_cast_real hbdd) (hconv_real j') (hconv_real j)).le)
  obtain ⟨φ, hrange, hrec, hdec, hstab, hmean⟩ :=
    level_ell_structure_theorem h0 hbdd (ℓ := fun _ ↦ 1) hconv
  refine ⟨hS, φ, hrange, fun i hi v ↦ by simpa using hrec i hi v, fun i ↦ ?_, hstab,
    fun i v j ↦ ⟨by ext w; simpa using congrFun (hmean i v j).1 w,
      by simpa [hS j, one_div] using (hmean i v j).2⟩⟩
  rw [hdec i]; congr 1; ext _; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.cast_one, mul_one, hS, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow, neg_one_mul]

end Theorem3_1

/-! ### 4. Theorems 1.1 and 1.2 for independent tuples of tiles -/

section IndependentTileTheorems

/-- For `1 ≤ k`, an independent `k`-tuple `F : Fin k → Finset (Fin d → ℤ)`, and a joint co-tile
`A : Set (Fin d → ℤ)`, the indicator function `1_A` is a finite sum of `[0, 1]`-valued
`k`-periodic functions plus an integer constant. -/
theorem periodic_decomposition {k d : ℕ} (hk : 1 ≤ k) {F : Fin k → Finset (Fin d → ℤ)}
    (hF : IsIndependentTileTuple F) {A : Set (Fin d → ℤ)}
    (hA : IsJointCoTile (fun j : Fin k ↦ (F j : Set (Fin d → ℤ))) A) :
    ∃ (r : ℕ) (ψ : Fin r → (Fin d → ℤ) → ℝ) (c : ℤ),
      (∀ j x, 0 ≤ ψ j x ∧ ψ j x ≤ 1) ∧ (∀ j, IsKPeriodicFunc k (ψ j)) ∧
      ∀ x : Fin d → ℤ,
        Set.indicator A (1 : (Fin d → ℤ) → ℝ) x = (∑ j : Fin r, ψ j x) + (c : ℝ) := by
  let f : (Fin d → ℤ) → ℤ := Set.indicator A (1 : (Fin d → ℤ) → ℤ)
  have hbdd := isBounded_range_indicator_int A
  have hconv : ∀ j : Fin k, finsetIndConv (F j) f = 1 := fun j ↦
    (isCoTile_coe_iff_finsetIndConv_int_eq_one (F j) A).mp (hA j)
  obtain ⟨_, φ, hrange, _, hdec, hstab, _⟩ := periodic_decomposition_theorem hF.1 hbdd hconv
  let S : ℕ := Finset.univ.sup fun j : Fin k ↦ (F j).card
  let q : ℕ := primeProdLe (intRangeDiam f hbdd * S)
  have hmin0 : (0 : ℝ) ≤ (intRangeMin f hbdd : ℝ) := by
    exact_mod_cast le_intRangeMin_of_forall_le (a := 0) hbdd fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
  have hmax1 : (intRangeMax f hbdd : ℝ) ≤ 1 := by
    exact_mod_cast intRangeMax_le_of_forall_le (b := 1) hbdd fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
  let i₀ : Fin k := ⟨k - 1, by omega⟩
  have hi₀ : i₀.1 + 1 = k := by simp [i₀]; omega
  let r : ℕ := (tupleFinset F i₀).card
  let e : Fin r ≃ {v // v ∈ tupleFinset F i₀} := (tupleFinset F i₀).equivFin.symm
  have hφ_01 : ∀ (j : Fin r) (x : Fin d → ℤ), 0 ≤ φ i₀ (e j).1 x ∧ φ i₀ (e j).1 x ≤ 1 :=
    fun j x ↦ ⟨hmin0.trans (hrange i₀ (e j).1 x).1, (hrange i₀ (e j).1 x).2.trans hmax1⟩
  have hφ_per : ∀ j : Fin r, IsKPeriodicFunc k (φ i₀ (e j).1) := fun j ↦ by
    refine isKPeriodicFunc_iff_exists_subgroup.mpr
      ⟨AddSubgroup.closure (Set.range fun t : Fin (i₀.1 + 1) ↦ (q : ℤ) • (e j).1 t), ?_,
        hstab i₀ (e j).1⟩
    have hv_ind : LinearIndependent ℤ (e j).1 :=
      (hF.2 (fun t ↦ (e j).1 (t.cast hi₀.symm)) fun t ↦ by
        simpa using mem_tupleFinset_iff.mp (e j).2 (t.cast hi₀.symm)).comp
        (fun t : Fin (i₀.1 + 1) ↦ t.cast hi₀)
        (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    rw [rank_closure_smul_eq_of_linearIndependent (primeProdLe_ne_zero _) hv_ind, hi₀]
  let C_int : ℤ := ∑ j : Fin (i₀.1 + 1), (-((S : ℤ) - 1)) ^ j.1
  have hdecomp : ∀ x : Fin d → ℤ, Set.indicator A (1 : (Fin d → ℤ) → ℝ) x =
      (-1 : ℝ) ^ k * (∑ j : Fin r, φ i₀ (e j).1 x) + (C_int : ℝ) := fun x ↦ by
    have h := congrFun (hdec i₀) x
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h
    have hind : (f x : ℝ) = Set.indicator A (1 : (Fin d → ℤ) → ℝ) x := by
      by_cases hx : x ∈ A <;> simp [f, hx]
    have hsum : ∑ v ∈ tupleFinset F i₀, φ i₀ v x = ∑ j : Fin r, φ i₀ (e j).1 x := by
      rw [← Finset.sum_attach (tupleFinset F i₀) (fun v ↦ φ i₀ v x)]
      exact (Fintype.sum_equiv e (fun j ↦ φ i₀ (e j).1 x)
        (fun v ↦ φ i₀ v.1 x) fun _ ↦ rfl).symm
    rw [← hind, h, hsum, show (C_int : ℝ) = ∑ j : Fin (i₀.1 + 1), (-((S : ℝ) - 1)) ^ j.1 by
      simp [C_int]]
    exact congrArg (fun a ↦ a * (∑ j : Fin r, φ i₀ (e j).1 x) + _) (congrArg ((-1 : ℝ) ^ ·) hi₀)
  rcases Nat.even_or_odd k with heven | hodd
  · exact ⟨r, fun j ↦ φ i₀ (e j).1, C_int, hφ_01, hφ_per,
      fun x ↦ by rw [hdecomp x, heven.neg_one_pow, one_mul]⟩
  · refine ⟨r, fun j x ↦ 1 - φ i₀ (e j).1 x, C_int - (r : ℤ),
      fun j x ↦ ⟨by linarith [(hφ_01 j x).2], by linarith [(hφ_01 j x).1]⟩,
      fun j ↦ ?_, fun x ↦ ?_⟩
    · have hstab_eq : funcStabilizer (fun x ↦ 1 - φ i₀ (e j).1 x) =
          funcStabilizer (φ i₀ (e j).1) := by
        ext v; simp only [mem_funcStabilizer_iff]
        exact forall_congr' fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [isKPeriodicFunc_iff, hstab_eq]; exact hφ_per j
    · rw [hdecomp x, hodd.neg_one_pow, neg_one_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; ring

private theorem exists_finiteIndex_stabilizer_of_independent {d : ℕ}
    {F : Fin d → Finset (Fin d → ℤ)} (hF : IsIndependentTileTuple F) (B : ℕ) :
    ∃ L : AddSubgroup (Fin d → ℤ), L.FiniteIndex ∧
      ∀ {ℓ : Fin d → ℕ} {f : (Fin d → ℤ) → ℤ} (hbdd : Bornology.IsBounded (Set.range f)),
        intRangeDiam f hbdd ≤ B →
        (∀ j : Fin d, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ)) →
        L ≤ funcStabilizer f := by
  cases d with
  | zero => exact ⟨⊤, inferInstance, fun _ _ _ _ _ _ ↦ congrArg _ (Subsingleton.elim _ _)⟩
  | succ m =>
    let d := m + 1; let i₀ : Fin d := ⟨m, Nat.lt_succ_self m⟩
    let qB : ℕ := primeProdLe (B * Finset.univ.sup fun j : Fin d ↦ (F j).card)
    let L : AddSubgroup (Fin d → ℤ) :=
      ⨅ v ∈ tupleFinset F i₀, AddSubgroup.closure (Set.range fun t : Fin d ↦ (qB : ℤ) • v t)
    refine ⟨L, AddSubgroup.finiteIndex_iInf' (s := tupleFinset F i₀)
        (fun v ↦ AddSubgroup.closure (Set.range fun t : Fin d ↦ (qB : ℤ) • v t)) fun v hv ↦ by
          rw [finiteIndex_iff_rank_eq]
          exact rank_closure_smul_eq_of_linearIndependent (primeProdLe_ne_zero _)
            (hF.2 v fun t ↦ mem_tupleFinset_iff.mp hv t),
      fun {ℓ} {f} hbdd hB hconv ↦ ?_⟩
    obtain ⟨φ, _, _, hdec, hstab, _⟩ := level_ell_structure_theorem hF.1 hbdd hconv
    have hdvd : primeProdLe (intRangeDiam f hbdd * Finset.univ.sup fun j : Fin d ↦ (F j).card) ∣
        qB := primeProdLe_dvd_primeProdLe (Nat.mul_le_mul_right _ hB)
    intro u hu x; refine Int.cast_injective (α := ℝ) ?_
    have hx₁ := congrFun (hdec i₀) (x + u); have hx₂ := congrFun (hdec i₀) x
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hx₁ hx₂
    rw [hx₁, hx₂]; congr 2; refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact (hstab i₀ v (closure_smul_le_of_dvd hdvd v
      (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hu v) hv))) x

/-- Every bounded integer-valued joint level-`ℓ` co-tile for an independent `d`-tuple of tiles in
`ℤ^d` is `d`-periodic and has finite-index stabilizer. -/
theorem level_ell_d_independent_periodic {d : ℕ} {F : Fin d → Finset (Fin d → ℤ)}
    (hF : IsIndependentTileTuple F) {ℓ : Fin d → ℕ} {f : (Fin d → ℤ) → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin d, finsetIndConv (F j) f = fun _ ↦ (ℓ j : ℤ)) :
    IsKPeriodicFunc d f ∧ (funcStabilizer f).FiniteIndex := by
  obtain ⟨L, hL_fi, hL_le⟩ :=
    exists_finiteIndex_stabilizer_of_independent hF (intRangeDiam f hbdd)
  have : L.FiniteIndex := hL_fi
  have hfi : (funcStabilizer f).FiniteIndex :=
    AddSubgroup.finiteIndex_of_le (hL_le hbdd le_rfl hconv)
  exact ⟨(finiteIndex_iff_le_rank (funcStabilizer f)).mp hfi, hfi⟩

/-- Every bounded integer-valued joint co-tile for an independent `d`-tuple of tiles in `ℤ^d` is
`d`-periodic with finite-index stabilizer. -/
theorem d_independent_tiles_int_periodic {d : ℕ} {F : Fin d → Finset (Fin d → ℤ)}
    (hF : IsIndependentTileTuple F) {f : (Fin d → ℤ) → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin d, finsetIndConv (F j) f = 1) :
    IsKPeriodicFunc d f ∧ (funcStabilizer f).FiniteIndex :=
  level_ell_d_independent_periodic hF hbdd (ℓ := fun _ ↦ 1) hconv

/-- Every joint co-tile `A ⊆ ℤ^d` for an independent `d`-tuple of tiles in `ℤ^d` is
`d`-periodic. -/
theorem d_independent_tiles_periodic {d : ℕ} {F : Fin d → Finset (Fin d → ℤ)}
    (hF : IsIndependentTileTuple F) {A : Set (Fin d → ℤ)}
    (hA : IsJointCoTile (fun j : Fin d ↦ (F j : Set (Fin d → ℤ))) A) :
    IsKPeriodicSet d A :=
  isKPeriodicSet_iff_isKPeriodicFunc_indicator.mpr
    (d_independent_tiles_int_periodic hF (isBounded_range_indicator_int A) fun j ↦
      (isCoTile_coe_iff_finsetIndConv_int_eq_one (F j) A).mp (hA j)).1

/-- An independent `d`-tuple of tiles in `ℤ^d` admits only finitely many joint co-tiles. -/
theorem d_independent_tiles_finite_coTiles {d : ℕ} {F : Fin d → Finset (Fin d → ℤ)}
    (hF : IsIndependentTileTuple F) :
    {A : Set (Fin d → ℤ) | IsJointCoTile (fun j : Fin d ↦ (F j : Set (Fin d → ℤ))) A}.Finite := by
  obtain ⟨L, hL_fi, hL_le⟩ := exists_finiteIndex_stabilizer_of_independent hF 1
  have : Finite ((Fin d → ℤ) ⧸ L) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hL_fi
  let π : (Fin d → ℤ) →+ (Fin d → ℤ) ⧸ L := QuotientAddGroup.mk' L
  refine (Set.finite_range fun S : Set ((Fin d → ℤ) ⧸ L) ↦ π ⁻¹' S).subset fun A hA ↦ ⟨π '' A, ?_⟩
  have hper : A + (L : Set (Fin d → ℤ)) = A :=
    add_coe_eq_self_iff_le_funcStabilizer_indicator.mpr <|
      hL_le (isBounded_range_indicator_int A) (intRangeDiam_indicator_le A) (ℓ := fun _ ↦ 1)
        fun j ↦ (isCoTile_coe_iff_finsetIndConv_int_eq_one (F j) A).mp (hA j)
  ext x; simp only [Set.mem_preimage, Set.mem_image]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hsub : x - a ∈ L := (QuotientAddGroup.eq_zero_iff (x - a)).mp
    (show π (x - a) = 0 by rw [map_sub, hax, sub_self])
  simpa using (add_coe_eq_self_iff.mp hper a (x - a) hsub).mpr ha

/-- For any independent `d`-tuple of tiles in `ℤ^d`, (1) every bounded integer-valued joint
co-tile is `d`-periodic with finite-index stabilizer, (2) every joint co-tile `A ⊆ ℤ^d` is
`d`-periodic, and (3) the set of joint co-tiles is finite. -/
theorem d_independent_tiles {d : ℕ} {F : Fin d → Finset (Fin d → ℤ)}
    (hF : IsIndependentTileTuple F) :
    (∀ f : (Fin d → ℤ) → ℤ, Bornology.IsBounded (Set.range f) →
      (∀ j : Fin d, finsetIndConv (F j) f = 1) →
      IsKPeriodicFunc d f ∧ (funcStabilizer f).FiniteIndex) ∧
    (∀ A : Set (Fin d → ℤ), IsJointCoTile (fun j : Fin d ↦ (F j : Set (Fin d → ℤ))) A →
      IsKPeriodicSet d A) ∧
    {A : Set (Fin d → ℤ) | IsJointCoTile (fun j : Fin d ↦ (F j : Set (Fin d → ℤ))) A}.Finite :=
  ⟨fun _ hbdd hconv ↦ d_independent_tiles_int_periodic hF hbdd hconv,
   fun _ hA ↦ d_independent_tiles_periodic hF hA, d_independent_tiles_finite_coTiles hF⟩

end IndependentTileTheorems

end Papers.arxiv_2301_11255
