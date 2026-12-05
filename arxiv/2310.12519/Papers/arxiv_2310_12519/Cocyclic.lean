/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/
public import Papers.arxiv_2310_12519.InvFactorCRT
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.LinearAlgebra.Matrix.Range
/-!
# Co-cyclic Sublattices, Counting Formulas, and Asymptotics
Formalizes Section 5 of Shikui Shang's preprint (`arXiv:2310.12519`) and connects the summatory
asymptotics of `Asymptotics.lean` directly to `ZLattice.Sublattice.IsCocyclic`:
1. **Co-cyclic invariant factors and unimodular equivalence**: defines `ZLattice.cocyclicInvFactor`
   and `ZLattice.cocyclicPartitionTuple`, characterizes co-cyclic sublattices by `(1, …, 1, m)` and
   by `D_{n-1}(M) = 1`, proves unimodular equivalence of co-cyclic sublattices of equal index, and
   constructs the bijection with `ZLattice.InvFactorClass`.
2. **Prime-power co-cyclic sublattice counting**: proves by block-HNF induction on `n ≥ 1` that
   `f(1, …, 1, p^r)` equals `1` at `r = 0` and `p^{(n-1)(r-1)} [n]_p =
   p^{(n-1)(r-1)} (p^n - 1) / (p - 1)` for `r ≥ 1`, over both `ℕ` and `ℚ`.
3. **Squarefree and general co-cyclic counting formulas**: deduces the squarefree product formula,
   proves that every sublattice of squarefree index is co-cyclic (`f(1, …, 1, m) = f_n(m)` and
   `g_n(m) = 1`), and proves `f(1, …, 1, m) = (m / r(m))^{n-1} σ_1(r(m)^{n-1})`.
4. **Prime-power co-cyclic dominance and Nguyen–Shparlinski asymptotic**: links `f_n(p^r)` and
   `f(1, …, 1, p^r)` to their generating polynomials in `p`, proves `f(1, …, 1, p^r) / f_n(p^r) → 1`
   as `p → ∞` through primes, and proves `N_n(V) = (ϑ_n / n) V^n + O(V^{n - 1 + ε})` on `Λ`.
## Main declarations
* `ZLattice.cocyclicInvFactor`, `ZLattice.cocyclicPartitionTuple`,
  `Matrix.minorGcdAt_eq_one_iff_invariantFactor_eq_cocyclic`,
  `Matrix.HNFSet.forall_invariantFactor_eq_cocyclic_iff`, `Matrix.hnfInvFactorSetCocyclicEquiv`,
  `ZLattice.Sublattice.isCocyclic_iff_invariantFactor_eq`,
  `ZLattice.Sublattice.isCocyclic_iff_minorGcdAt_eq_one`,
  `ZLattice.Sublattice.isCocyclic_and_index_eq_iff`,
  `ZLattice.Sublattice.unimodularEquiv_of_isCocyclic`,
  `ZLattice.cocyclicSublatticeEquivInvFactorClass`,
  `ZLattice.card_isCocyclic_eq_invFactorClassCount`.
* `ZLattice.intInvFactorClassCount_cocyclicInvFactor_prime_pow`,
  `ZLattice.intInvFactorClassCount_cocyclicInvFactor_prime_pow_rat`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_prime_pow`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_prime_pow_rat`,
  `ZLattice.card_isCocyclic_index_prime_pow`, `ZLattice.card_isCocyclic_index_prime_pow_rat`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_prime_pow_eq_eval_poly`.
* `ZLattice.intInvFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith`,
  `ZLattice.card_isCocyclic_index_eq`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_of_squarefree`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_of_squarefree_rat`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_distinctPrimes_squarefree`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_distinctPrimes_squarefree_rat`,
  `ZLattice.Sublattice.isCocyclic_of_squarefree_index`,
  `ZLattice.Sublattice.unimodularEquiv_of_squarefree_index`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_eq_sublatticeCount`,
  `ZLattice.unimodularClassCount_eq_one_of_squarefree`,
  `ZLattice.intInvFactorClassCount_cocyclicInvFactor_eq_div_radical_mul_sigma`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_eq_div_radical_mul_sigma`,
  `ZLattice.card_isCocyclic_eq_div_radical_mul_sigma`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_distinctPrimes_eq_sigma`.
* `ZLattice.invFactorClassCount_cocyclic_dim_two`,
  `ZLattice.sublatticeCount_prime_pow_eq_eval_polyQBinom`,
  `ZLattice.tendsto_invFactorClassCount_cocyclic_div_sublatticeCount`,
  `ZLattice.tendsto_card_isCocyclic_div_sublatticeCount`,
  `ZLattice.cocyclicSublatticeCountLe`, `ZLattice.card_isCocyclic_index_le_eq_sum`,
  `ZLattice.isBigO_card_isCocyclic_index_le_sub`, `ZLattice.isBigO_cocyclicSublatticeCountLe_sub`.
## Source correspondence
Corresponds to `main.tex`:
* Eq. `(1.4)` (lines 100–102): `ZLattice.cocyclicSublatticeCountLe`,
  `ZLattice.card_isCocyclic_index_le_eq_sum`, `ZLattice.isBigO_card_isCocyclic_index_le_sub`,
  `ZLattice.isBigO_cocyclicSublatticeCountLe_sub`.
* Theorem `\label{thm:5.1}` (lines 421–429): `ZLattice.cocyclicInvFactor`,
  `ZLattice.Sublattice.isCocyclic_iff_invariantFactor_eq`,
  `ZLattice.Sublattice.isCocyclic_and_index_eq_iff`,
  `ZLattice.Sublattice.unimodularEquiv_of_isCocyclic`,
  `ZLattice.cocyclicSublatticeEquivInvFactorClass`.
* Theorem `\label{thm:5.2}` & minor-GCD criterion (lines 433–477):
  `Matrix.HNFSet.forall_invariantFactor_eq_cocyclic_iff`,
  `ZLattice.Sublattice.isCocyclic_iff_minorGcdAt_eq_one`,
  `ZLattice.intInvFactorClassCount_cocyclicInvFactor_prime_pow`,
  `ZLattice.intInvFactorClassCount_cocyclicInvFactor_prime_pow_rat`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_prime_pow`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_prime_pow_rat`,
  `ZLattice.card_isCocyclic_index_prime_pow`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_prime_pow_eq_eval_poly`.
* Corollary `\label{cor:5.1}` & Remark (lines 481–492):
  `ZLattice.invFactorClassCount_cocyclicInvFactor_of_squarefree`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_of_squarefree_rat`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_distinctPrimes_squarefree`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_distinctPrimes_squarefree_rat`,
  `ZLattice.Sublattice.isCocyclic_of_squarefree_index`,
  `ZLattice.Sublattice.unimodularEquiv_of_squarefree_index`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_eq_sublatticeCount`,
  `ZLattice.unimodularClassCount_eq_one_of_squarefree`.
* Corollary `\label{cor:5.2}` (lines 495–503):
  `ZLattice.invFactorClassCount_cocyclicInvFactor_eq_div_radical_mul_sigma`,
  `ZLattice.card_isCocyclic_eq_div_radical_mul_sigma`,
  `ZLattice.invFactorClassCount_cocyclicInvFactor_distinctPrimes_eq_sigma`.
* Prime-power dominance (lines 507–523): `ZLattice.invFactorClassCount_cocyclic_dim_two`,
  `ZLattice.sublatticeCount_prime_pow_eq_eval_polyQBinom`,
  `ZLattice.tendsto_invFactorClassCount_cocyclic_div_sublatticeCount`,
  `ZLattice.tendsto_card_isCocyclic_div_sublatticeCount`.
-/
@[expose] public section
namespace Papers.arxiv_2310_12519
open Filter Finset Topology
open scoped _root_.Matrix Polynomial
namespace ZLattice
open _root_.ZLattice
section CocyclicTuples
/-- The co-cyclic invariant-factor tuple `(1, …, 1, m)` of length `n`, equal to `m` at `i.1 + 1 = n`
and `1` at all preceding coordinates. -/
def cocyclicInvFactor (n m : ℕ) : Fin n → ℕ := fun i ↦ if i.1 + 1 = n then m else 1
/-- Definitional equation unfolding `ZLattice.cocyclicInvFactor`. -/
theorem cocyclicInvFactor_def (n m : ℕ) :
    cocyclicInvFactor n m = fun i ↦ if i.1 + 1 = n then m else 1 := rfl
theorem cocyclicInvFactor_apply (n m : ℕ) (i : Fin n) :
    cocyclicInvFactor n m i = if i.1 + 1 = n then m else 1 := rfl
@[simp] theorem cocyclicInvFactor_last (n m : ℕ) :
    cocyclicInvFactor (n + 1) m (Fin.last n) = m := by simp [cocyclicInvFactor_def]
@[simp] theorem cocyclicInvFactor_castSucc (n m : ℕ) (i : Fin n) :
    cocyclicInvFactor (n + 1) m i.castSucc = 1 := by
  rw [cocyclicInvFactor_apply, Fin.val_castSucc, ite_eq_right_iff]; omega
theorem cocyclicInvFactor_of_lt {n m : ℕ} {i : Fin n} (hi : i.1 + 1 < n) :
    cocyclicInvFactor n m i = 1 := by rw [cocyclicInvFactor_apply, ite_eq_right_iff]; omega
@[simp] theorem cocyclicInvFactor_one (n : ℕ) : cocyclicInvFactor n 1 = 1 := by
  ext i; simp [cocyclicInvFactor_def]
/-- For `1 ≤ n`, the product of the entries of `cocyclicInvFactor n m` equals `m`. -/
@[simp] theorem prod_cocyclicInvFactor {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∏ i : Fin n, cocyclicInvFactor n m i = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Fin.prod_univ_castSucc]; simp
/-- When `0 < m`, every entry of `cocyclicInvFactor n m` is strictly positive. -/
theorem cocyclicInvFactor_pos {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    0 < cocyclicInvFactor n m i := by
  rw [cocyclicInvFactor_apply]; split_ifs; exacts [hm, Nat.one_pos]
/-- Entries of `cocyclicInvFactor n m` form a divisibility chain for every `m : ℕ`. -/
theorem cocyclicInvFactor_dvd {n : ℕ} (m : ℕ) {i j : Fin n} (hij : i ≤ j) :
    cocyclicInvFactor n m i ∣ cocyclicInvFactor n m j := by
  rw [cocyclicInvFactor_apply, cocyclicInvFactor_apply]
  by_cases hi : i.1 + 1 = n
  · have hj : j.1 + 1 = n := by have hle : i.1 ≤ j.1 := hij; omega
    simp [hi, hj]
  · simp [hi]
/-- The co-cyclic partition tuple `(0, …, 0, r)` of `r` into `n ≥ 1` nonnegative parts. -/
def cocyclicPartitionTuple (n r : ℕ) (hn : 1 ≤ n) : PartitionTuple n r :=
  ⟨fun i ↦ if i.1 + 1 = n then r else 0, by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · dsimp only
      by_cases hi : i.1 + 1 = n
      · have hj : j.1 + 1 = n := by have hle : i.1 ≤ j.1 := hij; omega
        simp [hi, hj]
      · simp [hi]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ by
        rw [Fin.val_castSucc, ite_eq_right_iff]; omega]
      simp⟩
/-- Definitional equation unfolding `ZLattice.cocyclicPartitionTuple`. -/
theorem cocyclicPartitionTuple_def (n r : ℕ) (hn : 1 ≤ n) :
    (cocyclicPartitionTuple n r hn : Fin n → ℕ) = fun i ↦ if i.1 + 1 = n then r else 0 := rfl
@[simp] theorem cocyclicPartitionTuple_apply (n r : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    cocyclicPartitionTuple n r hn i = if i.1 + 1 = n then r else 0 := rfl
/-- Raising `p` to `cocyclicPartitionTuple n r hn` gives `cocyclicInvFactor n (p ^ r)`. -/
theorem pow_cocyclicPartitionTuple (p n r : ℕ) (hn : 1 ≤ n) :
    (fun i : Fin n ↦ p ^ cocyclicPartitionTuple n r hn i) = cocyclicInvFactor n (p ^ r) := by
  ext i; rw [cocyclicPartitionTuple_apply, cocyclicInvFactor_apply]; split_ifs <;> simp
@[simp] theorem intPrimePowerClassCount_cocyclicPartitionTuple (p n r : ℕ) (hn : 1 ≤ n) :
    intPrimePowerClassCount p (cocyclicPartitionTuple n r hn) =
      intInvFactorClassCount (cocyclicInvFactor n (p ^ r)) := by
  rw [intPrimePowerClassCount_def, pow_cocyclicPartitionTuple]
@[simp] theorem primePowerClassCount_cocyclicPartitionTuple {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (p r : ℕ) (hn : 1 ≤ Module.finrank ℝ E) :
    primePowerClassCount Λ p (cocyclicPartitionTuple (Module.finrank ℝ E) r hn) =
      invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) (p ^ r)) := by
  rw [primePowerClassCount_def, pow_cocyclicPartitionTuple]
/-- Extracting the `p`-adic partition tuple from `cocyclicInvFactor n m` for `m ≠ 0` yields
`cocyclicPartitionTuple n (m.factorization p) hn`. -/
theorem invFactorPartitionTuple_cocyclicInvFactor {n m : ℕ} (hn : 1 ≤ n) (hm : m ≠ 0) (p : ℕ) :
    invFactorPartitionTuple (cocyclicInvFactor n m)
      (cocyclicInvFactor_pos (Nat.pos_of_ne_zero hm)) (fun _ _ hij ↦ cocyclicInvFactor_dvd m hij)
      (prod_cocyclicInvFactor hn m) p =
      cocyclicPartitionTuple n (m.factorization p) hn := by
  ext i
  change (cocyclicInvFactor n m i).factorization p =
    cocyclicPartitionTuple n (m.factorization p) hn i
  rw [cocyclicInvFactor_apply, cocyclicPartitionTuple_apply]; split_ifs <;> simp
end CocyclicTuples
end ZLattice
namespace Matrix
open _root_.Matrix
section MinorGcdCocyclic
/-- For a nonsingular `(n + 1) × (n + 1)` integer matrix `M`, `M.minorGcdAt n = 1` iff the
invariant factors of `M` form `cocyclicInvFactor (n + 1) M.det.natAbs`. -/
theorem minorGcdAt_eq_one_iff_invariantFactor_eq_cocyclic {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hM : M.det ≠ 0) :
    (Matrix.minorGcdAt M) n = 1 ↔
      ∀ i : Fin (n + 1),
        (Matrix.invariantFactor M) i = ZLattice.cocyclicInvFactor (n + 1) M.det.natAbs i := by
  have hprod_n := Matrix.prod_invariantFactor_eq_minorGcdAt hM (Nat.le_succ n)
  have hprod_all := Matrix.prod_invariantFactor_eq_natAbs_det hM
  rw [Fin.prod_univ_castSucc] at hprod_all; simp_rw [Fin.val_castSucc, Fin.val_last] at hprod_all
  constructor
  · intro h1
    have hall_one : ∀ j : Fin n, (Matrix.invariantFactor M) j = 1 := fun j ↦ by
      have hdvd : (Matrix.invariantFactor M) j ∣ (Matrix.minorGcdAt M) n :=
        hprod_n ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      rw [h1] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
    have hlast : (Matrix.invariantFactor M) n = M.det.natAbs := by
      rwa [hprod_n, h1, one_mul] at hprod_all
    intro i; refine Fin.lastCases (by simpa [Fin.val_last] using hlast) (fun j ↦ ?_) i
    simpa [Fin.val_castSucc] using hall_one j
  · intro hall; rw [← hprod_n]
    exact Finset.prod_eq_one fun j _ ↦ by simpa [Fin.val_castSucc] using hall j.castSucc
/-- For `H : Matrix.HNFSet (n + 1) m`, the invariant factors of `H` equal
`cocyclicInvFactor (n + 1) m` if and only if `H.1.minorGcdAt n = 1`. -/
theorem HNFSet.forall_invariantFactor_eq_cocyclic_iff {n m : ℕ} (H : HNFSet (n + 1) m) :
    (∀ i : Fin (n + 1), (Matrix.invariantFactor H.1) i = ZLattice.cocyclicInvFactor (n + 1) m i) ↔
      (Matrix.minorGcdAt H.1) n = 1 := by
  have hdet : H.1.det.natAbs = m := by rw [H.det_eq, Int.natAbs_natCast]
  rw [minorGcdAt_eq_one_iff_invariantFactor_eq_cocyclic (Matrix.IsRowHNF.det_ne_zero H.isRowHNF),
    hdet]
/-- Equivalence between `Matrix.HNFInvFactorSet (n + 1) (cocyclicInvFactor (n + 1) m)` and
`{H : Matrix.HNFSet (n + 1) m // H.1.minorGcdAt n = 1}`. -/
def hnfInvFactorSetCocyclicEquiv (n m : ℕ) :
    HNFInvFactorSet (n + 1) (ZLattice.cocyclicInvFactor (n + 1) m) ≃
      {H : HNFSet (n + 1) m // (Matrix.minorGcdAt H.1) n = 1} :=
  let hprod := ZLattice.prod_cocyclicInvFactor (Nat.succ_pos n) m
  { toFun := fun H ↦
      ⟨HNFSet.congr (n + 1) hprod H.1,
        (HNFSet.forall_invariantFactor_eq_cocyclic_iff (HNFSet.congr (n + 1) hprod H.1)).mp H.2⟩
    invFun := fun H ↦
      ⟨HNFSet.congr (n + 1) hprod.symm H.1,
        (HNFSet.forall_invariantFactor_eq_cocyclic_iff H.1).mpr H.2⟩
    left_inv := fun _ ↦ HNFInvFactorSet.ext (HNFSet.ext rfl)
    right_inv := fun _ ↦ Subtype.ext (HNFSet.ext rfl) }
end MinorGcdCocyclic
end Matrix
namespace ZLattice
open _root_.ZLattice
section CyclicPiZMod
private lemma eq_one_of_isAddCyclic_pi_zmod {n : ℕ} {d : Fin n → ℕ}
    (hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j)
    (hcyc : IsAddCyclic (∀ i : Fin n, ZMod (d i))) {i : Fin n} (hi : i.1 + 1 < n) :
    d i = 1 := by
  by_contra hne
  let j : Fin n := ⟨n - 1, by omega⟩
  have hij_le : i ≤ j := Fin.mk_le_mk.mpr (by omega)
  have hij_ne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
  let p := (d i).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have : Fact p.Prime := ⟨hp⟩
  have hp_i : p ∣ d i := Nat.minFac_dvd (d i)
  have hp_j : p ∣ d j := dvd_trans hp_i (hd_dvd hij_le)
  let π : (∀ k : Fin n, ZMod (d k)) →+ ZMod p × ZMod p :=
    { toFun := fun f ↦ (ZMod.castHom hp_i (ZMod p) (f i), ZMod.castHom hp_j (ZMod p) (f j))
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' := fun f g ↦ Prod.ext (map_add _ (f i) (g i)) (map_add _ (f j) (g j)) }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨a, b⟩
    let f : ∀ k : Fin n, ZMod (d k) := fun k ↦
      if k = i then (a.val : ZMod (d k)) else if k = j then (b.val : ZMod (d k)) else 0
    have hfi : f i = (a.val : ZMod (d i)) := by dsimp [f]; rw [ite_eq_left rfl]
    have hfj : f j = (b.val : ZMod (d j)) := by
      dsimp [f]; rw [ite_eq_right hij_ne.symm, ite_eq_left rfl]
    refine ⟨f, Prod.ext ?_ ?_⟩
    · change ZMod.castHom hp_i (ZMod p) (f i) = a
      rw [hfi, map_natCast, ZMod.natCast_zmod_val]
    · change ZMod.castHom hp_j (ZMod p) (f j) = b
      rw [hfj, map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨g₀, hg₀⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp hcyc
  let g : ZMod p × ZMod p := π g₀
  let ψ : ZMod p → ZMod p × ZMod p :=
    ZMod.lift p ⟨zmultiplesHom (ZMod p × ZMod p) g, by rw [zmultiplesHom_apply]; ext <;> simp⟩
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    obtain ⟨f, rfl⟩ := hπ_surj x
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show f ∈ AddSubgroup.zmultiples g₀ by rw [hg₀]; trivial)
    have hmap : z • g = π f := by change z • π g₀ = π f; rw [← map_zsmul, hz]
    exact ⟨(z : ZMod p), by simpa [ψ] using hmap⟩
  have hcard := Fintype.card_le_of_surjective ψ hψ_surj
  simp only [Fintype.card_prod, ZMod.card] at hcard
  have hp2 := hp.two_le; nlinarith
private noncomputable def piZModCocyclicAddEquiv {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (∀ i : Fin n, ZMod (cocyclicInvFactor n m i)) ≃+ ZMod m :=
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hlast : cocyclicInvFactor n m ilast = m := by simp [cocyclicInvFactor_apply, ilast]; omega
  let eLast : ZMod (cocyclicInvFactor n m ilast) ≃+ ZMod m :=
    (ZMod.ringEquivCongr hlast).toAddEquiv
  { toFun := fun f ↦ eLast (f ilast)
    invFun := fun x i ↦ if hi : i = ilast then hi ▸ eLast.symm x else 0
    left_inv := fun f ↦ funext fun i ↦ by
      by_cases hi : i = ilast
      · subst hi; simp only [↓reduceDIte]; exact eLast.symm_apply_apply (f ilast)
      · simp only [hi, ↓reduceDIte]
        have hlt : i.1 + 1 < n := by have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h); omega
        have : Subsingleton (ZMod (cocyclicInvFactor n m i)) :=
          ZMod.subsingleton_iff.mpr (cocyclicInvFactor_of_lt hlt)
        exact Subsingleton.elim _ _
    right_inv := fun x ↦ by simp only [↓reduceDIte]; exact eLast.apply_symm_apply x
    map_add' := fun _ _ ↦ map_add eLast _ _ }
private theorem isAddCyclic_pi_zmod_iff_eq_cocyclicInvFactor {n : ℕ} {d : Fin n → ℕ}
    (hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) :
    IsAddCyclic (∀ i : Fin n, ZMod (d i)) ↔ d = cocyclicInvFactor n (∏ i, d i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ ↦ isAddCyclic_iff_exists_zmultiples_eq_top.mpr
      ⟨0, eq_top_iff.mpr fun f _ ↦ by rw [Subsingleton.elim f 0]; exact zero_mem _⟩⟩
  · constructor
    · intro hcyc
      have hall_one : ∀ i : Fin n, i.1 + 1 < n → d i = 1 :=
        fun i hi ↦ eq_one_of_isAddCyclic_pi_zmod hd_dvd hcyc hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hprod : (∏ i : Fin (k + 1), d i) = d (Fin.last k) := by
        rw [Fin.prod_univ_castSucc, Finset.prod_eq_one fun j _ ↦
          hall_one j.castSucc (by rw [Fin.val_castSucc]; omega), one_mul]
      ext i; refine Fin.lastCases (by simp [hprod]) (fun j ↦ ?_) i
      simp [hall_one j.castSucc (by rw [Fin.val_castSucc]; omega)]
    · intro hd_eq
      have e₁ : (∀ i : Fin n, ZMod (d i)) ≃+
          (∀ i : Fin n, ZMod (cocyclicInvFactor n (∏ i, d i) i)) :=
        AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (congrFun hd_eq i)).toAddEquiv
      exact (e₁.trans (piZModCocyclicAddEquiv hn (∏ i, d i))).isAddCyclic.mpr inferInstance
end CyclicPiZMod
section TheoremFiveOne
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
section ImplicitLattice
variable {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
/-- A sublattice `S` of `Λ` is co-cyclic if and only if its invariant-factor tuple equals
`cocyclicInvFactor (Module.finrank ℝ E) S.index`. -/
theorem Sublattice.isCocyclic_iff_invariantFactor_eq (S : Sublattice Λ) :
    S.IsCocyclic ↔ S.invariantFactor = cocyclicInvFactor (Module.finrank ℝ E) S.index := by
  obtain ⟨e⟩ := S.quotientAddEquiv_pi_zmod
  rw [Sublattice.isCocyclic_def, e.isAddCyclic,
    isAddCyclic_pi_zmod_iff_eq_cocyclicInvFactor (fun _ _ hij ↦ S.invariantFactor_dvd hij),
    S.prod_invariantFactor_eq_index]
/-- In any `ℤ`-basis `b : Module.Basis (Fin n) ℤ Λ`, a sublattice `S` with generating matrix `M`
is co-cyclic if and only if `M.minorGcdAt (n - 1) = 1`. -/
theorem Sublattice.isCocyclic_iff_minorGcdAt_eq_one {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    {S : Sublattice Λ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : (Matrix.rowLattice M) = (S.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin
      n → ℤ))) :
    S.IsCocyclic ↔ (Matrix.minorGcdAt M) (n - 1) = 1 := by
  have hdim : n = Module.finrank ℝ E := by
    rw [← ZLattice.rank ℝ Λ, show Module.finrank ℤ Λ = n by
      simpa [Fintype.card_fin] using Module.finrank_eq_card_basis b]
  have hfin : Finite ((Fin n → ℤ) ⧸ (Matrix.rowLattice M).toAddSubgroup) :=
    hM ▸ Finite.of_equiv (Λ ⧸ S.toSubmodule.comap Λ.subtype)
      (Submodule.Quotient.equiv _ _ b.equivFun rfl).toEquiv
  have hdet : M.det ≠ 0 := Matrix.det_ne_zero_of_finiteIndex_rowLattice
    (@AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfin)
  have hdet_idx : M.det.natAbs = S.index := by
    rw [← Matrix.index_rowLattice_eq_natAbs_det hdet, hM, AddSubgroup.index_eq_card,
      S.index_eq_card]
    exact Nat.card_congr
      (Submodule.Quotient.equiv (S.toSubmodule.comap Λ.subtype) _ b.equivFun rfl).symm.toEquiv
  rcases n with _ | k
  · rw [S.isCocyclic_iff_invariantFactor_eq, Matrix.minorGcdAt_zero]
    exact ⟨fun _ ↦ rfl, fun _ ↦ funext fun i ↦ (hdim.symm ▸ i).elim0⟩
  · rw [Nat.add_sub_cancel, Matrix.minorGcdAt_eq_one_iff_invariantFactor_eq_cocyclic hdet,
      hdet_idx, S.isCocyclic_iff_invariantFactor_eq]
    refine ⟨fun heq i ↦ ?_, fun hall ↦ funext fun j ↦ ?_⟩
    · have hi := congrFun heq (Fin.cast hdim i)
      rw [← Sublattice.invariantFactor_eq_of_rowLattice_eq b hdim hM i] at hi
      simpa [cocyclicInvFactor_apply, hdim] using hi
    · let i : Fin (k + 1) := Fin.cast hdim.symm j
      have hi := hall i
      rw [Sublattice.invariantFactor_eq_of_rowLattice_eq b hdim hM i,
        show Fin.cast hdim i = j by simp [i]] at hi
      simpa [i, cocyclicInvFactor_apply, ← hdim] using hi
/-- In positive ambient dimension `1 ≤ Module.finrank ℝ E`, a sublattice `S` is co-cyclic of index
`m` if and only if `S.invariantFactor = cocyclicInvFactor (Module.finrank ℝ E) m`. -/
theorem Sublattice.isCocyclic_and_index_eq_iff (hn : 1 ≤ Module.finrank ℝ E) (S : Sublattice Λ)
    (m : ℕ) : S.IsCocyclic ∧ S.index = m ↔
      S.invariantFactor = cocyclicInvFactor (Module.finrank ℝ E) m := by
  rw [S.isCocyclic_iff_invariantFactor_eq]
  refine ⟨fun ⟨hinv, hidx⟩ ↦ hidx ▸ hinv, fun hinv ↦ ?_⟩
  have hidx : S.index = m := by
    rw [← S.prod_invariantFactor_eq_index, hinv, prod_cocyclicInvFactor hn m]
  exact ⟨hidx ▸ hinv, hidx⟩
/-- All co-cyclic sublattices in `Λ` with the same index are unimodular equivalent. -/
theorem Sublattice.unimodularEquiv_of_isCocyclic {S₁ S₂ : Sublattice Λ}
    (h₁ : S₁.IsCocyclic) (h₂ : S₂.IsCocyclic) (hidx : S₁.index = S₂.index) :
    S₁.UnimodularEquiv S₂ := by
  rw [Sublattice.unimodularEquiv_iff_invariantFactor_eq,
    S₁.isCocyclic_iff_invariantFactor_eq.mp h₁, S₂.isCocyclic_iff_invariantFactor_eq.mp h₂, hidx]
end ImplicitLattice
/-- Bijection between co-cyclic sublattices of `Λ` of index `m` and
`InvFactorClass Λ (cocyclicInvFactor (Module.finrank ℝ E) m)` when `1 ≤ Module.finrank ℝ E`. -/
def cocyclicSublatticeEquivInvFactorClass (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hn : 1 ≤ Module.finrank ℝ E) (m : ℕ) :
    {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} ≃
      InvFactorClass Λ (cocyclicInvFactor (Module.finrank ℝ E) m) where
  toFun S := ⟨S.1, (S.1.isCocyclic_and_index_eq_iff hn m).mp S.2⟩
  invFun S := ⟨S.1, (S.1.isCocyclic_and_index_eq_iff hn m).mpr S.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := InvFactorClass.ext rfl
/-- When `1 ≤ Module.finrank ℝ E`, the number of co-cyclic sublattices of `Λ` of index `m` equals
`invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m)`. -/
theorem card_isCocyclic_eq_invFactorClassCount (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hn : 1 ≤ Module.finrank ℝ E) (m : ℕ) :
    Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} =
      invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) := by
  rw [invFactorClassCount_def, Nat.card_congr (cocyclicSublatticeEquivInvFactorClass Λ hn m),
    Nat.card_eq_fintype_card]
end TheoremFiveOne
/-! ## Prime-Power Co-cyclic Sublattice Counting -/
section TheoremFiveTwo
private def ReducedRow {k m : ℕ} (H' : Matrix.HNFSet k m) : Type :=
  {v : Fin k → ℤ // ∀ j : Fin k, 0 ≤ v j ∧ v j < H'.1 j j}
private def reducedRowEquivPiFin {k m : ℕ} (H' : Matrix.HNFSet k m) :
    ReducedRow H' ≃ ∀ j : Fin k, Fin (H'.1 j j).toNat where
  toFun v j := ⟨(v.1 j).toNat, by have hv := v.2 j; have hpos :=
    (Matrix.IsRowHNF.diag_pos H'.isRowHNF) j; omega⟩
  invFun f := ⟨fun j ↦ (f j : ℤ), fun j ↦ by
    have hlt : ((f j : ℕ) : ℤ) < ((H'.1 j j).toNat : ℤ) := Nat.cast_lt.mpr (f j).isLt
    rw [Int.toNat_of_nonneg ((Matrix.IsRowHNF.diag_pos H'.isRowHNF) j).le] at hlt
    exact ⟨Nat.cast_nonneg _, hlt⟩⟩
  left_inv v := Subtype.ext <| funext fun j ↦ Int.toNat_of_nonneg (v.2 j).1
  right_inv f := funext fun j ↦ Fin.ext (by simp)
private noncomputable instance instFintypeReducedRow {k m : ℕ} (H' : Matrix.HNFSet k m) :
    Fintype (ReducedRow H') := Fintype.ofEquiv _ (reducedRowEquivPiFin H').symm
private lemma card_reducedRow {k m : ℕ} (H' : Matrix.HNFSet k m) :
    Fintype.card (ReducedRow H') = m := by
  rw [Fintype.card_congr (reducedRowEquivPiFin H'), Fintype.card_pi]; simp only [Fintype.card_fin]
  apply Int.ofNat.inj
  calc ((∏ j : Fin k, (H'.1 j j).toNat : ℕ) : ℤ)
      = ∏ j : Fin k, ((H'.1 j j).toNat : ℤ) := by push_cast; rfl
    _ = ∏ j : Fin k, H'.1 j j :=
        Finset.prod_congr rfl fun j _ ↦ Int.toNat_of_nonneg
          ((Matrix.IsRowHNF.diag_pos H'.isRowHNF) j).le
    _ = (m : ℤ) := (Matrix.IsRowHNF.det_eq_prod_diag H'.isRowHNF).symm.trans H'.det_eq
private def blockRowHNF (d₀ : ℤ) {k : ℕ} (v : Fin k → ℤ) (H' : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases d₀ v j) (fun i' ↦ Fin.cases 0 (H' i') j) i
private lemma isUpperTriangular_blockRowHNF (d₀ : ℤ) {k : ℕ} (v : Fin k → ℤ)
    {H' : Matrix (Fin k) (Fin k) ℤ} (htri : H'.IsUpperTriangular) :
    (blockRowHNF d₀ v H').IsUpperTriangular := fun i j hij ↦ by
  have hji : j < i := OrderDual.toDual_lt_toDual.mp hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · exact absurd hji (Fin.not_lt_zero j)
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rfl
    · exact htri (OrderDual.toDual_lt_toDual.mpr (Fin.succ_lt_succ_iff.mp hji))
private lemma isRowHNF_blockRowHNF {d₀ : ℤ} (hd₀ : 0 < d₀) {k : ℕ} {v : Fin k → ℤ}
    {H' : Matrix (Fin k) (Fin k) ℤ} (hH' : (Matrix.IsRowHNF H'))
    (hv : ∀ j : Fin k, 0 ≤ v j ∧ v j < H' j j) :
    (Matrix.IsRowHNF (blockRowHNF d₀ v H')) := by
  rw [Matrix.isRowHNF_iff]
  refine ⟨isUpperTriangular_blockRowHNF d₀ v (Matrix.IsRowHNF.isUpperTriangular hH'), ?_, ?_, ?_⟩
  · intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩; exacts [hd₀,
    (Matrix.IsRowHNF.diag_pos hH') i']
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hij (lt_irrefl 0)
    · exact (hv j').1
    · exact absurd hij (Fin.not_lt_zero _)
    · exact (Matrix.IsRowHNF.nonneg_of_lt hH') (Fin.succ_lt_succ_iff.mp hij)
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hij (lt_irrefl 0)
    · exact (hv j').2
    · exact absurd hij (Fin.not_lt_zero _)
    · exact (Matrix.IsRowHNF.lt_diag_of_lt hH') (Fin.succ_lt_succ_iff.mp hij)
private lemma det_blockRowHNF {d₀ : ℤ} {k : ℕ} (v : Fin k → ℤ) {H' : Matrix (Fin k) (Fin k) ℤ}
    (htri : H'.IsUpperTriangular) :
    (blockRowHNF d₀ v H').det = d₀ * H'.det := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_blockRowHNF d₀ v htri),
    Fin.prod_univ_succ, Matrix.det_of_isUpperTriangular htri]; rfl
private lemma sigma_hnf_reducedRow_heq {k p r : ℕ} {a b : Fin (r + 1)} (hab : a = b)
    {H₁ : Matrix.HNFSet k (p ^ (r - a.1))} {v₁ : ReducedRow H₁}
    {H₂ : Matrix.HNFSet k (p ^ (r - b.1))} {v₂ : ReducedRow H₂}
    (hH : H₁.1 = H₂.1) (hv : v₁.1 = v₂.1) :
    HEq (Sigma.mk (β := fun H' : Matrix.HNFSet k (p ^ (r - a.1)) ↦ ReducedRow H') H₁ v₁)
      (Sigma.mk (β := fun H' : Matrix.HNFSet k (p ^ (r - b.1)) ↦ ReducedRow H') H₂ v₂) := by
  subst hab; obtain rfl : H₁ = H₂ := Matrix.HNFSet.ext hH
  exact heq_of_eq (congrArg (Sigma.mk H₁) (Subtype.ext hv))
private noncomputable def hnfSetPrimePowBlockEquiv {k p : ℕ} (hp : p.Prime) (r : ℕ) :
    Matrix.HNFSet (k + 1) (p ^ r) ≃
      Σ r₁ : Fin (r + 1), Σ H' : Matrix.HNFSet k (p ^ (r - r₁.1)), ReducedRow H' where
  toFun H :=
    let r₁_nat : ℕ := (H.1 0 0).natAbs.factorization p
    have hr₁_spec : r₁_nat ≤ r ∧ H.1 0 0 = (p ^ r₁_nat : ℤ) := by
      obtain ⟨t, ht_le, ht_eq⟩ := H.exists_diag_eq_prime_pow hp 0
      have hfac : r₁_nat = t := by
        dsimp [r₁_nat]
        rw [show (H.1 0 0).natAbs = p ^ t by simpa using congrArg Int.natAbs ht_eq,
          hp.factorization_pow, Finsupp.single_eq_same]
      exact ⟨hfac ▸ ht_le, hfac ▸ ht_eq⟩
    let r₁ : Fin (r + 1) := ⟨r₁_nat, Nat.lt_succ_of_le hr₁_spec.1⟩
    let M' : Matrix (Fin k) (Fin k) ℤ := H.1.submatrix Fin.succ Fin.succ
    have hM'_hnf : (Matrix.IsRowHNF M') := (Matrix.isRowHNF_iff M').mpr
      ⟨fun i j hij ↦ (Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (OrderDual.toDual_lt_toDual.mpr
          (Fin.succ_lt_succ_iff.mpr (OrderDual.toDual_lt_toDual.mp hij))),
        fun i ↦ (Matrix.IsRowHNF.diag_pos H.isRowHNF) i.succ,
        fun i j hij ↦ (Matrix.IsRowHNF.nonneg_of_lt H.isRowHNF) (Fin.succ_lt_succ_iff.mpr hij),
        fun i j hij ↦ (Matrix.IsRowHNF.lt_diag_of_lt H.isRowHNF) (Fin.succ_lt_succ_iff.mpr hij)⟩
    have hM'_det : M'.det = ((p ^ (r - r₁.1) : ℕ) : ℤ) := by
      have htot : H.1.det = H.1 0 0 * M'.det := by
        rw [(Matrix.IsRowHNF.det_eq_prod_diag H.isRowHNF), Fin.prod_univ_succ,
          (Matrix.IsRowHNF.det_eq_prod_diag hM'_hnf)]; rfl
      have hpow : ((p ^ r : ℕ) : ℤ) = (p ^ r₁.1 : ℤ) * ((p ^ (r - r₁.1) : ℕ) : ℤ) := by
        push_cast; rw [← pow_add, Nat.add_sub_cancel' hr₁_spec.1]
      rw [H.det_eq, hr₁_spec.2, hpow] at htot
      exact mul_left_cancel₀ (pow_ne_zero r₁.1 (Nat.cast_ne_zero.mpr hp.ne_zero)) htot.symm
    ⟨r₁, ⟨M', hM'_hnf, hM'_det⟩, ⟨fun j ↦ H.1 0 j.succ, fun j ↦
      ⟨(Matrix.IsRowHNF.nonneg_of_lt H.isRowHNF) (Fin.succ_pos j),
        (Matrix.IsRowHNF.lt_diag_of_lt H.isRowHNF) (Fin.succ_pos j)⟩⟩⟩
  invFun s :=
    ⟨blockRowHNF (p ^ s.1.1 : ℤ) s.2.2.1 s.2.1.1,
      isRowHNF_blockRowHNF (pow_pos (Nat.cast_pos.mpr hp.pos) _) s.2.1.isRowHNF s.2.2.2, by
      rw [det_blockRowHNF _ (Matrix.IsRowHNF.isUpperTriangular s.2.1.isRowHNF), s.2.1.det_eq]
      push_cast; rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ s.1.isLt)]⟩
  left_inv H := Matrix.HNFSet.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨t, _, ht_eq⟩ := H.exists_diag_eq_prime_pow hp 0
    have hfac : (H.1 0 0).natAbs.factorization p = t := by
      rw [show (H.1 0 0).natAbs = p ^ t by simpa using congrArg Int.natAbs ht_eq,
        hp.factorization_pow, Finsupp.single_eq_same]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · change (p ^ ((H.1 0 0).natAbs.factorization p) : ℤ) = H.1 0 0; rw [hfac, ← ht_eq]
    · rfl
    · exact ((Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) (OrderDual.toDual_lt_toDual.mpr
      (Fin.succ_pos i'))).symm
    · rfl
  right_inv s := by
    rcases s with ⟨r₁, H', v⟩
    have hr₁_eq : ((p ^ r₁.1 : ℤ).natAbs.factorization p) = r₁.1 := by
      rw [show (p ^ r₁.1 : ℤ).natAbs = p ^ r₁.1 by norm_cast,
        hp.factorization_pow, Finsupp.single_eq_same]
    have hfst : (⟨(blockRowHNF (p ^ r₁.1 : ℤ) v.1 H'.1 0 0).natAbs.factorization p,
        Nat.lt_succ_of_le (hr₁_eq.symm ▸ Nat.le_of_lt_succ r₁.isLt)⟩ : Fin (r + 1)) = r₁ :=
      Fin.ext hr₁_eq
    exact Sigma.ext hfst (sigma_hnf_reducedRow_heq hfst rfl rfl)
private lemma det_submatrix_blockRowHNF_cons (d₀ : ℤ) {d : ℕ} (v : Fin (d + 1) → ℤ)
    (H' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (f' g' : Fin d → Fin (d + 1)) :
    ((blockRowHNF d₀ v H').submatrix (Fin.cases 0 (Fin.succ ∘ f'))
      (Fin.cases 0 (Fin.succ ∘ g'))).det = d₀ * (H'.submatrix f' g').det := by
  let A := (blockRowHNF d₀ v H').submatrix (Fin.cases 0 (Fin.succ ∘ f'))
    (Fin.cases 0 (Fin.succ ∘ g'))
  change A.det = _; rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (-1 : ℤ) ^ ((0 : Fin (d + 1)) : ℕ) * A 0 0 *
      (A.submatrix (Fin.succAbove 0) Fin.succ).det = d₀ * (H'.submatrix f' g').det := by
    have hA00 : A 0 0 = d₀ := rfl
    have hsub : A.submatrix (Fin.succAbove 0) Fin.succ = H'.submatrix f' g' := by ext i j; rfl
    rw [Fin.val_zero, pow_zero, one_mul, hA00, hsub]
  have hrest : ∑ i : Fin d, (-1 : ℤ) ^ (i.succ : ℕ) * A i.succ 0 *
      (A.submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by have hAi0 : A i.succ 0 = 0 := rfl; rw [hAi0, mul_zero, zero_mul]
  rw [h0, hrest, add_zero]
private lemma natAbs_det_submatrix_perm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (σ₁ σ₂ : Equiv.Perm (Fin m)) :
    (B.submatrix σ₁ σ₂).det.natAbs = B.det.natAbs := by
  have h1 : B.submatrix σ₁ σ₂ = (B.submatrix id σ₂).submatrix σ₁ id := rfl
  rw [h1, Matrix.det_permute, ← Matrix.det_transpose (B.submatrix id σ₂),
    Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose,
    Int.natAbs_mul, Int.natAbs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with hσ₁ | hσ₁ <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with hσ₂ | hσ₂ <;> simp [hσ₁, hσ₂]
private lemma minorGcdAt_blockRowHNF (d₀ : ℤ) {d : ℕ} (v : Fin (d + 1) → ℤ)
    (H' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) :
    (Matrix.minorGcdAt (blockRowHNF d₀ v H')) (d + 1) =
      Nat.gcd (d₀.natAbs * (Matrix.minorGcdAt H') d)
        ((Matrix.minorGcdAt ((blockRowHNF d₀ v H').submatrix id Fin.succ)) (d + 1)) := by
  classical
  set M := blockRowHNF d₀ v H'; set H'' := M.submatrix id Fin.succ
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ ?_) ?_
  · have hmul : (Finset.univ.gcd fun p : (Fin d ↪ Fin (d + 1)) × (Fin d ↪ Fin (d + 1)) ↦
        d₀.natAbs * (H'.submatrix p.1 p.2).det.natAbs) = d₀.natAbs * (Matrix.minorGcdAt H') d := by
      rw [Finset.gcd_mul_left, normalize_eq, Matrix.minorGcdAt_def]
    rw [← hmul]; refine Finset.dvd_gcd fun p _ ↦ ?_
    have hdet := det_submatrix_blockRowHNF_cons d₀ v H' p.1 p.2
    have hdvd := Int.natCast_dvd.mp
      ((Matrix.minorGcdAt_dvd_det_submatrix M) (Fin.cases 0 (Fin.succ ∘ p.1))
        (Fin.cases 0 (Fin.succ ∘ p.2)))
    rwa [hdet, Int.natAbs_mul] at hdvd
  · rw [Matrix.dvd_minorGcdAt_iff]
    exact fun f g ↦ Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix M) f (Fin.succ ∘ g))
  · rw [Matrix.dvd_minorGcdAt_iff]; intro f g
    by_cases hg0 : ∃ j₀ : Fin (d + 1), g j₀ = 0
    · obtain ⟨j₀, hj₀⟩ := hg0
      by_cases hf0 : ∃ i₀ : Fin (d + 1), f i₀ = 0
      · obtain ⟨i₀, hi₀⟩ := hf0
        let σ_r : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i₀
        let σ_c : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 j₀
        let f₁ : Fin (d + 1) → Fin (d + 2) := f ∘ σ_r
        let g₁ : Fin (d + 1) → Fin (d + 2) := g ∘ σ_c
        have hf₁0 : f₁ 0 = 0 := by simp [f₁, σ_r, hi₀]
        have hg₁0 : g₁ 0 = 0 := by simp [g₁, σ_c, hj₀]
        have hf₁_ne : ∀ i : Fin d, f₁ i.succ ≠ 0 :=
          fun i h ↦ Fin.succ_ne_zero i ((f.injective.comp σ_r.injective) (h.trans hf₁0.symm))
        have hg₁_ne : ∀ j : Fin d, g₁ j.succ ≠ 0 :=
          fun j h ↦ Fin.succ_ne_zero j ((g.injective.comp σ_c.injective) (h.trans hg₁0.symm))
        let f' : Fin d → Fin (d + 1) := fun i ↦ (f₁ i.succ).pred (hf₁_ne i)
        let g' : Fin d → Fin (d + 1) := fun j ↦ (g₁ j.succ).pred (hg₁_ne j)
        have hf₁_eq : f₁ = Fin.cases 0 (Fin.succ ∘ f') := funext fun i ↦ by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩; exacts [hf₁0, by simp [f']]
        have hg₁_eq : g₁ = Fin.cases 0 (Fin.succ ∘ g') := funext fun j ↦ by
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩; exacts [hg₁0, by simp [g']]
        have hperm := natAbs_det_submatrix_perm (M.submatrix f g) σ_r σ_c
        have hsub_eq : (M.submatrix f g).submatrix σ_r σ_c = M.submatrix f₁ g₁ := rfl
        rw [← hperm, hsub_eq, hf₁_eq, hg₁_eq, det_submatrix_blockRowHNF_cons, Int.natAbs_mul]
        exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.mul_dvd_mul_left d₀.natAbs
          (Int.natCast_dvd.mp ((Matrix.minorGcdAt_dvd_det_submatrix H') _ _)))
      · push Not at hf0
        have hcol0 : ∀ i : Fin (d + 1), (M.submatrix f g) i j₀ = 0 := fun i ↦ by
          obtain ⟨r, hr⟩ := Fin.eq_succ_of_ne_zero (hf0 i)
          simp [Matrix.submatrix_apply, hj₀, hr, M, blockRowHNF]
        rw [Matrix.det_eq_zero_of_column_eq_zero j₀ hcol0]; simp
    · push Not at hg0
      let g' : Fin (d + 1) ↪ Fin (d + 1) :=
        ⟨fun j ↦ (g j).pred (hg0 j), fun j₁ j₂ h ↦ g.injective (by simpa using congrArg Fin.succ h)⟩
      have hsub : M.submatrix f g = H''.submatrix f g' := by
        ext i j; simp only [H'', Matrix.submatrix_apply, id_eq]
        exact congrArg (M (f i)) (Fin.succ_pred (g j) (hg0 j)).symm
      rw [hsub]; refine dvd_trans (Nat.gcd_dvd_right _ _) ?_
      rw [Matrix.minorGcdAt_def]; exact Finset.gcd_dvd (Finset.mem_univ (f, g'))
private lemma rowLattice_submatrix_succ_eq_sup (d₀ : ℤ) {k : ℕ} (v : Fin k → ℤ)
    (H' : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.rowLattice ((blockRowHNF d₀ v H').submatrix id Fin.succ)) =
      (Matrix.rowLattice H') ⊔ Submodule.span ℤ {v} := by
  rw [Matrix.rowLattice_eq_span_rows, Matrix.rowLattice_eq_span_rows, sup_comm,
    ← Submodule.span_union]
  congr 1; ext w; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · subst hi; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact Or.inl (funext fun j ↦ by simp [blockRowHNF])
    · exact Or.inr ⟨i', funext fun j ↦ by simp [blockRowHNF]⟩
  · rintro (rfl | ⟨i', rfl⟩)
    · exact ⟨0, funext fun j ↦ by simp [blockRowHNF]⟩
    · exact ⟨i'.succ, funext fun j ↦ by simp [blockRowHNF]⟩
private lemma minorGcdAt_submatrix_succ_eq_one_iff (d₀ : ℤ) {k : ℕ} (v : Fin k → ℤ)
    {H' : Matrix (Fin k) (Fin k) ℤ} (hH' : H'.det ≠ 0) :
    (Matrix.minorGcdAt ((blockRowHNF d₀ v H').submatrix id Fin.succ)) k = 1 ↔
      (Matrix.rowLattice H') ⊔ Submodule.span ℤ {v} = ⊤ := by
  set H'' := (blockRowHNF d₀ v H').submatrix id Fin.succ
  rw [← rowLattice_submatrix_succ_eq_sup d₀ v H']
  constructor
  · intro hgcd
    have hle : (Matrix.rowLattice H') ≤ (Matrix.rowLattice H'') := by
      rw [rowLattice_submatrix_succ_eq_sup]; exact le_sup_left
    let _ : (Matrix.rowLattice H').toAddSubgroup.FiniteIndex :=
      Matrix.finiteIndex_rowLattice_of_det_ne_zero hH'
    have hfin_H' : Finite ((Fin k → ℤ) ⧸ (Matrix.rowLattice H')) :=
      AddSubgroup.finite_quotient_of_finiteIndex (H := (Matrix.rowLattice H').toAddSubgroup)
    have hfin_H'' : Finite ((Fin k → ℤ) ⧸ (Matrix.rowLattice H'')) :=
      Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
    let _ : (Matrix.rowLattice H'').toAddSubgroup.FiniteIndex :=
      @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfin_H''
    obtain ⟨K, hK_hnf, hK_row⟩ := Matrix.exists_isRowHNF_rowLattice_eq (Matrix.rowLattice H'')
    obtain ⟨G, hG⟩ := Matrix.exists_mul_eq_of_range_le (L := Kᵀ) (L' := H''ᵀ) fun j ↦ by
      rw [← Matrix.rowLattice_def, hK_row, Matrix.rowLattice_def]
      exact H''ᵀ.col_mem_range_mulVecLin j
    have hGK : Gᵀ * K * (1 : Matrix (Fin k) (Fin k) ℤ) = H'' := by
      rw [Matrix.mul_one, ← Matrix.transpose_transpose (Gᵀ * K), Matrix.transpose_mul,
        Matrix.transpose_transpose, hG, Matrix.transpose_transpose]
    have hdvd_minor : (Matrix.minorGcdAt K) k ∣ (Matrix.minorGcdAt H'') k := by
      rw [Matrix.dvd_minorGcdAt_iff]; intro f g; rw [← hGK]
      exact Int.natCast_dvd.mp
        (Matrix.dvd_det_submatrix_mul_mul (fun f' g' ↦
          (Matrix.minorGcdAt_dvd_det_submatrix K) f' g')
          Gᵀ 1 f g)
    rw [Matrix.minorGcdAt_eq_natAbs_det, hgcd] at hdvd_minor
    have hK_idx : (Matrix.rowLattice H'').toAddSubgroup.index = 1 := by
      rw [← hK_row, Matrix.index_rowLattice_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero hK_hnf)]
      exact Nat.eq_one_of_dvd_one hdvd_minor
    exact Submodule.toAddSubgroup_injective (AddSubgroup.index_eq_one.mp hK_idx)
  · intro htop
    obtain ⟨G, hG⟩ := Matrix.exists_mul_eq_of_range_le (L := H''ᵀ)
      (L' := (1 : Matrix (Fin k) (Fin k) ℤ)) fun j ↦ by rw [← Matrix.rowLattice_def, htop]; trivial
    have hGH'' : Gᵀ * H'' * (1 : Matrix (Fin k) (Fin k) ℤ) = (1 : Matrix (Fin k) (Fin k) ℤ) := by
      rw [Matrix.mul_one, ← Matrix.transpose_transpose (Gᵀ * H''), Matrix.transpose_mul,
        Matrix.transpose_transpose, hG, Matrix.transpose_one]
    have hdvd1 : ((Matrix.minorGcdAt H'') k : ℤ) ∣ ((1 : Matrix (Fin k) (Fin
      k) ℤ).submatrix id id).det := by
      rw [← hGH'']
      exact Matrix.dvd_det_submatrix_mul_mul
        (fun f' g' ↦ (Matrix.minorGcdAt_dvd_det_submatrix H'') f' g') Gᵀ 1 id id
    rw [show ((1 : Matrix (Fin k) (Fin k) ℤ).submatrix id id).det = 1 by simp] at hdvd1
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp hdvd1)
private lemma vecMul_eq_zero_of_abs_lt_diag {k : ℕ} {H' : Matrix (Fin k) (Fin k) ℤ}
    (hH' : (Matrix.IsRowHNF H')) {c : Fin k → ℤ}
    (hbound : ∀ j : Fin k, |(c ᵥ* H') j| < H' j j) : c = 0 := by
  ext j; suffices hall : ∀ t : ℕ, (ht : t < k) → c ⟨t, ht⟩ = 0 from hall j.1 j.isLt
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht; let j₀ : Fin k := ⟨t, ht⟩
    have hj₀ : (c ᵥ* H') j₀ = c j₀ * H' j₀ j₀ := by
      simp only [Matrix.vecMul, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hrest : ∑ i ∈ Finset.univ.erase j₀, c i * H' i j₀ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hgt
          · rw [ih i.1 hlt i.isLt, zero_mul]
          · rw [(Matrix.IsRowHNF.isUpperTriangular hH') hgt, mul_zero]
      rw [hrest, add_zero]
    have hlt := hbound j₀; rw [hj₀, abs_mul, abs_of_pos ((Matrix.IsRowHNF.diag_pos hH') j₀)] at hlt
    by_contra hc0
    have hge :=
      le_mul_of_one_le_left ((Matrix.IsRowHNF.diag_pos hH') j₀).le (Int.one_le_abs hc0); linarith
private noncomputable def reducedRowEquivQuotient {k m : ℕ} (H' : Matrix.HNFSet k m) :
    ReducedRow H' ≃ ((Fin k → ℤ) ⧸ (Matrix.rowLattice H'.1)) := by
  classical
  let _ : (Matrix.rowLattice H'.1).toAddSubgroup.FiniteIndex :=
    Matrix.finiteIndex_rowLattice_of_det_ne_zero (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF)
  have hfin : Finite ((Fin k → ℤ) ⧸ (Matrix.rowLattice H'.1)) :=
    AddSubgroup.finite_quotient_of_finiteIndex (H := (Matrix.rowLattice H'.1).toAddSubgroup)
  let _ : Fintype ((Fin k → ℤ) ⧸ (Matrix.rowLattice H'.1)) := Fintype.ofFinite _
  let φ : ReducedRow H' → ((Fin k → ℤ) ⧸ (Matrix.rowLattice H'.1)) :=
    fun v ↦ Submodule.Quotient.mk v.1
  have hinj : Function.Injective φ := fun v₁ v₂ h ↦ by
    obtain ⟨c, hc⟩ := (Matrix.mem_rowLattice_iff _ _).mp ((Submodule.Quotient.eq _).mp h)
    have hc0 : c = 0 := vecMul_eq_zero_of_abs_lt_diag H'.isRowHNF fun j ↦ by
      rw [hc, Pi.sub_apply, abs_lt]
      have h1 := v₁.2 j; have h2 := v₂.2 j; constructor <;> linarith
    subst hc0; simp only [Matrix.zero_vecMul] at hc
    exact Subtype.ext (sub_eq_zero.mp hc.symm)
  have hidx : (Matrix.rowLattice H'.1).toAddSubgroup.index = Nat.card ((Fin
    k → ℤ) ⧸ (Matrix.rowLattice H'.1)) :=
    AddSubgroup.index_eq_card (Matrix.rowLattice H'.1).toAddSubgroup
  have hcard : Fintype.card (ReducedRow H') = Fintype.card ((Fin
    k → ℤ) ⧸ (Matrix.rowLattice H'.1)) := by
    rw [card_reducedRow, ← Nat.card_eq_fintype_card, ← hidx,
      Matrix.index_rowLattice_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF), H'.det_eq,
        Int.natAbs_natCast]
  exact Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)
private lemma rowLattice_sup_span_eq_top_iff {k : ℕ} (L : Submodule ℤ (Fin k → ℤ))
    (v : Fin k → ℤ) :
    L ⊔ Submodule.span ℤ {v} = ⊤ ↔
      AddSubgroup.zmultiples (Submodule.Quotient.mk v : (Fin k → ℤ) ⧸ L) = ⊤ := by
  constructor
  · intro hsup; rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
    obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp
      (show x ∈ L ⊔ Submodule.span ℤ {v} by rw [hsup]; trivial)
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp ht
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨z, (Submodule.Quotient.eq L).mpr ?_⟩
    rw [show z • v - x = -u by rw [← hut]; abel]; exact L.neg_mem hu
  · intro hz; rw [eq_top_iff]; intro x _
    obtain ⟨z, hzx⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show (Submodule.Quotient.mk x : (Fin k → ℤ) ⧸ L) ∈ _ by rw [hz]; trivial)
    rw [show x = (x - z • v) + z • v by abel]
    exact Submodule.add_mem_sup ((Submodule.Quotient.eq L).mp hzx.symm)
      (Submodule.smul_mem (Submodule.span ℤ {v}) z (Submodule.subset_span rfl))
private lemma zmultiples_eq_top_iff_isUnit_zmod {m : ℕ} (x : ZMod m) :
    AddSubgroup.zmultiples x = ⊤ ↔ IsUnit x := by
  constructor
  · intro htop
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show (1 : ZMod m) ∈ AddSubgroup.zmultiples x by rw [htop]; trivial)
    rw [zsmul_eq_mul, mul_comm] at hz; exact isUnit_iff_exists_inv.mpr ⟨(z : ZMod m), hz⟩
  · rintro ⟨u, rfl⟩; rw [eq_top_iff]; intro y _
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (y * (↑u⁻¹ : ZMod m))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨z, ?_⟩
    rw [zsmul_eq_mul, hz, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
private lemma card_zmultiples_eq_top_zmod {m : ℕ} (hm : 0 < m) :
    Nat.card {x : ZMod m // AddSubgroup.zmultiples x = ⊤} = m.totient := by
  have : NeZero m := ⟨hm.ne'⟩
  have e : {x : ZMod m // AddSubgroup.zmultiples x = ⊤} ≃ (ZMod m)ˣ :=
    { toFun := fun x ↦ ((zmultiples_eq_top_iff_isUnit_zmod x.1).mp x.2).unit
      invFun := fun u ↦ ⟨u.1, (zmultiples_eq_top_iff_isUnit_zmod u.1).mpr u.isUnit⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Units.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
private lemma card_reducedRow_gen_eq_totient {d m : ℕ} (hm : 0 < m) (H' : Matrix.HNFSet (d + 1) m)
    (hcyc : (Matrix.minorGcdAt H'.1) d = 1) :
    Nat.card {v : ReducedRow H' //
      (Matrix.rowLattice H'.1) ⊔ Submodule.span ℤ {v.1} = ⊤} = m.totient := by
  have hall := (Matrix.HNFSet.forall_invariantFactor_eq_cocyclic_iff H').mpr hcyc
  let eQ : ((Fin (d + 1) → ℤ) ⧸ (Matrix.rowLattice H'.1)) ≃+ ZMod m :=
    (Matrix.rowLatticeQuotientAddEquiv H'.1 (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF)).trans <|
      (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hall i)).toAddEquiv).trans
        (piZModCocyclicAddEquiv (Nat.succ_pos d) m)
  have eGen : {v : ReducedRow H' // (Matrix.rowLattice H'.1) ⊔ Submodule.span ℤ {v.1} = ⊤} ≃
      {x : ZMod m // AddSubgroup.zmultiples x = ⊤} :=
    { toFun := fun v ↦ ⟨eQ (reducedRowEquivQuotient H' v.1), by
        have hq := (rowLattice_sup_span_eq_top_iff (Matrix.rowLattice H'.1) v.1.1).mp v.2
        change AddSubgroup.zmultiples (eQ.toAddMonoidHom (Submodule.Quotient.mk v.1.1)) = ⊤
        rw [← AddMonoidHom.map_zmultiples, hq, ← AddMonoidHom.range_eq_map]
        exact AddMonoidHom.range_eq_top.mpr eQ.surjective⟩
      invFun := fun x ↦ ⟨(reducedRowEquivQuotient H').symm (eQ.symm x.1), by
        rw [rowLattice_sup_span_eq_top_iff]
        have hmk : (Submodule.Quotient.mk ((reducedRowEquivQuotient H').symm (eQ.symm x.1)).1 :
            (Fin (d + 1) → ℤ) ⧸ (Matrix.rowLattice H'.1)) = eQ.symm x.1 :=
          (reducedRowEquivQuotient H').apply_symm_apply (eQ.symm x.1)
        rw [hmk]; change AddSubgroup.zmultiples (eQ.symm.toAddMonoidHom x.1) = ⊤
        rw [← AddMonoidHom.map_zmultiples, x.2, ← AddMonoidHom.range_eq_map]
        exact AddMonoidHom.range_eq_top.mpr eQ.symm.surjective⟩
      left_inv := fun v ↦ Subtype.ext (by simp), right_inv := fun x ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr eGen, card_zmultiples_eq_top_zmod hm]
private lemma isAddCyclic_quotient_iff_minorGcdAt_eq_one {d m : ℕ} (H' : Matrix.HNFSet (d + 1) m) :
    IsAddCyclic ((Fin (d + 1) → ℤ) ⧸ (Matrix.rowLattice H'.1)) ↔ (Matrix.minorGcdAt H'.1) d = 1 :=
      by
  have e := Matrix.rowLatticeQuotientAddEquiv H'.1 (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF)
  have hdvd : ∀ ⦃i j : Fin
    (d + 1)⦄, i ≤ j → (Matrix.invariantFactor H'.1) i ∣ (Matrix.invariantFactor H'.1) j := by
    intro i j hij
    suffices h : ∀ (t : ℕ) (ht : i.1 + t < d + 1),
        (Matrix.invariantFactor H'.1) i.1 ∣ (Matrix.invariantFactor H'.1) (i.1 + t) by
      simpa [Nat.add_sub_cancel' (Fin.val_le_of_le hij)] using h (j.1 - i.1) (by omega)
    intro t; induction t with
    | zero => intro _; exact dvd_rfl
    | succ t ih =>
      exact fun ht ↦ dvd_trans (ih (by omega))
        (Matrix.invariantFactor_dvd_succ (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF) ht)
  have hprod : (∏ i : Fin (d + 1), (Matrix.invariantFactor H'.1) i) = m := by
    rw [Matrix.prod_invariantFactor_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF),
      H'.det_eq,
      Int.natAbs_natCast]
  rw [e.isAddCyclic, isAddCyclic_pi_zmod_iff_eq_cocyclicInvFactor hdvd, hprod,
    funext_iff, Matrix.HNFSet.forall_invariantFactor_eq_cocyclic_iff]
private lemma blockRowHNF_minorGcdAt_eq_one_iff {d p r : ℕ} (hp : p.Prime) (r₁ : Fin (r + 1))
    (H' : Matrix.HNFSet (d + 1) (p ^ (r - r₁.1))) (v : ReducedRow H') :
    (Matrix.minorGcdAt (blockRowHNF (p ^ r₁.1 : ℤ) v.1 H'.1)) (d + 1) = 1 ↔
      if r₁.1 = 0 then (Matrix.minorGcdAt H'.1) d = 1
      else (Matrix.minorGcdAt H'.1) d = 1 ∧
        (Matrix.rowLattice H'.1) ⊔ Submodule.span ℤ {v.1} = ⊤ := by
  rw [minorGcdAt_blockRowHNF, show (p ^ r₁.1 : ℤ).natAbs = p ^ r₁.1 by norm_cast]
  set H'' := (blockRowHNF (p ^ r₁.1 : ℤ) v.1 H'.1).submatrix id Fin.succ
  have hdvd_H'' : (Matrix.minorGcdAt H'') (d + 1) ∣ p ^ (r - r₁.1) := by
    have hsub : H''.submatrix (Fin.succEmb (d + 1)) (Function.Embedding.refl (Fin (d + 1))) =
        H'.1 := by ext i j; rfl
    have h := Finset.gcd_dvd
      (f := fun q : (Fin (d + 1) ↪ Fin (d + 2)) × (Fin (d + 1) ↪ Fin (d + 1)) ↦
        (H''.submatrix q.1 q.2).det.natAbs)
      (Finset.mem_univ (Fin.succEmb (d + 1), Function.Embedding.refl (Fin (d + 1))))
    rwa [← Matrix.minorGcdAt_def, hsub, H'.det_eq, Int.natAbs_natCast] at h
  have h_of_dvd_p : ∀ {X : ℕ}, p ∣ X → Nat.gcd X ((Matrix.minorGcdAt H'') (d + 1)) = 1 →
      (Matrix.minorGcdAt H'.1) d = 1 ∧ (Matrix.rowLattice H'.1) ⊔ Submodule.span ℤ {v.1} = ⊤ :=
        fun {X} hpX hgcd ↦ by
    have hH''1 : (Matrix.minorGcdAt H'') (d + 1) = 1 := by
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvd_H''
      rcases eq_or_ne b 0 with rfl | hb0
      · simpa using hb
      · exact absurd (Nat.eq_one_of_dvd_one (hgcd ▸ Nat.dvd_gcd hpX (hb ▸ dvd_pow_self p hb0)))
          hp.ne_one
    have hsup :=
      (minorGcdAt_submatrix_succ_eq_one_iff _ v.1
        (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF)).mp hH''1
    exact ⟨(isAddCyclic_quotient_iff_minorGcdAt_eq_one H').mp
      (isAddCyclic_iff_exists_zmultiples_eq_top.mpr
        ⟨Submodule.Quotient.mk v.1, (rowLattice_sup_span_eq_top_iff _ _).mp hsup⟩), hsup⟩
  split_ifs with hr₁0
  · have hp0 : p ^ r₁.1 = 1 := by rw [hr₁0, pow_zero]
    rw [hp0, one_mul]
    refine ⟨fun hgcd ↦ ?_, fun h1 ↦ by rw [h1, Nat.gcd_one_left]⟩
    by_cases hH'1 : (Matrix.minorGcdAt H'.1) d = 1
    · exact hH'1
    · have hdvd_H' : (Matrix.minorGcdAt H'.1) d ∣ p ^ (r - r₁.1) := by
        have h := (Matrix.minorGcdAt_dvd_succ H'.1) d
        rwa [Matrix.minorGcdAt_eq_natAbs_det, H'.det_eq, Int.natAbs_natCast] at h
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvd_H'
      have ha0 : a ≠ 0 := fun h0 ↦ hH'1 (by rw [h0, pow_zero] at ha; exact ha)
      exact (h_of_dvd_p (ha ▸ dvd_pow_self p ha0) hgcd).1
  · refine ⟨h_of_dvd_p (dvd_mul_of_dvd_left (dvd_pow_self p hr₁0) _), fun ⟨_, hsup⟩ ↦ by
      rw [(minorGcdAt_submatrix_succ_eq_one_iff _ v.1
        (Matrix.IsRowHNF.det_ne_zero H'.isRowHNF)).mpr hsup,
        Nat.gcd_one_right]⟩
private lemma card_cocyclic_step_recurrence {d p r : ℕ} (hp : p.Prime) :
    intInvFactorClassCount (cocyclicInvFactor (d + 2) (p ^ r)) =
      p ^ r * intInvFactorClassCount (cocyclicInvFactor (d + 1) (p ^ r)) +
        ∑ r₁ ∈ Finset.Icc 1 r,
          (p ^ (r - r₁)).totient *
            intInvFactorClassCount (cocyclicInvFactor (d + 1) (p ^ (r - r₁))) := by
  let P : (Σ r₁ : Fin (r + 1), Σ H' : Matrix.HNFSet (d + 1) (p ^ (r - r₁.1)),
      ReducedRow H') → Prop :=
    fun s ↦ if s.1.1 = 0 then (Matrix.minorGcdAt s.2.1.1) d = 1
      else (Matrix.minorGcdAt s.2.1.1) d = 1 ∧
        (Matrix.rowLattice s.2.1.1) ⊔ Submodule.span ℤ {s.2.2.1} = ⊤
  have e₁ : Matrix.HNFInvFactorSet (d + 2) (cocyclicInvFactor (d + 2) (p ^ r)) ≃ Subtype P :=
    (Matrix.hnfInvFactorSetCocyclicEquiv (d + 1) (p ^ r)).trans
      (Equiv.subtypeEquiv (hnfSetPrimePowBlockEquiv hp r) fun H ↦ by
        have h := blockRowHNF_minorGcdAt_eq_one_iff hp
          (hnfSetPrimePowBlockEquiv hp r H).1
          (hnfSetPrimePowBlockEquiv hp r H).2.1
          (hnfSetPrimePowBlockEquiv hp r H).2.2
        have hback :=
          congrArg (fun X : Matrix.HNFSet (d + 2) (p ^ r) ↦ (Matrix.minorGcdAt X.1) (d + 1) = 1)
          ((hnfSetPrimePowBlockEquiv hp r).symm_apply_apply H)
        exact (Iff.of_eq hback.symm).trans h)
  rw [intInvFactorClassCount_def, Fintype.card_congr e₁, ← Nat.card_eq_fintype_card]
  let fiber (r₁ : Fin (r + 1)) : Type :=
    {x : Σ H' : Matrix.HNFSet (d + 1) (p ^ (r - r₁.1)), ReducedRow H' // P ⟨r₁, x⟩}
  have eSigma : Subtype P ≃ Σ r₁ : Fin (r + 1), fiber r₁ :=
    { toFun := fun ⟨⟨r₁, x⟩, hx⟩ ↦ ⟨r₁, ⟨x, hx⟩⟩, invFun := fun ⟨r₁, ⟨x, hx⟩⟩ ↦ ⟨⟨r₁, x⟩, hx⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eSigma, Nat.card_sigma, Fin.sum_univ_succ]; congr 1
  · have e0 : fiber 0 ≃
        Σ H' : {H' : Matrix.HNFSet (d + 1) (p ^ r) // (Matrix.minorGcdAt H'.1) d = 1},
          ReducedRow H'.1 :=
      { toFun := fun ⟨⟨H', v⟩, h⟩ ↦ ⟨⟨H', by simpa [P] using h⟩, v⟩
        invFun := fun ⟨⟨H', h⟩, v⟩ ↦ ⟨⟨H', v⟩, by simpa [P] using h⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e0, Nat.card_sigma]
    have hcard_red : ∀ H' : {H' : Matrix.HNFSet (d + 1) (p ^ r) // (Matrix.minorGcdAt H'.1) d = 1},
        Nat.card (ReducedRow H'.1) = p ^ r := fun _ ↦ by
      rw [Nat.card_eq_fintype_card, card_reducedRow]
    simp_rw [hcard_red, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ (p ^ r),
      intInvFactorClassCount_def,
      Fintype.card_congr (Matrix.hnfInvFactorSetCocyclicEquiv d (p ^ r))]
  · refine Finset.sum_bij (fun (j : Fin r) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
    · intro j _; rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro j _
      set m' := p ^ (r - (j.1 + 1))
      have ej : fiber j.succ ≃
          Σ H' : {H' : Matrix.HNFSet (d + 1) m' // (Matrix.minorGcdAt H'.1) d = 1},
            {v : ReducedRow H'.1 // (Matrix.rowLattice H'.1.1) ⊔ Submodule.span ℤ {v.1} = ⊤} :=
        { toFun := fun ⟨⟨H', v⟩, h⟩ ↦
            have h' : (Matrix.minorGcdAt H'.1) d = 1 ∧
              (Matrix.rowLattice H'.1) ⊔ Submodule.span ℤ {v.1} = ⊤ := by
              simpa [P, Fin.succ_ne_zero] using h
            ⟨⟨H', h'.1⟩, ⟨v, h'.2⟩⟩
          invFun := fun ⟨⟨H', h₁⟩, ⟨v, h₂⟩⟩ ↦ ⟨⟨H', v⟩, by simp [P, Fin.succ_ne_zero, h₁, h₂]⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr ej, Nat.card_sigma]
      have hgen : ∀ H' : {H' : Matrix.HNFSet (d + 1) m' // (Matrix.minorGcdAt H'.1) d = 1},
          Nat.card {v : ReducedRow H'.1 //
            (Matrix.rowLattice H'.1.1) ⊔ Submodule.span ℤ {v.1} = ⊤} =
            m'.totient := fun H' ↦ card_reducedRow_gen_eq_totient (pow_pos hp.pos _) H'.1 H'.2
      simp_rw [hgen, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ m'.totient,
        intInvFactorClassCount_def, Fintype.card_congr (Matrix.hnfInvFactorSetCocyclicEquiv d m')]
private lemma natCast_qInt_aux {A : Type*} [Semiring A] (p k : ℕ) :
    ((QAnalogue.qInt p k : ℕ) : A) = QAnalogue.qInt (p : A) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [QAnalogue.qInt_succ, ih]
private lemma qInt_cast_rat_eq_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((QAnalogue.qInt p n : ℕ) : ℚ) = ((p : ℚ) ^ n - 1) / ((p : ℚ) - 1) := by
  have hne : (p : ℚ) - 1 ≠ 0 := by have : (1 : ℚ) < (p : ℚ) := mod_cast hp.one_lt; linarith
  rw [natCast_qInt_aux (A := ℚ) p n, eq_div_iff hne]
  exact QAnalogue.qInt_mul_sub_one (p : ℚ) n
private lemma cocyclic_telescoping_identity {d p t : ℕ} (hp : p.Prime) :
    p ^ (t + 1) * (p ^ (d * t) * QAnalogue.qInt p (d + 1)) +
      ((∑ u ∈ Finset.range t,
          (p ^ u * (p - 1)) * (p ^ (d * u) * QAnalogue.qInt p (d + 1))) + 1) =
      p ^ ((d + 1) * t) * QAnalogue.qInt p (d + 2) := by
  refine Int.natCast_inj.mp ?_
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hp.two_le; omega
  push_cast
  simp_rw [hp1, natCast_qInt_aux (A := ℤ) p]
  set q : ℤ := (p : ℤ)
  have hterm : ∀ u : ℕ,
      (q ^ u * (q - 1)) * (q ^ (d * u) * QAnalogue.qInt q (d + 1)) =
        q ^ ((d + 1) * (u + 1)) - q ^ ((d + 1) * u) := fun u ↦ by
    calc (q ^ u * (q - 1)) * (q ^ (d * u) * QAnalogue.qInt q (d + 1))
        = q ^ ((d + 1) * u) * (QAnalogue.qInt q (d + 1) * (q - 1)) := by
            rw [show (d + 1) * u = u + d * u by ring, pow_add]; ring
      _ = q ^ ((d + 1) * u) * (q ^ (d + 1) - 1) := by rw [QAnalogue.qInt_mul_sub_one]
      _ = q ^ ((d + 1) * (u + 1)) - q ^ ((d + 1) * u) := by
            rw [mul_sub, mul_one, ← pow_add,
              show (d + 1) * u + (d + 1) = (d + 1) * (u + 1) by ring]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun u ↦ q ^ ((d + 1) * u)) t, mul_zero, pow_zero, sub_add_cancel]
  calc q ^ (t + 1) * (q ^ (d * t) * QAnalogue.qInt q (d + 1)) + q ^ ((d + 1) * t)
      = q ^ ((d + 1) * t) * (1 + q * QAnalogue.qInt q (d + 1)) := by
          rw [show (d + 1) * t = t + d * t by ring, pow_add, pow_succ']; ring
    _ = q ^ ((d + 1) * t) * QAnalogue.qInt q (d + 2) := by rw [← QAnalogue.qInt_succ']
/-- For `1 ≤ n`, prime `p`, and `r : ℕ`, the number of `n × n` row-HNF matrices in the co-cyclic
class `cocyclicInvFactor n (p ^ r)` equals `1` if `r = 0` and
`p ^ ((n - 1) * (r - 1)) * QAnalogue.qInt p n` if `r ≥ 1`. -/
theorem intInvFactorClassCount_cocyclicInvFactor_prime_pow {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (r : ℕ) :
    intInvFactorClassCount (cocyclicInvFactor n (p ^ r)) =
      if r = 0 then 1 else p ^ ((n - 1) * (r - 1)) * QAnalogue.qInt p n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn; rw [Nat.add_sub_cancel]
  induction d generalizing r with
  | zero =>
    have e1 : Matrix.HNFInvFactorSet 1 (cocyclicInvFactor 1 (p ^ r)) ≃ Matrix.HNFSet 1 (p ^ r) :=
      (Matrix.hnfInvFactorSetCocyclicEquiv 0 (p ^ r)).trans
        { toFun := fun H ↦ H.1, invFun := fun H ↦ ⟨H, Matrix.minorGcdAt_zero H.1⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
    rw [intInvFactorClassCount_def, Fintype.card_congr e1, ← intSublatticeCount_def,
      intSublatticeCount_prime_pow hp 1 r, primePowerSublatticeCount_one]
    split_ifs <;> simp
  | succ d ih =>
    rcases r with _ | t
    · simp only [↓reduceIte, pow_zero]
      rw [intInvFactorClassCount_def,
        Fintype.card_congr (Matrix.hnfInvFactorSetCocyclicEquiv (d + 1) 1)]
      have : Unique {H : Matrix.HNFSet (d + 2) 1 // (Matrix.minorGcdAt H.1) (d + 1) = 1} :=
        { default := ⟨default, by
            change (Matrix.minorGcdAt (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ)) (d + 1) = 1
            rw [← Matrix.prod_invariantFactor_eq_minorGcdAt
              (Matrix.IsSNF.det_ne_zero Matrix.IsSNF.one)
              (Nat.le_succ (d + 1))]
            refine Finset.prod_eq_one fun j _ ↦ ?_
            have h := Matrix.IsSNF.one.invariantFactor_eq (n := d + 2) j.castSucc
            rw [Matrix.one_apply_eq, Fin.val_castSucc] at h
            exact Int.ofNat.inj h⟩
          uniq := fun H ↦ Subtype.ext (Subsingleton.elim H.1 default) }
      exact Fintype.card_unique
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [card_cocyclic_step_recurrence hp]
      have h0 : intInvFactorClassCount (cocyclicInvFactor (d + 1) (p ^ (t + 1))) =
          p ^ (d * t) * QAnalogue.qInt p (d + 1) := by simpa using ih (t + 1)
      have ih0 : intInvFactorClassCount (cocyclicInvFactor (d + 1) 1) = 1 := by simpa using ih 0
      rw [h0]
      have hsum_split : ∑ r₁ ∈ Finset.Icc 1 (t + 1),
          (p ^ (t + 1 - r₁)).totient *
            intInvFactorClassCount (cocyclicInvFactor (d + 1) (p ^ (t + 1 - r₁))) =
          (∑ u ∈ Finset.range t,
            (p ^ u * (p - 1)) * (p ^ (d * u) * QAnalogue.qInt p (d + 1))) + 1 := by
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.sub_self, pow_zero, Nat.totient_one,
          one_mul, ih0]
        congr 1
        refine Finset.sum_bij (fun r₁ _ ↦ t - r₁) ?_ ?_ ?_ ?_
        · intro r₁ hr₁; rw [Finset.mem_Icc] at hr₁; rw [Finset.mem_range]; omega
        · intro r₁ h₁ r₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
        · intro u hu; rw [Finset.mem_range] at hu
          exact ⟨t - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r₁ hr₁
          rw [Finset.mem_Icc] at hr₁
          have hsub : t + 1 - r₁ = (t - r₁) + 1 := by omega
          rw [hsub, Nat.totient_prime_pow hp (Nat.succ_pos (t - r₁)), Nat.succ_sub_one,
            ih ((t - r₁) + 1)]
          simp
      rw [hsum_split]
      exact cocyclic_telescoping_identity hp
/-- Rational fraction form of the prime-power co-cyclic row-HNF count: for `1 ≤ n` and prime `p`,
`(intInvFactorClassCount (cocyclicInvFactor n (p ^ r)) : ℚ)` equals `1` if `r = 0` and
`(p : ℚ) ^ ((n - 1) * (r - 1)) * (((p : ℚ) ^ n - 1) / ((p : ℚ) - 1))` if `r ≥ 1`. -/
theorem intInvFactorClassCount_cocyclicInvFactor_prime_pow_rat {n p : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (r : ℕ) :
    (intInvFactorClassCount (cocyclicInvFactor n (p ^ r)) : ℚ) =
      if r = 0 then 1
      else (p : ℚ) ^ ((n - 1) * (r - 1)) * (((p : ℚ) ^ n - 1) / ((p : ℚ) - 1)) := by
  rw [intInvFactorClassCount_cocyclicInvFactor_prime_pow hn hp r]
  split_ifs; · simp
  push_cast; rw [qInt_cast_rat_eq_div hp n]
section LatticePrimePow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
/-- For `1 ≤ Module.finrank ℝ E`, prime `p`, and `r : ℕ`, `f(1, …, 1, p ^ r)` equals `1` if `r = 0`
and `p ^ ((Module.finrank ℝ E - 1) * (r - 1)) * QAnalogue.qInt p (Module.finrank ℝ E)` if `r ≥ 1`.
-/
theorem invFactorClassCount_cocyclicInvFactor_prime_pow (hn : 1 ≤ Module.finrank ℝ E) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) (p ^ r)) =
      if r = 0 then 1
      else p ^ ((Module.finrank ℝ E - 1) * (r - 1)) * QAnalogue.qInt p (Module.finrank ℝ E) := by
  rw [invFactorClassCount_eq_intInvFactorClassCount,
    intInvFactorClassCount_cocyclicInvFactor_prime_pow hn hp r]
/-- Rational fraction form of `invFactorClassCount_cocyclicInvFactor_prime_pow`. -/
theorem invFactorClassCount_cocyclicInvFactor_prime_pow_rat (hn : 1 ≤ Module.finrank ℝ E) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    (invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) (p ^ r)) : ℚ) =
      if r = 0 then 1 else (p : ℚ) ^ ((Module.finrank ℝ E - 1) * (r - 1)) *
        (((p : ℚ) ^ Module.finrank ℝ E - 1) / ((p : ℚ) - 1)) := by
  rw [invFactorClassCount_eq_intInvFactorClassCount,
    intInvFactorClassCount_cocyclicInvFactor_prime_pow_rat hn hp r]
/-- Co-cyclic sublattice count at prime-power index `p ^ r` for `1 ≤ Module.finrank ℝ E`. -/
theorem card_isCocyclic_index_prime_pow (hn : 1 ≤ Module.finrank ℝ E) {p : ℕ} (hp : p.Prime)
    (r : ℕ) : Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = p ^ r} =
      if r = 0 then 1
      else p ^ ((Module.finrank ℝ E - 1) * (r - 1)) * QAnalogue.qInt p (Module.finrank ℝ E) := by
  rw [card_isCocyclic_eq_invFactorClassCount Λ hn,
    invFactorClassCount_cocyclicInvFactor_prime_pow Λ hn hp r]
/-- Rational fraction form of `card_isCocyclic_index_prime_pow`. -/
theorem card_isCocyclic_index_prime_pow_rat (hn : 1 ≤ Module.finrank ℝ E) {p : ℕ} (hp : p.Prime)
    (r : ℕ) : (Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = p ^ r} : ℚ) =
      if r = 0 then 1 else (p : ℚ) ^ ((Module.finrank ℝ E - 1) * (r - 1)) *
        (((p : ℚ) ^ Module.finrank ℝ E - 1) / ((p : ℚ) - 1)) := by
  rw [card_isCocyclic_eq_invFactorClassCount Λ hn,
    invFactorClassCount_cocyclicInvFactor_prime_pow_rat Λ hn hp r]
/-- For `1 ≤ Module.finrank ℝ E`, prime `p`, and `1 ≤ r`, the co-cyclic class count at index `p ^ r`
agrees with `(cocyclicPrimePowPoly (Module.finrank ℝ E) r).eval (p : ℤ)`. -/
theorem invFactorClassCount_cocyclicInvFactor_prime_pow_eq_eval_poly (hn : 1 ≤ Module.finrank ℝ E)
    {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 1 ≤ r) :
    (invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) (p ^ r)) : ℤ) =
      (cocyclicPrimePowPoly (Module.finrank ℝ E) r).eval (p : ℤ) := by
  rw [invFactorClassCount_cocyclicInvFactor_prime_pow Λ hn hp r,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), eval_natCast_cocyclicPrimePowPoly]
end LatticePrimePow
end TheoremFiveTwo
/-! ## Multiplicative Identification, Squarefree Case, and Radical-Sigma Formula -/
section MultiplicativeAndGeneral
/-- For `1 ≤ n` and `m ≠ 0`, `intInvFactorClassCount (cocyclicInvFactor n m)` agrees with
`ArithmeticFunction.cocyclicCountArith n m`. -/
theorem intInvFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≠ 0) :
    intInvFactorClassCount (cocyclicInvFactor n m) = ArithmeticFunction.cocyclicCountArith n m := by
  let d_p : m.primeFactors → Fin n → ℕ :=
    fun p ↦ cocyclicInvFactor n (p.1 ^ m.factorization p.1)
  have hd_eq : cocyclicInvFactor n m = fun i ↦ ∏ p : m.primeFactors, d_p p i := funext fun i ↦ by
    simp only [d_p, cocyclicInvFactor_apply]
    split_ifs; exacts [Nat.prod_primeFactors_coe_pow_factorization hm, by simp]
  have hcop : Pairwise (Function.onFun Nat.Coprime fun p : m.primeFactors ↦ ∏ i, d_p p i) :=
    fun p q hpq ↦ by
      change (∏ i, d_p p i).Coprime (∏ i, d_p q i); simp only [d_p, prod_cocyclicInvFactor hn]
      exact m.pairwise_coprime_pow_primeFactors_factorization hpq
  rw [hd_eq, intInvFactorClassCount_def,
    Fintype.card_congr (Matrix.hnfInvFactorSetEquivPiOfPairwiseCoprime d_p hcop), Fintype.card_pi,
    ArithmeticFunction.cocyclicCountArith_apply hm, ← Finset.prod_coe_sort m.primeFactors]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors p.2
  have hfac_pos : 1 ≤ m.factorization p.1 :=
    hp_prime.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors p.2)
  rw [← intInvFactorClassCount_def, intInvFactorClassCount_cocyclicInvFactor_prime_pow hn hp_prime,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
section ImplicitSquarefree
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Every sublattice `S` of `Λ` whose index `S.index` is squarefree is co-cyclic. -/
theorem Sublattice.isCocyclic_of_squarefree_index {S : Sublattice Λ} (hm : Squarefree S.index) :
    S.IsCocyclic := by
  rw [S.isCocyclic_iff_invariantFactor_eq]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn0 | hn
  · ext i; exact (hn0 ▸ i).elim0
  · have hall_one : ∀ i : Fin (Module.finrank ℝ E),
        i.1 + 1 < Module.finrank ℝ E → S.invariantFactor i = 1 := fun i hi ↦ by
      let j : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, by omega⟩
      have hij_le : i ≤ j := Fin.mk_le_mk.mpr (by omega)
      have hij_ne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
      have hsq : S.invariantFactor i * S.invariantFactor i ∣ S.index := by
        rw [← S.prod_invariantFactor_eq_index,
          ← Finset.mul_prod_erase Finset.univ S.invariantFactor (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) S.invariantFactor
            (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩), ← mul_assoc]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (S.invariantFactor_dvd hij_le)) _
      exact Nat.isUnit_iff.mp (hm _ hsq)
    have hlast : S.invariantFactor ⟨Module.finrank ℝ E - 1, by omega⟩ = S.index := by
      rw [← S.prod_invariantFactor_eq_index,
        ← Finset.mul_prod_erase Finset.univ S.invariantFactor
          (Finset.mem_univ ⟨Module.finrank ℝ E - 1, by omega⟩)]
      have hrest : ∏ i ∈ Finset.univ.erase ⟨Module.finrank ℝ E - 1, by omega⟩,
          S.invariantFactor i = 1 := Finset.prod_eq_one fun i hi ↦ hall_one i <| by
        have hne : i.1 ≠ Module.finrank ℝ E - 1 := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h)
        omega
      rw [hrest, mul_one]
    ext i; rw [cocyclicInvFactor_apply]
    split_ifs with hi
    · rw [show i = ⟨Module.finrank ℝ E - 1, by omega⟩ from Fin.ext (by dsimp; omega), hlast]
    · exact hall_one i (by omega)

/-- Any two sublattices of `Λ` sharing the same squarefree index are unimodular equivalent. -/
theorem Sublattice.unimodularEquiv_of_squarefree_index {S₁ S₂ : Sublattice Λ}
    (hm : Squarefree S₁.index) (hidx : S₁.index = S₂.index) : S₁.UnimodularEquiv S₂ :=
  Sublattice.unimodularEquiv_of_isCocyclic (Sublattice.isCocyclic_of_squarefree_index hm)
    (Sublattice.isCocyclic_of_squarefree_index (by rwa [← hidx])) hidx
end ImplicitSquarefree

/-- For `1 ≤ n` and `m ≠ 0`, `intInvFactorClassCount (cocyclicInvFactor n m)` equals
`(m / radical m) ^ (n - 1) * σ_1(radical m ^ (n - 1))`. -/
theorem intInvFactorClassCount_cocyclicInvFactor_eq_div_radical_mul_sigma {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≠ 0) :
    intInvFactorClassCount (cocyclicInvFactor n m) =
      (m / UniqueFactorizationMonoid.radical m) ^ (n - 1) *
        ArithmeticFunction.sigma 1 (UniqueFactorizationMonoid.radical m ^ (n - 1)) := by
  rw [intInvFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith hn hm,
    ArithmeticFunction.cocyclicCountArith_eq_div_radical_mul_sigma hn hm]

section LatticeGeneral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- For `1 ≤ Module.finrank ℝ E` and `m ≠ 0`, `f(1, …, 1, m)` equals
`ArithmeticFunction.cocyclicCountArith (Module.finrank ℝ E) m`. -/
theorem invFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith (hn : 1 ≤ Module.finrank ℝ E)
    {m : ℕ} (hm : m ≠ 0) :
    invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) =
      ArithmeticFunction.cocyclicCountArith (Module.finrank ℝ E) m := by
  rw [invFactorClassCount_eq_intInvFactorClassCount,
    intInvFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith hn hm]

/-- For every full Euclidean lattice `Λ` (including ambient dimension `0`) and every `m : ℕ`
(including `m = 0`), the number of co-cyclic sublattices of `Λ` of index `m` equals
`ArithmeticFunction.cocyclicCountArith (Module.finrank ℝ E) m`. -/
theorem card_isCocyclic_index_eq (m : ℕ) :
    Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} =
      ArithmeticFunction.cocyclicCountArith (Module.finrank ℝ E) m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ArithmeticFunction.map_zero]
    have : IsEmpty {S : Sublattice Λ // S.IsCocyclic ∧ S.index = 0} :=
      ⟨fun S ↦ S.1.index_ne_zero S.2.2⟩
    exact Nat.card_of_isEmpty
  · rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn0 | hn
    · rw [hn0, ArithmeticFunction.cocyclicCountArith_zero_eq_one]
      rcases eq_or_ne m 1 with rfl | hm1
      · rw [ArithmeticFunction.one_apply]
        have htop_idx : (⊤ : Sublattice Λ).index = 1 := by
          rw [Sublattice.index_def, Sublattice.toSubmodule_top, Submodule.comap_subtype_self]
          exact AddSubgroup.index_top
        have htop_cyc : (⊤ : Sublattice Λ).IsCocyclic := by
          rw [(⊤ : Sublattice Λ).isCocyclic_iff_invariantFactor_eq]; ext i; exact (hn0 ▸ i).elim0
        have : Unique {S : Sublattice Λ // S.IsCocyclic ∧ S.index = 1} :=
          { default := ⟨⊤, htop_cyc, htop_idx⟩
            uniq := fun S ↦ Subtype.ext <| Sublattice.ext <| le_antisymm S.1.le_ambient fun x hx ↦
              show (⟨x, hx⟩ : Λ) ∈ (S.1.toSubmodule.comap Λ.subtype).toAddSubgroup from
                (AddSubgroup.index_eq_one.mp S.2.2) ▸ trivial }
        exact Nat.card_unique
      · rw [ArithmeticFunction.one_apply_ne hm1]
        have : IsEmpty {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} :=
          ⟨fun S ↦ hm1 <| S.2.2.symm.trans (S.1.prod_invariantFactor_eq_index.symm.trans
            (Finset.prod_eq_one fun i _ ↦ (hn0 ▸ i).elim0))⟩
        exact Nat.card_of_isEmpty
    · rw [card_isCocyclic_eq_invFactorClassCount Λ hn m,
        invFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith Λ hn hm0]

/-- For `1 ≤ Module.finrank ℝ E` and squarefree `m`,
`f(1, …, 1, m) = ∏ p ∈ m.primeFactors, QAnalogue.qInt p (Module.finrank ℝ E)`. -/
theorem invFactorClassCount_cocyclicInvFactor_of_squarefree (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ}
    (hm : Squarefree m) : invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) =
      ∏ p ∈ m.primeFactors, QAnalogue.qInt p (Module.finrank ℝ E) := by
  rw [invFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith Λ hn hm.ne_zero,
    ArithmeticFunction.cocyclicCountArith_apply_of_squarefree _ hm]
/-- Rational product formula for `invFactorClassCount Λ (cocyclicInvFactor (finrank ℝ E) m)` when
`1 ≤ Module.finrank ℝ E` and `m` is squarefree. -/
theorem invFactorClassCount_cocyclicInvFactor_of_squarefree_rat (hn : 1 ≤ Module.finrank ℝ E)
    {m : ℕ} (hm : Squarefree m) :
    (invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) : ℚ) =
      ∏ p ∈ m.primeFactors, (((p : ℚ) ^ Module.finrank ℝ E - 1) / ((p : ℚ) - 1)) := by
  rw [invFactorClassCount_cocyclicInvFactor_of_squarefree Λ hn hm, Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp ↦ qInt_cast_rat_eq_div (Nat.prime_of_mem_primeFactors hp) _
/-- Distinct-primes form of the squarefree co-cyclic class count over `ℕ`: for `m = ∏ k, p k`
with distinct primes `p`, `f(1, …, 1, m) = ∏ k, QAnalogue.qInt (p k) (finrank ℝ E)`. -/
theorem invFactorClassCount_cocyclicInvFactor_distinctPrimes_squarefree
    (hn : 1 ≤ Module.finrank ℝ E) {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {m : ℕ} (hm : m = ∏ k : Fin l, p k) :
    invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) =
      ∏ k : Fin l, QAnalogue.qInt (p k) (Module.finrank ℝ E) := by
  let α : ∀ _ : Fin l, PartitionTuple (Module.finrank ℝ E) 1 :=
    fun _ ↦ cocyclicPartitionTuple (Module.finrank ℝ E) 1 hn
  have hd : ∀ i : Fin (Module.finrank ℝ E),
      cocyclicInvFactor (Module.finrank ℝ E) m i = ∏ k : Fin l, p k ^ α k i := fun i ↦ by
    simp only [α, cocyclicInvFactor_apply, cocyclicPartitionTuple_apply]; split_ifs <;> simp [hm]
  rw [invFactorClassCount_eq_prod_distinctPrimes Λ hp hinj α _ hd]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [α, primePowerClassCount_cocyclicPartitionTuple, pow_one]
  simpa using invFactorClassCount_cocyclicInvFactor_prime_pow Λ hn (hp k) 1
/-- Rational distinct-primes form of the squarefree co-cyclic class count: for `m = ∏ k, p k`
with distinct primes `p`, `(f(1, …, 1, m) : ℚ) = ∏ k, (((p k : ℚ) ^ n - 1) / ((p k : ℚ) - 1))`. -/
theorem invFactorClassCount_cocyclicInvFactor_distinctPrimes_squarefree_rat
    (hn : 1 ≤ Module.finrank ℝ E) {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {m : ℕ} (hm : m = ∏ k : Fin l, p k) :
    (invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) : ℚ) =
      ∏ k : Fin l, (((p k : ℚ) ^ Module.finrank ℝ E - 1) / ((p k : ℚ) - 1)) := by
  rw [invFactorClassCount_cocyclicInvFactor_distinctPrimes_squarefree Λ hn hp hinj hm,
    Nat.cast_prod]
  exact Finset.prod_congr rfl fun k _ ↦ qInt_cast_rat_eq_div (hp k) _
/-- For squarefree `m`, the number of co-cyclic sublattices of index `m` equals `f_n(m)`. -/
theorem card_isCocyclic_eq_sublatticeCount_of_squarefree {m : ℕ} (hm : Squarefree m) :
    Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} = sublatticeCount Λ m := by
  rw [sublatticeCount_def]
  exact Nat.card_congr
    { toFun := fun S ↦ ⟨S.1, S.2.2⟩
      invFun := fun S ↦ ⟨S.1, Sublattice.isCocyclic_of_squarefree_index (by rwa [S.2]), S.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
/-- When `1 ≤ Module.finrank ℝ E` and `m` is squarefree, `f(1, …, 1, m) = f_n(m)`. -/
theorem invFactorClassCount_cocyclicInvFactor_eq_sublatticeCount (hn : 1 ≤ Module.finrank ℝ E)
    {m : ℕ} (hm : Squarefree m) :
    invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) = sublatticeCount Λ m := by
  rw [← card_isCocyclic_eq_invFactorClassCount Λ hn m,
    card_isCocyclic_eq_sublatticeCount_of_squarefree Λ hm]
/-- When `1 ≤ Module.finrank ℝ E` and `m` is squarefree, `g_n(m) = unimodularClassCount Λ m = 1`.
-/
theorem unimodularClassCount_eq_one_of_squarefree (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ}
    (hm : Squarefree m) : unimodularClassCount Λ m = 1 := by
  have hpos : 0 < sublatticeCount Λ m := by
    rw [← invFactorClassCount_cocyclicInvFactor_eq_sublatticeCount Λ hn hm,
      invFactorClassCount_cocyclicInvFactor_of_squarefree Λ hn hm]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
    refine Finset.prod_pos fun p _ ↦ ?_
    rw [hk, QAnalogue.qInt_succ']; omega
  rw [sublatticeCount_def] at hpos
  let s₀ : {S : Sublattice Λ // S.index = m} := Classical.choice (Nat.card_pos_iff.mp hpos).1
  have : Unique (Quotient (unimodularSetoid Λ m)) :=
    { default := Quotient.mk (unimodularSetoid Λ m) s₀
      uniq := fun q ↦ Quotient.inductionOn q fun s ↦ Quotient.sound <|
        Sublattice.unimodularEquiv_of_squarefree_index (by rwa [s.2]) (s.2.trans s₀.2.symm) }
  rw [unimodularClassCount_def]; exact Nat.card_unique
/-- For `1 ≤ Module.finrank ℝ E` and `m ≠ 0`, `f(1, …, 1, m)` equals
`(m / r(m)) ^ (n - 1) * σ_1(r(m) ^ (n - 1))`, where `r(m)` is the radical of `m`. -/
theorem invFactorClassCount_cocyclicInvFactor_eq_div_radical_mul_sigma
    (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ} (hm : m ≠ 0) :
    invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) =
      (m / UniqueFactorizationMonoid.radical m) ^ (Module.finrank ℝ E - 1) *
        ArithmeticFunction.sigma 1
          (UniqueFactorizationMonoid.radical m ^ (Module.finrank ℝ E - 1)) := by
  rw [invFactorClassCount_cocyclicInvFactor_eq_cocyclicCountArith Λ hn hm,
    ArithmeticFunction.cocyclicCountArith_eq_div_radical_mul_sigma hn hm]
/-- Direct co-cyclic sublattice counting version of the radical-and-divisor-sum formula for
`1 ≤ Module.finrank ℝ E` and `m ≠ 0`. -/
theorem card_isCocyclic_eq_div_radical_mul_sigma (hn : 1 ≤ Module.finrank ℝ E) {m : ℕ}
    (hm : m ≠ 0) : Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} =
      (m / UniqueFactorizationMonoid.radical m) ^ (Module.finrank ℝ E - 1) *
        ArithmeticFunction.sigma 1
          (UniqueFactorizationMonoid.radical m ^ (Module.finrank ℝ E - 1)) := by
  rw [card_isCocyclic_index_eq,
    ArithmeticFunction.cocyclicCountArith_eq_div_radical_mul_sigma hn hm]
/-- Distinct-primes prime-factorization form of the radical-and-divisor-sum formula: for
`1 ≤ Module.finrank ℝ E` and `m = ∏ k : Fin l, p k ^ r k` with distinct primes `p` and
`∀ k, 1 ≤ r k`, the radical `∏ k, p k` divides `m` and `f(1, …, 1, m) =
(m / ∏ k, p k) ^ (finrank ℝ E - 1) * σ_1((∏ k, p k) ^ (finrank ℝ E - 1))`. -/
theorem invFactorClassCount_cocyclicInvFactor_distinctPrimes_eq_sigma
    (hn : 1 ≤ Module.finrank ℝ E) {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {r : Fin l → ℕ} (hr : ∀ k, 1 ≤ r k) {m : ℕ}
    (hm : m = ∏ k : Fin l, p k ^ r k) :
    (∏ k : Fin l, p k) ∣ m ∧
      invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) m) =
        (m / ∏ k : Fin l, p k) ^ (Module.finrank ℝ E - 1) *
          ArithmeticFunction.sigma 1 ((∏ k : Fin l, p k) ^ (Module.finrank ℝ E - 1)) := by
  have hm0 : m ≠ 0 := hm ▸ (Finset.prod_pos fun k _ ↦ pow_pos (hp k).pos (r k)).ne'
  have hdvd : (∏ k : Fin l, p k) ∣ m :=
    hm ▸ Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦ dvd_pow_self (p k) (by have := hr k; omega)
  have hrad : UniqueFactorizationMonoid.radical m = ∏ k : Fin l, p k := by
    rw [Nat.radical_eq_prod_primeFactors]
    have hpf : m.primeFactors = Finset.univ.image p := by
      ext q
      simp only [Nat.mem_primeFactors, ne_eq, hm0, not_false_eq_true, and_true, Finset.mem_image,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨hq, hqm⟩ ↦ ?_, fun ⟨k, hkq⟩ ↦
        hkq ▸ ⟨hp k, dvd_trans (Finset.dvd_prod_of_mem p (Finset.mem_univ k)) hdvd⟩⟩
      rw [hm] at hqm
      obtain ⟨k, _, hqk⟩ := Prime.exists_mem_finset_dvd hq.prime hqm
      exact ⟨k, (Nat.Prime.dvd_iff_eq (hp k) hq.ne_one).mp (hq.dvd_of_dvd_pow hqk)⟩
    rw [hpf, Finset.prod_image fun a _ b _ hab ↦ hinj hab]
  exact ⟨hdvd,
    by rw [invFactorClassCount_cocyclicInvFactor_eq_div_radical_mul_sigma Λ hn hm0, hrad]⟩
end LatticeGeneral
end MultiplicativeAndGeneral

/-! ## Prime-Power Dominance and Nguyen–Shparlinski Asymptotic Formula -/

section AsymptoticConnection

/-- The counting function `N_n(V)` of co-cyclic sublattices of `Λ` with index at most `V`. -/
noncomputable def cocyclicSublatticeCountLe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (V : ℝ) : ℕ :=
  Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V}
/-- Definitional equation unfolding `ZLattice.cocyclicSublatticeCountLe`. -/
theorem cocyclicSublatticeCountLe_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (V : ℝ) :
    cocyclicSublatticeCountLe Λ V =
      Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} := rfl

section ImplicitFiniteness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
private instance instFiniteIsCocyclicIndexEq (m : ℕ) :
    Finite {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} :=
  Finite.of_injective
    (fun S : {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} ↦
      (⟨S.1, S.2.2⟩ : {S : Sublattice Λ // S.index = m}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {S : Sublattice Λ // S.index = m} ↦ x.1) h)
private noncomputable def cocyclicIndexLeEquivSigma {V : ℝ} (hV : 0 ≤ V) :
    {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} ≃
      Σ m : Finset.Icc 1 ⌊V⌋₊, {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m.1} where
  toFun S := ⟨⟨S.1.index, Finset.mem_Icc.mpr ⟨S.1.index_pos, (Nat.le_floor_iff hV).mpr S.2.2⟩⟩,
    ⟨S.1, S.2.1, rfl⟩⟩
  invFun p :=
    ⟨p.2.1, p.2.2.1, by rw [p.2.2.2]; exact (Nat.le_floor_iff hV).mp (Finset.mem_Icc.mp p.1.2).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by rcases p with ⟨⟨m, hm⟩, ⟨S, hcyc, hidx⟩⟩; dsimp only at hidx; subst hidx; rfl
/-- Finiteness instance for `{S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V}`. -/
instance instFiniteIsCocyclicIndexLe (V : ℝ) :
    Finite {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} := by
  by_cases hV : 0 ≤ V
  · exact Finite.of_equiv _ (cocyclicIndexLeEquivSigma hV).symm
  · have : IsEmpty {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} :=
      ⟨fun S ↦ hV (le_trans (Nat.cast_nonneg _) S.2.2)⟩
    infer_instance
end ImplicitFiniteness

section FiniteDimAsymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- In dimension `2`, for prime `p` and `1 ≤ r`, `f(1, p ^ r) = p ^ r + p ^ (r - 1)`. -/
theorem invFactorClassCount_cocyclic_dim_two (hdim : Module.finrank ℝ E = 2) {p : ℕ}
    (hp : p.Prime) {r : ℕ} (hr : 1 ≤ r) :
    invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) (p ^ r)) =
      p ^ r + p ^ (r - 1) := by
  have h2 : QAnalogue.qInt p 2 = 1 + p := by simp [QAnalogue.qInt_succ]
  rw [invFactorClassCount_cocyclicInvFactor_prime_pow Λ (by omega) hp r,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), hdim,
    show (2 - 1) * (r - 1) = r - 1 by simp, h2]
  calc p ^ (r - 1) * (1 + p) = p ^ (r - 1) * p + p ^ (r - 1) := by ring
    _ = p ^ r + p ^ (r - 1) := by rw [← pow_succ, Nat.sub_add_cancel hr]
/-- For `1 ≤ Module.finrank ℝ E`, prime `p`, and `r : ℕ`, `(sublatticeCount Λ (p ^ r) : ℤ)` agrees
with evaluating `QAnalogue.polyQBinom ℤ (finrank ℝ E + r - 1) (finrank ℝ E - 1)` at `(p : ℤ)`. -/
theorem sublatticeCount_prime_pow_eq_eval_polyQBinom (hn : 1 ≤ Module.finrank ℝ E) {p : ℕ}
    (hp : p.Prime) (r : ℕ) : (sublatticeCount Λ (p ^ r) : ℤ) =
      (QAnalogue.polyQBinom ℤ (Module.finrank ℝ E + r - 1) (Module.finrank ℝ E - 1)).eval
        (p : ℤ) := by
  rw [sublatticeCount_prime_pow Λ hp r, primePowerSublatticeCount_eq_qBinom p hn r,
    QAnalogue.eval_polyQBinom]
  have hcast : ∀ m k : ℕ, ((QAnalogue.qBinom p m k : ℕ) : ℤ) = QAnalogue.qBinom (p : ℤ) m k := by
    intro m; induction m with
    | zero => intro k; cases k <;> simp
    | succ m ih =>
      intro k; cases k with | zero => simp | succ k => simp [QAnalogue.qBinom_succ_succ, ih]
  exact hcast _ _
/-- For `1 ≤ Module.finrank ℝ E` and any `r : ℕ`, `f(1, …, 1, p ^ r) / f_n(p ^ r) → 1` as
`p → ∞` through the prime numbers. -/
theorem tendsto_invFactorClassCount_cocyclic_div_sublatticeCount (hn : 1 ≤ Module.finrank ℝ E)
    (r : ℕ) : Tendsto (fun p : ℕ ↦
        (invFactorClassCount Λ (cocyclicInvFactor (Module.finrank ℝ E) (p ^ r)) : ℝ) /
          (sublatticeCount Λ (p ^ r) : ℝ)) (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) (𝓝 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun p hp ↦ hp)] with p hp
    have h0 := invFactorClassCount_cocyclicInvFactor_prime_pow Λ hn hp 0
    simp only [pow_zero, ↓reduceIte] at h0; rw [pow_zero, h0, sublatticeCount_one]; simp
  · rcases eq_or_lt_of_le hn with hn1 | hn2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun p hp ↦ hp)] with p hp
      have hr0 : r ≠ 0 := hr.ne'
      rw [invFactorClassCount_cocyclicInvFactor_prime_pow Λ hn hp r,
        sublatticeCount_prime_pow Λ hp r, ← hn1]; simp [hr0]
    · refine (tendsto_cocyclicPrimePow_div_primePowerSublatticeCount_primes hn2 hr).congr' ?_
      filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun p hp ↦ hp)] with p hp
      rw [invFactorClassCount_cocyclicInvFactor_prime_pow Λ hn hp r,
        sublatticeCount_prime_pow Λ hp r, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hr.ne']
/-- Direct co-cyclic sublattice version of
`tendsto_invFactorClassCount_cocyclic_div_sublatticeCount`. -/
theorem tendsto_card_isCocyclic_div_sublatticeCount (hn : 1 ≤ Module.finrank ℝ E) (r : ℕ) :
    Tendsto (fun p : ℕ ↦ (Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = p ^ r} : ℝ) /
      (sublatticeCount Λ (p ^ r) : ℝ)) (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) (𝓝 1) := by
  simp_rw [card_isCocyclic_eq_invFactorClassCount Λ hn]
  exact tendsto_invFactorClassCount_cocyclic_div_sublatticeCount Λ hn r
/-- There are only finitely many co-cyclic sublattices of `Λ` of index at most `V`. -/
theorem finite_isCocyclic_index_le (V : ℝ) :
    Finite {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} := inferInstance
/-- For every `V : ℝ`, the number of co-cyclic sublattices of `Λ` of index at most `V` equals the
sum over `m ∈ Finset.Icc 1 ⌊V⌋₊` of the number of co-cyclic sublattices of index `m`. -/
theorem card_isCocyclic_index_le_eq_sum (V : ℝ) :
    Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} =
      ∑ m ∈ Finset.Icc 1 ⌊V⌋₊, Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m} := by
  by_cases hV : 0 ≤ V
  · rw [Nat.card_congr (cocyclicIndexLeEquivSigma hV), Nat.card_sigma]
    exact Finset.sum_coe_sort (Finset.Icc 1 ⌊V⌋₊) fun m ↦
      Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ S.index = m}
  · push Not at hV
    have : IsEmpty {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} :=
      ⟨fun S ↦ (lt_of_lt_of_le hV (Nat.cast_nonneg S.1.index)).not_ge S.2.2⟩
    rw [Nat.floor_of_nonpos hV.le, Nat.card_of_isEmpty]; simp
/-- For every `V : ℝ`, `cocyclicSublatticeCountLe Λ V` equals the summatory function
`∑ m ∈ Finset.Icc 1 ⌊V⌋₊, ArithmeticFunction.cocyclicCountArith (Module.finrank ℝ E) m`. -/
theorem cocyclicSublatticeCountLe_eq_sum_cocyclicCountArith (V : ℝ) :
    cocyclicSublatticeCountLe Λ V =
      ∑ m ∈ Finset.Icc 1 ⌊V⌋₊, ArithmeticFunction.cocyclicCountArith (Module.finrank ℝ E) m := by
  rw [cocyclicSublatticeCountLe_def, card_isCocyclic_index_le_eq_sum]
  exact Finset.sum_congr rfl fun m _ ↦ card_isCocyclic_index_eq Λ m
/-- Nguyen–Shparlinski asymptotic formula directly for co-cyclic sublattices of a full Euclidean
lattice `Λ`: for `1 ≤ Module.finrank ℝ E` and every `ε > 0`,
`Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} - (ϑ_n / n) * V ^ n =
O(V ^ (n - 1 + ε))` as `V → ∞`. -/
theorem isBigO_card_isCocyclic_index_le_sub (hn : 1 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    Asymptotics.IsBigO atTop (fun V : ℝ ↦
        (Nat.card {S : Sublattice Λ // S.IsCocyclic ∧ (S.index : ℝ) ≤ V} : ℝ) -
          (nguyenShparlinskiConst (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
            V ^ Module.finrank ℝ E)
      (fun V : ℝ ↦ V ^ ((Module.finrank ℝ E : ℝ) - 1 + ε)) :=
  (isBigO_sum_cocyclicCountArith_sub hn hε).congr_left fun V ↦ by
    simp_rw [← card_isCocyclic_index_eq Λ]; rw [← Nat.cast_sum, ← card_isCocyclic_index_le_eq_sum]
/-- `cocyclicSublatticeCountLe` formulation of `isBigO_card_isCocyclic_index_le_sub`. -/
theorem isBigO_cocyclicSublatticeCountLe_sub (hn : 1 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    Asymptotics.IsBigO atTop (fun V : ℝ ↦
        (cocyclicSublatticeCountLe Λ V : ℝ) -
          (nguyenShparlinskiConst (Module.finrank ℝ E) / (Module.finrank ℝ E : ℝ)) *
            V ^ Module.finrank ℝ E)
      (fun V : ℝ ↦ V ^ ((Module.finrank ℝ E : ℝ) - 1 + ε)) :=
  isBigO_card_isCocyclic_index_le_sub Λ hn hε
end FiniteDimAsymptotics
end AsymptoticConnection
end ZLattice
end Papers.arxiv_2310_12519
