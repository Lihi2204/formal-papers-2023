module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dunkl symplectic algebra
   in generalized Calogero models", arXiv:2306.17677 (v1), https://arxiv.org/abs/2306.17677,
   DOI: https://doi.org/10.1088/1751-8121/adaf85. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Finset.NoncommProd
public import Papers.arxiv_2306_17677.ConfigFunctions
public import Papers.arxiv_2306_17677.FormalAdjoint

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dunkl Operators, Generalized Calogero Hamiltonian, and Fock States

Formalizes Section 1 of `arXiv:2306.17677v1` (L234–442, Eqs. `\eqref{Hgen}`–`\eqref{A1}`):
Dunkl operators `\nabla_i`, covariant momenta `\pi_i`, exchange matrix `S_{ij}` and sum `S`,
commutators `[\nabla_i, \nabla_j] = 0` and `[\nabla_i, x_j] = S_{ij}`, generalized Calogero
Hamiltonian `H`, ladder operators `a_i^\pm`, `A^\pm`, `A_l^\pm`, ground state `|0\rangle`,
Fock states `|{\bf n}\rangle` and `|{\bf k}\rangle_{\mathrm{sym}}`, and the Case-1 repair
of Eq. `\eqref{A1}` at L435.

## Main declarations

- `Papers.arxiv_2306_17677.dunklOp`, `Papers.arxiv_2306_17677.dunklMomentum`:
  rational Dunkl operator `\nabla_i` and covariant momentum `\pi_i`.
- `Papers.arxiv_2306_17677.exchangeMat`, `Papers.arxiv_2306_17677.exchangeSum`:
  particle-exchange matrix `S_{ij}` and permutation-invariant total exchange `S`.
- `Papers.arxiv_2306_17677.calogeroHam`, `Papers.arxiv_2306_17677.calogeroPotentialHam`,
  `Papers.arxiv_2306_17677.calogeroHam_eq_potential`: generalized Calogero Hamiltonian and its
  bosonic/fermionic reductions (`calogeroHam_apply_of_symm`, `calogeroHam_apply_of_antiSymm`).
- `Papers.arxiv_2306_17677.annihilOp`, `Papers.arxiv_2306_17677.createOp`,
  `Papers.arxiv_2306_17677.comAnnihilOp`, `Papers.arxiv_2306_17677.comCreateOp`,
  `Papers.arxiv_2306_17677.powerSumAnnihil`, `Papers.arxiv_2306_17677.powerSumCreate`:
  Dunkl oscillator ladder operators and symmetric power-sum modes.
- `Papers.arxiv_2306_17677.groundEnergy`, `Papers.arxiv_2306_17677.groundState`,
  `Papers.arxiv_2306_17677.fockState`, `Papers.arxiv_2306_17677.symFockState`:
  ground state and Fock eigenstates.
- `Papers.arxiv_2306_17677.powerSumAnnihil_one_symFockState`,
  `Papers.arxiv_2306_17677.erratum_L435_A1_disproof`: Case-1 repair and disproof of L435.

## Source correspondence

- `main.tex`, Section 1 (L234–442, `\eqref{Hgen}`–`\eqref{A1}`).

## Formalization notes

- `main.tex:430-436` (`\eqref{A1}`, L435): literal `1 \cdot k_1` in the `l = 1` term of
  `A_1^- |{\bf k}\rangle_{\mathrm{sym}}` should be `N k_1` (disproved in
  `erratum_L435_A1_disproof` for `N ≥ 2` and repaired in `powerSumAnnihil_one_symFockState`).
- `main.tex:321-323` (`\eqref{com-apm}`): printed `[a_j, a_j] = [a_j^+, a_j^+] = 0` denotes
  all index pairs `i, j`; proved generally in `annihilOp_comm_annihilOp` and
  `createOp_comm_createOp`.
-/

noncomputable section

public section

namespace Papers.arxiv_2306_17677

section AlgebraicHelpers

private def orderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p ↦ p.1 < p.2
private lemma sum_erase_eq_ite {N : ℕ} {M : Type*} [AddCommMonoid M] (s : Finset (Fin N))
    (i : Fin N) (hi : i ∈ s) (f : Fin N → M) :
    ∑ j ∈ s.erase i, f j = ∑ j ∈ s, if j = i then 0 else f j := by
  rw [← Finset.add_sum_erase s (fun j ↦ if j = i then 0 else f j) hi]
  simpa using Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
private lemma sum_erase_perm {N : ℕ} {M : Type*} [AddCommGroup M] (σ : Equiv.Perm (Fin N))
    (i : Fin N) (f : Fin N → M) :
    ∑ j ∈ Finset.univ.erase i, f (σ j) = ∑ j ∈ Finset.univ.erase (σ i), f j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Equiv.sum_comp σ f]
private lemma sum_erase_eq_sum_pairs {N : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Fin N → Fin N → M) : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ p ∈ orderedPairs N, F p.1 p.2 + ∑ p ∈ orderedPairs N, F p.2 p.1 := by
  have hr (i : Fin N) : ∑ j ∈ Finset.univ.erase i, F i j =
      (∑ j : Fin N, if i < j then F i j else 0) + ∑ j : Fin N, if j < i then F i j else 0 := by
    rw [← Finset.sum_add_distrib, sum_erase_eq_ite Finset.univ i (Finset.mem_univ i)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rcases lt_trichotomy i j with h | rfl | h <;>
        [simp [h, h.ne', h.asymm]; simp; simp [h, h.ne, h.asymm]]
  simp_rw [hr, Finset.sum_add_distrib, orderedPairs, Finset.sum_filter,
    ← Finset.univ_product_univ, Finset.sum_product]; congr 1; exact Finset.sum_comm
private lemma sum_erase_eq_two_nsmul_orderedPairs {N : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Fin N → Fin N → M) (hF : ∀ i j, F j i = F i j) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) = 2 • ∑ p ∈ orderedPairs N, F p.1 p.2 := by
  rw [sum_erase_eq_sum_pairs, two_nsmul]; congr 1; exact Finset.sum_congr rfl fun p _ ↦ hF p.1 p.2
private lemma natCast_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    {n : ℕ} (hn : n ≠ 0) : (n : K) ≠ 0 :=
  fun h ↦ hn (Nat.cast_injective ((RingHom.injective (algebraMap ℝ K)) (by simpa using h)))
private lemma two_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (2 : K) ≠ 0 := by simpa using natCast_ne_zero_K K (by decide : 2 ≠ 0)
private lemma sum_erase_eq_zero_of_skew {N : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin N → Fin N → M) (hF : ∀ i j, F j i = -F i j) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) = 0 := by
  rw [sum_erase_eq_sum_pairs, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [hF p.1 p.2, add_neg_cancel]
private lemma card_orderedPairs (N : ℕ) : 2 * (orderedPairs N).card = N * (N - 1) := by
  simpa [Finset.card_erase_of_mem (Finset.mem_univ _)] using
    (sum_erase_eq_two_nsmul_orderedPairs (fun _ _ : Fin N ↦ (1 : ℕ)) fun _ _ ↦ rfl).symm
private lemma sum_orderedPairs_ite {N : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin N)
    (F G : Fin N → Fin N → M) (hFG : ∀ k, i ≠ k → G k i = F i k) : (∑ p ∈ orderedPairs N,
      if i = p.1 then F p.1 p.2 else if i = p.2 then G p.1 p.2 else 0) =
      ∑ k ∈ Finset.univ.erase i, F i k := by
  have hs := sum_erase_eq_sum_pairs (fun a b : Fin N ↦ if a = i then F i b else (0 : M))
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
    (fun h ↦ absurd (Finset.mem_univ i) h), ← Finset.sum_add_distrib] at hs
  simp only [↓reduceIte] at hs; refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans hs.symm
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  by_cases h1 : i = p.1
  · subst h1; simp [hlt.ne']
  · by_cases h2 : i = p.2
    · subst h2; simp [h1, Ne.symm h1, hFG p.1 h1]
    · simp [h1, Ne.symm h1, h2, Ne.symm h2]

section OpHelpers
variable {N : ℕ}
private lemma invDiffFun_cycle_sum (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    invDiffFun K a b * invDiffFun K b c + invDiffFun K b c * invDiffFun K c a +
      invDiffFun K c a * invDiffFun K a b = 0 := by
  ext x; simp only [add_apply, mul_apply, map_sub, zero_apply, invDiffFun_apply_of_ne K hab,
    invDiffFun_apply_of_ne K hbc, invDiffFun_apply_of_ne K hac.symm]
  have hne {u v : Fin N} (huv : u ≠ v) : algebraMap ℝ K (x.1 u) - algebraMap ℝ K (x.1 v) ≠ 0 :=
    fun h ↦ sub_ne_zero_of_mem_configSpace x.2 huv
      ((RingHom.injective (algebraMap ℝ K)) (by simpa [map_sub] using h))
  field_simp [hne hab, hne hbc, hne hac.symm]; ring
private lemma algebraMap_inv_sqrt_two_sq (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    algebraMap ℝ K (Real.sqrt 2)⁻¹ * algebraMap ℝ K (Real.sqrt 2)⁻¹ = (1 / 2 : K) := by
  rw [← map_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div, map_inv₀, map_ofNat]
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma swapOp_eq_permOp (i j : Fin N) : swapOp K i j = permOp K (Equiv.swap i j) := by
  ext f x; simp [swapOp_apply, permOp_apply]
private lemma permOp_mul_coordMulOp (σ : Equiv.Perm (Fin N)) (k : Fin N) : permOp K σ *
    coordMulOp K k = coordMulOp K (σ k) * permOp K σ := by ext f x; simp [mul_apply_eq_comp]
private lemma swapOp_mul_coordMulOp (i j k : Fin N) : swapOp K i j * coordMulOp K k =
    coordMulOp K (Equiv.swap i j k) * swapOp K i j :=
  swapOp_eq_permOp (K := K) i j ▸ permOp_mul_coordMulOp (Equiv.swap i j) k
private lemma permOp_mul_invDiffMulOp (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    permOp K σ * invDiffMulOp K i j = invDiffMulOp K (σ i) (σ j) * permOp K σ := by
  ext f; simp only [mul_apply_eq_comp, invDiffMulOp_apply, permOp_mul_apply, permOp_invDiffFun]
private lemma permOp_mul_swapOp (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    permOp K σ * swapOp K i j = swapOp K (σ i) (σ j) * permOp K σ := by
  simp only [swapOp_eq_permOp, ← permOp_mul]; congr 1; ext m; simp [Equiv.swap_apply_def,
    σ.injective.eq_iff]; split_ifs <;> rfl
private lemma invDiffMulOp_mul_coord_sub {a b : Fin N} (hab : a ≠ b) :
    invDiffMulOp K a b * (coordMulOp K a - coordMulOp K b) = (1 : ConfigOp N K) := by
  ext f; simp only [mul_apply_eq_comp, invDiffMulOp_apply, LinearMap.sub_apply, coordMulOp_apply,
    one_apply_eq_self, ← sub_mul, ← mul_assoc]
  rw [mul_comm (invDiffFun K a b), coord_sub_mul_invDiffFun K hab, one_mul]
private lemma swapOp_cycle_mul {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swapOp K a b * swapOp K b c = swapOp K b c * swapOp K c a := by
  simp only [swapOp_eq_permOp, ← permOp_mul]; congr 1; ext m; simp only [Equiv.Perm.mul_apply,
    Equiv.swap_apply_def]; split_ifs <;> simp_all
private lemma swapOp_mul_comm_disjoint {i j a b : Fin N} (hij : i ≠ j) (hib : i ≠ b)
    (haj : a ≠ j) (hab : a ≠ b) : swapOp K i a * swapOp K j b = swapOp K j b * swapOp K i a := by
  simp only [swapOp_eq_permOp, ← permOp_mul]; congr 1; ext m; simp only [Equiv.Perm.mul_apply,
    Equiv.swap_apply_def]; split_ifs <;> simp_all
private lemma partialDerivOp_swapOp {i j a : Fin N} (f : SmoothConfigFun N K) :
    partialDerivOp a (swapOp K i j f) = swapOp K i j (partialDerivOp (Equiv.swap i j a) f) := by
  simpa [mul_apply_eq_comp] using
    (DFunLike.congr_fun (swapOp_mul_partialDerivOp K i j (Equiv.swap i j a)) f).symm
end OpHelpers

section LieHelpers
variable {A : Type*} [Ring A]
private lemma ring_add_lie (x y z : A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_add (x y z : A) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_sub_lie (x y z : A) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_smul_lie {K : Type*} [CommRing K] [Algebra K A] (c : K) (x y : A) :
    ⁅c • x, y⁆ = c • ⁅x, y⁆ := by simp [Ring.lie_def, smul_sub]
private lemma ring_lie_smul {K : Type*} [CommRing K] [Algebra K A] (c : K) (x y : A) :
    ⁅x, c • y⁆ = c • ⁅x, y⁆ := by simp [Ring.lie_def, smul_sub]
private lemma ring_lie_skew (x y : A) : -⁅y, x⁆ = ⁅x, y⁆ := by simp only [Ring.lie_def]; abel
private lemma ring_lie_one (x : A) : ⁅(1 : A), x⁆ = 0 := by simp [Ring.lie_def]
private lemma ring_mul_lie (x y z : A) : ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_mul (x y z : A) : ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma sum_lie {ι : Type*} (s : Finset ι) (f : ι → A) (b : A) :
    ⁅∑ i ∈ s, f i, b⁆ = ∑ i ∈ s, ⁅f i, b⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
private lemma lie_sum {ι : Type*} (a : A) (s : Finset ι) (f : ι → A) :
    ⁅a, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, f i⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
private lemma lie_pow_of_lie_eq_smul {K : Type*} [CommRing K] [Algebra K A]
    {H X : A} {c : K} (h : ⁅H, X⁆ = c • X) : ∀ n : ℕ, ⁅H, X ^ n⁆ = ((n : K) * c) • X ^ n
  | 0 => by simp [Ring.lie_def]
  | n + 1 => by
    rw [pow_succ', ring_lie_mul, lie_pow_of_lie_eq_smul h n, h, smul_mul_assoc, mul_smul_comm,
      ← pow_succ', ← add_smul, Nat.cast_add, Nat.cast_one]; congr 1; ring
private lemma lie_pow_of_commute {K : Type*} [CommRing K] [Algebra K A] {X Y D : A}
    (hXY : ⁅X, Y⁆ = D) (hDY : Commute D Y) :
    ∀ n : ℕ, ⁅X, Y ^ n⁆ = (n : K) • (D * Y ^ (n - 1))
  | 0 => by simp [Ring.lie_def]
  | 1 => by simp [hXY]
  | n + 2 => by
    rw [pow_succ', ring_lie_mul, lie_pow_of_commute (K := K) hXY hDY (n + 1), hXY, mul_smul_comm,
      ← mul_assoc, ← hDY.eq, mul_assoc, Nat.add_sub_cancel, ← pow_succ', Nat.succ_sub_one]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, Nat.cast_smul_eq_nsmul,
      two_nsmul]; abel
private lemma lie_noncommProd_smul {ι K : Type*} [CommRing K] [Algebra K A] (s : Finset ι) (H : A)
    (B : ι → A) (hcomm : (s : Set ι).Pairwise fun i j ↦ Commute (B i) (B j))
    (c : ι → K) (hlie : ∀ i ∈ s, ⁅H, B i⁆ = c i • B i) :
    ⁅H, s.noncommProd B hcomm⁆ = (∑ i ∈ s, c i) • s.noncommProd B hcomm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Ring.lie_def]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ring_lie_mul, hlie a
      (Finset.mem_insert_self a s), ih _ fun i hi ↦ hlie i (Finset.mem_insert_of_mem hi),
      smul_mul_assoc, mul_smul_comm, ← add_smul, Finset.sum_insert ha]
private lemma lie_noncommProd_deriv {ι : Type*} [DecidableEq ι] (s : Finset ι) (X : A)
    (B D : ι → A) (hcomm : (s : Set ι).Pairwise fun i j ↦ Commute (B i) (B j))
    (hDB : ∀ i ∈ s, ∀ j ∈ s, Commute (D i) (B j)) (hlie : ∀ i ∈ s, ⁅X, B i⁆ = D i) :
    ⁅X, s.noncommProd B hcomm⁆ = ∑ i ∈ s, D i *
      (s.erase i).noncommProd B (hcomm.mono (Finset.erase_subset i s)) := by
  induction s using Finset.induction with
  | empty => simp [Ring.lie_def]
  | insert a s ha ih =>
    have hm {i} (hi : i ∈ s) := Finset.mem_insert_of_mem (b := a) hi
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ring_lie_mul, hlie a
      (Finset.mem_insert_self a s), ih _ (fun i hi j hj ↦ hDB i (hm hi) j (hm hj))
      (fun i hi ↦ hlie i (hm hi)), Finset.mul_sum, Finset.sum_insert ha]
    refine congrArg₂ (· + ·) (congrArg _ (Finset.noncommProd_congr
      (Finset.erase_insert ha).symm (fun _ _ ↦ rfl) _)) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [← mul_assoc, (hDB i (hm hi) a (Finset.mem_insert_self a s)).symm.eq, mul_assoc]
    exact congrArg (D i * ·) ((Finset.noncommProd_insert_of_notMem (s.erase i) a B
      (Finset.erase_insert_of_ne hia.symm ▸ hcomm.mono (Finset.erase_subset i (insert a s)))
      (fun h ↦ ha (Finset.mem_of_mem_erase h))).symm.trans (Finset.noncommProd_congr
      (Finset.erase_insert_of_ne hia.symm).symm (fun _ _ ↦ rfl) _))
end LieHelpers

end AlgebraicHelpers

section DunklAndExchange

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
private def invSwap (a b : Fin N) : ConfigOp N K := invDiffMulOp K a b * swapOp K a b
private def dunklExchangePart (i : Fin N) : ConfigOp N K :=
  ∑ j ∈ Finset.univ.erase i, invSwap K i j
/-- The `i`-th rational Dunkl operator `\nabla_i`. -/
def dunklOp (g : K) (i : Fin N) : ConfigOp N K := partialDerivOp i - g • dunklExchangePart K i
/-- Covariant Dunkl momentum `\pi_i = -\imath \nabla_i`. -/
def dunklMomentum {N : ℕ} (g : ℂ) (i : Fin N) : ConfigOp N ℂ := -Complex.I • dunklOp ℂ g i
/-- Particle-exchange matrix `S_{ij}`. -/
def exchangeMat (g : K) (i j : Fin N) : ConfigOp N K :=
  if i = j then 1 + g • ∑ k ∈ Finset.univ.erase i, swapOp K i k else -g • swapOp K i j
/-- Permutation-invariant total exchange sum `S = \sum_{i < j} S_{ij}`. -/
def exchangeSum (g : K) : ConfigOp N K := ∑ p ∈ orderedPairs N, exchangeMat K g p.1 p.2
variable {K}

private lemma invSwap_mul (a b c d : Fin N) : invSwap K a b * invSwap K c d =
    mulOp (invDiffFun K a b * invDiffFun K (Equiv.swap a b c) (Equiv.swap a b d)) *
      (swapOp K a b * swapOp K c d) := by
  ext f x; simp only [invSwap, mul_apply_eq_comp, invDiffMulOp_apply, mulOp_apply,
    mul_apply, swapOp_mul_apply, swapOp_invDiffFun, mul_assoc]
theorem dunklOp_def (g : K) (i : Fin N) : dunklOp K g i =
    partialDerivOp i - g • ∑ j ∈ Finset.univ.erase i, invDiffMulOp K i j * swapOp K i j := by rfl
@[simp] theorem dunklOp_apply (g : K) (i : Fin N) (f : SmoothConfigFun N K) : dunklOp K g i f =
    partialDerivOp i f - g • ∑ j ∈ Finset.univ.erase i, invDiffFun K i j * swapOp K i j f := by
  simp [dunklOp_def]
theorem dunklMomentum_def (g : ℂ) (i : Fin N) :
    dunklMomentum (N := N) g i = -Complex.I • dunklOp ℂ g i := by rfl
@[simp] theorem dunklMomentum_apply (g : ℂ) (i : Fin N) (f : SmoothConfigFun N ℂ) :
    dunklMomentum g i f = -Complex.I • dunklOp ℂ g i f := by rfl
theorem exchangeMat_def (g : K) (i j : Fin N) : exchangeMat K g i j = if i = j then
    1 + g • ∑ k ∈ Finset.univ.erase i, swapOp K i k else -g • swapOp K i j := by rfl
@[simp] theorem exchangeMat_self (g : K) (i : Fin N) :
    exchangeMat K g i i = 1 + g • ∑ k ∈ Finset.univ.erase i, swapOp K i k := by
  simp [exchangeMat_def]
theorem exchangeMat_of_ne (g : K) {i j : Fin N} (hij : i ≠ j) :
    exchangeMat K g i j = -g • swapOp K i j := by simp [exchangeMat_def, hij]
/-- Symmetry `S_{ji} = S_{ij}` of the exchange matrix. -/
theorem exchangeMat_symm (g : K) (i j : Fin N) : exchangeMat K g j i = exchangeMat K g i j := by
  rcases eq_or_ne i j with rfl | hij; · rfl
  rw [exchangeMat_of_ne g hij, exchangeMat_of_ne g hij.symm, swapOp_comm]
/-- Row stochasticity `\sum_j S_{ij} = 1` of the exchange matrix. -/
theorem sum_exchangeMat_row (g : K) (i : Fin N) : ∑ j : Fin N, exchangeMat K g i j = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMat_self,
    Finset.sum_congr rfl fun j hj ↦ exchangeMat_of_ne g (Ne.symm (Finset.mem_erase.mp hj).1)]
  simp_rw [neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, add_neg_cancel_right]
/-- Column stochasticity `\sum_i S_{ij} = 1` of the exchange matrix. -/
theorem sum_exchangeMat_col (g : K) (j : Fin N) : ∑ i : Fin N, exchangeMat K g i j = 1 := by
  simpa only [exchangeMat_symm g _ j] using sum_exchangeMat_row g j
theorem exchangeSum_def {N : ℕ} (g : K) : exchangeSum (N := N) K g =
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
      exchangeMat K g p.1 p.2 := by rfl
/-- Explicit transposition-sum formula `S = -g \sum_{i < j} s_{ij}`. -/
theorem exchangeSum_eq {N : ℕ} (g : K) : exchangeSum (N := N) K g =
    -g • ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
      swapOp K p.1 p.2 := by
  rw [exchangeSum_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p hp ↦ exchangeMat_of_ne g (ne_of_lt (Finset.mem_filter.mp hp).2)
private lemma sum_swapOp_eq :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, swapOp K i j) =
      (2 : K) • ∑ p ∈ orderedPairs N, swapOp K p.1 p.2 := by
  rw [sum_erase_eq_two_nsmul_orderedPairs (fun i j : Fin N ↦ swapOp K i j)
    (fun i j ↦ swapOp_comm K j i), ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]
/-- Trace identity `\sum_i S_{ii} = N - 2 S` for the diagonal exchange operators. -/
theorem sum_exchangeMat_self {N : ℕ} (g : K) : ∑ i : Fin N, exchangeMat K g i i =
    (N : K) • (1 : ConfigOp N K) - (2 : K) • exchangeSum (N := N) K g := by
  simp_rw [exchangeMat_self, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul K, sum_swapOp_eq (K := K), exchangeSum_eq,
    orderedPairs, smul_smul, mul_neg, neg_smul, sub_neg_eq_add, mul_comm g 2]
/-- Center-of-mass reduction `\sum_i \nabla_i = \sum_i \partial_i`. -/
theorem sum_dunklOp {N : ℕ} (g : K) :
    ∑ i : Fin N, dunklOp K g i = ∑ i : Fin N, partialDerivOp i := by
  have h0 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, invDiffMulOp K i j * swapOp K i j = 0 :=
    sum_erase_eq_zero_of_skew _ fun i j ↦ by rw [invDiffMulOp_swap K, swapOp_comm K, neg_mul]
  simp_rw [dunklOp_def, Finset.sum_sub_distrib, ← Finset.smul_sum, h0, smul_zero, sub_zero]
/-- Permutation equivariance `P_\sigma \nabla_i = \nabla_{\sigma i} P_\sigma`. -/
theorem permOp_mul_dunklOp (σ : Equiv.Perm (Fin N)) (g : K) (i : Fin N) :
    permOp K σ * dunklOp K g i = dunklOp K g (σ i) * permOp K σ := by
  rw [dunklOp_def, dunklOp_def, mul_sub, sub_mul, permOp_mul_partialDerivOp, mul_smul_comm,
    smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, permOp_mul_invDiffMulOp, mul_assoc, permOp_mul_swapOp, ← mul_assoc]]
  congr 2; exact sum_erase_perm σ i fun j ↦ invDiffMulOp K (σ i) j * swapOp K (σ i) j * permOp K σ
/-- Swap equivariance `s_{ab} \nabla_i = \nabla_{s_{ab}(i)} s_{ab}`. -/
theorem swapOp_mul_dunklOp (a b : Fin N) (g : K) (i : Fin N) :
    swapOp K a b * dunklOp K g i = dunklOp K g (Equiv.swap a b i) * swapOp K a b :=
  swapOp_eq_permOp (K := K) a b ▸ permOp_mul_dunklOp (Equiv.swap a b) g i
/-- Permutation equivariance `P_\sigma S_{ij} = S_{\sigma i, \sigma j} P_\sigma`. -/
theorem permOp_mul_exchangeMat (σ : Equiv.Perm (Fin N)) (g : K) (i j : Fin N) :
    permOp K σ * exchangeMat K g i j = exchangeMat K g (σ i) (σ j) * permOp K σ := by
  rcases eq_or_ne i j with rfl | hij
  · rw [exchangeMat_self, exchangeMat_self, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun k _ ↦
        permOp_mul_swapOp σ i k]
    congr 2; exact sum_erase_perm σ i fun k ↦ swapOp K (σ i) k * permOp K σ
  · rw [exchangeMat_of_ne g hij, exchangeMat_of_ne g (σ.injective.ne hij), mul_smul_comm,
      smul_mul_assoc, permOp_mul_swapOp]
/-- Swap equivariance `s_{ab} S_{ij} = S_{s_{ab}(i), s_{ab}(j)} s_{ab}`. -/
theorem swapOp_mul_exchangeMat (a b : Fin N) (g : K) (i j : Fin N) :
    swapOp K a b * exchangeMat K g i j =
      exchangeMat K g (Equiv.swap a b i) (Equiv.swap a b j) * swapOp K a b :=
  swapOp_eq_permOp (K := K) a b ▸ permOp_mul_exchangeMat (Equiv.swap a b) g i j
/-- Permutation invariance `[P_\sigma, S] = 0` of the total exchange sum. -/
theorem permOp_comm_exchangeSum (σ : Equiv.Perm (Fin N)) (g : K) :
    ⁅permOp K σ, exchangeSum (N := N) K g⁆ = 0 := by
  rw [Ring.lie_def, exchangeSum_eq, ← orderedPairs, mul_smul_comm, smul_mul_assoc, sub_eq_zero]
  congr 1; refine smul_right_injective _ (two_ne_zero_K K) ?_; dsimp only
  rw [← mul_smul_comm, ← smul_mul_assoc, ← sum_swapOp_eq (K := K), Finset.mul_sum,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, permOp_mul_swapOp]
  rw [Finset.sum_congr rfl fun i _ ↦ sum_erase_perm σ i fun j ↦ swapOp K (σ i) j * permOp K σ]
  exact Equiv.sum_comp σ fun i ↦ ∑ j ∈ Finset.univ.erase i, swapOp K i j * permOp K σ
/-- Transposition invariance `[s_{ij}, S] = 0` of the total exchange sum. -/
theorem swapOp_comm_exchangeSum (i j : Fin N) (g : K) :
    ⁅swapOp K i j, exchangeSum (N := N) K g⁆ = 0 :=
  swapOp_eq_permOp (K := K) i j ▸ permOp_comm_exchangeSum (Equiv.swap i j) g
/-- Centrality `[S, S_{ij}] = 0` of the total exchange sum against `S_{ij}`. -/
theorem exchangeSum_comm_exchangeMat (g : K) (i j : Fin N) :
    ⁅exchangeSum (N := N) K g, exchangeMat K g i j⁆ = 0 := by
  have hcomm (a b : Fin N) := (sub_eq_zero.mp (swapOp_comm_exchangeSum (K := K) a b g)).symm
  rw [Ring.lie_def, sub_eq_zero]; rcases eq_or_ne i j with rfl | hij
  · rw [exchangeMat_self, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      Finset.mul_sum, Finset.sum_mul]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ hcomm i k
  · rw [exchangeMat_of_ne g hij, mul_smul_comm, smul_mul_assoc, hcomm i j]

private lemma partialDerivOp_mul_dunklExchangePart_add {i j : Fin N} (hij : i ≠ j) :
    partialDerivOp i * dunklExchangePart K j + dunklExchangePart K i * partialDerivOp j =
      partialDerivOp j * dunklExchangePart K i + dunklExchangePart K j * partialDerivOp i := by
  have expand (a b : Fin N) (hab : a ≠ b) :
      partialDerivOp a * dunklExchangePart K b + dunklExchangePart K a * partialDerivOp b =
        mulOp (invDiffFun K a b ^ 2) * swapOp K a b + ∑ k ∈ (Finset.univ.erase a).erase b,
          (invSwap K b k * partialDerivOp a + invSwap K a k * partialDerivOp b) := by
    ext f; simp only [LinearMap.add_apply, mul_apply_eq_comp, dunklExchangePart, invSwap,
      LinearMap.sum_apply, invDiffMulOp_apply, mulOp_apply]
    have hsum : ∑ k ∈ (Finset.univ.erase a).erase b, partialDerivOp a
        (invDiffFun K b k * swapOp K b k f) = ∑ k ∈ (Finset.univ.erase a).erase b,
          invDiffFun K b k * swapOp K b k (partialDerivOp a f) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp only [Finset.mem_erase] at hk
        rw [partialDerivOp_mul, partialDerivOp_invDiffFun a b k hk.1.symm, partialDerivOp_swapOp,
          Equiv.swap_apply_of_ne_of_ne hab hk.2.1.symm]; simp [hab, hk.2.1.symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      map_add, map_sum, partialDerivOp_mul, partialDerivOp_invDiffFun a b a hab.symm,
      partialDerivOp_swapOp, Equiv.swap_apply_right, swapOp_comm K b a, Finset.erase_right_comm,
      hsum, Finset.sum_add_distrib, invDiffFun_swap K a b, neg_sq]
    simp only [hab, ↓reduceIte, one_smul]; rw [neg_mul]; abel_nf
  rw [expand i j hij, expand j i hij.symm, Finset.erase_right_comm, invDiffFun_swap K i j,
    neg_sq, swapOp_comm K i j]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ add_comm _ _)

private lemma dunklExchangePart_mul_comm {i j : Fin N} (hij : i ≠ j) :
    dunklExchangePart K i * dunklExchangePart K j =
      dunklExchangePart K j * dunklExchangePart K i := by
  let U := (Finset.univ.erase i).erase j
  have expand (a b : Fin N) (hab : a ≠ b) : dunklExchangePart K a * dunklExchangePart K b =
      mulOp (invDiffFun K a b ^ 2) + ∑ k ∈ (Finset.univ.erase a).erase b, (invSwap K a b *
        invSwap K b k + invSwap K a k * invSwap K b a + invSwap K a k * invSwap K b k) +
      ∑ c ∈ (Finset.univ.erase a).erase b, ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
        invSwap K a c * invSwap K b d := by
    rw [dunklExchangePart, dunklExchangePart,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩), add_mul,
      mul_add, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.erase_right_comm]
    simp_rw [Finset.mul_sum]; rw [show invSwap K a b * invSwap K b a =
      mulOp (invDiffFun K a b ^ 2) by simp [invSwap_mul, swapOp_comm K b a, pow_two],
      Finset.sum_congr rfl fun c hc ↦ (Finset.add_sum_erase _ _ hc).symm]
    simp_rw [Finset.sum_add_distrib]; abel
  have hdbl : ∑ c ∈ U, ∑ d ∈ U.erase c, invSwap K i c * invSwap K j d =
      ∑ c ∈ U, ∑ d ∈ U.erase c, invSwap K j c * invSwap K i d := by
    rw [Finset.sum_congr rfl fun c hc ↦ sum_erase_eq_ite U c hc _, Finset.sum_congr rfl fun c hc ↦
      sum_erase_eq_ite U c hc _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    rcases eq_or_ne c d with rfl | hcd; · simp
    simp only [U, Finset.mem_erase] at hc hd
    simp only [hcd, hcd.symm, ↓reduceIte, invSwap_mul, mul_comm (invDiffFun K i d),
      Equiv.swap_apply_of_ne_of_ne hij.symm hd.1.symm, Equiv.swap_apply_of_ne_of_ne hc.2.1 hcd,
      Equiv.swap_apply_of_ne_of_ne hij hc.2.1.symm, Equiv.swap_apply_of_ne_of_ne hd.1 hcd.symm,
      swapOp_mul_comm_disjoint hij hc.2.1.symm hd.1 hcd.symm]
  have hcy (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      swapOp K a c * swapOp K b a = swapOp K a b * swapOp K b c ∧
      swapOp K b c * swapOp K a c = swapOp K a b * swapOp K b c :=
    ⟨by rw [swapOp_comm K a c, swapOp_comm K b a, swapOp_cycle_mul hac.symm hbc.symm hab],
     by rw [swapOp_comm K a c, ← swapOp_cycle_mul hab hac hbc]⟩
  rw [expand i j hij, expand j i hij.symm, Finset.erase_right_comm (s := Finset.univ) (a := j),
    hdbl, invDiffFun_swap K i j, neg_sq]; congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_; simp only [Finset.mem_erase] at hk
  have hpf := invDiffFun_cycle_sum K hij hk.2.1.symm hk.1.symm; rw [invDiffFun_swap K i k] at hpf
  obtain ⟨hs1, hs2⟩ := hcy i j k hij hk.2.1.symm hk.1.symm
  obtain ⟨hs4, hs3⟩ := hcy j i k hij.symm hk.1.symm hk.2.1.symm
  simp only [invSwap_mul, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.1, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2.1,
    Equiv.swap_apply_of_ne_of_ne hij.symm hk.1.symm, Equiv.swap_apply_of_ne_of_ne hij hk.2.1.symm,
    hs1, hs2, hs3, hs4, invDiffFun_swap K i j, ← add_mul, ← mulOp_add]
  rw [show invDiffFun K i j * invDiffFun K i k + invDiffFun K i k * invDiffFun K j k =
      invDiffFun K j k * invDiffFun K i j by linear_combination -hpf,
    show invDiffFun K i k * (-invDiffFun K i j) = (-invDiffFun K i j) * invDiffFun K j k +
      invDiffFun K j k * invDiffFun K i k by linear_combination hpf, mulOp_add, add_mul, add_comm]

private lemma dunklOp_mul (g : K) (a b : Fin N) :
    dunklOp K g a * dunklOp K g b = partialDerivOp a * partialDerivOp b - g •
      (partialDerivOp a * dunklExchangePart K b + dunklExchangePart K a * partialDerivOp b) +
      (g * g) • (dunklExchangePart K a * dunklExchangePart K b) := by
  dsimp [dunklOp]; simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, smul_add,
    smul_neg, smul_mul_assoc, mul_smul_comm, smul_smul]; abel
/-- Mutually commuting Dunkl operators: `[\nabla_i, \nabla_j] = 0`. -/
theorem dunklOp_comm {g : K} (i j : Fin N) : ⁅dunklOp K g i, dunklOp K g j⁆ = 0 := by
  rcases eq_or_ne i j with rfl | hij; · rw [Ring.lie_def, sub_self]
  rw [Ring.lie_def, sub_eq_zero, dunklOp_mul, dunklOp_mul, partialDerivOp_comm i j,
    partialDerivOp_mul_dunklExchangePart_add hij, dunklExchangePart_mul_comm hij]
/-- Multiplicative commutativity `\nabla_i \nabla_j = \nabla_j \nabla_i` of Dunkl operators. -/
theorem dunklOp_mul_comm {g : K} (i j : Fin N) :
    dunklOp K g i * dunklOp K g j = dunklOp K g j * dunklOp K g i :=
  sub_eq_zero.mp (by rw [← Ring.lie_def]; exact dunklOp_comm i j)
/-- Extended Heisenberg commutation relation `[\nabla_i, x_j] = S_{ij}`. -/
theorem dunklOp_comm_coordMulOp {g : K} (i j : Fin N) :
    ⁅dunklOp K g i, coordMulOp K j⁆ = exchangeMat K g i j := by
  have hdx : ⁅partialDerivOp (K := K) i, coordMulOp K j⁆ = if i = j then 1 else 0 := by
    ext f; rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      coordMulOp_apply, partialDerivOp_mul, partialDerivOp_coordFun]; split_ifs <;> simp
  have hterm (k : Fin N) : ⁅invDiffMulOp K i k * swapOp K i k, coordMulOp K j⁆ =
      invDiffMulOp K i k * (coordMulOp K (Equiv.swap i k j) - coordMulOp K j) * swapOp K i k := by
    have hmc : invDiffMulOp K i k * coordMulOp K j = coordMulOp K j * invDiffMulOp K i k := by
      ext f x; simp [mul_apply_eq_comp]; ring
    rw [Ring.lie_def, mul_assoc, swapOp_mul_coordMulOp, ← mul_assoc, ← mul_assoc (coordMulOp K j),
      ← hmc, mul_assoc, mul_assoc, ← mul_sub, ← sub_mul, ← mul_assoc]
  rw [dunklOp_def, ring_sub_lie, ring_smul_lie, sum_lie, hdx]; simp_rw [hterm]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, exchangeMat_self]; rw [sub_eq_add_neg, ← smul_neg]; congr 2
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Equiv.swap_apply_left, ← neg_sub (coordMulOp K i), mul_neg, neg_mul,
      invDiffMulOp_mul_coord_sub (Ne.symm (Finset.mem_erase.mp hk).1), one_mul, neg_neg]
  · simp only [hij, ↓reduceIte, exchangeMat_of_ne g hij, zero_sub, neg_smul]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      Equiv.swap_apply_right, invDiffMulOp_mul_coord_sub hij, one_mul, Finset.sum_eq_zero
        fun k hk ↦ by rw [Equiv.swap_apply_of_ne_of_ne hij.symm
          (Ne.symm (Finset.mem_erase.mp hk).1), sub_self, mul_zero, zero_mul], add_zero]
/-- Dunkl operators preserve compactly supported smooth test functions. -/
theorem preservesTestSupport_dunklOp (g : ℂ) (i : Fin N) :
    PreservesTestSupport (dunklOp ℂ g i) := dunklOp_def g i ▸ preservesTestSupport_sub
  (preservesTestSupport_partialDerivOp i) (preservesTestSupport_smul g (preservesTestSupport_sum
    _ _ fun j _ ↦ preservesTestSupport_mul (preservesTestSupport_invDiffMulOp i j)
      (preservesTestSupport_swapOp i j)))
/-- Formal skew-adjointness `\nabla_i^\dagger = -\nabla_i` for real coupling `g`. -/
theorem isFormalAdjoint_dunklOp (g : ℝ) (i : Fin N) :
    IsFormalAdjoint (dunklOp ℂ (g : ℂ) i) (-dunklOp ℂ (g : ℂ) i) := by
  rw [dunklOp_def, neg_sub']; refine isFormalAdjoint_sub (isFormalAdjoint_partialDerivOp i) ?_
  have hadj := isFormalAdjoint_sum (Finset.univ.erase i) _
    (fun j ↦ -(invDiffMulOp ℂ i j * swapOp ℂ i j)) fun j _ ↦ by
      have hm := isFormalAdjoint_mul (isFormalAdjoint_invDiffMulOp i j)
        (isFormalAdjoint_swapOp i j) (preservesTestSupport_swapOp i j)
        (preservesTestSupport_invDiffMulOp i j)
      rwa [show swapOp ℂ i j * invDiffMulOp ℂ i j = -(invDiffMulOp ℂ i j * swapOp ℂ i j) by
        rw [swapOp_eq_permOp, permOp_mul_invDiffMulOp, Equiv.swap_apply_left,
          Equiv.swap_apply_right, invDiffMulOp_swap, neg_mul]] at hm
  simpa [Finset.sum_neg_distrib, smul_neg] using isFormalAdjoint_smul (g : ℂ) hadj
/-- Covariant Dunkl momenta preserve compactly supported smooth test functions. -/
theorem preservesTestSupport_dunklMomentum (g : ℂ) (i : Fin N) :
    PreservesTestSupport (dunklMomentum g i) :=
  dunklMomentum_def g i ▸ preservesTestSupport_smul _ (preservesTestSupport_dunklOp g i)
/-- Formal Hermiticity `\pi_i^\dagger = \pi_i` of the Dunkl momentum for real `g`. -/
theorem isFormalAdjoint_dunklMomentum (g : ℝ) (i : Fin N) :
    IsFormalAdjoint (dunklMomentum (g : ℂ) i) (dunklMomentum (g : ℂ) i) := by
  rw [dunklMomentum_def]; simpa [smul_neg, neg_smul] using
    isFormalAdjoint_smul (-Complex.I) (isFormalAdjoint_dunklOp g i)
/-- Exchange operators `S_{ij}` preserve compactly supported smooth test functions. -/
theorem preservesTestSupport_exchangeMat (g : ℂ) (i j : Fin N) :
    PreservesTestSupport (exchangeMat ℂ g i j) := by
  rcases eq_or_ne i j with rfl | hij
  · exact exchangeMat_self g i ▸ preservesTestSupport_add preservesTestSupport_one
      (preservesTestSupport_smul _ (preservesTestSupport_sum _ _ fun _ _ ↦
        preservesTestSupport_swapOp _ _))
  · exact exchangeMat_of_ne g hij ▸ preservesTestSupport_smul _ (preservesTestSupport_swapOp i j)
/-- Formal Hermiticity `S_{ij}^\dagger = S_{ij}` for real coupling `g`. -/
theorem isFormalAdjoint_exchangeMat (g : ℝ) (i j : Fin N) :
    IsFormalAdjoint (exchangeMat ℂ (g : ℂ) i j) (exchangeMat ℂ (g : ℂ) i j) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [exchangeMat_self]; refine isFormalAdjoint_add isFormalAdjoint_one ?_
    simpa using isFormalAdjoint_smul (g : ℂ) (isFormalAdjoint_sum (Finset.univ.erase i)
      (fun k ↦ swapOp ℂ i k) (fun k ↦ swapOp ℂ i k) fun _ _ ↦ isFormalAdjoint_swapOp _ _)
  · rw [exchangeMat_of_ne (g : ℂ) hij]
    simpa [neg_smul] using isFormalAdjoint_smul (-(g : ℂ)) (isFormalAdjoint_swapOp i j)
/-- Total exchange `S` preserves compactly supported smooth test functions. -/
theorem preservesTestSupport_exchangeSum {N : ℕ} (g : ℂ) :
    PreservesTestSupport (exchangeSum (N := N) ℂ g) := exchangeSum_def g ▸
  preservesTestSupport_sum _ _ fun p _ ↦ preservesTestSupport_exchangeMat g p.1 p.2
/-- Formal Hermiticity `S^\dagger = S` for real coupling `g`. -/
theorem isFormalAdjoint_exchangeSum {N : ℕ} (g : ℝ) : IsFormalAdjoint
    (exchangeSum (N := N) ℂ (g : ℂ)) (exchangeSum (N := N) ℂ (g : ℂ)) :=
  exchangeSum_def (g : ℂ) ▸ isFormalAdjoint_sum _ _ _ fun p _ ↦
    isFormalAdjoint_exchangeMat g p.1 p.2

end DunklAndExchange

section HamiltonianAndLadder

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

/-- Generalized Calogero Hamiltonian `H = \frac{1}{2} \sum_i (x_i^2 - \nabla_i^2)`. -/
def calogeroHam (g : K) : ConfigOp N K :=
  (1 / 2 : K) • (∑ i : Fin N, coordMulOp K i ^ 2 - ∑ i : Fin N, dunklOp K g i ^ 2)
/-- Potential-plus-exchange form of the generalized Calogero Hamiltonian. -/
def calogeroPotentialHam (g : K) : ConfigOp N K :=
  (1 / 2 : K) • (∑ i : Fin N, coordMulOp K i ^ 2 - laplacianOp K) +
    ∑ p ∈ orderedPairs N, mulOp (invDiffFun K p.1 p.2 ^ 2) * (g • (g • 1 - swapOp K p.1 p.2))
/-- Dunkl annihilation operator `a_i = \frac{1}{\sqrt{2}} (x_i + \nabla_i)`. -/
def annihilOp (g : K) (i : Fin N) : ConfigOp N K :=
  algebraMap ℝ K (Real.sqrt 2)⁻¹ • (coordMulOp K i + dunklOp K g i)
/-- Dunkl creation operator `a_i^+ = \frac{1}{\sqrt{2}} (x_i - \nabla_i)`. -/
def createOp (g : K) (i : Fin N) : ConfigOp N K :=
  algebraMap ℝ K (Real.sqrt 2)⁻¹ • (coordMulOp K i - dunklOp K g i)
/-- Center-of-mass annihilation operator `A^- = N^{-1/2} \sum_i a_i`. -/
def comAnnihilOp (g : K) : ConfigOp N K :=
  algebraMap ℝ K (Real.sqrt N)⁻¹ • ∑ i : Fin N, annihilOp K g i
/-- Center-of-mass creation operator `A^+ = N^{-1/2} \sum_i a_i^+`. -/
def comCreateOp (g : K) : ConfigOp N K :=
  algebraMap ℝ K (Real.sqrt N)⁻¹ • ∑ i : Fin N, createOp K g i
/-- Symmetric power-sum annihilation operator `A_l^- = \sum_i a_i^l`. -/
def powerSumAnnihil (g : K) (l : ℕ) : ConfigOp N K := ∑ i : Fin N, annihilOp K g i ^ l
/-- Symmetric power-sum creation operator `A_l^+ = \sum_i (a_i^+)^l`. -/
def powerSumCreate (g : K) (l : ℕ) : ConfigOp N K := ∑ i : Fin N, createOp K g i ^ l

variable {K}

theorem calogeroHam_def {N : ℕ} (g : K) : calogeroHam (N := N) K g = (1 / 2 : K) •
    (∑ i : Fin N, coordMulOp K i ^ 2 - ∑ i : Fin N, dunklOp K g i ^ 2) := by rfl
theorem calogeroPotentialHam_def {N : ℕ} (g : K) : calogeroPotentialHam (N := N) K g =
    (1 / 2 : K) • (∑ i : Fin N, coordMulOp K i ^ 2 - laplacianOp K) +
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        mulOp (invDiffFun K p.1 p.2 ^ 2) * (g • (g • 1 - swapOp K p.1 p.2)) := by rfl

private lemma sum_dunklExchangePart_triple_zero :
    ∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
      mulOp (invDiffFun K i a * invDiffFun K a b) * (swapOp K i a * swapOp K i b) = 0 := by
  let T (i a b : Fin N) : ConfigOp N K := if i = a ∨ i = b ∨ a = b then 0
    else mulOp (invDiffFun K i a * invDiffFun K a b) * (swapOp K i a * swapOp K i b)
  have hS : (∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
      mulOp (invDiffFun K i a * invDiffFun K a b) * (swapOp K i a * swapOp K i b)) =
      ∑ i, ∑ a, ∑ b, T i a b := by
    simp_rw [sum_erase_eq_ite Finset.univ _ (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rcases eq_or_ne a i with rfl | hai; · simp [T]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, sum_erase_eq_ite _ a
      (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ _⟩), sum_erase_eq_ite _ i (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases eq_or_ne b i with rfl | h1 <;> [simp [T]; rcases eq_or_ne b a with rfl | h2 <;>
      [simp [T]; simp [T, hai.symm, h1, h1.symm, h2, h2.symm]]]
  have hrot (F : Fin N → Fin N → Fin N → ConfigOp N K) : ∑ i, ∑ a, ∑ b, F i a b =
      ∑ i, ∑ a, ∑ b, F b i a := Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm)
  have h3 : (3 : K) • ∑ i, ∑ a, ∑ b, T i a b = ∑ i, ∑ a, ∑ b, (T i a b + T b i a + T a b i) := by
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    nth_rw 3 [hrot T]; nth_rw 2 [hrot T]; nth_rw 2 [hrot fun i a b ↦ T b i a]
    simp only [Finset.sum_add_distrib]
  rw [hS]; refine (smul_eq_zero.mp (h3.trans (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero
    fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_))).resolve_left (natCast_ne_zero_K K (by decide))
  rcases eq_or_ne i a with rfl | hia; · simp [T]
  rcases eq_or_ne i b with rfl | hib; · simp [T]
  rcases eq_or_ne a b with rfl | hab; · simp [T]
  simp only [T, hia, hib, hab, hia.symm, hib.symm, hab.symm, or_self, ↓reduceIte]
  have hc := swapOp_cycle_mul (K := K) hab.symm hib.symm hia.symm
  rw [show swapOp K b i * swapOp K b a = swapOp K i a * swapOp K i b by rw [swapOp_comm K b i,
      swapOp_cycle_mul hib hia hab.symm, hc, swapOp_comm K a i], show swapOp K a b *
      swapOp K a i = swapOp K i a * swapOp K i b by rw [swapOp_comm K a b, hc,
      swapOp_comm K a i], ← add_mul, ← add_mul, ← mulOp_add, ← mulOp_add,
    show invDiffFun K i a * invDiffFun K a b + invDiffFun K b i * invDiffFun K i a +
      invDiffFun K a b * invDiffFun K b i = 0 by
      linear_combination invDiffFun_cycle_sum K hia hib hab]; ext f x; simp

/-- Equivalence of the Dunkl and inverse-square potential forms of `H`. -/
theorem calogeroHam_eq_potential {N : ℕ} (g : K) :
    calogeroHam (N := N) K g = calogeroPotentialHam (N := N) K g := by
  have hlin : ∑ i : Fin N,
      (partialDerivOp i * dunklExchangePart K i + dunklExchangePart K i * partialDerivOp i) =
      (-2 : K) • ∑ p ∈ orderedPairs N, mulOp (invDiffFun K p.1 p.2 ^ 2) * swapOp K p.1 p.2 := by
    have hpart (i : Fin N) : partialDerivOp i * dunklExchangePart K i = -(∑ j ∈ Finset.univ.erase
        i, mulOp (invDiffFun K i j ^ 2) * swapOp K i j) + ∑ j ∈ Finset.univ.erase i, invSwap K
          i j * partialDerivOp j := by
      ext f x; simp only [mul_apply_eq_comp, dunklExchangePart, invSwap, map_sum, mulOp_apply,
        LinearMap.sum_apply, LinearMap.add_apply, LinearMap.neg_apply, invDiffMulOp_apply,
        partialDerivOp_mul]; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [partialDerivOp_invDiffFun i i j (Ne.symm (Finset.mem_erase.mp hj).1),
        partialDerivOp_swapOp]; simp
    have hskew : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, invSwap K i j * (partialDerivOp j +
        partialDerivOp i) = 0 := sum_erase_eq_zero_of_skew _ fun i j ↦ by
      rw [invSwap, invSwap, invDiffMulOp_swap K i j, swapOp_comm K j i, neg_mul, neg_mul,
        add_comm]
    simp_rw [hpart, dunklExchangePart, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]; rw [add_assoc, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← mul_add]; rw [hskew, add_zero,
      sum_erase_eq_two_nsmul_orderedPairs _ fun i j ↦ by rw [invDiffFun_swap K i j, neg_sq,
        swapOp_comm K], ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, ← neg_smul]
  have hquad : ∑ i : Fin N, dunklExchangePart K i * dunklExchangePart K i =
      (-2 : K) • ∑ p ∈ orderedPairs N, mulOp (invDiffFun K p.1 p.2 ^ 2) := by
    have hexp (i : Fin N) : dunklExchangePart K i * dunklExchangePart K i =
        -(∑ a ∈ Finset.univ.erase i, mulOp (invDiffFun K i a ^ 2)) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            mulOp (invDiffFun K i a * invDiffFun K a b) * (swapOp K i a * swapOp K i b) := by
      rw [dunklExchangePart, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun a ha ↦ (Finset.add_sum_erase _ _ ha).symm,
        Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [invSwap_mul, Equiv.swap_apply_left, Equiv.swap_apply_right, swapOp_sq, mul_one,
          invDiffFun_swap K a i]; ext f x; simp [pow_two]
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
        rw [invSwap_mul, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
          (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Finset.mem_erase.mp hb).1]
    simp_rw [hexp, Finset.sum_add_distrib, sum_dunklExchangePart_triple_zero, add_zero,
      Finset.sum_neg_distrib]; rw [sum_erase_eq_two_nsmul_orderedPairs _ fun i j ↦ by
        rw [invDiffFun_swap K i j, neg_sq]]
    rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, ← neg_smul]
  have hsq (i : Fin N) : dunklOp K g i ^ 2 = partialDerivOp i * partialDerivOp i -
      g • (partialDerivOp i * dunklExchangePart K i + dunklExchangePart K i * partialDerivOp i) +
      (g * g) • (dunklExchangePart K i * dunklExchangePart K i) := by rw [pow_two, dunklOp_mul]
  have hc1 : (1 / 2 : K) * (g * -2) = -g := by field_simp [two_ne_zero_K K]
  have hc2 : (1 / 2 : K) * (g * g * -2) = -(g * g) := by field_simp [two_ne_zero_K K]
  simp_rw [calogeroHam_def, hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← laplacianOp_def, hlin, hquad, calogeroPotentialHam_def, smul_sub,
    smul_add, smul_sub, smul_smul, hc1, hc2, neg_smul, sub_neg_eq_add]; rw [← orderedPairs]
  simp only [mul_sub, mul_smul_comm, mul_one, Finset.sum_sub_distrib, ← Finset.smul_sum]; abel

/-- Reduction of the generalized Calogero Hamiltonian to the bosonic Calogero model with
coupling `g (g - 1)` on swap-symmetric functions. -/
theorem calogeroHam_apply_of_symm {N : ℕ} (g : K) {f : SmoothConfigFun N K}
    (hf : ∀ a b : Fin N, swapOp K a b f = f) : calogeroHam (N := N) K g f =
      (1 / 2 : K) • ((∑ i : Fin N, coordMulOp K i ^ 2 - laplacianOp K : ConfigOp N K) f) +
        (g * (g - 1)) • ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
          invDiffFun K p.1 p.2 ^ 2 * f := by
  rw [calogeroHam_eq_potential, calogeroPotentialHam_def, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    mulOp_apply, hf]
  nth_rw 2 [← one_smul K f]
  rw [← sub_smul, smul_smul, mul_smul_comm]

/-- Reduction of the generalized Calogero Hamiltonian to the fermionic Calogero model with
coupling `g (g + 1)` on swap-antisymmetric functions (`s_{ab} f = -f` for `a ≠ b`). -/
theorem calogeroHam_apply_of_antiSymm {N : ℕ} (g : K) {f : SmoothConfigFun N K}
    (hf : ∀ a b : Fin N, a ≠ b → swapOp K a b f = -f) : calogeroHam (N := N) K g f =
      (1 / 2 : K) • ((∑ i : Fin N, coordMulOp K i ^ 2 - laplacianOp K : ConfigOp N K) f) +
        (g * (g + 1)) • ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
          invDiffFun K p.1 p.2 ^ 2 * f := by
  rw [calogeroHam_eq_potential, calogeroPotentialHam_def, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    mulOp_apply, hf p.1 p.2 hpne, sub_neg_eq_add]
  nth_rw 2 [← one_smul K f]
  rw [← add_smul, smul_smul, mul_smul_comm]

/-- Non-vacuity witness for the fermionic antisymmetry hypothesis: for every `N`, the Vandermonde
determinant defines a nonzero smooth function satisfying `s_{ab} f = -f` for all `a ≠ b`. -/
theorem exists_antiSymm_ne_zero (N : ℕ) :
    ∃ f : SmoothConfigFun N K, f ≠ 0 ∧ ∀ a b : Fin N, a ≠ b → swapOp K a b f = -f := by
  let p : MvPolynomial (Fin N) K :=
    Matrix.det (Matrix.vandermonde (MvPolynomial.X : Fin N → MvPolynomial (Fin N) K))
  refine ⟨polyToSmooth K p, ?_, ?_⟩
  · intro h0
    let x0 : configOpens N :=
      ⟨fun i ↦ (i : ℝ), mem_configSpace_iff.mpr fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩
    have hx := congrArg (fun φ : SmoothConfigFun N K ↦ φ x0) h0
    rw [polyToSmooth_apply, zero_apply] at hx
    have hdet :
        MvPolynomial.eval (fun i ↦ algebraMap ℝ K (x0.1 i)) p =
          (Matrix.vandermonde (fun i : Fin N ↦ algebraMap ℝ K (i : ℝ))).det := by
      dsimp [p]
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.vandermonde_apply, x0]
    have hne : (Matrix.vandermonde (fun i : Fin N ↦ algebraMap ℝ K (i : ℝ))).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h ↦
        Fin.ext (Nat.cast_injective ((RingHom.injective (algebraMap ℝ K)) (by simpa using h)))
    exact hne (hdet.symm.trans hx)
  · intro a b hab
    rw [swapOp_polyToSmooth, MvPolynomial.swapVar_apply, ← map_neg]
    congr 1
    have hmap :
        (MvPolynomial.rename (Equiv.swap a b)).mapMatrix
            (Matrix.vandermonde (MvPolynomial.X : Fin N → MvPolynomial (Fin N) K)) =
          (Matrix.vandermonde (MvPolynomial.X : Fin N → MvPolynomial (Fin N) K)).submatrix
            (Equiv.swap a b) id := by
      ext i j
      simp [Matrix.vandermonde_apply]
    dsimp [p]
    rw [AlgHom.map_det, hmap, Matrix.det_permute, Equiv.Perm.sign_swap hab]
    simp

/-- Momentum representation `H = \frac{1}{2} \sum_i (x_i^2 + \pi_i^2)` over `ℂ`. -/
theorem calogeroHam_eq_dunklMomentum {N : ℕ} (g : ℂ) : calogeroHam (N := N) ℂ g =
    (1 / 2 : ℂ) • (∑ i : Fin N, coordMulOp ℂ i ^ 2 + ∑ i : Fin N, dunklMomentum g i ^ 2) := by
  have hpi (i : Fin N) : dunklMomentum g i ^ 2 = -(dunklOp ℂ g i ^ 2) := by
    rw [dunklMomentum_def, pow_two, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul]; simp
  simp_rw [calogeroHam_def, hpi, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Permutation invariance `[P_\sigma, H] = 0` of the generalized Calogero Hamiltonian. -/
theorem permOp_comm_calogeroHam (σ : Equiv.Perm (Fin N)) (g : K) :
    ⁅permOp K σ, calogeroHam (N := N) K g⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero, calogeroHam_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]; congr 2
  · simp_rw [pow_two, ← mul_assoc, permOp_mul_coordMulOp, mul_assoc, permOp_mul_coordMulOp,
      ← mul_assoc]; exact Equiv.sum_comp σ fun i ↦ coordMulOp K i * coordMulOp K i * permOp K σ
  · simp_rw [pow_two, ← mul_assoc, permOp_mul_dunklOp, mul_assoc, permOp_mul_dunklOp, ← mul_assoc]
    exact Equiv.sum_comp σ fun i ↦ dunklOp K g i * dunklOp K g i * permOp K σ
/-- Transposition invariance `[s_{ij}, H] = 0` of the generalized Calogero Hamiltonian. -/
theorem swapOp_comm_calogeroHam (i j : Fin N) (g : K) :
    ⁅swapOp K i j, calogeroHam (N := N) K g⁆ = 0 :=
  swapOp_eq_permOp (K := K) i j ▸ permOp_comm_calogeroHam (Equiv.swap i j) g
/-- Exchange invariance `[S_{ij}, H] = 0` of the generalized Calogero Hamiltonian. -/
theorem exchangeMat_comm_calogeroHam (g : K) (i j : Fin N) :
    ⁅exchangeMat K g i j, calogeroHam (N := N) K g⁆ = 0 := by
  have hcomm (a b : Fin N) := sub_eq_zero.mp (swapOp_comm_calogeroHam (K := K) a b g)
  rw [Ring.lie_def, sub_eq_zero]; rcases eq_or_ne i j with rfl | hij
  · rw [exchangeMat_self, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      Finset.sum_mul, Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ hcomm i k
  · rw [exchangeMat_of_ne g hij, smul_mul_assoc, mul_smul_comm, hcomm i j]
/-- Total-exchange invariance `[S, H] = 0` of the generalized Calogero Hamiltonian. -/
theorem exchangeSum_comm_calogeroHam {N : ℕ} (g : K) :
    ⁅exchangeSum (N := N) K g, calogeroHam (N := N) K g⁆ = 0 :=
  (exchangeSum_def g ▸ sum_lie _ _ _).trans <|
    Finset.sum_eq_zero fun p _ ↦ exchangeMat_comm_calogeroHam g p.1 p.2

/-- The generalized Calogero Hamiltonian preserves compactly supported smooth test functions. -/
theorem preservesTestSupport_calogeroHam {N : ℕ} (g : ℂ) :
    PreservesTestSupport (calogeroHam (N := N) ℂ g) := calogeroHam_def g ▸
  preservesTestSupport_smul _ (preservesTestSupport_sub (preservesTestSupport_sum _ _ fun _ _ ↦
    preservesTestSupport_pow (preservesTestSupport_coordMulOp _) 2) (preservesTestSupport_sum _ _
      fun _ _ ↦ preservesTestSupport_pow (preservesTestSupport_dunklOp g _) 2))
/-- Formal Hermiticity `H^\dagger = H` on `L^2(U_N, dx)` for real coupling `g`. -/
theorem isFormalAdjoint_calogeroHam {N : ℕ} (g : ℝ) :
    IsFormalAdjoint (calogeroHam (N := N) ℂ (g : ℂ)) (calogeroHam (N := N) ℂ (g : ℂ)) := by
  have hd (i : Fin N) : IsFormalAdjoint (dunklOp ℂ (g : ℂ) i ^ 2) (dunklOp ℂ (g : ℂ) i ^ 2) := by
    simpa using isFormalAdjoint_pow (isFormalAdjoint_dunklOp g i)
      (preservesTestSupport_dunklOp (g : ℂ) i)
      (preservesTestSupport_neg (preservesTestSupport_dunklOp (g : ℂ) i)) 2
  rw [calogeroHam_def]; simpa using isFormalAdjoint_smul (1 / 2 : ℂ) (isFormalAdjoint_sub
    (isFormalAdjoint_sum Finset.univ _ _ fun i _ ↦ isFormalAdjoint_pow (isFormalAdjoint_coordMulOp
      i) (preservesTestSupport_coordMulOp i) (preservesTestSupport_coordMulOp i) 2)
    (isFormalAdjoint_sum Finset.univ _ _ fun i _ ↦ hd i))

theorem annihilOp_def (g : K) (i : Fin N) : annihilOp K g i =
    algebraMap ℝ K (Real.sqrt 2)⁻¹ • (coordMulOp K i + dunklOp K g i) := by rfl
@[simp] theorem annihilOp_apply (g : K) (i : Fin N) (f : SmoothConfigFun N K) :
    annihilOp K g i f = algebraMap ℝ K (Real.sqrt 2)⁻¹ •
      (coordFun K i * f + dunklOp K g i f) := by simp [annihilOp_def]
theorem createOp_def (g : K) (i : Fin N) : createOp K g i =
    algebraMap ℝ K (Real.sqrt 2)⁻¹ • (coordMulOp K i - dunklOp K g i) := by rfl
@[simp] theorem createOp_apply (g : K) (i : Fin N) (f : SmoothConfigFun N K) :
    createOp K g i f = algebraMap ℝ K (Real.sqrt 2)⁻¹ •
      (coordFun K i * f - dunklOp K g i f) := by simp [createOp_def]
/-- Annihilation operators `a_i` preserve compactly supported smooth test functions. -/
theorem preservesTestSupport_annihilOp (g : ℂ) (i : Fin N) : PreservesTestSupport
    (annihilOp ℂ g i) := annihilOp_def g i ▸ preservesTestSupport_smul _ (preservesTestSupport_add
  (preservesTestSupport_coordMulOp i) (preservesTestSupport_dunklOp g i))
/-- Creation operators `a_i^+` preserve compactly supported smooth test functions. -/
theorem preservesTestSupport_createOp (g : ℂ) (i : Fin N) : PreservesTestSupport
    (createOp ℂ g i) := createOp_def g i ▸ preservesTestSupport_smul _ (preservesTestSupport_sub
  (preservesTestSupport_coordMulOp i) (preservesTestSupport_dunklOp g i))
/-- Formal adjointness `a_i^\dagger = a_i^+` on `L^2(U_N, dx)` for real coupling `g`. -/
theorem isFormalAdjoint_annihilOp_createOp (g : ℝ) (i : Fin N) :
    IsFormalAdjoint (annihilOp ℂ (g : ℂ) i) (createOp ℂ (g : ℂ) i) := by
  rw [annihilOp_def, createOp_def]; simpa [sub_eq_add_neg] using isFormalAdjoint_smul
    (algebraMap ℝ ℂ (Real.sqrt 2)⁻¹) (isFormalAdjoint_add (isFormalAdjoint_coordMulOp i)
      (isFormalAdjoint_dunklOp g i))

/-- Permutation equivariance `P_\sigma a_i = a_{\sigma i} P_\sigma`. -/
theorem permOp_mul_annihilOp (σ : Equiv.Perm (Fin N)) (g : K) (i : Fin N) :
    permOp K σ * annihilOp K g i = annihilOp K g (σ i) * permOp K σ := by
  rw [annihilOp_def, annihilOp_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    permOp_mul_coordMulOp, permOp_mul_dunklOp]
/-- Permutation equivariance `P_\sigma a_i^+ = a_{\sigma i}^+ P_\sigma`. -/
theorem permOp_mul_createOp (σ : Equiv.Perm (Fin N)) (g : K) (i : Fin N) :
    permOp K σ * createOp K g i = createOp K g (σ i) * permOp K σ := by
  rw [createOp_def, createOp_def, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    permOp_mul_coordMulOp, permOp_mul_dunklOp]
/-- Swap equivariance `s_{ab} a_i = a_{s_{ab}(i)} s_{ab}`. -/
theorem swapOp_mul_annihilOp (a b : Fin N) (g : K) (i : Fin N) :
    swapOp K a b * annihilOp K g i = annihilOp K g (Equiv.swap a b i) * swapOp K a b :=
  swapOp_eq_permOp (K := K) a b ▸ permOp_mul_annihilOp (Equiv.swap a b) g i
/-- Swap equivariance `s_{ab} a_i^+ = a_{s_{ab}(i)}^+ s_{ab}`. -/
theorem swapOp_mul_createOp (a b : Fin N) (g : K) (i : Fin N) :
    swapOp K a b * createOp K g i = createOp K g (Equiv.swap a b i) * swapOp K a b :=
  swapOp_eq_permOp (K := K) a b ▸ permOp_mul_createOp (Equiv.swap a b) g i

private lemma ladder_comm_aux (g s₁ s₂ : K) (i j : Fin N) :
    ⁅coordMulOp K i + s₁ • dunklOp K g i, coordMulOp K j + s₂ • dunklOp K g j⁆ =
      (s₁ - s₂) • exchangeMat K g i j := by
  have hc : ⁅coordMulOp K i, coordMulOp K j⁆ = 0 := by
    rw [Ring.lie_def, coordMulOp_comm, sub_self]
  have hcd : ⁅coordMulOp K i, dunklOp K g j⁆ = -exchangeMat K g i j := by
    rw [← ring_lie_skew, dunklOp_comm_coordMulOp, exchangeMat_symm g j i]
  simp_rw [ring_add_lie, ring_lie_add, ring_smul_lie, ring_lie_smul]
  rw [hc, hcd, dunklOp_comm_coordMulOp, dunklOp_comm]
  simp only [smul_zero, add_zero, zero_add, smul_neg, neg_smul, sub_eq_add_neg, add_smul]; abel

/-- Deformed Bose commutator `[a_i, a_j^+] = S_{ij}`. -/
theorem annihilOp_comm_createOp {g : K} (i j : Fin N) :
    ⁅annihilOp K g i, createOp K g j⁆ = exchangeMat K g i j := by
  rw [annihilOp_def, createOp_def, ring_smul_lie, ring_lie_smul, smul_smul,
    algebraMap_inv_sqrt_two_sq, ← one_smul K (dunklOp K g i), sub_eq_add_neg,
    ← neg_one_smul K (dunklOp K g j), ladder_comm_aux, sub_neg_eq_add, one_add_one_eq_two,
    smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero_K K), one_smul]
/-- Commutativity `[a_i, a_j] = 0` of Dunkl annihilation operators. -/
theorem annihilOp_comm_annihilOp {g : K} (i j : Fin N) :
    ⁅annihilOp K g i, annihilOp K g j⁆ = 0 := by
  rw [annihilOp_def, annihilOp_def, ring_smul_lie, ring_lie_smul, ← one_smul K (dunklOp K g i),
    ← one_smul K (dunklOp K g j), ladder_comm_aux]; simp
/-- Multiplicative commutativity `a_i a_j = a_j a_i` of Dunkl annihilation operators. -/
theorem annihilOp_mul_comm {g : K} (i j : Fin N) : annihilOp K g i * annihilOp K g j =
    annihilOp K g j * annihilOp K g i := sub_eq_zero.mp ((Ring.lie_def
  (annihilOp K g i) _).symm.trans (annihilOp_comm_annihilOp i j))
/-- Commutativity `[a_i^+, a_j^+] = 0` of Dunkl creation operators. -/
theorem createOp_comm_createOp {g : K} (i j : Fin N) :
    ⁅createOp K g i, createOp K g j⁆ = 0 := by
  rw [createOp_def, createOp_def, ring_smul_lie, ring_lie_smul, sub_eq_add_neg, sub_eq_add_neg,
    ← neg_one_smul K (dunklOp K g i), ← neg_one_smul K (dunklOp K g j), ladder_comm_aux]; simp
/-- Multiplicative commutativity `a_i^+ a_j^+ = a_j^+ a_i^+` of Dunkl creation operators. -/
theorem createOp_mul_comm {g : K} (i j : Fin N) : createOp K g i * createOp K g j =
    createOp K g j * createOp K g i := sub_eq_zero.mp ((Ring.lie_def
  (createOp K g i) _).symm.trans (createOp_comm_createOp i j))

/-- Oscillator factorization `H = \sum_i a_i^+ a_i + \frac{N}{2} - S`. -/
theorem calogeroHam_eq_sum_create_mul_annihil {N : ℕ} (g : K) :
    calogeroHam (N := N) K g = ∑ i : Fin N, createOp K g i * annihilOp K g i +
      ((N : K) / 2) • (1 : ConfigOp N K) - exchangeSum (N := N) K g := by
  have hterm (i : Fin N) : createOp K g i * annihilOp K g i =
      (1 / 2 : K) • (coordMulOp K i ^ 2 - dunklOp K g i ^ 2 - exchangeMat K g i i) := by
    have hc := dunklOp_comm_coordMulOp (K := K) (g := g) i i; rw [Ring.lie_def] at hc
    rw [createOp_def, annihilOp_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      algebraMap_inv_sqrt_two_sq]; congr 1; rw [← hc]; noncomm_ring
  simp_rw [hterm]; rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_exchangeMat_self, smul_sub, ← calogeroHam_def, smul_sub, smul_smul, smul_smul, one_div,
    inv_mul_cancel₀ (two_ne_zero_K K), one_smul, div_eq_mul_inv, mul_comm (N : K) (2 : K)⁻¹]; abel

private lemma exchangeSum_lie_of_equivariant (g : K) (X : Fin N → ConfigOp N K)
    (hX : ∀ a b k, swapOp K a b * X k = X (Equiv.swap a b k) * swapOp K a b) (i : Fin N) :
    ⁅exchangeSum (N := N) K g, X i⁆ = g • ∑ k ∈ Finset.univ.erase i,
      (X i - X k) * swapOp K i k := by
  rw [exchangeSum_eq, ← orderedPairs, ring_smul_lie, sum_lie, neg_smul, ← smul_neg,
    ← Finset.sum_neg_distrib]
  have hp (p : Fin N × Fin N) : -⁅swapOp K p.1 p.2, X i⁆ = if i = p.1 then
      (X p.1 - X p.2) * swapOp K p.1 p.2 else if i = p.2 then (X p.2 - X p.1) * swapOp K p.1 p.2
      else 0 := by
    rw [Ring.lie_def, hX]; rcases eq_or_ne i p.1 with rfl | h1; · simp [sub_mul]
    rcases eq_or_ne i p.2 with rfl | h2; · simp [h1, sub_mul]
    simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [Finset.sum_congr rfl fun p _ ↦ hp p, sum_orderedPairs_ite i
    (fun a b ↦ (X a - X b) * swapOp K a b) (fun a b ↦ (X b - X a) * swapOp K a b)
    fun k _ ↦ by rw [swapOp_comm K k i]]

/-- Raising commutator `[H, a_i^+] = a_i^+`. -/
theorem calogeroHam_comm_createOp (g : K) (i : Fin N) :
    ⁅calogeroHam (N := N) K g, createOp K g i⁆ = createOp K g i := by
  rw [calogeroHam_eq_sum_create_mul_annihil, ring_sub_lie, ring_add_lie, sum_lie,
    ring_smul_lie, ring_lie_one, smul_zero, add_zero, exchangeSum_lie_of_equivariant g
      (createOp K g) (fun a b k ↦ swapOp_mul_createOp a b g k) i]
  simp_rw [ring_mul_lie, annihilOp_comm_createOp _ i, createOp_comm_createOp _ i, zero_mul,
    add_zero]
  have hS : ∑ x : Fin N, createOp K g x * exchangeMat K g x i = createOp K g i +
      g • ∑ x ∈ Finset.univ.erase i, (createOp K g i - createOp K g x) * swapOp K i x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMat_self, mul_add, mul_one,
      mul_smul_comm, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, add_assoc,
      ← Finset.sum_add_distrib]
    refine congrArg (createOp K g i + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [exchangeMat_of_ne g (Finset.mem_erase.mp hj).1, mul_smul_comm, neg_smul,
      swapOp_comm K j i, sub_mul, smul_sub]; abel
  rw [hS, add_sub_cancel_right]

/-- Lowering commutator `[H, a_i] = -a_i`. -/
theorem calogeroHam_comm_annihilOp (g : K) (i : Fin N) :
    ⁅calogeroHam (N := N) K g, annihilOp K g i⁆ = -annihilOp K g i := by
  rw [calogeroHam_eq_sum_create_mul_annihil, ring_sub_lie, ring_add_lie, sum_lie,
    ring_smul_lie, ring_lie_one, smul_zero, add_zero, exchangeSum_lie_of_equivariant g
      (annihilOp K g) (fun a b k ↦ swapOp_mul_annihilOp a b g k) i]
  simp_rw [ring_mul_lie, annihilOp_comm_annihilOp _ i, mul_zero, zero_add]
  have hS : ∑ x : Fin N, ⁅createOp K g x, annihilOp K g i⁆ * annihilOp K g x = -annihilOp K g i +
      g • ∑ x ∈ Finset.univ.erase i, (annihilOp K g i - annihilOp K g x) * swapOp K i x := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [← ring_lie_skew, annihilOp_comm_createOp i j,
      neg_mul], ← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMat_self, add_mul,
      one_mul, neg_add, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_neg_distrib, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (-annihilOp K g i + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [exchangeMat_of_ne g (Ne.symm (Finset.mem_erase.mp hj).1), smul_mul_assoc, neg_smul,
      neg_neg, swapOp_mul_annihilOp, swapOp_mul_annihilOp, Equiv.swap_apply_left,
      Equiv.swap_apply_right, sub_mul, smul_sub]; abel
  rw [hS, add_sub_cancel_right]

theorem comAnnihilOp_def {N : ℕ} (g : K) : comAnnihilOp (N := N) K g =
    algebraMap ℝ K (Real.sqrt N)⁻¹ • ∑ i : Fin N, annihilOp K g i := by rfl
theorem comCreateOp_def {N : ℕ} (g : K) : comCreateOp (N := N) K g =
    algebraMap ℝ K (Real.sqrt N)⁻¹ • ∑ i : Fin N, createOp K g i := by rfl
/-- Canonical Heisenberg commutation relation `[A^-, A^+] = 1` for `0 < N`. -/
theorem comAnnihilOp_comm_comCreateOp {N : ℕ} (hN : 0 < N) {g : K} :
    ⁅comAnnihilOp (N := N) K g, comCreateOp (N := N) K g⁆ = 1 := by
  rw [comAnnihilOp_def, comCreateOp_def, ring_smul_lie, ring_lie_smul, smul_smul, sum_lie]
  simp_rw [lie_sum, annihilOp_comm_createOp, sum_exchangeMat_row, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul K, smul_smul, ← map_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg N), ← map_natCast (algebraMap ℝ K) N, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0), map_one, one_smul]

theorem powerSumAnnihil_def {N : ℕ} (g : K) (l : ℕ) :
    powerSumAnnihil (N := N) K g l = ∑ i : Fin N, annihilOp K g i ^ l := by rfl
theorem powerSumCreate_def {N : ℕ} (g : K) (l : ℕ) :
    powerSumCreate (N := N) K g l = ∑ i : Fin N, createOp K g i ^ l := by rfl
@[simp] theorem powerSumCreate_zero {N : ℕ} (g : K) : powerSumCreate (N := N) K g 0 =
    (N : K) • (1 : ConfigOp N K) := by simp [powerSumCreate_def, Nat.cast_smul_eq_nsmul]
/-- First symmetric creation mode `A_1^+ = \sum_i a_i^+`. -/
theorem powerSumCreate_one {N : ℕ} (g : K) :
    powerSumCreate (N := N) K g 1 = ∑ i : Fin N, createOp K g i := by simp [powerSumCreate_def]
/-- First symmetric annihilation mode `A_1^- = \sum_i a_i`. -/
theorem powerSumAnnihil_one {N : ℕ} (g : K) :
    powerSumAnnihil (N := N) K g 1 = ∑ i : Fin N, annihilOp K g i := by simp [powerSumAnnihil_def]
/-- Center-of-mass relation `A^+ = N^{-1/2} A_1^+`. -/
theorem comCreateOp_eq_inv_sqrt_smul_powerSumCreate {N : ℕ} (g : K) :
    comCreateOp (N := N) K g =
      algebraMap ℝ K (Real.sqrt N)⁻¹ • powerSumCreate K g 1 := by
  rw [comCreateOp_def, powerSumCreate_one]
/-- Center-of-mass relation `A^- = N^{-1/2} A_1^-`. -/
theorem comAnnihilOp_eq_inv_sqrt_smul_powerSumAnnihil {N : ℕ} (g : K) :
    comAnnihilOp (N := N) K g =
      algebraMap ℝ K (Real.sqrt N)⁻¹ • powerSumAnnihil K g 1 := by
  rw [comAnnihilOp_def, powerSumAnnihil_one]
/-- Center-of-mass scaling `A_1^+ = \sqrt{N} A^+` for `0 < N`. -/
theorem powerSumCreate_one_eq_sqrt_smul_comCreateOp {N : ℕ} (hN : 0 < N) (g : K) :
    powerSumCreate (N := N) K g 1 = algebraMap ℝ K (Real.sqrt N) • comCreateOp K g := by
  rw [comCreateOp_eq_inv_sqrt_smul_powerSumCreate, smul_smul, ← map_mul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)), map_one, one_smul]
/-- Center-of-mass scaling `A_1^- = \sqrt{N} A^-` for `0 < N`. -/
theorem powerSumAnnihil_one_eq_sqrt_smul_comAnnihilOp {N : ℕ} (hN : 0 < N) (g : K) :
    powerSumAnnihil (N := N) K g 1 = algebraMap ℝ K (Real.sqrt N) • comAnnihilOp K g := by
  rw [comAnnihilOp_eq_inv_sqrt_smul_powerSumAnnihil, smul_smul, ← map_mul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hN)), map_one, one_smul]
/-- Multiplicative commutativity `A_l^+ A_m^+ = A_m^+ A_l^+` of symmetric creation modes. -/
theorem powerSumCreate_mul_comm {N : ℕ} {g : K} (l m : ℕ) :
    powerSumCreate (N := N) K g l * powerSumCreate (N := N) K g m =
      powerSumCreate (N := N) K g m * powerSumCreate (N := N) K g l := by
  simp only [powerSumCreate_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    (Commute.pow_pow (createOp_mul_comm j i) l m).eq
/-- Commutator `[A_l^+, A_m^+] = 0` of symmetric creation modes. -/
theorem powerSumCreate_comm {N : ℕ} {g : K} (l m : ℕ) :
    ⁅powerSumCreate (N := N) K g l, powerSumCreate (N := N) K g m⁆ = 0 :=
  (Ring.lie_def _ _).trans (sub_eq_zero.mpr (powerSumCreate_mul_comm l m))
/-- Ladder relation `[A_1^-, A_l^+] = l A_{l-1}^+` for `1 ≤ l`. -/
theorem powerSumAnnihil_one_comm_powerSumCreate {N : ℕ} {g : K} {l : ℕ} (hl : 1 ≤ l) :
    ⁅powerSumAnnihil (N := N) K g 1, powerSumCreate (N := N) K g l⁆ =
      (l : K) • powerSumCreate (N := N) K g (l - 1) := by
  rcases l with _ | m; · exact absurd hl (by decide)
  rw [powerSumAnnihil_one, powerSumCreate_def, powerSumCreate_def, lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ⁅∑ i : Fin N, annihilOp K g i, createOp K g j⁆ = 1 := by
    rw [sum_lie]; simp_rw [annihilOp_comm_createOp _ j, sum_exchangeMat_col]
  rw [lie_pow_of_commute (K := K) h1 (Commute.one_left _) (m + 1), one_mul]
/-- Special case `[A_1^-, A_1^+] = N \cdot 1`. -/
theorem powerSumAnnihil_one_comm_powerSumCreate_one {N : ℕ} {g : K} :
    ⁅powerSumAnnihil (N := N) K g 1, powerSumCreate (N := N) K g 1⁆ =
      (N : K) • (1 : ConfigOp N K) := by rw [powerSumAnnihil_one_comm_powerSumCreate (le_refl 1),
  Nat.sub_self, Nat.cast_one, one_smul, powerSumCreate_zero]

end HamiltonianAndLadder

section GroundAndFockStates

/-- Ground-state energy `E_0 = \frac{1}{2} g N (N - 1) + \frac{1}{2} N`. -/
def groundEnergy (N : ℕ) (g : ℝ) : ℝ := g * N * (N - 1) / 2 + (N : ℝ) / 2
theorem groundEnergy_def (N : ℕ) (g : ℝ) :
    groundEnergy N g = g * N * (N - 1) / 2 + (N : ℝ) / 2 := by rfl
/-- Unnormalized ground state `|0\rangle = e^{-r^2 / 2} \prod_{i < j} |x_i - x_j|^g`. -/
def groundState {N : ℕ} (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    SmoothConfigFun N K := gaussianFun K * vandermondeFun g K
theorem groundState_def {N : ℕ} (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] : groundState (N := N) g K = gaussianFun K * vandermondeFun g K := by rfl
@[simp] theorem groundState_apply {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (x : configOpens N) :
    groundState g K x = gaussianFun K x * vandermondeFun g K x := by simp [groundState_def]
/-- Pointwise non-vanishing of the ground state `|0\rangle` on `configSpace N`. -/
theorem groundState_ne_zero {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (x : configOpens N) : groundState g K x ≠ 0 := groundState_apply
  (K := K) g x ▸ mul_ne_zero (gaussianFun_ne_zero x) (vandermondeFun_ne_zero g x)
/-- Existence of a configuration point where the ground state `|0\rangle` is nonzero. -/
theorem exists_groundState_ne_zero (N : ℕ) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] : ∃ x : configOpens N, groundState g K x ≠ 0 :=
  ⟨⟨fun i ↦ (i : ℝ), mem_configSpace_iff.mpr fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩,
    groundState_ne_zero g _⟩
/-- Non-vanishing of the ground state `|0\rangle` in `SmoothConfigFun N K`. -/
theorem groundState_fun_ne_zero {N : ℕ} (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] : groundState (N := N) g K ≠ 0 :=
  let ⟨_, hx⟩ := exists_groundState_ne_zero N g K; fun h0 ↦ hx (by simp [h0])

/-- Permutation invariance `P_\sigma |0\rangle = |0\rangle` of the ground state. -/
theorem permOp_groundState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (σ : Equiv.Perm (Fin N)) :
    permOp K σ (groundState g K) = groundState g K := by
  rw [groundState_def, permOp_mul_apply, permOp_gaussianFun, permOp_vandermondeFun]
/-- Swap invariance `s_{ij} |0\rangle = |0\rangle` of the ground state. -/
theorem swapOp_groundState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (i j : Fin N) : swapOp K i j (groundState g K) = groundState g K :=
  swapOp_eq_permOp (K := K) i j ▸ permOp_groundState g (Equiv.swap i j)
/-- Non-vacuity witness for the bosonic symmetry hypothesis in `calogeroHam_apply_of_symm`:
the ground state `|0\rangle` is nonzero and swap-invariant for every `N` and `g`. -/
theorem exists_symm_ne_zero (N : ℕ) (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    ∃ f : SmoothConfigFun N K, f ≠ 0 ∧ ∀ a b : Fin N, swapOp K a b f = f :=
  ⟨groundState g K, groundState_fun_ne_zero g K, swapOp_groundState g⟩
/-- Ground-state annihilation equation `a_i |0\rangle = 0`. -/
theorem annihilOp_groundState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (i : Fin N) : annihilOp K (algebraMap ℝ K g) i (groundState g K) = 0 := by
  rw [annihilOp_apply, dunklOp_apply, groundState_def, partialDerivOp_mul,
    partialDerivOp_gaussianFun, partialDerivOp_vandermondeFun]
  simp_rw [← groundState_def, swapOp_groundState, ← Finset.sum_mul, groundState_def]
  exact smul_eq_zero_of_right _ (by simp only [Algebra.smul_def]; ring)
/-- Eigenvalue action `S |0\rangle = -\frac{1}{2} g N (N - 1) |0\rangle` on the ground state. -/
theorem exchangeSum_groundState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] : exchangeSum (N := N) K (algebraMap ℝ K g) (groundState (N := N) g K) =
      algebraMap ℝ K (-g * N * (N - 1) / 2) • groundState g K := by
  rw [exchangeSum_eq, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun p _ ↦
      swapOp_groundState g p.1 p.2, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    ← map_natCast (algebraMap ℝ K), neg_mul, ← map_mul, ← map_neg]; congr 2
  rcases eq_or_ne N 0 with rfl | hN0; · simp
  have h := congrArg (Nat.cast (R := ℝ)) (card_orderedPairs N)
  push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hN0)] at h
  change -(g * ((orderedPairs N).card : ℝ)) = _; linear_combination -g / 2 * h
/-- Ground-state eigenvalue equation `H |0\rangle = E_0 |0\rangle`. -/
theorem calogeroHam_groundState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] : calogeroHam (N := N) K (algebraMap ℝ K g) (groundState (N := N) g K) =
      algebraMap ℝ K (groundEnergy N g) • groundState g K := by
  rw [calogeroHam_eq_sum_create_mul_annihil, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, one_apply_eq_self, Finset.sum_eq_zero (fun i _ ↦ by
      rw [mul_apply_eq_comp, annihilOp_groundState g i, map_zero]), zero_add,
    exchangeSum_groundState, ← sub_smul, groundEnergy_def]
  congr 1; simp only [← map_ofNat (algebraMap ℝ K), ← map_natCast (algebraMap ℝ K),
    ← map_div₀ (algebraMap ℝ K), ← map_sub]; congr 1; ring

section
variable {N : ℕ} {g : ℝ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma calogeroHam_prod_eigenstate (P : ConfigOp N K) (e : ℝ)
    (hlie : ⁅calogeroHam (N := N) K (algebraMap ℝ K g), P⁆ = algebraMap ℝ K e • P) :
    calogeroHam (N := N) K (algebraMap ℝ K g) (P (groundState g K)) =
      algebraMap ℝ K (groundEnergy N g + e) • P (groundState g K) := by
  have hP : calogeroHam (N := N) K (algebraMap ℝ K g) * P =
      algebraMap ℝ K e • P + P * calogeroHam (N := N) K (algebraMap ℝ K g) := by
    rw [← hlie, Ring.lie_def, sub_add_cancel]
  rw [← mul_apply_eq_comp, hP, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    calogeroHam_groundState, map_smul, ← add_smul, map_add, add_comm]
private lemma calogeroHam_comm_pow {g : K} {X : ConfigOp N K}
    (h : ⁅calogeroHam (N := N) K g, X⁆ = X) (n : ℕ) :
    ⁅calogeroHam (N := N) K g, X ^ n⁆ = (n : K) • X ^ n := by
  nth_rw 2 [← one_smul K X] at h; simpa using lie_pow_of_lie_eq_smul h n
private lemma psc_comm (g : K) {a b : Fin N} (m n : ℕ) : Commute
    (powerSumCreate (N := N) K g (a.1 + 1) ^ m) (powerSumCreate (N := N) K g (b.1 + 1) ^ n) :=
  Commute.pow_pow (powerSumCreate_mul_comm (a.1 + 1) (b.1 + 1)) m n
end
private abbrev pscPow {N : ℕ} (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (l : Fin N) (m : ℕ) : ConfigOp N K :=
  powerSumCreate (N := N) K (algebraMap ℝ K g) (l.1 + 1) ^ m
private def fockProd {N : ℕ} (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (n : Fin N → ℕ) : ConfigOp N K :=
  Finset.univ.noncommProd (fun i : Fin N ↦ createOp K (algebraMap ℝ K g) i ^ n i)
    (fun i _ j _ _ ↦ Commute.pow_pow (createOp_mul_comm i j) _ _)
private def symFockProd {N : ℕ} (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) : ConfigOp N K :=
  Finset.univ.noncommProd (fun l : Fin N ↦ pscPow g K l (k l)) (fun _ _ _ _ _ ↦ psc_comm _ _ _)

/-- Distinguishable Fock eigenstate `|{\bf n}\rangle = \prod_i (a_i^+)^{n_i} |0\rangle`. -/
def fockState {N : ℕ} (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (n : Fin N → ℕ) : SmoothConfigFun N K := fockProd g K n (groundState g K)
theorem fockState_def {N : ℕ} (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (n : Fin N → ℕ) : fockState g K n = (Finset.univ.noncommProd
      (fun i : Fin N ↦ createOp K (algebraMap ℝ K g) i ^ n i)
      (fun i _ j _ _ ↦ Commute.pow_pow (createOp_mul_comm i j) _ _)) (groundState g K) := by rfl
@[simp] theorem fockState_zero {N : ℕ} (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] : fockState (N := N) g K 0 = groundState g K := by
  have h1 : fockProd (N := N) g K 0 = 1 :=
    (Finset.noncommProd_eq_pow_card Finset.univ _ _ 1 fun _ _ ↦ by simp).trans (one_pow _)
  rw [fockState, h1, one_apply_eq_self]
/-- Energy eigenvalue of a distinguishable Fock state `|{\bf n}\rangle`. -/
theorem calogeroHam_fockState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) :
    calogeroHam (N := N) K (algebraMap ℝ K g) (fockState g K n) =
      algebraMap ℝ K (groundEnergy N g + ∑ i : Fin N, (n i : ℝ)) • fockState g K n := by
  refine calogeroHam_prod_eigenstate _ _ ?_; rw [map_sum]; simp_rw [map_natCast]
  exact lie_noncommProd_smul Finset.univ _ _ _ (fun i ↦ (n i : K)) fun i _ ↦
    calogeroHam_comm_pow (calogeroHam_comm_createOp _ i) (n i)

/-- Bosonic symmetric Fock eigenstate
`|{\bf k}\rangle_{\mathrm{sym}} = \prod_{l=1}^N (A_l^+)^{k_l} |0\rangle`. -/
def symFockState {N : ℕ} (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (k : Fin N → ℕ) : SmoothConfigFun N K := symFockProd g K k (groundState g K)
theorem symFockState_def {N : ℕ} (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) : symFockState g K k = (Finset.univ.noncommProd
      (fun l : Fin N ↦ powerSumCreate K (algebraMap ℝ K g) (l.1 + 1) ^ k l)
      (fun a _ b _ _ ↦ Commute.pow_pow (powerSumCreate_mul_comm (a.1 + 1) (b.1 + 1)) _ _))
      (groundState g K) := by rfl
@[simp] theorem symFockState_zero {N : ℕ} (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] : symFockState (N := N) g K 0 = groundState g K := by
  have h1 : symFockProd (N := N) g K 0 = 1 :=
    (Finset.noncommProd_eq_pow_card Finset.univ _ _ 1 fun _ _ ↦ by simp).trans (one_pow _)
  rw [symFockState, h1, one_apply_eq_self]
private lemma calogeroHam_comm_powerSumCreate {N : ℕ} {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (g : K) (l : ℕ) : ⁅calogeroHam (N := N) K g,
      powerSumCreate (N := N) K g l⁆ = (l : K) • powerSumCreate (N := N) K g l := by
  rw [powerSumCreate_def, lie_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ calogeroHam_comm_pow (calogeroHam_comm_createOp g i) l
/-- Energy eigenvalue of a bosonic symmetric Fock state `|{\bf k}\rangle_{\mathrm{sym}}`. -/
theorem calogeroHam_symFockState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) :
    calogeroHam (N := N) K (algebraMap ℝ K g) (symFockState g K k) =
      algebraMap ℝ K (groundEnergy N g + ∑ l : Fin N, (((l.1 + 1) * k l : ℕ) : ℝ)) •
        symFockState g K k := by
  refine calogeroHam_prod_eigenstate _ _ ?_; rw [map_sum]; simp_rw [map_natCast]
  exact lie_noncommProd_smul Finset.univ _ _ _ (fun l ↦ (((l.1 + 1) * k l : ℕ) : K)) fun l _ ↦ by
    rw [lie_pow_of_lie_eq_smul (calogeroHam_comm_powerSumCreate (algebraMap ℝ K g) (l.1 + 1))]
    simp [Nat.cast_mul, mul_comm]

private lemma permOp_mul_createOp_pow {N : ℕ} {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (σ : Equiv.Perm (Fin N)) (g : K) (i : Fin N) :
    ∀ l : ℕ, permOp K σ * createOp K g i ^ l = createOp K g (σ i) ^ l * permOp K σ
  | 0 => by simp
  | l + 1 => by
    rw [pow_succ', ← mul_assoc, permOp_mul_createOp, mul_assoc,
      permOp_mul_createOp_pow σ g i l, ← mul_assoc, ← pow_succ']

/-- Permutation invariance `[P_\sigma, A_l^+] = 0` of symmetric creation modes. -/
theorem permOp_mul_powerSumCreate {N : ℕ} {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (σ : Equiv.Perm (Fin N)) (g : K) (l : ℕ) :
    permOp K σ * powerSumCreate (N := N) K g l = powerSumCreate (N := N) K g l * permOp K σ := by
  rw [powerSumCreate_def, Finset.mul_sum, Finset.sum_mul]
  simp_rw [permOp_mul_createOp_pow]
  exact Equiv.sum_comp σ fun i ↦ createOp K g i ^ l * permOp K σ

private lemma commute_noncommProd_left {ι A : Type*} [Monoid A] (s : Finset ι) (a : A)
    (f : ι → A) (hcomm : (s : Set ι).Pairwise fun i j ↦ Commute (f i) (f j))
    (ha : ∀ i ∈ s, Commute a (f i)) : Commute a (s.noncommProd f hcomm) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have hcomm' := hcomm.mono (Finset.subset_insert x s)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hx,
      Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) hcomm']
    exact (ha x (Finset.mem_insert_self x s)).mul_right
      (ih hcomm' fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))

/-- Permutation invariance
`P_\sigma |{\bf k}\rangle_{\mathrm{sym}} = |{\bf k}\rangle_{\mathrm{sym}}`. -/
theorem permOp_symFockState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (σ : Equiv.Perm (Fin N)) (k : Fin N → ℕ) :
    permOp K σ (symFockState g K k) = symFockState g K k := by
  have hc : Commute (permOp K σ) (symFockProd g K k) :=
    commute_noncommProd_left Finset.univ _ _ _ fun l _ ↦
      Commute.pow_right (permOp_mul_powerSumCreate σ _ (l.1 + 1)) (k l)
  rw [symFockState, ← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, permOp_groundState]

/-- Exchange invariance `s_{ab} |{\bf k}\rangle_{\mathrm{sym}} = |{\bf k}\rangle_{\mathrm{sym}}`.
-/
theorem swapOp_symFockState {N : ℕ} (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (a b : Fin N) (k : Fin N → ℕ) :
    swapOp K a b (symFockState g K k) = symFockState g K k :=
  swapOp_eq_permOp (K := K) a b ▸ permOp_symFockState g (Equiv.swap a b) k

private lemma symFockProd_mul_erase {N : ℕ} (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (b : Fin N) (m : ℕ) (k : Fin N → ℕ) :
    pscPow g K b m * (Finset.univ.erase b).noncommProd (fun l : Fin N ↦ pscPow g K l (k l))
        (fun _ _ _ _ _ ↦ psc_comm _ _ _) = symFockProd g K (Function.update k b m) := by
  refine Eq.trans (congrArg (pscPow g K b m * ·) (Finset.noncommProd_congr rfl (fun j hj ↦
    congrArg (pscPow g K j) (Function.update_of_ne (Finset.mem_erase.mp hj).1 m k).symm) _)) ?_
  simpa [symFockProd, Function.update_self] using Finset.mul_noncommProd_erase Finset.univ
    (Finset.mem_univ b) (fun l ↦ pscPow g K l (Function.update k b m l)) _
private lemma powerSumCreate_mul_symFockProd {N : ℕ} (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (b : Fin N) (k : Fin N → ℕ) :
    powerSumCreate (N := N) K (algebraMap ℝ K g) (b.1 + 1) * symFockProd g K k =
      symFockProd g K (k + Pi.single b 1) := by
  rw [symFockProd, ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ b)
      (fun l ↦ pscPow g K l (k l)) (fun _ _ _ _ _ ↦ psc_comm _ _ _), ← mul_assoc, ← pow_succ',
    show k + Pi.single b 1 = Function.update k b (k b + 1) by
      ext j; by_cases h : j = b <;> simp [h]]
  exact symFockProd_mul_erase g K b (k b + 1) k
/-- Action of `A_1^-` on `|{\bf k}\rangle_{\mathrm{sym}}`, with `N k_1` in the `l = 1` term. -/
theorem powerSumAnnihil_one_symFockState {N : ℕ} (hN : 0 < N) (g : ℝ)
    {K : Type*} [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ) :
    powerSumAnnihil K (algebraMap ℝ K g) 1 (symFockState g K k) =
      ((N * k ⟨0, hN⟩ : ℕ) : K) • symFockState g K (k - Pi.single ⟨0, hN⟩ 1) +
        ∑ l ∈ (Finset.univ : Finset (Fin N)).filter (fun l ↦ 0 < l.1 ∧ k l ≠ 0),
          (((l.1 + 1) * k l : ℕ) : K) • symFockState g K (k - Pi.single l 1 +
            Pi.single ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩ 1) := by
  let gK := algebraMap ℝ K g; let A1 := powerSumAnnihil (N := N) K gK 1; let l0 : Fin N := ⟨0, hN⟩
  let D (l : Fin N) : ConfigOp N K := (((l.1 + 1) * k l : ℕ) : K) •
    (powerSumCreate K gK l.1 * pscPow g K l (k l - 1))
  have hlie := lie_noncommProd_deriv Finset.univ A1 (fun l ↦ pscPow g K l (k l)) D
    (fun _ _ _ _ _ ↦ psc_comm _ _ _) (fun a _ b _ ↦ Commute.smul_left (Commute.mul_left
      (Commute.pow_right (powerSumCreate_mul_comm a.1 (b.1 + 1)) _) (psc_comm _ _ _)) _)
    fun l _ ↦ by
      have h1 : ⁅A1, powerSumCreate (N := N) K gK (l.1 + 1)⁆ =
          ((l.1 + 1 : ℕ) : K) • powerSumCreate K gK l.1 := by
        simpa [Nat.add_sub_cancel] using powerSumAnnihil_one_comm_powerSumCreate
          (N := N) (K := K) (g := gK) (Nat.succ_pos l.1)
      have hr := lie_pow_of_commute (K := K) h1
        (Commute.smul_left (powerSumCreate_mul_comm l.1 (l.1 + 1)) _) (k l)
      rwa [smul_mul_assoc, smul_smul, ← Nat.cast_mul, mul_comm (k l)] at hr
  have hsub (l : Fin N) : k - Pi.single l 1 = Function.update k l (k l - 1) := by
    ext j; by_cases h : j = l <;> simp [h]
  have hA0 : A1 (groundState g K) = 0 := by
    dsimp only [A1, gK]
    rw [powerSumAnnihil_one, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ annihilOp_groundState (K := K) g i
  rw [show A1 (symFockState g K k) = (⁅A1, symFockProd g K k⁆) (groundState g K) by
      simp [symFockState, Ring.lie_def, mul_apply_eq_comp, hA0],
    symFockProd, hlie, LinearMap.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l0)]
  congr 1
  · have hD0 : D l0 = ((N * k l0 : ℕ) : K) • pscPow g K l0 (k l0 - 1) := by
      dsimp [D, l0, pscPow]; rw [one_mul, powerSumCreate_zero, smul_mul_assoc, one_mul, smul_smul,
        mul_comm (k l0 : K), ← Nat.cast_mul]
    rw [hD0, smul_mul_assoc, LinearMap.smul_apply, symFockProd_mul_erase g K l0 (k l0 - 1) k,
      ← hsub l0]; rfl
  · rw [← Finset.filter_filter, show (Finset.univ : Finset (Fin N)).filter (fun l ↦ 0 < l.1) =
        Finset.univ.erase l0 from by ext l; simp [l0, Fin.ext_iff, Nat.pos_iff_ne_zero],
      Finset.sum_filter]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    by_cases hkl : k l = 0; · simp [D, hkl]
    have hlpos : 0 < l.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h0)
    simp only [hkl, ne_eq, not_false_eq_true, ↓reduceIte, D, smul_mul_assoc, LinearMap.smul_apply]
    refine congrArg (_ • ·) (congrArg (fun P : ConfigOp N K ↦ P (groundState g K)) ?_)
    rw [mul_assoc, symFockProd_mul_erase g K l (k l - 1) k, ← hsub l]
    simpa [Nat.sub_add_cancel hlpos] using powerSumCreate_mul_symFockProd g K
      ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩ (k - Pi.single l 1)

/-- Counterexample showing the literal `1 \cdot k_1` indexing in the center-of-mass lowering
action on symmetric Fock states fails for `N ≥ 2`. -/
theorem erratum_L435_A1_disproof {N : ℕ} (hN : 2 ≤ N) (g : ℝ)
    (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    let e0 : Fin N → ℕ := Pi.single ⟨0, by omega⟩ 1
    powerSumAnnihil K (algebraMap ℝ K g) 1 (symFockState g K e0) ≠
      ∑ l ∈ (Finset.univ : Finset (Fin N)).filter (fun l ↦ e0 l ≠ 0),
        (((l.1 + 1) * e0 l : ℕ) : K) • symFockState g K
          (if hl : l.1 = 0 then e0 - Pi.single l 1
           else e0 - Pi.single l 1 +
             Pi.single ⟨l.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩ 1) := by
  intro e0 heq; have hNpos : 0 < N := by omega
  let l0 : Fin N := ⟨0, hNpos⟩
  have he0 : e0 - Pi.single l0 1 = 0 := by ext i; simp [e0, l0]
  have hfilt : (Finset.univ : Finset (Fin N)).filter (fun l ↦ e0 l ≠ 0) = {l0} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e0]
    exact ⟨fun h ↦ by by_contra hne; exact h (Pi.single_eq_of_ne hne _),
      fun h ↦ by subst h; simp [l0]⟩
  rw [powerSumAnnihil_one_symFockState hNpos g e0, Finset.filter_eq_empty_iff.mpr
      fun l _ ⟨hp, hn⟩ ↦ hn (Pi.single_eq_of_ne (fun h ↦ by simp [h] at hp) _),
    Finset.sum_empty, add_zero, show (⟨0, hNpos⟩ : Fin N) = l0 from rfl,
    show e0 l0 = 1 by simp [e0, l0], mul_one, he0, symFockState_zero, hfilt,
    Finset.sum_singleton] at heq
  simp only [show l0.1 = 0 from rfl, ↓reduceDIte, he0, symFockState_zero,
    show e0 l0 = 1 by simp [e0, l0], zero_add, mul_one, Nat.cast_one, one_smul] at heq
  obtain ⟨x, hx⟩ := exists_groundState_ne_zero N g K
  have hN1 : (N : K) = 1 :=
    mul_right_cancel₀ hx (by simpa using congrArg (fun φ : SmoothConfigFun N K ↦ φ x) heq)
  exact natCast_ne_zero_K K (show N - 1 ≠ 0 by omega)
    (by rw [Nat.cast_sub (by omega), hN1, Nat.cast_one, sub_self])

end GroundAndFockStates

end Papers.arxiv_2306_17677
