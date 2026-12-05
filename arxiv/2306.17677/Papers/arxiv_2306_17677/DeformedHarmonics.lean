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

public import Papers.arxiv_2306_17677.DunklAlgebra
public import PaperLib.Combinatorics.SymmetricFunction.Jack.Dunkl

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shifted Dunkl Operators and Deformed Harmonic Polynomials

Formalizes Section 3.1 (`\eqref{H0}`–`\eqref{dep}`, L821–936) and Appendix B
(`\eqref{a}`–`\eqref{delta'}`, L1656–1760) of `arXiv:2306.17677v1`: the free generalized
Calogero-Moser Hamiltonian `H_0 = -\frac{1}{2} \nabla^2`, the Vandermonde similarity
transformation to the shifted Dunkl operator `\nabla'_i` and `H'_0`, commutativity and
equivariance of `\nabla'_i`, the deformed Leibniz rule, radial harmonicity of `r^{-2(E_0 - 1)}`,
deformed harmonic polynomials `h_{\bf n}` and symmetric counterparts `h_{\bf k}^{\mathrm{sym}}`,
and their linear dependence `\sum_i h_{{\bf n} + 2{\bf e}_i} = 0`.

## Main declarations

- `Papers.arxiv_2306_17677.calogeroFreeHam`, `Papers.arxiv_2306_17677.shiftedDunklOp`,
  `Papers.arxiv_2306_17677.shiftedCalogeroFreeHam`: free Hamiltonian and shifted operators.
- `Papers.arxiv_2306_17677.dunklOp_mul_vandermondeFun`,
  `Papers.arxiv_2306_17677.calogeroFreeHam_mul_vandermondeFun`,
  `Papers.arxiv_2306_17677.shiftedCalogeroFreeHam_eq_expanded`: similarity conjugation.
- `Papers.arxiv_2306_17677.shiftedDunklOp_mul`,
  `Papers.arxiv_2306_17677.sum_antiComm_coord_shiftedDunkl`,
  `Papers.arxiv_2306_17677.shiftedLaplacian_ground_rPowFun`: deformed Leibniz and radial
  harmonicity.
- `Papers.arxiv_2306_17677.deformedHarmonicPoly`,
  `Papers.arxiv_2306_17677.deformedHarmonicPoly_linearDep`,
  `Papers.arxiv_2306_17677.symDeformedHarmonicPoly`: deformed harmonic polynomials.

## Source correspondence

- `main.tex`, Section 3.1 (`\eqref{H0}`–`\eqref{dep}`,
  L821–936) and Appendix B (`\eqref{a}`–`\eqref{delta'}`, L1656–1760).

## Formalization notes

None.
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
private lemma natCast_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    {n : ℕ} (hn : n ≠ 0) : (n : K) ≠ 0 :=
  fun h ↦ hn (Nat.cast_injective ((RingHom.injective (algebraMap ℝ K)) (by simpa using h)))
private lemma two_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (2 : K) ≠ 0 := by simpa using natCast_ne_zero_K K (by decide : 2 ≠ 0)
private lemma card_orderedPairs (N : ℕ) : 2 * (orderedPairs N).card = N * (N - 1) := by
  simpa [Finset.card_erase_of_mem (Finset.mem_univ _), two_mul] using
    (sum_erase_eq_sum_pairs (fun _ _ : Fin N ↦ (1 : ℕ))).symm
private lemma invDiffFun_cycle_sum {N : ℕ} (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    invDiffFun K a b * invDiffFun K b c + invDiffFun K b c * invDiffFun K c a +
      invDiffFun K c a * invDiffFun K a b = 0 := by
  ext x; simp only [add_apply, mul_apply, map_sub,
    zero_apply, invDiffFun_apply_of_ne K hab, invDiffFun_apply_of_ne K hbc,
    invDiffFun_apply_of_ne K hac.symm]
  have hne {u v : Fin N} (huv : u ≠ v) : algebraMap ℝ K (x.1 u) - algebraMap ℝ K (x.1 v) ≠ 0 :=
    fun h ↦ sub_ne_zero_of_mem_configSpace x.2 huv
      ((RingHom.injective (algebraMap ℝ K)) (by simpa [map_sub] using h))
  field_simp [hne hab, hne hbc, hne hac.symm]; ring

section
variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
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
end

private lemma ring_add_lie {A : Type*} [Ring A] (x y z : A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_smul_lie {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (c : K) (x y : A) :
    ⁅c • x, y⁆ = c • ⁅x, y⁆ := by simp [Ring.lie_def, smul_sub]
private lemma sum_lie {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (b : A) :
    ⁅∑ i ∈ s, f i, b⁆ = ∑ i ∈ s, ⁅f i, b⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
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

end AlgebraicHelpers

section ShiftedDunklAndFreeHam

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

/-- Free generalized Calogero-Moser Hamiltonian `H_0 = -\frac{1}{2} \nabla^2`. -/
def calogeroFreeHam (g : K) : ConfigOp N K := -(1 / 2 : K) • ∑ i : Fin N, dunklOp K g i ^ 2
private abbrev shiftedExchangeTerm (a b : Fin N) : ConfigOp N K :=
  invDiffMulOp K a b * (1 - swapOp K a b)
private abbrev shiftedExchangePart (i : Fin N) : ConfigOp N K :=
  ∑ j ∈ Finset.univ.erase i, shiftedExchangeTerm K i j
/-- Shifted Dunkl operator
`\nabla'_i = \partial_i + g \sum_{j \ne i} \frac{1}{x_i - x_j}(1 - s_{ij})`. -/
def shiftedDunklOp (g : K) (i : Fin N) : ConfigOp N K :=
  partialDerivOp i + g • ∑ j ∈ Finset.univ.erase i, invDiffMulOp K i j * (1 - swapOp K i j)
/-- Shifted free Calogero-Moser Hamiltonian `H'_0 = -\frac{1}{2} \nabla'^2`. -/
def shiftedCalogeroFreeHam (g : K) : ConfigOp N K :=
  -(1 / 2 : K) • ∑ i : Fin N, shiftedDunklOp K g i ^ 2
variable {K}

theorem calogeroFreeHam_def (g : K) :
    calogeroFreeHam (N := N) K g = -(1 / 2 : K) • ∑ i : Fin N, dunklOp K g i ^ 2 := by rfl
theorem shiftedDunklOp_def (g : K) (i : Fin N) : shiftedDunklOp K g i = partialDerivOp i +
    g • ∑ j ∈ Finset.univ.erase i, invDiffMulOp K i j * (1 - swapOp K i j) := by rfl
@[simp] theorem shiftedDunklOp_apply (g : K) (i : Fin N) (f : SmoothConfigFun N K) :
    shiftedDunklOp K g i f = partialDerivOp i f +
      g • ∑ j ∈ Finset.univ.erase i, invDiffFun K i j * (f - swapOp K i j f) := by
  simp [shiftedDunklOp_def]
theorem shiftedCalogeroFreeHam_def (g : K) : shiftedCalogeroFreeHam (N := N) K g =
    -(1 / 2 : K) • ∑ i : Fin N, shiftedDunklOp K g i ^ 2 := by rfl

/-- Similarity intertwining `\nabla_i (\phi f) = \phi \nabla'_i f`. -/
theorem dunklOp_mul_vandermondeFun_apply (g : ℝ) (i : Fin N) (f : SmoothConfigFun N K) :
    dunklOp K (algebraMap ℝ K g) i (vandermondeFun g K * f) =
      vandermondeFun g K * shiftedDunklOp K (algebraMap ℝ K g) i f := by
  rw [dunklOp_apply, shiftedDunklOp_apply, partialDerivOp_mul, partialDerivOp_vandermondeFun,
    mul_add, mul_smul_comm, Finset.mul_sum]
  simp_rw [swapOp_mul_apply, swapOp_vandermondeFun, smul_mul_assoc, mul_sub,
    Finset.sum_sub_distrib, smul_sub]
  have h1 : (∑ j ∈ Finset.univ.erase i, invDiffFun K i j) * vandermondeFun g K * f =
      ∑ j ∈ Finset.univ.erase i, vandermondeFun g K * (invDiffFun K i j * f) := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ j ∈ Finset.univ.erase i, invDiffFun K i j * (vandermondeFun g K * swapOp K i j f) =
      ∑ j ∈ Finset.univ.erase i, vandermondeFun g K * (invDiffFun K i j * swapOp K i j f) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; abel
/-- Similarity intertwining of `dunklOp` and `shiftedDunklOp` as operators. -/
theorem dunklOp_mul_vandermondeFun (g : ℝ) (i : Fin N) :
    mulOp (vandermondeFun (-g) K) * dunklOp K (algebraMap ℝ K g) i * mulOp (vandermondeFun g K) =
      shiftedDunklOp K (algebraMap ℝ K g) i := by
  ext f; simp only [mul_apply_eq_comp, mulOp_apply, dunklOp_mul_vandermondeFun_apply]
  rw [← mul_assoc, mul_comm (vandermondeFun (-g) K), vandermondeFun_mul_neg, one_mul]
theorem calogeroFreeHam_mul_vandermondeFun_apply (g : ℝ) (f : SmoothConfigFun N K) :
    calogeroFreeHam (N := N) K (algebraMap ℝ K g) (vandermondeFun g K * f) =
      vandermondeFun g K * shiftedCalogeroFreeHam (N := N) K (algebraMap ℝ K g) f := by
  rw [calogeroFreeHam_def, shiftedCalogeroFreeHam_def, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply, mul_smul_comm, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [pow_two, pow_two, mul_apply_eq_comp,
    mul_apply_eq_comp, dunklOp_mul_vandermondeFun_apply, dunklOp_mul_vandermondeFun_apply])
/-- Similarity conjugation `H'_0 = \phi^{-1} H_0 \phi`. -/
theorem calogeroFreeHam_mul_vandermondeFun (g : ℝ) :
    mulOp (vandermondeFun (-g) K) * calogeroFreeHam (N := N) K (algebraMap ℝ K g) *
        mulOp (vandermondeFun g K) = shiftedCalogeroFreeHam (N := N) K (algebraMap ℝ K g) := by
  ext f; simp only [mul_apply_eq_comp, mulOp_apply, calogeroFreeHam_mul_vandermondeFun_apply]
  rw [← mul_assoc, mul_comm (vandermondeFun (-g) K), vandermondeFun_mul_neg, one_mul]

private lemma shiftedExchangeTerm_sq_zero (a b : Fin N) :
    shiftedExchangeTerm K a b * shiftedExchangeTerm K a b = 0 := by
  ext f; simp only [shiftedExchangeTerm, mul_apply_eq_comp, invDiffMulOp_apply,
    LinearMap.sub_apply, one_apply_eq_self, map_sub, swapOp_mul_apply, swapOp_invDiffFun,
    Equiv.swap_apply_left, Equiv.swap_apply_right, LinearMap.zero_apply]
  have hsq : swapOp K a b (swapOp K a b f) = f := by
    rw [← mul_apply_eq_comp, swapOp_sq]; simp
  rw [hsq, invDiffFun_swap K a b]; ring_nf
private lemma shiftedExchangeTerm_mul_of_ne {i a b : Fin N} (hib : i ≠ b) (hab : a ≠ b) :
    shiftedExchangeTerm K i a * shiftedExchangeTerm K i b =
      mulOp (invDiffFun K i a * invDiffFun K i b) * (1 - swapOp K i b) -
        mulOp (invDiffFun K i a * invDiffFun K a b) * swapOp K i a +
        mulOp (invDiffFun K i a * invDiffFun K a b) * (swapOp K i a * swapOp K i b) := by
  ext f; simp only [shiftedExchangeTerm, LinearMap.add_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, invDiffMulOp_apply, mulOp_apply, one_apply_eq_self, map_sub,
    swapOp_mul_apply, swapOp_invDiffFun, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hib.symm hab.symm]
  ring_nf
private lemma sum_distinct_triples (T : Fin N → Fin N → Fin N → ConfigOp N K)
    (hT : ∀ {i a b : Fin N}, i ≠ a → i ≠ b → a ≠ b → T i a b + T a b i + T b i a = 0) :
    ∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a, T i a b = 0 := by
  let U (i a b : Fin N) : ConfigOp N K := if i = a ∨ i = b ∨ a = b then 0 else T i a b
  have hS : (∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
      T i a b) = ∑ i, ∑ a, ∑ b, U i a b := by
    simp_rw [sum_erase_eq_ite Finset.univ _ (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rcases eq_or_ne a i with rfl | hai; · simp [U]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, sum_erase_eq_ite _ a
      (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ _⟩), sum_erase_eq_ite _ i (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases eq_or_ne b i with rfl | h1 <;> [simp [U]; rcases eq_or_ne b a with rfl | h2 <;>
      [simp [U]; simp [U, hai.symm, h1, h1.symm, h2, h2.symm]]]
  have hrot (F : Fin N → Fin N → Fin N → ConfigOp N K) :
      ∑ i, ∑ a, ∑ b, F i a b = ∑ i, ∑ a, ∑ b, F b i a :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  have h3 : (3 : K) • ∑ i, ∑ a, ∑ b, U i a b = ∑ i, ∑ a, ∑ b, (U i a b + U a b i + U b i a) := by
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    nth_rw 3 [hrot U]; nth_rw 2 [hrot U]; nth_rw 2 [hrot fun i a b ↦ U b i a]
    simp only [Finset.sum_add_distrib]; rw [add_right_comm]
  rw [hS]; refine (smul_eq_zero.mp (h3.trans (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero
    fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_))).resolve_left (natCast_ne_zero_K K (by decide))
  rcases eq_or_ne i a with rfl | hia; · simp [U]
  rcases eq_or_ne i b with rfl | hib; · simp [U]
  rcases eq_or_ne a b with rfl | hab; · simp [U]
  simpa [U, hia, hib, hab, hia.symm, hib.symm, hab.symm] using hT hia hib hab
private lemma sum_shiftedExchangePart_sq_zero :
    ∑ i : Fin N, shiftedExchangePart K i * shiftedExchangePart K i = 0 := by
  have hexp (i : Fin N) : shiftedExchangePart K i * shiftedExchangePart K i =
      ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        shiftedExchangeTerm K i a * shiftedExchangeTerm K i b := by
    rw [shiftedExchangePart, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.add_sum_erase _ _ ha, shiftedExchangeTerm_sq_zero, zero_add]
  simp_rw [hexp]; refine sum_distinct_triples _ fun {i a b} hia hib hab ↦ ?_
  rw [shiftedExchangeTerm_mul_of_ne hib hab, shiftedExchangeTerm_mul_of_ne hia.symm hib.symm,
    shiftedExchangeTerm_mul_of_ne hab.symm hia]
  have hs (x y z w : Fin N) (h : swapOp K x y * swapOp K z w = swapOp K i a * swapOp K i b) :
      ∀ f, swapOp K x y (swapOp K z w f) = swapOp K i a (swapOp K i b f) := fun f ↦ by
    simpa [mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe h) f
  have h1 := hs a b a i (by
    rw [swapOp_comm K a b, swapOp_cycle_mul hab.symm hib.symm hia.symm, swapOp_comm K i a])
  have h2 := hs b i b a (by rw [swapOp_comm K b i, swapOp_cycle_mul hib hia hab.symm,
    swapOp_cycle_mul hab.symm hib.symm hia.symm, swapOp_comm K i a])
  have hpf := invDiffFun_cycle_sum K hia hib hab; rw [invDiffFun_swap K i b] at hpf
  ext f x; have hx := congrArg (fun φ : SmoothConfigFun N K ↦ φ x) hpf
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, mulOp_apply,
    one_apply_eq_self, LinearMap.zero_apply]; rw [h1, h2]
  simp only [swapOp_comm K a i, swapOp_comm K b a, swapOp_comm K b i, invDiffFun_swap K i a,
    invDiffFun_swap K i b, invDiffFun_swap K a b, add_apply,
    sub_apply, mul_apply, neg_apply,
    zero_apply] at hx ⊢
  linear_combination -(f x - swapOp K i a (swapOp K i b f) x) * hx
private lemma shiftedDunklOp_eq_add (g : K) (i : Fin N) :
    shiftedDunklOp K g i = partialDerivOp i + g • shiftedExchangePart K i := by rfl

/-- Expanded form of the shifted free Calogero-Moser Hamiltonian `H'_0`. -/
theorem shiftedCalogeroFreeHam_eq_expanded (g : K) :
    shiftedCalogeroFreeHam (N := N) K g = -(1 / 2 : K) • laplacianOp K - g •
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        (invDiffMulOp K p.1 p.2 * (partialDerivOp p.1 - partialDerivOp p.2) -
          mulOp (invDiffFun K p.1 p.2 ^ 2) * (1 - swapOp K p.1 p.2)) := by
  have hterm (i j : Fin N) (hij : i ≠ j) :
      partialDerivOp (K := K) i * shiftedExchangeTerm K i j +
        shiftedExchangeTerm K i j * partialDerivOp i =
        invDiffMulOp K i j * ((2 : K) • partialDerivOp i -
          swapOp K i j * (partialDerivOp i + partialDerivOp j)) -
        mulOp (invDiffFun K i j ^ 2) * (1 - swapOp K i j) := by
    ext f; simp only [shiftedExchangeTerm, LinearMap.add_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, invDiffMulOp_apply, mulOp_apply, one_apply_eq_self, map_sub, map_add,
      partialDerivOp_mul, partialDerivOp_invDiffFun i i j hij, ↓reduceIte, neg_smul, one_smul,
      partialDerivOp_swapOp, Equiv.swap_apply_left, two_smul]; ring_nf
  have hlin : ∑ i : Fin N,
      (partialDerivOp i * shiftedExchangePart K i + shiftedExchangePart K i * partialDerivOp i) =
      (2 : K) • ∑ p ∈ orderedPairs N,
        (invDiffMulOp K p.1 p.2 * (partialDerivOp p.1 - partialDerivOp p.2) -
          mulOp (invDiffFun K p.1 p.2 ^ 2) * (1 - swapOp K p.1 p.2)) := by
    simp_rw [shiftedExchangePart, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
        hterm i j (Finset.mem_erase.mp hj).1.symm), sum_erase_eq_sum_pairs,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [invDiffFun_swap K p.1 p.2, invDiffMulOp_swap K p.1 p.2, swapOp_comm K p.2 p.1, neg_sq]
    simp only [two_smul]; noncomm_ring
  have hsq (i : Fin N) : shiftedDunklOp K g i ^ 2 = partialDerivOp i * partialDerivOp i +
      g • (partialDerivOp i * shiftedExchangePart K i +
        shiftedExchangePart K i * partialDerivOp i) +
      (g * g) • (shiftedExchangePart K i * shiftedExchangePart K i) := by
    rw [pow_two, shiftedDunklOp_eq_add]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; abel
  have hc : -(1 / 2 : K) * (g * (2 : K)) = -g := by field_simp [two_ne_zero_K K]
  simp_rw [shiftedCalogeroFreeHam_def, hsq, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← laplacianOp_def, hlin, sum_shiftedExchangePart_sq_zero, smul_zero, add_zero, smul_add,
    smul_smul, hc, neg_smul, sub_eq_add_neg]; rfl

/-- Permutation equivariance of shifted Dunkl operators `\nabla'_i`. -/
theorem permOp_mul_shiftedDunklOp (σ : Equiv.Perm (Fin N)) (g : K) (i : Fin N) :
    permOp K σ * shiftedDunklOp K g i = shiftedDunklOp K g (σ i) * permOp K σ := by
  rw [shiftedDunklOp_def, shiftedDunklOp_def, mul_add, add_mul, permOp_mul_partialDerivOp,
    mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine congrArg (_ + g • ·) ((Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_erase_perm σ i
    fun j ↦ invDiffMulOp K (σ i) j * (1 - swapOp K (σ i) j) * permOp K σ))
  rw [← mul_assoc, permOp_mul_invDiffMulOp, mul_assoc, mul_sub, mul_one, permOp_mul_swapOp]
  nth_rw 1 [← one_mul (permOp K σ)]; rw [← sub_mul, ← mul_assoc]
theorem swapOp_mul_shiftedDunklOp (a b : Fin N) (g : K) (i : Fin N) : swapOp K a b *
    shiftedDunklOp K g i = shiftedDunklOp K g (Equiv.swap a b i) * swapOp K a b :=
  swapOp_eq_permOp (K := K) a b ▸ permOp_mul_shiftedDunklOp (Equiv.swap a b) g i

private lemma partialDerivOp_mul_shiftedExchangePart_add {i j : Fin N} (hij : i ≠ j) :
    partialDerivOp i * shiftedExchangePart K j + shiftedExchangePart K i * partialDerivOp j =
    partialDerivOp j * shiftedExchangePart K i + shiftedExchangePart K j * partialDerivOp i := by
  have expand (a b : Fin N) (hab : a ≠ b) :
      partialDerivOp a * shiftedExchangePart K b + shiftedExchangePart K a * partialDerivOp b =
        mulOp (invDiffFun K a b ^ 2) * (1 - swapOp K a b) +
          invDiffMulOp K a b * (partialDerivOp b - partialDerivOp a) +
          ∑ k ∈ (Finset.univ.erase a).erase b, (shiftedExchangeTerm K b k * partialDerivOp a +
            shiftedExchangeTerm K a k * partialDerivOp b) := by
    ext f; simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      shiftedExchangePart, shiftedExchangeTerm, LinearMap.sum_apply, invDiffMulOp_apply,
      mulOp_apply, one_apply_eq_self]
    have hsum : ∑ k ∈ (Finset.univ.erase a).erase b,
        partialDerivOp a (invDiffFun K b k * (f - swapOp K b k f)) =
        ∑ k ∈ (Finset.univ.erase a).erase b,
          invDiffFun K b k * (partialDerivOp a f - swapOp K b k (partialDerivOp a f)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp only [Finset.mem_erase] at hk
        rw [partialDerivOp_mul, partialDerivOp_invDiffFun a b k hk.1.symm, map_sub,
          partialDerivOp_swapOp, Equiv.swap_apply_of_ne_of_ne hab hk.2.1.symm]
        simp [hab, hk.2.1.symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      map_add, map_sum, partialDerivOp_mul, partialDerivOp_invDiffFun a b a hab.symm, map_sub,
      partialDerivOp_swapOp, Equiv.swap_apply_right, swapOp_comm K b a, Finset.erase_right_comm,
      hsum, Finset.sum_add_distrib, invDiffFun_swap K a b, neg_sq]
    simp only [hab, ↓reduceIte, one_smul, pow_two]; ring_nf
  rw [expand i j hij, expand j i hij.symm, Finset.erase_right_comm, invDiffFun_swap K i j,
    neg_sq, swapOp_comm K i j, invDiffMulOp_swap K i j,
    show invDiffMulOp K i j * (partialDerivOp j - partialDerivOp i) =
      (-invDiffMulOp K i j) * (partialDerivOp i - partialDerivOp j) by noncomm_ring]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ add_comm _ _)
private lemma shiftedExchangePart_mul_comm {i j : Fin N} (hij : i ≠ j) :
    shiftedExchangePart K i * shiftedExchangePart K j =
      shiftedExchangePart K j * shiftedExchangePart K i := by
  let U := (Finset.univ.erase i).erase j; let T := shiftedExchangeTerm (N := N) K
  have expand (a b : Fin N) (hab : a ≠ b) : shiftedExchangePart K a * shiftedExchangePart K b =
      ∑ k ∈ (Finset.univ.erase a).erase b, (T a b * T b k + T a k * T b a + T a k * T b k) +
      ∑ c ∈ (Finset.univ.erase a).erase b, ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
        T a c * T b d := by
    have hdiag : T a b * T b a = 0 := by
      ext f; simp only [T, shiftedExchangeTerm, mul_apply_eq_comp, invDiffMulOp_apply,
        LinearMap.sub_apply, one_apply_eq_self, map_sub, swapOp_mul_apply, swapOp_invDiffFun,
        Equiv.swap_apply_left, Equiv.swap_apply_right, LinearMap.zero_apply]
      have hsq : swapOp K a b (swapOp K b a f) = f := by
        rw [swapOp_comm K b a, ← mul_apply_eq_comp, swapOp_sq]; simp
      rw [hsq, congrFun (congrArg DFunLike.coe (swapOp_comm K b a)) f, invDiffFun_swap K b a]
      ring_nf
    rw [shiftedExchangePart, shiftedExchangePart,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩), add_mul,
      mul_add, mul_add, hdiag, zero_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      Finset.erase_right_comm]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun c hc ↦ (Finset.add_sum_erase _ _ hc).symm]
    simp_rw [Finset.sum_add_distrib]
    rw [show ∀ A B C D : ConfigOp N K, A + (B + (C + D)) = (A + B + C) + D by
      intro _ _ _ _; abel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hdbl : ∑ c ∈ U, ∑ d ∈ U.erase c, T i c * T j d =
      ∑ c ∈ U, ∑ d ∈ U.erase c, T j c * T i d := by
    rw [Finset.sum_congr rfl fun c hc ↦ sum_erase_eq_ite U c hc _,
      Finset.sum_congr rfl fun c hc ↦ sum_erase_eq_ite U c hc _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    rcases eq_or_ne c d with rfl | hcd; · simp
    simp only [U, Finset.mem_erase] at hc hd; simp only [hcd, hcd.symm, ↓reduceIte]; ext f
    have hswf : swapOp K i d (swapOp K j c f) = swapOp K j c (swapOp K i d f) := by
      simpa [mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe
        (swapOp_mul_comm_disjoint (K := K) hij hc.2.1.symm hd.1 hcd.symm)) f
    simp only [T, shiftedExchangeTerm, mul_apply_eq_comp, invDiffMulOp_apply, LinearMap.sub_apply,
      one_apply_eq_self, map_sub, swapOp_mul_apply, swapOp_invDiffFun,
      Equiv.swap_apply_of_ne_of_ne hij.symm hd.1.symm, Equiv.swap_apply_of_ne_of_ne hc.2.1 hcd,
      Equiv.swap_apply_of_ne_of_ne hij hc.2.1.symm, Equiv.swap_apply_of_ne_of_ne hd.1 hcd.symm,
      hswf]; ring_nf
  rw [expand i j hij, expand j i hij.symm, Finset.erase_right_comm (s := Finset.univ) (a := j),
    hdbl]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; simp only [Finset.mem_erase] at hk
  have hs (x y z w a b c d : Fin N)
      (h : swapOp K x y * swapOp K z w = swapOp K a b * swapOp K c d) :
      ∀ f, swapOp K x y (swapOp K z w f) = swapOp K a b (swapOp K c d f) := fun f ↦ by
    simpa [mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe h) f
  have h1 := hs i k j i i j j k (by
    rw [swapOp_comm K i k, swapOp_comm K j i, swapOp_cycle_mul hk.2.1 hk.1 hij])
  have h2 := hs j k i k i j j k (by
    rw [swapOp_comm K i k, ← swapOp_cycle_mul hij hk.2.1.symm hk.1.symm])
  have h3 := hs i k j k j k i j (by
    rw [swapOp_comm K j k, swapOp_cycle_mul hk.2.1.symm hij hk.1, swapOp_comm K k j,
      swapOp_comm K j i])
  have h4 := hs j i i k j k i j (by
    rw [← swapOp_cycle_mul hk.1 hk.2.1 hij.symm, swapOp_comm K k j, swapOp_comm K j i])
  have hpf := invDiffFun_cycle_sum K hij hk.2.1.symm hk.1.symm; rw [invDiffFun_swap K i k] at hpf
  ext f x; have hx := congrArg (fun φ : SmoothConfigFun N K ↦ φ x) hpf
  simp only [T, shiftedExchangeTerm, LinearMap.add_apply, mul_apply_eq_comp, invDiffMulOp_apply,
    LinearMap.sub_apply, one_apply_eq_self, map_sub, swapOp_mul_apply, swapOp_invDiffFun,
    Equiv.swap_apply_def, hij, hij.symm, hk.1, hk.1.symm, hk.2.1, hk.2.1.symm, ↓reduceIte]
  rw [h1, h2, h3, h4]
  simp only [swapOp_comm K j i, invDiffFun_swap K i j, add_apply,
    sub_apply, mul_apply, neg_apply,
    zero_apply] at hx ⊢
  linear_combination (swapOp K j k (swapOp K i j f) x - swapOp K i j (swapOp K j k f) x) * hx

/-- Mutually commuting shifted Dunkl operators: `[\nabla'_i, \nabla'_j] = 0`. -/
theorem shiftedDunklOp_comm {g : K} (i j : Fin N) :
    ⁅shiftedDunklOp K g i, shiftedDunklOp K g j⁆ = 0 := by
  rcases eq_or_ne i j with rfl | hij; · rw [Ring.lie_def, sub_self]
  have hexp (a b : Fin N) : shiftedDunklOp K g a * shiftedDunklOp K g b =
      partialDerivOp a * partialDerivOp b + g • (partialDerivOp a * shiftedExchangePart K b +
        shiftedExchangePart K a * partialDerivOp b) +
      (g * g) • (shiftedExchangePart K a * shiftedExchangePart K b) := by
    rw [shiftedDunklOp_eq_add, shiftedDunklOp_eq_add]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; abel
  rw [Ring.lie_def, sub_eq_zero, hexp i j, hexp j i, partialDerivOp_comm i j,
    partialDerivOp_mul_shiftedExchangePart_add hij, shiftedExchangePart_mul_comm hij]
theorem shiftedDunklOp_mul_comm {g : K} (i j : Fin N) :
    shiftedDunklOp K g i * shiftedDunklOp K g j = shiftedDunklOp K g j * shiftedDunklOp K g i :=
  sub_eq_zero.mp (by rw [← Ring.lie_def]; exact shiftedDunklOp_comm i j)
theorem commute_shiftedDunklOp {g : K} (i j : Fin N) :
    Commute (shiftedDunklOp K g i) (shiftedDunklOp K g j) := shiftedDunklOp_mul_comm i j
/-- Reduction of `\nabla'_i` to `\partial_i` on functions invariant under `s_{ij}` for `j ≠ i`. -/
theorem shiftedDunklOp_eq_partialDerivOp_of_swap_eq (g : K) (i : Fin N) {f : SmoothConfigFun N K}
    (hf : ∀ j : Fin N, j ≠ i → swapOp K i j f = f) :
    shiftedDunklOp K g i f = partialDerivOp i f := by
  rw [shiftedDunklOp_apply, Finset.sum_eq_zero (fun j hj ↦ by
    rw [hf j (Finset.mem_erase.mp hj).1, sub_self, mul_zero]), smul_zero, add_zero]
/-- Reduction of `\nabla'_i` to `\partial_i` on fully symmetric functions. -/
theorem shiftedDunklOp_eq_partialDerivOp_of_symm (g : K) (i : Fin N) {f : SmoothConfigFun N K}
    (hf : ∀ a b : Fin N, swapOp K a b f = f) : shiftedDunklOp K g i f = partialDerivOp i f :=
  shiftedDunklOp_eq_partialDerivOp_of_swap_eq g i fun j _ ↦ hf i j
/-- Compatibility of `shiftedDunklOp` with algebraic `MvPolynomial.dunklOp`. -/
theorem shiftedDunklOp_polyToSmooth (g : K) (i : Fin N) (p : MvPolynomial (Fin N) K) :
    shiftedDunklOp K g i (polyToSmooth K p) = polyToSmooth K (MvPolynomial.dunklOp N g i p) := by
  rw [shiftedDunklOp_apply, MvPolynomial.dunklOp_def, map_add, map_smul, map_sum,
    partialDerivOp_polyToSmooth]
  congr 2; exact Finset.sum_congr rfl fun j hj ↦
    invDiff_mul_sub_swap_polyToSmooth K (Finset.mem_erase.mp hj).1.symm p
/-- Reduction of algebraic shifted Dunkl action on symmetric polynomials to `pderiv`. -/
theorem shiftedDunklOp_polyToSmooth_eq_pderiv_of_isSymmetric (g : K) (i : Fin N)
    {p : MvPolynomial (Fin N) K} (hp : p.IsSymmetric) :
    shiftedDunklOp K g i (polyToSmooth K p) = polyToSmooth K (MvPolynomial.pderiv i p) := by
  rw [shiftedDunklOp_polyToSmooth, MvPolynomial.dunklOp_eq_pderiv_of_isSymmetric g i hp]

end ShiftedDunklAndFreeHam

section DeformedLeibnizAndRadialHarmonicity

variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- Deformed Leibniz rule for `\nabla'_i`. -/
theorem shiftedDunklOp_mul (g : K) (i : Fin N) (φ ψ : SmoothConfigFun N K) :
    shiftedDunklOp K g i (φ * ψ) = φ * shiftedDunklOp K g i ψ + ψ * shiftedDunklOp K g i φ -
      g • ∑ k ∈ Finset.univ.erase i,
        invDiffFun K i k * ((φ - swapOp K i k φ) * (ψ - swapOp K i k ψ)) := by
  have hex (k : Fin N) : invDiffFun K i k * (φ * ψ - swapOp K i k φ * swapOp K i k ψ) =
      φ * (invDiffFun K i k * (ψ - swapOp K i k ψ)) +
        ψ * (invDiffFun K i k * (φ - swapOp K i k φ)) -
        invDiffFun K i k * ((φ - swapOp K i k φ) * (ψ - swapOp K i k ψ)) := by ring
  rw [shiftedDunklOp_apply, shiftedDunklOp_apply, shiftedDunklOp_apply, partialDerivOp_mul]
  simp_rw [swapOp_mul_apply, hex, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub,
    smul_add, ← Finset.mul_sum, ← mul_smul_comm]; ring
/-- Standard Leibniz rule when the left factor is symmetric. -/
theorem shiftedDunklOp_mul_of_symm_left (g : K) (i : Fin N) {φ : SmoothConfigFun N K}
    (hφ : ∀ a b : Fin N, swapOp K a b φ = φ) (ψ : SmoothConfigFun N K) :
    shiftedDunklOp K g i (φ * ψ) = shiftedDunklOp K g i φ * ψ + φ * shiftedDunklOp K g i ψ := by
  rw [shiftedDunklOp_mul, Finset.sum_eq_zero (fun k _ ↦ by
    rw [hφ i k, sub_self, zero_mul, mul_zero]), smul_zero, sub_zero]; ring
/-- Standard Leibniz rule when the right factor is symmetric. -/
theorem shiftedDunklOp_mul_of_symm_right (g : K) (i : Fin N) (φ : SmoothConfigFun N K)
    {ψ : SmoothConfigFun N K} (hψ : ∀ a b : Fin N, swapOp K a b ψ = ψ) :
    shiftedDunklOp K g i (φ * ψ) = shiftedDunklOp K g i φ * ψ + φ * shiftedDunklOp K g i ψ := by
  rw [mul_comm φ ψ, shiftedDunklOp_mul_of_symm_left g i hψ φ]; ring

/-- Canonical commutation relation `[\nabla'_i, x_j] = S_{ij}` for shifted Dunkl operators. -/
theorem shiftedDunklOp_comm_coordMulOp {g : K} (i j : Fin N) :
    ⁅shiftedDunklOp K g i, coordMulOp K j⁆ = exchangeMat K g i j := by
  have hdx : ⁅partialDerivOp (K := K) i, coordMulOp K j⁆ = if i = j then 1 else 0 := by
    ext f; rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      coordMulOp_apply, partialDerivOp_mul, partialDerivOp_coordFun]; split_ifs <;> simp
  have hterm (k : Fin N) : ⁅shiftedExchangeTerm K i k, coordMulOp K j⁆ =
      invDiffMulOp K i k * (coordMulOp K j - coordMulOp K (Equiv.swap i k j)) * swapOp K i k := by
    have hmc : invDiffMulOp K i k * coordMulOp K j = coordMulOp K j * invDiffMulOp K i k := by
      ext f x; simp [mul_apply_eq_comp]; ring
    rw [shiftedExchangeTerm, Ring.lie_def, mul_sub, mul_one, sub_mul, mul_sub,
      mul_assoc (invDiffMulOp K i k), swapOp_mul_coordMulOp, ← mul_assoc,
      ← mul_assoc (coordMulOp K j), ← hmc]; noncomm_ring
  rw [shiftedDunklOp_eq_add, ring_add_lie, ring_smul_lie, shiftedExchangePart, sum_lie, hdx]
  simp_rw [hterm]; rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, exchangeMat_self]; congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Equiv.swap_apply_left,
      invDiffMulOp_mul_coord_sub (Finset.mem_erase.mp hk).1.symm, one_mul]
  · simp only [hij, ↓reduceIte, exchangeMat_of_ne g hij, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      Equiv.swap_apply_right, ← neg_sub (coordMulOp K i), mul_neg, neg_mul,
      invDiffMulOp_mul_coord_sub hij, one_mul, Finset.sum_eq_zero fun k hk ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne hij.symm (Finset.mem_erase.mp hk).1.symm,
          sub_self, mul_zero, zero_mul], add_zero, smul_neg, neg_smul]

/-- Anticommutator identity `\frac{1}{2} \sum_i \{x_i, \nabla'_i\} = r \partial_r + E_0`. -/
theorem sum_antiComm_coord_shiftedDunkl {N : ℕ} (g : ℝ) :
    (1 / 2 : K) • ∑ i : Fin N, (coordMulOp K i * shiftedDunklOp K (algebraMap ℝ K g) i +
        shiftedDunklOp K (algebraMap ℝ K g) i * coordMulOp K i) =
      radialDerivOp K + algebraMap ℝ K (groundEnergy N g) • (1 : ConfigOp N K) := by
  set gK := algebraMap ℝ K g
  have hcomm (i : Fin N) : shiftedDunklOp K gK i * coordMulOp K i =
      coordMulOp K i * shiftedDunklOp K gK i + exchangeMat K gK i i := by
    rw [← shiftedDunklOp_comm_coordMulOp (K := K) (g := gK) i i, Ring.lie_def, add_sub_cancel]
  have hxnabla : ∑ i : Fin N, coordMulOp K i * shiftedDunklOp K gK i =
      radialDerivOp K + gK • ∑ p ∈ orderedPairs N, (1 - swapOp K p.1 p.2) := by
    simp_rw [shiftedDunklOp_eq_add, mul_add, Finset.sum_add_distrib, ← radialDerivOp_def,
      mul_smul_comm, ← Finset.smul_sum]; congr 2
    simp_rw [shiftedExchangePart, Finset.mul_sum, ← mul_assoc]
    rw [sum_erase_eq_sum_pairs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hc : coordMulOp K p.1 * invDiffMulOp K p.1 p.2 -
        coordMulOp K p.2 * invDiffMulOp K p.1 p.2 = (1 : ConfigOp N K) := by
      ext f; simp only [LinearMap.sub_apply, mul_apply_eq_comp, invDiffMulOp_apply,
        coordMulOp_apply, one_apply_eq_self, ← mul_assoc, ← sub_mul]
      rw [coord_sub_mul_invDiffFun K (Finset.mem_filter.mp hp).2.ne, one_mul]
    rw [swapOp_comm K p.2 p.1, invDiffMulOp_swap K p.1 p.2, mul_neg, neg_mul,
      ← sub_eq_add_neg, ← sub_mul, hc, one_mul]
  have hS : (2 : K) • (gK • ∑ p ∈ orderedPairs N, (1 - swapOp K p.1 p.2)) +
      ((N : K) • (1 : ConfigOp N K) - (2 : K) • exchangeSum K gK) =
      algebraMap ℝ K (g * N * (N - 1) + N) • (1 : ConfigOp N K) := by
    rw [exchangeSum_eq, ← orderedPairs, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
      ← Nat.cast_smul_eq_nsmul K]; simp only [smul_sub, smul_smul]
    rw [mul_neg, neg_smul, sub_neg_eq_add,
      show ∀ A B C : ConfigOp N K, (A - B) + (C + B) = A + C by intro _ _ _; abel, ← add_smul]
    congr 1; rcases eq_or_ne N 0 with rfl | hN0; · simp [orderedPairs]
    have hc := congrArg (Nat.cast (R := K)) (card_orderedPairs N)
    push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hN0)] at hc
    simp only [gK, map_add, map_mul, map_sub, map_one, map_natCast]
    linear_combination (algebraMap ℝ K g) * hc
  have hdouble : ∑ i : Fin N, (coordMulOp K i * shiftedDunklOp K gK i +
      (coordMulOp K i * shiftedDunklOp K gK i + exchangeMat K gK i i)) =
      (2 : K) • (∑ i : Fin N, coordMulOp K i * shiftedDunklOp K gK i) +
        ∑ i : Fin N, exchangeMat K gK i i := by
    simp_rw [← add_assoc, Finset.sum_add_distrib, two_smul]
  simp_rw [hcomm]; rw [hdouble, hxnabla, sum_exchangeMat_self, smul_add (2 : K), add_assoc, hS,
    smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero_K K), one_smul]
  congr 1; rw [← map_ofNat (algebraMap ℝ K), ← map_inv₀ (algebraMap ℝ K), ← map_mul]
  congr 1; rw [groundEnergy_def]; ring_nf

/-- Deformed Laplacian on radial powers
`\nabla'^2 r^{-a} = a (a - g N (N - 1) - N + 2) r^{-(a+2)}`. -/
theorem shiftedLaplacian_rPowFun (hN : 2 ≤ N) (g a : ℝ) :
    (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) (rPowFun hN (-a) K) =
      algebraMap ℝ K (a * (a - g * N * (N - 1) - N + 2)) • rPowFun hN (-(a + 2)) K := by
  let gK := algebraMap ℝ K g
  have hham := congrArg (fun T : ConfigOp N K ↦ T (rPowFun hN (-a) K))
    (shiftedCalogeroFreeHam_eq_expanded (N := N) (K := K) gK)
  have hdiff : ∀ p ∈ orderedPairs N,
      ((invDiffMulOp K p.1 p.2 * (partialDerivOp (K := K) p.1 - partialDerivOp p.2) -
        mulOp (invDiffFun K p.1 p.2 ^ 2) * (1 - swapOp K p.1 p.2) : ConfigOp N K)
          (rPowFun hN (-a) K)) = algebraMap ℝ K (-a) • rPowFun hN (-(a + 2)) K := fun p hp ↦ by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, swapOp_rPowFun,
      sub_self, map_zero, sub_zero, partialDerivOp_rPowFun, ← smul_sub, ← sub_mul, map_smul,
      invDiffMulOp_apply]; congr 1
    rw [← mul_assoc, mul_comm (invDiffFun K p.1 p.2),
      coord_sub_mul_invDiffFun K (Finset.mem_filter.mp hp).2.ne, one_mul,
      show -a - 2 = -(a + 2) by ring]
  have hsum_pairs : (∑ p ∈ orderedPairs N,
      ((invDiffMulOp K p.1 p.2 * (partialDerivOp (K := K) p.1 - partialDerivOp p.2) -
        mulOp (invDiffFun K p.1 p.2 ^ 2) * (1 - swapOp K p.1 p.2) : ConfigOp N K)
          (rPowFun hN (-a) K))) =
      algebraMap ℝ K (-a * ((N : ℝ) * ((N : ℝ) - 1) / 2)) • rPowFun hN (-(a + 2)) K := by
    rw [Finset.sum_congr rfl hdiff, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      ← map_natCast (algebraMap ℝ K), ← map_mul (algebraMap ℝ K)]
    congr 2; have hc := congrArg (Nat.cast (R := ℝ)) (card_orderedPairs N)
    push_cast [Nat.cast_sub (by omega : 0 < N)] at hc; linear_combination (-a / 2) * hc
  rw [shiftedCalogeroFreeHam_def, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    show (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) = orderedPairs N from rfl,
    hsum_pairs, laplacianOp_rPowFun, show -a - 2 = -(a + 2) by ring] at hham
  have hmul := congrArg ((-(2 : K)) • ·) hham
  simp only [smul_sub, smul_smul, ← mul_assoc] at hmul
  rw [show -(2 : K) * -(1 / 2 : K) = 1 by field_simp [two_ne_zero_K K], one_smul, one_mul] at hmul
  rw [LinearMap.sum_apply, hmul, ← sub_smul]; congr 1
  simp only [gK, ← map_ofNat (algebraMap ℝ K), ← map_neg, ← map_mul, ← map_sub]; congr 1; ring

/-- Radial Dunkl harmonicity `\nabla'^2 r^{2(1 - E_0)} = 0`. -/
theorem shiftedLaplacian_ground_rPowFun (hN : 2 ≤ N) (g : ℝ) :
    (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2)
        (rPowFun hN (2 * (1 - groundEnergy N g)) K) = 0 := by
  rw [show (2 : ℝ) * (1 - groundEnergy N g) = -(g * N * (N - 1) + N - 2) by
      rw [groundEnergy_def]; ring, shiftedLaplacian_rPowFun, show (g * N * (N - 1) + N - 2) *
      ((g * N * (N - 1) + N - 2) - g * N * (N - 1) - N + 2) = 0 by ring, map_zero, zero_smul]

end DeformedLeibnizAndRadialHarmonicity

section DeformedHarmonicPolynomials

variable {N : ℕ}

section
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

private lemma noncommProd_rPowFun_step {ι : Type*} (hN : 2 ≤ N)
    (T : ι → ConfigOp N K) (deg : ι → ℕ)
    (hstep : ∀ i (b : ℝ) {d : ℕ} {P : MvPolynomial (Fin N) K}, P.IsHomogeneous d →
      ∃ Q : MvPolynomial (Fin N) K, Q.IsHomogeneous (d + deg i) ∧
        T i (rPowFun hN (-b) K * polyToSmooth K P) =
          rPowFun hN (-(b + 2 * (deg i : ℝ))) K * polyToSmooth K Q)
    (s : Finset ι) (hcomm : (s : Set ι).Pairwise fun i j ↦ Commute (T i) (T j)) (a : ℝ) :
    ∃ P : MvPolynomial (Fin N) K, P.IsHomogeneous (∑ i ∈ s, deg i) ∧
      s.noncommProd T hcomm (rPowFun hN (-a) K) =
        rPowFun hN (-(a + 2 * ∑ i ∈ s, (deg i : ℝ))) K * polyToSmooth K P := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨1, MvPolynomial.isHomogeneous_one (Fin N) K,
      by rw [Finset.noncommProd_empty, one_apply_eq_self]; simp⟩
  | @insert i s hi ih =>
    have hcomm' := hcomm.mono (Finset.subset_insert i s); obtain ⟨Q, hQ_hom, hQ_eq⟩ := ih hcomm'
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, mul_apply_eq_comp,
      Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) hcomm', hQ_eq]
    obtain ⟨P, hP_hom, hP_eq⟩ := hstep i (a + 2 * ∑ j ∈ s, (deg j : ℝ)) hQ_hom
    exact ⟨P, by rwa [Finset.sum_insert hi, add_comm],
      by rw [hP_eq, Finset.sum_insert hi]; congr 2; ring⟩

private def shiftedDunklProd (g : ℝ) (n : Fin N → ℕ) : ConfigOp N K :=
  Finset.univ.noncommProd (fun i : Fin N ↦ shiftedDunklOp K (algebraMap ℝ K g) i ^ n i)
    (fun i _ j _ _ ↦ Commute.pow_pow (commute_shiftedDunklOp i j) _ _)
private lemma shiftedDunklOp_pow_mul_shiftedDunklProd (g : ℝ) (b : Fin N) (k : ℕ)
    (n : Fin N → ℕ) : shiftedDunklOp K (algebraMap ℝ K g) b ^ k * shiftedDunklProd g n =
      shiftedDunklProd g (n + Pi.single b k) := by
  have h1 := (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ b)
    (fun i : Fin N ↦ shiftedDunklOp K (algebraMap ℝ K g) i ^ n i)
    (fun i _ j _ _ ↦ Commute.pow_pow (commute_shiftedDunklOp i j) _ _)).symm
  have h2 := (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ b)
    (fun i : Fin N ↦ shiftedDunklOp K (algebraMap ℝ K g) i ^ (n + Pi.single b k : Fin N → ℕ) i)
    (fun i _ j _ _ ↦ Commute.pow_pow (commute_shiftedDunklOp i j) _ _)).symm
  rw [shiftedDunklProd, shiftedDunklProd, h1, h2, ← mul_assoc, ← pow_add, Pi.add_apply,
    Pi.single_eq_same, add_comm k (n b)]
  exact congrArg (_ * ·) (Finset.noncommProd_congr rfl (fun j hj ↦ by
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]) _)

/-- Step identity for `\nabla'_i` acting on `r^{-b} P(x)`. -/
theorem shiftedDunklOp_rPowFun_mul (hN : 2 ≤ N) (g : K) (i : Fin N) (b : ℝ)
    (P : MvPolynomial (Fin N) K) :
    shiftedDunklOp K g i (rPowFun hN (-b) K * polyToSmooth K P) =
      rPowFun hN (-(b + 2)) K *
        polyToSmooth K ((∑ j : Fin N, MvPolynomial.X j ^ 2) * MvPolynomial.dunklOp N g i P -
          algebraMap ℝ K b • (MvPolynomial.X i * P)) := by
  have h1 : shiftedDunklOp K g i (rPowFun hN (-b) K) =
      algebraMap ℝ K (-b) • (coordFun K i * rPowFun hN (-(b + 2)) K) := by
    rw [shiftedDunklOp_eq_partialDerivOp_of_symm g i (swapOp_rPowFun hN (-b)),
      partialDerivOp_rPowFun hN (-b) i, show -b - 2 = -(b + 2) by ring]
  have hr : rPowFun hN (-b) K = rPowFun hN (-(b + 2)) K * rSqFun K := by
    rw [← rPowFun_two hN (K := K), ← rPowFun_add hN, show -(b + 2) + 2 = -b by ring]
  have hrsq : rSqFun K = polyToSmooth K (∑ j : Fin N, MvPolynomial.X j ^ 2) := by
    simp [rSqFun_def, pow_two]
  rw [shiftedDunklOp_mul_of_symm_left g i (swapOp_rPowFun hN (-b)), h1,
    shiftedDunklOp_polyToSmooth, hr, hrsq, map_sub, map_smul, map_mul, map_mul, polyToSmooth_X]
  simp only [Algebra.smul_def, map_neg]; ring
theorem rPowFun_mul_shiftedDunklOp_rPowFun_mul (hN : 2 ≤ N) (g : K) (i : Fin N) (b : ℝ)
    (P : MvPolynomial (Fin N) K) :
    rPowFun hN (b + 2) K * shiftedDunklOp K g i (rPowFun hN (-b) K * polyToSmooth K P) =
      polyToSmooth K ((∑ j : Fin N, MvPolynomial.X j ^ 2) * MvPolynomial.dunklOp N g i P -
        algebraMap ℝ K b • (MvPolynomial.X i * P)) := by
  rw [shiftedDunklOp_rPowFun_mul, ← mul_assoc, ← rPowFun_add, add_neg_cancel, rPowFun_zero,
    one_mul]
private lemma isHomogeneous_stepPoly (g : K) (i : Fin N) (b : ℝ) {d : ℕ}
    {P : MvPolynomial (Fin N) K} (hP : P.IsHomogeneous d) :
    ((∑ j : Fin N, MvPolynomial.X j ^ 2) * MvPolynomial.dunklOp N g i P -
      algebraMap ℝ K b • (MvPolynomial.X i * P)).IsHomogeneous (d + 1) := by
  refine MvPolynomial.IsHomogeneous.sub ?_ ?_
  · rcases d with _ | d
    · rw [hP.dunklOp_zero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
    · rw [show (d + 1) + 1 = 2 + ((d + 1) - 1) by omega]
      exact (MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun j _ ↦ by
        simpa using (MvPolynomial.isHomogeneous_X K j).pow 2).mul hP.dunklOp_pred
  · rw [MvPolynomial.smul_eq_C_mul, Nat.add_comm d 1]
    exact ((MvPolynomial.isHomogeneous_X K i).mul hP).C_mul _
theorem shiftedDunklOp_pow_rPowFun_mul (hN : 2 ≤ N) (g : K) (i : Fin N) (m : ℕ) (b : ℝ)
    {d : ℕ} {P : MvPolynomial (Fin N) K} (hP : P.IsHomogeneous d) :
    ∃ Q : MvPolynomial (Fin N) K, Q.IsHomogeneous (d + m) ∧
      (shiftedDunklOp K g i ^ m) (rPowFun hN (-b) K * polyToSmooth K P) =
        rPowFun hN (-(b + 2 * (m : ℝ))) K * polyToSmooth K Q := by
  induction m generalizing d P with
  | zero => exact ⟨P, by simpa using hP, by simp⟩
  | succ m ih =>
    obtain ⟨Q, hQ_hom, hQ_eq⟩ := ih hP
    refine ⟨_, isHomogeneous_stepPoly g i (b + 2 * (m : ℝ)) hQ_hom, ?_⟩
    rw [pow_succ', mul_apply_eq_comp, hQ_eq, shiftedDunklOp_rPowFun_mul]; congr 2; push_cast; ring
end

/-- Deformed harmonic polynomial
`h_{\bf n}(x) = r^{2(E_0 + m_{\bf n} - 1)} \prod_i \nabla'_i^{n_i} r^{2(1 - E_0)}`. -/
def deformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) : SmoothConfigFun N K :=
  rPowFun hN (2 * (groundEnergy N g + (∑ i : Fin N, (n i : ℝ)) - 1)) K *
    shiftedDunklProd g n (rPowFun hN (2 * (1 - groundEnergy N g)) K)
theorem deformedHarmonicPoly_def (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) : deformedHarmonicPoly hN g K n =
      rPowFun hN (2 * (groundEnergy N g + (∑ i : Fin N, (n i : ℝ)) - 1)) K *
        (Finset.univ.noncommProd (fun i : Fin N ↦ shiftedDunklOp K (algebraMap ℝ K g) i ^ n i)
          (fun i _ j _ _ ↦ Commute.pow_pow (commute_shiftedDunklOp i j) _ _))
            (rPowFun hN (2 * (1 - groundEnergy N g)) K) := by rfl
@[simp] theorem deformedHarmonicPoly_zero (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] : deformedHarmonicPoly hN g K 0 = 1 := by
  have h1 : shiftedDunklProd (N := N) (K := K) g 0 = 1 :=
    (Finset.noncommProd_eq_pow_card Finset.univ _ _ 1 fun _ _ ↦ by simp).trans (one_pow _)
  rw [deformedHarmonicPoly, h1, one_apply_eq_self]
  simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, add_zero, ← rPowFun_add]
  convert rPowFun_zero hN (K := K) using 2; ring
/-- `deformedHarmonicPoly hN g K n` is a homogeneous polynomial of degree `\sum_i n_i`. -/
theorem deformedHarmonicPoly_isPoly (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) :
    ∃ p : MvPolynomial (Fin N) K, p.IsHomogeneous (∑ i : Fin N, n i) ∧
      deformedHarmonicPoly hN g K n = polyToSmooth K p := by
  obtain ⟨p, hp_hom, hp_eq⟩ := noncommProd_rPowFun_step (K := K) hN
    (fun i ↦ shiftedDunklOp K (algebraMap ℝ K g) i ^ n i) n
    (fun i b _ _ hP ↦ shiftedDunklOp_pow_rPowFun_mul hN (algebraMap ℝ K g) i (n i) b hP)
    Finset.univ (fun i _ j _ _ ↦ Commute.pow_pow (commute_shiftedDunklOp i j) _ _)
    (2 * (groundEnergy N g - 1))
  exact ⟨p, hp_hom, by rw [deformedHarmonicPoly_def, show 2 * (1 - groundEnergy N g) =
    -(2 * (groundEnergy N g - 1)) by ring, hp_eq, ← mul_assoc, ← rPowFun_add,
    show 2 * (groundEnergy N g + (∑ i : Fin N, (n i : ℝ)) - 1) + -(2 * (groundEnergy N g - 1) +
      2 * ∑ i : Fin N, (n i : ℝ)) = 0 by ring, rPowFun_zero, one_mul]⟩

section
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- Euler homogeneity of `h_{\bf n}`: `r \partial_r h_{\bf n} = m_{\bf n} h_{\bf n}`. -/
theorem radialDerivOp_deformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ) (n : Fin N → ℕ) :
    radialDerivOp K (deformedHarmonicPoly hN g K n) =
      ((∑ i : Fin N, n i : ℕ) : K) • deformedHarmonicPoly hN g K n := by
  obtain ⟨p, hp_hom, hp_eq⟩ := deformedHarmonicPoly_isPoly hN g K n
  rw [hp_eq, radialDerivOp_polyToSmooth_of_isHomogeneous hp_hom]
private lemma radialDerivOp_noncommProd_rPowFun {ι : Type*} (hN : 2 ≤ N)
    (T : ι → ConfigOp N K) (deg : ι → ℕ)
    (hstep : ∀ i (b : ℝ) {d : ℕ} {P : MvPolynomial (Fin N) K}, P.IsHomogeneous d →
      ∃ Q : MvPolynomial (Fin N) K, Q.IsHomogeneous (d + deg i) ∧
        T i (rPowFun hN (-b) K * polyToSmooth K P) =
          rPowFun hN (-(b + 2 * (deg i : ℝ))) K * polyToSmooth K Q)
    (s : Finset ι) (hcomm : (s : Set ι).Pairwise fun i j ↦ Commute (T i) (T j)) (a : ℝ) :
    radialDerivOp K (s.noncommProd T hcomm (rPowFun hN (-a) K)) =
      algebraMap ℝ K (-(a + ∑ i ∈ s, (deg i : ℝ))) •
        s.noncommProd T hcomm (rPowFun hN (-a) K) := by
  classical
  obtain ⟨p, hp_hom, hp_eq⟩ := noncommProd_rPowFun_step (K := K) hN T deg hstep s hcomm a
  rw [hp_eq, radialDerivOp_mul, radialDerivOp_rPowFun,
    radialDerivOp_polyToSmooth_of_isHomogeneous hp_hom, smul_mul_assoc, mul_smul_comm, ← add_smul]
  congr 1; rw [← map_natCast (algebraMap ℝ K), ← map_add]; congr 1; push_cast; ring
private lemma sum_antiComm_coord_shiftedDunkl_eq (g : ℝ) :
    ∑ i : Fin N, (coordMulOp K i * shiftedDunklOp K (algebraMap ℝ K g) i +
        shiftedDunklOp K (algebraMap ℝ K g) i * coordMulOp K i) =
      (2 : K) • (radialDerivOp K + algebraMap ℝ K (groundEnergy N g) • (1 : ConfigOp N K)) := by
  rw [← sum_antiComm_coord_shiftedDunkl g, smul_smul, one_div, mul_inv_cancel₀ (two_ne_zero_K K),
    one_smul]

/-- Deformed Laplacian Leibniz identity on `r^c F` for any `c : ℝ`. -/
theorem shiftedLaplacian_rPowFun_mul (hN : 2 ≤ N) (g c : ℝ) (F : SmoothConfigFun N K) :
    (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) (rPowFun hN c K * F) =
      rPowFun hN c K * (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) F +
        algebraMap ℝ K c • (rPowFun hN (c - 2) K * (algebraMap ℝ K (c - 2) • F +
          ∑ i : Fin N, (coordMulOp K i * shiftedDunklOp K (algebraMap ℝ K g) i +
            shiftedDunklOp K (algebraMap ℝ K g) i * coordMulOp K i) F)) := by
  set gK := algebraMap ℝ K g
  have h0 (d : ℝ) (i : Fin N) : shiftedDunklOp K gK i (rPowFun hN d K) =
      algebraMap ℝ K d • (coordFun K i * rPowFun hN (d - 2) K) := by
    rw [shiftedDunklOp_eq_partialDerivOp_of_symm gK i (swapOp_rPowFun hN d),
      partialDerivOp_rPowFun]
  have h1 (i : Fin N) : shiftedDunklOp K gK i (rPowFun hN c K * F) =
      algebraMap ℝ K c • (rPowFun hN (c - 2) K * coordMulOp K i F) +
        rPowFun hN c K * shiftedDunklOp K gK i F := by
    rw [shiftedDunklOp_mul_of_symm_left gK i (swapOp_rPowFun hN c), h0, smul_mul_assoc,
      coordMulOp_apply, mul_comm (coordFun K i), mul_assoc]
  have h2 (i : Fin N) : (shiftedDunklOp K gK i ^ 2) (rPowFun hN c K * F) =
      rPowFun hN c K * (shiftedDunklOp K gK i ^ 2) F + algebraMap ℝ K c •
        (algebraMap ℝ K (c - 2) • (rPowFun hN (c - 4) K * (coordFun K i * coordFun K i * F)) +
          rPowFun hN (c - 2) K * (shiftedDunklOp K gK i * coordMulOp K i +
            coordMulOp K i * shiftedDunklOp K gK i) F) := by
    rw [pow_two, mul_apply_eq_comp, h1 i, map_add, map_smul,
      shiftedDunklOp_mul_of_symm_left gK i (swapOp_rPowFun hN (c - 2)), h0 (c - 2) i,
      shiftedDunklOp_mul_of_symm_left gK i (swapOp_rPowFun hN c), h0 c i, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, coordMulOp_apply, coordMulOp_apply]
    simp only [Algebra.smul_def]; ring_nf
  rw [LinearMap.sum_apply]
  simp only [h2, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    ← LinearMap.sum_apply, ← rSqFun_def]
  rw [← mul_assoc (rPowFun hN (c - 4) K), ← rPowFun_two hN (K := K), ← rPowFun_add,
    show c - 4 + 2 = c - 2 by ring, ← mul_smul_comm, ← mul_add,
    add_comm (∑ x, shiftedDunklOp K gK x * coordMulOp K x)]
theorem shiftedLaplacian_rPowFun_mul_eq_zero (hN : 2 ≤ N) (g m : ℝ) {F : SmoothConfigFun N K}
    (hF_rad : radialDerivOp K F = algebraMap ℝ K (-(2 * (groundEnergy N g - 1) + m)) • F)
    (hF_harm : (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) F = 0) :
    (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2)
      (rPowFun hN (2 * (groundEnergy N g + m - 1)) K * F) = 0 := by
  rw [shiftedLaplacian_rPowFun_mul, hF_harm, mul_zero, zero_add, ← LinearMap.sum_apply,
    sum_antiComm_coord_shiftedDunkl_eq, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, hF_rad, ← add_smul, smul_smul, ← add_smul,
    ← map_ofNat (algebraMap ℝ K), ← map_add, ← map_mul, ← map_add, show 2 * (groundEnergy N g +
      m - 1) - 2 + 2 * (-(2 * (groundEnergy N g - 1) + m) + groundEnergy N g) = 0 by ring,
    map_zero, zero_smul, mul_zero, smul_zero]

/-- Deformed Laplacian factorization identity for `\nabla'^2 h_{\bf n}`. -/
theorem shiftedLaplacian_deformedHarmonicPoly_eq (hN : 2 ≤ N) (g : ℝ) (n : Fin N → ℕ) :
    let a : ℝ := 2 * (groundEnergy N g - 1)
    let m : ℝ := ∑ i : Fin N, (n i : ℝ)
    let F : SmoothConfigFun N K :=
      (Finset.univ.noncommProd (fun i : Fin N ↦ shiftedDunklOp K (algebraMap ℝ K g) i ^ n i)
        (fun i _ j _ _ ↦ Commute.pow_pow (commute_shiftedDunklOp i j) _ _))
          (rPowFun hN (-a) K)
    (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) (deformedHarmonicPoly hN g K n) =
      algebraMap ℝ K (a + 2 * m) • (rPowFun hN (a + 2 * m - 2) K *
        (algebraMap ℝ K (a + 2 * m - 2) • F +
          ∑ i : Fin N, (coordMulOp K i * shiftedDunklOp K (algebraMap ℝ K g) i +
            shiftedDunklOp K (algebraMap ℝ K g) i * coordMulOp K i) F)) ∧
    (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) (deformedHarmonicPoly hN g K n) =
      algebraMap ℝ K ((2 * m + a) * (2 * groundEnergy N g - 2 - a)) •
        (rPowFun hN (a + 2 * m - 2) K * F) := by
  intro a m F
  have hcomm : Commute (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2)
      (shiftedDunklProd (K := K) g n) := Commute.sum_left _ _ _ fun i _ ↦
    commute_noncommProd_left Finset.univ _ _ _ fun j _ ↦
      Commute.pow_pow (commute_shiftedDunklOp i j) 2 (n j)
  have hF_harm : (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) F = 0 := by
    change ((∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) *
      shiftedDunklProd (K := K) g n) (rPowFun hN (-a) K) = 0
    rw [hcomm.eq, mul_apply_eq_comp, show -a = 2 * (1 - groundEnergy N g) by dsimp [a]; ring,
      shiftedLaplacian_ground_rPowFun, map_zero]
  have hF_rad : radialDerivOp K F = algebraMap ℝ K (-(a + m)) • F := by
    simpa [F, m] using radialDerivOp_noncommProd_rPowFun (K := K) hN
      (fun i ↦ shiftedDunklOp K (algebraMap ℝ K g) i ^ n i) n
      (fun i b _ _ hP ↦ shiftedDunklOp_pow_rPowFun_mul hN (algebraMap ℝ K g) i (n i) b hP)
      Finset.univ _ a
  have hdeq : deformedHarmonicPoly hN g K n = rPowFun hN (a + 2 * m) K * F := by
    rw [deformedHarmonicPoly_def, show 2 * (groundEnergy N g + (∑ i : Fin N, (n i : ℝ)) - 1) =
      a + 2 * m by dsimp [a, m]; ring, show 2 * (1 - groundEnergy N g) = -a by dsimp [a]; ring]
  exact ⟨by rw [hdeq, shiftedLaplacian_rPowFun_mul, hF_harm, mul_zero, zero_add], by
    rw [show 2 * groundEnergy N g - 2 - a = 0 by dsimp [a]; ring, mul_zero, map_zero, zero_smul,
      hdeq, show a + 2 * m = 2 * (groundEnergy N g + m - 1) by dsimp [a]; ring]
    exact shiftedLaplacian_rPowFun_mul_eq_zero hN g m (by simpa [a] using hF_rad) hF_harm⟩
/-- Deformed Laplace equation `\nabla'^2 h_{\bf n} = 0`. -/
theorem shiftedLaplacian_deformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ) (n : Fin N → ℕ) :
    (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2)
        (deformedHarmonicPoly hN g K n) = 0 := by
  rw [(shiftedLaplacian_deformedHarmonicPoly_eq (K := K) hN g n).2,
    show 2 * groundEnergy N g - 2 - 2 * (groundEnergy N g - 1) = 0 by ring,
    mul_zero, map_zero, zero_smul]
/-- Linear dependence of deformed harmonic polynomials:
`\sum_{i=1}^N h_{{\bf n} + 2{\bf e}_i} = 0`. -/
theorem deformedHarmonicPoly_linearDep (hN : 2 ≤ N) (g : ℝ) (n : Fin N → ℕ) :
    ∑ i : Fin N, deformedHarmonicPoly hN g K (n + Pi.single i 2) = 0 := by
  have hdeg (i : Fin N) : ∑ j : Fin N, ((n + Pi.single i 2 : Fin N → ℕ) j : ℝ) =
      (∑ j : Fin N, (n j : ℝ)) + 2 := by
    simp [Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hcomm : Commute (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2)
      (shiftedDunklProd (K := K) g n) := Commute.sum_left _ _ _ fun i _ ↦
    commute_noncommProd_left Finset.univ _ _ _ fun j _ ↦
      Commute.pow_pow (commute_shiftedDunklOp i j) 2 (n j)
  have hsum : (∑ i : Fin N, shiftedDunklProd (K := K) g (n + Pi.single i 2)) =
      shiftedDunklProd (K := K) g n *
        (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) := by
    simp_rw [← shiftedDunklOp_pow_mul_shiftedDunklProd, ← Finset.sum_mul, hcomm.eq]
  simp_rw [deformedHarmonicPoly, hdeg, ← Finset.mul_sum]
  rw [← LinearMap.sum_apply, hsum, mul_apply_eq_comp, shiftedLaplacian_ground_rPowFun,
    map_zero, mul_zero]
end

/-- Newton power sum of shifted Dunkl operators `\mathcal{D}_l = \sum_i \nabla'_i^l`. -/
def shiftedDunklNewton (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (g : K) (l : ℕ) : ConfigOp N K := ∑ i : Fin N, shiftedDunklOp K g i ^ l

section
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

theorem shiftedDunklNewton_def (g : K) (l : ℕ) :
    shiftedDunklNewton (N := N) K g l = ∑ i : Fin N, shiftedDunklOp K g i ^ l := by rfl
@[simp] theorem shiftedDunklNewton_zero (g : K) :
    shiftedDunklNewton (N := N) K g 0 = (N : K) • (1 : ConfigOp N K) := by
  simp [shiftedDunklNewton_def, Nat.cast_smul_eq_nsmul]
theorem shiftedDunklNewton_one (g : K) :
    shiftedDunklNewton (N := N) K g 1 = ∑ i : Fin N, shiftedDunklOp K g i := by
  simp [shiftedDunklNewton_def]
/-- Permutation invariance of shifted Dunkl power sums `\mathcal{D}_l`. -/
theorem permOp_mul_shiftedDunklNewton (σ : Equiv.Perm (Fin N)) (g : K) (l : ℕ) :
    permOp K σ * shiftedDunklNewton K g l = shiftedDunklNewton K g l * permOp K σ := by
  have hpow (i : Fin N) (m : ℕ) :
      permOp K σ * shiftedDunklOp K g i ^ m = shiftedDunklOp K g (σ i) ^ m * permOp K σ := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, permOp_mul_shiftedDunklOp,
        ← mul_assoc, ← pow_succ]
  rw [shiftedDunklNewton_def, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hpow]; exact Equiv.sum_comp σ fun i ↦ shiftedDunklOp K g i ^ l * permOp K σ
theorem permOp_comm_shiftedDunklNewton (σ : Equiv.Perm (Fin N)) (g : K) (l : ℕ) :
    Commute (permOp K σ) (shiftedDunklNewton K g l) := permOp_mul_shiftedDunklNewton σ g l
theorem swapOp_comm_shiftedDunklNewton (a b : Fin N) (g : K) (l : ℕ) :
    Commute (swapOp K a b) (shiftedDunklNewton K g l) := by
  rw [swapOp_eq_permOp]; exact permOp_comm_shiftedDunklNewton (Equiv.swap a b) g l
/-- Multiplicative commutativity `\mathcal{D}_l \mathcal{D}_m = \mathcal{D}_m \mathcal{D}_l`. -/
theorem shiftedDunklNewton_mul_comm {g : K} (l m : ℕ) :
    shiftedDunklNewton (N := N) K g l * shiftedDunklNewton (N := N) K g m =
      shiftedDunklNewton (N := N) K g m * shiftedDunklNewton (N := N) K g l := by
  simp only [shiftedDunklNewton_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    (Commute.pow_pow (shiftedDunklOp_mul_comm j i) l m).eq
theorem commute_shiftedDunklNewton {g : K} (l m : ℕ) :
    Commute (shiftedDunklNewton (N := N) K g l) (shiftedDunklNewton (N := N) K g m) :=
  shiftedDunklNewton_mul_comm l m
/-- Mutually commuting shifted Dunkl power sums `[\mathcal{D}_l, \mathcal{D}_m] = 0`. -/
theorem shiftedDunklNewton_comm {g : K} (l m : ℕ) :
    ⁅shiftedDunklNewton (N := N) K g l, shiftedDunklNewton (N := N) K g m⁆ = 0 :=
  (Ring.lie_def _ _).trans (sub_eq_zero.mpr (shiftedDunklNewton_mul_comm l m))

private def symShiftedDunklProd (g : ℝ) (k : Fin N → ℕ) : ConfigOp N K :=
  (Finset.univ.filter fun l : Fin N ↦ l.1 ≠ 1).noncommProd
    (fun l : Fin N ↦ shiftedDunklNewton K (algebraMap ℝ K g) (l.1 + 1) ^ k l)
    (fun a _ b _ _ ↦ Commute.pow_pow (commute_shiftedDunklNewton (a.1 + 1) (b.1 + 1)) _ _)
private lemma shiftedDunklNewton_pow_rPowFun_mul (hN : 2 ≤ N) (g : K) (l m : ℕ) (b : ℝ) {d : ℕ}
    {P : MvPolynomial (Fin N) K} (hP : P.IsHomogeneous d) :
    ∃ Q : MvPolynomial (Fin N) K, Q.IsHomogeneous (d + l * m) ∧
      (shiftedDunklNewton K g l ^ m) (rPowFun hN (-b) K * polyToSmooth K P) =
        rPowFun hN (-(b + 2 * ((l * m : ℕ) : ℝ))) K * polyToSmooth K Q := by
  induction m generalizing d P with
  | zero => exact ⟨P, by simpa using hP, by simp⟩
  | succ m ih =>
    obtain ⟨Q, hQ_hom, hQ_eq⟩ := ih hP
    have hex (i : Fin N) : ∃ Qi : MvPolynomial (Fin N) K, Qi.IsHomogeneous (d + l * m + l) ∧
        (shiftedDunklOp K g i ^ l) (rPowFun hN (-(b + 2 * ((l * m : ℕ) : ℝ))) K *
          polyToSmooth K Q) = rPowFun hN (-((b + 2 * ((l * m : ℕ) : ℝ)) + 2 * (l : ℝ))) K *
          polyToSmooth K Qi := shiftedDunklOp_pow_rPowFun_mul hN g i l _ hQ_hom
    choose R hR_hom hR_eq using hex
    refine ⟨∑ i : Fin N, R i, by simpa [Nat.mul_succ, add_assoc] using
      MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ hR_hom i, ?_⟩
    rw [pow_succ', mul_apply_eq_comp, hQ_eq, shiftedDunklNewton_def, LinearMap.sum_apply]
    simp_rw [hR_eq, ← Finset.mul_sum, ← map_sum]; congr 2; push_cast; ring
end

/-- Symmetric deformed harmonic polynomial
`h_{\bf k}^{\mathrm{sym}}(x) = r^{2(E_0 + m_{\bf k} - 1)} \prod_{l \ne 2} \mathcal{D}_l^{k_l}
r^{2(1 - E_0)}`. -/
def symDeformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) : SmoothConfigFun N K :=
  rPowFun hN (2 * (groundEnergy N g + (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1),
      ((l.1 + 1 : ℕ) : ℝ) * (k l : ℝ)) - 1)) K *
    symShiftedDunklProd g k (rPowFun hN (2 * (1 - groundEnergy N g)) K)
theorem symDeformedHarmonicPoly_def (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) : symDeformedHarmonicPoly hN g K k =
      rPowFun hN (2 * (groundEnergy N g + (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1),
          ((l.1 + 1 : ℕ) : ℝ) * (k l : ℝ)) - 1)) K *
        ((Finset.univ.filter fun l : Fin N ↦ l.1 ≠ 1).noncommProd
          (fun l : Fin N ↦ shiftedDunklNewton K (algebraMap ℝ K g) (l.1 + 1) ^ k l)
          (fun a _ b _ _ ↦ Commute.pow_pow (commute_shiftedDunklNewton (a.1 + 1) (b.1 + 1)) _ _))
            (rPowFun hN (2 * (1 - groundEnergy N g)) K) := by rfl
@[simp] theorem symDeformedHarmonicPoly_zero (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] : symDeformedHarmonicPoly hN g K 0 = 1 := by
  have h1 : symShiftedDunklProd (N := N) (K := K) g 0 = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ by simp).trans (one_pow _)
  rw [symDeformedHarmonicPoly, h1, one_apply_eq_self]
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero,
    ← rPowFun_add]; convert rPowFun_zero hN (K := K) using 2; ring
section
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
/-- Permutation invariance of `h_{\bf k}^{\mathrm{sym}}`. -/
theorem permOp_symDeformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ) (σ : Equiv.Perm (Fin N))
    (k : Fin N → ℕ) :
    permOp K σ (symDeformedHarmonicPoly hN g K k) = symDeformedHarmonicPoly hN g K k := by
  have hcomm : Commute (permOp K σ) (symShiftedDunklProd (K := K) g k) :=
    commute_noncommProd_left _ _ _ _ fun l _ ↦
      (permOp_comm_shiftedDunklNewton σ (algebraMap ℝ K g) (l.1 + 1)).pow_right (k l)
  rw [symDeformedHarmonicPoly, permOp_mul_apply, permOp_rPowFun, ← mul_apply_eq_comp, hcomm.eq,
    mul_apply_eq_comp, permOp_rPowFun]
theorem swapOp_symDeformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ) (a b : Fin N) (k : Fin N → ℕ) :
    swapOp K a b (symDeformedHarmonicPoly hN g K k) = symDeformedHarmonicPoly hN g K k := by
  rw [swapOp_eq_permOp]; exact permOp_symDeformedHarmonicPoly hN g (Equiv.swap a b) k
end

/-- `symDeformedHarmonicPoly hN g K k` is a homogeneous polynomial of degree
`\sum_{l \ne 1} (l + 1) k_l`. -/
theorem symDeformedHarmonicPoly_isPoly (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ) :
    ∃ p : MvPolynomial (Fin N) K,
      p.IsHomogeneous (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1), (l.1 + 1) * k l) ∧
        symDeformedHarmonicPoly hN g K k = polyToSmooth K p := by
  obtain ⟨p, hp_hom, hp_eq⟩ := noncommProd_rPowFun_step (K := K) hN
    (fun l : Fin N ↦ shiftedDunklNewton K (algebraMap ℝ K g) (l.1 + 1) ^ k l)
    (fun l : Fin N ↦ (l.1 + 1) * k l)
    (fun l b _ _ hP ↦ shiftedDunklNewton_pow_rPowFun_mul hN _ (l.1 + 1) (k l) b hP)
    (Finset.univ.filter fun l : Fin N ↦ l.1 ≠ 1)
    (fun a _ b _ _ ↦ Commute.pow_pow (commute_shiftedDunklNewton (a.1 + 1) (b.1 + 1)) _ _)
    (2 * (groundEnergy N g - 1))
  exact ⟨p, hp_hom, by rw [symDeformedHarmonicPoly_def, show 2 * (1 - groundEnergy N g) =
    -(2 * (groundEnergy N g - 1)) by ring, hp_eq, ← mul_assoc, ← rPowFun_add, show 2 *
      (groundEnergy N g + (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1), ((l.1 + 1 : ℕ) :
      ℝ) * (k l : ℝ)) - 1) + -(2 * (groundEnergy N g - 1) + 2 * ∑ l ∈ Finset.univ.filter
      (fun l : Fin N ↦ l.1 ≠ 1), (((l.1 + 1) * k l : ℕ) : ℝ)) = 0 by push_cast; ring,
    rPowFun_zero, one_mul]⟩
/-- `symDeformedHarmonicPoly hN g K k` is a symmetric homogeneous polynomial. -/
theorem symDeformedHarmonicPoly_isSymmetricPoly (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ) :
    ∃ p : MvPolynomial (Fin N) K, p.IsSymmetric ∧
      p.IsHomogeneous (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1), (l.1 + 1) * k l) ∧
        symDeformedHarmonicPoly hN g K k = polyToSmooth K p := by
  obtain ⟨p, hp_hom, hp_eq⟩ := symDeformedHarmonicPoly_isPoly hN g K k
  exact ⟨p, fun σ ↦ polyToSmooth_injective K (by
    rw [← permOp_polyToSmooth, ← hp_eq, permOp_symDeformedHarmonicPoly]), hp_hom, hp_eq⟩

section
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- Euler homogeneity of `symDeformedHarmonicPoly` on `configOpens N`. -/
theorem radialDerivOp_symDeformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ) :
    radialDerivOp K (symDeformedHarmonicPoly hN g K k) =
      ((∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1), (l.1 + 1) * k l : ℕ) : K) •
        symDeformedHarmonicPoly hN g K k := by
  obtain ⟨p, hp_hom, hp_eq⟩ := symDeformedHarmonicPoly_isPoly hN g K k
  rw [hp_eq, radialDerivOp_polyToSmooth_of_isHomogeneous hp_hom]
/-- Euler homogeneity
`r \partial_r h_{\bf k}^{\mathrm{sym}} = m_{\bf k} h_{\bf k}^{\mathrm{sym}}` when `k_2 = 0`. -/
theorem radialDerivOp_symDeformedHarmonicPoly_of_k2_zero (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ)
    (hk2 : k ⟨1, by omega⟩ = 0) :
    radialDerivOp K (symDeformedHarmonicPoly hN g K k) =
      ((∑ l : Fin N, (l.1 + 1) * k l : ℕ) : K) • symDeformedHarmonicPoly hN g K k := by
  rw [radialDerivOp_symDeformedHarmonicPoly]; congr 2; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.1 = 1 <;> [simp [show l = ⟨1, by omega⟩ from Fin.ext hl, hk2]; simp [hl]]
/-- Deformed Laplace equation `\nabla'^2 h_{\bf k}^{\mathrm{sym}} = 0`. -/
theorem shiftedLaplacian_symDeformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ) :
    (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2)
        (symDeformedHarmonicPoly hN g K k) = 0 := by
  set a : ℝ := 2 * (groundEnergy N g - 1)
  set m : ℝ := ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1),
    ((l.1 + 1 : ℕ) : ℝ) * (k l : ℝ)
  set F : SmoothConfigFun N K := symShiftedDunklProd g k (rPowFun hN (-a) K)
  have hcomm : Commute (shiftedDunklNewton K (algebraMap ℝ K g) 2)
      (symShiftedDunklProd (K := K) g k) := commute_noncommProd_left _ _ _ _ fun l _ ↦
    (commute_shiftedDunklNewton 2 (l.1 + 1)).pow_right (k l)
  have hF_harm : (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) F = 0 := by
    change (shiftedDunklNewton (N := N) K (algebraMap ℝ K g) 2 *
      symShiftedDunklProd (K := K) g k) (rPowFun hN (-a) K) = 0
    rw [hcomm.eq, mul_apply_eq_comp, shiftedDunklNewton_def,
      show -a = 2 * (1 - groundEnergy N g) by dsimp [a]; ring,
      shiftedLaplacian_ground_rPowFun, map_zero]
  have hF_rad : radialDerivOp K F = algebraMap ℝ K (-(a + m)) • F := by
    simpa [F, symShiftedDunklProd, m] using radialDerivOp_noncommProd_rPowFun (K := K) hN
      (fun l : Fin N ↦ shiftedDunklNewton K (algebraMap ℝ K g) (l.1 + 1) ^ k l)
      (fun l : Fin N ↦ (l.1 + 1) * k l)
      (fun l b _ _ hP ↦ shiftedDunklNewton_pow_rPowFun_mul hN _ (l.1 + 1) (k l) b hP)
      (Finset.univ.filter fun l : Fin N ↦ l.1 ≠ 1)
      (fun a _ b _ _ ↦ Commute.pow_pow (commute_shiftedDunklNewton (a.1 + 1) (b.1 + 1)) _ _) a
  rw [symDeformedHarmonicPoly, show 2 * (1 - groundEnergy N g) = -a by dsimp [a]; ring]
  exact shiftedLaplacian_rPowFun_mul_eq_zero hN g m (by simpa [a] using hF_rad) hF_harm
end

end DeformedHarmonicPolynomials

end Papers.arxiv_2306_17677
