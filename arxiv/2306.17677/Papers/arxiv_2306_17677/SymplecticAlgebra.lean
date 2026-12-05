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

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dunkl-Deformed Symplectic Algebra, Angular Momentum, and Spectrum-Generating Relations

Formalizes Section 2.1–2.3 of `arXiv:2306.17677v1` (L476–711,
Eqs. `\eqref{EF}`–`\eqref{comFiiEii}`):
the symplectic generators `E_{ij}`, `F_{ij}`, `F_{ij}^+`; the deformed `u(N)` subalgebra, crossing
relation, and Casimir `C = H^2 - (S - N/2)^2`; Dunkl angular momentum `L_{ij}`, Fradkin tensor
`I_{ij}`, and angular Calogero Hamiltonian `H_\Omega` with radial form `\eqref{Homega'}`; and the
spectrum-generating commutators `[F_{ij}, F_{kl}^+]`, `[F_{ij}, E_{kl}]`, `[F_{ij}^\pm, L_{kl}]`,
together with sharp repairs and standard-axiom disproofs of the L551, L626, L628, and L695–697
statement discrepancies.

## Main declarations
- `sympE`, `sympF`, `sympFPlus`, `sympE_comm_sympE`, `sympE_mul_sympE_add_exchangeMat`,
  `sympCasimir`, `sympCasimir_eq`: `sp(2N)` generators and `u(N)` algebra.
- `dunklAngMom`, `fradkinOp`, `dunklAngMomSq`, `angularCalogeroHam`,
  `angularCalogeroHam_eq_radial`, `angularCalogeroHam_comm_dunklAngMom`, `dunklAngMom_comm`.
- `sympF_comm_sympFPlus`, `sympF_comm_sympE`, `sympFPlus_comm_sympE_of_ne`,
  `sympF_comm_dunklAngMom`, `sympF_self_comm_sympFPlus_self_diag`, and the L551/L626/L628/L695
  disproofs.

## Source correspondence
- `main.tex`, Section 2.1–2.3 (L476–711).

## Formalization notes
- `main.tex:550-552` (L551): literal `+ L_{jl} S_{ik}` in `[L_{ij}, L_{kl}]` is refuted in
  `erratum_L551_dunklAngMom_comm_disproof`; sharp `- L_{jl} S_{ik}` is proved in `dunklAngMom_comm`.
- `main.tex:625-626` (L626): distinct-index `[F_{ij}, F_{kl}^+]` omits `+ S_{ik} S_{jl} +
  S_{il} S_{jk}` (refuted in `erratum_L626_sympF_comm_sympFPlus_distinct_disproof`, repaired in
  `sympF_comm_sympFPlus_of_pairwise_ne`).
- `main.tex:627-629` (L628): distinct-index `[F_{ij}, E_{kl}]` prints `F_{kl} S_{jk}` for
  `F_{il} S_{jk}` (refuted in `erratum_L628_sympF_comm_sympE_distinct_disproof`, repaired in
  `sympF_comm_sympE_of_pairwise_ne`).
- `main.tex:694-698` (`\eqref{comFiiFii}`, L695–697): omits `+ S_{ii}` (refuted in
  `erratum_L695_sympFii_disproof` for all `1 ≤ N`, repaired in
  `sympF_self_comm_sympFPlus_self_diag`).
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
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) =
      2 • ∑ p ∈ orderedPairs N, F p.1 p.2 := by
  rw [sum_erase_eq_sum_pairs, two_nsmul]; congr 1; exact Finset.sum_congr rfl fun p _ ↦ hF p.1 p.2
private lemma natCast_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    {n : ℕ} (hn : n ≠ 0) : (n : K) ≠ 0 :=
  fun h ↦ hn (Nat.cast_injective ((RingHom.injective (algebraMap ℝ K)) (by simpa using h)))
private lemma two_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (2 : K) ≠ 0 := by simpa using natCast_ne_zero_K K (by decide : 2 ≠ 0)
private lemma sub_swap_eq {M : Type*} [AddCommGroup M] {a b c d : M} (h : a - b = c - d) :
    b - d = a - c := by rw [sub_eq_iff_eq_add] at h ⊢; rw [h]; abel
private lemma eq_of_sub_sub_eq_zero {M : Type*} [AddCommGroup M] {a b h : M}
    (hh : h = 0) (hab : a - b - h = 0) : a = b :=
  sub_eq_zero.mp (by simpa [hh] using hab)

section LieHelpers
variable {A : Type*} [Ring A]
private lemma ring_add_lie (x y z : A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_add (x y z : A) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_sub_lie (x y z : A) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_lie_sub (x y z : A) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma ring_neg_lie (x y : A) : ⁅-x, y⁆ = -⁅x, y⁆ := by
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
end LieHelpers

section OpAndEquivarianceHelpers
variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma coordMulOp_eq_mulOp (i : Fin N) :
    coordMulOp K i = mulOp (coordFun K i) := by ext f x; simp
private lemma invDiffMulOp_eq_mulOp (i j : Fin N) :
    invDiffMulOp K i j = mulOp (invDiffFun K i j) := by ext f x; simp
private lemma mulOp_sub (φ ψ : SmoothConfigFun N K) :
    mulOp (φ - ψ) = mulOp φ - mulOp ψ := by ext f x; simp [sub_mul]
private lemma mulOp_sum {ι : Type*} (s : Finset ι) (f : ι → SmoothConfigFun N K) :
    mulOp (∑ i ∈ s, f i) = ∑ i ∈ s, mulOp (f i) := by ext g x; simp [mulOp_apply, Finset.sum_mul]
private lemma mulOp_rSqFun : mulOp (rSqFun (N := N) K) = ∑ i : Fin N, coordMulOp K i ^ 2 := by
  rw [rSqFun_def, mulOp_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_two, coordMulOp_eq_mulOp, mulOp_mul]
private lemma swapOp_mul_coordMulOp (i j k : Fin N) :
    swapOp K i j * coordMulOp K k = coordMulOp K (Equiv.swap i j k) * swapOp K i j := by
  ext f x; simp [mul_apply_eq_comp]
private lemma exchangeMat_mul_of_ne (g : K) {X : Fin N → ConfigOp N K}
    (hX : ∀ a b c, swapOp K a b * X c = X (Equiv.swap a b c) * swapOp K a b)
    {a b c : Fin N} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    exchangeMat K g a b * X c = X c * exchangeMat K g a b := by
  rw [exchangeMat_of_ne g hab, smul_mul_assoc, mul_smul_comm, hX,
    Equiv.swap_apply_of_ne_of_ne hca hcb]
private lemma exchangeMat_mul_swap_of_ne (g : K) {X : Fin N → ConfigOp N K}
    (hX : ∀ a b c, swapOp K a b * X c = X (Equiv.swap a b c) * swapOp K a b)
    {a b : Fin N} (hab : a ≠ b) : exchangeMat K g a b * X a = X b * exchangeMat K g a b := by
  rw [exchangeMat_of_ne g hab, smul_mul_assoc, mul_smul_comm, hX, Equiv.swap_apply_left]
private lemma swap_create (g : K) {a b : Fin N} (hab : a ≠ b) :
    exchangeMat K g a b * createOp K g a = createOp K g b * exchangeMat K g a b :=
  exchangeMat_mul_swap_of_ne g (fun u v w ↦ swapOp_mul_createOp u v g w) hab
private lemma swap_annihil (g : K) {a b : Fin N} (hab : a ≠ b) :
    exchangeMat K g a b * annihilOp K g a = annihilOp K g b * exchangeMat K g a b :=
  exchangeMat_mul_swap_of_ne g (fun u v w ↦ swapOp_mul_annihilOp u v g w) hab
private lemma swap_create' (g : K) {a b : Fin N} (hab : a ≠ b) :
    exchangeMat K g a b * createOp K g b = createOp K g a * exchangeMat K g a b := by
  rw [← exchangeMat_symm g a b, swap_create g hab.symm, exchangeMat_symm g a b]
private lemma swap_annihil' (g : K) {a b : Fin N} (hab : a ≠ b) :
    exchangeMat K g a b * annihilOp K g b = annihilOp K g a * exchangeMat K g a b := by
  rw [← exchangeMat_symm g a b, swap_annihil g hab.symm, exchangeMat_symm g a b]
private lemma exchangeMat_sq_of_ne (g : K) {a b : Fin N} (hab : a ≠ b) :
    exchangeMat K g a b * exchangeMat K g a b = (g * g) • (1 : ConfigOp N K) := by
  rw [exchangeMat_of_ne g hab, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, swapOp_sq]
private lemma exchangeMat_comm_equivariant_swap (g : K) {X : Fin N → ConfigOp N K}
    (hX : ∀ a b c, swapOp K a b * X c = X (Equiv.swap a b c) * swapOp K a b) (a b c : Fin N) :
    ⁅exchangeMat K g a b, X c⁆ = ⁅exchangeMat K g c b, X a⁆ := by
  rcases eq_or_ne a c with rfl | hac; · rfl
  have hdiag (u v : Fin N) (huv : u ≠ v) :
      ⁅exchangeMat K g u u, X v⁆ = ⁅exchangeMat K g v u, X u⁆ := by
    rw [exchangeMat_self, ring_add_lie, ring_lie_one, zero_add, ring_smul_lie, sum_lie,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero fun k hk ↦ by rw [Ring.lie_def, hX,
        Equiv.swap_apply_of_ne_of_ne huv.symm (Finset.mem_erase.mp hk).1.symm, sub_self],
      add_zero, exchangeMat_of_ne g huv.symm, ring_smul_lie, neg_smul, Ring.lie_def, hX,
      Equiv.swap_apply_right, Ring.lie_def, hX, Equiv.swap_apply_right, swapOp_comm K v u,
      ← neg_sub (X v * swapOp K u v), smul_neg]
  rcases eq_or_ne a b with rfl | hab; · exact hdiag a c hac
  rcases eq_or_ne c b with rfl | hcb; · exact (hdiag c a hac.symm).symm
  rw [Ring.lie_def, exchangeMat_mul_of_ne g hX hab hac.symm hcb, sub_self,
    Ring.lie_def, exchangeMat_mul_of_ne g hX hcb hac hab, sub_self]
private lemma exchangeSum_lie_of_equivariant (g : K) (X : Fin N → ConfigOp N K)
    (hX : ∀ a b c, swapOp K a b * X c = X (Equiv.swap a b c) * swapOp K a b) (i : Fin N) :
    ⁅exchangeSum (N := N) K g, X i⁆ =
      g • ∑ k ∈ Finset.univ.erase i, (X i - X k) * swapOp K i k := by
  rw [exchangeSum_eq, ← orderedPairs, ring_smul_lie, sum_lie, neg_smul, ← smul_neg,
    ← Finset.sum_neg_distrib]
  have hs := sum_erase_eq_sum_pairs (fun a b : Fin N ↦ if a = i then
    (X i - X b) * swapOp K i b else (0 : ConfigOp N K))
  rw [Finset.sum_eq_single i (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
    (fun h ↦ absurd (Finset.mem_univ i) h), ← Finset.sum_add_distrib] at hs
  simp only [↓reduceIte] at hs
  refine congrArg (g • ·) ((Finset.sum_congr rfl fun p hp ↦ ?_).trans hs.symm)
  rw [Ring.lie_def, hX]; have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rcases eq_or_ne i p.1 with rfl | h1; · simp [hlt.ne', sub_mul]
  rcases eq_or_ne i p.2 with rfl | h2; · simp [h1.symm, sub_mul, swapOp_comm K p.1 p.2]
  simp [h1.symm, h2.symm, Equiv.swap_apply_of_ne_of_ne h1 h2]
private lemma sum_exchangeMat_mul_equivariant (g : K) (X : Fin N → ConfigOp N K)
    (hX : ∀ a b c, swapOp K a b * X c = X (Equiv.swap a b c) * swapOp K a b) (i : Fin N) :
    ∑ j : Fin N, exchangeMat K g i j * X j = X i - ⁅exchangeSum (N := N) K g, X i⁆ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMat_self, add_mul, one_mul,
    smul_mul_assoc, Finset.sum_mul, add_assoc,
    show ∑ k ∈ Finset.univ.erase i, exchangeMat K g i k * X k =
        g • ∑ k ∈ Finset.univ.erase i, -(X i * swapOp K i k) by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [exchangeMat_of_ne g (Ne.symm (Finset.mem_erase.mp hk).1), smul_mul_assoc, hX,
          Equiv.swap_apply_right, neg_smul, smul_neg],
    ← smul_add, ← Finset.sum_add_distrib, exchangeSum_lie_of_equivariant g X hX i,
    sub_eq_add_neg, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hX, Equiv.swap_apply_left, sub_mul]; abel
private lemma sum_exchangeMat_antiComm_equivariant (g : K) (X : Fin N → ConfigOp N K)
    (hX : ∀ a b c, swapOp K a b * X c = X (Equiv.swap a b c) * swapOp K a b) (i : Fin N) :
    ∑ j : Fin N, (exchangeMat K g i j * X j + X j * exchangeMat K g i j) = (2 : K) • X i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMat_self,
    show ∑ j ∈ Finset.univ.erase i, (exchangeMat K g i j * X j + X j * exchangeMat K g i j) =
        -(g • ∑ j ∈ Finset.univ.erase i, (X i + X j) * swapOp K i j) by
      rw [← neg_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [exchangeMat_of_ne g (Ne.symm (Finset.mem_erase.mp hj).1), smul_mul_assoc,
          mul_smul_comm, hX, Equiv.swap_apply_right, ← smul_add, add_mul],
    add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum, add_assoc (X i), add_left_comm (g • _), ← add_assoc (X i), ← smul_add,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ by
      rw [hX, Equiv.swap_apply_left, ← add_mul, add_comm (X k)],
    ← two_smul K, add_assoc, add_neg_cancel, add_zero]
private lemma mul_mul_assoc {A : Type*} [Semigroup A] {U a b a' b' : A}
    (ha : U * a = a' * U) (hb : U * b = b' * U) : U * (a * b) = a' * b' * U := by
  rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
end OpAndEquivarianceHelpers
end AlgebraicHelpers

section SymplecticGenerators

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

/-- Dunkl-deformed symplectic generator `E_{ij} = a_i^+ a_j`. -/
def sympE (g : K) (i j : Fin N) : ConfigOp N K := createOp K g i * annihilOp K g j
/-- Dunkl-deformed symplectic lowering generator `F_{ij} = a_i a_j`. -/
def sympF (g : K) (i j : Fin N) : ConfigOp N K := annihilOp K g i * annihilOp K g j
/-- Dunkl-deformed symplectic raising generator `F_{ij}^+ = a_i^+ a_j^+`. -/
def sympFPlus (g : K) (i j : Fin N) : ConfigOp N K := createOp K g i * createOp K g j

variable {K}

theorem sympE_def (g : K) (i j : Fin N) :
    sympE K g i j = createOp K g i * annihilOp K g j := by rfl
theorem sympE_apply (g : K) (i j : Fin N) (f : SmoothConfigFun N K) :
    sympE K g i j f = createOp K g i (annihilOp K g j f) := by rw [sympE_def, mul_apply_eq_comp]
theorem sympF_def (g : K) (i j : Fin N) :
    sympF K g i j = annihilOp K g i * annihilOp K g j := by rfl
theorem sympF_apply (g : K) (i j : Fin N) (f : SmoothConfigFun N K) :
    sympF K g i j f = annihilOp K g i (annihilOp K g j f) := by rw [sympF_def, mul_apply_eq_comp]
theorem sympFPlus_def (g : K) (i j : Fin N) :
    sympFPlus K g i j = createOp K g i * createOp K g j := by rfl
theorem sympFPlus_apply (g : K) (i j : Fin N) (f : SmoothConfigFun N K) :
    sympFPlus K g i j f = createOp K g i (createOp K g j f) := by
  rw [sympFPlus_def, mul_apply_eq_comp]
theorem sympF_symm (g : K) (i j : Fin N) : sympF K g i j = sympF K g j i := by
  rw [sympF_def, sympF_def, annihilOp_mul_comm]
theorem sympFPlus_symm (g : K) (i j : Fin N) : sympFPlus K g i j = sympFPlus K g j i := by
  rw [sympFPlus_def, sympFPlus_def, createOp_mul_comm]

theorem permOp_mul_sympE (σ : Equiv.Perm (Fin N)) (g : K) (i j : Fin N) :
    permOp K σ * sympE K g i j = sympE K g (σ i) (σ j) * permOp K σ :=
  mul_mul_assoc (permOp_mul_createOp σ g i) (permOp_mul_annihilOp σ g j)
theorem swapOp_mul_sympE (a b : Fin N) (g : K) (i j : Fin N) : swapOp K a b * sympE K g i j =
    sympE K g (Equiv.swap a b i) (Equiv.swap a b j) * swapOp K a b :=
  mul_mul_assoc (swapOp_mul_createOp a b g i) (swapOp_mul_annihilOp a b g j)
theorem permOp_mul_sympF (σ : Equiv.Perm (Fin N)) (g : K) (i j : Fin N) :
    permOp K σ * sympF K g i j = sympF K g (σ i) (σ j) * permOp K σ :=
  mul_mul_assoc (permOp_mul_annihilOp σ g i) (permOp_mul_annihilOp σ g j)
theorem swapOp_mul_sympF (a b : Fin N) (g : K) (i j : Fin N) : swapOp K a b * sympF K g i j =
    sympF K g (Equiv.swap a b i) (Equiv.swap a b j) * swapOp K a b :=
  mul_mul_assoc (swapOp_mul_annihilOp a b g i) (swapOp_mul_annihilOp a b g j)
theorem permOp_mul_sympFPlus (σ : Equiv.Perm (Fin N)) (g : K) (i j : Fin N) :
    permOp K σ * sympFPlus K g i j = sympFPlus K g (σ i) (σ j) * permOp K σ :=
  mul_mul_assoc (permOp_mul_createOp σ g i) (permOp_mul_createOp σ g j)
theorem swapOp_mul_sympFPlus (a b : Fin N) (g : K) (i j : Fin N) :
    swapOp K a b * sympFPlus K g i j =
      sympFPlus K g (Equiv.swap a b i) (Equiv.swap a b j) * swapOp K a b :=
  mul_mul_assoc (swapOp_mul_createOp a b g i) (swapOp_mul_createOp a b g j)

theorem preservesTestSupport_sympE (g : ℂ) (i j : Fin N) :
    PreservesTestSupport (sympE ℂ g i j) := sympE_def g i j ▸ preservesTestSupport_mul
  (preservesTestSupport_createOp g i) (preservesTestSupport_annihilOp g j)
theorem preservesTestSupport_sympF (g : ℂ) (i j : Fin N) :
    PreservesTestSupport (sympF ℂ g i j) := sympF_def g i j ▸ preservesTestSupport_mul
  (preservesTestSupport_annihilOp g i) (preservesTestSupport_annihilOp g j)
theorem preservesTestSupport_sympFPlus (g : ℂ) (i j : Fin N) :
    PreservesTestSupport (sympFPlus ℂ g i j) := sympFPlus_def g i j ▸ preservesTestSupport_mul
  (preservesTestSupport_createOp g i) (preservesTestSupport_createOp g j)

theorem isFormalAdjoint_sympE (g : ℝ) (i j : Fin N) :
    IsFormalAdjoint (sympE ℂ (g : ℂ) i j) (sympE ℂ (g : ℂ) j i) := sympE_def (g : ℂ) i j ▸
  sympE_def (g : ℂ) j i ▸ isFormalAdjoint_mul
    (isFormalAdjoint_symm (isFormalAdjoint_annihilOp_createOp g i))
    (isFormalAdjoint_annihilOp_createOp g j) (preservesTestSupport_annihilOp (g : ℂ) j)
    (preservesTestSupport_annihilOp (g : ℂ) i)
theorem isFormalAdjoint_sympF_sympFPlus (g : ℝ) (i j : Fin N) :
    IsFormalAdjoint (sympF ℂ (g : ℂ) i j) (sympFPlus ℂ (g : ℂ) i j) := by
  rw [sympF_def, sympFPlus_symm, sympFPlus_def]
  exact isFormalAdjoint_mul (isFormalAdjoint_annihilOp_createOp g i)
    (isFormalAdjoint_annihilOp_createOp g j) (preservesTestSupport_annihilOp (g : ℂ) j)
    (preservesTestSupport_createOp (g : ℂ) i)
theorem isFormalAdjoint_sympFPlus_sympF (g : ℝ) (i j : Fin N) :
    IsFormalAdjoint (sympFPlus ℂ (g : ℂ) i j) (sympF ℂ (g : ℂ) i j) :=
  isFormalAdjoint_symm (isFormalAdjoint_sympF_sympFPlus g i j)

theorem calogeroHam_comm_sympE (g : K) (i j : Fin N) :
    ⁅calogeroHam (N := N) K g, sympE K g i j⁆ = 0 := by
  rw [sympE_def, ring_lie_mul, calogeroHam_comm_createOp, calogeroHam_comm_annihilOp,
    mul_neg, add_neg_cancel]
theorem calogeroHam_comm_sympF (g : K) (i j : Fin N) :
    ⁅calogeroHam (N := N) K g, sympF K g i j⁆ = (-2 : K) • sympF K g i j := by
  rw [sympF_def, ring_lie_mul, calogeroHam_comm_annihilOp, calogeroHam_comm_annihilOp,
    neg_mul, mul_neg, ← neg_add, ← two_smul K, ← neg_smul]
theorem calogeroHam_comm_sympFPlus (g : K) (i j : Fin N) :
    ⁅calogeroHam (N := N) K g, sympFPlus K g i j⁆ = (2 : K) • sympFPlus K g i j := by
  rw [sympFPlus_def, ring_lie_mul, calogeroHam_comm_createOp, calogeroHam_comm_createOp,
    ← two_smul K]

end SymplecticGenerators

section UnitarySubalgebraAndAngularMomentum

variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

private lemma annihilOp_mul_createOp (g : K) (i j : Fin N) :
    annihilOp K g i * createOp K g j = sympE K g j i + exchangeMat K g j i := by
  have hc := annihilOp_comm_createOp (K := K) (g := g) i j
  rw [Ring.lie_def] at hc; rw [sympE_def, ← exchangeMat_symm g j i, ← hc]; noncomm_ring

theorem sympE_comm_createOp (g : K) (i j k : Fin N) :
    ⁅sympE K g i j, createOp K g k⁆ = createOp K g i * exchangeMat K g j k := by
  rw [sympE_def, ring_mul_lie, annihilOp_comm_createOp, createOp_comm_createOp, zero_mul,
    add_zero]

theorem sympE_comm_annihilOp (g : K) (i j k : Fin N) :
    ⁅sympE K g i j, annihilOp K g k⁆ = -exchangeMat K g i k * annihilOp K g j := by
  rw [sympE_def, ring_mul_lie, annihilOp_comm_annihilOp, mul_zero, zero_add,
    ← ring_lie_skew, annihilOp_comm_createOp, exchangeMat_symm g k i, neg_mul]

/-- Quadratic crossing relation `E_{ij}(E_{kl} + S_{kl}) = E_{il}(E_{kj} + S_{kj})`. -/
theorem sympE_mul_sympE_add_exchangeMat (g : K) (i j k l : Fin N) :
    sympE K g i j * (sympE K g k l + exchangeMat K g k l) =
      sympE K g i l * (sympE K g k j + exchangeMat K g k j) := by
  rw [← annihilOp_mul_createOp, ← annihilOp_mul_createOp, sympE_def, sympE_def]
  simp only [mul_assoc]; rw [← mul_assoc (annihilOp K g j), annihilOp_mul_comm j l, mul_assoc]

/-- Commutation relation of the Dunkl unitary algebra `u(N)`. -/
theorem sympE_comm_sympE (g : K) (i j k l : Fin N) :
    ⁅sympE K g i j, sympE K g k l⁆ =
      sympE K g i l * exchangeMat K g j k - exchangeMat K g i l * sympE K g k j +
        ⁅exchangeMat K g k l, sympE K g i j⁆ := by
  have hc := exchangeMat_comm_equivariant_swap g
    (fun a b c : Fin N ↦ swapOp_mul_createOp a b g c) k l i
  rw [Ring.lie_def, Ring.lie_def] at hc
  have hcr := sympE_mul_sympE_add_exchangeMat g i j k l
  rw [mul_add, mul_add, exchangeMat_symm g j k] at hcr
  have hs : createOp K g i * (annihilOp K g l * createOp K g k) -
      createOp K g k * (annihilOp K g l * createOp K g i) =
      exchangeMat K g k l * createOp K g i - exchangeMat K g i l * createOp K g k := by
    rw [annihilOp_mul_createOp, annihilOp_mul_createOp, ← sub_swap_eq hc]
    simp only [sympE_def, mul_add, ← mul_assoc, createOp_mul_comm i k]; abel
  have hex : sympE K g i l * sympE K g k j - sympE K g k l * sympE K g i j =
      exchangeMat K g k l * sympE K g i j - exchangeMat K g i l * sympE K g k j := by
    simpa only [sympE_def, sub_mul, mul_assoc] using congrArg (· * annihilOp K g j) hs
  rw [Ring.lie_def, Ring.lie_def, eq_sub_of_add_eq hcr]
  exact eq_of_sub_sub_eq_zero (sub_eq_zero.mpr hex) (by abel)

variable (K)

/-- Casimir element `C = \sum_{i,j} E_{ij}(E_{ji} + S_{ji})` of the Dunkl unitary algebra. -/
def sympCasimir (g : K) : ConfigOp N K :=
  ∑ i : Fin N, ∑ j : Fin N, sympE K g i j * (sympE K g j i + exchangeMat K g j i)

variable {K}

theorem sympCasimir_def (g : K) : sympCasimir (N := N) K g =
    ∑ i : Fin N, ∑ j : Fin N, sympE K g i j * (sympE K g j i + exchangeMat K g j i) := by rfl
theorem sympCasimir_apply (g : K) (f : SmoothConfigFun N K) : sympCasimir (N := N) K g f =
    ∑ i : Fin N, ∑ j : Fin N, (sympE K g i j * (sympE K g j i + exchangeMat K g j i)) f := by
  rw [sympCasimir_def, LinearMap.sum_apply]; simp_rw [LinearMap.sum_apply]

/-- Casimir identity `C = H^2 - (S - N / 2)^2`. -/
theorem sympCasimir_eq (g : K) :
    sympCasimir (N := N) K g =
      calogeroHam (N := N) K g ^ 2 - (exchangeSum (N := N) K g - ((N : K) / 2) • 1) ^ 2 := by
  rw [sympCasimir_def, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    sympE_mul_sympE_add_exchangeMat g i j j i]
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_exchangeMat_self]
  let E := ∑ i : Fin N, sympE K g i i; let S := exchangeSum (N := N) K g
  let c : ConfigOp N K := ((N : K) / 2) • 1
  have hH := calogeroHam_eq_sum_create_mul_annihil (N := N) (K := K) g
  simp_rw [← sympE_def] at hH
  have hE : E = calogeroHam (N := N) K g + (S - c) := by
    change calogeroHam (N := N) K g = E + c - S at hH; rw [hH]; abel
  have hS : E + ((N : K) • (1 : ConfigOp N K) - (2 : K) • S) =
      calogeroHam (N := N) K g - (S - c) := by
    rw [hE, show (N : K) • (1 : ConfigOp N K) = (2 : K) • c by
      simp only [c, smul_smul, mul_div_cancel₀ _ (two_ne_zero_K K)], two_smul, two_smul]; abel
  have hcomm : calogeroHam (N := N) K g * (S - c) = (S - c) * calogeroHam (N := N) K g := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      ← sub_eq_zero.mp (exchangeSum_comm_calogeroHam (N := N) (K := K) g)]
  change E * (E + ((N : K) • (1 : ConfigOp N K) - (2 : K) • S)) = _
  rw [hS, hE, pow_two, pow_two, mul_sub, add_mul, add_mul, hcomm]; abel

/-- Dunkl angular momentum tensor `L_{ij} = \imath (E_{ij} - E_{ji})`. -/
def dunklAngMom (g : ℂ) (i j : Fin N) : ConfigOp N ℂ :=
  Complex.I • (sympE ℂ g i j - sympE ℂ g j i)
variable (K) in
/-- Fradkin symmetry tensor `I_{ij} = E_{ij} + E_{ji}`. -/
def fradkinOp (g : K) (i j : Fin N) : ConfigOp N K := sympE K g i j + sympE K g j i

theorem dunklAngMom_def (g : ℂ) (i j : Fin N) :
    dunklAngMom g i j = Complex.I • (sympE ℂ g i j - sympE ℂ g j i) := by rfl
theorem dunklAngMom_apply (g : ℂ) (i j : Fin N) (f : SmoothConfigFun N ℂ) :
    dunklAngMom g i j f = Complex.I • (sympE ℂ g i j f - sympE ℂ g j i f) := by
  rw [dunklAngMom_def, LinearMap.smul_apply, LinearMap.sub_apply]
theorem fradkinOp_def (g : K) (i j : Fin N) :
    fradkinOp K g i j = sympE K g i j + sympE K g j i := by rfl
theorem fradkinOp_apply (g : K) (i j : Fin N) (f : SmoothConfigFun N K) :
    fradkinOp K g i j f = sympE K g i j f + sympE K g j i f := by
  rw [fradkinOp_def, LinearMap.add_apply]
@[simp] theorem dunklAngMom_self (g : ℂ) (i : Fin N) : dunklAngMom g i i = 0 := by
  simp [dunklAngMom_def]
theorem dunklAngMom_skew (g : ℂ) (i j : Fin N) : dunklAngMom g j i = -dunklAngMom g i j := by
  simp [dunklAngMom_def, ← smul_neg]
theorem fradkinOp_symm (g : K) (i j : Fin N) : fradkinOp K g j i = fradkinOp K g i j := by
  simp [fradkinOp_def, add_comm]

private lemma algebraMap_inv_sqrt_two_sq :
    algebraMap ℝ K (Real.sqrt 2)⁻¹ * algebraMap ℝ K (Real.sqrt 2)⁻¹ = (1 / 2 : K) := by
  rw [← map_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div, map_inv₀, map_ofNat]

private lemma sympE_sub_sympE_eq_coord_dunkl (g : K) (i j : Fin N) :
    sympE K g i j - sympE K g j i =
      coordMulOp K i * dunklOp K g j - coordMulOp K j * dunklOp K g i := by
  have hexp (a b : Fin N) : sympE K g a b = (1 / 2 : K) • (coordMulOp K a * coordMulOp K b +
      coordMulOp K a * dunklOp K g b - dunklOp K g a * coordMulOp K b -
      dunklOp K g a * dunklOp K g b) := by
    rw [sympE_def, createOp_def, annihilOp_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      algebraMap_inv_sqrt_two_sq]; congr 1; noncomm_ring
  have h1 := dunklOp_comm_coordMulOp (K := K) (g := g) i j
  have h2 := dunklOp_comm_coordMulOp (K := K) (g := g) j i
  rw [Ring.lie_def, sub_eq_iff_eq_add] at h1 h2
  rw [hexp i j, hexp j i, ← smul_sub, coordMulOp_comm (N := N) K i j,
    dunklOp_mul_comm (N := N) (K := K) (g := g) i j, h1, h2, exchangeMat_symm g j i]
  refine smul_right_injective _ (two_ne_zero_K K) ?_; dsimp only
  rw [smul_smul, one_div, mul_inv_cancel₀ (two_ne_zero_K K), one_smul, two_smul]; abel

/-- Coordinate-Dunkl form `L_{ij} = \imath (x_i \nabla_j - x_j \nabla_i)` of `dunklAngMom`. -/
theorem dunklAngMom_eq_coord_dunkl (g : ℂ) (i j : Fin N) : dunklAngMom g i j =
    Complex.I • (coordMulOp ℂ i * dunklOp ℂ g j - coordMulOp ℂ j * dunklOp ℂ g i) := by
  rw [dunklAngMom_def, sympE_sub_sympE_eq_coord_dunkl]

theorem preservesTestSupport_dunklAngMom (g : ℂ) (i j : Fin N) :
    PreservesTestSupport (dunklAngMom g i j) := dunklAngMom_def g i j ▸
  preservesTestSupport_smul Complex.I (preservesTestSupport_sub
    (preservesTestSupport_sympE g i j) (preservesTestSupport_sympE g j i))
theorem preservesTestSupport_fradkinOp (g : ℂ) (i j : Fin N) :
    PreservesTestSupport (fradkinOp ℂ g i j) := fradkinOp_def g i j ▸
  preservesTestSupport_add (preservesTestSupport_sympE g i j) (preservesTestSupport_sympE g j i)
theorem isFormalAdjoint_dunklAngMom (g : ℝ) (i j : Fin N) :
    IsFormalAdjoint (dunklAngMom (g : ℂ) i j) (dunklAngMom (g : ℂ) i j) :=
  dunklAngMom_def (g : ℂ) i j ▸ isFormalAdjoint_I_smul_sub (isFormalAdjoint_sympE g i j)
theorem isFormalAdjoint_fradkinOp (g : ℝ) (i j : Fin N) :
    IsFormalAdjoint (fradkinOp ℂ (g : ℂ) i j) (fradkinOp ℂ (g : ℂ) i j) :=
  fradkinOp_def (g : ℂ) i j ▸ isFormalAdjoint_add_adjoint (isFormalAdjoint_sympE g i j)

theorem calogeroHam_comm_dunklAngMom (g : ℂ) (i j : Fin N) :
    ⁅calogeroHam (N := N) ℂ g, dunklAngMom g i j⁆ = 0 := by
  rw [dunklAngMom_def, ring_lie_smul, ring_lie_sub, calogeroHam_comm_sympE,
    calogeroHam_comm_sympE, sub_self, smul_zero]
theorem calogeroHam_comm_fradkinOp (g : K) (i j : Fin N) :
    ⁅calogeroHam (N := N) K g, fradkinOp K g i j⁆ = 0 := by
  rw [fradkinOp_def, ring_lie_add, calogeroHam_comm_sympE, calogeroHam_comm_sympE, add_zero]

/-- Sharp commutation relation of Dunkl angular momenta, repairing the sign of `L_{jl} S_{ik}`
with `- L_{jl} S_{ik}`. -/
theorem dunklAngMom_comm (g : ℂ) (i j k l : Fin N) :
    ⁅dunklAngMom g i j, dunklAngMom g k l⁆ =
      Complex.I • (dunklAngMom g i l * exchangeMat ℂ g j k +
        dunklAngMom g j k * exchangeMat ℂ g i l -
        dunklAngMom g i k * exchangeMat ℂ g j l -
        dunklAngMom g j l * exchangeMat ℂ g i k) := by
  have hS : ⁅sympE ℂ g l i, exchangeMat ℂ g j k⁆ + ⁅sympE ℂ g k j, exchangeMat ℂ g i l⁆ -
      ⁅sympE ℂ g k i, exchangeMat ℂ g j l⁆ - ⁅sympE ℂ g l j, exchangeMat ℂ g i k⁆ = 0 := by
    have hE (a b c d : Fin N) : ⁅sympE ℂ g c d, exchangeMat ℂ g a b⁆ =
        -(⁅exchangeMat ℂ g a b, createOp ℂ g c⁆ * annihilOp ℂ g d +
          createOp ℂ g c * ⁅exchangeMat ℂ g a b, annihilOp ℂ g d⁆) := by
      rw [← ring_lie_skew, sympE_def, ring_lie_mul]
    have hcr := exchangeMat_comm_equivariant_swap (N := N) g
      (fun u v w : Fin N ↦ swapOp_mul_createOp u v g w)
    have han := exchangeMat_comm_equivariant_swap (N := N) g
      (fun u v w : Fin N ↦ swapOp_mul_annihilOp u v g w)
    have hc1 := hcr j k l; have hc3 := hcr i l k
    rw [exchangeMat_symm g k l] at hc1; rw [exchangeMat_symm g l k] at hc3
    simp_rw [hE]; rw [hc1, hcr j l k, hc3, hcr i k l, han j k i, han i l j]; abel
  rw [dunklAngMom_def, dunklAngMom_def, ring_smul_lie, ring_lie_smul, smul_smul, Complex.I_mul_I,
    ring_sub_lie, ring_lie_sub, ring_lie_sub, sympE_comm_sympE, sympE_comm_sympE,
    sympE_comm_sympE, sympE_comm_sympE, exchangeMat_symm g k l]
  simp only [dunklAngMom_def, smul_mul_assoc, ← smul_add, ← smul_sub, smul_smul, Complex.I_mul_I,
    Ring.lie_def, sub_mul] at hS ⊢
  exact congrArg ((-1 : ℂ) • ·) (eq_of_sub_sub_eq_zero hS (by abel))

/-- Standard-axiom disproof showing the literal `+ L_{jl} S_{ik}` angular momentum commutator
fails for `N = 3`, `i = 0, j = 1, k = 0, l = 2`, for every real coupling `g`. -/
theorem erratum_L551_dunklAngMom_comm_disproof (g : ℝ) :
    let i : Fin 3 := 0; let j : Fin 3 := 1; let k : Fin 3 := 0; let l : Fin 3 := 2
    ⁅dunklAngMom (N := 3) (g : ℂ) i j, dunklAngMom (N := 3) (g : ℂ) k l⁆ ≠
      Complex.I • (dunklAngMom (g : ℂ) i l * exchangeMat ℂ (g : ℂ) j k +
        dunklAngMom (g : ℂ) j k * exchangeMat ℂ (g : ℂ) i l -
        dunklAngMom (g : ℂ) i k * exchangeMat ℂ (g : ℂ) j l +
        dunklAngMom (g : ℂ) j l * exchangeMat ℂ (g : ℂ) i k) := by
  intro i j k l heq; rw [dunklAngMom_comm] at heq
  have hc := (smul_right_injective _ Complex.I_ne_zero heq).symm
  dsimp only [i, j, k, l] at hc; rw [sub_eq_add_neg (_ - _)] at hc
  have hLS : (2 : ℂ) • (dunklAngMom (N := 3) (g : ℂ) 1 2 * exchangeMat ℂ (g : ℂ) 0 0) = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp (add_left_cancel hc)]
  replace hLS := (smul_eq_zero.mp hLS).resolve_left (two_ne_zero_K ℂ)
  rw [dunklAngMom_eq_coord_dunkl, smul_mul_assoc] at hLS
  replace hLS := (smul_eq_zero.mp hLS).resolve_left Complex.I_ne_zero
  let x0 : configOpens 3 := ⟨![1, 0, 2], mem_configSpace_iff.mpr fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
  have hx10 : dunklOp ℂ (g : ℂ) 1 (exchangeMat (N := 3) ℂ (g : ℂ) 0 0 (coordFun ℂ 1)) x0 = 0 := by
    have hv := congrArg (fun φ : SmoothConfigFun 3 ℂ ↦ φ x0)
      (congrFun (congrArg DFunLike.coe hLS) (coordFun ℂ 1))
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, coordMulOp_apply,
      sub_apply, mul_apply, zero_apply,
      LinearMap.zero_apply, coordFun_apply, show x0.1 1 = 0 from rfl,
      show x0.1 2 = 2 from rfl, map_zero, map_ofNat, zero_mul, zero_sub, neg_eq_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_left (two_ne_zero_K ℂ)
  have hS00 : exchangeMat (N := 3) ℂ (g : ℂ) 0 0 (coordFun ℂ 1) =
      (1 + (g : ℂ)) • coordFun ℂ 1 + (g : ℂ) • coordFun ℂ 0 := by
    rw [exchangeMat_self, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
      LinearMap.sum_apply, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), swapOp_coordFun, swapOp_coordFun,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      add_smul, one_smul, smul_add]; abel
  have hD (c : Fin 3) : dunklOp ℂ (g : ℂ) 1 (coordFun ℂ c) x0 =
      (if (1 : Fin 3) = c then (1 : ℂ) else 0) + (g : ℂ) *
        (coordFun ℂ (Equiv.swap (1 : Fin 3) 0 c) x0 +
          coordFun ℂ (Equiv.swap (1 : Fin 3) 2 c) x0 / 2) := by
    rw [dunklOp_apply, sub_apply, smul_apply,
      sum_apply, partialDerivOp_coordFun,
      show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), mul_apply,
      mul_apply, swapOp_coordFun, swapOp_coordFun,
      invDiffFun_apply_of_ne ℂ (by decide : (1 : Fin 3) ≠ 0),
      invDiffFun_apply_of_ne ℂ (by decide : (1 : Fin 3) ≠ 2)]
    simp only [apply_ite (fun φ : SmoothConfigFun 3 ℂ ↦ φ x0), one_apply,
      zero_apply, show x0.1 0 = 1 from rfl, show x0.1 1 = 0 from rfl,
      show x0.1 2 = 2 from rfl]; norm_num; ring
  rw [hS00, map_add, map_smul, map_smul, add_apply, smul_apply,
    smul_apply, hD 0, hD 1] at hx10
  simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, Equiv.swap_apply_right,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2), coordFun_apply, show x0.1 0 = 1 from rfl,
    show x0.1 1 = 0 from rfl, show x0.1 2 = 2 from rfl, map_zero, map_one, map_ofNat] at hx10
  have hreal : (1 + g) * (1 + g * (1 + 2 / 2)) + g * (0 + g * (0 + 1 / 2)) = 0 :=
    Complex.ofReal_injective (by push_cast; exact hx10)
  linarith [sq_nonneg (5 * g + 3), hreal]

/-- Squared Dunkl angular momentum `L^2 = \sum_{i < j} L_{ij}^2`. -/
def dunklAngMomSq (g : ℂ) : ConfigOp N ℂ :=
  ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
    dunklAngMom g p.1 p.2 ^ 2
/-- Angular Calogero Hamiltonian `H_\Omega = L^2 + S(S - N + 2)`. -/
def angularCalogeroHam (g : ℂ) : ConfigOp N ℂ :=
  dunklAngMomSq g + exchangeSum ℂ g * (exchangeSum ℂ g - ((N : ℂ) - 2) • 1)

theorem dunklAngMomSq_def (g : ℂ) : dunklAngMomSq (N := N) g =
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
      dunklAngMom g p.1 p.2 ^ 2 := by rfl
theorem dunklAngMomSq_apply (g : ℂ) (f : SmoothConfigFun N ℂ) : dunklAngMomSq (N := N) g f =
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
      (dunklAngMom g p.1 p.2 ^ 2) f := by rw [dunklAngMomSq_def, LinearMap.sum_apply]
theorem angularCalogeroHam_def (g : ℂ) : angularCalogeroHam (N := N) g =
    dunklAngMomSq g + exchangeSum ℂ g * (exchangeSum ℂ g - ((N : ℂ) - 2) • 1) := by rfl
theorem angularCalogeroHam_apply (g : ℂ) (f : SmoothConfigFun N ℂ) :
    angularCalogeroHam (N := N) g f = dunklAngMomSq g f +
      ((exchangeSum (N := N) ℂ g * (exchangeSum ℂ g - ((N : ℂ) - 2) • 1) : ConfigOp N ℂ) f) := by
  rw [angularCalogeroHam_def, LinearMap.add_apply]

private lemma sum_coordMulOp_mul_dunklOp (g : K) :
    ∑ i : Fin N, coordMulOp K i * dunklOp K g i = radialDerivOp K + exchangeSum K g := by
  have heq : ∑ i : Fin N, coordMulOp K i *
      (∑ j ∈ Finset.univ.erase i, invDiffMulOp K i j * swapOp K i j) =
      ∑ p ∈ orderedPairs N, swapOp K p.1 p.2 := by
    simp_rw [Finset.mul_sum]
    rw [sum_erase_eq_sum_pairs (fun i j ↦ coordMulOp K i * (invDiffMulOp K i j * swapOp K i j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [swapOp_comm K p.2 p.1, invDiffMulOp_swap K p.1 p.2, neg_mul, mul_neg, ← sub_eq_add_neg,
      ← mul_assoc, ← mul_assoc, ← sub_mul, coordMulOp_eq_mulOp, coordMulOp_eq_mulOp,
      invDiffMulOp_eq_mulOp, ← mulOp_mul, ← mulOp_mul, ← mulOp_sub, ← sub_mul,
      coord_sub_mul_invDiffFun K hlt.ne, mulOp_one, one_mul]
  simp_rw [dunklOp_def, mul_sub, mul_smul_comm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [← radialDerivOp_def, heq, exchangeSum_eq, orderedPairs, sub_eq_add_neg, neg_smul]

private lemma exchangeSum_comm_radialDerivOp (g : K) :
    ⁅exchangeSum (N := N) K g, radialDerivOp (N := N) K⁆ = 0 := by
  rw [exchangeSum_eq, ring_smul_lie, sum_lie]
  simp_rw [Ring.lie_def, swapOp_radialDerivOp, sub_self]; simp

private lemma radialDerivOp_comm_coordMulOp (i : Fin N) :
    ⁅radialDerivOp (N := N) K, coordMulOp K i⁆ = coordMulOp K i := by
  ext f x
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, radialDerivOp_apply,
    coordMulOp_apply, sub_apply, mul_apply, partialDerivOp_mul,
    partialDerivOp_coordFun, mul_add, Finset.sum_add_distrib, add_apply,
    sum_apply, mul_ite, mul_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sub_eq_iff_eq_add, Finset.mul_sum]; congr 2; ext j; ring

private lemma radialDerivOp_comm_dunklOp (g : K) (i : Fin N) :
    ⁅radialDerivOp (N := N) K, dunklOp K g i⁆ = -dunklOp K g i := by
  rw [show radialDerivOp (N := N) K = ∑ k : Fin N, coordMulOp K k * dunklOp K g k -
      exchangeSum K g by rw [sum_coordMulOp_mul_dunklOp]; abel, ring_sub_lie, sum_lie,
    Finset.sum_congr rfl fun k _ ↦ by rw [ring_mul_lie, dunklOp_comm k i, mul_zero, zero_add,
      ← ring_lie_skew, dunklOp_comm_coordMulOp, neg_mul],
    Finset.sum_neg_distrib, sum_exchangeMat_mul_equivariant g (dunklOp K g)
      (fun a b c : Fin N ↦ swapOp_mul_dunklOp a b g c) i, neg_sub]
  abel
private lemma dunklAngMom_comm_rSqFun (g : ℂ) (i j : Fin N) :
    ⁅dunklAngMom g i j, mulOp (rSqFun (N := N) ℂ)⁆ = 0 := by
  have hc1 (a : Fin N) : ⁅coordMulOp ℂ a, ∑ k : Fin N, coordMulOp ℂ k ^ 2⁆ = 0 :=
    (lie_sum _ _ _).trans <| Finset.sum_eq_zero fun k _ ↦ by
      rw [pow_two, ring_lie_mul, Ring.lie_def, coordMulOp_comm, sub_self, mul_zero, zero_mul,
        add_zero]
  have hl (a b : Fin N) : ⁅coordMulOp ℂ a * dunklOp ℂ g b, mulOp (rSqFun (N := N) ℂ)⁆ =
      (2 : ℂ) • (coordMulOp ℂ a * coordMulOp ℂ b) := by
    rw [mulOp_rSqFun, ring_mul_lie, hc1 a, zero_mul, add_zero, lie_sum,
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_two, ring_lie_mul, dunklOp_comm_coordMulOp],
      sum_exchangeMat_antiComm_equivariant g (coordMulOp ℂ)
        (fun u v w : Fin N ↦ swapOp_mul_coordMulOp u v w) b, mul_smul_comm]
  rw [dunklAngMom_eq_coord_dunkl, ring_smul_lie, ring_sub_lie, hl i j, hl j i,
    coordMulOp_comm ℂ j i, sub_self, smul_zero]
private lemma dunklAngMom_comm_sum_dunklOp_sq (g : ℂ) (i j : Fin N) :
    ⁅dunklAngMom g i j, ∑ k : Fin N, dunklOp ℂ g k ^ 2⁆ = 0 := by
  have hd1 (b : Fin N) : ⁅dunklOp ℂ g b, ∑ k : Fin N, dunklOp ℂ g k ^ 2⁆ = 0 :=
    (lie_sum _ _ _).trans <| Finset.sum_eq_zero fun k _ ↦ by
      rw [pow_two, ring_lie_mul, dunklOp_comm b k, mul_zero, zero_mul, add_zero]
  have hl (a b : Fin N) : ⁅coordMulOp ℂ a * dunklOp ℂ g b, ∑ k : Fin N, dunklOp ℂ g k ^ 2⁆ =
      (-2 : ℂ) • (dunklOp ℂ g a * dunklOp ℂ g b) := by
    rw [ring_mul_lie, hd1 b, mul_zero, zero_add, lie_sum, Finset.sum_congr rfl fun k _ ↦ by
        rw [pow_two, ring_lie_mul, ← ring_lie_skew (coordMulOp ℂ a), dunklOp_comm_coordMulOp,
          exchangeMat_symm g a k, neg_mul, mul_neg, ← neg_add],
      Finset.sum_neg_distrib, sum_exchangeMat_antiComm_equivariant g (dunklOp ℂ g)
        (fun u v w : Fin N ↦ swapOp_mul_dunklOp u v g w) a, neg_mul, smul_mul_assoc, ← neg_smul]
  rw [dunklAngMom_eq_coord_dunkl, ring_smul_lie, ring_sub_lie, hl i j, hl j i,
    dunklOp_mul_comm j i, sub_self, smul_zero]

private lemma dunklAngMom_comm_radialDerivOp (g : ℂ) (i j : Fin N) :
    ⁅dunklAngMom g i j, radialDerivOp (N := N) ℂ⁆ = 0 := by
  have hl (a b : Fin N) : ⁅coordMulOp ℂ a * dunklOp ℂ g b, radialDerivOp (N := N) ℂ⁆ = 0 := by
    rw [ring_mul_lie, ← ring_lie_skew, radialDerivOp_comm_dunklOp, ← ring_lie_skew,
      radialDerivOp_comm_coordMulOp]; noncomm_ring
  rw [dunklAngMom_eq_coord_dunkl, ring_smul_lie, ring_sub_lie, hl i j, hl j i, sub_self,
    smul_zero]

/-- Radial representation `H_\Omega = -r^2 \nabla^2 + r\partial_r (r\partial_r + N - 2)`. -/
theorem angularCalogeroHam_eq_radial (g : ℂ) : angularCalogeroHam (N := N) g =
    -mulOp (rSqFun ℂ) * (∑ i : Fin N, dunklOp ℂ g i ^ 2) +
      radialDerivOp ℂ * (radialDerivOp ℂ + ((N : ℂ) - 2) • 1) := by
  let x := coordMulOp ℂ (N := N); let d := dunklOp ℂ (N := N) g
  let S := exchangeSum (N := N) ℂ g; let D := radialDerivOp (N := N) ℂ
  have hdd (a b : Fin N) : d a * d b = d b * d a := dunklOp_mul_comm a b
  have h2L : (2 : ℂ) • dunklAngMomSq (N := N) g =
      ∑ i : Fin N, ∑ j : Fin N, (x i * d j - x j * d i) * (x j * d i - x i * d j) := by
    rw [dunklAngMomSq_def, ← orderedPairs, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      Nat.cast_smul_eq_nsmul, ← sum_erase_eq_two_nsmul_orderedPairs
        (fun i j ↦ dunklAngMom g i j ^ 2) fun i j ↦ by rw [dunklAngMom_skew, neg_sq],
      Finset.sum_congr rfl fun i _ ↦ sum_erase_eq_ite Finset.univ i (Finset.mem_univ i) _]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji; · simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, dunklAngMom_eq_coord_dunkl, pow_two,
      smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
    change -((x i * d j - x j * d i) * (x i * d j - x j * d i)) = _; noncomm_ring
  have hL : dunklAngMomSq (N := N) g =
      ∑ i : Fin N, ∑ j : Fin N, (x i * d j * x j * d i - x i * d j * x i * d j) := by
    refine smul_right_injective _ (two_ne_zero_K ℂ) ?_; dsimp only; rw [h2L, two_smul]
    simp_rw [show ∀ i j : Fin N, (x i * d j - x j * d i) * (x j * d i - x i * d j) =
        (x i * d j * x j * d i - x i * d j * x i * d j) +
          (x j * d i * x i * d j - x j * d i * x j * d i) from fun _ _ ↦ by noncomm_ring,
      Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
  have hdx (a b : Fin N) : d a * x b = x b * d a + exchangeMat ℂ g a b := by
    have h := dunklOp_comm_coordMulOp (K := ℂ) (g := g) a b
    rw [Ring.lie_def] at h; exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
  have h1 : ∑ i : Fin N, ∑ j : Fin N, x i * d j * x j * d i =
      ∑ i : Fin N, ∑ j : Fin N, x i * x j * d i * d j +
        ∑ i : Fin N, x i * ((N : ℂ) • 1 - (2 : ℂ) • S) * d i := by
    simp_rw [show ∀ i j : Fin N, x i * d j * x j * d i =
        x i * x j * d i * d j + x i * exchangeMat ℂ g j j * d i from fun i j ↦ by
      rw [mul_assoc (x i) (d j), hdx j j, mul_add, add_mul, ← mul_assoc (x i) (x j) (d j),
        mul_assoc (x i * x j) (d j) (d i), hdd j i]; simp only [mul_assoc],
      Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_exchangeMat_self]
  have h2 : ∑ i : Fin N, ∑ j : Fin N, x i * d j * x i * d j =
      mulOp (rSqFun ℂ) * (∑ j : Fin N, d j ^ 2) +
        ∑ i : Fin N, ∑ j : Fin N, x i * exchangeMat ℂ g i j * d j := by
    simp_rw [show ∀ i j : Fin N, x i * d j * x i * d j =
        x i ^ 2 * d j ^ 2 + x i * exchangeMat ℂ g i j * d j from fun i j ↦ by
      rw [mul_assoc (x i) (d j), hdx j i, exchangeMat_symm g j i, mul_add, add_mul,
        pow_two, pow_two]; simp only [mul_assoc],
      Finset.sum_add_distrib]
    congr 1; rw [mulOp_rSqFun, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hDS_sum : ∑ i : Fin N, x i * d i = D + S := sum_coordMulOp_mul_dunklOp g
  have hDS2 : (D + S) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, x i * x j * d i * d j +
      ∑ i : Fin N, ∑ j : Fin N, x i * exchangeMat ℂ g i j * d j := by
    rw [pow_two, ← hDS_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, show ∀ i j : Fin N, (x i * d i) * (x j * d j) = x i * x j * d i *
        d j + x i * exchangeMat ℂ g i j * d j from fun i j ↦ by
      rw [mul_assoc (x i) (d i), ← mul_assoc (d i) (x j), hdx i j, add_mul, mul_add]
      simp only [mul_assoc], Finset.sum_add_distrib]
  have hcancel : ∑ i : Fin N, x i * ((N : ℂ) • 1 - (2 : ℂ) • S) * d i -
      (2 : ℂ) • ∑ i : Fin N, ∑ j : Fin N, x i * exchangeMat ℂ g i j * d j =
      ((N : ℂ) - 2) • (D + S) - (2 : ℂ) • ((D + S) * S) := by
    have hrow (i : Fin N) : ∑ j : Fin N, x i * exchangeMat ℂ g i j * d j =
        x i * (d i + d i * S - S * d i) := by
      simp_rw [mul_assoc]; rw [← Finset.mul_sum, sum_exchangeMat_mul_equivariant g d
        (fun a b c : Fin N ↦ swapOp_mul_dunklOp a b g c) i, Ring.lie_def]; congr 1; abel
    simp_rw [hrow, Finset.smul_sum, ← Finset.sum_sub_distrib, show ∀ i : Fin N,
        x i * ((N : ℂ) • 1 - (2 : ℂ) • S) * d i - (2 : ℂ) • (x i * (d i + d i * S - S * d i)) =
        ((N : ℂ) - 2) • (x i * d i) - (2 : ℂ) • ((x i * d i) * S) from fun i ↦ by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_add, add_mul,
        sub_smul, mul_assoc, two_smul ℂ]; abel,
      Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul, hDS_sum]
  have hSD : S * D = D * S := sub_eq_zero.mp (exchangeSum_comm_radialDerivOp (N := N) g)
  rw [angularCalogeroHam_def, hL]; simp_rw [Finset.sum_sub_distrib]
  rw [h1, h2, eq_sub_of_add_eq hDS2.symm, neg_mul]
  trans -(mulOp (rSqFun ℂ) * ∑ j : Fin N, d j ^ 2) + (D + S) ^ 2 +
      (((N : ℂ) - 2) • (D + S) - (2 : ℂ) • ((D + S) * S)) + S * (S - ((N : ℂ) - 2) • 1)
  · rw [← hcancel]; simp_rw [two_smul ℂ]; dsimp only [S]; abel
  · rw [pow_two (D + S)]
    simp only [mul_add, add_mul, hSD, mul_sub, mul_smul_comm, mul_one, smul_add, two_smul ℂ]
    dsimp only [d, D, S]; abel

theorem angularCalogeroHam_comm_dunklAngMom (g : ℂ) (i j : Fin N) :
    ⁅angularCalogeroHam (N := N) g, dunklAngMom g i j⁆ = 0 := by
  rw [angularCalogeroHam_eq_radial, ring_add_lie, neg_mul, ring_neg_lie, ring_mul_lie,
    ← ring_lie_skew (mulOp (rSqFun ℂ)), dunklAngMom_comm_rSqFun,
    ← ring_lie_skew (∑ k : Fin N, dunklOp ℂ g k ^ 2), dunklAngMom_comm_sum_dunklOp_sq,
    ring_mul_lie, ring_add_lie, ring_smul_lie, ← ring_lie_skew (radialDerivOp ℂ),
    dunklAngMom_comm_radialDerivOp, ring_lie_one]
  simp only [neg_zero, mul_zero, zero_mul, smul_zero, add_zero]

end UnitarySubalgebraAndAngularMomentum

section SpectrumGeneratingCommutators

variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

theorem sympF_comm_createOp (g : K) (i j k : Fin N) : ⁅sympF K g i j, createOp K g k⁆ =
    exchangeMat K g i k * annihilOp K g j + annihilOp K g i * exchangeMat K g j k := by
  rw [sympF_def, ring_mul_lie, annihilOp_comm_createOp, annihilOp_comm_createOp, add_comm]

theorem sympFPlus_comm_annihilOp (g : K) (i j k : Fin N) :
    ⁅sympFPlus K g i j, annihilOp K g k⁆ =
      -exchangeMat K g i k * createOp K g j - createOp K g i * exchangeMat K g j k := by
  rw [sympFPlus_def, ring_mul_lie, ← ring_lie_skew, annihilOp_comm_createOp, ← ring_lie_skew,
    annihilOp_comm_createOp, exchangeMat_symm g k i, exchangeMat_symm g k j,
    mul_neg, neg_mul, sub_eq_add_neg, add_comm]

/-- General commutator `[F_{ij}, F_{kl}^+]` of symplectic lowering and raising operators. -/
theorem sympF_comm_sympFPlus (g : K) (i j k l : Fin N) :
    ⁅sympF K g i j, sympFPlus K g k l⁆ =
      exchangeMat K g i k * (sympE K g l j + exchangeMat K g l j) +
        sympE K g k i * exchangeMat K g l j +
        annihilOp K g i * exchangeMat K g j k * createOp K g l +
        createOp K g k * exchangeMat K g i l * annihilOp K g j := by
  rw [sympFPlus_def, ring_lie_mul, sympF_comm_createOp, sympF_comm_createOp, add_mul, mul_add]
  simp only [mul_assoc]
  rw [annihilOp_mul_createOp, ← mul_assoc (createOp K g k) (annihilOp K g i), ← sympE_def,
    exchangeMat_symm g j l]; abel

/-- General commutator `[F_{ij}, E_{kl}]` of symplectic lowering and `u(N)` generators. -/
theorem sympF_comm_sympE (g : K) (i j k l : Fin N) :
    ⁅sympF K g i j, sympE K g k l⁆ = exchangeMat K g i k * sympF K g j l +
      annihilOp K g i * exchangeMat K g j k * annihilOp K g l := by
  rw [sympE_def, ring_lie_mul, sympF_comm_createOp, sympF_def, ring_mul_lie,
    annihilOp_comm_annihilOp, annihilOp_comm_annihilOp, mul_zero, zero_mul, add_zero, mul_zero,
    add_zero, add_mul, sympF_def, mul_assoc]

/-- Adjoint general commutator `[F_{ij}^+, E_{kl}]`. -/
theorem sympFPlus_comm_sympE (g : K) (i j k l : Fin N) : ⁅sympFPlus K g i j, sympE K g k l⁆ =
    -sympFPlus K g i k * exchangeMat K g j l -
      createOp K g k * exchangeMat K g i l * createOp K g j := by
  rw [sympE_def, ring_lie_mul, sympFPlus_comm_annihilOp, sympFPlus_def, ring_mul_lie,
    createOp_comm_createOp, createOp_comm_createOp, mul_zero, zero_mul, add_zero, zero_mul,
    zero_add, mul_sub, ← mul_assoc (createOp K g k) (createOp K g i), ← sympFPlus_def,
    sympFPlus_symm g k i]
  simp only [mul_assoc, neg_mul, mul_neg]; abel

/-- Distinct-index commutator `[F_{ij}, F_{kl}^+]` with exact double-contraction terms
`S_{ik} S_{jl} + S_{il} S_{jk}`. -/
theorem sympF_comm_sympFPlus_of_pairwise_ne (g : K) {i j k l : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ⁅sympF K g i j, sympFPlus K g k l⁆ =
      sympE K g k i * exchangeMat K g j l + sympE K g k j * exchangeMat K g l i +
        sympE K g l i * exchangeMat K g k j + sympE K g l j * exchangeMat K g i k +
        exchangeMat K g i k * exchangeMat K g j l +
        exchangeMat K g i l * exchangeMat K g j k := by
  have hcr := fun a b c : Fin N ↦ swapOp_mul_createOp a b g c
  have han := fun a b c : Fin N ↦ swapOp_mul_annihilOp a b g c
  rw [sympF_comm_sympFPlus,
    show exchangeMat K g i k * (sympE K g l j + exchangeMat K g l j) =
        sympE K g l j * exchangeMat K g i k + exchangeMat K g i k * exchangeMat K g j l by
      rw [mul_add, sympE_def, ← mul_assoc, exchangeMat_mul_of_ne g hcr hik hil.symm hkl.symm,
        mul_assoc, exchangeMat_mul_of_ne g han hik hij.symm hjk, ← mul_assoc, ← sympE_def,
        exchangeMat_symm g l j],
    show annihilOp K g i * exchangeMat K g j k * createOp K g l =
        sympE K g l i * exchangeMat K g k j + exchangeMat K g i l * exchangeMat K g j k by
      rw [mul_assoc, exchangeMat_mul_of_ne g hcr hjk hjl.symm hkl.symm, ← mul_assoc,
        annihilOp_mul_createOp, add_mul, exchangeMat_symm g l i, exchangeMat_symm g j k,
        exchangeMat_symm g i l],
    show createOp K g k * exchangeMat K g i l * annihilOp K g j =
        sympE K g k j * exchangeMat K g l i by
      rw [mul_assoc, exchangeMat_mul_of_ne g han hil hij.symm hjl, ← mul_assoc, ← sympE_def,
        exchangeMat_symm g i l],
    exchangeMat_symm g k i, exchangeMat_symm g j l, exchangeMat_symm g l j]; abel

variable (K) in
/-- Standard-axiom disproof showing the distinct-index `[F_{ij}, F_{kl}^+]` formula without
`S_{ik} S_{jl} + S_{il} S_{jk}` fails for `N = 4` and any nonzero coupling `g`. -/
theorem erratum_L626_sympF_comm_sympFPlus_distinct_disproof {g : K} (hg : g ≠ 0) :
    let i : Fin 4 := 0; let j : Fin 4 := 1; let k : Fin 4 := 2; let l : Fin 4 := 3
    ⁅sympF K g i j, sympFPlus K g k l⁆ ≠
      sympE K g k i * exchangeMat K g j l + sympE K g k j * exchangeMat K g l i +
        sympE K g l i * exchangeMat K g k j + sympE K g l j * exchangeMat K g i k := by
  intro i j k l heq
  rw [sympF_comm_sympFPlus_of_pairwise_ne g (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)] at heq; dsimp only [i, j, k, l] at heq
  rw [add_assoc _ (exchangeMat K g (0 : Fin 4) 2 * exchangeMat K g 1 3), ← sub_eq_zero,
    add_sub_cancel_left] at heq
  have hswap : (g * g) •
      (swapOp K (0 : Fin 4) 2 * swapOp K 1 3 + swapOp K 0 3 * swapOp K 1 2) = 0 := by
    simpa [exchangeMat_of_ne g (by decide : (0 : Fin 4) ≠ 2),
      exchangeMat_of_ne g (by decide : (1 : Fin 4) ≠ 3),
      exchangeMat_of_ne g (by decide : (0 : Fin 4) ≠ 3),
      exchangeMat_of_ne g (by decide : (1 : Fin 4) ≠ 2),
      smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, mul_neg, neg_neg, smul_add] using heq
  let x0 : configOpens 4 := ⟨fun m ↦ (m : ℝ), mem_configSpace_iff.mpr fun _ _ h ↦
    Fin.ext (Nat.cast_injective h)⟩
  exact two_ne_zero_K K <| by
    simpa only [LinearMap.add_apply, add_apply, mul_apply_eq_comp, swapOp_apply,
      one_apply, LinearMap.zero_apply, zero_apply,
      one_add_one_eq_two] using congrArg (fun φ : SmoothConfigFun 4 K ↦ φ x0) (congrFun
        (congrArg DFunLike.coe ((smul_eq_zero.mp hswap).resolve_left (mul_ne_zero hg hg)))
        (1 : SmoothConfigFun 4 K))

/-- Distinct-index commutator `[F_{ij}, E_{kl}] = F_{jl} S_{ik} + F_{il} S_{jk}`, repairing
the `F_{kl} S_{jk}` index. -/
theorem sympF_comm_sympE_of_pairwise_ne (g : K) {i j k l : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ⁅sympF K g i j, sympE K g k l⁆ =
      sympF K g j l * exchangeMat K g i k + sympF K g i l * exchangeMat K g j k := by
  have han := fun a b c : Fin N ↦ swapOp_mul_annihilOp a b g c
  rw [sympF_comm_sympE, sympF_def, ← mul_assoc, exchangeMat_mul_of_ne g han hik hij.symm hjk,
    mul_assoc, exchangeMat_mul_of_ne g han hik hil.symm hkl.symm, ← mul_assoc, ← sympF_def,
    mul_assoc (annihilOp K g i), exchangeMat_mul_of_ne g han hjk hjl.symm hkl.symm,
    ← mul_assoc, ← sympF_def]

/-- Distinct-index conjugate commutator
`[F_{ij}^+, E_{kl}] = -(F_{ik}^+ S_{jl} + F_{jk}^+ S_{il})`. -/
theorem sympFPlus_comm_sympE_of_ne (g : K) {i j k l : Fin N}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ⁅sympFPlus K g i j, sympE K g k l⁆ =
      -(sympFPlus K g i k * exchangeMat K g j l +
        sympFPlus K g j k * exchangeMat K g i l) := by
  have hcr := fun a b c : Fin N ↦ swapOp_mul_createOp a b g c
  rw [sympFPlus_comm_sympE, mul_assoc (createOp K g k),
    exchangeMat_mul_of_ne g hcr hil hij.symm hjl, ← mul_assoc, ← sympFPlus_def,
    sympFPlus_symm g k j, neg_mul]
  abel

variable (K) in
/-- Standard-axiom disproof showing the literal `F_{kl} S_{jk}` index in the distinct-index
`[F_{ij}, E_{kl}]` commutator fails for `N = 4` and any nonzero coupling `g`. -/
theorem erratum_L628_sympF_comm_sympE_distinct_disproof {g : K} (hg : g ≠ 0) :
    let i : Fin 4 := 0; let j : Fin 4 := 1; let k : Fin 4 := 2; let l : Fin 4 := 3
    ⁅sympF K g i j, sympE K g k l⁆ ≠
      sympF K g j l * exchangeMat K g i k + sympF K g k l * exchangeMat K g j k := by
  intro i j k l heq
  rw [sympF_comm_sympE_of_pairwise_ne g (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)] at heq; dsimp only [i, j, k, l] at heq
  have h1 : (sympF K g (0 : Fin 4) 3 - sympF K g 2 3) * exchangeMat K g 1 2 = 0 := by
    rw [sub_mul, sub_eq_zero]; exact add_left_cancel heq
  rw [exchangeMat_of_ne g (by decide : (1 : Fin 4) ≠ 2), mul_smul_comm] at h1
  have h2 := congrArg (· * swapOp K 1 2) ((smul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hg))
  rw [mul_assoc, swapOp_sq, mul_one, zero_mul, sympF_def, sympF_def, ← sub_mul] at h2
  have hne : algebraMap ℝ K (Real.sqrt 2)⁻¹ ≠ 0 :=
    (map_ne_zero (algebraMap ℝ K)).mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hax (a b : Fin 4) : ⁅annihilOp K g a, coordMulOp K b⁆ =
      algebraMap ℝ K (Real.sqrt 2)⁻¹ • exchangeMat K g a b := by
    rw [annihilOp_def, ring_smul_lie, ring_add_lie, Ring.lie_def (coordMulOp K a),
      coordMulOp_comm, sub_self, zero_add, dunklOp_comm_coordMulOp]
  have hs := congrArg (⁅·, ∑ m : Fin 4, coordMulOp K m⁆) h2
  rw [ring_mul_lie, ring_sub_lie, lie_sum, lie_sum, lie_sum] at hs
  simp_rw [hax, ← Finset.smul_sum, sum_exchangeMat_row] at hs
  rw [sub_self, zero_mul, add_zero, mul_smul_comm, mul_one, Ring.lie_def, zero_mul, mul_zero,
    sub_self] at hs
  have hc := congrArg (⁅·, coordMulOp (N := 4) K 3⁆) ((smul_eq_zero.mp hs).resolve_left hne)
  rw [ring_sub_lie, hax 0 3, hax 2 3, exchangeMat_of_ne g (by decide : (0 : Fin 4) ≠ 3),
    exchangeMat_of_ne g (by decide : (2 : Fin 4) ≠ 3), ← smul_sub, ← smul_sub, smul_smul,
    Ring.lie_def, zero_mul, mul_zero, sub_self] at hc
  have hs0 := (smul_eq_zero.mp hc).resolve_left (mul_ne_zero hne (neg_ne_zero.mpr hg))
  let x0 : configOpens 4 := ⟨fun m ↦ (m : ℝ), mem_configSpace_iff.mpr fun _ _ h ↦
    Fin.ext (Nat.cast_injective h)⟩
  exact natCast_ne_zero_K K (by decide : 3 ≠ 0) <| by
    simpa [swapOp_coordFun, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      show x0.1 0 = 0 by simp [x0], show x0.1 3 = 3 by simp [x0], map_ofNat, map_zero,
      sub_zero] using congrArg (fun φ : SmoothConfigFun 4 K ↦ φ x0)
      (congrFun (congrArg DFunLike.coe hs0) (coordFun K 0))

/-- Commutator `[F_{ij}, L_{kl}]` with Dunkl angular momentum. -/
theorem sympF_comm_dunklAngMom (g : ℂ) (i j k l : Fin N) :
    ⁅sympF ℂ g i j, dunklAngMom g k l⁆ =
      Complex.I • (exchangeMat ℂ g i k * sympF ℂ g j l +
        sympF ℂ g i l * exchangeMat ℂ g j k -
        exchangeMat ℂ g i l * sympF ℂ g j k -
        sympF ℂ g i k * exchangeMat ℂ g j l) := by
  have han := exchangeMat_comm_equivariant_swap (N := N) g
    (fun a b c : Fin N ↦ swapOp_mul_annihilOp a b g c)
  have hc1 := han j k l; rw [exchangeMat_symm g k l] at hc1
  have hc := hc1.trans (han j l k).symm; rw [Ring.lie_def, Ring.lie_def] at hc
  have hS := congrArg (annihilOp ℂ g i * ·) (sub_swap_eq hc).symm
  rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← sympF_def,
    ← sympF_def] at hS
  rw [dunklAngMom_def, ring_lie_smul, ring_lie_sub, sympF_comm_sympE, sympF_comm_sympE]
  exact congrArg (Complex.I • ·) <| eq_of_sub_sub_eq_zero (sub_eq_zero.mpr hS) (by abel)

/-- Commutator `[F_{ij}^+, L_{kl}]` with Dunkl angular momentum. -/
theorem sympFPlus_comm_dunklAngMom (g : ℂ) (i j k l : Fin N) :
    ⁅sympFPlus ℂ g i j, dunklAngMom g k l⁆ =
      Complex.I • (exchangeMat ℂ g i k * sympFPlus ℂ g j l +
        sympFPlus ℂ g i l * exchangeMat ℂ g j k -
        exchangeMat ℂ g i l * sympFPlus ℂ g j k -
        sympFPlus ℂ g i k * exchangeMat ℂ g j l) := by
  have hcr := exchangeMat_comm_equivariant_swap (N := N) g
    (fun a b c : Fin N ↦ swapOp_mul_createOp a b g c)
  have hc1 := hcr i k l; rw [exchangeMat_symm g k l] at hc1
  have hc := hc1.trans (hcr i l k).symm; rw [Ring.lie_def, Ring.lie_def] at hc
  have hS := congrArg (· * createOp ℂ g j) (sub_swap_eq hc)
  rw [sub_mul, sub_mul, mul_assoc (exchangeMat ℂ g i k), mul_assoc (exchangeMat ℂ g i l),
    ← sympFPlus_def, ← sympFPlus_def, sympFPlus_symm g l j, sympFPlus_symm g k j] at hS
  rw [dunklAngMom_def, ring_lie_smul, ring_lie_sub, sympFPlus_comm_sympE, sympFPlus_comm_sympE]
  exact congrArg (Complex.I • ·) <| eq_of_sub_sub_eq_zero (sub_eq_zero.mpr hS)
    (by rw [neg_mul, neg_mul]; abel)

theorem sympF_self_comm_sympFPlus_self (g : K) {i k : Fin N} (hik : i ≠ k) :
    ⁅sympF K g i i, sympFPlus K g k k⁆ =
      (sympE K g k i + sympE K g i k + sympE K g k k + sympE K g i i +
        exchangeMat K g i i) * exchangeMat K g i k + (g * g) • (1 : ConfigOp N K) := by
  rw [sympF_comm_sympFPlus, mul_add, exchangeMat_symm g i k, exchangeMat_sq_of_ne g hik,
    show exchangeMat K g i k * sympE K g k i = sympE K g i k * exchangeMat K g i k by
      rw [sympE_def, ← mul_assoc, swap_create' g hik, mul_assoc, swap_annihil g hik,
        ← mul_assoc, ← sympE_def],
    show annihilOp K g i * exchangeMat K g i k * createOp K g k =
        (sympE K g i i + exchangeMat K g i i) * exchangeMat K g i k by
      rw [mul_assoc, swap_create' g hik, ← mul_assoc, annihilOp_mul_createOp],
    show createOp K g k * exchangeMat K g i k * annihilOp K g i =
        sympE K g k k * exchangeMat K g i k by
      rw [mul_assoc, swap_annihil g hik, ← mul_assoc, ← sympE_def]]
  simp only [add_mul]; abel

theorem sympF_pair_comm_sympFPlus_pair (g : K) {i k : Fin N} (hik : i ≠ k) :
    ⁅sympF K g i k, sympFPlus K g i k⁆ =
      ((2 : K) • sympE K g i i + exchangeMat K g i i) * exchangeMat K g i k +
        exchangeMat K g i i * (sympE K g k k + exchangeMat K g k k) +
        sympE K g i i * exchangeMat K g k k := by
  rw [sympF_comm_sympFPlus, exchangeMat_symm g i k, exchangeMat_symm g k k,
    show annihilOp K g i * exchangeMat K g i k * createOp K g k =
        (sympE K g i i + exchangeMat K g i i) * exchangeMat K g i k by
      rw [mul_assoc, swap_create' g hik, ← mul_assoc, annihilOp_mul_createOp],
    show createOp K g i * exchangeMat K g i k * annihilOp K g k =
        sympE K g i i * exchangeMat K g i k by
      rw [mul_assoc, swap_annihil' g hik, ← mul_assoc, ← sympE_def]]
  simp only [add_mul, two_smul]; abel

theorem sympF_self_comm_sympE_self_of_ne (g : K) {i k : Fin N} (hik : i ≠ k) :
    ⁅sympF K g i i, sympE K g k k⁆ =
      (sympF K g i k + sympF K g i i) * exchangeMat K g i k := by
  rw [sympF_comm_sympE,
    show exchangeMat K g i k * sympF K g i k = sympF K g k i * exchangeMat K g i k by
      rw [sympF_def, ← mul_assoc, swap_annihil g hik, mul_assoc, swap_annihil' g hik,
        ← mul_assoc, ← sympF_def],
    show annihilOp K g i * exchangeMat K g i k * annihilOp K g k =
        sympF K g i i * exchangeMat K g i k by
      rw [mul_assoc, swap_annihil' g hik, ← mul_assoc, ← sympF_def],
    sympF_symm g k i, add_mul]

theorem sympF_pair_comm_sympE_pair (g : K) {i k : Fin N} (hik : i ≠ k) :
    ⁅sympF K g i k, sympE K g i k⁆ =
      sympF K g i i * exchangeMat K g i k + exchangeMat K g i i * sympF K g k k := by
  rw [sympF_comm_sympE, exchangeMat_symm g i k, mul_assoc, swap_annihil' g hik, ← mul_assoc,
    ← sympF_def, add_comm]

private lemma exchangeMat_self_eq_one_sub_sum (g : K) (i : Fin N) :
    exchangeMat K g i i = 1 - ∑ k ∈ Finset.univ.erase i, exchangeMat K g i k := by
  have hr := sum_exchangeMat_row (N := N) g i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hr; exact eq_sub_of_add_eq hr

theorem sympF_self_comm_sympE_self (g : K) (i : Fin N) : ⁅sympF K g i i, sympE K g i i⁆ =
    (2 : K) • sympF K g i i -
      ∑ k ∈ Finset.univ.erase i, (sympF K g k k + sympF K g i k) * exchangeMat K g i k := by
  have hsum : ∑ k ∈ Finset.univ.erase i, exchangeMat K g i k * sympF K g i i +
      ∑ k ∈ Finset.univ.erase i, annihilOp K g i * exchangeMat K g i k * annihilOp K g i =
      ∑ k ∈ Finset.univ.erase i, (sympF K g k k + sympF K g i k) * exchangeMat K g i k := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    rw [sympF_def, ← mul_assoc, swap_annihil g hik, mul_assoc, swap_annihil g hik,
      ← mul_assoc, ← sympF_def, mul_assoc (annihilOp K g i), swap_annihil g hik, ← mul_assoc,
      ← sympF_def, add_mul]
  rw [sympF_comm_sympE, exchangeMat_self_eq_one_sub_sum, sub_mul, one_mul, mul_sub, sub_mul,
    mul_one, ← sympF_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← hsum, two_smul]; abel

/-- Sharp coincident-index commutator `[F_{ii}, F_{ii}^+]` with the `+ S_{ii}` term restored. -/
theorem sympF_self_comm_sympFPlus_self_diag (g : K) (i : Fin N) :
    ⁅sympF K g i i, sympFPlus K g i i⁆ =
      (4 : K) • sympE K g i i + exchangeMat K g i i -
        ∑ k ∈ Finset.univ.erase i,
          (sympE K g i i + sympE K g k k + sympE K g i k + sympE K g k i) *
            exchangeMat K g i k +
        exchangeMat K g i i ^ 2 - (((N : K) - 1) * g ^ 2) • (1 : ConfigOp N K) := by
  have hSii := exchangeMat_self_eq_one_sub_sum (N := N) g i
  rw [sympF_comm_sympFPlus, mul_add, ← pow_two,
    show exchangeMat K g i i * sympE K g i i =
        sympE K g i i - ∑ k ∈ Finset.univ.erase i, sympE K g k k * exchangeMat K g i k by
      rw [hSii, sub_mul, one_mul, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
        rw [sympE_def, ← mul_assoc, swap_create g hik, mul_assoc, swap_annihil g hik,
          ← mul_assoc, ← sympE_def],
    show sympE K g i i * exchangeMat K g i i =
        sympE K g i i - ∑ k ∈ Finset.univ.erase i, sympE K g i i * exchangeMat K g i k by
      rw [hSii, mul_sub, mul_one, Finset.mul_sum],
    show annihilOp K g i * exchangeMat K g i i * createOp K g i = sympE K g i i +
        exchangeMat K g i i - ∑ k ∈ Finset.univ.erase i, sympE K g k i * exchangeMat K g i k -
          (((N : K) - 1) * g ^ 2) • (1 : ConfigOp N K) by
      rw [hSii, mul_sub, sub_mul, mul_one, annihilOp_mul_createOp, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_congr rfl fun k hk ↦ by
          have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
          rw [mul_assoc, swap_create g hik, ← mul_assoc, annihilOp_mul_createOp, add_mul,
            exchangeMat_symm g i k, exchangeMat_sq_of_ne g hik],
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin, ← Nat.cast_smul_eq_nsmul K, Nat.cast_sub (Fin.pos i), Nat.cast_one,
        smul_smul, pow_two, hSii]; abel,
    show createOp K g i * exchangeMat K g i i * annihilOp K g i =
        sympE K g i i - ∑ k ∈ Finset.univ.erase i, sympE K g i k * exchangeMat K g i k by
      rw [hSii, mul_sub, sub_mul, mul_one, ← sympE_def, Finset.mul_sum, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [mul_assoc, swap_annihil g (Finset.mem_erase.mp hk).1.symm, ← mul_assoc, ← sympE_def]]
  simp only [add_mul, Finset.sum_add_distrib, show (4 : K) • sympE K g i i =
    (2 : K) • sympE K g i i + (2 : K) • sympE K g i i by rw [← add_smul]; norm_num, two_smul]
  abel

variable (K) in
/-- Standard-axiom disproof showing the coincident-index commutator formula omitting `+ S_{ii}`
fails for all `1 ≤ N` and every coupling `g`. -/
theorem erratum_L695_sympFii_disproof (hN : 1 ≤ N) (g : K) :
    let i0 : Fin N := ⟨0, hN⟩
    ⁅sympF K g i0 i0, sympFPlus K g i0 i0⁆ ≠
      (4 : K) • sympE K g i0 i0 -
        ∑ k ∈ Finset.univ.erase i0,
          (sympE K g i0 i0 + sympE K g k k + sympE K g i0 k + sympE K g k i0) *
            exchangeMat K g i0 k +
        exchangeMat K g i0 i0 ^ 2 - (((N : K) - 1) * g ^ 2) • (1 : ConfigOp N K) := by
  intro i0 heq
  rw [sympF_self_comm_sympFPlus_self_diag] at heq
  have hS00 : exchangeMat K g i0 i0 = 0 := by
    calc exchangeMat K g i0 i0
        = ((4 : K) • sympE K g i0 i0 + exchangeMat K g i0 i0 -
            ∑ k ∈ Finset.univ.erase i0,
              (sympE K g i0 i0 + sympE K g k k + sympE K g i0 k + sympE K g k i0) *
                exchangeMat K g i0 k +
            exchangeMat K g i0 i0 ^ 2 - (((N : K) - 1) * g ^ 2) • (1 : ConfigOp N K)) -
          ((4 : K) • sympE K g i0 i0 -
            ∑ k ∈ Finset.univ.erase i0,
              (sympE K g i0 i0 + sympE K g k k + sympE K g i0 k + sympE K g k i0) *
                exchangeMat K g i0 k +
            exchangeMat K g i0 i0 ^ 2 - (((N : K) - 1) * g ^ 2) • (1 : ConfigOp N K)) := by abel
      _ = 0 := by rw [heq, sub_self]
  let x0 : configOpens N := ⟨fun m ↦ (m : ℝ), mem_configSpace_iff.mpr fun _ _ h ↦
    Fin.ext (Nat.cast_injective h)⟩
  have h1 : (1 : K) + ((N : K) - 1) * g = 0 := by
    have hv := congrArg (fun φ : SmoothConfigFun N K ↦ φ x0)
      (congrFun (congrArg DFunLike.coe hS00) (1 : SmoothConfigFun N K))
    have hswap1 : ∀ k : Fin N, swapOp K i0 k (1 : SmoothConfigFun N K) = 1 := fun k ↦ by
      ext y; simp
    simpa [exchangeMat_self, mul_one, hswap1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul K, Nat.cast_sub hN, smul_eq_mul, mul_comm g] using hv
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp at h1
  · have hg0 : g ≠ 0 := fun hg ↦ by simp [hg] at h1
    have hcoord := congrArg (fun φ : SmoothConfigFun N K ↦ φ x0)
      (congrFun (congrArg DFunLike.coe hS00) (coordFun K i0))
    rw [exchangeMat_self, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
      LinearMap.sum_apply, add_apply, smul_apply, sum_apply,
      coordFun_apply, show x0.1 i0 = 0 by simp [x0, i0], map_zero, zero_add] at hcoord
    have hsum_pos : (0 : ℝ) < ∑ k ∈ Finset.univ.erase i0, (k : ℝ) := by
      refine Finset.sum_pos' (fun k _ ↦ Nat.cast_nonneg k) ⟨⟨1, hN2⟩, ?_, by norm_num⟩
      simp [Finset.mem_erase, Fin.ext_iff, i0]
    have hsum_eq : (∑ k ∈ Finset.univ.erase i0, swapOp K i0 k (coordFun K i0) x0) =
        algebraMap ℝ K (∑ k ∈ Finset.univ.erase i0, (k : ℝ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [swapOp_coordFun, Equiv.swap_apply_left, coordFun_apply]
    rw [hsum_eq, smul_eq_mul, LinearMap.zero_apply, zero_apply] at hcoord
    exact mul_ne_zero hg0 (fun hz ↦ hsum_pos.ne' ((RingHom.injective (algebraMap ℝ K))
      (hz.trans (map_zero _).symm))) hcoord

theorem sympF_mul_sympF_symm (g : K) (i j k l : Fin N) :
    sympF K g i j * sympF K g k l = sympF K g i k * sympF K g j l := by
  simp only [sympF_def, mul_assoc]; congr 1; rw [← mul_assoc, annihilOp_mul_comm j k, mul_assoc]
theorem sympF_mul_sympF_comm (g : K) (i j k l : Fin N) :
    sympF K g i j * sympF K g k l = sympF K g k l * sympF K g i j := by
  rw [sympF_mul_sympF_symm, sympF_symm g i k, sympF_symm g j l, ← sympF_mul_sympF_symm g k l i j]
theorem sympF_mul_annihil_symm (g : K) (i j k : Fin N) :
    sympF K g i j * annihilOp K g k = sympF K g i k * annihilOp K g j := by
  simp only [sympF_def, mul_assoc, annihilOp_mul_comm j k]
theorem sympE_mul_sympF_symm (g : K) (i j k l : Fin N) :
    sympE K g i j * sympF K g k l = sympE K g i k * sympF K g j l := by
  simp only [sympE_def, sympF_def, mul_assoc]; congr 1
  rw [← mul_assoc, annihilOp_mul_comm j k, mul_assoc]
theorem sympF_mul_sympE_add_exchangeMat_symm (g : K) (i j k l : Fin N) :
    sympF K g i j * (sympE K g k l + exchangeMat K g k l) =
      sympF K g i l * (sympE K g k j + exchangeMat K g k j) := by
  rw [← annihilOp_mul_createOp, ← annihilOp_mul_createOp, sympF_def, sympF_def]
  simp only [mul_assoc]; congr 1; rw [← mul_assoc, annihilOp_mul_comm j l, mul_assoc]
theorem sympF_mul_sympE_add_exchangeMat_cycle (g : K) (i j k l : Fin N) :
    sympF K g i j * (sympE K g k l + exchangeMat K g k l) =
      sympF K g l j * (sympE K g k i + exchangeMat K g k i) := by
  rw [sympF_symm g i j, sympF_mul_sympE_add_exchangeMat_symm, sympF_symm g j l]

end SpectrumGeneratingCommutators

end Papers.arxiv_2306_17677
