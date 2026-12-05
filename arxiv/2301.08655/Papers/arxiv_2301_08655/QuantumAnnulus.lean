module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Papers.arxiv_2301_08655.AnnulusOperators

import Mathlib.Tactic.Linarith

/-!
# The Quantum Annulus `C⋆`-Algebra and Dense Laurent Subalgebra

Formalizes Section 3.1 of *Implementations of Derivations on the Quantum Annulus*
(`arXiv:2301.08655`):

* The quantum annulus `C⋆`-algebra `A = C⋆(V, a(L) : a ∈ c(ℤ))` (`quantumAnnulusAlg`) as a closed
  `⋆`-subalgebra of `B(ℓ²(ℤ, ℂ))` equipped with its canonical `CStarAlgebra` and spectral
  `StarOrderedRing` instances.
* The dense `⋆`-subalgebra `𝒜` (`laurentAnnulusSubalg`) of finite Laurent polynomials
  `∑ n, V^n a_n(L)` with `a_n ∈ c₀₀⁺⁺(ℤ)`.
* Unique Fourier coefficients `opFourierCoeff`, density of `𝒜` in `A`, and invariance of `c₀₀(ℤ)`
  under `𝒜`.

## Main declarations

* `Papers.«arxiv-2301.08655».quantumAnnulusGenerators`
* `Papers.«arxiv-2301.08655».quantumAnnulusAlg`
* `Papers.«arxiv-2301.08655».isClosed_quantumAnnulusAlg`
* `Papers.«arxiv-2301.08655».diagAnnulus`
* `Papers.«arxiv-2301.08655».shiftPowAnnulus`
* `Papers.«arxiv-2301.08655».opFourierCoeff`
* `Papers.«arxiv-2301.08655».laurentAnnulusSubalg`
* `Papers.«arxiv-2301.08655».laurentAnnulus_fourier_decomp`
* `Papers.«arxiv-2301.08655».dense_laurentAnnulusSubalg`
* `Papers.«arxiv-2301.08655».laurentAnnulus_mem_c00Submodule`

## Source correspondence

* `Implem_Der_Annulus.tex` (Section 3.1, lines 231–239):
  * Quantum annulus `\label{A_def}` and dense `⋆`-subalgebra `𝒜` (lines 231–239):
    `quantumAnnulusAlg`, `laurentAnnulusSubalg`, `dense_laurentAnnulusSubalg`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for Section 3–4 items.
-/

public section

open Complex ContinuousLinearMap Filter Topology
open scoped BigOperators InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2301_08655

section QuantumAnnulusAlgebra

/-- Generators `{V} ∪ {a(L) : a ∈ c(ℤ)}` of the quantum annulus `C⋆`-algebra (line 233). -/
noncomputable def quantumAnnulusGenerators : Set (L2Z →L[ℂ] L2Z) :=
  {shiftV} ∪ {T | ∃ (a : ℤ → ℂ) (ha : IsConvergentSeq a), T = diagOp a ha.bounded}

/-- The quantum annulus `C⋆`-algebra `A = C⋆(V, a(L) : a ∈ c(ℤ))` (`\label{A_def}`,
line 232). -/
noncomputable def quantumAnnulusAlg : StarSubalgebra ℂ (L2Z →L[ℂ] L2Z) :=
  (StarAlgebra.adjoin ℂ quantumAnnulusGenerators).topologicalClosure

/-- `quantumAnnulusAlg` is a closed `⋆`-subalgebra of `B(ℓ²(ℤ, ℂ))`. -/
theorem isClosed_quantumAnnulusAlg :
    _root_.IsClosed (quantumAnnulusAlg : Set (L2Z →L[ℂ] L2Z)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- `quantumAnnulusAlg` is a `C⋆`-algebra. -/
noncomputable instance instCStarAlgebraQuantumAnnulusAlg : CStarAlgebra quantumAnnulusAlg :=
  StarSubalgebra.cstarAlgebra _ (h_closed := isClosed_quantumAnnulusAlg)

/-- Spectral partial order on `quantumAnnulusAlg`. -/
noncomputable instance instPartialOrderQuantumAnnulusAlg : PartialOrder quantumAnnulusAlg :=
  CStarAlgebra.spectralOrder quantumAnnulusAlg

/-- `StarOrderedRing` structure on `quantumAnnulusAlg` for the spectral order. -/
instance instStarOrderedRingQuantumAnnulusAlg : StarOrderedRing quantumAnnulusAlg :=
  CStarAlgebra.spectralOrderedRing quantumAnnulusAlg

/-- `shiftV` belongs to `quantumAnnulusAlg`. -/
theorem shiftV_mem_quantumAnnulus : shiftV ∈ quantumAnnulusAlg :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ quantumAnnulusGenerators (Or.inl rfl))

/-- Every diagonal operator `a(L)` with `a ∈ c(ℤ)` belongs to `quantumAnnulusAlg`. -/
theorem diagOp_mem_quantumAnnulus {a : ℤ → ℂ} (ha : IsConvergentSeq a)
    (hb : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) : diagOp a hb ∈ quantumAnnulusAlg := by
  have heq : diagOp a hb = diagOp a ha.bounded := diagOp_congr fun _ ↦ rfl
  rw [heq]
  exact StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ quantumAnnulusGenerators (Or.inr ⟨a, ha, rfl⟩))

/-- Every integer power `V^n` belongs to `quantumAnnulusAlg`. -/
theorem shiftPow_mem_quantumAnnulus (n : ℤ) : shiftPow n ∈ quantumAnnulusAlg := by
  have hnat : ∀ k : ℕ, shiftPow (k : ℤ) ∈ quantumAnnulusAlg := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have : shiftPow ((m + 1 : ℕ) : ℤ) = shiftPow (m : ℤ) * shiftV := by
        rw [Nat.cast_add, Nat.cast_one, shiftPow_add, shiftPow_one]
      rw [this]
      exact quantumAnnulusAlg.mul_mem ih shiftV_mem_quantumAnnulus
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hnat k
  · rw [← neg_neg (-(k : ℤ)), neg_neg, ← shiftPow_star]
    exact star_mem (hnat k)

/-- View `diagOp a ha` as an element of `quantumAnnulusAlg` when `IsConvergentSeq a`. -/
noncomputable def diagAnnulus {a : ℤ → ℂ} (ha : IsConvergentSeq a) : quantumAnnulusAlg :=
  ⟨diagOp a ha.bounded, diagOp_mem_quantumAnnulus ha ha.bounded⟩

/-- Underlying operator of `diagAnnulus`. -/
@[simp]
theorem diagAnnulus_coe {a : ℤ → ℂ} (ha : IsConvergentSeq a) :
    (diagAnnulus ha : L2Z →L[ℂ] L2Z) = diagOp a ha.bounded := by
  rfl

/-- View `shiftPow n` as an element of `quantumAnnulusAlg`. -/
noncomputable def shiftPowAnnulus (n : ℤ) : quantumAnnulusAlg :=
  ⟨shiftPow n, shiftPow_mem_quantumAnnulus n⟩

/-- Underlying operator of `shiftPowAnnulus`. -/
@[simp]
theorem shiftPowAnnulus_coe (n : ℤ) :
    (shiftPowAnnulus n : L2Z →L[ℂ] L2Z) = shiftPow n := by
  rfl

/-- `shiftPowAnnulus 0 = 1`. -/
@[simp]
theorem shiftPowAnnulus_zero : shiftPowAnnulus 0 = 1 := by
  apply Subtype.ext; simp

/-- `shiftPowAnnulus (m + n) = shiftPowAnnulus m * shiftPowAnnulus n`. -/
@[simp]
theorem shiftPowAnnulus_add (m n : ℤ) :
    shiftPowAnnulus (m + n) = shiftPowAnnulus m * shiftPowAnnulus n := by
  apply Subtype.ext; simp

/-- `star (shiftPowAnnulus n) = shiftPowAnnulus (-n)`. -/
@[simp]
theorem shiftPowAnnulus_star (n : ℤ) : star (shiftPowAnnulus n) = shiftPowAnnulus (-n) := by
  apply Subtype.ext; simp

/-- The `n`-th Fourier coefficient of an operator `T ∈ B(ℓ²(ℤ, ℂ))`:
`T_n(l) = ⟪E_{l + n}, T E_l⟫`. -/
noncomputable def opFourierCoeff (T : L2Z →L[ℂ] L2Z) (n l : ℤ) : ℂ :=
  ⟪basisE (l + n), T (basisE l)⟫_ℂ

/-- Fourier coefficient of `V^k a(L)` is `a(l)` when `n = k` and `0` otherwise. -/
@[simp]
theorem opFourierCoeff_shiftPow_mul_diagOp (k : ℤ) (a : ℤ → ℂ)
    (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) (n l : ℤ) :
    opFourierCoeff (shiftPow k * diagOp a ha) n l = if n = k then a l else 0 := by
  rw [opFourierCoeff]
  change ⟪basisE (l + n), shiftPow k (diagOp a ha (basisE l))⟫_ℂ = _
  rw [diagOp_basisE, map_smul, shiftPow_basisE, inner_smul_right, inner_basisE]
  by_cases h : n = k
  · subst h; simp
  · have hne : l + n ≠ l + k := fun heq ↦ h (add_left_cancel heq)
    simp [h, hne]

/-- Fourier coefficients of finite Laurent sums `∑ k ∈ s, V^k a_k(L)`. -/
theorem opFourierCoeff_sum (s : Finset ℤ) (a : ℤ → ℤ → ℂ)
    (ha : ∀ k : ℤ, ∃ C : ℝ, ∀ l : ℤ, ‖a k l‖ ≤ C) (n l : ℤ) :
    opFourierCoeff (∑ k ∈ s, shiftPow k * diagOp (a k) (ha k)) n l =
      if n ∈ s then a n l else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [opFourierCoeff]
  | @cons k s hks ih =>
    rw [Finset.sum_cons, opFourierCoeff]
    change ⟪basisE (l + n), (shiftPow k * diagOp (a k) (ha k)) (basisE l) +
        (∑ j ∈ s, shiftPow j * diagOp (a j) (ha j)) (basisE l)⟫_ℂ = _
    rw [inner_add_right]
    have h1 := opFourierCoeff_shiftPow_mul_diagOp k (a k) (ha k) n l
    change opFourierCoeff (shiftPow k * diagOp (a k) (ha k)) n l +
      opFourierCoeff (∑ j ∈ s, shiftPow j * diagOp (a j) (ha j)) n l = _
    rw [h1, ih]
    by_cases hnk : n = k
    · subst hnk; simp [hks]
    · simp [hnk]

private def laurentElemSet : Set quantumAnnulusAlg :=
  {x | ∃ (s : Finset ℤ) (a : ℤ → ℤ → ℂ) (ha : ∀ n : ℤ, IsEventuallyConst (a n)),
    (x : L2Z →L[ℂ] L2Z) = ∑ n ∈ s, shiftPow n * diagOp (a n) (ha n).bounded}

private theorem laurentElemSet_one : (1 : quantumAnnulusAlg) ∈ laurentElemSet := by
  refine ⟨{0}, fun _ _ ↦ 1, fun _ ↦ isEventuallyConst_const 1, ?_⟩
  simp

private theorem laurentElemSet_add {x y : quantumAnnulusAlg} (hx : x ∈ laurentElemSet)
    (hy : y ∈ laurentElemSet) : x + y ∈ laurentElemSet := by
  classical
  obtain ⟨s₁, a₁, ha₁, hx_eq⟩ := hx
  obtain ⟨s₂, a₂, ha₂, hy_eq⟩ := hy
  let c : ℤ → ℤ → ℂ := fun n l ↦
    (if n ∈ s₁ then a₁ n l else 0) + (if n ∈ s₂ then a₂ n l else 0)
  have hc : ∀ n : ℤ, IsEventuallyConst (c n) := by
    intro n
    refine IsEventuallyConst.add ?_ ?_
    · by_cases h1 : n ∈ s₁
      · convert ha₁ n using 2 with l; simp [h1]
      · convert isEventuallyConst_const 0 using 2 with l; simp [h1]
    · by_cases h2 : n ∈ s₂
      · convert ha₂ n using 2 with l; simp [h2]
      · convert isEventuallyConst_const 0 using 2 with l; simp [h2]
  refine ⟨s₁ ∪ s₂, c, hc, ?_⟩
  change (x : L2Z →L[ℂ] L2Z) + (y : L2Z →L[ℂ] L2Z) = _
  rw [hx_eq, hy_eq]
  have hterm : ∀ n ∈ s₁ ∪ s₂,
      shiftPow n * diagOp (c n) (hc n).bounded =
        (if n ∈ s₁ then shiftPow n * diagOp (a₁ n) (ha₁ n).bounded else 0) +
          (if n ∈ s₂ then shiftPow n * diagOp (a₂ n) (ha₂ n).bounded else 0) := by
    intro n _
    ext ψ l
    change shiftPow n (diagOp (c n) (hc n).bounded ψ) l = _
    by_cases h1 : n ∈ s₁ <;> by_cases h2 : n ∈ s₂ <;> simp [c, h1, h2]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun h ↦ ⟨Or.inl h, h⟩, And.right⟩
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_union]; exact ⟨fun h ↦ ⟨Or.inr h, h⟩, And.right⟩

private theorem laurentElemSet_smul (r : ℂ) {x : quantumAnnulusAlg} (hx : x ∈ laurentElemSet) :
    r • x ∈ laurentElemSet := by
  obtain ⟨s, a, ha, hx_eq⟩ := hx
  have hsmul : ∀ n : ℤ, IsEventuallyConst (fun l ↦ r * a n l) := fun n ↦ (ha n).smul r
  refine ⟨s, fun n l ↦ r * a n l, hsmul, ?_⟩
  change r • (x : L2Z →L[ℂ] L2Z) = _
  rw [hx_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ext ψ l; simp; ring

private theorem laurentElemSet_mul {x y : quantumAnnulusAlg} (hx : x ∈ laurentElemSet)
    (hy : y ∈ laurentElemSet) : x * y ∈ laurentElemSet := by
  classical
  obtain ⟨s₁, a₁, ha₁, hx_eq⟩ := hx
  obtain ⟨s₂, a₂, ha₂, hy_eq⟩ := hy
  let S := (s₁ ×ˢ s₂).image (fun p : ℤ × ℤ ↦ p.1 + p.2)
  let c : ℤ → ℤ → ℂ := fun k l ↦
    ∑ p ∈ (s₁ ×ˢ s₂).filter (fun p : ℤ × ℤ ↦ p.1 + p.2 = k),
      a₁ p.1 (l + p.2) * a₂ p.2 l
  have hc : ∀ k : ℤ, IsEventuallyConst (c k) := by
    intro k
    have hsum : ∀ t : Finset (ℤ × ℤ), IsEventuallyConst (fun l ↦
        ∑ p ∈ t, a₁ p.1 (l + p.2) * a₂ p.2 l) := by
      intro t
      induction t using Finset.cons_induction with
      | empty =>
        convert isEventuallyConst_const 0 using 2 with l; simp
      | @cons p t hpt ih =>
        have hstep : (fun l ↦ ∑ q ∈ Finset.cons p t hpt, a₁ q.1 (l + q.2) * a₂ q.2 l) =
            fun l ↦ a₁ p.1 (l + p.2) * a₂ p.2 l + ∑ q ∈ t, a₁ q.1 (l + q.2) * a₂ q.2 l := by
          ext l; rw [Finset.sum_cons]
        rw [hstep]
        exact (((ha₁ p.1).shift p.2).mul (ha₂ p.2)).add ih
    exact hsum _
  refine ⟨S, c, hc, ?_⟩
  change (x : L2Z →L[ℂ] L2Z) * (y : L2Z →L[ℂ] L2Z) = _
  rw [hx_eq, hy_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hprod_term : ∀ p : ℤ × ℤ,
      (shiftPow p.1 * diagOp (a₁ p.1) (ha₁ p.1).bounded) *
        (shiftPow p.2 * diagOp (a₂ p.2) (ha₂ p.2).bounded) =
      shiftPow (p.1 + p.2) * diagOp (fun l ↦ a₁ p.1 (l + p.2) * a₂ p.2 l)
        (((ha₁ p.1).shift p.2).mul (ha₂ p.2)).bounded := by
    intro p
    ext ψ l
    simp only [mul_apply_eq_comp, shiftPow_apply, diagOp_apply]
    ring_nf
  have hfib : ∑ p ∈ s₁ ×ˢ s₂,
      (shiftPow p.1 * diagOp (a₁ p.1) (ha₁ p.1).bounded) *
        (shiftPow p.2 * diagOp (a₂ p.2) (ha₂ p.2).bounded) =
      ∑ k ∈ S, ∑ p ∈ (s₁ ×ˢ s₂).filter (fun p : ℤ × ℤ ↦ p.1 + p.2 = k),
        shiftPow k * diagOp (fun l ↦ a₁ p.1 (l + p.2) * a₂ p.2 l)
          (((ha₁ p.1).shift p.2).mul (ha₂ p.2)).bounded := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ ↦ p.1 + p.2)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hprod_term p, (Finset.mem_filter.mp hp).2]
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext ψ l
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [mul_apply_eq_comp, shiftPow_apply, diagOp_apply, c, Finset.sum_mul]

private theorem laurentElemSet_star {x : quantumAnnulusAlg} (hx : x ∈ laurentElemSet) :
    star x ∈ laurentElemSet := by
  classical
  obtain ⟨s, a, ha, hx_eq⟩ := hx
  let S := s.image (fun n ↦ -n)
  let c : ℤ → ℤ → ℂ := fun k l ↦ Star.star (a (-k) (l + k))
  have hc : ∀ k : ℤ, IsEventuallyConst (c k) := fun k ↦ (ha (-k)).star.shift k
  refine ⟨S, c, hc, ?_⟩
  have hstar_sum : ∀ (t : Finset ℤ) (f : ℤ → L2Z →L[ℂ] L2Z),
      star (∑ n ∈ t, f n) = ∑ n ∈ t, star (f n) := by
    intro t f
    induction t using Finset.cons_induction with
    | empty => simp [ContinuousLinearMap.star_eq_adjoint]
    | @cons n t hnt ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ContinuousLinearMap.star_eq_adjoint, map_add,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ih]
  change star (x : L2Z →L[ℂ] L2Z) = _
  rw [hx_eq, hstar_sum]
  symm
  refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun n hn ↦ ⟨-n, Finset.mem_image_of_mem _ hn, neg_neg n⟩) (fun k _ ↦ ?_)
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    simpa using hn
  · rw [star_mul, diagOp_star, shiftPow_star, neg_neg]
    ext ψ l
    simp [c]

/-- The dense `⋆`-subalgebra `𝒜 = {∑ V^n a_n(L) : a_n ∈ c₀₀⁺⁺(ℤ)}` of `quantumAnnulusAlg`
(line 237). -/
noncomputable def laurentAnnulusSubalg : StarSubalgebra ℂ quantumAnnulusAlg where
  carrier := laurentElemSet
  mul_mem' := laurentElemSet_mul
  one_mem' := laurentElemSet_one
  add_mem' := laurentElemSet_add
  zero_mem' := by simpa using laurentElemSet_smul 0 laurentElemSet_one
  algebraMap_mem' r := by
    simpa [Algebra.algebraMap_eq_smul_one] using laurentElemSet_smul r laurentElemSet_one
  star_mem' := laurentElemSet_star

/-- Every monomial `V^n a(L)` with `a ∈ c₀₀⁺⁺(ℤ)` lies in `laurentAnnulusSubalg`. -/
theorem shiftPow_mul_diagAnnulus_mem_laurent (n : ℤ) {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    shiftPowAnnulus n * diagAnnulus ha.isConvergentSeq ∈ laurentAnnulusSubalg := by
  classical
  refine ⟨{n}, fun k l ↦ if k = n then a l else 0, fun k ↦ ?_, ?_⟩
  · by_cases hk : k = n
    · convert ha using 2 with l; simp [hk]
    · convert isEventuallyConst_const 0 using 2 with l; simp [hk]
  · simp [shiftPowAnnulus, diagAnnulus]

/-- Every element `x ∈ 𝒜` has a finite Laurent decomposition `∑ n ∈ s, V^n (x_n)(L)` with
`x_n = opFourierCoeff x n ∈ c₀₀⁺⁺(ℤ)`. -/
theorem laurentAnnulus_fourier_decomp (x : laurentAnnulusSubalg) :
    ∃ (s : Finset ℤ)
      (hconst : ∀ n : ℤ, IsEventuallyConst (opFourierCoeff (x : L2Z →L[ℂ] L2Z) n)),
      (∀ n : ℤ, n ∉ s → opFourierCoeff (x : L2Z →L[ℂ] L2Z) n = 0) ∧
      (x : L2Z →L[ℂ] L2Z) = ∑ n ∈ s, shiftPow n * diagOp
        (opFourierCoeff (x : L2Z →L[ℂ] L2Z) n) (hconst n).bounded := by
  obtain ⟨s, a, ha, hx_eq⟩ := x.2
  have hfc : ∀ n l, opFourierCoeff (x : L2Z →L[ℂ] L2Z) n l = if n ∈ s then a n l else 0 := by
    intro n l
    rw [hx_eq, opFourierCoeff_sum s a (fun k ↦ (ha k).bounded) n l]
  have hconst : ∀ n : ℤ, IsEventuallyConst (opFourierCoeff (x : L2Z →L[ℂ] L2Z) n) := by
    intro n
    have heq : opFourierCoeff (x : L2Z →L[ℂ] L2Z) n = fun l ↦ if n ∈ s then a n l else 0 :=
      funext (hfc n)
    rw [heq]
    by_cases hn : n ∈ s
    · convert ha n using 2 with l; simp [hn]
    · convert isEventuallyConst_const 0 using 2 with l; simp [hn]
  refine ⟨s, hconst, fun n hn ↦ ?_, ?_⟩
  · ext l; simp [hfc n l, hn]
  · calc (x : L2Z →L[ℂ] L2Z)
        = ∑ n ∈ s, shiftPow n * diagOp (a n) (ha n).bounded := hx_eq
      _ = ∑ n ∈ s, shiftPow n *
            diagOp (opFourierCoeff (x : L2Z →L[ℂ] L2Z) n) (hconst n).bounded := by
          refine Finset.sum_congr rfl fun n hn ↦ congrArg (shiftPow n * ·) ?_
          exact diagOp_congr fun l ↦ (by simp [hfc n l, hn])

/-- Every `x ∈ 𝒜` preserves the dense subspace `c₀₀(ℤ) ⊆ ℓ²(ℤ, ℂ)`. -/
theorem laurentAnnulus_mem_c00Submodule (x : laurentAnnulusSubalg) {ψ : L2Z}
    (hψ : ψ ∈ c00Submodule) : ((x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) ψ ∈ c00Submodule := by
  obtain ⟨s, hconst, _, hx_eq⟩ := laurentAnnulus_fourier_decomp x
  rw [hx_eq, sum_apply]
  refine c00Submodule.sum_mem fun n _ ↦ ?_
  exact shiftPow_mem_c00Submodule n (diagOp_mem_c00Submodule _ _ hψ)

/-- Density of `𝒜` in the quantum annulus `C⋆`-algebra `A` (line 235). -/
theorem dense_laurentAnnulusSubalg :
    Dense (laurentAnnulusSubalg : Set quantumAnnulusAlg) := by
  rw [Dense]
  intro x
  have hx_clo : (x : L2Z →L[ℂ] L2Z) ∈ closure (StarAlgebra.adjoin ℂ quantumAnnulusGenerators :
      Set (L2Z →L[ℂ] L2Z)) := x.2
  have hsub_gen : quantumAnnulusGenerators ⊆
      closure ((laurentAnnulusSubalg : Set quantumAnnulusAlg).image Subtype.val) := by
    rintro T (rfl | ⟨a, ha, rfl⟩)
    · refine subset_closure ⟨shiftPowAnnulus 1, ?_, by simp [shiftPowAnnulus]⟩
      have h1 := shiftPow_mul_diagAnnulus_mem_laurent 1 (isEventuallyConst_const 1)
      have hdiag1 : diagAnnulus (isEventuallyConst_const 1).isConvergentSeq = 1 :=
        Subtype.ext diagOp_one
      rwa [hdiag1, mul_one] at h1
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨⟨Lpos, hpos⟩, ⟨Lneg, hneg⟩⟩ := (isConvergentSeq_def a).mp ha
      have htop := eventually_atTop.mp ((Metric.tendsto_nhds.mp hpos) (ε / 2) (half_pos hε))
      have hbot := eventually_atBot.mp ((Metric.tendsto_nhds.mp hneg) (ε / 2) (half_pos hε))
      obtain ⟨Npos, hNpos⟩ := htop
      obtain ⟨Nneg, hNneg⟩ := hbot
      let N : ℕ := max Npos.natAbs Nneg.natAbs + 1
      let aN : ℤ → ℂ := fun l ↦
        if (N : ℤ) ≤ l then Lpos else if l ≤ -(N : ℤ) then Lneg else a l
      have haN : IsEventuallyConst aN := (isEventuallyConst_def aN).mpr
        ⟨N, Lpos, Lneg, fun l hl ↦ by simp [aN, hl],
          fun l hl ↦ by simp [aN, show ¬ (N : ℤ) ≤ l by omega, hl]⟩
      let xN : quantumAnnulusAlg := shiftPowAnnulus 0 * diagAnnulus haN.isConvergentSeq
      have hxN_mem : xN ∈ laurentAnnulusSubalg :=
        shiftPow_mul_diagAnnulus_mem_laurent 0 haN
      refine ⟨(xN : L2Z →L[ℂ] L2Z), ⟨xN, hxN_mem, rfl⟩, ?_⟩
      have hxN_eq : (xN : L2Z →L[ℂ] L2Z) = diagOp aN haN.isConvergentSeq.bounded := by
        simp [xN, shiftPowAnnulus, diagAnnulus]
      rw [dist_eq_norm, hxN_eq]
      have hdiff : diagOp a ha.bounded - diagOp aN haN.isConvergentSeq.bounded =
          diagOp (fun l ↦ a l - aN l) (ha.sub haN.isConvergentSeq).bounded :=
        (diagOp_sub ha.bounded haN.isConvergentSeq.bounded
          (ha.sub haN.isConvergentSeq).bounded).symm
      rw [hdiff]
      have hle : ∀ l : ℤ, ‖a l - aN l‖ ≤ ε / 2 := by
        intro l
        by_cases h1 : (N : ℤ) ≤ l
        · have hlNpos : Npos ≤ l := by omega
          simpa [aN, h1, dist_eq_norm] using (hNpos l hlNpos).le
        · by_cases h2 : l ≤ -(N : ℤ)
          · have hlNneg : l ≤ Nneg := by omega
            simpa [aN, h1, h2, dist_eq_norm] using (hNneg l hlNneg).le
          · simp [aN, h1, h2]; linarith
      calc ‖diagOp (fun l ↦ a l - aN l) (ha.sub haN.isConvergentSeq).bounded‖
          ≤ ε / 2 := norm_diagOp_le _ (half_pos hε).le hle
        _ < ε := half_lt_self hε
  let S₀ : StarSubalgebra ℂ (L2Z →L[ℂ] L2Z) :=
    (laurentAnnulusSubalg.map (quantumAnnulusAlg.subtype)).topologicalClosure
  have hS₀_ge : quantumAnnulusGenerators ⊆ (S₀ : Set (L2Z →L[ℂ] L2Z)) := by
    simpa [S₀, StarSubalgebra.topologicalClosure_coe] using hsub_gen
  have hS₀_ge_adj : StarAlgebra.adjoin ℂ quantumAnnulusGenerators ≤ S₀ :=
    StarAlgebra.adjoin_le hS₀_ge
  have hx_S₀ : (x : L2Z →L[ℂ] L2Z) ∈ (S₀ : Set (L2Z →L[ℂ] L2Z)) :=
    (StarSubalgebra.topologicalClosure_minimal hS₀_ge_adj
      (StarSubalgebra.isClosed_topologicalClosure _)) hx_clo
  have hx_clo_val : (x : L2Z →L[ℂ] L2Z) ∈
      closure ((laurentAnnulusSubalg : Set quantumAnnulusAlg).image Subtype.val) := by
    simpa [S₀, StarSubalgebra.topologicalClosure_coe] using hx_S₀
  rw [Metric.mem_closure_iff] at hx_clo_val ⊢
  intro ε hε
  obtain ⟨_, ⟨y, hy, rfl⟩, hdist⟩ := hx_clo_val ε hε
  exact ⟨y, hy, hdist⟩

end QuantumAnnulusAlgebra

end Papers.arxiv_2301_08655
