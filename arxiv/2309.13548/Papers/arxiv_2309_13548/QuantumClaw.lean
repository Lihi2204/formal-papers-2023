module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on
   Multi-Equations Quantum Claw Finding", arXiv:2309.13548, https://arxiv.org/abs/2309.13548,
   DOI: https://doi.org/10.1007/s11128-023-03877-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_13548.SpectralWalk
public import Papers.arxiv_2309_13548.Walk3D
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Claw Finding, Disproof of Symmetric Product Walk, and Repaired Theorem 1 & Algorithm 3

Formalization of Sections 2.3, 2.4, and 3 (Problem 1 `\label{pro2}`, Algorithms 1–3
`\label{algo1}`–`\label{algo3}`, and Theorem 1 `\label{thm2}`) of arXiv:2309.13548.

## Main results

* `Papers.«arxiv-2309.13548».clawWalk_symmetric_prob_le`: exact unconditional disproof of the
  literal symmetric two-walk iteration (`t₁ = t₂`) in Algorithm 2 (`m = n, r₁ = r₂`) and
  Algorithm 3, showing that for EVERY walk length `t` and EVERY outer iteration count `k`,
  `clawSuccessProb ≤ (r/m)² / ((1/2)(1 - r/m)² + (r/m)²) → 0`.
* `Papers.«arxiv-2309.13548».repaired_claw_finding_balanced`,
  `repaired_claw_finding_small_left`, `repaired_claw_finding_small_right`:
  sharp unconditional repair of Theorem 1 (`\label{thm2}`) across all three regimes
  (`√n ≤ m ≤ n²`, `m ≤ √n`, `m > n²`) using asymmetric walk step lengths `(t₁, t₂)` (achieving
  success probability `≥ 1/9` in `≤ 35 (m n)^{1/3}` queries) and `Cslib.Quantum.grover_success`
  for the extreme regimes (`≤ (1 + π/4) √n` and `≤ (1 + π/4) √m` queries with probability `≥ 1/2`).
* `Papers.«arxiv-2309.13548».isMultiClaw_iff_concat_isClaw`,
  `isMultiClaw_iff_combined_isClaw`, `repaired_algo3_correctness`:
  exact multi-equation claw reduction (Section 3, eq. (3), Algorithm 3 steps 1–2) and repaired
  `O(N^{2/3})` query bound for Algorithm 3.
* `Papers.«arxiv-2309.13548».grover_search_recall`: 1:1 recall of Section 2.4 (Grover's
  algorithm) from `Cslib.Quantum.grover_success`.
-/

public section

namespace Papers.arxiv_2309_13548

open Finset Real
open Cslib.BitString
open Cslib.Quantum

/-! ### Section 2.4: Grover's algorithm (1:1 recall from `CslibFrontier`) -/

/-- **Section 2.4 (Grover's algorithm)** recalled directly from `Cslib.Quantum.grover_success`:
for `N ≥ 2` and any unique marked item `z : Fin N`, running Grover's iteration
`T = ⌊π / (4 * groverAngle N)⌋₊ ≤ π √N / 4` times finds `z` with probability at least
`1 - 1 / N`. -/
theorem grover_search_recall {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        regProb (run (grover N) (uniform N) (marked z) ⌊Real.pi / (4 * groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  grover_success hN z

/-! ### Exact 9D isometric embedding of two-walk claw finding (Algorithm 2) -/

section ClawEmbedding

variable {α : Type*} [DecidableEq α]

/-- The unique-claw promise of Algorithm 2 (line 159): there is a unique pair `(j₁*, j₂*)` in
`J₁ × J₂` satisfying `R`. -/
def HasUniqueClaw (J₁ J₂ : Finset α) (R : α → α → Prop) (j₁ j₂ : α) : Prop :=
  j₁ ∈ J₁ ∧ j₂ ∈ J₂ ∧ R j₁ j₂ ∧ ∀ a ∈ J₁, ∀ b ∈ J₂, R a b → a = j₁ ∧ b = j₂

theorem clawMarkedSet_eq_prod {J₁ J₂ : Finset α} {r₁ r₂ : ℕ} {R : α → α → Prop} [DecidableRel R]
    {j₁ j₂ : α} (huniq : HasUniqueClaw J₁ J₂ R j₁ j₂) :
    clawMarkedSet J₁ r₁ J₂ r₂ R = orbitSet2 J₁ r₁ j₁ ×ˢ orbitSet2 J₂ r₂ j₂ := by
  ext ⟨v₁, v₂⟩
  simp only [mem_clawMarkedSet_iff, mem_product, mem_orbitSet2]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨rfl, rfl⟩ := huniq.2.2.2 a (v₁.subset_sub ha) b (v₂.subset_sub hb) hab
    exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨j₁, h1, j₂, h2, huniq.2.2.1⟩

private theorem finsetUniform_prod {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S₁ : Finset A) (S₂ : Finset B) :
    finsetUniform (S₁ ×ˢ S₂) = prodKet (finsetUniform S₁) (finsetUniform S₂) := by
  ext ⟨a, b⟩
  simp only [finsetUniform_apply, prodKet_apply, mem_product, card_product,
    Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  by_cases ha : a ∈ S₁ <;> by_cases hb : b ∈ S₂
  · simp only [ha, hb, and_self, ite_true, Complex.ofReal_mul]; ring
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

private theorem inner_finsetUniform_of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (ψ : EuclideanSpace ℂ ι)
    {c : ℂ} (hconst : ∀ x ∈ S, ψ.ofLp x = c) :
    @inner ℂ _ _ (finsetUniform S) ψ = ((Real.sqrt S.card : ℝ) : ℂ) * c := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, finsetUniform_apply]
  rw [← Finset.sum_subset (subset_univ S)]
  · have hcongr : ∀ x ∈ S,
        ψ.ofLp x * starRingEnd ℂ (if x ∈ S then ((Real.sqrt S.card : ℝ)⁻¹ : ℂ) else 0) =
          ((Real.sqrt S.card : ℝ)⁻¹ : ℂ) * c := by
      intro x hx
      simp [hx, hconst x hx, mul_comm]
    rw [Finset.sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < Real.sqrt S.card :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hS))
    have hsq : Real.sqrt S.card ^ 2 = (S.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hC : (S.card : ℂ) * ((Real.sqrt S.card : ℝ)⁻¹ : ℂ) = ((Real.sqrt S.card : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      field_simp [hpos.ne']
      exact hsq.symm
    rw [← mul_assoc, hC]
  · intro x _ hx; simp [hx]

private theorem phaseFlip_eq_rankOneReflect_of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (ψ : EuclideanSpace ℂ ι)
    {c : ℂ} (hconst : ∀ x ∈ S, ψ.ofLp x = c) :
    (WithLp.toLp 2 fun x ↦ if x ∈ S then -ψ.ofLp x else ψ.ofLp x : EuclideanSpace ℂ ι) =
      rankOneReflect (finsetUniform S) (norm_finsetUniform S hS) ψ := by
  rw [rankOneReflect_apply, inner_finsetUniform_of_const S hS ψ hconst]
  ext x
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, finsetUniform_apply]
  by_cases hx : x ∈ S
  · simp only [hx, ite_true, hconst x hx]
    have hpos : (0 : ℝ) < Real.sqrt S.card :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hS))
    have hne : ((Real.sqrt S.card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    field_simp [hne]
    ring
  · simp [hx]

private theorem measureProb_eq_norm_inner_sq_of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (ψ : EuclideanSpace ℂ ι)
    {c : ℂ} (hconst : ∀ x ∈ S, ψ.ofLp x = c) :
    measureProb ψ S = ‖@inner ℂ _ _ (finsetUniform S) ψ‖ ^ 2 := by
  rw [inner_finsetUniform_of_const S hS ψ hconst, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), measureProb]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hconst x hx], sum_const, nsmul_eq_mul]

/-- The 9 orthonormal product eigenvectors of `clawWalkOp` indexed by `PairedIdx 4`. -/
noncomputable def clawBasisVec (J₁ : Finset α) (r₁ : ℕ) (j₁ : α)
    (J₂ : Finset α) (r₂ : ℕ) (j₂ : α) : PairedIdx 4 → ClawState J₁ r₁ J₂ r₂
  | none => prodKet (walkUniform J₁ r₁) (walkUniform J₂ r₂)
  | some (⟨0, _⟩, true) => prodKet (walkEigPlus J₁ r₁ j₁) (walkUniform J₂ r₂)
  | some (⟨0, _⟩, false) => prodKet (walkEigMinus J₁ r₁ j₁) (walkUniform J₂ r₂)
  | some (⟨1, _⟩, true) => prodKet (walkUniform J₁ r₁) (walkEigPlus J₂ r₂ j₂)
  | some (⟨1, _⟩, false) => prodKet (walkUniform J₁ r₁) (walkEigMinus J₂ r₂ j₂)
  | some (⟨2, _⟩, true) => prodKet (walkEigPlus J₁ r₁ j₁) (walkEigPlus J₂ r₂ j₂)
  | some (⟨2, _⟩, false) => prodKet (walkEigMinus J₁ r₁ j₁) (walkEigMinus J₂ r₂ j₂)
  | some (⟨3, _⟩, true) => prodKet (walkEigPlus J₁ r₁ j₁) (walkEigMinus J₂ r₂ j₂)
  | some (⟨3, _⟩, false) => prodKet (walkEigMinus J₁ r₁ j₁) (walkEigPlus J₂ r₂ j₂)

private theorem inner_clawBasisVec (J₁ : Finset α) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) (hrm₁ : r₁ + 2 ≤ J₁.card)
    {j₁ : α} (hj₁ : j₁ ∈ J₁)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hrm₂ : r₂ + 2 ≤ J₂.card)
    {j₂ : α} (hj₂ : j₂ ∈ J₂) (x y : PairedIdx 4) :
    @inner ℂ _ _ (clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ x) (clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ y) =
      if x = y then 1 else 0 := by
  have hu1 : @inner ℂ _ _ (walkUniform J₁ r₁) (walkUniform J₁ r₁) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_walkUniform J₁ (by omega)]; norm_num
  have hp1 : @inner ℂ _ _ (walkEigPlus J₁ r₁ j₁) (walkEigPlus J₁ r₁ j₁) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_walkEigPlus J₁ hr₁ hrm₁ hj₁]; norm_num
  have hm1 : @inner ℂ _ _ (walkEigMinus J₁ r₁ j₁) (walkEigMinus J₁ r₁ j₁) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_walkEigMinus J₁ hr₁ hrm₁ hj₁]; norm_num
  have hup1 := inner_walkUniform_walkEigPlus J₁ hr₁ hrm₁ hj₁
  have hum1 := inner_walkUniform_walkEigMinus J₁ hr₁ hrm₁ hj₁
  have hpm1 := inner_walkEigPlus_walkEigMinus J₁ hr₁ hrm₁ hj₁
  have hpu1 : @inner ℂ _ _ (walkEigPlus J₁ r₁ j₁) (walkUniform J₁ r₁) = 0 := by
    rw [← inner_conj_symm, hup1, map_zero]
  have hmu1 : @inner ℂ _ _ (walkEigMinus J₁ r₁ j₁) (walkUniform J₁ r₁) = 0 := by
    rw [← inner_conj_symm, hum1, map_zero]
  have hmp1 : @inner ℂ _ _ (walkEigMinus J₁ r₁ j₁) (walkEigPlus J₁ r₁ j₁) = 0 := by
    rw [← inner_conj_symm, hpm1, map_zero]
  have hu2 : @inner ℂ _ _ (walkUniform J₂ r₂) (walkUniform J₂ r₂) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_walkUniform J₂ (by omega)]; norm_num
  have hp2 : @inner ℂ _ _ (walkEigPlus J₂ r₂ j₂) (walkEigPlus J₂ r₂ j₂) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_walkEigPlus J₂ hr₂ hrm₂ hj₂]; norm_num
  have hm2 : @inner ℂ _ _ (walkEigMinus J₂ r₂ j₂) (walkEigMinus J₂ r₂ j₂) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_walkEigMinus J₂ hr₂ hrm₂ hj₂]; norm_num
  have hup2 := inner_walkUniform_walkEigPlus J₂ hr₂ hrm₂ hj₂
  have hum2 := inner_walkUniform_walkEigMinus J₂ hr₂ hrm₂ hj₂
  have hpm2 := inner_walkEigPlus_walkEigMinus J₂ hr₂ hrm₂ hj₂
  have hpu2 : @inner ℂ _ _ (walkEigPlus J₂ r₂ j₂) (walkUniform J₂ r₂) = 0 := by
    rw [← inner_conj_symm, hup2, map_zero]
  have hmu2 : @inner ℂ _ _ (walkEigMinus J₂ r₂ j₂) (walkUniform J₂ r₂) = 0 := by
    rw [← inner_conj_symm, hum2, map_zero]
  have hmp2 : @inner ℂ _ _ (walkEigMinus J₂ r₂ j₂) (walkEigPlus J₂ r₂ j₂) = 0 := by
    rw [← inner_conj_symm, hpm2, map_zero]
  rcases x with _ | ⟨i, bx⟩ <;> rcases y with _ | ⟨k, by_⟩
  · simp only [clawBasisVec]
    rw [inner_prodKet, hu1, hu2]
    norm_num
  · fin_cases k <;> cases by_ <;>
    · simp only [clawBasisVec]
      rw [inner_prodKet]
      try rw [hup1]
      try rw [hum1]
      try rw [hup2]
      try rw [hum2]
      simp
  · fin_cases i <;> cases bx <;>
    · simp only [clawBasisVec]
      rw [inner_prodKet]
      try rw [hpu1]
      try rw [hmu1]
      try rw [hpu2]
      try rw [hmu2]
      simp
  · fin_cases i <;> fin_cases k <;> cases bx <;> cases by_ <;>
    · simp only [clawBasisVec]
      rw [inner_prodKet]
      try rw [hu1]
      try rw [hp1]
      try rw [hm1]
      try rw [hu2]
      try rw [hp2]
      try rw [hm2]
      try rw [hup1]
      try rw [hum1]
      try rw [hpm1]
      try rw [hpu1]
      try rw [hmu1]
      try rw [hmp1]
      try rw [hup2]
      try rw [hum2]
      try rw [hpm2]
      try rw [hpu2]
      try rw [hmu2]
      try rw [hmp2]
      simp

/-- Linear isometry embedding `ℂ^{PairedIdx 4} →ₗᵢ[ℂ] ClawState J₁ r₁ J₂ r₂` sending each basis
index to the corresponding product eigenvector `clawBasisVec`. -/
noncomputable def clawEmbed (J₁ : Finset α) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) (hrm₁ : r₁ + 2 ≤ J₁.card)
    {j₁ : α} (hj₁ : j₁ ∈ J₁)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hrm₂ : r₂ + 2 ≤ J₂.card)
    {j₂ : α} (hj₂ : j₂ ∈ J₂) :
    EuclideanSpace ℂ (PairedIdx 4) →ₗᵢ[ℂ] ClawState J₁ r₁ J₂ r₂ :=
  { toFun := fun ψ ↦ ∑ x : PairedIdx 4, ψ.ofLp x • clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ x
    map_add' := fun ψ₁ ψ₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c ψ ↦ by simp [Finset.smul_sum, smul_smul]
    norm_map' := fun ψ ↦ by
      have hsq : ‖∑ x : PairedIdx 4, ψ.ofLp x • clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ x‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
        have hi : (@inner ℂ _ _ (∑ x : PairedIdx 4, ψ.ofLp x • clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ x)
            (∑ y : PairedIdx 4, ψ.ofLp y • clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ y)).re =
            ‖∑ x : PairedIdx 4, ψ.ofLp x • clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ x‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          exact (by rw [← Complex.ofReal_pow, Complex.ofReal_re] :
            ((‖∑ x : PairedIdx 4, ψ.ofLp x • clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ x‖ : ℂ) ^ 2).re =
              ‖∑ x : PairedIdx 4, ψ.ofLp x • clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ x‖ ^ 2)
        rw [← hi, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right,
          inner_clawBasisVec J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true,
          EuclideanSpace.norm_sq_eq]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Parameters `(ε, c)` of the marked state `|A₂⟩ ⊗ |A₂'⟩` in the 9D eigenbasis. -/
noncomputable def clawMarkedEps (m n r₁ r₂ : ℕ) : ℝ :=
  Real.sqrt ((r₁ : ℝ) / m) * Real.sqrt ((r₂ : ℝ) / n)

/-- Off-diagonal amplitudes `c : Fin 4 → ℝ` of `|A₂⟩ ⊗ |A₂'⟩` in the 9D eigenbasis. -/
noncomputable def clawMarkedC (m n r₁ r₂ : ℕ) : Fin 4 → ℝ
  | ⟨0, _⟩ => Real.sqrt (((m - r₁ : ℕ) : ℝ) / (2 * m)) * Real.sqrt ((r₂ : ℝ) / n)
  | ⟨1, _⟩ => Real.sqrt ((r₁ : ℝ) / m) * Real.sqrt (((n - r₂ : ℕ) : ℝ) / (2 * n))
  | ⟨2, _⟩ => Real.sqrt (((m - r₁ : ℕ) : ℝ) / (2 * m)) *
      Real.sqrt (((n - r₂ : ℕ) : ℝ) / (2 * n))
  | ⟨3, _⟩ => Real.sqrt (((m - r₁ : ℕ) : ℝ) / (2 * m)) *
      Real.sqrt (((n - r₂ : ℕ) : ℝ) / (2 * n))

/-- The four non-trivial eigenphases `φ : Fin 4 → ℝ` of `W₁^{t₁} ⊗ W₂^{t₂}`. -/
noncomputable def clawPhases (m n r₁ r₂ t₁ t₂ : ℕ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (t₁ : ℝ) * walkAngle m r₁
  | ⟨1, _⟩ => (t₂ : ℝ) * walkAngle n r₂
  | ⟨2, _⟩ => (t₁ : ℝ) * walkAngle m r₁ + (t₂ : ℝ) * walkAngle n r₂
  | ⟨3, _⟩ => (t₁ : ℝ) * walkAngle m r₁ - (t₂ : ℝ) * walkAngle n r₂

theorem clawMarked_unit {m n r₁ r₂ : ℕ} (hr₁ : r₁ ≤ m) (hm : 0 < m)
    (hr₂ : r₂ ≤ n) (hn : 0 < n) :
    clawMarkedEps m n r₁ r₂ ^ 2 + 2 * ∑ j : Fin 4, clawMarkedC m n r₁ r₂ j ^ 2 = 1 := by
  simp only [Fin.sum_univ_four, clawMarkedEps, clawMarkedC, mul_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h1 : ((m - r₁ : ℕ) : ℝ) = (m : ℝ) - r₁ := Nat.cast_sub hr₁
  have h2 : ((n - r₂ : ℕ) : ℝ) = (n : ℝ) - r₂ := Nat.cast_sub hr₂
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [h1, h2]
  field_simp [hm0, hn0]
  ring

private theorem prodKet_add_left {A B : Type*} (u₁ v₁ : EuclideanSpace ℂ A)
    (u₂ : EuclideanSpace ℂ B) :
    prodKet (u₁ + v₁) u₂ = prodKet u₁ u₂ + prodKet v₁ u₂ := by
  ext ⟨a, b⟩; simp [prodKet_apply, add_mul]

private theorem prodKet_add_right {A B : Type*} (u₁ : EuclideanSpace ℂ A)
    (u₂ v₂ : EuclideanSpace ℂ B) :
    prodKet u₁ (u₂ + v₂) = prodKet u₁ u₂ + prodKet u₁ v₂ := by
  ext ⟨a, b⟩; simp [prodKet_apply, mul_add]

private theorem prodKet_smul_left {A B : Type*} (c : ℂ) (u₁ : EuclideanSpace ℂ A)
    (u₂ : EuclideanSpace ℂ B) : prodKet (c • u₁) u₂ = c • prodKet u₁ u₂ := by
  ext ⟨a, b⟩; simp [prodKet_apply, mul_assoc]

private theorem prodKet_smul_right {A B : Type*} (c : ℂ) (u₁ : EuclideanSpace ℂ A)
    (u₂ : EuclideanSpace ℂ B) : prodKet u₁ (c • u₂) = c • prodKet u₁ u₂ := by
  ext ⟨a, b⟩; simp [prodKet_apply]; ring

private theorem clawEmbed_start (J₁ : Finset α) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) (hrm₁ : r₁ + 2 ≤ J₁.card)
    {j₁ : α} (hj₁ : j₁ ∈ J₁)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hrm₂ : r₂ + 2 ≤ J₂.card)
    {j₂ : α} (hj₂ : j₂ ∈ J₂) :
    clawEmbed J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂ (pairedStartVec 4) = clawStartState J₁ r₁ J₂ r₂ := by
  simp only [clawEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_option,
    pairedStartVec_none, pairedStartVec_some, one_smul, zero_smul,
    Finset.sum_const_zero, add_zero, clawBasisVec, clawStartState_eq_prodKet]

private theorem clawEmbed_marked (J₁ : Finset α) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) (hrm₁ : r₁ + 2 ≤ J₁.card)
    {j₁ : α} (hj₁ : j₁ ∈ J₁)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hrm₂ : r₂ + 2 ≤ J₂.card)
    {j₂ : α} (hj₂ : j₂ ∈ J₂) :
    clawEmbed J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂
        (symmMarkedVec (clawMarkedEps J₁.card J₂.card r₁ r₂)
          (clawMarkedC J₁.card J₂.card r₁ r₂)) =
      prodKet (orbitVec2 J₁ r₁ j₁) (orbitVec2 J₂ r₂ j₂) := by
  rw [orbitVec2_eq_eigDecomp J₁ hr₁ hrm₁ hj₁, orbitVec2_eq_eigDecomp J₂ hr₂ hrm₂ hj₂]
  simp only [prodKet_add_left, prodKet_add_right, prodKet_smul_left, prodKet_smul_right, smul_add,
    smul_smul]
  simp only [clawEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_option,
    Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, symmMarkedVec_none,
    symmMarkedVec_some, clawMarkedEps, clawMarkedC, clawBasisVec, Complex.ofReal_mul]
  module

private theorem clawEmbed_const_on_marked (J₁ : Finset α) {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    (hrm₁ : r₁ + 2 ≤ J₁.card) {j₁ : α} (hj₁ : j₁ ∈ J₁)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hrm₂ : r₂ + 2 ≤ J₂.card)
    {j₂ : α} (hj₂ : j₂ ∈ J₂) (ψ : EuclideanSpace ℂ (PairedIdx 4)) :
    ∃ c : ℂ, ∀ p ∈ orbitSet2 J₁ r₁ j₁ ×ˢ orbitSet2 J₂ r₂ j₂,
      (clawEmbed J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂ ψ).ofLp p = c := by
  -- Every single-factor eigenbasis vector is constant on `orbitSet2`.
  have hconst_single : ∀ (J : Finset α) {r : ℕ} (jStar : α),
      (∃ c, ∀ v ∈ orbitSet2 J r jStar, (walkUniform J r).ofLp v = c) ∧
      (∃ c, ∀ v ∈ orbitSet2 J r jStar, (walkEigPlus J r jStar).ofLp v = c) ∧
      (∃ c, ∀ v ∈ orbitSet2 J r jStar, (walkEigMinus J r jStar).ofLp v = c) := by
    intro J r jStar
    refine ⟨⟨((Real.sqrt (Fintype.card (WalkVertex J r)) : ℝ)⁻¹ : ℂ),
        fun v _ ↦ walkUniform_apply J r v⟩,
      ⟨((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ)),
        fun _ hv ↦ walkEigPlus_apply_of_mem_orbitSet2 J r jStar hv⟩,
      ⟨((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ)),
        fun _ hv ↦ walkEigMinus_apply_of_mem_orbitSet2 J r jStar hv⟩⟩
  obtain ⟨⟨cu1, hcu1⟩, ⟨cp1, hcp1⟩, ⟨cm1, hcm1⟩⟩ := hconst_single J₁ (r := r₁) j₁
  obtain ⟨⟨cu2, hcu2⟩, ⟨cp2, hcp2⟩, ⟨cm2, hcm2⟩⟩ := hconst_single J₂ (r := r₂) j₂
  have hbasis : ∀ x : PairedIdx 4, ∃ c : ℂ,
      ∀ p ∈ orbitSet2 J₁ r₁ j₁ ×ˢ orbitSet2 J₂ r₂ j₂,
        (clawBasisVec J₁ r₁ j₁ J₂ r₂ j₂ x).ofLp p = c := by
    intro x
    rcases x with _ | ⟨i, b⟩
    · exact ⟨cu1 * cu2, fun ⟨v₁, v₂⟩ hp ↦ by
        simp [clawBasisVec, hcu1 v₁ (mem_product.mp hp).1, hcu2 v₂ (mem_product.mp hp).2]⟩
    · fin_cases i <;> cases b
      · exact ⟨cm1 * cu2, fun ⟨v₁, v₂⟩ hp ↦ by
          simp [clawBasisVec, hcm1 v₁ (mem_product.mp hp).1, hcu2 v₂ (mem_product.mp hp).2]⟩
      · exact ⟨cp1 * cu2, fun ⟨v₁, v₂⟩ hp ↦ by
          simp [clawBasisVec, hcp1 v₁ (mem_product.mp hp).1, hcu2 v₂ (mem_product.mp hp).2]⟩
      · exact ⟨cu1 * cm2, fun ⟨v₁, v₂⟩ hp ↦ by
          simp [clawBasisVec, hcu1 v₁ (mem_product.mp hp).1, hcm2 v₂ (mem_product.mp hp).2]⟩
      · exact ⟨cu1 * cp2, fun ⟨v₁, v₂⟩ hp ↦ by
          simp [clawBasisVec, hcu1 v₁ (mem_product.mp hp).1, hcp2 v₂ (mem_product.mp hp).2]⟩
      · exact ⟨cm1 * cm2, fun ⟨v₁, v₂⟩ hp ↦ by
          simp [clawBasisVec, hcm1 v₁ (mem_product.mp hp).1, hcm2 v₂ (mem_product.mp hp).2]⟩
      · exact ⟨cp1 * cp2, fun ⟨v₁, v₂⟩ hp ↦ by
          simp [clawBasisVec, hcp1 v₁ (mem_product.mp hp).1, hcp2 v₂ (mem_product.mp hp).2]⟩
      · exact ⟨cm1 * cp2, fun ⟨v₁, v₂⟩ hp ↦ by
          simp [clawBasisVec, hcm1 v₁ (mem_product.mp hp).1, hcp2 v₂ (mem_product.mp hp).2]⟩
      · exact ⟨cp1 * cm2, fun ⟨v₁, v₂⟩ hp ↦ by
          simp [clawBasisVec, hcp1 v₁ (mem_product.mp hp).1, hcm2 v₂ (mem_product.mp hp).2]⟩
  choose cb hcb using hbasis
  refine ⟨∑ x : PairedIdx 4, ψ.ofLp x * cb x, fun p hp ↦ ?_⟩
  simp only [clawEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum_apply : ∀ (s : Finset (PairedIdx 4)) (f : PairedIdx 4 → ClawState J₁ r₁ J₂ r₂),
      (∑ x ∈ s, f x).ofLp p = ∑ x ∈ s, (f x).ofLp p := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [hcb x p hp]

private theorem clawWalkOp_clawEmbed (J₁ : Finset α) {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    (hrm₁ : r₁ + 2 ≤ J₁.card) {j₁ : α} (hj₁ : j₁ ∈ J₁)
    (J₂ : Finset α) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hrm₂ : r₂ + 2 ≤ J₂.card)
    {j₂ : α} (hj₂ : j₂ ∈ J₂) (t₁ t₂ : ℕ) (ψ : EuclideanSpace ℂ (PairedIdx 4)) :
    clawWalkOp J₁ (by omega) J₂ (by omega) t₁ t₂ (clawEmbed J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂ ψ) =
      clawEmbed J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂
        (diagPhaseUnitary (clawPhases J₁.card J₂.card r₁ r₂ t₁ t₂) ψ) := by
  simp only [clawEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases x with _ | ⟨i, b⟩
  · simp only [clawBasisVec, clawWalkOp_prodKet,
      walkStep_pow_walkUniform J₁ hr₁ hrm₁ hj₁ t₁, walkStep_pow_walkUniform J₂ hr₂ hrm₂ hj₂ t₂,
      diagPhaseUnitary_none]
  · fin_cases i <;> cases b <;>
    · simp only [clawBasisVec, clawWalkOp_prodKet,
        walkStep_pow_walkUniform J₁ hr₁ hrm₁ hj₁ t₁, walkStep_pow_walkUniform J₂ hr₂ hrm₂ hj₂ t₂,
        walkStep_pow_walkEigPlus J₁ hr₁ hrm₁ hj₁ t₁, walkStep_pow_walkEigMinus J₁ hr₁ hrm₁ hj₁ t₁,
        walkStep_pow_walkEigPlus J₂ hr₂ hrm₂ hj₂ t₂, walkStep_pow_walkEigMinus J₂ hr₂ hrm₂ hj₂ t₂,
        prodKet_smul_left, prodKet_smul_right, smul_smul, diagPhaseUnitary_some_true,
        diagPhaseUnitary_some_false, clawPhases]
      congr 1
      rw [mul_comm (ψ.ofLp _)]
      congr 1
      try rw [← Complex.exp_add]
      congr 1
      push_cast
      ring

/-- **Exact 9D Reduction of Algorithm 2**:
Under the unique-claw promise `HasUniqueClaw J₁ J₂ R j₁ j₂`, for EVERY `(t₁, t₂)` and EVERY `k`,
the Algorithm 2 measurement probability equals `‖⟨g, G^k ψ₀⟩‖²` in the 9D diagonal model. -/
theorem clawSuccessProb_eq_pairedModel (J₁ : Finset α) {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    (hrm₁ : r₁ + 2 ≤ J₁.card) (J₂ : Finset α) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hrm₂ : r₂ + 2 ≤ J₂.card)
    (R : α → α → Prop) [DecidableRel R] {j₁ j₂ : α} (huniq : HasUniqueClaw J₁ J₂ R j₁ j₂)
    (t₁ t₂ k : ℕ) :
    let g := symmMarkedVec (clawMarkedEps J₁.card J₂.card r₁ r₂)
      (clawMarkedC J₁.card J₂.card r₁ r₂)
    let hg : ‖g‖ = 1 := norm_symmMarkedVec _ _ (clawMarked_unit (by omega) (by omega)
      (by omega) (by omega))
    let G := (rankOneReflect g hg).trans
      (diagPhaseUnitary (clawPhases J₁.card J₂.card r₁ r₂ t₁ t₂))
    clawSuccessProb J₁ r₁ J₂ r₂ R
        (((clawIter J₁ (by omega) J₂ (by omega) R t₁ t₂) ^ k) (clawStartState J₁ r₁ J₂ r₂)) =
      ‖@inner ℂ _ _ g ((G ^ k) (pairedStartVec 4))‖ ^ 2 := by
  intro g hg G
  have hj₁ : j₁ ∈ J₁ := huniq.1
  have hj₂ : j₂ ∈ J₂ := huniq.2.1
  let E := clawEmbed J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂
  have hS : clawMarkedSet J₁ r₁ J₂ r₂ R = orbitSet2 J₁ r₁ j₁ ×ˢ orbitSet2 J₂ r₂ j₂ :=
    clawMarkedSet_eq_prod huniq
  have hSne : (clawMarkedSet J₁ r₁ J₂ r₂ R).Nonempty := by
    rw [hS]
    exact Finset.Nonempty.product (orbitSet2_nonempty J₁ hr₁ hrm₁ hj₁)
      (orbitSet2_nonempty J₂ hr₂ hrm₂ hj₂)
  have hEg : E g = finsetUniform (clawMarkedSet J₁ r₁ J₂ r₂ R) := by
    rw [hS, finsetUniform_prod, ← orbitVec2_eq_finsetUniform, ← orbitVec2_eq_finsetUniform]
    exact clawEmbed_marked J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂
  have hphase : ∀ ψ : EuclideanSpace ℂ (PairedIdx 4),
      clawPhaseFlip J₁ r₁ J₂ r₂ R (E ψ) = E (rankOneReflect g hg ψ) := by
    intro ψ
    obtain ⟨c, hc⟩ := clawEmbed_const_on_marked J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂ ψ
    have h1 := phaseFlip_eq_rankOneReflect_of_const (clawMarkedSet J₁ r₁ J₂ r₂ R) hSne (E ψ)
      (fun p hp ↦ hc p (hS ▸ hp))
    have hflip : clawPhaseFlip J₁ r₁ J₂ r₂ R (E ψ) =
        WithLp.toLp 2 fun p ↦ if p ∈ clawMarkedSet J₁ r₁ J₂ r₂ R then -(E ψ).ofLp p
          else (E ψ).ofLp p := by
      ext p; exact clawPhaseFlip_apply J₁ r₁ J₂ r₂ R (E ψ) p
    rw [hflip, h1, rankOneReflect_apply, rankOneReflect_apply, map_sub, map_smul, ← hEg,
      E.inner_map_map]
  have hiter : ∀ m : ℕ,
      ((clawIter J₁ (by omega) J₂ (by omega) R t₁ t₂) ^ m) (clawStartState J₁ r₁ J₂ r₂) =
        E ((G ^ m) (pairedStartVec 4)) := by
    intro m
    induction m with
    | zero =>
      exact (clawEmbed_start J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂).symm
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change clawIter J₁ (by omega) J₂ (by omega) R t₁ t₂
          (((clawIter J₁ (by omega) J₂ (by omega) R t₁ t₂) ^ m) (clawStartState J₁ r₁ J₂ r₂)) =
        E (G ((G ^ m) (pairedStartVec 4)))
      rw [ih, clawIter_apply, hphase, clawWalkOp_clawEmbed]
      rfl
  rw [clawSuccessProb_eq, hiter k]
  obtain ⟨c, hc⟩ := clawEmbed_const_on_marked J₁ hr₁ hrm₁ hj₁ J₂ hr₂ hrm₂ hj₂
    ((G ^ k) (pairedStartVec 4))
  rw [measureProb_eq_norm_inner_sq_of_const (clawMarkedSet J₁ r₁ J₂ r₂ R) hSne _
    (fun p hp ↦ hc p (hS ▸ hp)), ← hEg, E.inner_map_map]

end ClawEmbedding

/-! ### Disproof of literal symmetric Algorithm 2 (`m = n, r₁ = r₂, t₁ = t₂`) & Algorithm 3 -/

section SymmetricDisproof

variable {α : Type*} [DecidableEq α]

/-- **Exact Unconditional Disproof of Literal Symmetric Algorithm 2 & Algorithm 3**:
When `|J₁| = |J₂| = m`, `r₁ = r₂ = r` (`1 ≤ r`, `r + 2 ≤ m`), and both walks take the SAME
step count `t₁ = t₂ = t` (including `t = ⌈(π/4) √r⌉` or `⌈(π/4) √r⌉ + 1` as written in
Algorithms 2 and 3), the eigenphase `φ₃ = t θ - t θ = 0` creates a spurious `+1`-eigenvector
of `(W₁^t ⊗ W₂^t) ∘ R_claw` orthogonal to the marked state, trapping the claw-finding
probability below `(r / m)² / ((1/2)(1 - r / m)² + (r / m)²)` for ALL `t, k : ℕ`. -/
theorem clawWalk_symmetric_prob_le (J₁ J₂ : Finset α) {r : ℕ}
    (hcard : J₁.card = J₂.card) (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J₁.card)
    (R : α → α → Prop) [DecidableRel R] {j₁ j₂ : α} (huniq : HasUniqueClaw J₁ J₂ R j₁ j₂)
    (t k : ℕ) :
    let m : ℝ := (J₁.card : ℝ)
    clawSuccessProb J₁ r J₂ r R
        (((clawIter J₁ (by omega) J₂ (by omega) R t t) ^ k) (clawStartState J₁ r J₂ r)) ≤
      ((r : ℝ) / m) ^ 2 / ((1 / 2) * (1 - (r : ℝ) / m) ^ 2 + ((r : ℝ) / m) ^ 2) := by
  intro m
  have hrm2 : r + 2 ≤ J₂.card := hcard ▸ hrm
  rw [clawSuccessProb_eq_pairedModel J₁ hr1 hrm J₂ hr1 hrm2 R huniq t t k]
  set ε : ℝ := clawMarkedEps J₁.card J₂.card r r
  set c : Fin 4 → ℝ := clawMarkedC J₁.card J₂.card r r
  set g : EuclideanSpace ℂ (PairedIdx 4) := symmMarkedVec ε c
  have hg : ‖g‖ = 1 :=
    norm_symmMarkedVec ε c (clawMarked_unit (by omega) (by omega) (by omega) (by omega))
  set φ : Fin 4 → ℝ := clawPhases J₁.card J₂.card r r t t
  set G := (rankOneReflect g hg).trans (diagPhaseUnitary φ)
  -- Check `ε = r / m`, `2 * (c 3)^2 = (1/2) * (1 - r / m)^2`, and `φ 3 = 0`.
  have hφ3 : φ 3 = 0 := by simp [φ, clawPhases, hcard]
  have hε_eq : ε = (r : ℝ) / m := by
    simp only [ε, clawMarkedEps, ← hcard, m]
    exact Real.mul_self_sqrt (by positivity)
  have hc3_sq : 2 * c 3 ^ 2 = (1 / 2) * (1 - (r : ℝ) / m) ^ 2 := by
    simp only [c, clawMarkedC, ← hcard, m, mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    have hsub : ((J₁.card - r : ℕ) : ℝ) = (J₁.card : ℝ) - r := Nat.cast_sub (by omega)
    have hm0 : (J₁.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : J₁.card ≠ 0)
    rw [hsub]; field_simp [hm0]
  set D : ℝ := Real.sqrt (2 * c 3 ^ 2 + ε ^ 2)
  have hD_pos : 0 < D := by
    refine Real.sqrt_pos.mpr ?_
    have hr_pos : 0 < (r : ℝ) / m := by
      have : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      positivity
    rw [hε_eq]
    nlinarith [sq_nonneg (c 3)]
  have hD_sq : D ^ 2 = 2 * c 3 ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  -- Define the exact `+1`-eigenvector `ζ` of `G` orthogonal to `g`:
  let ζ : EuclideanSpace ℂ (PairedIdx 4) := WithLp.toLp 2 fun x ↦
    match x with
    | none => ((Real.sqrt 2 * c 3 / D : ℝ) : ℂ)
    | some (j, _) => if j = 3 then ((-(ε / (Real.sqrt 2 * D)) : ℝ) : ℂ) else 0
  have hζ_norm : ‖ζ‖ = 1 := by
    have hsq : ‖ζ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [ζ, Fintype.sum_bool, Fin.isValue, Fin.reduceEq, ite_false, ite_true,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, zero_add,
        add_zero, neg_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hD2 : D ^ 2 ≠ 0 := (sq_pos_of_pos hD_pos).ne'
      field_simp [hD2]
      linarith [hD_sq]
    nlinarith [norm_nonneg ζ]
  have hgζ : @inner ℂ _ _ g ζ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Fintype.sum_option,
      Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, g, symmMarkedVec_none,
      symmMarkedVec_some, ζ, Fin.isValue, Fin.reduceEq, ite_false, ite_true, Complex.conj_ofReal,
      zero_mul, add_zero, zero_add]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    exact_mod_cast (by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hs2, hD_pos.ne']
      rw [h2]; ring : Real.sqrt 2 * c 3 / D * ε +
        (-(ε / (Real.sqrt 2 * D)) * c 3 + -(ε / (Real.sqrt 2 * D)) * c 3) = 0)
  have hGζ : G ζ = ζ := by
    have hR : rankOneReflect g hg ζ = ζ := by rw [rankOneReflect_apply, hgζ]; simp
    change diagPhaseUnitary φ (rankOneReflect g hg ζ) = ζ
    rw [hR]
    ext x
    rcases x with _ | ⟨i, b⟩
    · exact diagPhaseUnitary_none φ ζ
    · fin_cases i <;> cases b
      · simp [diagPhaseUnitary_some_false, ζ]
      · simp [diagPhaseUnitary_some_true, ζ]
      · simp [diagPhaseUnitary_some_false, ζ]
      · simp [diagPhaseUnitary_some_true, ζ]
      · simp [diagPhaseUnitary_some_false, ζ]
      · simp [diagPhaseUnitary_some_true, ζ]
      · simp [diagPhaseUnitary_some_false, hφ3]
      · simp [diagPhaseUnitary_some_true, hφ3]
  have hGkζ : (G ^ k) ζ = ζ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change G ((G ^ k) ζ) = ζ
      rw [ih, hGζ]
  -- By unitarity of `G^k`, `⟨ζ, G^k ψ₀⟩ = ⟨ζ, ψ₀⟩`.
  set ψk := (G ^ k) (pairedStartVec 4)
  have hψk_norm : ‖ψk‖ = 1 := by rw [(G ^ k).norm_map, norm_pairedStartVec]
  have hζψk : @inner ℂ _ _ ζ ψk = @inner ℂ _ _ ζ (pairedStartVec 4) := by
    calc
      @inner ℂ _ _ ζ ψk = @inner ℂ _ _ ((G ^ k) ζ) ((G ^ k) (pairedStartVec 4)) := by rw [hGkζ]
      _ = @inner ℂ _ _ ζ (pairedStartVec 4) := (G ^ k).inner_map_map _ _
  have hζψ0_sq : ‖@inner ℂ _ _ ζ (pairedStartVec 4)‖ ^ 2 = 2 * c 3 ^ 2 / D ^ 2 := by
    have hi : @inner ℂ _ _ ζ (pairedStartVec 4) = ((Real.sqrt 2 * c 3 / D : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Fintype.sum_option,
        pairedStartVec_none, pairedStartVec_some, one_mul, zero_mul,
        Finset.sum_const_zero, add_zero, ζ, Complex.conj_ofReal]
    rw [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  -- Bessel / Pythagoras for orthonormal pair `(g, ζ)`: `‖⟨g, ψk⟩‖² + ‖⟨ζ, ψk⟩‖² ≤ ‖ψk‖² = 1`.
  have hbessel : ‖@inner ℂ _ _ g ψk‖ ^ 2 + ‖@inner ℂ _ _ ζ ψk‖ ^ 2 ≤ 1 := by
    set w := ψk - (@inner ℂ _ _ g ψk) • g - (@inner ℂ _ _ ζ ψk) • ζ
    have hw_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    have hi : (@inner ℂ _ _ w w).re = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      exact (by rw [← Complex.ofReal_pow, Complex.ofReal_re] : ((‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2)
    have hg1 : @inner ℂ _ _ g g = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; norm_num
    have hζ1 : @inner ℂ _ _ ζ ζ = 1 := by rw [inner_self_eq_norm_sq_to_K, hζ_norm]; norm_num
    have hψ1 : @inner ℂ _ _ ψk ψk = 1 := by rw [inner_self_eq_norm_sq_to_K, hψk_norm]; norm_num
    have hζg : @inner ℂ _ _ ζ g = 0 := by rw [← inner_conj_symm, hgζ, map_zero]
    have hψg : @inner ℂ _ _ ψk g = star (@inner ℂ _ _ g ψk) := (inner_conj_symm ψk g).symm
    have hψζ : @inner ℂ _ _ ψk ζ = star (@inner ℂ _ _ ζ ψk) := (inner_conj_symm ψk ζ).symm
    have hexp : @inner ℂ _ _ w w = 1 - star (@inner ℂ _ _ g ψk) * (@inner ℂ _ _ g ψk) -
        star (@inner ℂ _ _ ζ ψk) * (@inner ℂ _ _ ζ ψk) := by
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hg1, hζ1, hψ1, hgζ, hζg, hψg, hψζ, mul_zero, mul_one, sub_zero]
      ring
    rw [← hi, hexp] at hw_nn
    have h1 : (star (@inner ℂ _ _ g ψk) * (@inner ℂ _ _ g ψk)).re = ‖@inner ℂ _ _ g ψk‖ ^ 2 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h2 : (star (@inner ℂ _ _ ζ ψk) * (@inner ℂ _ _ ζ ψk)).re = ‖@inner ℂ _ _ ζ ψk‖ ^ 2 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.one_re, h1, h2] at hw_nn
    linarith
  rw [hζψk, hζψ0_sq] at hbessel
  have hsub : 1 - 2 * c 3 ^ 2 / D ^ 2 = ε ^ 2 / (2 * c 3 ^ 2 + ε ^ 2) := by
    rw [hD_sq]
    have hden : 2 * c 3 ^ 2 + ε ^ 2 ≠ 0 := by linarith [hD_sq, sq_pos_of_pos hD_pos]
    field_simp [hden]
    ring
  rw [← hc3_sq, ← hε_eq]
  linarith

/-- Concrete numeric consequence of `clawWalk_symmetric_prob_le` for Algorithm 3 at `u = 9`
(`N = 512`, `r = N^(2/3) = 64`): for ANY equal walk step count `t` and ANY outer iteration count
`k`, the claw-finding success probability is at most `2 / 51 < 1 / 25`. -/
theorem algo3_symmetric_prob_u9_lt {u : ℕ} (hu : u = 9)
    (J₁ J₂ : Finset α) (h1 : J₁.card = 2 ^ u) (h2 : J₂.card = 2 ^ u)
    (R : α → α → Prop) [DecidableRel R] {j₁ j₂ : α} (huniq : HasUniqueClaw J₁ J₂ R j₁ j₂)
    (t k : ℕ) :
    clawSuccessProb J₁ 64 J₂ 64 R
        (((clawIter J₁ (by subst hu; omega) J₂ (by subst hu; omega) R t t) ^ k)
          (clawStartState J₁ 64 J₂ 64)) < 1 / 25 := by
  subst hu
  have hle := clawWalk_symmetric_prob_le J₁ J₂ (r := 64) (h1.trans h2.symm) (by norm_num) (by omega)
    R huniq t k
  have hm : (J₁.card : ℝ) = 512 := by exact_mod_cast h1
  rw [hm] at hle
  norm_num at hle
  linarith

end SymmetricDisproof

/-! ### Sharp Repair of Theorem 1 (`\label{thm2}`) Across All Three Regimes -/

section RepairedTheorem1

variable {α : Type*} [DecidableEq α]

private theorem sin_sq_half_ge_quarter_of_mem {θ : ℝ}
    (h1 : Real.pi / 3 ≤ θ) (h2 : θ ≤ 5 * Real.pi / 3) :
    (1 / 4 : ℝ) ≤ Real.sin (θ / 2) ^ 2 := by
  have hpi6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hsin_ge : 1 / 2 ≤ Real.sin (θ / 2) := by
    by_cases hmid : θ / 2 ≤ Real.pi / 2
    · rw [← hpi6]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid (by linarith)
    · rw [← hpi6, ← Real.sin_pi_sub (θ / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
  nlinarith

private theorem sin_sq_half_ge_quarter_of_neg_mem {θ : ℝ}
    (h1 : Real.pi / 3 ≤ -θ) (h2 : -θ ≤ 5 * Real.pi / 3) :
    (1 / 4 : ℝ) ≤ Real.sin (θ / 2) ^ 2 := by
  have h := sin_sq_half_ge_quarter_of_mem h1 h2
  rw [neg_div, Real.sin_neg, neg_sq] at h
  exact h

private theorem balanced_amp_ge_third {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 20) :
    (1 / 3 : ℝ) ≤
      Real.sqrt (1 / 4) * Real.sqrt (1 - ε ^ 2) / (1 + 2 * ε ^ 2 / (1 / 4)) -
        Real.sqrt (2 * ε ^ 2 / (1 / 4)) := by
  have hs4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsq1 : (99 / 100 : ℝ) ≤ Real.sqrt (1 - ε ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsq2 : Real.sqrt (2 * ε ^ 2 / (1 / 4)) ≤ 1 / 7 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    nlinarith
  have hden_le : 1 + 2 * ε ^ 2 / (1 / 4) ≤ 51 / 50 := by nlinarith
  have hfrac : (48 / 100 : ℝ) ≤ (1 / 2) * Real.sqrt (1 - ε ^ 2) /
      (1 + 2 * ε ^ 2 / (1 / 4)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [hs4]
  linarith

private theorem balanced_query_bound {L : ℝ} {m n r t₁ t₂ K : ℕ}
    (hL_ge : (100 : ℝ) ≤ L) (hL3 : L ^ 3 = ((m * n : ℕ) : ℝ))
    (hr_le_half : (r : ℝ) ≤ L / 2) (hr_gt : L / 2 - 1 < (r : ℝ))
    (hr1 : 1 ≤ r) (hrm1 : r + 2 ≤ m) (hrm2 : r + 2 ≤ n)
    (ht1_fl : (t₁ : ℝ) ≤ Real.pi / (2 * walkAngle m r) + 1 / 2)
    (ht2_fl : (t₂ : ℝ) ≤ Real.pi / walkAngle n r + 1 / 2)
    (hK_le : (K : ℝ) ≤
      Real.pi / (4 * Real.sqrt (1 / 4) * ((r : ℝ) / Real.sqrt ((m * n : ℕ) : ℝ)))) :
    (clawQueryCount r r t₁ t₂ K : ℝ) ≤ 35 * L := by
  have hmn_pos : (0 : ℝ) < (m * n : ℕ) := by nlinarith [hL3, sq_nonneg L]
  have hθ₁_pos : 0 < walkAngle m r := walkAngle_pos hr1 hrm1
  have hθ₂_pos : 0 < walkAngle n r := walkAngle_pos hr1 hrm2
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hK_bound : (K : ℝ) ≤ Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (2 * (r : ℝ)) := by
    have hs4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hs4] at hK_le
    have hdiv : Real.pi / (4 * (1 / 2) * ((r : ℝ) / Real.sqrt ((m * n : ℕ) : ℝ))) =
        Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (2 * (r : ℝ)) := by
      field_simp [hrp.ne', (Real.sqrt_pos.mpr hmn_pos).ne']; norm_num
    linarith
  have ht1_le : (t₁ : ℝ) ≤ Real.pi / 4 * Real.sqrt ((r + 1 : ℕ) : ℝ) + 1 / 2 := by
    have hge := walkAngle_ge_two_div_sqrt hr1 hrm1
    have h1 : Real.pi / (2 * walkAngle m r) ≤ Real.pi / 4 * Real.sqrt ((r + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hsr : (0 : ℝ) < Real.sqrt ((r + 1 : ℕ) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hge
        (by positivity : (0 : ℝ) ≤ Real.pi / 2 * Real.sqrt ((r + 1 : ℕ) : ℝ))
      have hcan : Real.pi / 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) *
          (2 / Real.sqrt ((r + 1 : ℕ) : ℝ)) = Real.pi := by field_simp [hsr.ne']
      nlinarith [Real.pi_pos]
    linarith
  have ht2_le : (t₂ : ℝ) ≤ Real.pi / 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) + 1 / 2 := by
    have hge := walkAngle_ge_two_div_sqrt hr1 hrm2
    have h1 : Real.pi / walkAngle n r ≤ Real.pi / 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hθ₂_pos]
      have hsr : (0 : ℝ) < Real.sqrt ((r + 1 : ℕ) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hge
        (by positivity : (0 : ℝ) ≤ Real.pi / 2 * Real.sqrt ((r + 1 : ℕ) : ℝ))
      have hcan : Real.pi / 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) *
          (2 / Real.sqrt ((r + 1 : ℕ) : ℝ)) = Real.pi := by field_simp [hsr.ne']
      nlinarith [Real.pi_pos]
    linarith
  have hpi_le : Real.pi < 4 := Real.pi_lt_four
  have hr_lb : (49 / 100 : ℝ) * L ≤ (r : ℝ) := by linarith
  have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (51 / 100 : ℝ) * L := by push_cast; linarith
  have hsr_le : Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ Real.sqrt ((51 / 100 : ℝ) * L) :=
    Real.sqrt_le_sqrt hr1_le
  have hstep_le : (2 * (t₁ : ℝ) + 2 * (t₂ : ℝ)) ≤ 5 * Real.sqrt L := by
    have h1 : 2 * (t₁ : ℝ) + 2 * (t₂ : ℝ) ≤
        (3 * Real.pi / 2) * Real.sqrt ((r + 1 : ℕ) : ℝ) + 2 := by linarith
    have h2 : Real.sqrt ((51 / 100 : ℝ) * L) ≤ (3 / 4 : ℝ) * Real.sqrt L := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt (51 / 100 : ℝ) ≤ 3 / 4 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [Real.sqrt_nonneg L]
    have h3 : (2 : ℝ) ≤ (1 / 5 : ℝ) * Real.sqrt L := by
      have : (10 : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have h4 : (3 * Real.pi / 2) * Real.sqrt ((r + 1 : ℕ) : ℝ) ≤
        6 * ((3 / 4 : ℝ) * Real.sqrt L) :=
      mul_le_mul (by linarith) (le_trans hsr_le h2) (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hK_L : (K : ℝ) ≤ (4 / 0.98) * Real.sqrt L := by
    have hsqrt_mn : Real.sqrt ((m * n : ℕ) : ℝ) = L * Real.sqrt L := by
      rw [← hL3, show L ^ 3 = L ^ 2 * L by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)]
    rw [hsqrt_mn] at hK_bound
    have h1 : Real.pi * (L * Real.sqrt L) / (2 * (r : ℝ)) ≤
        4 * (L * Real.sqrt L) / (2 * ((49 / 100 : ℝ) * L)) := by
      gcongr
    have h2 : 4 * (L * Real.sqrt L) / (2 * ((49 / 100 : ℝ) * L)) =
        (4 / 0.98) * Real.sqrt L := by
      field_simp [(by linarith : (0 : ℝ) < L).ne']
      ring
    linarith
  simp only [clawQueryCount_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hprod : (K : ℝ) * (2 * (t₁ : ℝ) + 2 * (t₂ : ℝ)) ≤ 21 * L := by
    have h1 : (K : ℝ) * (2 * (t₁ : ℝ) + 2 * (t₂ : ℝ)) ≤
        ((4 / 0.98) * Real.sqrt L) * (5 * Real.sqrt L) :=
      mul_le_mul hK_L hstep_le (by positivity) (by positivity)
    have h2 : ((4 / 0.98) * Real.sqrt L) * (5 * Real.sqrt L) =
        (20 / 0.98) * L := by
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
      calc _ = (20 / 0.98) * (Real.sqrt L * Real.sqrt L) := by ring
        _ = _ := by rw [hsq]
    linarith
  linarith

/-- **Repaired Theorem 1 (`\label{thm2}`), Balanced Regime (`√n ≤ m ≤ n²`)**:
For `J₁, J₂` with `m = |J₁|`, `n = |J₂|`, `n ≤ m²`, `m ≤ n²`, and `100³ ≤ m n`, choosing
`r = ⌊(m n)^{1/3} / 2⌋₊` and asymmetric walk lengths
`t₁ = ⌊π / (2 θ₁) + 1/2⌋₊`, `t₂ = ⌊π / θ₂ + 1/2⌋₊`, there exists an outer iteration count `K`
such that the repaired Algorithm 2 achieves claw-finding success probability at least `1 / 9`
using at most `35 * (m n)^{1/3}` oracle queries. -/
theorem repaired_claw_finding_balanced (J₁ J₂ : Finset α)
    (hm_lo : J₂.card ≤ J₁.card ^ 2) (hm_hi : J₁.card ≤ J₂.card ^ 2)
    (hsize : 100 ^ 3 ≤ J₁.card * J₂.card)
    (R : α → α → Prop) [DecidableRel R] {j₁ j₂ : α} (huniq : HasUniqueClaw J₁ J₂ R j₁ j₂) :
    let m := J₁.card
    let n := J₂.card
    let r := ⌊((m * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊
    let t₁ := ⌊Real.pi / (2 * walkAngle m r) + 1 / 2⌋₊
    let t₂ := ⌊Real.pi / walkAngle n r + 1 / 2⌋₊
    ∃ (hr₁ : r < m) (hr₂ : r < n) (K : ℕ),
      (1 / 9 : ℝ) ≤ clawSuccessProb J₁ r J₂ r R
        (((clawIter J₁ hr₁ J₂ hr₂ R t₁ t₂) ^ K) (clawStartState J₁ r J₂ r)) ∧
      (clawQueryCount r r t₁ t₂ K : ℝ) ≤ 35 * ((m * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  intro m n r t₁ t₂
  set L : ℝ := ((m * n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  have hmn_ge : (100 : ℝ) ^ 3 ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hsize
  have hL_ge : (100 : ℝ) ≤ L := by
    have h1 : ((100 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = 100 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hmn_ge)
      (by norm_num)
  have hL3 : L ^ 3 = ((m * n : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast L 3]
    simp only [L, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hL_le_m : L ≤ m := by
    have hmn_le_m3 : ((m * n : ℕ) : ℝ) ≤ (m : ℝ) ^ 3 := by
      have : m * n ≤ m ^ 3 := by nlinarith [hm_lo]
      exact_mod_cast this
    by_contra hlt
    push Not at hlt
    have : (m : ℝ) ^ 3 < L ^ 3 := pow_lt_pow_left₀ hlt (Nat.cast_nonneg m) (by norm_num)
    linarith [hL3]
  have hL_le_n : L ≤ n := by
    have hmn_le_n3 : ((m * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : m * n ≤ n ^ 3 := by nlinarith [hm_hi]
      exact_mod_cast this
    by_contra hlt
    push Not at hlt
    have : (n : ℝ) ^ 3 < L ^ 3 := pow_lt_pow_left₀ hlt (Nat.cast_nonneg n) (by norm_num)
    linarith [hL3]
  have hr_le_half : (r : ℝ) ≤ L / 2 := Nat.floor_le (by linarith)
  have hr_gt : L / 2 - 1 < (r : ℝ) := by linarith [Nat.lt_floor_add_one (L / 2)]
  have hr_ge50 : 50 ≤ r := Nat.le_floor (by linarith)
  have hr_ge32 : 32 ≤ r := by omega
  have h2r_m : 2 * r ≤ m := by
    have : (2 * r : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have h2r_n : 2 * r ≤ n := by
    have : (2 * r : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hr1 : 1 ≤ r := by omega
  have hrm1 : r + 2 ≤ m := by omega
  have hrm2 : r + 2 ≤ n := by omega
  have hθ₁_pos : 0 < walkAngle m r := walkAngle_pos hr1 hrm1
  have hθ₂_pos : 0 < walkAngle n r := walkAngle_pos hr1 hrm2
  have hθ₁_le : walkAngle m r ≤ Real.pi / 6 := walkAngle_le_pi_div_six hr_ge32 h2r_m
  have hθ₂_le : walkAngle n r ≤ Real.pi / 6 := walkAngle_le_pi_div_six hr_ge32 h2r_n
  -- Phase window bounds: `t₁ θ₁ ∈ [5π/12, 7π/12]` and `t₂ θ₂ ∈ [11π/12, 13π/12]`.
  have hα_lo : 5 * Real.pi / 12 ≤ (t₁ : ℝ) * walkAngle m r := by
    have hfl : Real.pi / (2 * walkAngle m r) - 1 / 2 < (t₁ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.pi / (2 * walkAngle m r) + 1 / 2)]
    have hmul : (Real.pi / (2 * walkAngle m r) - 1 / 2) * walkAngle m r <
        (t₁ : ℝ) * walkAngle m r :=
      mul_lt_mul_of_pos_right hfl hθ₁_pos
    have hsimp : (Real.pi / (2 * walkAngle m r) - 1 / 2) * walkAngle m r =
        Real.pi / 2 - walkAngle m r / 2 := by
      field_simp [hθ₁_pos.ne']
    linarith
  have hα_hi : (t₁ : ℝ) * walkAngle m r ≤ 7 * Real.pi / 12 := by
    have hfl : (t₁ : ℝ) ≤ Real.pi / (2 * walkAngle m r) + 1 / 2 := Nat.floor_le (by positivity)
    have hmul : (t₁ : ℝ) * walkAngle m r ≤
        (Real.pi / (2 * walkAngle m r) + 1 / 2) * walkAngle m r :=
      mul_le_mul_of_nonneg_right hfl hθ₁_pos.le
    have hsimp : (Real.pi / (2 * walkAngle m r) + 1 / 2) * walkAngle m r =
        Real.pi / 2 + walkAngle m r / 2 := by
      field_simp [hθ₁_pos.ne']
    linarith
  have hβ_lo : 11 * Real.pi / 12 ≤ (t₂ : ℝ) * walkAngle n r := by
    have hfl : Real.pi / walkAngle n r - 1 / 2 < (t₂ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.pi / walkAngle n r + 1 / 2)]
    have hmul : (Real.pi / walkAngle n r - 1 / 2) * walkAngle n r <
        (t₂ : ℝ) * walkAngle n r :=
      mul_lt_mul_of_pos_right hfl hθ₂_pos
    have hsimp : (Real.pi / walkAngle n r - 1 / 2) * walkAngle n r =
        Real.pi - walkAngle n r / 2 := by
      field_simp [hθ₂_pos.ne']
    linarith
  have hβ_hi : (t₂ : ℝ) * walkAngle n r ≤ 13 * Real.pi / 12 := by
    have hfl : (t₂ : ℝ) ≤ Real.pi / walkAngle n r + 1 / 2 := Nat.floor_le (by positivity)
    have hmul : (t₂ : ℝ) * walkAngle n r ≤
        (Real.pi / walkAngle n r + 1 / 2) * walkAngle n r :=
      mul_le_mul_of_nonneg_right hfl hθ₂_pos.le
    have hsimp : (Real.pi / walkAngle n r + 1 / 2) * walkAngle n r =
        Real.pi + walkAngle n r / 2 := by
      field_simp [hθ₂_pos.ne']
    linarith
  -- Check spectral gap `γ = 1/4` for all four phases `φ 0..3`:
  have hgap : ∀ j : Fin 4, (1 / 4 : ℝ) ≤ Real.sin (clawPhases m n r r t₁ t₂ j / 2) ^ 2 := by
    intro j
    fin_cases j <;> simp only [clawPhases]
    · exact sin_sq_half_ge_quarter_of_mem (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    · exact sin_sq_half_ge_quarter_of_mem (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    · exact sin_sq_half_ge_quarter_of_mem (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    · exact sin_sq_half_ge_quarter_of_neg_mem
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  -- Check `ε = r / √(mn) ∈ (0, 1/20]`:
  set ε : ℝ := clawMarkedEps m n r r
  have hmn_pos : (0 : ℝ) < (m * n : ℕ) := by linarith
  have hε_eq : ε = (r : ℝ) / Real.sqrt ((m * n : ℕ) : ℝ) := by
    simp only [ε, clawMarkedEps]
    rw [← Real.sqrt_mul (by positivity)]
    have hrew : (r : ℝ) / m * ((r : ℝ) / n) = (r : ℝ) ^ 2 / ((m * n : ℕ) : ℝ) := by
      push_cast; ring
    rw [hrew, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg r)]
  have hε_pos : 0 < ε := by
    rw [hε_eq]
    have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    positivity
  have hε_le : ε ≤ 1 / 20 := by
    rw [hε_eq, div_le_iff₀ (Real.sqrt_pos.mpr hmn_pos)]
    have hsq : (20 * (r : ℝ)) ^ 2 ≤ ((m * n : ℕ) : ℝ) := by
      have h1 : 20 * (r : ℝ) ≤ 10 * L := by linarith
      have h2 : (10 * L) ^ 2 = 100 * L ^ 2 := by ring
      have h3 : 100 * L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
      nlinarith [hL3, h1, h2, h3]
    have h4 : 20 * (r : ℝ) ≤ Real.sqrt ((m * n : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  have hε_small : ε ^ 2 ≤ (1 / 4 : ℝ) / 2 := by nlinarith
  have hunit := clawMarked_unit (m := m) (n := n) (r₁ := r) (r₂ := r)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨K, hK_le, hamp⟩ := spectral_walk_success_lower_bound
    (clawPhases m n r r t₁ t₂) ε (clawMarkedC m n r r) (γ := 1 / 4)
    (by norm_num) (by norm_num) hgap hε_pos hε_small hunit
  refine ⟨by omega, by omega, K, ?_, ?_⟩
  · rw [clawSuccessProb_eq_pairedModel J₁ hr1 hrm1 J₂ hr1 hrm2 R huniq t₁ t₂ K]
    have hamp3 : (1 / 3 : ℝ) ≤ ‖@inner ℂ _ _ (symmMarkedVec ε (clawMarkedC m n r r))
        ((((rankOneReflect _ _).trans
          (diagPhaseUnitary (clawPhases m n r r t₁ t₂))) ^ K) (pairedStartVec 4))‖ :=
      le_trans (balanced_amp_ge_third hε_pos hε_le) hamp
    have hsq : (1 / 3 : ℝ) ^ 2 ≤ ‖@inner ℂ _ _ (symmMarkedVec ε (clawMarkedC m n r r))
        ((((rankOneReflect _ _).trans
          (diagPhaseUnitary (clawPhases m n r r t₁ t₂))) ^ K) (pairedStartVec 4))‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hamp3 2
    linarith [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
  · rw [hε_eq] at hK_le
    exact balanced_query_bound hL_ge hL3 hr_le_half hr_gt hr1 hrm1 hrm2
      (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) hK_le

/-- **Repaired Theorem 1 (`\label{thm2}`), Small-Left Regime (`m ≤ √n`, `n ≥ 2`)**:
Classically querying all `m` elements of `J₁` (`m ≤ √n` queries) and running Grover's algorithm
(`Cslib.Quantum.grover_success`) on `J₂` finds the unique claw with probability at least
`1 - 1 / n ≥ 1 / 2` in at most `(1 + π / 4) * √n = O(√n)` total queries. -/
theorem repaired_claw_finding_small_left {m n : ℕ} (hmn : (m : ℝ) ≤ Real.sqrt n) (hn : 2 ≤ n)
    (j₂ : Fin n) :
    let T_grover := ⌊Real.pi / (4 * groverAngle n)⌋₊
    let totalQueries := m + T_grover
    (1 / 2 : ℝ) ≤ regProb (run (grover n) (uniform n) (marked j₂) T_grover) j₂ ∧
      (totalQueries : ℝ) ≤ (1 + Real.pi / 4) * Real.sqrt n := by
  intro T_grover totalQueries
  have h := grover_success hn j₂
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  refine ⟨by linarith [h.1], ?_⟩
  simp only [totalQueries, Nat.cast_add]
  linarith [h.2, hmn]

/-- **Repaired Theorem 1 (`\label{thm2}`), Small-Right Regime (`m > n²`, `m ≥ 2`)**:
Symmetrically querying all `n` elements of `J₂` (`n < √m` queries) and running Grover's algorithm
on `J₁` finds the unique claw with probability at least `1 - 1 / m ≥ 1 / 2` in at most
`(1 + π / 4) * √m = O(√m)` total queries. -/
theorem repaired_claw_finding_small_right {m n : ℕ} (hmn : n ^ 2 < m) (hm : 2 ≤ m)
    (j₁ : Fin m) :
    let T_grover := ⌊Real.pi / (4 * groverAngle m)⌋₊
    let totalQueries := n + T_grover
    (1 / 2 : ℝ) ≤ regProb (run (grover m) (uniform m) (marked j₁) T_grover) j₁ ∧
      (totalQueries : ℝ) ≤ (1 + Real.pi / 4) * Real.sqrt m := by
  have hn_le : (n : ℝ) ≤ Real.sqrt m := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast hmn.le
  exact repaired_claw_finding_small_left hn_le hm j₁

end RepairedTheorem1

/-! ### Section 3: Multi-Equation Reduction and Repaired Algorithm 3 (`\label{algo3}`) -/

section MultiEquationClaw

/-- **Algorithm 3 Step 1 Equivalence**:
`(x₁, x₂)` is a multi-equation claw of `f₀, ..., f_{w-1}` and `g₀, ..., g_{w-1}` iff it is a
single-equation claw of their serial concatenations `concatBitStringFn f` and
`concatBitStringFn g`. -/
theorem isMultiClaw_iff_concat_isClaw {u v w : ℕ}
    (f g : Fin w → Cslib.BitString u → Cslib.BitString v) (x₁ x₂ : Cslib.BitString u) :
    IsMultiClaw f g x₁ x₂ ↔ IsClaw (concatBitStringFn f) (concatBitStringFn g) x₁ x₂ := by
  rw [isMultiClaw_iff, isClaw_iff]
  constructor
  · intro h
    funext k
    simp only [concatBitStringFn_apply]
    exact congrFun (h ((finProdFinEquiv (m := v) (n := w)).symm k).2)
      ((finProdFinEquiv (m := v) (n := w)).symm k).1
  · intro h i
    funext b
    have hk := congrFun h (finProdFinEquiv (b, i))
    simpa [concatBitStringFn_apply, Equiv.symm_apply_apply] using hk

/-- Embedding `BitString u` into `leftDomain u` (`c = 0`) and `rightDomain u` (`c = 1`). -/
def embedLeftIndex {u : ℕ} (x : Cslib.BitString u) : Fin (2 ^ (u + 1)) :=
  Cslib.BitString.equivFin (u + 1) (Fin.snoc x false)

/-- Embedding `BitString u` into `rightDomain u` (`c = 1`). -/
def embedRightIndex {u : ℕ} (x : Cslib.BitString u) : Fin (2 ^ (u + 1)) :=
  Cslib.BitString.equivFin (u + 1) (Fin.snoc x true)

theorem embedLeftIndex_mem {u : ℕ} (x : Cslib.BitString u) :
    embedLeftIndex x ∈ leftDomain u := by
  rw [mem_leftDomain_iff]
  simp only [embedLeftIndex, Cslib.BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last,
    Bool.toNat_false, zero_mul, add_zero]
  exact (Cslib.BitString.equivFin u x).isLt

theorem embedRightIndex_mem {u : ℕ} (x : Cslib.BitString u) :
    embedRightIndex x ∈ rightDomain u := by
  rw [mem_rightDomain_iff]
  simp only [embedRightIndex, Cslib.BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last,
    Bool.toNat_true, one_mul]
  omega

theorem combinedFinFn_embedLeft {u v w : ℕ}
    (f g : Fin w → Cslib.BitString u → Cslib.BitString v) (x : Cslib.BitString u) :
    combinedFinFn f g (embedLeftIndex x) = concatBitStringFn f x := by
  simp [combinedFinFn_apply, embedLeftIndex, Equiv.symm_apply_apply, combinedBitStringFn_apply]

theorem combinedFinFn_embedRight {u v w : ℕ}
    (f g : Fin w → Cslib.BitString u → Cslib.BitString v) (x : Cslib.BitString u) :
    combinedFinFn f g (embedRightIndex x) = concatBitStringFn g x := by
  simp [combinedFinFn_apply, embedRightIndex, Equiv.symm_apply_apply, combinedBitStringFn_apply]

/-- **Algorithm 3 Step 2 Equivalence (Section 3, eq. (3))**:
`(x₁, x₂)` is a multi-equation claw of `(f, g)` iff `(embedLeftIndex x₁, embedRightIndex x₂)` is
a disjoint-domain claw of `combinedFinFn f g` on `leftDomain u × rightDomain u`. -/
theorem isMultiClaw_iff_combined_isClaw {u v w : ℕ}
    (f g : Fin w → Cslib.BitString u → Cslib.BitString v) (x₁ x₂ : Cslib.BitString u) :
    IsMultiClaw f g x₁ x₂ ↔
      combinedFinFn f g (embedLeftIndex x₁) = combinedFinFn f g (embedRightIndex x₂) := by
  rw [combinedFinFn_embedLeft, combinedFinFn_embedRight, isMultiClaw_iff_concat_isClaw, isClaw_iff]

/-- **Repaired Algorithm 3 (`\label{algo3}`) Correctness and `O(N^{2/3})` Query Complexity**:
For any `u ≥ 10` (`N = 2^u ≥ 1024`) and any `f, g : Fin w → BitString u → BitString v` admitting
a unique multi-equation claw `(x₁*, x₂*)`, running the repaired asymmetric two-walk algorithm on
the disjoint domains `leftDomain u` and `rightDomain u` (each of size `N = 2^u`) with
`r = ⌊N^{2/3} / 2⌋₊` finds the unique claw with probability at least `1 / 9` in at most
`35 * (2^u)^{2/3} = 35 * N^{2/3}` oracle queries. -/
theorem repaired_algo3_correctness {u v w : ℕ} (hu : 10 ≤ u)
    (f g : Fin w → Cslib.BitString u → Cslib.BitString v)
    (x₁ x₂ : Cslib.BitString u)
    (hclaw : IsMultiClaw f g x₁ x₂)
    (huniq : ∀ y₁ y₂ : Cslib.BitString u, IsMultiClaw f g y₁ y₂ → y₁ = x₁ ∧ y₂ = x₂) :
    let J₁ := leftDomain u
    let J₂ := rightDomain u
    let R : Fin (2 ^ (u + 1)) → Fin (2 ^ (u + 1)) → Prop :=
      fun a b ↦ combinedFinFn f g a = combinedFinFn f g b
    let N := 2 ^ u
    let r := ⌊((N * N : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊
    let t₁ := ⌊Real.pi / (2 * walkAngle N r) + 1 / 2⌋₊
    let t₂ := ⌊Real.pi / walkAngle N r + 1 / 2⌋₊
    ∃ (hr₁ : r < J₁.card) (hr₂ : r < J₂.card) (K : ℕ),
      (1 / 9 : ℝ) ≤ clawSuccessProb J₁ r J₂ r R
        (((clawIter J₁ hr₁ J₂ hr₂ R t₁ t₂) ^ K) (clawStartState J₁ r J₂ r)) ∧
      (clawQueryCount r r t₁ t₂ K : ℝ) ≤ 35 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  intro J₁ J₂ R N r t₁ t₂
  have hc1 : J₁.card = N := card_leftDomain u
  have hc2 : J₂.card = N := card_rightDomain u
  have hN_ge : 1024 ≤ N := by
    have : 2 ^ 10 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
    simpa [N] using this
  have hhas : HasUniqueClaw J₁ J₂ R (embedLeftIndex x₁) (embedRightIndex x₂) := by
    refine ⟨embedLeftIndex_mem x₁, embedRightIndex_mem x₂,
      (isMultiClaw_iff_combined_isClaw f g x₁ x₂).mp hclaw, ?_⟩
    intro a ha b hb hab
    -- Recover bit strings from `a ∈ leftDomain u` and `b ∈ rightDomain u`.
    let xa : Cslib.BitString (u + 1) := (Cslib.BitString.equivFin (u + 1)).symm a
    let xb : Cslib.BitString (u + 1) := (Cslib.BitString.equivFin (u + 1)).symm b
    have hxa_last : xa (Fin.last u) = false := by
      have hva : a.val < 2 ^ u := (mem_leftDomain_iff a).mp ha
      have hval := Cslib.BitString.val_equivFin_succ xa
      have ha_eq : Cslib.BitString.equivFin (u + 1) xa = a := Equiv.apply_symm_apply _ a
      rw [ha_eq] at hval
      cases hbit : xa (Fin.last u)
      · rfl
      · rw [hbit, Bool.toNat_true, one_mul] at hval; omega
    have hxb_last : xb (Fin.last u) = true := by
      have hvb : 2 ^ u ≤ b.val := (mem_rightDomain_iff b).mp hb
      have hval := Cslib.BitString.val_equivFin_succ xb
      have hb_eq : Cslib.BitString.equivFin (u + 1) xb = b := Equiv.apply_symm_apply _ b
      rw [hb_eq] at hval
      cases hbit : xb (Fin.last u)
      · rw [hbit, Bool.toNat_false, zero_mul, add_zero] at hval
        have := (Cslib.BitString.equivFin u (Fin.init xb)).isLt
        omega
      · rfl
    have ha_snoc : a = embedLeftIndex (Fin.init xa) := by
      have hsnoc : Fin.snoc (Fin.init xa) false = xa := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [hxa_last]
        · intro j; simp [Fin.init]
      simp [embedLeftIndex, hsnoc, xa]
    have hb_snoc : b = embedRightIndex (Fin.init xb) := by
      have hsnoc : Fin.snoc (Fin.init xb) true = xb := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [hxb_last]
        · intro j; simp [Fin.init]
      simp [embedRightIndex, hsnoc, xb]
    rw [ha_snoc, hb_snoc] at hab ⊢
    obtain ⟨hy1, hy2⟩ := huniq (Fin.init xa) (Fin.init xb)
      ((isMultiClaw_iff_combined_isClaw f g _ _).mpr hab)
    rw [hy1, hy2]
    exact ⟨rfl, rfl⟩
  have hbal := repaired_claw_finding_balanced J₁ J₂
    (by rw [hc1, hc2]; nlinarith)
    (by rw [hc1, hc2]; nlinarith)
    (by rw [hc1, hc2]; nlinarith)
    R hhas
  have hpow : ((N * N : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Nat.cast_mul, ← sq, ← Real.rpow_natCast (N : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1; norm_num
  have hr_eq : ⌊((J₁.card * J₂.card : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊ = r := by rw [hc1, hc2]
  have ht1_eq : ⌊Real.pi / (2 * walkAngle J₁.card r) + 1 / 2⌋₊ = t₁ := by rw [hc1]
  have ht2_eq : ⌊Real.pi / walkAngle J₂.card r + 1 / 2⌋₊ = t₂ := by rw [hc2]
  have hrhs : (35 : ℝ) * ((J₁.card * J₂.card : ℕ) : ℝ) ^ ((1 : ℝ) / 3) =
      35 * (N : ℝ) ^ ((2 : ℝ) / 3) := by rw [hc1, hc2, hpow]
  obtain ⟨hr₁, hr₂, K, hprob, hq⟩ := hbal
  generalize hreq : ⌊((J₁.card * J₂.card : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊ = r0 at hr₁ hr₂ hprob hq
  have hr0 : r0 = r := hreq.symm.trans hr_eq
  subst hr0
  rw [ht1_eq, ht2_eq] at hprob hq
  rw [hrhs] at hq
  exact ⟨hr₁, hr₂, K, hprob, hq⟩

/-- Non-degenerate joint-hypothesis witness showing that the hypotheses of
`repaired_algo3_correctness` (and hence `repaired_claw_finding_balanced` and `HasUniqueClaw`)
are jointly inhabited on genuine `10`-bit multi-equation instances (`N = 1024`, `w = 2`) with
distinct nonzero claw components `x₁ ≠ x₂`. -/
theorem repaired_algo3_nondegenerate_witness :
    ∃ (f g : Fin 2 → Cslib.BitString 10 → Cslib.BitString 12)
      (x₁ x₂ : Cslib.BitString 10),
      x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₁ ≠ x₂ ∧
      IsMultiClaw f g x₁ x₂ ∧
      (∀ y₁ y₂, IsMultiClaw f g y₁ y₂ → y₁ = x₁ ∧ y₂ = x₂) ∧
      ∃ (hr₁ : ⌊(((2 ^ 10) * (2 ^ 10) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊ < (leftDomain 10).card)
        (hr₂ : ⌊(((2 ^ 10) * (2 ^ 10) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊ < (rightDomain 10).card)
        (K : ℕ),
        let r := ⌊(((2 ^ 10) * (2 ^ 10) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊
        let t₁ := ⌊Real.pi / (2 * walkAngle (2 ^ 10) r) + 1 / 2⌋₊
        let t₂ := ⌊Real.pi / walkAngle (2 ^ 10) r + 1 / 2⌋₊
        let R : Fin (2 ^ 11) → Fin (2 ^ 11) → Prop :=
          fun a b ↦ combinedFinFn f g a = combinedFinFn f g b
        (1 / 9 : ℝ) ≤ clawSuccessProb (leftDomain 10) r (rightDomain 10) r R
          (((clawIter (leftDomain 10) hr₁ (rightDomain 10) hr₂ R t₁ t₂) ^ K)
            (clawStartState (leftDomain 10) r (rightDomain 10) r)) ∧
        (clawQueryCount r r t₁ t₂ K : ℝ) ≤ 35 * ((2 ^ 10 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
  let x₁ : Cslib.BitString 10 := fun i ↦ decide (i.val = 0)
  let x₂ : Cslib.BitString 10 := fun i ↦ decide (i.val = 1)
  let target : Cslib.BitString 12 := Fin.snoc (Fin.snoc x₁ false) false
  let f : Fin 2 → Cslib.BitString 10 → Cslib.BitString 12 :=
    fun _ x ↦ if x = x₁ then target else Fin.snoc (Fin.snoc x true) false
  let g : Fin 2 → Cslib.BitString 10 → Cslib.BitString 12 :=
    fun _ y ↦ if y = x₂ then target else Fin.snoc (Fin.snoc y false) true
  have hx1 : x₁ ≠ 0 := by intro h; have := congrFun h 0; simp [x₁] at this
  have hx2 : x₂ ≠ 0 := by intro h; have := congrFun h 1; simp [x₂] at this
  have hne : x₁ ≠ x₂ := by intro h; have := congrFun h 0; simp [x₁, x₂] at this
  have hclaw : IsMultiClaw f g x₁ x₂ := by
    rw [isMultiClaw_iff]; intro _; simp [f, g]
  have huniq : ∀ y₁ y₂, IsMultiClaw f g y₁ y₂ → y₁ = x₁ ∧ y₂ = x₂ := by
    intro y₁ y₂ hy
    rw [isMultiClaw_iff] at hy
    have h0 := hy 0
    by_cases h1 : y₁ = x₁ <;> by_cases h2 : y₂ = x₂
    · exact ⟨h1, h2⟩
    · simp only [f, g, h1, h2, ite_true, ite_false] at h0
      have hb := congrFun h0 (Fin.last 11)
      dsimp only [target] at hb
      rw [Fin.snoc_last, Fin.snoc_last] at hb
      cases hb
    · simp only [f, g, h1, h2, ite_true, ite_false] at h0
      have hb := congrFun h0 (Fin.castSucc (Fin.last 10))
      dsimp only [target] at hb
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last] at hb
      cases hb
    · simp only [f, g, h1, h2, ite_false] at h0
      have hb := congrFun h0 (Fin.last 11)
      rw [Fin.snoc_last, Fin.snoc_last] at hb
      cases hb
  exact ⟨f, g, x₁, x₂, hx1, hx2, hne, hclaw, huniq,
    repaired_algo3_correctness (u := 10) (by norm_num) f g x₁ x₂ hclaw huniq⟩

end MultiEquationClaw

end Papers.arxiv_2309_13548
