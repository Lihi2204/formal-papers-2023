module

/- Source paper attribution (adapted work):
Title: Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems
Authors: Josh A. Taylor, Alejandro D. Domínguez-García
Source: arXiv:2311.10880 (v1), https://arxiv.org/abs/2311.10880v1
Copyright: Copyright (c) 2023 Josh A. Taylor, Alejandro D. Domínguez-García
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2311_10880.Formulation

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Strong Duality for `P_0` and Bilinear Reformulation Lemma 1 (`P_1` ↔ `P_2`)

This module formalizes the duality theorems and Lemma 1 from Section 3 of
Josh A. Taylor and Alejandro D. Domínguez-García, *Auxiliary Signal-Based Distance Protection in
Inverter-Dominated Power Systems* (`arXiv:2311.10880v1`):

1. **Weak and unconditional strong duality for `P_0(θ)`**: pointwise weak duality
   (`p0DualObj_le_of_isP0Feasible`), `EReal` weak duality (`p0DualOptVal_le_p0OptVal`),
   constructive dual certificate attainment (`exists_isP0DualFeasible_ge_of_le_p0OptVal`) via
   geometric Hahn–Banach separation on the open `ℓ_2 × ℓ_2` ball and affine Farkas duality,
   and unconditional `EReal` strong duality (`p0DualOptVal_eq_p0OptVal`,
   `isP0StrongDuality_always`).
2. **Repaired Lemma 1 (`P_1` ↔ `P_2`)**: both the conditional statement assuming
   `IsP0StrongDuality prob θ` (`isP1Feasible_iff_exists_isP2Feasible_of_strongDuality`) and the
   unconditional feasibility and global optimality equivalences between `P_1` and repaired `P_2`
   (`isP1Feasible_iff_exists_isP2Feasible`, `isP1Optimal_iff_exists_isP2Optimal`).
3. **Compiled-source discrepancy on Lemma 1**: omitting `0 ≤ δ_k` in  renders
   `θ = 0` universally feasible (`exists_isP2FeasiblePrinted_zero`) and optimal
   (`exists_isP2OptimalPrinted_zero`) for printed `P_2` on every system, including non-degenerate
   instances where `P_0(θ)` satisfies strict Slater strong duality everywhere
   (`printed_lemma1_counterexample`).

## Main declarations

- `Papers.arxiv_2311_10880.p0DualObj_le_of_isP0Feasible`, `p0DualOptVal_le_p0OptVal`,
  `exists_isP0DualFeasible_ge_of_le_p0OptVal`, `p0DualOptVal_eq_p0OptVal`,
  `isP0StrongDuality_always`.
- `Papers.arxiv_2311_10880.isP1Feasible_iff_exists_isP2Feasible_of_strongDuality`,
  `isP1Feasible_iff_exists_isP2Feasible`, `isP1Optimal_iff_exists_isP2Optimal`.
- `Papers.arxiv_2311_10880.exists_isP2FeasiblePrinted_zero`,
  `exists_isP2OptimalPrinted_zero`, `printed_lemma1_counterexample`.

## Source correspondence

Anchored to `AuxiliarySignalsECC.tex` (`arXiv:2311.10880v1`):

- , , , , ,
  , , and Lemma 1 (lines 149–151): `p0DualObj_le_of_isP0Feasible`,
  `p0DualOptVal_le_p0OptVal`, `exists_isP0DualFeasible_ge_of_le_p0OptVal`,
  `p0DualOptVal_eq_p0OptVal`, `isP0StrongDuality_always`,
  `isP1Feasible_iff_exists_isP2Feasible_of_strongDuality`,
  `isP1Feasible_iff_exists_isP2Feasible`, `isP1Optimal_iff_exists_isP2Optimal`.

## Formalization Notes

See `README.md#formalization-notes` (Section 1): equation  omits `0 ≤ δ_k`.
Without `0 ≤ δ_k`, choosing `α = ![0, 1]`, `β = 0`, `ε = 0`, `δ = ![-1, 0]` makes `θ = 0` feasible
for printed `P_2` on every problem (`exists_isP2FeasiblePrinted_zero`), refuting Lemma 1 even
when `P_0(θ)` satisfies Slater strong duality everywhere (`printed_lemma1_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2311_10880

open Matrix Set

private def fin2PairD {P : Fin 2 → Type*}
    (x₀ : EuclideanSpace ℝ (P 0)) (x₁ : EuclideanSpace ℝ (P 1)) :
    ∀ k : Fin 2, EuclideanSpace ℝ (P k)
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁

@[simp]
private lemma fin2PairD_zero {P : Fin 2 → Type*}
    (x₀ : EuclideanSpace ℝ (P 0)) (x₁ : EuclideanSpace ℝ (P 1)) :
    fin2PairD x₀ x₁ 0 = x₀ := rfl

@[simp]
private lemma fin2PairD_one {P : Fin 2 → Type*}
    (x₀ : EuclideanSpace ℝ (P 0)) (x₁ : EuclideanSpace ℝ (P 1)) :
    fin2PairD x₀ x₁ 1 = x₁ := rfl

/-! ### Weak duality, unconditional strong duality, and repaired Lemma 1 -/

section DualityProofs

variable {D N : Type*} {M P R : Fin 2 → Type*}
  [Fintype D] [Fintype N] [∀ k, Fintype (M k)] [∀ k, Fintype (P k)] [∀ k, Fintype (R k)]

private lemma transpose_mulVec_dotProduct_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : ι → ℝ) (x : κ → ℝ) :
    u ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ u) ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

/-- Pointwise weak duality between `P_0(θ)` and its repaired dual: for every `P_0(θ)`-feasible
`(x, ω, λ)` and repaired dual-feasible `(α, β, ε, δ)`, `p0DualObj prob θ β ε δ ≤ ω`. -/
theorem p0DualObj_le_of_isP0Feasible {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    {x : N → ℝ} {ω : ℝ} {lam : ∀ k : Fin 2, EuclideanSpace ℝ (P k)}
    {α : Fin 2 → ℝ} {β : ∀ k : Fin 2, M k → ℝ}
    {ε : ∀ k : Fin 2, R k → ℝ} {δ : Fin 2 → ℝ}
    (hp : IsP0Feasible prob θ x ω lam)
    (hd : IsP0DualFeasible prob α β ε δ) :
    p0DualObj prob θ β ε δ ≤ ω := by
  rcases hd with ⟨hα, hε, hδ, hsum1, hstat, hsoc⟩
  have hmode (k : Fin 2) :
      β k ⬝ᵥ (prob.Θ k *ᵥ θ) - ε k ⬝ᵥ prob.b k - δ k ≤
        (((prob.H k)ᵀ *ᵥ β k) ⬝ᵥ (lam k).ofLp - δ k) -
          (((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k) ⬝ᵥ x) := by
    have hθ_eq : prob.Θ k *ᵥ θ = prob.H k *ᵥ (lam k).ofLp - prob.X k *ᵥ x :=
      eq_sub_of_add_eq (hp k).1
    have hε_le : ε k ⬝ᵥ (prob.A k *ᵥ x) ≤ ε k ⬝ᵥ prob.b k :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hp k).2.1 i) (hε k i)
    rw [hθ_eq, dotProduct_sub, transpose_mulVec_dotProduct_aux (prob.H k),
      transpose_mulVec_dotProduct_aux (prob.X k),
      transpose_mulVec_dotProduct_aux (prob.A k)] at *
    rw [add_dotProduct]
    linarith
  have hquad (k : Fin 2) :
      ((prob.H k)ᵀ *ᵥ β k) ⬝ᵥ (lam k).ofLp - δ k ≤ α k * ω := by
    let v : EuclideanSpace ℝ (P k) := WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k)
    have hdot_le : ((prob.H k)ᵀ *ᵥ β k) ⬝ᵥ (lam k).ofLp ≤ ‖v‖ * ‖lam k‖ := by
      have hinner : ((prob.H k)ᵀ *ᵥ β k) ⬝ᵥ (lam k).ofLp = inner ℝ v (lam k) := by
        simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner]
      exact (abs_le.mp (abs_real_inner_le_norm v (lam k))).2
    rcases (hα k).eq_or_lt with hα0 | hαpos
    · have hv0 : ‖v‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by simpa [v, ← hα0] using hsoc k) (sq_nonneg _))
      rw [hv0, zero_mul] at hdot_le
      rw [← hα0, zero_mul]
      linarith [hδ k]
    · have hlam_le : ‖lam k‖ ^ 2 ≤ ω := (hp k).2.2
      have hineq : 0 ≤ 4 * α k * (α k * ‖lam k‖ ^ 2 + δ k - ‖v‖ * ‖lam k‖) := by
        have hid :
            4 * α k * (α k * ‖lam k‖ ^ 2 + δ k - ‖v‖ * ‖lam k‖) =
              (2 * α k * ‖lam k‖ - ‖v‖) ^ 2 + (4 * α k * δ k - ‖v‖ ^ 2) := by ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr (hsoc k))
      have hlin : ‖v‖ * ‖lam k‖ ≤ α k * ‖lam k‖ ^ 2 + δ k := by
        nlinarith [mul_le_mul_of_nonneg_left hlam_le (hα k)]
      have hαw : α k * ‖lam k‖ ^ 2 ≤ α k * ω := mul_le_mul_of_nonneg_left hlam_le (hα k)
      linarith
  have hsum_stat :
      ∑ k : Fin 2, (((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k) ⬝ᵥ x) = 0 := by
    rw [← sum_dotProduct, hstat, zero_dotProduct]
  calc
    p0DualObj prob θ β ε δ
        = ∑ k : Fin 2, (β k ⬝ᵥ (prob.Θ k *ᵥ θ) - ε k ⬝ᵥ prob.b k - δ k) := rfl
    _ ≤ ∑ k : Fin 2, ((((prob.H k)ᵀ *ᵥ β k) ⬝ᵥ (lam k).ofLp - δ k) -
          (((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k) ⬝ᵥ x)) :=
        Finset.sum_le_sum fun k _ ↦ hmode k
    _ = (∑ k : Fin 2, (((prob.H k)ᵀ *ᵥ β k) ⬝ᵥ (lam k).ofLp - δ k)) -
          ∑ k : Fin 2, (((prob.X k)ᵀ *ᵥ β k + (prob.A k)ᵀ *ᵥ ε k) ⬝ᵥ x) := by
        simp only [Finset.sum_sub_distrib]
    _ = ∑ k : Fin 2, (((prob.H k)ᵀ *ᵥ β k) ⬝ᵥ (lam k).ofLp - δ k) := by
        rw [hsum_stat, sub_zero]
    _ ≤ ∑ k : Fin 2, α k * ω := Finset.sum_le_sum fun k _ ↦ hquad k
    _ = (α 0 + α 1) * ω := by simp [Fin.sum_univ_two, add_mul]
    _ = ω := by rw [hsum1, one_mul]

/-- Unconditional `EReal` weak duality for `P_0(θ)`: `p0DualOptVal prob θ ≤ p0OptVal prob θ`. -/
theorem p0DualOptVal_le_p0OptVal (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    p0DualOptVal prob θ ≤ p0OptVal prob θ := by
  rw [p0DualOptVal_def, sSup_le_iff, Set.forall_mem_image]
  rintro r ⟨α, β, ε, δ, hd, rfl⟩
  exact le_p0OptVal_iff.mpr fun x ω lam hp ↦
    EReal.coe_le_coe_iff.mpr (p0DualObj_le_of_isP0Feasible hp hd)

private abbrev FullVarIdx (N : Type*) (P : Fin 2 → Type*) : Type _ :=
  N ⊕ ((k : Fin 2) × P k)

private abbrev FullRowIdx (M R : Fin 2 → Type*) : Type _ :=
  (((k : Fin 2) × M k) ⊕ ((k : Fin 2) × M k)) ⊕ ((k : Fin 2) × R k)

private def fullSysMat (prob : AuxSignalProblem D N M P R) :
    Matrix (FullRowIdx M R) (FullVarIdx N P) ℝ :=
  Matrix.of fun r v ↦
    match r, v with
    | Sum.inl (Sum.inl ⟨k, i⟩), Sum.inl j => prob.X k i j
    | Sum.inl (Sum.inl ⟨k, i⟩), Sum.inr ⟨k', j⟩ => if h : k' = k then -prob.H k i (h ▸ j) else 0
    | Sum.inl (Sum.inr ⟨k, i⟩), Sum.inl j => -prob.X k i j
    | Sum.inl (Sum.inr ⟨k, i⟩), Sum.inr ⟨k', j⟩ => if h : k' = k then prob.H k i (h ▸ j) else 0
    | Sum.inr ⟨k, i⟩, Sum.inl j => prob.A k i j
    | Sum.inr ⟨_k, _i⟩, Sum.inr _ => 0

private def fullSysRhs (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (r : FullRowIdx M R) : ℝ :=
  match r with
  | Sum.inl (Sum.inl ⟨k, i⟩) => -(prob.Θ k *ᵥ θ) i
  | Sum.inl (Sum.inr ⟨k, i⟩) => (prob.Θ k *ᵥ θ) i
  | Sum.inr ⟨k, i⟩ => prob.b k i

private def fullDualExtract (u : FullRowIdx M R → ℝ) :
    (∀ k : Fin 2, M k → ℝ) × (∀ k : Fin 2, R k → ℝ) :=
  (fun k i ↦ u (Sum.inl (Sum.inl ⟨k, i⟩)) - u (Sum.inl (Sum.inr ⟨k, i⟩)),
    fun k i ↦ u (Sum.inr ⟨k, i⟩))

omit [∀ k, Fintype (M k)] [∀ k, Fintype (R k)] in
private lemma fullSysMat_mulVec_iff (prob : AuxSignalProblem D N M P R) (θ : D → ℝ)
    (z : FullVarIdx N P → ℝ) :
    fullSysMat prob *ᵥ z ≤ fullSysRhs prob θ ↔
      ∀ k : Fin 2,
        prob.Θ k *ᵥ θ + prob.X k *ᵥ (fun j ↦ z (Sum.inl j)) =
          prob.H k *ᵥ (fun j ↦ z (Sum.inr ⟨k, j⟩)) ∧
        prob.A k *ᵥ (fun j ↦ z (Sum.inl j)) ≤ prob.b k := by
  let x : N → ℝ := fun j ↦ z (Sum.inl j)
  let lam : ∀ k : Fin 2, P k → ℝ := fun k j ↦ z (Sum.inr ⟨k, j⟩)
  have h1 (k : Fin 2) (i : M k) :
      (fullSysMat prob *ᵥ z) (Sum.inl (Sum.inl ⟨k, i⟩)) =
        (prob.X k *ᵥ x) i - (prob.H k *ᵥ lam k) i := by
    simp only [fullSysMat, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
    have hk :
        (∑ k' : Fin 2, ∑ j : P k',
            (if h : k' = k then -prob.H k i (h ▸ j) else 0) * z (Sum.inr ⟨k', j⟩)) =
          -(prob.H k *ᵥ lam k) i := by
      rw [Finset.sum_eq_single k]
      · simp [lam, mulVec, dotProduct, Finset.sum_neg_distrib]
      · intro k' _ hne; simp [hne]
      · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
    rw [hk, sub_eq_add_neg]; rfl
  have h2 (k : Fin 2) (i : M k) :
      (fullSysMat prob *ᵥ z) (Sum.inl (Sum.inr ⟨k, i⟩)) =
        -((prob.X k *ᵥ x) i - (prob.H k *ᵥ lam k) i) := by
    simp only [fullSysMat, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
    have hx : (∑ j : N, -prob.X k i j * z (Sum.inl j)) = -(prob.X k *ᵥ x) i := by
      simp [x, mulVec, dotProduct, Finset.sum_neg_distrib]
    have hk :
        (∑ k' : Fin 2, ∑ j : P k',
            (if h : k' = k then prob.H k i (h ▸ j) else 0) * z (Sum.inr ⟨k', j⟩)) =
          (prob.H k *ᵥ lam k) i := by
      rw [Finset.sum_eq_single k]
      · simp [lam, mulVec, dotProduct]
      · intro k' _ hne; simp [hne]
      · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
    rw [hx, hk]; simp only [mulVec, dotProduct]; ring
  have h3 (k : Fin 2) (i : R k) :
      (fullSysMat prob *ᵥ z) (Sum.inr ⟨k, i⟩) = (prob.A k *ᵥ x) i := by
    simp only [fullSysMat, mulVec, dotProduct, of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  refine ⟨fun hle k ↦ ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩, fun hx r ↦ ?_⟩
  · have ha := hle (Sum.inl (Sum.inl ⟨k, i⟩))
    have hb := hle (Sum.inl (Sum.inr ⟨k, i⟩))
    rw [h1 k i] at ha; rw [h2 k i] at hb
    change _ ≤ -(prob.Θ k *ᵥ θ) i at ha; change _ ≤ (prob.Θ k *ᵥ θ) i at hb
    simp only [Pi.add_apply]; linarith
  · have hri := hle (Sum.inr ⟨k, i⟩); rw [h3 k i] at hri; exact hri
  · rcases r with (⟨k, i⟩ | ⟨k, i⟩) | ⟨k, i⟩
    · have heq := congrFun (hx k).1 i
      rw [h1 k i]; change _ ≤ -(prob.Θ k *ᵥ θ) i; simp only [Pi.add_apply] at heq; linarith
    · have heq := congrFun (hx k).1 i
      rw [h2 k i]; change _ ≤ (prob.Θ k *ᵥ θ) i; simp only [Pi.add_apply] at heq; linarith
    · rw [h3 k i]; exact (hx k).2 i

omit [Fintype N] [∀ k, Fintype (P k)] in
private lemma fullSysMat_transpose_and_rhs (prob : AuxSignalProblem D N M P R)
    (θ : D → ℝ) (u : FullRowIdx M R → ℝ) :
    let (β, ε) := fullDualExtract u
    (∀ j : N, ((fullSysMat prob)ᵀ *ᵥ u) (Sum.inl j) =
        ∑ k : Fin 2, (((prob.X k)ᵀ *ᵥ β k) j + ((prob.A k)ᵀ *ᵥ ε k) j)) ∧
      (∀ (k : Fin 2) (j : P k), ((fullSysMat prob)ᵀ *ᵥ u) (Sum.inr ⟨k, j⟩) =
        -((prob.H k)ᵀ *ᵥ β k) j) ∧
      (u ⬝ᵥ fullSysRhs prob θ =
        -∑ k : Fin 2, (β k ⬝ᵥ (prob.Θ k *ᵥ θ) - ε k ⬝ᵥ prob.b k)) := by
  dsimp only [fullDualExtract]
  refine ⟨fun j ↦ ?_, fun k j ↦ ?_, ?_⟩
  · simp only [mulVec, dotProduct, transpose_apply, fullSysMat, Fintype.sum_sum_type,
      Fintype.sum_sigma, of_apply, neg_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [mulVec, dotProduct, transpose_apply, fullSysMat, Fintype.sum_sum_type,
      Fintype.sum_sigma, of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have h1 :
        (∑ k' : Fin 2, ∑ i : M k',
            (if h : k = k' then -prob.H k' i (h ▸ j) else 0) *
              u (Sum.inl (Sum.inl ⟨k', i⟩))) =
          -(∑ i : M k, prob.H k i j * u (Sum.inl (Sum.inl ⟨k, i⟩))) := by
      rw [Finset.sum_eq_single k]
      · simp [Finset.sum_neg_distrib]
      · intro k' _ hne; simp [hne.symm]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have h2 :
        (∑ k' : Fin 2, ∑ i : M k',
            (if h : k = k' then prob.H k' i (h ▸ j) else 0) *
              u (Sum.inl (Sum.inr ⟨k', i⟩))) =
          ∑ i : M k, prob.H k i j * u (Sum.inl (Sum.inr ⟨k, i⟩)) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hne; simp [hne.symm]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [h1, h2]
    simp only [← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [dotProduct, fullSysRhs, Fintype.sum_sum_type, Fintype.sum_sigma]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Finset.sum_add_distrib]
    have hs :
        (∑ i : M k, (u (Sum.inl (Sum.inl ⟨k, i⟩)) * -(prob.Θ k *ᵥ θ) i +
            u (Sum.inl (Sum.inr ⟨k, i⟩)) * (prob.Θ k *ᵥ θ) i)) =
          -(∑ i : M k, (u (Sum.inl (Sum.inl ⟨k, i⟩)) - u (Sum.inl (Sum.inr ⟨k, i⟩))) *
              (prob.Θ k *ᵥ θ) i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hs]

/-- Every finite real lower bound `p ≤ p0OptVal prob θ` (`0 ≤ p`) is achieved by an explicit
repaired dual feasible point `(α, β, ε, δ)`. -/
theorem exists_isP0DualFeasible_ge_of_le_p0OptVal {prob : AuxSignalProblem D N M P R}
    {θ : D → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp : (p : EReal) ≤ p0OptVal prob θ) :
    ∃ α β ε δ, IsP0DualFeasible prob α β ε δ ∧ p ≤ p0DualObj prob θ β ε δ := by
  by_cases hC : ∃ z : FullVarIdx N P → ℝ, fullSysMat prob *ᵥ z ≤ fullSysRhs prob θ
  · rcases hp0.eq_or_lt with rfl | hp_pos
    · refine ⟨![1 / 2, 1 / 2], 0, 0, 0, ?_, ?_⟩
      · refine ⟨fun k ↦ by fin_cases k <;> norm_num, fun _ _ ↦ le_rfl,
          fun _ ↦ le_rfl, by norm_num, by simp, fun k ↦ by simp⟩
      · simp [p0DualObj_def]
    · let E₀ := EuclideanSpace ℝ (P 0)
      let E₁ := EuclideanSpace ℝ (P 1)
      let rp : ℝ := Real.sqrt p
      have hrp_pos : 0 < rp := Real.sqrt_pos.mpr hp_pos
      have hrp_sq : rp ^ 2 = p := Real.sq_sqrt hp0
      let K : Set (E₀ × E₁) := Metric.ball (0 : E₀) rp ×ˢ Metric.ball (0 : E₁) rp
      let Λ : Set (E₀ × E₁) :=
        {lam | ∃ x : N → ℝ, ∀ k : Fin 2,
          prob.Θ k *ᵥ θ + prob.X k *ᵥ x = prob.H k *ᵥ (fin2PairD lam.1 lam.2 k).ofLp ∧
          prob.A k *ᵥ x ≤ prob.b k}
      have hK_open : IsOpen K := Metric.isOpen_ball.prod Metric.isOpen_ball
      have hK_conv : Convex ℝ K := (convex_ball (0 : E₀) rp).prod (convex_ball (0 : E₁) rp)
      have hΛ_conv : Convex ℝ Λ := by
        rintro lam₁ ⟨x₁, hx₁⟩ lam₂ ⟨x₂, hx₂⟩ a b ha hb hab
        refine ⟨a • x₁ + b • x₂, fun k ↦ ⟨?_, fun i ↦ ?_⟩⟩
        · have hline :
              (fin2PairD (a • lam₁ + b • lam₂).1 (a • lam₁ + b • lam₂).2 k).ofLp =
                a • (fin2PairD lam₁.1 lam₁.2 k).ofLp + b • (fin2PairD lam₂.1 lam₂.2 k).ofLp := by
            ext j
            fin_cases k <;> simp [E₀, E₁]
          rw [mulVec_add, mulVec_smul, mulVec_smul, hline, mulVec_add, mulVec_smul, mulVec_smul]
          ext i
          have h1i := congrFun (hx₁ k).1 i
          have h2i := congrFun (hx₂ k).1 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1i h2i ⊢
          have heq : (a + b) * (prob.Θ k *ᵥ θ) i = (prob.Θ k *ᵥ θ) i := by rw [hab, one_mul]
          calc (prob.Θ k *ᵥ θ) i + (a * (prob.X k *ᵥ x₁) i + b * (prob.X k *ᵥ x₂) i)
              = a * ((prob.Θ k *ᵥ θ) i + (prob.X k *ᵥ x₁) i) +
                  b * ((prob.Θ k *ᵥ θ) i + (prob.X k *ᵥ x₂) i) := by
                conv_lhs => lhs; rw [← heq]
                ring
            _ = a * (prob.H k *ᵥ (fin2PairD lam₁.1 lam₁.2 k).ofLp) i +
                  b * (prob.H k *ᵥ (fin2PairD lam₂.1 lam₂.2 k).ofLp) i := by
                rw [h1i, h2i]
        · rw [mulVec_add, mulVec_smul, mulVec_smul]
          calc a * (prob.A k *ᵥ x₁) i + b * (prob.A k *ᵥ x₂) i
              ≤ a * prob.b k i + b * prob.b k i :=
                add_le_add (mul_le_mul_of_nonneg_left ((hx₁ k).2 i) ha)
                  (mul_le_mul_of_nonneg_left ((hx₂ k).2 i) hb)
            _ = prob.b k i := by rw [← add_mul, hab, one_mul]
      have hdisj : Disjoint K Λ := by
        rw [Set.disjoint_left]
        intro lam hlamK ⟨x, hx⟩
        have h0lt : ‖lam.1‖ < rp := by simpa [K, Metric.mem_ball, dist_zero_right] using hlamK.1
        have h1lt : ‖lam.2‖ < rp := by simpa [K, Metric.mem_ball, dist_zero_right] using hlamK.2
        let lamFn : ∀ k : Fin 2, EuclideanSpace ℝ (P k) := fin2PairD lam.1 lam.2
        let ω : ℝ := max (‖lam.1‖ ^ 2) (‖lam.2‖ ^ 2)
        have hfeas : IsP0Feasible prob θ x ω lamFn := fun k ↦ by
          fin_cases k
          · exact ⟨(hx 0).1, (hx 0).2, le_max_left _ _⟩
          · exact ⟨(hx 1).1, (hx 1).2, le_max_right _ _⟩
        have hle : p ≤ ω := EReal.coe_le_coe_iff.mp ((le_p0OptVal_iff.mp hp) x ω lamFn hfeas)
        have h0sq : ‖lam.1‖ ^ 2 < p := hrp_sq ▸ pow_lt_pow_left₀ h0lt (norm_nonneg _) two_ne_zero
        have h1sq : ‖lam.2‖ ^ 2 < p := hrp_sq ▸ pow_lt_pow_left₀ h1lt (norm_nonneg _) two_ne_zero
        linarith [max_lt h0sq h1sq]
      obtain ⟨z₀, hz₀⟩ := hC
      have hΛ_ne : Λ.Nonempty := by
        have h' := (fullSysMat_mulVec_iff prob θ z₀).mp hz₀
        refine ⟨(WithLp.toLp 2 fun j ↦ z₀ (Sum.inr ⟨0, j⟩),
            WithLp.toLp 2 fun j ↦ z₀ (Sum.inr ⟨1, j⟩)),
          fun j ↦ z₀ (Sum.inl j), fun k ↦ ?_⟩
        fin_cases k
        · exact h' 0
        · exact h' 1
      obtain ⟨f, s, hKs, hsΛ⟩ := geometric_hahn_banach_open hK_conv hK_open hΛ_conv hdisj
      let g₀ : E₀ :=
        (InnerProductSpace.toDual ℝ E₀).symm (f.comp (ContinuousLinearMap.inl ℝ E₀ E₁))
      let g₁ : E₁ :=
        (InnerProductSpace.toDual ℝ E₁).symm (f.comp (ContinuousLinearMap.inr ℝ E₀ E₁))
      have hf_apply (u : E₀) (v : E₁) : f (u, v) = inner ℝ g₀ u + inner ℝ g₁ v := by
        have hdecomp : (u, v) = ContinuousLinearMap.inl ℝ E₀ E₁ u +
            ContinuousLinearMap.inr ℝ E₀ E₁ v := by ext <;> simp
        have h0 : f (ContinuousLinearMap.inl ℝ E₀ E₁ u) = inner ℝ g₀ u :=
          (InnerProductSpace.toDual_symm_apply (x := u)
            (y := f.comp (ContinuousLinearMap.inl ℝ E₀ E₁))).symm
        have h1 : f (ContinuousLinearMap.inr ℝ E₀ E₁ v) = inner ℝ g₁ v :=
          (InnerProductSpace.toDual_symm_apply (x := v)
            (y := f.comp (ContinuousLinearMap.inr ℝ E₀ E₁))).symm
        rw [hdecomp, map_add, h0, h1]
      have hs_pos : 0 < s := by
        have h0 := hKs (0, 0) ⟨by simp [Metric.mem_ball, hrp_pos],
          by simp [Metric.mem_ball, hrp_pos]⟩
        simpa [hf_apply] using h0
      let S : ℝ := ‖g₀‖ + ‖g₁‖
      have hS_nonneg : 0 ≤ S := add_nonneg (norm_nonneg g₀) (norm_nonneg g₁)
      have hS_pos : 0 < S := by
        refine lt_of_le_of_ne hS_nonneg fun h0 ↦ ?_
        have hg₀ : g₀ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg g₀, norm_nonneg g₁])
        have hg₁ : g₁ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg g₀, norm_nonneg g₁])
        obtain ⟨y₀, hy₀⟩ := hΛ_ne
        have hfy : s ≤ f y₀ := hsΛ y₀ hy₀
        have hfz : f y₀ = 0 := by
          rw [hf_apply y₀.1 y₀.2, hg₀, hg₁, inner_zero_left, inner_zero_left, add_zero]
        linarith
      have hrpS_le : rp * S ≤ s := by
        by_contra hlt
        push Not at hlt
        let A : ℝ := rp * S
        have hA_pos : 0 < A := mul_pos hrp_pos hS_pos
        let r : ℝ := (s + A) / (2 * A)
        have hr_lt : r < 1 := by dsimp [r]; rw [div_lt_one (by positivity)]; linarith
        have hr_pos : 0 < r := by dsimp [r]; positivity
        let u₀ : E₀ := (r * rp / ‖g₀‖) • g₀
        let u₁ : E₁ := (r * rp / ‖g₁‖) • g₁
        have hu₀_norm : ‖u₀‖ < rp := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          by_cases hg : ‖g₀‖ = 0
          · simp [hg, hrp_pos]
          · rw [div_mul_cancel₀ _ hg]
            nlinarith
        have hu₁_norm : ‖u₁‖ < rp := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          by_cases hg : ‖g₁‖ = 0
          · simp [hg, hrp_pos]
          · rw [div_mul_cancel₀ _ hg]
            nlinarith
        have hu_mem : (u₀, u₁) ∈ K :=
          ⟨by simpa [K, Metric.mem_ball, dist_zero_right] using hu₀_norm,
            by simpa [K, Metric.mem_ball, dist_zero_right] using hu₁_norm⟩
        have h0_eq : inner ℝ g₀ u₀ = r * rp * ‖g₀‖ := by
          dsimp only [u₀]
          rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
          by_cases hg : ‖g₀‖ = 0
          · simp [hg]
          · field_simp [hg]
        have h1_eq : inner ℝ g₁ u₁ = r * rp * ‖g₁‖ := by
          dsimp only [u₁]
          rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
          by_cases hg : ‖g₁‖ = 0
          · simp [hg]
          · field_simp [hg]
        have hf_lt : f (u₀, u₁) < s := hKs (u₀, u₁) hu_mem
        have hf_eq : f (u₀, u₁) = r * A := by rw [hf_apply, h0_eq, h1_eq]; dsimp [A, S]; ring
        have hrA : r * A = (s + A) / 2 := by dsimp [r]; field_simp [hA_pos.ne']
        linarith
      let cVec : FullVarIdx N P → ℝ := Sum.elim 0 fun ⟨k, j⟩ ↦ -(fin2PairD g₀ g₁ k).ofLp j
      have hcVec_valid : ∀ z : FullVarIdx N P → ℝ,
          fullSysMat prob *ᵥ z ≤ fullSysRhs prob θ → cVec ⬝ᵥ z ≤ -s := by
        intro z hz
        have hlam : (WithLp.toLp 2 fun j ↦ z (Sum.inr ⟨0, j⟩),
            WithLp.toLp 2 fun j ↦ z (Sum.inr ⟨1, j⟩)) ∈ Λ := by
          refine ⟨fun j ↦ z (Sum.inl j), fun k ↦ ?_⟩
          have hz' := (fullSysMat_mulVec_iff prob θ z).mp hz k
          fin_cases k <;> exact hz'
        have hs_le := hsΛ _ hlam
        rw [hf_apply] at hs_le
        have hdot_eq : cVec ⬝ᵥ z =
            -(inner ℝ g₀ (WithLp.toLp 2 fun j ↦ z (Sum.inr ⟨0, j⟩)) +
              inner ℝ g₁ (WithLp.toLp 2 fun j ↦ z (Sum.inr ⟨1, j⟩))) := by
          have hi0 : inner ℝ g₀ (WithLp.toLp 2 fun j ↦ z (Sum.inr ⟨0, j⟩)) =
              ∑ j : P 0, g₀.ofLp j * z (Sum.inr ⟨0, j⟩) := by
            dsimp only [E₀]
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
          have hi1 : inner ℝ g₁ (WithLp.toLp 2 fun j ↦ z (Sum.inr ⟨1, j⟩)) =
              ∑ j : P 1, g₁.ofLp j * z (Sum.inr ⟨1, j⟩) := by
            dsimp only [E₁]
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
          rw [hi0, hi1]
          simp only [cVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
            Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
            Fin.sum_univ_two, fin2PairD_zero, fin2PairD_one, neg_mul, Finset.sum_neg_distrib]
        linarith
      obtain ⟨u, hu_nonneg, hTu, hurhs⟩ :=
        (Matrix.farkas_affine ⟨z₀, hz₀⟩ cVec (-s)).mp hcVec_valid
      let β₀ := (fullDualExtract u).1
      let ε₀ := (fullDualExtract u).2
      have hExt := fullSysMat_transpose_and_rhs prob θ u
      dsimp only at hExt
      have hstat₀ : ∑ k : Fin 2, ((prob.X k)ᵀ *ᵥ β₀ k + (prob.A k)ᵀ *ᵥ ε₀ k) = 0 := by
        ext j; have hj := congrFun hTu (Sum.inl j); rw [hExt.1 j] at hj; exact hj
      have hH₀ (k : Fin 2) : (prob.H k)ᵀ *ᵥ β₀ k = (fin2PairD g₀ g₁ k).ofLp := by
        ext j
        have hj := congrFun hTu (Sum.inr ⟨k, j⟩)
        rw [hExt.2.1 k j] at hj
        exact neg_inj.mp hj
      have hobj₀ : s ≤ p0DualObj prob θ β₀ ε₀ 0 := by
        have hrhs := hExt.2.2
        have hdual : p0DualObj prob θ β₀ ε₀ 0 = -(u ⬝ᵥ fullSysRhs prob θ) := by
          dsimp only [β₀, ε₀]
          simp only [p0DualObj_def, Pi.zero_apply, sub_zero, hrhs, neg_neg]
        linarith
      let α : Fin 2 → ℝ := ![‖g₀‖ / S, ‖g₁‖ / S]
      let t : ℝ := 2 * rp / S
      let β : ∀ k : Fin 2, M k → ℝ := fun k i ↦ t * β₀ k i
      let ε : ∀ k : Fin 2, R k → ℝ := fun k i ↦ t * ε₀ k i
      let δ : Fin 2 → ℝ := fun k ↦ p * α k
      have ht_nonneg : 0 ≤ t := by positivity
      have hα_nn (k : Fin 2) : 0 ≤ α k := by
        fin_cases k
        · exact div_nonneg (norm_nonneg _) hS_pos.le
        · exact div_nonneg (norm_nonneg _) hS_pos.le
      refine ⟨α, β, ε, δ, ⟨hα_nn, fun k i ↦ mul_nonneg ht_nonneg (hu_nonneg (Sum.inr ⟨k, i⟩)),
          fun k ↦ mul_nonneg hp0 (hα_nn k), ?_, ?_, fun k ↦ ?_⟩, ?_⟩
      · simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_div]
        exact div_self hS_pos.ne'
      · have hsmul_β (k : Fin 2) : β k = t • β₀ k := rfl
        have hsmul_ε (k : Fin 2) : ε k = t • ε₀ k := rfl
        simp_rw [hsmul_β, hsmul_ε, mulVec_smul, ← smul_add, ← Finset.smul_sum, hstat₀, smul_zero]
      · have hH : (prob.H k)ᵀ *ᵥ β k = t • (prob.H k)ᵀ *ᵥ β₀ k := by
          rw [show β k = t • β₀ k from rfl, mulVec_smul]
        have hnorm_eq : WithLp.toLp 2 ((prob.H k)ᵀ *ᵥ β k) = t • fin2PairD g₀ g₁ k := by
          ext j; simp [hH, hH₀ k]
        rw [hnorm_eq, norm_smul, Real.norm_of_nonneg ht_nonneg, mul_pow]
        fin_cases k
        · change t ^ 2 * ‖g₀‖ ^ 2 ≤ 4 * (‖g₀‖ / S) * (p * (‖g₀‖ / S))
          have hcalc : t ^ 2 * ‖g₀‖ ^ 2 = 4 * rp ^ 2 * (‖g₀‖ / S) ^ 2 := by dsimp [t]; ring
          rw [hcalc, hrp_sq]
          exact le_of_eq (by ring)
        · change t ^ 2 * ‖g₁‖ ^ 2 ≤ 4 * (‖g₁‖ / S) * (p * (‖g₁‖ / S))
          have hcalc : t ^ 2 * ‖g₁‖ ^ 2 = 4 * rp ^ 2 * (‖g₁‖ / S) ^ 2 := by dsimp [t]; ring
          rw [hcalc, hrp_sq]
          exact le_of_eq (by ring)
      · have hobj_eq : p0DualObj prob θ β ε δ =
            t * p0DualObj prob θ β₀ ε₀ 0 - p * (α 0 + α 1) := by
          simp only [p0DualObj_def, Pi.zero_apply, sub_zero, Fin.sum_univ_two]
          change ((t • β₀ 0) ⬝ᵥ (prob.Θ 0 *ᵥ θ) - (t • ε₀ 0) ⬝ᵥ prob.b 0 - δ 0) +
              ((t • β₀ 1) ⬝ᵥ (prob.Θ 1 *ᵥ θ) - (t • ε₀ 1) ⬝ᵥ prob.b 1 - δ 1) = _
          simp only [smul_dotProduct, smul_eq_mul]; dsimp [δ]; ring
        have hα1 : α 0 + α 1 = 1 := by
          simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_div]
          exact div_self hS_pos.ne'
        have hts : 2 * p ≤ t * s := by
          have h1 : 2 * rp ^ 2 = t * (rp * S) := by dsimp [t]; field_simp [hS_pos.ne']
          have h2 : t * (rp * S) ≤ t * s := mul_le_mul_of_nonneg_left hrpS_le ht_nonneg
          linarith [hrp_sq]
        have hle1 : t * s ≤ t * p0DualObj prob θ β₀ ε₀ 0 :=
          mul_le_mul_of_nonneg_left hobj₀ ht_nonneg
        rw [hobj_eq, hα1, mul_one]; linarith
  · obtain ⟨u, hu_nonneg, hTu, hurhs⟩ :=
      not_not.mp ((Matrix.exists_mulVec_le_iff_not_exists_dual (fullSysMat prob)
        (fullSysRhs prob θ)).not.mp hC)
    let β₀ := (fullDualExtract u).1
    let ε₀ := (fullDualExtract u).2
    have hExt := fullSysMat_transpose_and_rhs prob θ u
    dsimp only at hExt
    have hstat₀ : ∑ k : Fin 2, ((prob.X k)ᵀ *ᵥ β₀ k + (prob.A k)ᵀ *ᵥ ε₀ k) = 0 := by
      ext j; have hj := congrFun hTu (Sum.inl j); rw [hExt.1 j] at hj; exact hj
    have hH₀ (k : Fin 2) : (prob.H k)ᵀ *ᵥ β₀ k = 0 := by
      ext j; have hj := congrFun hTu (Sum.inr ⟨k, j⟩); rw [hExt.2.1 k j] at hj
      exact neg_eq_zero.mp hj
    have hpos : 0 < p0DualObj prob θ β₀ ε₀ 0 := by
      have hrhs := hExt.2.2
      have hdual : p0DualObj prob θ β₀ ε₀ 0 = -(u ⬝ᵥ fullSysRhs prob θ) := by
        dsimp only [β₀, ε₀]
        simp only [p0DualObj_def, Pi.zero_apply, sub_zero, hrhs, neg_neg]
      linarith
    let c : ℝ := max p 1 / p0DualObj prob θ β₀ ε₀ 0
    have hc_pos : 0 < c := div_pos (by positivity) hpos
    let β : ∀ k : Fin 2, M k → ℝ := fun k i ↦ c * β₀ k i
    let ε : ∀ k : Fin 2, R k → ℝ := fun k i ↦ c * ε₀ k i
    refine ⟨![1 / 2, 1 / 2], β, ε, 0, ⟨fun k ↦ by fin_cases k <;> norm_num,
        fun k i ↦ mul_nonneg hc_pos.le (hu_nonneg (Sum.inr ⟨k, i⟩)),
        fun _ ↦ le_rfl, by norm_num, ?_, fun k ↦ ?_⟩, ?_⟩
    · have hsmul_β (k : Fin 2) : β k = c • β₀ k := rfl
      have hsmul_ε (k : Fin 2) : ε k = c • ε₀ k := rfl
      simp_rw [hsmul_β, hsmul_ε, mulVec_smul, ← smul_add, ← Finset.smul_sum, hstat₀, smul_zero]
    · have hH : (prob.H k)ᵀ *ᵥ β k = 0 := by
        have : β k = c • β₀ k := rfl
        rw [this, mulVec_smul, hH₀ k, smul_zero]
      simp [hH]
    · have hobj_eq : p0DualObj prob θ β ε 0 = c * p0DualObj prob θ β₀ ε₀ 0 := by
        simp only [p0DualObj_def, Pi.zero_apply, sub_zero, Fin.sum_univ_two]
        have hd0 : (c • β₀ 0) ⬝ᵥ (prob.Θ 0 *ᵥ θ) = c * (β₀ 0 ⬝ᵥ (prob.Θ 0 *ᵥ θ)) :=
          smul_dotProduct _ _ _
        have hd1 : (c • β₀ 1) ⬝ᵥ (prob.Θ 1 *ᵥ θ) = c * (β₀ 1 ⬝ᵥ (prob.Θ 1 *ᵥ θ)) :=
          smul_dotProduct _ _ _
        have he0 : (c • ε₀ 0) ⬝ᵥ prob.b 0 = c * (ε₀ 0 ⬝ᵥ prob.b 0) := smul_dotProduct _ _ _
        have he1 : (c • ε₀ 1) ⬝ᵥ prob.b 1 = c * (ε₀ 1 ⬝ᵥ prob.b 1) := smul_dotProduct _ _ _
        change ((c • β₀ 0) ⬝ᵥ (prob.Θ 0 *ᵥ θ) - (c • ε₀ 0) ⬝ᵥ prob.b 0) +
            ((c • β₀ 1) ⬝ᵥ (prob.Θ 1 *ᵥ θ) - (c • ε₀ 1) ⬝ᵥ prob.b 1) = _
        rw [hd0, hd1, he0, he1]; ring
      rw [hobj_eq, show c * p0DualObj prob θ β₀ ε₀ 0 = max p 1 from
        div_mul_cancel₀ _ hpos.ne']
      exact le_max_left p 1

/-- Unconditional strong duality for `P_0(θ)`: `p0DualOptVal prob θ = p0OptVal prob θ` in
`EReal`. -/
theorem p0DualOptVal_eq_p0OptVal (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    p0DualOptVal prob θ = p0OptVal prob θ := by
  refine le_antisymm (p0DualOptVal_le_p0OptVal prob θ) ?_
  rcases eq_top_or_lt_top (p0OptVal prob θ) with htop | hlt_top
  · rw [htop, p0DualOptVal_def, le_sSup_iff]
    intro b hb
    rcases eq_top_or_lt_top b with rfl | hb_lt
    · exact le_top
    · let r : ℝ := max 0 (b.toReal + 1)
      have hr_le : (r : EReal) ≤ p0OptVal prob θ := by rw [htop]; exact le_top
      obtain ⟨α, β, ε, δ, hd, hdr⟩ :=
        exists_isP0DualFeasible_ge_of_le_p0OptVal (le_max_left 0 _) hr_le
      have hmem : (p0DualObj prob θ β ε δ : EReal) ≤ b :=
        hb ⟨p0DualObj prob θ β ε δ, ⟨α, β, ε, δ, hd, rfl⟩, rfl⟩
      have hle_b : (r : EReal) ≤ b := (EReal.coe_le_coe_iff.mpr hdr).trans hmem
      rcases eq_bot_or_bot_lt b with rfl | hb_bot
      · exact False.elim (lt_irrefl (⊥ : EReal) ((EReal.bot_lt_coe r).trans_le hle_b))
      · have heq : b = (b.toReal : EReal) := (EReal.coe_toReal hb_lt.ne hb_bot.ne').symm
        rw [heq, EReal.coe_le_coe_iff] at hle_b
        linarith [le_max_right (0 : ℝ) (b.toReal + 1)]
  · have hnn : (0 : EReal) ≤ p0OptVal prob θ := zero_le_p0OptVal prob θ
    have hne_bot : p0OptVal prob θ ≠ ⊥ := (EReal.bot_lt_coe 0 |>.trans_le hnn).ne'
    let p : ℝ := (p0OptVal prob θ).toReal
    have hp : p0OptVal prob θ = (p : EReal) := (EReal.coe_toReal hlt_top.ne hne_bot).symm
    have hp0 : 0 ≤ p := EReal.coe_le_coe_iff.mp (hp ▸ hnn)
    obtain ⟨α, β, ε, δ, hd, hdr⟩ :=
      exists_isP0DualFeasible_ge_of_le_p0OptVal hp0 (le_of_eq hp.symm)
    rw [hp]
    exact (EReal.coe_le_coe_iff.mpr hdr).trans
      (le_sSup ⟨p0DualObj prob θ β ε δ, ⟨α, β, ε, δ, hd, rfl⟩, rfl⟩)

/-- `P_0(θ)` unconditionally satisfies strong duality (`IsP0StrongDuality prob θ`). -/
theorem isP0StrongDuality_always (prob : AuxSignalProblem D N M P R) (θ : D → ℝ) :
    IsP0StrongDuality prob θ :=
  p0DualOptVal_eq_p0OptVal prob θ

/-- Conditional form of Lemma 1 matching the stated hypothesis of `arXiv:2311.10880v1` Lemma 1
on repaired `P_2`: given `IsP0StrongDuality prob θ` (which holds unconditionally), `θ` is
feasible for `P_1` if and only if there exist dual variables making `(θ, α, β, ε, δ)` feasible
for repaired `P_2`. -/
theorem isP1Feasible_iff_exists_isP2Feasible_of_strongDuality
    {prob : AuxSignalProblem D N M P R} {θ : D → ℝ}
    (hsd : IsP0StrongDuality prob θ) :
    IsP1Feasible prob θ ↔ ∃ α β ε δ, IsP2Feasible prob θ α β ε δ := by
  refine ⟨fun h1 ↦ ?_, fun ⟨α, β, ε, δ, hobj, hd⟩ ↦ ?_⟩
  · obtain ⟨α, β, ε, δ, hd, hobj⟩ := exists_isP0DualFeasible_ge_of_le_p0OptVal zero_le_one h1
    exact ⟨α, β, ε, δ, hobj, hd⟩
  · rw [isP1Feasible_iff, ← hsd, p0DualOptVal_def]
    exact (EReal.coe_le_coe_iff.mpr hobj).trans
      (le_sSup ⟨p0DualObj prob θ β ε δ, ⟨α, β, ε, δ, hd, rfl⟩, rfl⟩)

/-- **Unconditional Repaired Lemma 1 (feasibility)**: `θ` is feasible for `P_1` (`1 ≤ σ(θ)`) if
and only if there exist dual multipliers `(α, β, ε, δ)` such that `(θ, α, β, ε, δ)` is feasible
for repaired `P_2` (`0 ≤ δ_k`). -/
theorem isP1Feasible_iff_exists_isP2Feasible
    {prob : AuxSignalProblem D N M P R} {θ : D → ℝ} :
    IsP1Feasible prob θ ↔ ∃ α β ε δ, IsP2Feasible prob θ α β ε δ :=
  isP1Feasible_iff_exists_isP2Feasible_of_strongDuality (isP0StrongDuality_always prob θ)

/-- **Unconditional Repaired Lemma 1 (optimality equivalence)**: `θ` is globally optimal for `P_1`
if and only if there exist dual multipliers `(α, β, ε, δ)` such that `(θ, α, β, ε, δ)` is
globally optimal for repaired `P_2`. -/
theorem isP1Optimal_iff_exists_isP2Optimal
    {prob : AuxSignalProblem D N M P R} {Q : Matrix D D ℝ} {θ : D → ℝ} :
    IsP1Optimal prob Q θ ↔ ∃ α β ε δ, IsP2Optimal prob Q θ α β ε δ := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨α, β, ε, δ, h2⟩ := isP1Feasible_iff_exists_isP2Feasible.mp hfeas
    exact ⟨α, β, ε, δ, h2, fun θ' α' β' ε' δ' h2' ↦
      hmin θ' (isP1Feasible_iff_exists_isP2Feasible.mpr ⟨α', β', ε', δ', h2'⟩)⟩
  · rintro ⟨α, β, ε, δ, h2, hmin⟩
    refine ⟨isP1Feasible_iff_exists_isP2Feasible.mpr ⟨α, β, ε, δ, h2⟩, fun θ' h1' ↦ ?_⟩
    obtain ⟨α', β', ε', δ', h2'⟩ := isP1Feasible_iff_exists_isP2Feasible.mp h1'
    exact hmin θ' α' β' ε' δ' h2'

end DualityProofs

/-! ### Compiled-source discrepancy on Lemma 1 (Section 3, Eq. ) -/

section Erratum1Counterexample

variable {D N : Type*} {M P R : Fin 2 → Type*}
  [Fintype D] [∀ k, Fintype (M k)] [∀ k, Fintype (P k)] [∀ k, Fintype (R k)]

/-- Under the literal printed constraint  (which omits `0 ≤ δ_k`), `θ = 0` is
**always** feasible for printed `P_2` via `α = ![0, 1]`, `β = 0`, `ε = 0`, `δ = ![-1, 0]`, for
every static system `prob`. -/
theorem exists_isP2FeasiblePrinted_zero (prob : AuxSignalProblem D N M P R) :
    ∃ α β ε δ, IsP2FeasiblePrinted prob 0 α β ε δ := by
  refine ⟨![0, 1], 0, 0, ![-1, 0], ?_, ?_⟩
  · simp [p0DualObj_def]
  · refine ⟨fun k ↦ by fin_cases k <;> norm_num, fun _ _ ↦ le_rfl, by norm_num,
      by simp, fun k ↦ by fin_cases k <;> simp⟩

/-- Consequently, for every `prob` and positive semidefinite `Q`, `θ = 0` is trivially globally
optimal for printed `P_2` with objective `0`. -/
theorem exists_isP2OptimalPrinted_zero (prob : AuxSignalProblem D N M P R)
    {Q : Matrix D D ℝ} (hQ : Q.PosSemidef) :
    ∃ α β ε δ, IsP2OptimalPrinted prob Q 0 α β ε δ := by
  obtain ⟨α, β, ε, δ, hfeas⟩ := exists_isP2FeasiblePrinted_zero prob
  refine ⟨α, β, ε, δ, hfeas, fun θ' _ _ _ _ _ ↦ ?_⟩
  rw [p1Obj_zero]
  exact p1Obj_nonneg_of_posSemidef hQ θ'

/-- Non-degenerate counterexample to printed Lemma 1: take
`D = N = M k = P k = Fin 1`, `R k = Empty`, `Θ₀ = 1`, `Θ₁ = 0`, `X = 0`, `H = 1`, `Q = 1`.
Then `P_0(θ)` satisfies strong duality everywhere (in fact, strict Slater feasibility holds at
every `θ` since `(x = 0, ω = θ 0 ^ 2 + 1, λ_0 = θ, λ_1 = 0)` satisfies `‖λ_k‖ ^ 2 < ω`),
`σ(0) = 0 < 1` so `θ = 0` is infeasible for `P_1` (every `P_1`-feasible `θ` satisfies
`1 ≤ p1Obj Q θ`, with minimum `1` attained at `θ = ![1]`), whereas `θ = 0` is globally optimal
for printed `P_2` with objective `0 < 1`. -/
theorem printed_lemma1_counterexample :
    let prob : AuxSignalProblem (Fin 1) (Fin 1) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)
        (fun _ ↦ Empty) :=
      { Θ := fun k ↦ if k = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0
        X := fun _ ↦ 0
        H := fun _ ↦ 1
        A := fun _ ↦ 0
        b := fun _ ↦ Empty.elim }
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    Q.PosSemidef ∧
      (∀ θ, IsP0StrongDuality prob θ) ∧
      (¬ IsP1Feasible prob 0) ∧
      (IsP1Optimal prob Q ![1]) ∧
      (∃ α β ε δ, IsP2OptimalPrinted prob Q 0 α β ε δ) ∧
      p1Obj Q 0 < p1Obj Q ![1] := by
  intro prob Q
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hnot0 : ¬ IsP1Feasible prob 0 := by
    rw [isP1Feasible_iff_not_isJointlyModeFeasible, not_not, isJointlyModeFeasible_iff]
    refine ⟨0, 0, fun k ↦ ?_⟩
    fin_cases k
    · exact ⟨by simp [prob], fun i ↦ isEmptyElim i, by simp⟩
    · exact ⟨by simp [prob], fun i ↦ isEmptyElim i, by simp⟩
  have hP1_iff (θ : Fin 1 → ℝ) : IsP1Feasible prob θ ↔ 1 ≤ θ 0 ^ 2 := by
    rw [isP1Feasible_iff_not_isJointlyModeFeasible, isJointlyModeFeasible_iff]
    constructor
    · intro hno
      by_contra hlt
      push Not at hlt
      apply hno
      refine ⟨0, fun k ↦ if k = 0 then WithLp.toLp 2 θ else 0, fun k ↦ ?_⟩
      fin_cases k
      · refine ⟨by simp [prob], fun i ↦ isEmptyElim i, ?_⟩
        dsimp only
        have hnorm : ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin 1))‖ = |θ 0| := by
          rw [PiLp.norm_eq_of_L2]
          simp [Real.sqrt_sq_eq_abs]
        change ‖WithLp.toLp 2 θ‖ < 1
        rw [hnorm, ← sq_lt_one_iff_abs_lt_one]
        exact hlt
      · exact ⟨by simp [prob], fun i ↦ isEmptyElim i, by simp⟩
    · intro hge ⟨x, lam, hmode⟩
      have heq0 : θ = (lam 0).ofLp := by simpa [prob] using (hmode 0).1
      have hsq : ‖lam 0‖ ^ 2 < 1 := by
        simpa using pow_lt_pow_left₀ (hmode 0).2.2 (norm_nonneg _) two_ne_zero
      have hnorm_sq : ‖lam 0‖ ^ 2 = (lam 0).ofLp 0 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp
      rw [hnorm_sq, ← heq0] at hsq
      linarith
  have hopt1 : IsP1Optimal prob Q ![1] := by
    refine ⟨(hP1_iff ![1]).mpr (by norm_num), fun θ' hθ' ↦ ?_⟩
    have h1 := (hP1_iff θ').mp hθ'
    simp only [p1Obj_def, Q, one_mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
    linarith
  have hlt : p1Obj Q 0 < p1Obj Q ![1] := by simp [p1Obj_def, Q]
  exact ⟨hQ, fun θ ↦ isP0StrongDuality_always prob θ, hnot0, hopt1,
    exists_isP2OptimalPrinted_zero prob hQ, hlt⟩

end Erratum1Counterexample

end Papers.arxiv_2311_10880
