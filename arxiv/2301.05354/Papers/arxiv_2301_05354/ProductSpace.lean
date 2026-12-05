module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Yue Liu, Jiaquan Lu, "Maximum
   Likelihood Estimation for Maximal Distribution under Sublinear Expectation",
   arXiv:2301.05354, https://arxiv.org/abs/2301.05354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05354.Defs

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Countable i.i.d. Product Sublinear Expectation Space

This module constructs the canonical countable independent and identically distributed (i.i.d.)
product sublinear expectation space `(ℕ → ℝ, cylinderLipSubmodule, prodSublinearExp F)` associated
with any one-dimensional sublinear expectation `F : (ℝ → ℝ) → ℝ` satisfying
`SublinearExpSpace (lipSubmodule ℝ) F` (such as `sublinearDist1D E X` for an observable `X ∈ 𝓗`),
using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_05354.finProdExp`: iterated `n`-dimensional product expectation built by
  recursively applying `F` to the last coordinate via `Fin.snoc`.
* `Papers.arxiv_2301_05354.sublinearExpSpace_finProdExp`,
  `Papers.arxiv_2301_05354.finProdExp_lift`,
  `Papers.arxiv_2301_05354.finProdExp_restrict_eq`,
  `Papers.arxiv_2301_05354.finProdExp_coord`: sublinear expectation space structure, consistency
  across finite-dimensional cylinder lifts, and marginal coordinate identities for `finProdExp`.
* `Papers.arxiv_2301_05354.IsCylinderLip`,
  `Papers.arxiv_2301_05354.cylinderLipSubmodule`,
  `Papers.arxiv_2301_05354.isLipClosed_cylinderLipSubmodule`: the Lipschitz-closed space of
  finitely based cylinder Lipschitz observables on `ℕ → ℝ`.
* `Papers.arxiv_2301_05354.prodSublinearExp`,
  `Papers.arxiv_2301_05354.prodSublinearExp_eq`,
  `Papers.arxiv_2301_05354.sublinearExpSpace_prodSublinearExp`,
  `Papers.arxiv_2301_05354.identicallyDistributed_coord`,
  `Papers.arxiv_2301_05354.isIndependentSeq_coord`,
  `Papers.arxiv_2301_05354.isIIDSeq_coord`: the countable product sublinear expectation and
  verification that the coordinate projections form an i.i.d. sequence with marginal `F`.
* `Papers.arxiv_2301_05354.exists_iid_seq_of_sublinearExpSpace`,
  `Papers.arxiv_2301_05354.prodSublinearExp_indep_copy`,
  `Papers.arxiv_2301_05354.exists_indep_copy`: existence of countable i.i.d. sequences and
  two-variable independent copies with a prescribed one-dimensional sublinear distribution.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2301_05354

/-! ### 1. Finite-dimensional Lipschitz geometry helpers and iterated product expectation -/

section FinProdExp

private def restrictFin {m n : ℕ} (hmn : m ≤ n) (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ v ⟨i.1, i.2.trans_le hmn⟩

private theorem lipschitzWith_restrictFin {m n : ℕ} (hmn : m ≤ n) :
    LipschitzWith 1 (restrictFin hmn) := by
  refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist v₁ v₂ ⟨i.1, i.2.trans_le hmn⟩

private theorem lipschitzWith_init {n : ℕ} :
    LipschitzWith 1 (Fin.init : (Fin (n + 1) → ℝ) → Fin n → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist v₁ v₂ i.castSucc

private theorem lipschitzWith_snoc_right {n : ℕ} (x : Fin n → ℝ) :
    LipschitzWith 1 (fun y : ℝ ↦ (Fin.snoc (α := fun _ ↦ ℝ) x y : Fin (n + 1) → ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, dist_nonneg]

private theorem lipschitzWith_snoc_left {n : ℕ} (y : ℝ) :
    LipschitzWith 1 (fun x : Fin n → ℝ ↦ (Fin.snoc (α := fun _ ↦ ℝ) x y : Fin (n + 1) → ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last, dist_nonneg]
  · simpa [Fin.snoc_castSucc] using dist_le_pi_dist x₁ x₂ j

private theorem isLipFun_snoc_slice {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ} (hφ : IsLipFun φ)
    (x : Fin n → ℝ) : IsLipFun (fun y : ℝ ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y)) :=
  hφ.comp (lipschitzWith_snoc_right x)

/-- Iterated `n`-dimensional product expectation constructed recursively from a one-dimensional
functional `F : (ℝ → ℝ) → ℝ` by integrating out the last coordinate at each step. -/
def finProdExp (F : (ℝ → ℝ) → ℝ) : ∀ (n : ℕ), ((Fin n → ℝ) → ℝ) → ℝ
  | 0, φ => φ Fin.elim0
  | n + 1, φ => finProdExp F n (fun x ↦ F (fun y ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y)))

/-- Evaluation of `finProdExp` in dimension `0`. -/
@[simp] theorem finProdExp_zero (F : (ℝ → ℝ) → ℝ) (φ : (Fin 0 → ℝ) → ℝ) :
    finProdExp F 0 φ = φ Fin.elim0 := by rfl

/-- Recursive evaluation of `finProdExp` in dimension `n + 1`. -/
@[simp] theorem finProdExp_succ (F : (ℝ → ℝ) → ℝ) (n : ℕ) (φ : (Fin (n + 1) → ℝ) → ℝ) :
    finProdExp F (n + 1) φ =
      finProdExp F n (fun x ↦ F (fun y ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y))) := by rfl

/-- Applying `F` along the last coordinate preserves global Lipschitz continuity with the same
Lipschitz constant. -/
theorem isLipFun_finProdExp_slice {F : (ℝ → ℝ) → ℝ}
    (hF : SublinearExpSpace (lipSubmodule ℝ) F) {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ}
    (hφ : IsLipFun φ) :
    IsLipFun (fun x : Fin n → ℝ ↦ F (fun y ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y))) := by
  obtain ⟨K, hK⟩ := isLipFun_iff.mp hφ
  refine isLipFun_iff.mpr ⟨K, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  have hmem : ∀ x : Fin n → ℝ,
      (fun y : ℝ ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y)) ∈ lipSubmodule ℝ := fun x ↦
    mem_lipSubmodule_iff.mpr (isLipFun_snoc_slice (isLipFun_iff.mpr ⟨K, hK⟩) x)
  rw [Real.dist_eq]
  have habs := hF.abs_sub_le (hmem x₁) (hmem x₂)
  have hle : ∀ y : ℝ,
      |φ (Fin.snoc (α := fun _ ↦ ℝ) x₁ y) - φ (Fin.snoc (α := fun _ ↦ ℝ) x₂ y)| ≤
        (K : ℝ) * dist x₁ x₂ := by
    intro y
    have h1 : |φ (Fin.snoc (α := fun _ ↦ ℝ) x₁ y) - φ (Fin.snoc (α := fun _ ↦ ℝ) x₂ y)| ≤
        (K : ℝ) * dist (Fin.snoc (α := fun _ ↦ ℝ) x₁ y) (Fin.snoc (α := fun _ ↦ ℝ) x₂ y) := by
      simpa [Real.dist_eq] using
        hK.dist_le_mul (Fin.snoc (α := fun _ ↦ ℝ) x₁ y) (Fin.snoc (α := fun _ ↦ ℝ) x₂ y)
    have h2 : dist (Fin.snoc (α := fun _ ↦ ℝ) x₁ y) (Fin.snoc (α := fun _ ↦ ℝ) x₂ y) ≤
        dist x₁ x₂ := by
      simpa [NNReal.coe_one, one_mul] using (lipschitzWith_snoc_left y).dist_le_mul x₁ x₂
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  have habs_mem :
      (fun y : ℝ ↦ |φ (Fin.snoc (α := fun _ ↦ ℝ) x₁ y) - φ (Fin.snoc (α := fun _ ↦ ℝ) x₂ y)|) ∈
        lipSubmodule ℝ :=
    hF.isLipClosed.abs_mem ((lipSubmodule ℝ).sub_mem (hmem x₁) (hmem x₂))
  exact habs.trans (hF.le_const habs_mem hle)

/-- For every `n`, `(Fin n → ℝ, lipSubmodule (Fin n → ℝ), finProdExp F n)` is a sublinear
expectation space whenever `(ℝ, lipSubmodule ℝ, F)` is one. -/
theorem sublinearExpSpace_finProdExp {F : (ℝ → ℝ) → ℝ}
    (hF : SublinearExpSpace (lipSubmodule ℝ) F) (n : ℕ) :
    SublinearExpSpace (lipSubmodule (Fin n → ℝ)) (finProdExp F n) := by
  induction n with
  | zero =>
    refine SublinearExpSpace.mk (isLipClosed_lipSubmodule (Fin 0 → ℝ)) ?_ ?_ ?_ ?_
    · intro φ ψ _ _ hle
      exact hle Fin.elim0
    · intro c
      rfl
    · intro φ ψ _ _
      exact le_rfl
    · intro c φ _ _
      rfl
  | succ n ih =>
    refine SublinearExpSpace.mk (isLipClosed_lipSubmodule (Fin (n + 1) → ℝ)) ?_ ?_ ?_ ?_
    · intro φ ψ hφ hψ hle
      have hφ' : IsLipFun φ := mem_lipSubmodule_iff.mp hφ
      have hψ' : IsLipFun ψ := mem_lipSubmodule_iff.mp hψ
      refine ih.mono (mem_lipSubmodule_iff.mpr (isLipFun_finProdExp_slice hF hφ'))
        (mem_lipSubmodule_iff.mpr (isLipFun_finProdExp_slice hF hψ')) fun x ↦ ?_
      exact hF.mono (mem_lipSubmodule_iff.mpr (isLipFun_snoc_slice hφ' x))
        (mem_lipSubmodule_iff.mpr (isLipFun_snoc_slice hψ' x)) fun y ↦
          hle (Fin.snoc (α := fun _ ↦ ℝ) x y)
    · intro c
      have hconst : (fun _ : Fin n → ℝ ↦ F (fun _ : ℝ ↦ c)) = fun _ ↦ c := by
        ext x
        exact hF.map_const c
      simpa only [finProdExp_succ, hconst] using ih.map_const c
    · intro φ ψ hφ hψ
      have hφ' : IsLipFun φ := mem_lipSubmodule_iff.mp hφ
      have hψ' : IsLipFun ψ := mem_lipSubmodule_iff.mp hψ
      have hstep : ∀ x : Fin n → ℝ,
          F (fun y ↦ (φ + ψ) (Fin.snoc (α := fun _ ↦ ℝ) x y)) ≤
            F (fun y ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y)) +
              F (fun y ↦ ψ (Fin.snoc (α := fun _ ↦ ℝ) x y)) := fun x ↦
        hF.map_add_le (mem_lipSubmodule_iff.mpr (isLipFun_snoc_slice hφ' x))
          (mem_lipSubmodule_iff.mpr (isLipFun_snoc_slice hψ' x))
      have hφs : (fun x ↦ F (fun y ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y))) ∈
          lipSubmodule (Fin n → ℝ) :=
        mem_lipSubmodule_iff.mpr (isLipFun_finProdExp_slice hF hφ')
      have hψs : (fun x ↦ F (fun y ↦ ψ (Fin.snoc (α := fun _ ↦ ℝ) x y))) ∈
          lipSubmodule (Fin n → ℝ) :=
        mem_lipSubmodule_iff.mpr (isLipFun_finProdExp_slice hF hψ')
      have hsum : (fun x ↦ F (fun y ↦ (φ + ψ) (Fin.snoc (α := fun _ ↦ ℝ) x y))) ∈
          lipSubmodule (Fin n → ℝ) :=
        mem_lipSubmodule_iff.mpr (isLipFun_finProdExp_slice hF (hφ'.add hψ'))
      exact (ih.mono hsum ((lipSubmodule (Fin n → ℝ)).add_mem hφs hψs) hstep).trans
        (ih.map_add_le hφs hψs)
    · intro c φ hc hφ
      have hφ' : IsLipFun φ := mem_lipSubmodule_iff.mp hφ
      have hsmul : (fun x : Fin n → ℝ ↦ F (fun y ↦ (c • φ) (Fin.snoc (α := fun _ ↦ ℝ) x y))) =
          fun x ↦ c * F (fun y ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y)) := by
        ext x
        exact hF.map_smul_of_nonneg hc (mem_lipSubmodule_iff.mpr (isLipFun_snoc_slice hφ' x))
      simpa only [finProdExp_succ, hsmul] using
        ih.map_smul_of_nonneg hc (mem_lipSubmodule_iff.mpr (isLipFun_finProdExp_slice hF hφ'))

/-- Lifting an `n`-dimensional function to `n + 1` dimensions via `Fin.init` preserves
`finProdExp`. -/
theorem finProdExp_lift {F : (ℝ → ℝ) → ℝ} (hF : SublinearExpSpace (lipSubmodule ℝ) F)
    {n : ℕ} (φ : (Fin n → ℝ) → ℝ) :
    finProdExp F (n + 1) (fun v ↦ φ (Fin.init v)) = finProdExp F n φ := by
  rw [finProdExp_succ]
  have heq : (fun x : Fin n → ℝ ↦ F (fun y ↦ φ (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) x y)))) =
      φ := by
    ext x
    simpa only [Fin.init_snoc] using hF.map_const (φ x)
  rw [heq]

private theorem finProdExp_restrictFin_add {F : (ℝ → ℝ) → ℝ}
    (hF : SublinearExpSpace (lipSubmodule ℝ) F) {m : ℕ} (k : ℕ) (φ : (Fin m → ℝ) → ℝ) :
    finProdExp F (m + k) (fun v ↦ φ (restrictFin (Nat.le_add_right m k) v)) =
      finProdExp F m φ := by
  induction k with
  | zero =>
    congr 1
  | succ k ih =>
    have hstep :
        (fun v : Fin ((m + k) + 1) → ℝ ↦ φ (restrictFin (Nat.le_add_right m (k + 1)) v)) =
          fun v ↦ (fun u : Fin (m + k) → ℝ ↦ φ (restrictFin (Nat.le_add_right m k) u))
            (Fin.init v) := by
      ext v
      rfl
    exact (congrArg (finProdExp F ((m + k) + 1)) hstep).trans
      ((finProdExp_lift hF _).trans ih)

private theorem finProdExp_restrict_eq_of_le {F : (ℝ → ℝ) → ℝ}
    (hF : SublinearExpSpace (lipSubmodule ℝ) F) {m n : ℕ} (hmn : m ≤ n)
    {φ : (Fin m → ℝ) → ℝ} {ψ : (Fin n → ℝ) → ℝ}
    (h : ∀ ω : ℕ → ℝ, φ (fun i : Fin m ↦ ω i.1) = ψ (fun j : Fin n ↦ ω j.1)) :
    finProdExp F m φ = finProdExp F n ψ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hψ : ψ = fun v : Fin (m + k) → ℝ ↦ φ (restrictFin (Nat.le_add_right m k) v) := by
    ext v
    let ω : ℕ → ℝ := fun r ↦ if hr : r < m + k then v ⟨r, hr⟩ else 0
    have hv : (fun j : Fin (m + k) ↦ ω j.1) = v := by
      ext j
      simp [ω, j.2]
    have hu : (fun i : Fin m ↦ ω i.1) = restrictFin (Nat.le_add_right m k) v := by
      ext i
      have hi : i.1 < m + k := i.2.trans_le (Nat.le_add_right m k)
      simp [ω, restrictFin, hi]
    simpa [hv, hu] using (h ω).symm
  rw [hψ, finProdExp_restrictFin_add hF k φ]

/-- Consistency of `finProdExp` across cylinder representations of different dimensions. -/
theorem finProdExp_restrict_eq {F : (ℝ → ℝ) → ℝ} (hF : SublinearExpSpace (lipSubmodule ℝ) F)
    {m n : ℕ} {φ : (Fin m → ℝ) → ℝ} {ψ : (Fin n → ℝ) → ℝ}
    (h : ∀ ω : ℕ → ℝ, φ (fun i : Fin m ↦ ω i.1) = ψ (fun j : Fin n ↦ ω j.1)) :
    finProdExp F m φ = finProdExp F n ψ := by
  rcases le_total m n with hmn | hnm
  · exact finProdExp_restrict_eq_of_le hF hmn h
  · exact (finProdExp_restrict_eq_of_le hF hnm fun ω ↦ (h ω).symm).symm

/-- Every single-coordinate marginal of `finProdExp F n` equals `F`. -/
theorem finProdExp_coord {F : (ℝ → ℝ) → ℝ} (hF : SublinearExpSpace (lipSubmodule ℝ) F)
    {n : ℕ} (i : Fin n) (φ : ℝ → ℝ) :
    finProdExp F n (fun v ↦ φ (v i)) = F φ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [finProdExp_succ]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hconst :
          (fun x : Fin n → ℝ ↦ F (fun y ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y (Fin.last n)))) =
            fun _ ↦ F φ := by
        ext x
        simp [Fin.snoc_last]
      rw [hconst]
      exact (sublinearExpSpace_finProdExp hF n).map_const (F φ)
    · have hcast :
          (fun x : Fin n → ℝ ↦ F (fun y ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) x y j.castSucc))) =
            fun x ↦ φ (x j) := by
        ext x
        simpa [Fin.snoc_castSucc] using hF.map_const (φ (x j))
      rw [hcast]
      exact ih j

end FinProdExp

/-! ### 2. Cylinder Lipschitz observable space on `ℕ → ℝ` -/

section CylinderLip

/-- A real-valued function on `ℕ → ℝ` is cylinder Lipschitz if it depends only on finitely many
initial coordinates via a globally Lipschitz function on `Fin n → ℝ`. -/
def IsCylinderLip (f : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ (n : ℕ) (φ : (Fin n → ℝ) → ℝ), IsLipFun φ ∧ ∀ ω : ℕ → ℝ, f ω = φ (fun i : Fin n ↦ ω i.1)

/-- Definitional unfolding of `IsCylinderLip`. -/
theorem isCylinderLip_def (f : (ℕ → ℝ) → ℝ) :
    IsCylinderLip f =
      (∃ (n : ℕ) (φ : (Fin n → ℝ) → ℝ),
        IsLipFun φ ∧ ∀ ω : ℕ → ℝ, f ω = φ (fun i : Fin n ↦ ω i.1)) := by rfl

/-- Characterization of `IsCylinderLip`. -/
@[simp] theorem isCylinderLip_iff {f : (ℕ → ℝ) → ℝ} :
    IsCylinderLip f ↔
      ∃ (n : ℕ) (φ : (Fin n → ℝ) → ℝ),
        IsLipFun φ ∧ ∀ ω : ℕ → ℝ, f ω = φ (fun i : Fin n ↦ ω i.1) := by rfl

/-- The real vector space of cylinder Lipschitz functions on `ℕ → ℝ`. -/
def cylinderLipSubmodule : Submodule ℝ ((ℕ → ℝ) → ℝ) where
  carrier := {f : (ℕ → ℝ) → ℝ | IsCylinderLip f}
  add_mem' := by
    rintro f g ⟨m₁, φ₁, hφ₁, hf⟩ ⟨m₂, φ₂, hφ₂, hg⟩
    refine ⟨max m₁ m₂,
      fun v ↦ φ₁ (restrictFin (le_max_left m₁ m₂) v) + φ₂ (restrictFin (le_max_right m₁ m₂) v),
      (hφ₁.comp (lipschitzWith_restrictFin (le_max_left m₁ m₂))).add
        (hφ₂.comp (lipschitzWith_restrictFin (le_max_right m₁ m₂))),
      fun ω ↦ ?_⟩
    exact congrArg₂ (· + ·) (hf ω) (hg ω)
  zero_mem' := ⟨0, fun _ ↦ 0, isLipFun_const 0, fun _ ↦ rfl⟩
  smul_mem' := by
    rintro c f ⟨m, φ, hφ, hf⟩
    refine ⟨m, fun v ↦ c * φ v, hφ.smul c, fun ω ↦ ?_⟩
    exact congrArg (c * ·) (hf ω)

/-- Membership in `cylinderLipSubmodule` is equivalent to `IsCylinderLip`. -/
@[simp] theorem mem_cylinderLipSubmodule_iff {f : (ℕ → ℝ) → ℝ} :
    f ∈ cylinderLipSubmodule ↔ IsCylinderLip f := by rfl

/-- `cylinderLipSubmodule` is closed under compositions with finite-dimensional globally Lipschitz
functions. -/
theorem isLipClosed_cylinderLipSubmodule : IsLipClosed cylinderLipSubmodule := by
  rw [isLipClosed_iff]
  intro k X φ hX hφ
  choose m ψ hψ hXeq using fun j ↦ (mem_cylinderLipSubmodule_iff.mp (hX j))
  let N : ℕ := Finset.univ.sup m
  have hle : ∀ j : Fin k, m j ≤ N := fun j ↦ Finset.le_sup (f := m) (Finset.mem_univ j)
  let g : Fin k → (Fin N → ℝ) → ℝ := fun j v ↦ ψ j (restrictFin (hle j) v)
  have hg : ∀ j : Fin k, IsLipFun (g j) := fun j ↦
    (hψ j).comp (lipschitzWith_restrictFin (hle j))
  refine mem_cylinderLipSubmodule_iff.mpr ⟨N, fun v ↦ φ (fun j ↦ g j v), hφ.comp_pi hg, fun ω ↦ ?_⟩
  dsimp only
  congr 1
  ext j
  exact hXeq j ω

/-- Every coordinate projection `ω ↦ ω k` belongs to `cylinderLipSubmodule`. -/
theorem coord_mem_cylinderLipSubmodule (k : ℕ) :
    (fun ω : ℕ → ℝ ↦ ω k) ∈ cylinderLipSubmodule :=
  mem_cylinderLipSubmodule_iff.mpr
    ⟨k + 1, fun v ↦ v (Fin.last k), isLipFun_coord (Fin.last k), fun _ ↦ rfl⟩

end CylinderLip

/-! ### 3. Countable product sublinear expectation and i.i.d. coordinate existence -/

section ProdSublinearExp

/-- Countable product sublinear expectation on `ℕ → ℝ`, evaluated on each cylinder Lipschitz
function via `finProdExp` and extended by `0` outside `cylinderLipSubmodule`. -/
noncomputable def prodSublinearExp (F : (ℝ → ℝ) → ℝ) (f : (ℕ → ℝ) → ℝ) : ℝ :=
  @dite ℝ (IsCylinderLip f) (Classical.propDecidable _)
    (fun h ↦ finProdExp F (isCylinderLip_iff.mp h).choose
      (isCylinderLip_iff.mp h).choose_spec.choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `prodSublinearExp`. -/
theorem prodSublinearExp_def (F : (ℝ → ℝ) → ℝ) :
    prodSublinearExp F =
      fun f ↦ @dite ℝ (IsCylinderLip f) (Classical.propDecidable _)
        (fun h ↦ finProdExp F (isCylinderLip_iff.mp h).choose
          (isCylinderLip_iff.mp h).choose_spec.choose)
        (fun _ ↦ 0) := by
  rfl

/-- `prodSublinearExp F` evaluates any cylinder Lipschitz observable via its finite-dimensional
representative, independently of the chosen dimension and representation. -/
theorem prodSublinearExp_eq {F : (ℝ → ℝ) → ℝ} (hF : SublinearExpSpace (lipSubmodule ℝ) F)
    {f : (ℕ → ℝ) → ℝ} {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipFun φ)
    (hf : ∀ ω : ℕ → ℝ, f ω = φ (fun i : Fin n ↦ ω i.1)) :
    prodSublinearExp F f = finProdExp F n φ := by
  have hcyl : IsCylinderLip f := ⟨n, φ, hφ, hf⟩
  rw [prodSublinearExp_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hcyl)]
  refine finProdExp_restrict_eq hF fun ω ↦ ?_
  exact ((isCylinderLip_iff.mp hcyl).choose_spec.choose_spec.2 ω).symm.trans (hf ω)

/-- `(ℕ → ℝ, cylinderLipSubmodule, prodSublinearExp F)` forms a sublinear expectation space
whenever `(ℝ, lipSubmodule ℝ, F)` is one. -/
theorem sublinearExpSpace_prodSublinearExp {F : (ℝ → ℝ) → ℝ}
    (hF : SublinearExpSpace (lipSubmodule ℝ) F) :
    SublinearExpSpace cylinderLipSubmodule (prodSublinearExp F) := by
  refine SublinearExpSpace.mk isLipClosed_cylinderLipSubmodule ?_ ?_ ?_ ?_
  · intro f g hf_mem hg_mem hle
    obtain ⟨m₁, φ₁, hφ₁, hf⟩ := mem_cylinderLipSubmodule_iff.mp hf_mem
    obtain ⟨m₂, φ₂, hφ₂, hg⟩ := mem_cylinderLipSubmodule_iff.mp hg_mem
    let N : ℕ := max m₁ m₂
    let ψ₁ : (Fin N → ℝ) → ℝ := fun v ↦ φ₁ (restrictFin (le_max_left m₁ m₂) v)
    let ψ₂ : (Fin N → ℝ) → ℝ := fun v ↦ φ₂ (restrictFin (le_max_right m₁ m₂) v)
    have hψ₁ : IsLipFun ψ₁ := hφ₁.comp (lipschitzWith_restrictFin (le_max_left m₁ m₂))
    have hψ₂ : IsLipFun ψ₂ := hφ₂.comp (lipschitzWith_restrictFin (le_max_right m₁ m₂))
    rw [prodSublinearExp_eq hF hψ₁ hf, prodSublinearExp_eq hF hψ₂ hg]
    refine (sublinearExpSpace_finProdExp hF N).mono
      (mem_lipSubmodule_iff.mpr hψ₁) (mem_lipSubmodule_iff.mpr hψ₂) fun v ↦ ?_
    let ω : ℕ → ℝ := fun r ↦ if hr : r < N then v ⟨r, hr⟩ else 0
    have hv₁ : (fun i : Fin m₁ ↦ ω i.1) = restrictFin (le_max_left m₁ m₂) v := by
      ext i
      have hi : i.1 < N := i.2.trans_le (le_max_left m₁ m₂)
      simp [ω, restrictFin, hi]
    have hv₂ : (fun i : Fin m₂ ↦ ω i.1) = restrictFin (le_max_right m₁ m₂) v := by
      ext i
      have hi : i.1 < N := i.2.trans_le (le_max_right m₁ m₂)
      simp [ω, restrictFin, hi]
    have h1 : ψ₁ v = f ω := by rw [hf ω, hv₁]
    have h2 : ψ₂ v = g ω := by rw [hg ω, hv₂]
    rw [h1, h2]
    exact hle ω
  · intro c
    rw [prodSublinearExp_eq hF (isLipFun_const c) (fun _ ↦ rfl), finProdExp_zero]
  · intro f g hf_mem hg_mem
    obtain ⟨m₁, φ₁, hφ₁, hf⟩ := mem_cylinderLipSubmodule_iff.mp hf_mem
    obtain ⟨m₂, φ₂, hφ₂, hg⟩ := mem_cylinderLipSubmodule_iff.mp hg_mem
    let N : ℕ := max m₁ m₂
    let ψ₁ : (Fin N → ℝ) → ℝ := fun v ↦ φ₁ (restrictFin (le_max_left m₁ m₂) v)
    let ψ₂ : (Fin N → ℝ) → ℝ := fun v ↦ φ₂ (restrictFin (le_max_right m₁ m₂) v)
    have hψ₁ : IsLipFun ψ₁ := hφ₁.comp (lipschitzWith_restrictFin (le_max_left m₁ m₂))
    have hψ₂ : IsLipFun ψ₂ := hφ₂.comp (lipschitzWith_restrictFin (le_max_right m₁ m₂))
    have hfg : ∀ ω : ℕ → ℝ, (f + g) ω = (ψ₁ + ψ₂) (fun i : Fin N ↦ ω i.1) := fun ω ↦
      congrArg₂ (· + ·) (hf ω) (hg ω)
    rw [prodSublinearExp_eq hF (hψ₁.add hψ₂) hfg, prodSublinearExp_eq hF hψ₁ hf,
      prodSublinearExp_eq hF hψ₂ hg]
    exact (sublinearExpSpace_finProdExp hF N).map_add_le
      (mem_lipSubmodule_iff.mpr hψ₁) (mem_lipSubmodule_iff.mpr hψ₂)
  · intro c f hc hf_mem
    obtain ⟨m, φ, hφ, hf⟩ := mem_cylinderLipSubmodule_iff.mp hf_mem
    have hcf : ∀ ω : ℕ → ℝ, (c • f) ω = (fun v ↦ c * φ v) (fun i : Fin m ↦ ω i.1) := fun ω ↦
      congrArg (c * ·) (hf ω)
    rw [prodSublinearExp_eq hF (hφ.smul c) hcf, prodSublinearExp_eq hF hφ hf]
    exact (sublinearExpSpace_finProdExp hF m).map_smul_of_nonneg hc
      (mem_lipSubmodule_iff.mpr hφ)

/-- Every coordinate projection on `(ℕ → ℝ, cylinderLipSubmodule, prodSublinearExp F)` has
sublinear distribution `F`. -/
theorem identicallyDistributed_coord {F : (ℝ → ℝ) → ℝ}
    (hF : SublinearExpSpace (lipSubmodule ℝ) F) (k : ℕ) {φ : ℝ → ℝ} (hφ : IsLipFun φ) :
    prodSublinearExp F (fun ω ↦ φ (ω k)) = F φ := by
  have hψ : IsLipFun (fun v : Fin (k + 1) → ℝ ↦ φ (v (Fin.last k))) :=
    hφ.comp (LipschitzWith.eval (Fin.last k))
  have hf : ∀ ω : ℕ → ℝ, φ (ω k) = (fun v : Fin (k + 1) → ℝ ↦ φ (v (Fin.last k)))
      (fun i : Fin (k + 1) ↦ ω i.1) := fun _ ↦ rfl
  rw [prodSublinearExp_eq hF hψ hf]
  exact finProdExp_coord hF (Fin.last k) φ

private theorem lipschitzWith_init_last (k : ℕ) :
    LipschitzWith 1
      (fun v : Fin (k + 1) → ℝ ↦ (Fin.init v, fun _ : Fin 1 ↦ v (Fin.last k))) := by
  have hlast : LipschitzWith 1 (fun v : Fin (k + 1) → ℝ ↦ fun _ : Fin 1 ↦ v (Fin.last k)) := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro _
    exact dist_le_pi_dist v₁ v₂ (Fin.last k)
  simpa using lipschitzWith_init.prodMk hlast

/-- The coordinate projections `k ↦ (ω ↦ ω k)` form an independent sequence under
`prodSublinearExp F`. -/
theorem isIndependentSeq_coord {F : (ℝ → ℝ) → ℝ}
    (hF : SublinearExpSpace (lipSubmodule ℝ) F) :
    IsIndependentSeq (prodSublinearExp F) (fun k ω ↦ ω k) := by
  rw [isIndependentSeq_iff]
  intro k _
  rw [isIndependentVec_iff]
  intro φ hφ
  let Φ : (Fin (k + 1) → ℝ) → ℝ := fun v ↦ φ (Fin.init v, fun _ ↦ v (Fin.last k))
  have hΦ : IsLipFun Φ := hφ.comp (lipschitzWith_init_last k)
  let ψ : (Fin k → ℝ) → ℝ := fun x ↦ F (fun y ↦ Φ (Fin.snoc (α := fun _ ↦ ℝ) x y))
  have hψ : IsLipFun ψ := isLipFun_finProdExp_slice hF hΦ
  have hlhs : prodSublinearExp F (fun ω ↦ φ (fun i : Fin k ↦ ω i.1, fun _ : Fin 1 ↦ ω k)) =
      finProdExp F k ψ := by
    have hrep : ∀ ω : ℕ → ℝ,
        φ (fun i : Fin k ↦ ω i.1, fun _ : Fin 1 ↦ ω k) = Φ (fun i : Fin (k + 1) ↦ ω i.1) :=
      fun _ ↦ rfl
    rw [prodSublinearExp_eq hF hΦ hrep, finProdExp_succ]
  have hinner : ∀ ω : ℕ → ℝ,
      prodSublinearExp F (fun ω' ↦ φ (fun i : Fin k ↦ ω i.1, fun _ : Fin 1 ↦ ω' k)) =
        ψ (fun i : Fin k ↦ ω i.1) := by
    intro ω
    let x : Fin k → ℝ := fun i ↦ ω i.1
    have hslice : IsLipFun (fun y : ℝ ↦ φ (x, fun _ : Fin 1 ↦ y)) := by
      have heq : (fun y : ℝ ↦ φ (x, fun _ : Fin 1 ↦ y)) =
          fun y ↦ Φ (Fin.snoc (α := fun _ ↦ ℝ) x y) := by
        ext y
        simp [Φ, Fin.init_snoc, Fin.snoc_last]
      rw [heq]
      exact isLipFun_snoc_slice hΦ x
    rw [identicallyDistributed_coord hF k hslice]
    dsimp only [ψ, Φ]
    congr 1
    ext y
    simp [x, Fin.init_snoc, Fin.snoc_last]
  have hrhs : prodSublinearExp F
        (fun ω ↦ prodSublinearExp F
          (fun ω' ↦ φ (fun i : Fin k ↦ ω i.1, fun _ : Fin 1 ↦ ω' k))) =
      finProdExp F k ψ :=
    prodSublinearExp_eq hF hψ hinner
  exact hlhs.trans hrhs.symm

/-- The coordinate projections `k ↦ (ω ↦ ω k)` form an i.i.d. sequence under
`prodSublinearExp F`. -/
theorem isIIDSeq_coord {F : (ℝ → ℝ) → ℝ}
    (hF : SublinearExpSpace (lipSubmodule ℝ) F) :
    IsIIDSeq (prodSublinearExp F) (fun k ω ↦ ω k) := by
  rw [isIIDSeq_iff]
  refine ⟨isIndependentSeq_coord hF, fun k ↦ identicallyDistributed_iff.mpr fun φ hφ ↦ ?_⟩
  exact (identicallyDistributed_coord hF k hφ).trans (identicallyDistributed_coord hF 0 hφ).symm

private theorem isIndependent1D_of_isIndependentVec_one {Ω : Type*} {E : (Ω → ℝ) → ℝ}
    {X Y : Ω → ℝ}
    (h : IsIndependentVec E (fun _ : Fin 1 ↦ X) (fun _ : Fin 1 ↦ Y)) :
    IsIndependent1D E X Y := by
  rw [isIndependent1D_iff]
  intro φ hφ
  have hmap : LipschitzWith 1 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0, p.2 0)) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
    exact ⟨(dist_le_pi_dist p.1 q.1 0).trans (le_max_left _ _),
      (dist_le_pi_dist p.2 q.2 0).trans (le_max_right _ _)⟩
  exact (isIndependentVec_iff.mp h) (fun p ↦ φ (p.1 0, p.2 0)) (hφ.comp hmap)

/-- Existence of a countable i.i.d. sequence on `(ℕ → ℝ, cylinderLipSubmodule, E_prod)` with
prescribed one-dimensional sublinear distribution matching a given `X ∈ 𝓗`. -/
theorem exists_iid_seq_of_sublinearExpSpace {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    ∃ (E_prod : ((ℕ → ℝ) → ℝ) → ℝ) (Y : ℕ → (ℕ → ℝ) → ℝ),
      SublinearExpSpace cylinderLipSubmodule E_prod ∧
      (∀ k, Y k ∈ cylinderLipSubmodule) ∧
      IsIIDSeq E_prod Y ∧
      (∀ k, IdenticallyDistributed E_prod (Y k) E X) := by
  have hF : SublinearExpSpace (lipSubmodule ℝ) (sublinearDist1D E X) :=
    sublinearExpSpace_sublinearDist1D hE hX
  refine ⟨prodSublinearExp (sublinearDist1D E X), fun k ω ↦ ω k,
    sublinearExpSpace_prodSublinearExp hF, coord_mem_cylinderLipSubmodule,
    isIIDSeq_coord hF, fun k ↦ identicallyDistributed_iff.mpr fun φ hφ ↦ ?_⟩
  simpa only [sublinearDist1D_apply] using identicallyDistributed_coord hF k hφ

/-- Explicit two-variable independent copy realization on the canonical product space
`(ℕ → ℝ, cylinderLipSubmodule, prodSublinearExp (sublinearDist1D E X))`. -/
theorem prodSublinearExp_indep_copy {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    SublinearExpSpace cylinderLipSubmodule (prodSublinearExp (sublinearDist1D E X)) ∧
    IdenticallyDistributed (prodSublinearExp (sublinearDist1D E X)) (fun ω ↦ ω 0) E X ∧
    IdenticallyDistributed (prodSublinearExp (sublinearDist1D E X)) (fun ω ↦ ω 1) E X ∧
    IsIndependent1D (prodSublinearExp (sublinearDist1D E X)) (fun ω ↦ ω 0) (fun ω ↦ ω 1) := by
  have hF : SublinearExpSpace (lipSubmodule ℝ) (sublinearDist1D E X) :=
    sublinearExpSpace_sublinearDist1D hE hX
  refine ⟨sublinearExpSpace_prodSublinearExp hF,
    identicallyDistributed_iff.mpr fun φ hφ ↦ by
      simpa only [sublinearDist1D_apply] using identicallyDistributed_coord hF 0 hφ,
    identicallyDistributed_iff.mpr fun φ hφ ↦ by
      simpa only [sublinearDist1D_apply] using identicallyDistributed_coord hF 1 hφ, ?_⟩
  have hvec := (isIndependentSeq_iff.mp (isIndependentSeq_coord hF)) 1 le_rfl
  have h0 : (fun i : Fin 1 ↦ fun ω : ℕ → ℝ ↦ ω i.1) = fun _ : Fin 1 ↦ fun ω : ℕ → ℝ ↦ ω 0 := by
    ext i ω
    simp [Fin.eq_zero i]
  rw [h0] at hvec
  exact isIndependent1D_of_isIndependentVec_one hvec

/-- Existence of a two-variable independent copy pair on `(ℕ → ℝ, cylinderLipSubmodule, E_prod)`
with marginal distribution matching `X ∈ 𝓗`. -/
theorem exists_indep_copy {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    ∃ (E_prod : ((ℕ → ℝ) → ℝ) → ℝ) (Y₁ Y₂ : (ℕ → ℝ) → ℝ),
      SublinearExpSpace cylinderLipSubmodule E_prod ∧
      Y₁ ∈ cylinderLipSubmodule ∧
      Y₂ ∈ cylinderLipSubmodule ∧
      IdenticallyDistributed E_prod Y₁ E X ∧
      IdenticallyDistributed E_prod Y₂ E X ∧
      IsIndependent1D E_prod Y₁ Y₂ := by
  obtain ⟨hSpace, hY₁, hY₂, hInd⟩ := prodSublinearExp_indep_copy hE hX
  exact ⟨prodSublinearExp (sublinearDist1D E X), fun ω ↦ ω 0, fun ω ↦ ω 1,
    hSpace, coord_mem_cylinderLipSubmodule 0, coord_mem_cylinderLipSubmodule 1, hY₁, hY₂, hInd⟩

end ProdSublinearExp

end Papers.arxiv_2301_05354
