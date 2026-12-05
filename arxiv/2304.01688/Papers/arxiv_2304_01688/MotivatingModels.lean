module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.QuadraticAssignment
public import PaperLib.Optimization.Scheduling.SingleMachine
public import Papers.arxiv_2304_01688.Basic

import TauCeti.Data.EReal.Operations

/-!
# Motivating Discrete and Piecewise-Linear Optimization Models

Assignment-matrix models and motivating applications from Section 2.2 of `arXiv:2304.01688v1`
(`Generalization_OR.tex`, lines 134--225):

1. **Permutation assignment matrices**: `Papers.arxiv_2304_01688.IsPermAssignMatrix`,
   `Papers.arxiv_2304_01688.permAssignMatrix`, and bijection with `Equiv.Perm`
   (`Papers.arxiv_2304_01688.isPermAssignMatrix_iff_exists_permAssignMatrix`).
2. **Single-machine scheduling**: position-weighted completion-time identity
   `Papers.arxiv_2304_01688.sum_completion_permAssignMatrix_eq_totalCompletionTime`,
   `Papers.arxiv_2304_01688.iInf_permAssignMatrix_completion_eq_iInf_totalCompletionTime`, and
   the interval $\Gamma$-counterpart
   `Papers.arxiv_2304_01688.gammaCounterpart_scheduling_interval_eq`.
3. **Quadratic assignment (QAP)**: Koopmans--Beckmann and Lawler identities
   (`Papers.arxiv_2304_01688.sum_koopmansBeckmann_permAssignMatrix_eq`,
   `Papers.arxiv_2304_01688.sum_quadAssignment_permAssignMatrix_eq`,
   `Papers.arxiv_2304_01688.iInf_permAssignMatrix_qap_eq_minQuadAssignmentCost`) and flow-interval
   $\Gamma$-counterpart `Papers.arxiv_2304_01688.gammaCounterpart_qap_interval_eq`.
4. **Logistics deadline tardiness**: tardiness identity
   `Papers.arxiv_2304_01688.sum_max_deadline_eq_sum_tardiness`, interval supremum
   `Papers.arxiv_2304_01688.gammaTermSup_tardiness_Icc_eq`, and due-date $\Gamma$-counterpart
   `Papers.arxiv_2304_01688.gammaCounterpart_deadline_interval_eq`.

## Source correspondence

- `Generalization_OR.tex` (`\label{Sec:General}`, lines 134--225):
  `\label{Prob:WeightedScheduling}`, and
  `\label{Prob:UncertainBounds}`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private `EReal` helpers -/

section Helpers

private lemma coe_finset_sum_ereal {γ : Type*} (s : Finset γ) (g : γ → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma coe_iInf_finite_ereal {κ : Type*} [Finite κ] [Nonempty κ] (g : κ → ℝ) :
    ((⨅ k : κ, g k : ℝ) : EReal) = ⨅ k : κ, (g k : EReal) := by
  let _ := Fintype.ofFinite κ
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hle : ∀ k : κ, g k₀ ≤ g k := fun k ↦ hk₀ ▸ Finset.inf'_le g (Finset.mem_univ k)
  have hleast : IsLeast (Set.range g) (g k₀) :=
    ⟨⟨k₀, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  have heq : (⨅ k : κ, g k) = g k₀ := hleast.csInf_eq
  rw [heq]
  exact le_antisymm (le_iInf fun k ↦ EReal.coe_le_coe_iff.mpr (hle k)) (iInf_le _ k₀)

end Helpers

/-! ### Section 3: Motivating models (scheduling, quadratic assignment, and logistics deadlines) -/

section MotivatingModels

/-- Binary assignment matrix predicate: every entry `x i j` lies in `{0, 1}`, every column sums to
`1`, and every row sums to `1`. -/
def IsPermAssignMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (x : Matrix ι κ ℝ) : Prop :=
  (∀ i j, Optimization.IsBinary (x i j)) ∧
    (∀ j, ∑ i : ι, x i j = 1) ∧ (∀ i, ∑ j : κ, x i j = 1)

lemma isPermAssignMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] (x : Matrix ι κ ℝ) :
    IsPermAssignMatrix x =
      ((∀ i j, Optimization.IsBinary (x i j)) ∧
        (∀ j, ∑ i : ι, x i j = 1) ∧ (∀ i, ∑ j : κ, x i j = 1)) := rfl

@[simp, grind =]
lemma isPermAssignMatrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {x : Matrix ι κ ℝ} :
    IsPermAssignMatrix x ↔
      (∀ i j, Optimization.IsBinary (x i j)) ∧
        (∀ j, ∑ i : ι, x i j = 1) ∧ (∀ i, ∑ j : κ, x i j = 1) := Iff.rfl

/-- Entries of any `IsPermAssignMatrix` are nonnegative. -/
theorem IsPermAssignMatrix.nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {x : Matrix ι κ ℝ}
    (hx : IsPermAssignMatrix x) (i : ι) (j : κ) : 0 ≤ x i j :=
  (hx.1 i j).nonneg

/-- Permutation assignment matrix associated with `σ : Equiv.Perm ι`, having entry `1` at `(i, j)`
when `σ i = j` and `0` otherwise. -/
def permAssignMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

lemma permAssignMatrix_def {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    permAssignMatrix σ = Matrix.of fun i j ↦ if σ i = j then 1 else 0 := rfl

@[simp, grind =]
lemma permAssignMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    permAssignMatrix σ i j = if σ i = j then 1 else 0 := rfl

/-- `permAssignMatrix σ` agrees with `Equiv.Perm.permMatrix ℝ σ`. -/
theorem permAssignMatrix_eq_permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    permAssignMatrix σ = σ.permMatrix ℝ := by
  ext i j
  simp [permAssignMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, eq_comm]

/-- Every `permAssignMatrix σ` satisfies `IsPermAssignMatrix`. -/
theorem isPermAssignMatrix_permAssignMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : IsPermAssignMatrix (permAssignMatrix σ) := by
  refine ⟨fun i j ↦ Optimization.isBinary_ite (σ i = j), fun j ↦ ?_, fun i ↦ by simp⟩
  simp_rw [permAssignMatrix_apply]
  have hcol : (∑ i : ι, if σ i = j then (1 : ℝ) else 0) =
      ∑ i : ι, if i = σ.symm j then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [σ.eq_symm_apply]
  rw [hcol]
  simp

private lemma existsUnique_eq_one_of_sum_binary_eq_one {α : Type*} [Fintype α] {g : α → ℝ}
    (hbin : ∀ a, Optimization.IsBinary (g a)) (hsum : ∑ a : α, g a = 1) :
    ∃ a : α, g a = 1 ∧ ∀ b : α, b ≠ a → g b = 0 := by
  classical
  have hne : ∃ a : α, g a = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ a : α, g a = 0 := Finset.sum_eq_zero fun a _ ↦
      (hbin a).eq_zero_of_ne_one (hall a)
    linarith
  obtain ⟨a, ha1⟩ := hne
  refine ⟨a, ha1, fun b hba ↦ ?_⟩
  rcases (Optimization.isBinary_iff (g b)).mp (hbin b) with hb0 | hb1
  · exact hb0
  · have hrest : 0 ≤ ∑ c ∈ (Finset.univ.erase a).erase b, g c :=
      Finset.sum_nonneg fun c _ ↦ (hbin c).nonneg
    have hsplit : ∑ c : α, g c = g a + (g b + ∑ c ∈ (Finset.univ.erase a).erase b, g c) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]
    linarith

/-- Square binary assignment matrices on a finite index type `ι` correspond bijectively to
permutation matrices `permAssignMatrix σ`. -/
theorem isPermAssignMatrix_iff_exists_permAssignMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : Matrix ι ι ℝ} :
    IsPermAssignMatrix x ↔ ∃ σ : Equiv.Perm ι, x = permAssignMatrix σ := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hrow : ∀ i : ι, ∃ j : ι, x i j = 1 ∧ ∀ j' : ι, j' ≠ j → x i j' = 0 :=
      fun i ↦ existsUnique_eq_one_of_sum_binary_eq_one (hx.1 i) (hx.2.2 i)
    have hcol : ∀ j : ι, ∃ i : ι, x i j = 1 ∧ ∀ i' : ι, i' ≠ i → x i' j = 0 :=
      fun j ↦ existsUnique_eq_one_of_sum_binary_eq_one (fun i ↦ hx.1 i j) (hx.2.1 j)
    choose f hf1 hf0 using hrow
    have hfinj : Function.Injective f := fun i₁ i₂ hfeq ↦ by
      by_contra hne
      obtain ⟨i₀, _, hi₀_uniq⟩ := hcol (f i₁)
      by_cases hi₁ : i₁ = i₀
      · subst hi₁
        have hzero := hi₀_uniq i₂ (Ne.symm hne)
        rw [hfeq, hf1 i₂] at hzero
        norm_num at hzero
      · have hzero := hi₀_uniq i₁ hi₁
        rw [hf1 i₁] at hzero
        norm_num at hzero
    let σ : Equiv.Perm ι := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
    refine ⟨σ, Matrix.ext fun i j ↦ ?_⟩
    have hσ : σ i = f i := rfl
    rw [permAssignMatrix_apply, hσ]
    by_cases hfj : f i = j
    · subst hfj; simp [hf1 i]
    · have hji : j ≠ f i := Ne.symm hfj
      simp [hfj, hf0 i j hji]
  · rintro ⟨σ, rfl⟩
    exact isPermAssignMatrix_permAssignMatrix σ

private lemma totalCompletionTimeAux_eq_nsmul_add {J R : Type*} [AddCommMonoid R]
    (p : J → R) (t : R) (π : List J) :
    Scheduling.totalCompletionTimeAux p t π =
      π.length • t + Scheduling.totalCompletionTime p π := by
  induction π generalizing t with
  | nil => simp
  | cons j js ih =>
    rw [Scheduling.totalCompletionTimeAux_cons, Scheduling.totalCompletionTime_cons,
      ih (t + p j), ih (p j), nsmul_add, List.length_cons, add_nsmul, one_nsmul]
    ac_rfl

private lemma totalCompletionTime_map_finRange_eq {J : Type*} {m : ℕ} (p : J → ℝ)
    (g : Fin m → J) :
    Scheduling.totalCompletionTime p ((List.finRange m).map g) =
      ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * p (g i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, Scheduling.totalCompletionTime_cons,
      totalCompletionTimeAux_eq_nsmul_add, List.length_map, List.length_finRange, ih (g ∘ Fin.succ),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Function.comp_apply,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hsum : (∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * p (g i.succ)) =
        ∑ i : Fin m, (((m : ℝ) + 1) - ((i.val : ℝ) + 1)) * p (g i.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring

/-- **Single-machine scheduling position-weight identity**: for processing times `p : Fin m → ℝ`
and job permutation `σ : Equiv.Perm (Fin m)`, the position-weighted assignment sum
$\sum_j p_j \sum_i (m - i) x_{i, j}$ at `x = permAssignMatrix σ` equals
`Scheduling.totalCompletionTime p ((List.finRange m).map σ)`. -/
theorem sum_completion_permAssignMatrix_eq_totalCompletionTime {m : ℕ} (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) :
    (∑ j : Fin m, p j * ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * permAssignMatrix σ i j) =
      Scheduling.totalCompletionTime p ((List.finRange m).map σ) := by
  rw [totalCompletionTime_map_finRange_eq p σ]
  calc (∑ j : Fin m, p j * ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * permAssignMatrix σ i j)
      = ∑ i : Fin m, ∑ j : Fin m, p j * (((m : ℝ) - (i.val : ℝ)) * permAssignMatrix σ i j) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * p (σ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinner : (∑ j : Fin m, p j * (((m : ℝ) - (i.val : ℝ)) * permAssignMatrix σ i j)) =
            ∑ j : Fin m, if j = σ i then ((m : ℝ) - (i.val : ℝ)) * p j else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [permAssignMatrix_apply]
            by_cases h : σ i = j
            · subst h; simp [mul_comm]
            · have hne : j ≠ σ i := Ne.symm h
              simp [h, hne]
        rw [hinner]
        simp

/-- Optimal-value equivalence between permutation-matrix total completion time minimization and
sequence-based `Scheduling.totalCompletionTime` minimization over `Equiv.Perm (Fin m)`. -/
theorem iInf_permAssignMatrix_completion_eq_iInf_totalCompletionTime {m : ℕ} (p : Fin m → ℝ) :
    (⨅ x ∈ {x : Matrix (Fin m) (Fin m) ℝ | IsPermAssignMatrix x},
      ((∑ j : Fin m, p j * ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * x i j : ℝ) : EReal)) =
      ⨅ σ : Equiv.Perm (Fin m),
        ((Scheduling.totalCompletionTime p ((List.finRange m).map σ) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun σ ↦ ?_
    rw [← sum_completion_permAssignMatrix_eq_totalCompletionTime p σ]
    exact iInf₂_le (permAssignMatrix σ) (isPermAssignMatrix_permAssignMatrix σ)
  · refine le_iInf₂ fun x hx ↦ ?_
    obtain ⟨σ, rfl⟩ := isPermAssignMatrix_iff_exists_permAssignMatrix.mp hx
    rw [sum_completion_permAssignMatrix_eq_totalCompletionTime p σ]
    exact iInf_le _ σ

/-- **Single-machine scheduling $\Gamma$-counterpart under interval processing-time uncertainty**:
when each job $j \in J$ has processing time $p_j \in [\overline{p}_j, \overline{p}_j + \Delta p_j]$
with `0 ≤ Δp j`, `gammaCounterpart` over `{x : Matrix (Fin m) J ℝ | IsPermAssignMatrix x}` equals
the position-weighted budgeted counterpart. -/
theorem gammaCounterpart_scheduling_interval_eq {J : Type*} [Fintype J] (m : ℕ)
    (pBar : J → ℝ) {Δp : J → ℝ} (hΔp : ∀ j, 0 ≤ Δp j) (Γ : ℕ) :
    gammaCounterpart {x : Matrix (Fin m) J ℝ | IsPermAssignMatrix x}
      (fun j (x : Matrix (Fin m) J ℝ) p ↦ p * ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * x i j)
      (fun j ↦ Set.Icc (pBar j) (pBar j + Δp j)) pBar Γ =
      ⨅ x ∈ {x : Matrix (Fin m) J ℝ | IsPermAssignMatrix x},
        (((∑ j : J, pBar j * ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * x i j) +
          Optimization.discreteBudgetMax Γ
            (fun j : J ↦ Δp j * ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * x i j) : ℝ) : EReal) := by
  let B : J → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.mul ℝ ℝ
  let l : J → Matrix (Fin m) J ℝ → ℝ := fun j x ↦ ∑ i : Fin m, ((m : ℝ) - (i.val : ℝ)) * x i j
  have hl_nonneg : ∀ x : Matrix (Fin m) J ℝ, IsPermAssignMatrix x → ∀ j : J, 0 ≤ l j x :=
    fun x hx j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr i.isLt.le)) (hx.nonneg i j)
  have hatt : ∀ x ∈ {x : Matrix (Fin m) J ℝ | IsPermAssignMatrix x}, ∀ j : J,
      IsGreatest ((fun p : ℝ ↦ B j p (l j x)) '' Set.Icc (pBar j) (pBar j + Δp j))
        (B j (pBar j + Δp j) (l j x)) := fun x hx j ↦ by
    refine ⟨⟨pBar j + Δp j, ⟨le_add_of_nonneg_right (hΔp j), le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact mul_le_mul_of_nonneg_right hp.2 (hl_nonneg x hx j)
  have hlin := gammaCounterpart_linear_attained_eq B l
    (fun j ↦ Set.Icc (pBar j) (pBar j + Δp j)) pBar hatt Γ
  dsimp only [B, l, LinearMap.mul_apply'] at hlin
  simp_rw [add_sub_cancel_left] at hlin
  exact hlin

/-- **Koopmans--Beckmann QAP identity for permutation assignment matrices**: evaluating the
four-index bilinear objective $\sum_{i, j, r, s} c_{i, j} d_{r, s} x_{i, r} x_{j, s}$ at
`x = permAssignMatrix σ` yields `QuadraticAssignment.koopmansBeckmannCost c d σ`. -/
theorem sum_koopmansBeckmann_permAssignMatrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    (c d : Matrix n n ℝ) (σ : Equiv.Perm n) :
    (∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
      c i j * d r s * permAssignMatrix σ i r * permAssignMatrix σ j s) =
      QuadraticAssignment.koopmansBeckmannCost c d σ := by
  rw [QuadraticAssignment.koopmansBeckmannCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h_inner : ∀ r : n,
      (∑ s : n, c i j * d r s * permAssignMatrix σ i r * permAssignMatrix σ j s) =
        c i j * d r (σ j) * permAssignMatrix σ i r := fun r ↦ by
    have hs : (∑ s : n, c i j * d r s * permAssignMatrix σ i r * permAssignMatrix σ j s) =
        ∑ s : n, if s = σ j then c i j * d r s * permAssignMatrix σ i r else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [permAssignMatrix_apply σ j s]
        by_cases h : σ j = s
        · subst h; simp
        · have hne : s ≠ σ j := Ne.symm h
          simp [h, hne]
    rw [hs]
    simp
  simp_rw [h_inner]
  have hr : (∑ r : n, c i j * d r (σ j) * permAssignMatrix σ i r) =
      ∑ r : n, if r = σ i then c i j * d r (σ j) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [permAssignMatrix_apply σ i r]
      by_cases h : σ i = r
      · subst h; simp
      · have hne : r ≠ σ i := Ne.symm h
        simp [h, hne]
  rw [hr]
  simp

/-- Lawler four-index QAP corollary of `sum_koopmansBeckmann_permAssignMatrix_eq` connecting
`permAssignMatrix σ` to `QuadraticAssignment.quadAssignmentCost`. -/
theorem sum_quadAssignment_permAssignMatrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    (c d : Matrix n n ℝ) (σ : Equiv.Perm n) :
    (∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
      c i j * d r s * permAssignMatrix σ i r * permAssignMatrix σ j s) =
      QuadraticAssignment.quadAssignmentCost (fun i j r s ↦ c i j * d r s) σ := by
  rw [sum_koopmansBeckmann_permAssignMatrix_eq,
    QuadraticAssignment.koopmansBeckmannCost_eq_quadAssignmentCost]

/-- Optimal-value equivalence between binary assignment matrix QAP minimization and
`QuadraticAssignment.minQuadAssignmentCost`. -/
theorem iInf_permAssignMatrix_qap_eq_minQuadAssignmentCost {n : Type*} [Fintype n]
    (c d : Matrix n n ℝ) :
    (⨅ x ∈ {x : Matrix n n ℝ | IsPermAssignMatrix x},
      ((∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
        c i j * d r s * x i r * x j s : ℝ) : EReal)) =
      ((QuadraticAssignment.minQuadAssignmentCost (fun i j r s ↦ c i j * d r s) : ℝ) : EReal) := by
  classical
  have hmin : ((QuadraticAssignment.minQuadAssignmentCost
      (fun i j r s ↦ c i j * d r s) : ℝ) : EReal) =
      ⨅ σ : Equiv.Perm n,
        ((QuadraticAssignment.koopmansBeckmannCost c d σ : ℝ) : EReal) := by
    rw [← QuadraticAssignment.sInf_range_koopmansBeckmannCost_eq_minQuadAssignmentCost,
      ← coe_iInf_finite_ereal]
    rfl
  rw [hmin]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun σ ↦ ?_
    rw [← sum_koopmansBeckmann_permAssignMatrix_eq c d σ]
    exact iInf₂_le (permAssignMatrix σ) (isPermAssignMatrix_permAssignMatrix σ)
  · refine le_iInf₂ fun x hx ↦ ?_
    obtain ⟨σ, rfl⟩ := isPermAssignMatrix_iff_exists_permAssignMatrix.mp hx
    rw [sum_koopmansBeckmann_permAssignMatrix_eq c d σ]
    exact iInf_le _ σ

/-- **QAP $\Gamma$-counterpart under flow interval uncertainty**: when facility flows satisfy
$c_{i, j} \in [\overline{c}_{i, j}, \overline{c}_{i, j} + \Delta c_{i, j}]$ with `0 ≤ Δc i j` and
location distances satisfy `0 ≤ d r s`, `gammaCounterpart` over
`{x : Matrix n n ℝ | IsPermAssignMatrix x}` equals the budgeted QAP counterpart. -/
theorem gammaCounterpart_qap_interval_eq {n : Type*} [Fintype n] (cBar : Matrix n n ℝ)
    {Δc d : Matrix n n ℝ} (hΔc : ∀ i j, 0 ≤ Δc i j) (hd : ∀ r s, 0 ≤ d r s) (Γ : ℕ) :
    gammaCounterpart {x : Matrix n n ℝ | IsPermAssignMatrix x}
      (fun (p : n × n) (x : Matrix n n ℝ) u ↦ u * ∑ r : n, ∑ s : n, d r s * x p.1 r * x p.2 s)
      (fun (p : n × n) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
      (fun (p : n × n) ↦ cBar p.1 p.2) Γ =
      ⨅ x ∈ {x : Matrix n n ℝ | IsPermAssignMatrix x},
        (((∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n, cBar i j * d r s * x i r * x j s) +
          Optimization.discreteBudgetMax Γ
            (fun p : n × n ↦
              ∑ r : n, ∑ s : n, Δc p.1 p.2 * d r s * x p.1 r * x p.2 s) : ℝ) : EReal) := by
  let B : n × n → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.mul ℝ ℝ
  let l : n × n → Matrix n n ℝ → ℝ := fun p x ↦ ∑ r : n, ∑ s : n, d r s * x p.1 r * x p.2 s
  have hl_nonneg : ∀ x : Matrix n n ℝ, IsPermAssignMatrix x → ∀ p : n × n, 0 ≤ l p x :=
    fun x hx p ↦ Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (mul_nonneg (hd r s) (hx.nonneg p.1 r)) (hx.nonneg p.2 s)
  have hatt : ∀ x ∈ {x : Matrix n n ℝ | IsPermAssignMatrix x}, ∀ p : n × n,
      IsGreatest ((fun u : ℝ ↦ B p u (l p x)) ''
          Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
        (B p (cBar p.1 p.2 + Δc p.1 p.2) (l p x)) := fun x hx p ↦ by
    refine ⟨⟨cBar p.1 p.2 + Δc p.1 p.2, ⟨le_add_of_nonneg_right (hΔc p.1 p.2), le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_right hu.2 (hl_nonneg x hx p)
  have hlin := gammaCounterpart_linear_attained_eq B l
    (fun p ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2)) (fun p ↦ cBar p.1 p.2) hatt Γ
  dsimp only [B, l, LinearMap.mul_apply'] at hlin
  rw [hlin]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
  have hnom : (∑ p : n × n, cBar p.1 p.2 * ∑ r : n, ∑ s : n, d r s * x p.1 r * x p.2 s) =
      ∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n, cBar i j * d r s * x i r * x j s := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hdev : (fun p : n × n ↦
      (cBar p.1 p.2 + Δc p.1 p.2 - cBar p.1 p.2) *
        ∑ r : n, ∑ s : n, d r s * x p.1 r * x p.2 s) =
      fun p : n × n ↦ ∑ r : n, ∑ s : n, Δc p.1 p.2 * d r s * x p.1 r * x p.2 s := by
    ext p
    simp only [add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hnom, hdev]

/-- **Logistics deadline penalty as `Scheduling.tardiness`**: the unweighted deadline-violation
sum $\sum_i \max\{0, x_i - b_i\}$ equals $\sum_i \mathrm{Scheduling.tardiness}(b_i, x_i)$. -/
theorem sum_max_deadline_eq_sum_tardiness {ι : Type*} [Fintype ι] (b x : ι → ℝ) :
    (∑ i : ι, max 0 (x i - b i)) = ∑ i : ι, Scheduling.tardiness (b i) (x i) := by
  simp

/-- Worst-case single-job tardiness over a due-date interval `[bBar - Δb, bBar]` (`0 ≤ Δb`) is
attained at the earliest due date `bBar - Δb`, giving `max 0 (C - bBar + Δb)`. -/
theorem gammaTermSup_tardiness_Icc_eq {bBar Δb : ℝ} (hΔb : 0 ≤ Δb) (C : ℝ) :
    gammaTermSup (fun c b ↦ Scheduling.tardiness b c) (Set.Icc (bBar - Δb) bBar) C =
      ((max 0 (C - bBar + Δb) : ℝ) : EReal) := by
  have hsub : C - (bBar - Δb) = C - bBar + Δb := by ring
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) ?_
  · rw [EReal.coe_le_coe_iff, ← hsub, ← Scheduling.tardiness_apply]
    exact Scheduling.tardiness_anti_dueDate C hb.1
  · have hmem : bBar - Δb ∈ Set.Icc (bBar - Δb) bBar := ⟨le_rfl, sub_le_self bBar hΔb⟩
    simpa [Scheduling.tardiness_apply, hsub] using
      le_gammaTermSup (fun c b ↦ Scheduling.tardiness b c) hmem C

/-- **Logistics deadline $\Gamma$-counterpart under due-date interval uncertainty**: for any
feasible set `X : Set (ι → ℝ)`, nominal due dates `bBar`, and nonnegative due-date perturbations
`Δb` (`0 ≤ Δb i`), `gammaCounterpart` with `f i x b = Scheduling.tardiness b (x i)` over
`Set.Icc (bBar i - Δb i) (bBar i)` equals the subset-worst-case tardiness program. -/
theorem gammaCounterpart_deadline_interval_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Set (ι → ℝ)) (bBar : ι → ℝ) {Δb : ι → ℝ} (hΔb : ∀ i, 0 ≤ Δb i) (Γ : ℕ) :
    gammaCounterpart X (fun i (x : ι → ℝ) b ↦ Scheduling.tardiness b (x i))
      (fun i ↦ Set.Icc (bBar i - Δb i) (bBar i)) bBar Γ =
      ⨅ x ∈ X, ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        (((∑ i ∈ S, max 0 (x i - bBar i + Δb i)) +
          ∑ i ∈ Finset.univ \ S, max 0 (x i - bBar i) : ℝ) : EReal) := by
  rw [gammaCounterpart_apply]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ iSup_congr fun S ↦ iSup_congr fun _ ↦ ?_
  rw [gammaSubsetObj_apply, EReal.coe_add, coe_finset_sum_ereal, coe_finset_sum_ereal]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ ↦ gammaTermSup_tardiness_Icc_eq (hΔb i) (x i)
  · exact Finset.sum_congr rfl fun i _ ↦ by simp

end MotivatingModels

end Papers.arxiv_2304_01688
