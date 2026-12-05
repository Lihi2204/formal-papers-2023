module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Leone, Salvatore F. E. Oliviero,
   Alioscia Hamma, "Learning t-doped stabilizer states", arXiv:2305.15398,
   https://arxiv.org/abs/2305.15398, DOI: https://doi.org/10.22331/q-2024-05-27-1361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15398.BadGeneratorEstimation
import CslibFrontier.Foundations.LinearAlgebra.Rank
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Stage-1 Stabilizer Reconstruction and Algorithm 1 (Exact Learning from $\Xi_{\psi_t}$)

This module formalizes Stage-1 stabilizer-projector reconstruction and **Algorithm 1** of Leone,
Oliviero, and Hamma, *Learning $t$-doped stabilizer states* (`arXiv:2305.15398`):
- State-independent Stage-1 stabilizer-group and projector reconstruction
  (`learnedStabilizerGroup`, `reconstructStabilizerProj`, `stage1PMF`, `prob_stage1_fail_le`),
- **Algorithm 1** (Section 1 L232; Section 3 L278–300): exact learning from $\Xi_{\psi_t}$-samples
  in both the fixed-budget formulation (`algorithm1_fixed_budget_learning`) and the paper's Las
  Vegas Stage-2 formulation (`algorithm1_las_vegas_learning`, achieving expected $\Xi$-sample
  complexity $\le 8 \cdot 2^t n + 3(t + 1) 2^{5t}$).
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.Probability.PMF
open scoped ComplexOrder

/-! ### Reusable PMF Bind / Product Marginal Helpers -/

theorem toOuterMeasure_bind_map_fst {α β : Type*} [Finite α] [Finite β]
    (μ : PMF α) (ν : α → PMF β) (E : Set α) :
    ((μ.bind fun a ↦ (ν a).map fun b ↦ (a, b)).toOuterMeasure { x : α × β | x.1 ∈ E }).toReal =
      (μ.toOuterMeasure E).toReal := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  have hts : ∀ a : α, ∑ b : β, ν a b = 1 := fun a ↦ by
    have h := PMF.tsum_coe (ν a); rwa [tsum_fintype] at h
  have hEq : (μ.bind fun a ↦ (ν a).map fun b ↦ (a, b)).toOuterMeasure { x | x.1 ∈ E } =
      μ.toOuterMeasure E := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpair : ∀ b : β,
        (μ.bind fun a' ↦ (ν a').map fun b' ↦ (a', b')) (a, b) = μ a * ν a b := fun b ↦ by
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
      · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a' _ ha'
        have h0 : ((ν a').map fun b' ↦ (a', b')) (a, b) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          exact Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm ha']
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    by_cases ha : a ∈ E
    · rw [Set.indicator_of_mem ha]
      have hterm : ∀ b : β,
          Set.indicator { x : α × β | x.1 ∈ E }
            (μ.bind fun a' ↦ (ν a').map fun b' ↦ (a', b')) (a, b) = μ a * ν a b := fun b ↦ by
        rw [Set.indicator_of_mem (show (a, b) ∈ { x : α × β | x.1 ∈ E } from ha), hpair b]
      simp_rw [hterm, ← Finset.mul_sum, hts a, mul_one]
    · rw [Set.indicator_of_notMem ha]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Set.indicator_of_notMem (show (a, b) ∉ { x : α × β | x.1 ∈ E } from ha)]
  rw [hEq]

theorem toOuterMeasure_bind_map_cond_le {α β : Type*} [Finite α] [Finite β]
    (μ : PMF α) (ν : α → PMF β) (E : Set (α × β)) (bound : ℝ)
    (hcond : ∀ a : α, ((ν a).toOuterMeasure { b | (a, b) ∈ E }).toReal ≤ bound) :
    ((μ.bind fun a ↦ (ν a).map fun b ↦ (a, b)).toOuterMeasure E).toReal ≤ bound := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  have hpair : ∀ (a : α) (b : β),
      (μ.bind fun a' ↦ (ν a').map fun b' ↦ (a', b')) (a, b) = μ a * ν a b := fun a b ↦ by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'
      have h0 : ((ν a').map fun b' ↦ (a', b')) (a, b) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm ha']
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hsum_eq : ((μ.bind fun a ↦ (ν a).map fun b ↦ (a, b)).toOuterMeasure E).toReal =
      ∑ a : α, (μ a).toReal * ((ν a).toOuterMeasure { b | (a, b) ∈ E }).toReal := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.sum_ne_top.mpr fun b _ ↦ by
      unfold Set.indicator; split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_sum (fun b _ ↦ by
      unfold Set.indicator; split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top),
      ENNReal.toReal_sum (fun b _ ↦ by
      unfold Set.indicator; split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hp : (a, b) ∈ E
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show b ∈ { b | (a, b) ∈ E } from hp),
        hpair a b, ENNReal.toReal_mul]
    · rw [Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (show b ∉ { b | (a, b) ∈ E } from hp), ENNReal.toReal_zero,
        mul_zero]
  have hsum1 : ∑ a : α, (μ a).toReal = 1 := by
    have hts := PMF.tsum_coe μ
    rw [tsum_fintype] at hts
    have htr := congrArg ENNReal.toReal hts
    rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
  rw [hsum_eq]
  calc ∑ a : α, (μ a).toReal * ((ν a).toOuterMeasure { b | (a, b) ∈ E }).toReal
      ≤ ∑ a : α, (μ a).toReal * bound :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hcond a) ENNReal.toReal_nonneg
    _ = (∑ a : α, (μ a).toReal) * bound := by rw [Finset.sum_mul]
    _ = bound := by rw [hsum1, one_mul]

theorem toOuterMeasure_pi_coord {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (ν : ∀ i, PMF (α i)) (j : ι) (E : Set (α j)) :
    ((Cslib.Probability.PMF.pi ν).toOuterMeasure { f : ∀ i, α i | f j ∈ E }).toReal =
      ((ν j).toOuterMeasure E).toReal := by
  classical
  let : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  have hts : ∀ i : ι, ∑ x : α i, (ν i x).toReal = 1 := fun i ↦ by
    have h := PMF.tsum_coe (ν i)
    rw [tsum_fintype] at h
    have ht := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at ht
  simp only [PMF.toOuterMeasure_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun _ _ ↦ by
    unfold Set.indicator; split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top),
    ENNReal.toReal_sum (fun _ _ ↦ by
    unfold Set.indicator; split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top)]
  let g : ∀ i : ι, α i → ℝ := fun i x ↦
    if h : i = j then (if h ▸ x ∈ E then (ν i x).toReal else 0) else (ν i x).toReal
  have hLHS : ∑ f : ∀ i, α i,
      (Set.indicator { f : ∀ i, α i | f j ∈ E } (Cslib.Probability.PMF.pi ν) f).toReal =
      ∑ f : ∀ i, α i, ∏ i : ι, g i (f i) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : f j ∈ E
    · rw [Set.indicator_of_mem (show f ∈ _ from hf), pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [g, hf]
      · simp [g, hij]
    · rw [Set.indicator_of_notMem (show f ∉ _ from hf), ENNReal.toReal_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hf])
  rw [hLHS, ← Fintype.prod_sum, Finset.prod_eq_single j]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ E
    · simp [g, hx]
    · simp [g, hx]
  · intro i _ hij
    have heq : ∑ x : α i, g i x = ∑ x : α i, (ν i x).toReal :=
      Finset.sum_congr rfl fun x _ ↦ by simp [g, hij]
    rw [heq, hts i]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem real_exp_neg_nat_le_inv_two_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ k := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2e
  calc Real.exp (-(k : ℝ)) = Real.exp ((k : ℝ) * (-1)) := by congr 1; ring
    _ = (Real.exp (-1)) ^ k := Real.exp_nat_mul (-1) k
    _ ≤ ((2 : ℝ)⁻¹) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hinv k

/-! ### Stage-1 State-Independent Stabilizer Group & Projector Reconstruction -/

/-- Subspace of $\mathbb{P}_n$ spanned by all Stage-1 Pauli samples whose $M_1$ measurement shots
were all equal (purely classical post-processing of `(ω, shots)`). -/
def learnedStabilizerGroup {n N₁ M₁ : ℕ} (ω : Fin N₁ → PauliLabel n)
    (shots : Fin N₁ → Fin M₁ → Bool) : Submodule (ZMod 2) (PauliLabel n) :=
  Submodule.span (ZMod 2) { p : PauliLabel n | ∃ j : Fin N₁, allEqualShots (shots j) ∧ ω j = p }

/-- State-independent classical reconstruction of the stabilizer projector
$\hat{\Pi} = 2^{-\hat{m}} \prod_{i=1}^{\hat{m}} (I + \hat{\phi}_{g_i} g_i)$
from Stage-1 samples `ω` and measurement outcomes `shots` (Section 3, L285; Section 5, L341). -/
noncomputable def reconstructStabilizerProj {n N₁ M₁ : ℕ} (hM₁ : 0 < M₁)
    (ω : Fin N₁ → PauliLabel n) (shots : Fin N₁ → Fin M₁ → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let v : Fin N₁ → PauliLabel n := fun j ↦ if allEqualShots (shots j) then ω j else 0
  have hex := Submodule.exists_linearIndependent_fin_comp (ZMod 2) v
  let m := hex.choose
  let idx := hex.choose_spec.choose
  ((2 ^ m : ℂ)⁻¹) •
    (List.finRange m).foldr
      (fun i acc ↦
        (1 + (outcomeSign (shots (idx i) ⟨0, hM₁⟩) : ℂ) • pauliMat (ω (idx i))) * acc) 1

/-- Whenever Stage 1 yields a spanning subset of $G_\psi$ with zero false positives and exact
stabilizer signs, `reconstructStabilizerProj` recovers `stabilizerProj ψ hψ` exactly. -/
theorem reconstructStabilizerProj_eq {n N₁ M₁ : ℕ} (hM₁ : 0 < M₁) {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {ω : Fin N₁ → PauliLabel n} {shots : Fin N₁ → Fin M₁ → Bool}
    (hspan : learnedStabilizerGroup ω shots = stabilizerGroup ψ hψ)
    (hpass : ∀ j : Fin N₁, allEqualShots (shots j) →
      ω j ∈ stabilizerGroup ψ hψ ∧ outcomeSign (shots j ⟨0, hM₁⟩) = pauliExpect ψ (ω j)) :
    reconstructStabilizerProj hM₁ ω shots = stabilizerProj ψ hψ := by
  let v : Fin N₁ → PauliLabel n := fun j ↦ if allEqualShots (shots j) then ω j else 0
  have hex := Submodule.exists_linearIndependent_fin_comp (ZMod 2) v
  let m := hex.choose
  let idx := hex.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec
  have hspan_v : Submodule.span (ZMod 2) (Set.range v) = stabilizerGroup ψ hψ := by
    rw [← hspan, learnedStabilizerGroup]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro p ⟨j, rfl⟩
      dsimp only [v]
      split_ifs with hj
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro p ⟨j, hj, rfl⟩
      refine Submodule.subset_span ⟨j, ?_⟩
      simp [v, hj]
  have hall_eq : ∀ i : Fin m, allEqualShots (shots (idx i)) := fun i ↦ by
    by_contra hnot
    have h0 : (v ∘ idx) i = 0 := by simp [v, hnot]
    exact hspec.2.2.ne_zero i h0
  have hv_eq : ∀ i : Fin m, v (idx i) = ω (idx i) := fun i ↦ by simp [v, hall_eq i]
  have hmem : ∀ i : Fin m, ω (idx i) ∈ stabilizerGroup ψ hψ := fun i ↦ (hpass _ (hall_eq i)).1
  have hsign : ∀ i : Fin m, outcomeSign (shots (idx i) ⟨0, hM₁⟩) = pauliExpect ψ (ω (idx i)) :=
    fun i ↦ (hpass _ (hall_eq i)).2
  let u : Fin m → stabilizerGroup ψ hψ := fun i ↦ ⟨ω (idx i), hmem i⟩
  have hli_u : LinearIndependent (ZMod 2) u := by
    have hcomp : Submodule.subtype (stabilizerGroup ψ hψ) ∘ u = v ∘ idx := funext fun i ↦
      (hv_eq i).symm
    exact LinearIndependent.of_comp (Submodule.subtype (stabilizerGroup ψ hψ)) (hcomp ▸ hspec.2.2)
  have htop_u : ⊤ ≤ Submodule.span (ZMod 2) (Set.range u) := by
    rintro ⟨p, hp⟩ _
    have hp' : p ∈ Submodule.span (ZMod 2) (Set.range (v ∘ idx)) := by
      rw [hspec.2.1, hspan_v]; exact hp
    have hmap : Submodule.span (ZMod 2) (Set.range (v ∘ idx)) =
        (Submodule.span (ZMod 2) (Set.range u)).map (Submodule.subtype (stabilizerGroup ψ hψ)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2; funext i; exact hv_eq i
    rw [hmap, Submodule.mem_map] at hp'
    obtain ⟨q, hq, hqp⟩ := hp'
    have hqeq : q = ⟨p, hp⟩ := Subtype.ext hqp
    exact hqeq ▸ hq
  let b : Module.Basis (Fin m) (ZMod 2) (stabilizerGroup ψ hψ) := Module.Basis.mk hli_u htop_u
  have hbu : ∀ i : Fin m, (b i).1 = ω (idx i) := fun i ↦ by simp [b, u]
  have hfold : (List.finRange m).foldr
        (fun i acc ↦
          (1 + (outcomeSign (shots (idx i) ⟨0, hM₁⟩) : ℂ) • pauliMat (ω (idx i))) * acc) 1 =
      (List.finRange m).foldr
        (fun i acc ↦ (1 + (pauliExpect ψ (b i).1 : ℂ) • pauliMat (b i).1) * acc) 1 := by
    congr 1; funext i acc; rw [hbu i, hsign i]
  change ((2 ^ m : ℂ)⁻¹) • (List.finRange m).foldr _ 1 = stabilizerProj ψ hψ
  rw [hfold, prod_one_add_generator_eq hψ b, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), one_smul]

/-- Joint probability distribution of a Stage-1 run: draw `N₁` i.i.d. Pauli labels from `μ`,
then perform `M₁` independent projective Pauli measurements on each sampled label. -/
noncomputable def stage1PMF {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (μ : PMF (PauliLabel n)) (N₁ M₁ : ℕ) :
    PMF ((Fin N₁ → PauliLabel n) × (Fin N₁ → Fin M₁ → Bool)) :=
  (Cslib.Probability.PMF.pi (fun _ : Fin N₁ ↦ μ)).bind fun ω ↦
    (Cslib.Probability.PMF.pi (fun j : Fin N₁ ↦
      Cslib.Probability.PMF.pi (fun _ : Fin M₁ ↦ pauliMeasurePMF ψ hψ (ω j)))).map
      fun shots ↦ (ω, shots)

/-- **Unified Stage-1 Stabilizer-Group Learning Theorem** (Section 3, L285; Section 5, L341):
for any $t$-doped stabilizer state $|\psi_t\rangle$ and any distribution $\mu$ hitting $G_{\psi_t}$
with probability $\ge q_{\min}$ and conditionally uniform on $G_{\psi_t}$, Stage 1 with
$N_1 q_{\min} \ge 8n$ and $M_1 \ge 4 \cdot 2^{2t} K$ (where $2 N_1 \le 2^{K - n}$, $n \le K$)
recovers `stabilizerGroup` and exact stabilizer signs with failure probability
$\le 3 \cdot 2^{-n}$. -/
theorem prob_stage1_fail_le {n t N₁ M₁ K : ℕ} (hM₁ : 1 ≤ M₁) {ψ : Qubits n}
    (hψ_t : IsTDopedState t ψ) (μ : PMF (PauliLabel n)) {qmin : ℝ}
    (hqmin_le : qmin ≤ ∑ g ∈ stabilizerFinset ψ (norm_of_isTDopedState hψ_t), (μ g).toReal)
    (hunif : ∀ g ∈ stabilizerGroup ψ (norm_of_isTDopedState hψ_t), μ g = μ 0)
    (hN₁ : 8 * (n : ℝ) ≤ (N₁ : ℝ) * qmin)
    (hM₁_ge : 4 * 2 ^ (2 * t) * K ≤ M₁)
    (hNK : 2 * (N₁ : ℝ) ≤ (2 : ℝ) ^ (K - n))
    (hnK : n ≤ K) :
    let hψ := norm_of_isTDopedState hψ_t
    ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure
      { tr | ¬(learnedStabilizerGroup tr.1 tr.2 = stabilizerGroup ψ hψ ∧
        ∀ j : Fin N₁, allEqualShots (tr.2 j) →
          tr.1 j ∈ stabilizerGroup ψ hψ ∧
          outcomeSign (tr.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr.1 j)) }).toReal ≤
      3 * ((2 : ℝ)⁻¹) ^ n := by
  classical
  intro hψ
  let G := stabilizerGroup ψ hψ
  let E_nospan : Set ((Fin N₁ → PauliLabel n) × (Fin N₁ → Fin M₁ → Bool)) :=
    { tr | Submodule.span (ZMod 2) { p | ∃ j : Fin N₁, tr.1 j = p ∧ p ∈ G } ≠ G }
  let shotBad : (Fin N₁ → PauliLabel n) → (Fin N₁ → Fin M₁ → Bool) → Prop := fun ω shots ↦
    ∃ j : Fin N₁,
      (ω j ∈ G ∧ ¬(allEqualShots (shots j) ∧ outcomeSign (shots j ⟨0, hM₁⟩) = pauliExpect ψ (ω j)))
      ∨ (ω j ∉ G ∧ allEqualShots (shots j))
  let E_shot : Set ((Fin N₁ → PauliLabel n) × (Fin N₁ → Fin M₁ → Bool)) :=
    { tr | shotBad tr.1 tr.2 }
  have hsub : { tr : (Fin N₁ → PauliLabel n) × (Fin N₁ → Fin M₁ → Bool) |
      ¬(learnedStabilizerGroup tr.1 tr.2 = G ∧
        ∀ j : Fin N₁, allEqualShots (tr.2 j) →
          tr.1 j ∈ G ∧ outcomeSign (tr.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr.1 j)) } ⊆
      E_nospan ∪ E_shot := by
    intro ⟨ω, shots⟩ hbad
    by_cases hs : shotBad ω shots
    · exact Or.inr hs
    · left
      intro hspanG
      apply hbad
      have hpass : ∀ j : Fin N₁, allEqualShots (shots j) →
          ω j ∈ G ∧ outcomeSign (shots j ⟨0, hM₁⟩) = pauliExpect ψ (ω j) := by
        intro j hj
        have hnotj : ¬((ω j ∈ G ∧
            ¬(allEqualShots (shots j) ∧ outcomeSign (shots j ⟨0, hM₁⟩) = pauliExpect ψ (ω j))) ∨
            (ω j ∉ G ∧ allEqualShots (shots j))) := fun h ↦ hs ⟨j, h⟩
        have hmem : ω j ∈ G := by
          by_contra hnm; exact hnotj (Or.inr ⟨hnm, hj⟩)
        have hok : allEqualShots (shots j) ∧
            outcomeSign (shots j ⟨0, hM₁⟩) = pauliExpect ψ (ω j) := by
          by_contra hno; exact hnotj (Or.inl ⟨hmem, hno⟩)
        exact ⟨hmem, hok.2⟩
      have hG_pass : ∀ j : Fin N₁, ω j ∈ G → allEqualShots (shots j) := by
        intro j hj
        by_contra hno
        exact hs ⟨j, Or.inl ⟨hj, fun hc ↦ hno hc.1⟩⟩
      have hset : { p : PauliLabel n | ∃ j : Fin N₁, allEqualShots (shots j) ∧ ω j = p } =
          { p : PauliLabel n | ∃ j : Fin N₁, ω j = p ∧ p ∈ G } := by
        ext p; constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, rfl, (hpass j hj).1⟩
        · rintro ⟨j, rfl, hj⟩; exact ⟨j, hG_pass j hj, rfl⟩
      exact ⟨by rw [learnedStabilizerGroup, hset, hspanG], hpass⟩
  have hprob_nospan : ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure E_nospan).toReal ≤
      2 * ((2 : ℝ)⁻¹) ^ n := by
    have hEq : E_nospan = { tr : (Fin N₁ → PauliLabel n) × (Fin N₁ → Fin M₁ → Bool) |
        tr.1 ∈ { ω : Fin N₁ → PauliLabel n |
          Submodule.span (ZMod 2) { p | ∃ j : Fin N₁, ω j = p ∧ p ∈ G } ≠ G } } := rfl
    rw [hEq, stage1PMF, toOuterMeasure_bind_map_fst]
    exact prob_stage1_samples_fail_le hψ μ hqmin_le hunif hN₁
  have hprob_shot : ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure E_shot).toReal ≤
      ((2 : ℝ)⁻¹) ^ n := by
    dsimp only [stage1PMF]
    refine toOuterMeasure_bind_map_cond_le _ _ E_shot (((2 : ℝ)⁻¹) ^ n) fun ω ↦ ?_
    let ν := Cslib.Probability.PMF.pi (fun j : Fin N₁ ↦
      Cslib.Probability.PMF.pi (fun _ : Fin M₁ ↦ pauliMeasurePMF ψ hψ (ω j)))
    change (ν.toOuterMeasure { shots | shotBad ω shots }).toReal ≤ _
    have hsub_u : { shots | shotBad ω shots } ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin N₁)),
          { shots : Fin N₁ → Fin M₁ → Bool |
            (ω j ∈ G ∧ ¬(allEqualShots (shots j) ∧
              outcomeSign (shots j ⟨0, hM₁⟩) = pauliExpect ψ (ω j))) ∨
            (ω j ∉ G ∧ allEqualShots (shots j)) } := by
      rintro shots ⟨j, hj⟩
      exact Set.mem_biUnion (Finset.mem_univ j) hj
    have hbi : (ν.toOuterMeasure { shots | shotBad ω shots }).toReal ≤
        ∑ j : Fin N₁, (ν.toOuterMeasure
          { shots : Fin N₁ → Fin M₁ → Bool |
            (ω j ∈ G ∧ ¬(allEqualShots (shots j) ∧
              outcomeSign (shots j ⟨0, hM₁⟩) = pauliExpect ψ (ω j))) ∨
            (ω j ∉ G ∧ allEqualShots (shots j)) }).toReal := by
      have hle := (ν.toOuterMeasure.mono hsub_u).trans
        (MeasureTheory.measure_biUnion_finset_le (μ := ν.toOuterMeasure) Finset.univ _)
      calc (ν.toOuterMeasure _).toReal
          ≤ (∑ j : Fin N₁, ν.toOuterMeasure _).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) hle
        _ = _ := ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _
    have hsingle : ∀ j : Fin N₁, (ν.toOuterMeasure
        { shots : Fin N₁ → Fin M₁ → Bool |
          (ω j ∈ G ∧ ¬(allEqualShots (shots j) ∧
            outcomeSign (shots j ⟨0, hM₁⟩) = pauliExpect ψ (ω j))) ∨
          (ω j ∉ G ∧ allEqualShots (shots j)) }).toReal ≤
        2 * Real.exp (-(M₁ : ℝ) / (4 * (2 : ℝ) ^ (2 * t))) := by
      intro j
      let Sj : Set (Fin M₁ → Bool) := { s |
        (ω j ∈ G ∧ ¬(allEqualShots s ∧ outcomeSign (s ⟨0, hM₁⟩) = pauliExpect ψ (ω j))) ∨
        (ω j ∉ G ∧ allEqualShots s) }
      have hcoord : (ν.toOuterMeasure { shots : Fin N₁ → Fin M₁ → Bool | shots j ∈ Sj }).toReal =
          ((Cslib.Probability.PMF.pi (fun _ : Fin M₁ ↦ pauliMeasurePMF ψ hψ (ω j))).toOuterMeasure
            Sj).toReal :=
        toOuterMeasure_pi_coord (fun i : Fin N₁ ↦
          Cslib.Probability.PMF.pi (fun _ : Fin M₁ ↦ pauliMeasurePMF ψ hψ (ω i))) j Sj
      change (ν.toOuterMeasure { shots : Fin N₁ → Fin M₁ → Bool | shots j ∈ Sj }).toReal ≤ _
      rw [hcoord]
      by_cases hjG : ω j ∈ G
      · have hEq : Sj =
            { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM₁⟩) = pauliExpect ψ (ω j) }ᶜ := by
          ext s; simp [Sj, hjG]
        rw [hEq]
        have hcomp : ((Cslib.Probability.PMF.pi (fun _ : Fin M₁ ↦
              pauliMeasurePMF ψ hψ (ω j))).toOuterMeasure
              { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM₁⟩) = pauliExpect ψ (ω j) }ᶜ).toReal =
            1 - ((Cslib.Probability.PMF.pi (fun _ : Fin M₁ ↦
              pauliMeasurePMF ψ hψ (ω j))).toOuterMeasure
              { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM₁⟩) = pauliExpect ψ (ω j) }).toReal :=
          pmf_toOuterMeasure_compl_toReal
            (Cslib.Probability.PMF.pi (fun _ : Fin M₁ ↦ pauliMeasurePMF ψ hψ (ω j)))
            { s | allEqualShots s ∧ outcomeSign (s ⟨0, hM₁⟩) = pauliExpect ψ (ω j) }
        rw [hcomp, prob_allEqual_and_phase_of_mem_stabilizer hM₁ hψ hjG, sub_self]
        positivity
      · have hEq : Sj = { s | allEqualShots s } := by ext s; simp [Sj, hjG]
        rw [hEq]
        exact prob_allEqualShots_exp_bound hM₁ hψ_t hjG
    have hexp_le : Real.exp (-(M₁ : ℝ) / (4 * (2 : ℝ) ^ (2 * t))) ≤ ((2 : ℝ)⁻¹) ^ K := by
      have hdiv : -(M₁ : ℝ) / (4 * (2 : ℝ) ^ (2 * t)) ≤ -(K : ℝ) := by
        have hpos : (0 : ℝ) < 4 * (2 : ℝ) ^ (2 * t) := by positivity
        rw [div_le_iff₀ hpos]
        have hM₁R : (4 : ℝ) * (2 : ℝ) ^ (2 * t) * (K : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_ge
        linarith
      exact (Real.exp_le_exp.mpr hdiv).trans (real_exp_neg_nat_le_inv_two_pow K)
    calc (ν.toOuterMeasure { shots | shotBad ω shots }).toReal
        ≤ ∑ _j : Fin N₁, (2 * Real.exp (-(M₁ : ℝ) / (4 * (2 : ℝ) ^ (2 * t)))) :=
          hbi.trans (Finset.sum_le_sum fun j _ ↦ hsingle j)
      _ = (2 * (N₁ : ℝ)) * Real.exp (-(M₁ : ℝ) / (4 * (2 : ℝ) ^ (2 * t))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (2 : ℝ) ^ (K - n) * ((2 : ℝ)⁻¹) ^ K :=
          mul_le_mul hNK hexp_le (Real.exp_pos _).le (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ n := by
          have hK : K = (K - n) + n := (Nat.sub_add_cancel hnK).symm
          conv_lhs => rhs; rw [hK, pow_add]
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  have hunion : ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure
      { tr | ¬(learnedStabilizerGroup tr.1 tr.2 = G ∧
        ∀ j : Fin N₁, allEqualShots (tr.2 j) →
          tr.1 j ∈ G ∧ outcomeSign (tr.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr.1 j)) }).toReal ≤
      ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure E_nospan).toReal +
      ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure E_shot).toReal := by
    have hle := ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure.mono hsub).trans
      (MeasureTheory.measure_union_le
        (μ := (stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure) E_nospan E_shot)
    calc ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure _).toReal
        ≤ ((stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure E_nospan +
            (stage1PMF ψ hψ μ N₁ M₁).toOuterMeasure E_shot).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
            ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hle
      _ = _ := ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  linarith

/-! ### Algorithm 1: Exact Learning from $\Xi_{\psi_t}$-Samples (Section 3, L232, L278–300) -/

/-- State-independent classical extraction of up to $4^t$ distinct non-trivial coset
representatives (modulo `Ghat`) from Stage-2 samples `ω₂ : Fin N₂ → PauliLabel n`. -/
noncomputable def discoveredRepList {n N₂ : ℕ} (t : ℕ)
    (Ghat : Submodule (ZMod 2) (PauliLabel n)) (ω₂ : Fin N₂ → PauliLabel n) :
    Fin (4 ^ t) → Option (PauliLabel n) := by
  classical
  let nonTriv : Finset (PauliLabel n ⧸ Ghat) :=
    (Finset.univ.image (fun j : Fin N₂ ↦ Submodule.Quotient.mk (p := Ghat) (ω₂ j))).erase 0
  let e : nonTriv ≃ Fin nonTriv.card := nonTriv.equivFin
  exact fun r ↦
    if hr : r.1 < nonTriv.card then
      let c := e.symm ⟨r.1, hr⟩
      have hc : c.1 ∈ Finset.univ.image
          (fun j : Fin N₂ ↦ Submodule.Quotient.mk (p := Ghat) (ω₂ j)) :=
        Finset.mem_of_mem_erase c.2
      some (ω₂ (Finset.mem_image.mp hc).choose)
    else none

/-- State-independent classical reconstructor for Algorithm 1 (Eq. (258)):
combines the Stage-1 projector $\hat{\Pi}$ with the Stage-2 discovered coset representatives
and Stage-3 rounded Pauli expectation estimates `pauliEstimate t (shots₃ r)`. -/
noncomputable def algorithm1Reconstruct {n t N₁ M₁ N₂ M₂ : ℕ} (hM₁ : 0 < M₁)
    (ω₁ : Fin N₁ → PauliLabel n) (shots₁ : Fin N₁ → Fin M₁ → Bool)
    (ω₂ : Fin N₂ → PauliLabel n) (shots₃ : Fin (4 ^ t) → Fin M₂ → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let Ghat := learnedStabilizerGroup ω₁ shots₁
  let PiHat := reconstructStabilizerProj hM₁ ω₁ shots₁
  let repList := discoveredRepList t Ghat ω₂
  ((2 ^ n : ℂ)⁻¹) •
    ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ((Nat.card Ghat : ℂ) • PiHat) +
      ∑ r : Fin (4 ^ t),
        match repList r with
        | none => 0
        | some h =>
          ((pauliEstimate t (shots₃ r) : ℂ) • pauliMat h) * ((Nat.card Ghat : ℂ) • PiHat))

/-- Full joint transcript distribution of Fixed-Budget Algorithm 1:
1. Stage 1: `N₁` $\Xi_\psi$-samples + `M₁` Pauli measurement shots each,
2. Stage 2: `N₂` $\Xi_\psi$-samples to discover all bad-generator cosets,
3. Stage 3: `M₂` Pauli measurement shots for each discovered bad generator slot (`≤ 4^t` slots;
   unused `none` slots consume zero quantum measurements). -/
noncomputable def algorithm1FixedBudgetPMF {n : ℕ} (t N₁ M₁ N₂ M₂ : ℕ)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    PMF (((Fin N₁ → PauliLabel n) × (Fin N₁ → Fin M₁ → Bool)) ×
      ((Fin N₂ → PauliLabel n) × (Fin (4 ^ t) → Fin M₂ → Bool))) :=
  (stage1PMF ψ hψ (charDist ψ hψ) N₁ M₁).bind fun tr₁ ↦
    ((Cslib.Probability.PMF.pi (fun _ : Fin N₂ ↦ charDist ψ hψ)).bind fun ω₂ ↦
      (Cslib.Probability.PMF.pi (fun r : Fin (4 ^ t) ↦
        match discoveredRepList t (learnedStabilizerGroup tr₁.1 tr₁.2) ω₂ r with
        | none => PMF.pure (fun _ : Fin M₂ ↦ true)
        | some h => Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ h))).map
        fun shots₃ ↦ (ω₂, shots₃)).map fun tr₂₃ ↦ (tr₁, tr₂₃)

/-- **Deterministic exactness of Algorithm 1 reconstruction**: whenever Stage 1 recovers
$G_\psi$ and $\Pi_\psi$, Stage 2 samples lie in $S_\psi$ and cover every non-trivial coset, and
Stage 3 rounds every discovered bad-generator expectation exactly, `algorithm1Reconstruct` equals
`pureState ψ`. -/
theorem algorithm1Reconstruct_eq_pureState {n t N₁ M₁ N₂ M₂ : ℕ} (hM₁ : 0 < M₁)
    {ψ : Qubits n} (hψ_t : IsTDopedState t ψ)
    {ω₁ : Fin N₁ → PauliLabel n} {shots₁ : Fin N₁ → Fin M₁ → Bool}
    {ω₂ : Fin N₂ → PauliLabel n} {shots₃ : Fin (4 ^ t) → Fin M₂ → Bool}
    (hspan : learnedStabilizerGroup ω₁ shots₁ = stabilizerGroup ψ (norm_of_isTDopedState hψ_t))
    (hpass : ∀ j : Fin N₁, allEqualShots (shots₁ j) →
      ω₁ j ∈ stabilizerGroup ψ (norm_of_isTDopedState hψ_t) ∧
      outcomeSign (shots₁ j ⟨0, hM₁⟩) = pauliExpect ψ (ω₁ j))
    (hsupp : ∀ j : Fin N₂, ω₂ j ∈ pauliSupport ψ)
    (hcover : ∀ p ∈ pauliSupport ψ, p ∉ stabilizerGroup ψ (norm_of_isTDopedState hψ_t) →
      ∃ j : Fin N₂, p + ω₂ j ∈ stabilizerGroup ψ (norm_of_isTDopedState hψ_t))
    (hest : ∀ (r : Fin (4 ^ t)) (h : PauliLabel n),
      discoveredRepList t (learnedStabilizerGroup ω₁ shots₁) ω₂ r = some h →
      pauliEstimate t (shots₃ r) = pauliExpect ψ h) :
    algorithm1Reconstruct hM₁ ω₁ shots₁ ω₂ shots₃ = pureState ψ := by
  classical
  have hψ := norm_of_isTDopedState hψ_t
  let G := stabilizerGroup ψ hψ
  have hneg_p : ∀ a : PauliLabel n, -a = a := fun a ↦ by
    apply Prod.ext <;> ext i
    · rcases zmod2_eq_zero_or_one (a.1 i) with h | h <;> simp [h]
    · rcases zmod2_eq_zero_or_one (a.2 i) with h | h <;> simp [h]
  let nonTriv : Finset (PauliLabel n ⧸ G) :=
    (Finset.univ.image (fun j : Fin N₂ ↦ Submodule.Quotient.mk (p := G) (ω₂ j))).erase 0
  let e : nonTriv ≃ Fin nonTriv.card := nonTriv.equivFin
  obtain ⟨cd0⟩ := exists_cosetDecomp hψ
  have hcard_eq : nonTriv.card = cd0.numBad := by
    have hbij : nonTriv.card = (Finset.univ.erase (0 : Fin (cd0.numBad + 1))).card := by
      symm
      refine Finset.card_bij (fun i _ ↦ Submodule.Quotient.mk (p := G) (cd0.rep i)) ?_ ?_ ?_
      · intro i hi
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hnotG : cd0.rep i ∉ G := by
          intro hmem
          have hdisj := cd0.pairwiseDisjoint (show (0 : Fin (cd0.numBad + 1)) ≠ i from hi0.symm)
          have h0mem : cd0.rep i ∈ stabilizerCoset ψ hψ (cd0.rep 0) := by
            rw [cd0.rep_zero, mem_stabilizerCoset_iff hψ, zero_add]; exact hmem
          have himem : cd0.rep i ∈ stabilizerCoset ψ hψ (cd0.rep i) := by
            rw [mem_stabilizerCoset_iff hψ, pauliLabel_add_self]; exact G.zero_mem
          exact Finset.disjoint_left.mp hdisj h0mem himem
        obtain ⟨j, hj⟩ := hcover (cd0.rep i) (cd0.rep_mem_support i) hnotG
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩⟩
        · intro hq0; exact hnotG ((Submodule.Quotient.mk_eq_zero G).mp hq0)
        · rw [Submodule.Quotient.eq]
          have hsub : ω₂ j - cd0.rep i = cd0.rep i + ω₂ j := by
            rw [sub_eq_add_neg, add_comm, hneg_p]
          exact hsub ▸ hj
      · intro i₁ _ i₂ _ hq
        rw [Submodule.Quotient.eq] at hq
        have hmem : cd0.rep i₁ + cd0.rep i₂ ∈ G := by
          have hsub : cd0.rep i₁ - cd0.rep i₂ = cd0.rep i₁ + cd0.rep i₂ := by
            rw [sub_eq_add_neg, hneg_p]
          exact hsub ▸ hq
        by_contra hne
        have hdisj := cd0.pairwiseDisjoint hne
        have h1 : cd0.rep i₂ ∈ stabilizerCoset ψ hψ (cd0.rep i₁) :=
          (mem_stabilizerCoset_iff hψ).mpr hmem
        have h2 : cd0.rep i₂ ∈ stabilizerCoset ψ hψ (cd0.rep i₂) := by
          rw [mem_stabilizerCoset_iff hψ, pauliLabel_add_self]; exact G.zero_mem
        exact Finset.disjoint_left.mp hdisj h1 h2
      · intro c hc
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
        have hmemS := hsupp j
        rw [← cd0.biUnion_eq, Finset.mem_biUnion] at hmemS
        obtain ⟨i, _, hi⟩ := hmemS
        have hi0 : i ≠ 0 := by
          intro h0; subst h0
          rw [cd0.rep_zero, mem_stabilizerCoset_iff hψ, zero_add] at hi
          exact hc0 ((Submodule.Quotient.mk_eq_zero G).mpr hi)
        refine ⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩, ?_⟩
        rw [Submodule.Quotient.eq]
        have hsub : cd0.rep i - ω₂ j = cd0.rep i + ω₂ j := by
          rw [sub_eq_add_neg, hneg_p]
        exact hsub ▸ (mem_stabilizerCoset_iff hψ).mp hi
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hk_lt : nonTriv.card < 4 ^ t := by
    rw [hcard_eq]
    have := cd0.numBad_le_of_isTDoped hψ_t
    have h4 : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by norm_num)
    omega
  -- Construct a `CosetDecomp ψ hψ` whose representatives are `0` and the `nonTriv.card` `some`
  -- values of `discoveredRepList t G ω₂`.
  let repOf : Fin nonTriv.card → PauliLabel n := fun r ↦
    let c := e.symm r
    have hc : c.1 ∈ Finset.univ.image
        (fun j : Fin N₂ ↦ Submodule.Quotient.mk (p := G) (ω₂ j)) :=
      Finset.mem_of_mem_erase c.2
    ω₂ (Finset.mem_image.mp hc).choose
  have hrepOf_quot : ∀ r : Fin nonTriv.card,
      Submodule.Quotient.mk (p := G) (repOf r) = (e.symm r).1 := fun r ↦ by
    dsimp only [repOf]
    exact (Finset.mem_image.mp (Finset.mem_of_mem_erase (e.symm r).2)).choose_spec.2
  have hrepOf_supp : ∀ r : Fin nonTriv.card, repOf r ∈ pauliSupport ψ := fun r ↦ hsupp _
  let rep : Fin (nonTriv.card + 1) → PauliLabel n := Fin.cons 0 repOf
  let cd : CosetDecomp ψ hψ :=
    { numBad := nonTriv.card
      rep := rep
      rep_zero := rfl
      rep_mem_support := fun i ↦ Fin.cases
        (by rw [show rep 0 = 0 from rfl, mem_pauliSupport_iff, pauliExpect_zero hψ]; norm_num)
        hrepOf_supp i
      pairwiseDisjoint := by
        intro i₁ i₂ hne
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rw [mem_stabilizerCoset_iff hψ] at hp₁ hp₂
        have hdiff : rep i₁ + rep i₂ ∈ G := by
          have hsum : (rep i₁ + p) + (rep i₂ + p) = rep i₁ + rep i₂ := by
            calc _ = (rep i₁ + rep i₂) + (p + p) := by abel
              _ = _ := by rw [pauliLabel_add_self, add_zero]
          exact hsum ▸ G.add_mem hp₁ hp₂
        have hqeq : Submodule.Quotient.mk (p := G) (rep i₁) =
            Submodule.Quotient.mk (p := G) (rep i₂) := by
          rw [Submodule.Quotient.eq]
          have hsub : rep i₁ - rep i₂ = rep i₁ + rep i₂ := by
            rw [sub_eq_add_neg, hneg_p]
          exact hsub ▸ hdiff
        cases i₁ using Fin.cases with
        | zero =>
          cases i₂ using Fin.cases with
          | zero => exact hne rfl
          | succ j₂ =>
            simp only [rep, Fin.cons_zero, Fin.cons_succ, hrepOf_quot] at hqeq
            exact (Finset.mem_erase.mp (e.symm j₂).2).1 hqeq.symm
        | succ j₁ =>
          cases i₂ using Fin.cases with
          | zero =>
            simp only [rep, Fin.cons_zero, Fin.cons_succ, hrepOf_quot] at hqeq
            exact (Finset.mem_erase.mp (e.symm j₁).2).1 hqeq
          | succ j₂ =>
            simp only [rep, Fin.cons_succ, hrepOf_quot] at hqeq
            exact hne (congrArg Fin.succ (e.symm.injective (Subtype.ext hqeq)))
      biUnion_eq := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          rw [mem_stabilizerCoset_iff hψ] at hi
          have hsum : p = rep i + (rep i + p) := by
            rw [← add_assoc, pauliLabel_add_self, zero_add]
          rw [mem_pauliSupport_iff, hsum, ← abs_ne_zero, abs_pauliExpect_add_stabilizer hψ _ hi,
            abs_ne_zero]
          exact mem_pauliSupport_iff.mp (Fin.cases
            (by rw [show rep 0 = 0 from rfl, mem_pauliSupport_iff, pauliExpect_zero hψ]; norm_num)
            hrepOf_supp i)
        · intro hp
          by_cases hpG : p ∈ G
          · exact ⟨0, by
              rw [show rep 0 = 0 from rfl, mem_stabilizerCoset_iff hψ, zero_add]; exact hpG⟩
          · obtain ⟨j, hj⟩ := hcover p hp hpG
            have hq : Submodule.Quotient.mk (p := G) (ω₂ j) ∈ nonTriv := by
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
              intro h0
              have hjG : ω₂ j ∈ G := (Submodule.Quotient.mk_eq_zero G).mp h0
              have hp' : p = (p + ω₂ j) + ω₂ j := by rw [add_assoc, pauliLabel_add_self, add_zero]
              exact hpG (hp' ▸ G.add_mem hj hjG)
            let r : Fin nonTriv.card := e ⟨Submodule.Quotient.mk (p := G) (ω₂ j), hq⟩
            refine ⟨r.succ, ?_⟩
            rw [show rep r.succ = repOf r from rfl, mem_stabilizerCoset_iff hψ]
            have hqr : Submodule.Quotient.mk (p := G) (repOf r) =
                Submodule.Quotient.mk (p := G) (ω₂ j) := by
              rw [hrepOf_quot]; simp [r]
            have hdiff1 : repOf r + ω₂ j ∈ G := by
              have hsub : repOf r - ω₂ j = repOf r + ω₂ j := by
                rw [sub_eq_add_neg, hneg_p]
              exact hsub ▸ (Submodule.Quotient.eq G).mp hqr
            have hsum : (repOf r + ω₂ j) + (p + ω₂ j) = repOf r + p := by
              calc _ = (repOf r + p) + (ω₂ j + ω₂ j) := by abel
                _ = repOf r + p := by rw [pauliLabel_add_self, add_zero]
            exact hsum ▸ G.add_mem hdiff1 hj }
  have hProj := reconstructStabilizerProj_eq hM₁ hψ hspan hpass
  rw [cd.pureState_eq_sum_proj, algorithm1Reconstruct]
  rw [hProj]
  -- Rewrite the `Fin (4 ^ t)` sum into `Fin nonTriv.card` sum matching `cd`.
  have hrep_eq : ∀ r : Fin (4 ^ t),
      discoveredRepList t (learnedStabilizerGroup ω₁ shots₁) ω₂ r =
        if hr : r.1 < nonTriv.card then some (repOf ⟨r.1, hr⟩) else none := fun r ↦ by
    rw [hspan]; rfl
  have hGcard : Nat.card (learnedStabilizerGroup ω₁ shots₁) = Nat.card G := by rw [hspan]
  rw [hGcard]
  congr 1
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [show cd.rep 0 = 0 from rfl, pauliExpect_zero hψ, Complex.ofReal_one, one_smul,
      pauliMat_zero]
  · rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin (4 ^ t) ↦ r.1 < nonTriv.card)
      Finset.univ)]
    · symm
      refine Finset.sum_nbij (fun j : Fin nonTriv.card ↦ (⟨j.1, lt_trans j.2 hk_lt⟩ : Fin (4 ^ t)))
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro r hr
        have hlt : r.1 < nonTriv.card := (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        let r : Fin (4 ^ t) := ⟨j.1, lt_trans j.2 hk_lt⟩
        have hlt : r.1 < nonTriv.card := j.2
        have hrj : (⟨r.1, hlt⟩ : Fin nonTriv.card) = j := Fin.ext rfl
        have hsome : discoveredRepList t (learnedStabilizerGroup ω₁ shots₁) ω₂ r =
            some (repOf j) := by
          rw [hrep_eq r]; simp [hlt, hrj]
        change ((pauliExpect ψ (rep j.succ) : ℂ) • pauliMat (rep j.succ)) *
            ((Nat.card G : ℂ) • stabilizerProj ψ hψ) = _
        rw [show rep j.succ = repOf j from rfl, hsome, hest r _ hsome]
    · intro r _ hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [hrep_eq r]
      simp [hr]

/-- **Algorithm 1 (Fixed-Budget End-to-End Exact Learning Theorem; Section 1 L232 & Section 3)**:
for any $t$-doped stabilizer state $|\psi_t\rangle$ on $n$ qubits, Fixed-Budget Algorithm 1 uses:
- $N_1 = 8 \cdot 2^t n$ Stage-1 $\Xi$-samples and $M_1 = 4 \cdot 2^{2t}(2n + t + 4) + 1$ shots
  per sample,
- $N_2 = 2^{4t}(n + 2t)$ Stage-2 $\Xi$-samples,
- at most $4^t$ Stage-3 Pauli measurements of $M_2 = 32 \cdot 2^{3t}(n + 2t + 1)$ shots each,
and outputs the exact density matrix `pureState ψ` with failure probability at most
$5 \cdot 2^{-n}$. -/
theorem algorithm1_fixed_budget_learning {n t : ℕ} {ψ : Qubits n} (hψ_t : IsTDopedState t ψ) :
    let hψ := norm_of_isTDopedState hψ_t
    let N₁ := 8 * 2 ^ t * n
    let M₁ := 4 * 2 ^ (2 * t) * (2 * n + t + 4) + 1
    let N₂ := 2 ^ (4 * t) * (n + 2 * t)
    let M₂ := 32 * 2 ^ (3 * t) * (n + 2 * t + 1)
    have hM₁ : 0 < M₁ := Nat.succ_pos _
    ((algorithm1FixedBudgetPMF t N₁ M₁ N₂ M₂ ψ hψ).toOuterMeasure
      { tr | algorithm1Reconstruct hM₁ tr.1.1 tr.1.2 tr.2.1 tr.2.2 ≠ pureState ψ }).toReal ≤
      5 * ((2 : ℝ)⁻¹) ^ n := by
  classical
  intro hψ N₁ M₁ N₂ M₂ hM₁
  let G := stabilizerGroup ψ hψ
  let algPMF := algorithm1FixedBudgetPMF t N₁ M₁ N₂ M₂ ψ hψ
  let Tr := ((Fin N₁ → PauliLabel n) × (Fin N₁ → Fin M₁ → Bool)) ×
    ((Fin N₂ → PauliLabel n) × (Fin (4 ^ t) → Fin M₂ → Bool))
  let E₁ : Set Tr := { tr | ¬(learnedStabilizerGroup tr.1.1 tr.1.2 = G ∧
    ∀ j : Fin N₁, allEqualShots (tr.1.2 j) →
      tr.1.1 j ∈ G ∧ outcomeSign (tr.1.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr.1.1 j)) }
  let E₂ : Set Tr := { tr | ¬((∀ j : Fin N₂, tr.2.1 j ∈ pauliSupport ψ) ∧
    ∀ p ∈ pauliSupport ψ, p ∉ G → ∃ j : Fin N₂, p + tr.2.1 j ∈ G) }
  let E₃ : Set Tr := { tr | ∃ (r : Fin (4 ^ t)) (h : PauliLabel n),
    discoveredRepList t (learnedStabilizerGroup tr.1.1 tr.1.2) tr.2.1 r = some h ∧
    pauliEstimate t (tr.2.2 r) ≠ pauliExpect ψ h }
  have hsub : { tr : Tr | algorithm1Reconstruct hM₁ tr.1.1 tr.1.2 tr.2.1 tr.2.2 ≠ pureState ψ } ⊆
      E₁ ∪ (E₂ ∪ E₃) := by
    intro tr hne
    by_cases h1 : tr ∈ E₁
    · exact Or.inl h1
    · by_cases h2 : tr ∈ E₂
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ?_)
        by_contra h3
        simp only [E₁, E₂, Set.mem_ofPred_eq, not_not] at h1 h2
        simp only [E₃, Set.mem_ofPred_eq, not_exists, not_and, ne_eq, not_not] at h3
        exact hne (algorithm1Reconstruct_eq_pureState hM₁ hψ_t h1.1 h1.2 h2.1 h2.2 h3)
  -- Bound `E₁ ≤ 3 * 2^(-n)` via `prob_stage1_fail_le`.
  have hE₁ : (algPMF.toOuterMeasure E₁).toReal ≤ 3 * ((2 : ℝ)⁻¹) ^ n := by
    have hEq₁ : E₁ = { tr : Tr | tr.1 ∈ { tr₁ | ¬(learnedStabilizerGroup tr₁.1 tr₁.2 = G ∧
        ∀ j : Fin N₁, allEqualShots (tr₁.2 j) →
          tr₁.1 j ∈ G ∧ outcomeSign (tr₁.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr₁.1 j)) } } := rfl
    rw [hEq₁, show algPMF = (stage1PMF ψ hψ (charDist ψ hψ) N₁ M₁).bind _ from rfl,
      toOuterMeasure_bind_map_fst]
    refine prob_stage1_fail_le (K := 2 * n + t + 4) (qmin := ((2 : ℝ) ^ t)⁻¹)
      (by omega : 1 ≤ M₁) hψ_t (charDist ψ hψ)
      (prob_charDist_mem_stabilizer_ge hψ_t)
      (fun g hg ↦ by
        rw [charDist_apply, charDist_apply, pauliExpect_zero hψ, ← sq_abs,
          (mem_stabilizerGroup_iff hψ).mp hg])
      ?_ (by omega) ?_ (by omega)
    · have hpos : (2 : ℝ) ^ t ≠ 0 := by positivity
      dsimp only [N₁]
      push_cast
      field_simp [hpos]
      rfl
    · have hsub_k : 2 * n + t + 4 - n = n + t + 4 := by omega
      rw [hsub_k]
      have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      dsimp only [N₁]
      push_cast
      calc 2 * (8 * (2 : ℝ) ^ t * (n : ℝ))
          = 16 * (2 : ℝ) ^ t * (n : ℝ) := by ring
        _ ≤ 16 * (2 : ℝ) ^ t * (2 : ℝ) ^ n := by gcongr
        _ = (2 : ℝ) ^ (n + t + 4) := by rw [pow_add, pow_add]; norm_num; ring
  -- Bound `E₂ ≤ 2^(-n)` via union bound over the `k < 4^t` non-trivial cosets.
  have hE₂ : (algPMF.toOuterMeasure E₂).toReal ≤ ((2 : ℝ)⁻¹) ^ n := by
    dsimp only [algPMF, algorithm1FixedBudgetPMF]
    refine toOuterMeasure_bind_map_cond_le _ _ E₂ (((2 : ℝ)⁻¹) ^ n) fun tr₁ ↦ ?_
    have hEq₂ : { tr₂₃ : (Fin N₂ → PauliLabel n) × (Fin (4 ^ t) → Fin M₂ → Bool) |
        ¬((∀ j : Fin N₂, tr₂₃.1 j ∈ pauliSupport ψ) ∧
          ∀ p ∈ pauliSupport ψ, p ∉ G → ∃ j : Fin N₂, p + tr₂₃.1 j ∈ G) } =
        { tr₂₃ | tr₂₃.1 ∈ { ω₂ : Fin N₂ → PauliLabel n |
          ¬((∀ j : Fin N₂, ω₂ j ∈ pauliSupport ψ) ∧
            ∀ p ∈ pauliSupport ψ, p ∉ G → ∃ j : Fin N₂, p + ω₂ j ∈ G) } } := rfl
    change (((Cslib.Probability.PMF.pi (fun _ : Fin N₂ ↦ charDist ψ hψ)).bind _).toOuterMeasure
      { tr₂₃ : (Fin N₂ → PauliLabel n) × (Fin (4 ^ t) → Fin M₂ → Bool) |
        ¬((∀ j : Fin N₂, tr₂₃.1 j ∈ pauliSupport ψ) ∧
          ∀ p ∈ pauliSupport ψ, p ∉ G → ∃ j : Fin N₂, p + tr₂₃.1 j ∈ G) }).toReal ≤ _
    rw [hEq₂, toOuterMeasure_bind_map_fst]
    let piChar := Cslib.Probability.PMF.pi (fun _ : Fin N₂ ↦ charDist ψ hψ)
    obtain ⟨cd⟩ := exists_cosetDecomp hψ
    let E_supp : Set (Fin N₂ → PauliLabel n) := { ω₂ | ∃ j : Fin N₂, ω₂ j ∉ pauliSupport ψ }
    let E_miss : Fin (cd.numBad + 1) → Set (Fin N₂ → PauliLabel n) := fun i ↦
      { ω₂ | ∀ j : Fin N₂, ω₂ j ∉ stabilizerCoset ψ hψ (cd.rep i) }
    have hsub₂ : { ω₂ : Fin N₂ → PauliLabel n |
        ¬((∀ j : Fin N₂, ω₂ j ∈ pauliSupport ψ) ∧
          ∀ p ∈ pauliSupport ψ, p ∉ G → ∃ j : Fin N₂, p + ω₂ j ∈ G) } ⊆
        E_supp ∪ ⋃ i ∈ Finset.univ.erase (0 : Fin (cd.numBad + 1)), E_miss i := by
      intro ω₂ hbad
      by_cases hs : ∀ j : Fin N₂, ω₂ j ∈ pauliSupport ψ
      · right
        have hnc : ∃ p ∈ pauliSupport ψ, p ∉ G ∧ ∀ j : Fin N₂, p + ω₂ j ∉ G := by
          by_contra hall; push Not at hall; exact hbad ⟨hs, hall⟩
        obtain ⟨p, hpS, hpnotG, hno⟩ := hnc
        rw [← cd.biUnion_eq, Finset.mem_biUnion] at hpS
        obtain ⟨i, _, hi⟩ := hpS
        have hi0 : i ≠ 0 := by
          intro h0; subst h0; rw [cd.rep_zero, mem_stabilizerCoset_iff hψ, zero_add] at hi
          exact hpnotG hi
        refine Set.mem_biUnion (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩) fun j hj ↦ ?_
        rw [mem_stabilizerCoset_iff hψ] at hi hj
        have hsum : (cd.rep i + p) + (cd.rep i + ω₂ j) = p + ω₂ j := by
          calc _ = (cd.rep i + cd.rep i) + (p + ω₂ j) := by abel
            _ = p + ω₂ j := by rw [pauliLabel_add_self, zero_add]
        exact hno j (hsum ▸ G.add_mem hi hj)
      · left; push Not at hs; exact hs
    have hEsupp0 : (piChar.toOuterMeasure E_supp).toReal = 0 := by
      have h0 : piChar.toOuterMeasure E_supp = 0 := by
        simp only [PMF.toOuterMeasure_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun ω₂ _ ↦ ?_
        by_cases h : ω₂ ∈ E_supp
        · rw [Set.indicator_of_mem h, pi_apply]
          obtain ⟨j₀, hj₀⟩ := h
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          have h0p : pauliExpect ψ (ω₂ j₀) = 0 := by
            by_contra hne; exact hj₀ (mem_pauliSupport_iff.mpr hne)
          simp [charDist_apply, h0p]
        · rw [Set.indicator_of_notMem h]
      rw [h0, ENNReal.toReal_zero]
    have hEmiss : ∀ i ∈ Finset.univ.erase (0 : Fin (cd.numBad + 1)),
        (piChar.toOuterMeasure (E_miss i)).toReal ≤ ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
      intro i _
      have hprod : (piChar.toOuterMeasure (E_miss i)).toReal =
          (1 - (cd.cosetDist i).toReal) ^ N₂ := by
        have hpi : piChar.toOuterMeasure (E_miss i) =
            ∏ _j : Fin N₂, (charDist ψ hψ).toOuterMeasure
              { p | p ∉ stabilizerCoset ψ hψ (cd.rep i) } := by
          simp only [piChar, PMF.toOuterMeasure_apply, tsum_fintype]
          rw [Fintype.prod_sum (f := fun (_ : Fin N₂) (p : PauliLabel n) ↦
            Set.indicator { p | p ∉ stabilizerCoset ψ hψ (cd.rep i) } (charDist ψ hψ) p)]
          refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
          by_cases h : ω₂ ∈ E_miss i
          · rw [Set.indicator_of_mem h, pi_apply]
            symm
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [Set.indicator_of_mem (h j)]
          · rw [Set.indicator_of_notMem h]
            simp only [E_miss, Set.mem_ofPred_eq, not_forall, not_not] at h
            obtain ⟨j₀, hj₀⟩ := h
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ j₀)
              (Set.indicator_of_notMem
                (show ω₂ j₀ ∉ { p | p ∉ stabilizerCoset ψ hψ (cd.rep i) } from not_not.mpr hj₀) _)
        have hsingle : ((charDist ψ hψ).toOuterMeasure
            { p | p ∉ stabilizerCoset ψ hψ (cd.rep i) }).toReal =
            1 - (cd.cosetDist i).toReal := by
          have hc := pmf_toOuterMeasure_compl_toReal (charDist ψ hψ)
            { p | p ∈ stabilizerCoset ψ hψ (cd.rep i) }
          have hcos : ((charDist ψ hψ).toOuterMeasure
              { p | p ∈ stabilizerCoset ψ hψ (cd.rep i) }).toReal = (cd.cosetDist i).toReal := by
            simp only [PMF.toOuterMeasure_apply, tsum_fintype]
            rw [ENNReal.toReal_sum (fun _ _ ↦ by
              unfold Set.indicator; split_ifs
              · exact PMF.apply_ne_top _ _
              · exact ENNReal.zero_ne_top)]
            have hrew : ∑ p : PauliLabel n,
                (Set.indicator { p | p ∈ stabilizerCoset ψ hψ (cd.rep i) }
                  (charDist ψ hψ) p).toReal =
                ∑ p ∈ stabilizerCoset ψ hψ (cd.rep i), (charDist ψ hψ p).toReal := by
              have hfilt : stabilizerCoset ψ hψ (cd.rep i) =
                  Finset.univ.filter (fun p ↦ p ∈ stabilizerCoset ψ hψ (cd.rep i)) := by
                ext p; simp
              conv_rhs => rw [hfilt]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases hp : p ∈ stabilizerCoset ψ hψ (cd.rep i)
              · simp [hp]
              · simp [hp]
            rw [hrew]
            have hconst : ∀ p ∈ stabilizerCoset ψ hψ (cd.rep i),
                (charDist ψ hψ p).toReal = (pauliExpect ψ (cd.rep i)) ^ 2 / (2 : ℝ) ^ n := by
              intro p hp
              rw [mem_stabilizerCoset_iff hψ] at hp
              have hsum : p = cd.rep i + (cd.rep i + p) := by
                rw [← add_assoc, pauliLabel_add_self, zero_add]
              rw [charDist_toReal, ← sq_abs, hsum, abs_pauliExpect_add_stabilizer hψ _ hp, sq_abs]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_stabilizerCoset,
              nsmul_eq_mul, cd.cosetDist_toReal]
            ring
          exact hc.trans (by rw [hcos])
        rw [hpi, ENNReal.toReal_prod, Finset.prod_congr rfl (fun _ _ ↦ hsingle),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmass_ge : ((2 : ℝ) ^ (4 * t))⁻¹ ≤ (cd.cosetDist i).toReal := by
        rw [cd.cosetDist_toReal]
        have hG_ge : ((2 : ℝ) ^ t)⁻¹ ≤ (Nat.card G : ℝ) / (2 : ℝ) ^ n := by
          have hb := (card_stabilizerGroup_bounds_of_isTDoped hψ_t).1
          rw [div_le_iff₀ (by positivity)] at hb
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hE_ge : ((2 : ℝ) ^ (3 * t))⁻¹ ≤ (pauliExpect ψ (cd.rep i)) ^ 2 := by
          have hs := abs_pauliExpect_ge_sharp hψ_t (mem_pauliSupport_iff.mp (cd.rep_mem_support i))
          have hsq := pow_le_pow_left₀ (by positivity) hs 2
          rw [sq_abs, inv_pow, ← pow_mul, mul_comm (3 * t) 2, pow_mul,
            Real.sq_sqrt (by norm_num)] at hsq
          exact hsq
        have h4 : ((2 : ℝ) ^ (4 * t))⁻¹ = ((2 : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ (3 * t))⁻¹ := by
          rw [← mul_inv, ← pow_add]; congr 2; omega
        rw [h4]
        calc ((2 : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ (3 * t))⁻¹
            ≤ ((Nat.card G : ℝ) / (2 : ℝ) ^ n) * (pauliExpect ψ (cd.rep i)) ^ 2 :=
              mul_le_mul hG_ge hE_ge (by positivity) (by positivity)
          _ = (pauliExpect ψ (cd.rep i)) ^ 2 * (Nat.card G : ℝ) / (2 : ℝ) ^ n := by ring
      have h1sub_nn : 0 ≤ 1 - (cd.cosetDist i).toReal := by
        have hle1 : (cd.cosetDist i).toReal ≤ 1 := by
          have hts := PMF.tsum_coe cd.cosetDist
          rw [tsum_fintype] at hts
          have hle : cd.cosetDist i ≤ ∑ j : Fin (cd.numBad + 1), cd.cosetDist j :=
            Finset.single_le_sum (f := fun j ↦ cd.cosetDist j) (fun _ _ ↦ by positivity)
              (Finset.mem_univ i)
          rw [hts] at hle
          exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
        linarith
      have h1sub_le : 1 - (cd.cosetDist i).toReal ≤ Real.exp (-((2 : ℝ) ^ (4 * t))⁻¹) := by
        calc 1 - (cd.cosetDist i).toReal
            ≤ 1 - ((2 : ℝ) ^ (4 * t))⁻¹ := by linarith
          _ = -((2 : ℝ) ^ (4 * t))⁻¹ + 1 := by ring
          _ ≤ Real.exp (-((2 : ℝ) ^ (4 * t))⁻¹) := Real.add_one_le_exp _
      rw [hprod]
      calc (1 - (cd.cosetDist i).toReal) ^ N₂
          ≤ (Real.exp (-((2 : ℝ) ^ (4 * t))⁻¹)) ^ N₂ := pow_le_pow_left₀ h1sub_nn h1sub_le N₂
        _ = Real.exp ((N₂ : ℝ) * -((2 : ℝ) ^ (4 * t))⁻¹) := (Real.exp_nat_mul _ N₂).symm
        _ = Real.exp (-((n + 2 * t : ℕ) : ℝ)) := by
            congr 1; dsimp only [N₂]; push_cast
            have hne : (2 : ℝ) ^ (4 * t) ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ ((2 : ℝ)⁻¹) ^ (n + 2 * t) := real_exp_neg_nat_le_inv_two_pow (n + 2 * t)
        _ = ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
            rw [pow_add, mul_comm, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
              ← inv_pow]
    have hbi : (piChar.toOuterMeasure { ω₂ : Fin N₂ → PauliLabel n |
        ¬((∀ j : Fin N₂, ω₂ j ∈ pauliSupport ψ) ∧
          ∀ p ∈ pauliSupport ψ, p ∉ G → ∃ j : Fin N₂, p + ω₂ j ∈ G) }).toReal ≤
        (piChar.toOuterMeasure E_supp).toReal +
        ∑ i ∈ Finset.univ.erase (0 : Fin (cd.numBad + 1)),
          (piChar.toOuterMeasure (E_miss i)).toReal := by
      have hle := (piChar.toOuterMeasure.mono hsub₂).trans
        ((MeasureTheory.measure_union_le (μ := piChar.toOuterMeasure) _ _).trans
          (add_le_add_right (MeasureTheory.measure_biUnion_finset_le
            (μ := piChar.toOuterMeasure) _ _) _))
      calc (piChar.toOuterMeasure _).toReal
          ≤ (piChar.toOuterMeasure E_supp +
              ∑ i ∈ Finset.univ.erase (0 : Fin (cd.numBad + 1)),
                piChar.toOuterMeasure (E_miss i)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,
              ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _⟩) hle
        _ = (piChar.toOuterMeasure E_supp).toReal +
            ∑ i ∈ Finset.univ.erase (0 : Fin (cd.numBad + 1)),
              (piChar.toOuterMeasure (E_miss i)).toReal := by
            rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _)
              (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _),
              ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _]
    have hcard_le : ((Finset.univ.erase (0 : Fin (cd.numBad + 1))).card : ℝ) ≤ (4 : ℝ) ^ t := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have h1 : cd.numBad ≤ 4 ^ t := le_trans (cd.numBad_le_of_isTDoped hψ_t) (Nat.sub_le _ _)
      have h2 : cd.numBad + 1 - 1 = cd.numBad := by omega
      rw [h2]; exact_mod_cast h1
    calc (piChar.toOuterMeasure _).toReal
        ≤ 0 + ∑ _i ∈ Finset.univ.erase (0 : Fin (cd.numBad + 1)),
            ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
          rw [← hEsupp0]; exact hbi.trans (add_le_add_right (Finset.sum_le_sum hEmiss) _)
      _ = ((Finset.univ.erase (0 : Fin (cd.numBad + 1))).card : ℝ) *
            (((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n) := by rw [zero_add, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ t * (((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n) := by gcongr
      _ = ((2 : ℝ)⁻¹) ^ n := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  -- Bound `E₃ ≤ 2^(-n)` via union bound over the `4^t` slots and `prob_pauliEstimate_ne_le`.
  have hE₃ : (algPMF.toOuterMeasure E₃).toReal ≤ ((2 : ℝ)⁻¹) ^ n := by
    dsimp only [algPMF, algorithm1FixedBudgetPMF]
    refine toOuterMeasure_bind_map_cond_le _ _ E₃ (((2 : ℝ)⁻¹) ^ n) fun tr₁ ↦ ?_
    refine toOuterMeasure_bind_map_cond_le _ _ { tr₂₃ | (tr₁, tr₂₃) ∈ E₃ }
      (((2 : ℝ)⁻¹) ^ n) fun ω₂ ↦ ?_
    let repList := discoveredRepList t (learnedStabilizerGroup tr₁.1 tr₁.2) ω₂
    let ν₃ := Cslib.Probability.PMF.pi (fun r : Fin (4 ^ t) ↦
      match repList r with
      | none => PMF.pure (fun _ : Fin M₂ ↦ true)
      | some h => Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ h))
    change (ν₃.toOuterMeasure { shots₃ : Fin (4 ^ t) → Fin M₂ → Bool |
        ∃ (r : Fin (4 ^ t)) (h : PauliLabel n),
          repList r = some h ∧ pauliEstimate t (shots₃ r) ≠ pauliExpect ψ h }).toReal ≤ _
    have hsub₃ : { shots₃ : Fin (4 ^ t) → Fin M₂ → Bool |
        ∃ (r : Fin (4 ^ t)) (h : PauliLabel n),
          repList r = some h ∧ pauliEstimate t (shots₃ r) ≠ pauliExpect ψ h } ⊆
        ⋃ r ∈ (Finset.univ : Finset (Fin (4 ^ t))),
          { shots₃ | ∃ h : PauliLabel n,
            repList r = some h ∧ pauliEstimate t (shots₃ r) ≠ pauliExpect ψ h } := by
      rintro shots₃ ⟨r, h, hr, hne⟩; exact Set.mem_biUnion (Finset.mem_univ r) ⟨h, hr, hne⟩
    have hbi : (ν₃.toOuterMeasure { shots₃ : Fin (4 ^ t) → Fin M₂ → Bool |
        ∃ (r : Fin (4 ^ t)) (h : PauliLabel n),
          repList r = some h ∧ pauliEstimate t (shots₃ r) ≠ pauliExpect ψ h }).toReal ≤
        ∑ r : Fin (4 ^ t), (ν₃.toOuterMeasure { shots₃ | ∃ h : PauliLabel n,
          repList r = some h ∧ pauliEstimate t (shots₃ r) ≠ pauliExpect ψ h }).toReal := by
      have hle := (ν₃.toOuterMeasure.mono hsub₃).trans
        (MeasureTheory.measure_biUnion_finset_le (μ := ν₃.toOuterMeasure) Finset.univ _)
      calc (ν₃.toOuterMeasure _).toReal
          ≤ (∑ r : Fin (4 ^ t), ν₃.toOuterMeasure _).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) hle
        _ = _ := ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _
    have hsingle : ∀ r : Fin (4 ^ t),
        (ν₃.toOuterMeasure { shots₃ | ∃ h : PauliLabel n,
          repList r = some h ∧ pauliEstimate t (shots₃ r) ≠ pauliExpect ψ h }).toReal ≤
        ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
      intro r
      let Sr : Set (Fin M₂ → Bool) := { s | ∃ h : PauliLabel n,
        repList r = some h ∧ pauliEstimate t s ≠ pauliExpect ψ h }
      have hcoord : (ν₃.toOuterMeasure
          { shots₃ : Fin (4 ^ t) → Fin M₂ → Bool | shots₃ r ∈ Sr }).toReal =
          ((match repList r with
            | none => PMF.pure (fun _ : Fin M₂ ↦ true)
            | some h =>
              Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ h)).toOuterMeasure
              Sr).toReal :=
        toOuterMeasure_pi_coord (fun r' : Fin (4 ^ t) ↦
          match repList r' with
          | none => PMF.pure (fun _ : Fin M₂ ↦ true)
          | some h =>
            Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ h)) r Sr
      change (ν₃.toOuterMeasure
        { shots₃ : Fin (4 ^ t) → Fin M₂ → Bool | shots₃ r ∈ Sr }).toReal ≤ _
      rw [hcoord]
      cases hr : repList r with
      | none =>
          have hemp : Sr = ∅ := by ext s; simp [Sr, hr]
          rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
          positivity
      | some h =>
          have hEq : Sr = { s : Fin M₂ → Bool | pauliEstimate t s ≠ pauliExpect ψ h } := by
            ext s; simp [Sr, hr]
          rw [hEq]
          refine (prob_pauliEstimate_ne_le hψ_t h).trans ?_
          have hdiv : -(M₂ : ℝ) / (32 * (2 : ℝ) ^ (3 * t)) = -((n + 2 * t + 1 : ℕ) : ℝ) := by
            dsimp only [M₂]; push_cast
            have hne : (2 : ℝ) ^ (3 * t) ≠ 0 := by positivity
            field_simp [hne]
          rw [hdiv]
          calc 2 * Real.exp (-((n + 2 * t + 1 : ℕ) : ℝ))
              ≤ 2 * ((2 : ℝ)⁻¹) ^ (n + 2 * t + 1) :=
                mul_le_mul_of_nonneg_left (real_exp_neg_nat_le_inv_two_pow _) (by norm_num)
            _ = ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
                rw [pow_succ, pow_add, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
                  ← inv_pow]
                ring
    calc (ν₃.toOuterMeasure _).toReal
        ≤ ∑ _r : Fin (4 ^ t), ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n :=
          hbi.trans (Finset.sum_le_sum fun r _ ↦ hsingle r)
      _ = ((4 : ℝ) ^ t) * (((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
      _ = ((2 : ℝ)⁻¹) ^ n := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  -- Combine `E₁, E₂, E₃`.
  have hunion : (algPMF.toOuterMeasure
      { tr : Tr | algorithm1Reconstruct hM₁ tr.1.1 tr.1.2 tr.2.1 tr.2.2 ≠ pureState ψ }).toReal ≤
      (algPMF.toOuterMeasure E₁).toReal + (algPMF.toOuterMeasure E₂).toReal +
      (algPMF.toOuterMeasure E₃).toReal := by
    have hle := (algPMF.toOuterMeasure.mono hsub).trans
      ((MeasureTheory.measure_union_le (μ := algPMF.toOuterMeasure) E₁ (E₂ ∪ E₃)).trans
        (add_le_add_right (MeasureTheory.measure_union_le (μ := algPMF.toOuterMeasure) E₂ E₃) _))
    calc (algPMF.toOuterMeasure _).toReal
        ≤ (algPMF.toOuterMeasure E₁ +
            (algPMF.toOuterMeasure E₂ + algPMF.toOuterMeasure E₃)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,
            ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩⟩) hle
      _ = (algPMF.toOuterMeasure E₁).toReal + (algPMF.toOuterMeasure E₂).toReal +
            (algPMF.toOuterMeasure E₃).toReal := by
          rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _)
            (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩),
            ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _), add_assoc]
  linarith

/-- **Algorithm 1 (Las Vegas Stage-2 Formulation; Section 1 L232 & Section 3 L298–300)**:
combines Stage 1 ($N_1 = 8 \cdot 2^t n$ $\Xi$-samples, failure $\le 3 \cdot 2^{-n}$),
Las Vegas adaptive Stage 2 (expected $\Xi$-samples
$\sum_{l=0}^{k-1} \pi_l^{-1} \le 3(t + 1) 2^{5t}$,
total expected $\Xi$-samples $\le 8 \cdot 2^t n + 3(t + 1) 2^{5t}$), and Stage 3 ($k < 4^t$ bad
generators with $M_2 = 32 \cdot 2^{3t}(n + 2t + 1)$ shots each, failure $\le 2^{-n}$), recovering
`pureState ψ` exactly with total failure probability $\le 4 \cdot 2^{-n}$. -/
theorem algorithm1_las_vegas_learning {n t : ℕ} {ψ : Qubits n} (hψ_t : IsTDopedState t ψ)
    (cd : CosetDecomp ψ (norm_of_isTDopedState hψ_t)) :
    let hψ := norm_of_isTDopedState hψ_t
    let N₁ := 8 * 2 ^ t * n
    let M₁ := 4 * 2 ^ (2 * t) * (2 * n + t + 4) + 1
    let M₂ := 32 * 2 ^ (3 * t) * (n + 2 * t + 1)
    have hM₁ : 0 < M₁ := Nat.succ_pos _
    -- 1. Total expected `Ξ`-sample complexity ≤ 8 * 2^t * n + 3 * (t + 1) * 2^(5t).
    ((N₁ : ℝ) + ∑ l ∈ Finset.range cd.numBad, (cd.missingCosetProb l)⁻¹ ≤
      8 * (2 : ℝ) ^ t * (n : ℝ) + 3 * ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * t)) ∧
    -- 2. Stage-1 + Stage-3 joint failure probability ≤ 4 * 2^(-n) with exact `pureState ψ` output.
    ((((stage1PMF ψ hψ (charDist ψ hψ) N₁ M₁).bind fun tr₁ ↦
      (Cslib.Probability.PMF.pi (fun i : Fin (cd.numBad + 1) ↦
        Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦
          pauliMeasurePMF ψ hψ (cd.rep i)))).map fun shots₃ ↦ (tr₁, shots₃)).toOuterMeasure
      { tr | ((2 ^ n : ℂ)⁻¹) • ∑ i : Fin (cd.numBad + 1),
          ((pauliEstimate t (tr.2 i) : ℂ) • pauliMat (cd.rep i)) *
            ((Nat.card (learnedStabilizerGroup tr.1.1 tr.1.2) : ℂ) •
              reconstructStabilizerProj hM₁ tr.1.1 tr.1.2) ≠ pureState ψ }).toReal ≤
      4 * ((2 : ℝ)⁻¹) ^ n) := by
  classical
  intro hψ N₁ M₁ M₂ hM₁
  refine ⟨?_, ?_⟩
  · have hS2 := (cd.sum_inv_missingCosetProb_le hψ_t).2
    dsimp only [N₁]; push_cast at hS2 ⊢; linarith
  · let G := stabilizerGroup ψ hψ
    let TrLV := ((Fin N₁ → PauliLabel n) × (Fin N₁ → Fin M₁ → Bool)) ×
      (Fin (cd.numBad + 1) → Fin M₂ → Bool)
    let lvPMF : PMF TrLV := (stage1PMF ψ hψ (charDist ψ hψ) N₁ M₁).bind fun tr₁ ↦
      (Cslib.Probability.PMF.pi (fun i : Fin (cd.numBad + 1) ↦
        Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦
          pauliMeasurePMF ψ hψ (cd.rep i)))).map fun shots₃ ↦ (tr₁, shots₃)
    let E₁ : Set TrLV := { tr | ¬(learnedStabilizerGroup tr.1.1 tr.1.2 = G ∧
      ∀ j : Fin N₁, allEqualShots (tr.1.2 j) →
        tr.1.1 j ∈ G ∧ outcomeSign (tr.1.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr.1.1 j)) }
    let E₃ : Set TrLV := { tr | ∃ i : Fin (cd.numBad + 1),
      pauliEstimate t (tr.2 i) ≠ pauliExpect ψ (cd.rep i) }
    have hsub : { tr : TrLV | ((2 ^ n : ℂ)⁻¹) • ∑ i : Fin (cd.numBad + 1),
          ((pauliEstimate t (tr.2 i) : ℂ) • pauliMat (cd.rep i)) *
            ((Nat.card (learnedStabilizerGroup tr.1.1 tr.1.2) : ℂ) •
              reconstructStabilizerProj hM₁ tr.1.1 tr.1.2) ≠ pureState ψ } ⊆ E₁ ∪ E₃ := by
      intro tr hne
      by_cases h1 : tr ∈ E₁
      · exact Or.inl h1
      · right
        by_contra h3
        simp only [E₁, Set.mem_ofPred_eq, not_not] at h1
        simp only [E₃, Set.mem_ofPred_eq, not_exists, ne_eq, not_not] at h3
        apply hne
        rw [reconstructStabilizerProj_eq hM₁ hψ h1.1 h1.2, h1.1, cd.pureState_eq_sum_proj]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h3 i]
    have hE₁ : (lvPMF.toOuterMeasure E₁).toReal ≤ 3 * ((2 : ℝ)⁻¹) ^ n := by
      have hEq₁ : E₁ = { tr : TrLV | tr.1 ∈ { tr₁ | ¬(learnedStabilizerGroup tr₁.1 tr₁.2 = G ∧
          ∀ j : Fin N₁, allEqualShots (tr₁.2 j) →
            tr₁.1 j ∈ G ∧ outcomeSign (tr₁.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr₁.1 j)) } } := rfl
      rw [hEq₁, show lvPMF = (stage1PMF ψ hψ (charDist ψ hψ) N₁ M₁).bind _ from rfl,
        toOuterMeasure_bind_map_fst]
      refine prob_stage1_fail_le (K := 2 * n + t + 4) (qmin := ((2 : ℝ) ^ t)⁻¹)
        (by omega : 1 ≤ M₁) hψ_t (charDist ψ hψ)
        (prob_charDist_mem_stabilizer_ge hψ_t)
        (fun g hg ↦ by
          rw [charDist_apply, charDist_apply, pauliExpect_zero hψ, ← sq_abs,
            (mem_stabilizerGroup_iff hψ).mp hg])
        ?_ (by omega) ?_ (by omega)
      · have hpos : (2 : ℝ) ^ t ≠ 0 := by positivity
        dsimp only [N₁]; push_cast; field_simp [hpos]; rfl
      · have hsub_k : 2 * n + t + 4 - n = n + t + 4 := by omega
        rw [hsub_k]
        have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
        dsimp only [N₁]; push_cast
        calc 2 * (8 * (2 : ℝ) ^ t * (n : ℝ))
            = 16 * (2 : ℝ) ^ t * (n : ℝ) := by ring
          _ ≤ 16 * (2 : ℝ) ^ t * (2 : ℝ) ^ n := by gcongr
          _ = (2 : ℝ) ^ (n + t + 4) := by rw [pow_add, pow_add]; norm_num; ring
    have hE₃ : (lvPMF.toOuterMeasure E₃).toReal ≤ ((2 : ℝ)⁻¹) ^ n := by
      dsimp only [lvPMF]
      refine toOuterMeasure_bind_map_cond_le _ _ E₃ (((2 : ℝ)⁻¹) ^ n) fun _ ↦ ?_
      let ν₃ := Cslib.Probability.PMF.pi (fun i : Fin (cd.numBad + 1) ↦
        Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ (cd.rep i)))
      change (ν₃.toOuterMeasure { shots₃ : Fin (cd.numBad + 1) → Fin M₂ → Bool |
          ∃ i, pauliEstimate t (shots₃ i) ≠ pauliExpect ψ (cd.rep i) }).toReal ≤ _
      have hsub₃ : { shots₃ : Fin (cd.numBad + 1) → Fin M₂ → Bool |
          ∃ i, pauliEstimate t (shots₃ i) ≠ pauliExpect ψ (cd.rep i) } ⊆
          ⋃ i ∈ (Finset.univ : Finset (Fin (cd.numBad + 1))),
            { shots₃ | pauliEstimate t (shots₃ i) ≠ pauliExpect ψ (cd.rep i) } := by
        rintro shots₃ ⟨i, hi⟩; exact Set.mem_biUnion (Finset.mem_univ i) hi
      have hbi : (ν₃.toOuterMeasure
          { shots₃ : Fin (cd.numBad + 1) → Fin M₂ → Bool |
            ∃ i, pauliEstimate t (shots₃ i) ≠ pauliExpect ψ (cd.rep i) }).toReal ≤
          ∑ i : Fin (cd.numBad + 1), (ν₃.toOuterMeasure
            { shots₃ | pauliEstimate t (shots₃ i) ≠ pauliExpect ψ (cd.rep i) }).toReal := by
        have hle := (ν₃.toOuterMeasure.mono hsub₃).trans
          (MeasureTheory.measure_biUnion_finset_le (μ := ν₃.toOuterMeasure) Finset.univ _)
        calc (ν₃.toOuterMeasure _).toReal
            ≤ (∑ i : Fin (cd.numBad + 1), ν₃.toOuterMeasure _).toReal :=
              ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) hle
          _ = _ := ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _
      have hsingle : ∀ i : Fin (cd.numBad + 1),
          (ν₃.toOuterMeasure
            { shots₃ | pauliEstimate t (shots₃ i) ≠ pauliExpect ψ (cd.rep i) }).toReal ≤
          ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
        intro i
        let Si : Set (Fin M₂ → Bool) := { s | pauliEstimate t s ≠ pauliExpect ψ (cd.rep i) }
        have hcoord : (ν₃.toOuterMeasure
            { shots₃ : Fin (cd.numBad + 1) → Fin M₂ → Bool | shots₃ i ∈ Si }).toReal =
            ((Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦
              pauliMeasurePMF ψ hψ (cd.rep i))).toOuterMeasure Si).toReal :=
          toOuterMeasure_pi_coord (fun j : Fin (cd.numBad + 1) ↦
            Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ (cd.rep j))) i Si
        change (ν₃.toOuterMeasure
          { shots₃ : Fin (cd.numBad + 1) → Fin M₂ → Bool | shots₃ i ∈ Si }).toReal ≤ _
        rw [hcoord]
        refine (prob_pauliEstimate_ne_le hψ_t (cd.rep i)).trans ?_
        have hdiv : -(M₂ : ℝ) / (32 * (2 : ℝ) ^ (3 * t)) = -((n + 2 * t + 1 : ℕ) : ℝ) := by
          dsimp only [M₂]; push_cast
          have hne : (2 : ℝ) ^ (3 * t) ≠ 0 := by positivity
          field_simp [hne]
        rw [hdiv]
        calc 2 * Real.exp (-((n + 2 * t + 1 : ℕ) : ℝ))
            ≤ 2 * ((2 : ℝ)⁻¹) ^ (n + 2 * t + 1) :=
              mul_le_mul_of_nonneg_left (real_exp_neg_nat_le_inv_two_pow _) (by norm_num)
          _ = ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
              rw [pow_succ, pow_add, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
                ← inv_pow]; ring
      have hcard_le : ((cd.numBad + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ t := by
        have h1 := cd.numBad_le_of_isTDoped hψ_t
        have h4 : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by norm_num)
        exact_mod_cast (show cd.numBad + 1 ≤ 4 ^ t by omega)
      calc (ν₃.toOuterMeasure _).toReal
          ≤ ∑ _i : Fin (cd.numBad + 1), ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n :=
            hbi.trans (Finset.sum_le_sum fun i _ ↦ hsingle i)
        _ = ((cd.numBad + 1 : ℕ) : ℝ) * (((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (4 : ℝ) ^ t * (((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n) := by gcongr
        _ = ((2 : ℝ)⁻¹) ^ n := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hunion : (lvPMF.toOuterMeasure
        { tr : TrLV | ((2 ^ n : ℂ)⁻¹) • ∑ i : Fin (cd.numBad + 1),
          ((pauliEstimate t (tr.2 i) : ℂ) • pauliMat (cd.rep i)) *
            ((Nat.card (learnedStabilizerGroup tr.1.1 tr.1.2) : ℂ) •
              reconstructStabilizerProj hM₁ tr.1.1 tr.1.2) ≠ pureState ψ }).toReal ≤
        (lvPMF.toOuterMeasure E₁).toReal + (lvPMF.toOuterMeasure E₃).toReal := by
      have hle := (lvPMF.toOuterMeasure.mono hsub).trans
        (MeasureTheory.measure_union_le (μ := lvPMF.toOuterMeasure) E₁ E₃)
      calc (lvPMF.toOuterMeasure _).toReal
          ≤ (lvPMF.toOuterMeasure E₁ + lvPMF.toOuterMeasure E₃).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hle
        _ = _ := ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
    linarith

end Papers.arxiv_2305_15398
