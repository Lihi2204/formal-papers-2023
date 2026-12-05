module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lesage-Landry, Julien Pallage,
   "Online Dynamic Submodular Optimization", arXiv:2306.10835 (v3),
   https://arxiv.org/abs/2306.10835.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10835.Greedy
public import Papers.arxiv_2306_10835.ProjectedGradient

import Mathlib.Data.Finset.SymmDiff

/-!
# Joint Intended-Domain Witnesses for Greedy and Projected Regret Bounds

This module establishes simultaneous intended-domain non-vacuity witnesses on finite ground sets
(`Fin 2`) over nontrivial horizons (`T = 2`) for the dynamic regret guarantees of *Online Dynamic
Submodular Optimization* (`arXiv:2306.10835v3` by Antoine Lesage-Landry and Julien Pallage):

* **Theorem 3.4 (`exists_joint_witness_thm1`)**: constrained `OSGA` with `β = 2 > 1`, time-varying
  objectives `f 0 ≠ f 1`, strict surrogates `ftilde t ≠ f t`, active updates `S 0 ≠ S 1`, and
  strictly positive path variation `0 < pathVariation 2 Sstar`.
* **Corollary 3.5 (`exists_joint_witness_cor1`)**: unconstrained `OSGA` (`Sset = Set.univ`,
  `α = β = 1`) with time-varying signed objectives `f 0 ≠ f 1` (verifying Corollary 3.5 without
  nonnegativity assumptions), active updates `S 0 ≠ S 1`, and `0 < pathVariation 2 Sstar`.
* **Corollary 3.7 (`exists_joint_witness_cor2`)**: constrained `OSGGA` with generic square-root
  approximations (`γ = 2 > 1`), `f 0 ≠ f 1`, active updates `S 0 ≠ S 1`, and positive variation.
* **Theorem 4.1 and Corollary 4.2 (`exists_joint_witness_thm2_cor3`)**: unconstrained `OSPGD` with
  time-varying normalized submodular objectives `f 0 ≠ f 1`, active iterate step `x 1 ≠ x 0`,
  deterministic `1`-rounding, expected threshold rounding, and high-probability threshold rounding.

## Main declarations

* `exists_joint_witness_thm1`, `exists_joint_witness_cor1`, `exists_joint_witness_cor2`,
  `exists_joint_witness_thm2_cor3`.

## Source correspondence

* Section 3, Theorem 3.4: `exists_joint_witness_thm1`.
* Section 3, Corollary 3.5: `exists_joint_witness_cor1`.
* Section 3, Definition 3.6 and Corollary 3.7: `exists_joint_witness_cor2`.
* Section 4, Theorem 4.1 and Corollary 4.2: `exists_joint_witness_thm2_cor3`.

## Formalization notes

All witnesses inhabit the repaired formulations in `Greedy` and `ProjectedGradient`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

open Optimization

section JointWitnesses

private lemma fin2_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  fin_cases t <;> simp

private lemma sum_inter_add_sum_sdiff_rw {V : Type*} [DecidableEq V] (A B : Finset V) (w : V → ℝ) :
    (∑ e ∈ A ∩ B, w e) + ∑ e ∈ A \ B, w e = ∑ e ∈ A, w e := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hun : A ∩ B ∪ A \ B = A := by
    ext e
    simp
  rw [← Finset.sum_union hdisj, hun]

private lemma isSymmDiffLipschitz_finsetSum {V : Type*} [DecidableEq V]
    (w : V → ℝ) (M : ℝ) (hw : ∀ e : V, |w e| ≤ M) :
    IsSymmDiffLipschitz (fun S : Finset V ↦ ∑ e ∈ S, w e) M := by
  intro S₁ S₂
  have h1 : (∑ e ∈ S₁ ∩ S₂, w e) + ∑ e ∈ S₁ \ S₂, w e = ∑ e ∈ S₁, w e :=
    sum_inter_add_sum_sdiff_rw S₁ S₂ w
  have h2 : (∑ e ∈ S₁ ∩ S₂, w e) + ∑ e ∈ S₂ \ S₁, w e = ∑ e ∈ S₂, w e := by
    rw [Finset.inter_comm]
    exact sum_inter_add_sum_sdiff_rw S₂ S₁ w
  have hdiff :
      (∑ e ∈ S₁, w e) - ∑ e ∈ S₂, w e = (∑ e ∈ S₁ \ S₂, w e) - ∑ e ∈ S₂ \ S₁, w e := by
    rw [← h1, ← h2]
    ring
  have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr fun e hA hB ↦
      (Finset.mem_sdiff.mp hB).2 (Finset.mem_sdiff.mp hA).1
  calc
    |(∑ e ∈ S₁, w e) - ∑ e ∈ S₂, w e|
        = |(∑ e ∈ S₁ \ S₂, w e) - ∑ e ∈ S₂ \ S₁, w e| := by rw [hdiff]
    _ ≤ |∑ e ∈ S₁ \ S₂, w e| + |∑ e ∈ S₂ \ S₁, w e| := abs_sub _ _
    _ ≤ (∑ e ∈ S₁ \ S₂, |w e|) + (∑ e ∈ S₂ \ S₁, |w e|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ e ∈ symmDiff S₁ S₂, |w e| := by
        rw [Finset.symmDiff_def, Finset.sum_union hdisj]
    _ ≤ ∑ _e ∈ symmDiff S₁ S₂, M := Finset.sum_le_sum fun e _ ↦ hw e
    _ = M * (symmDiffCard S₁ S₂ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, symmDiffCard_def, mul_comm]

private lemma lovaszExtension_finsetSum {E : Type*} [Fintype E]
    (w : E → ℝ) (x : E → ℝ) :
    lovaszExtension (fun S : Finset E ↦ ∑ e ∈ S, w e) x = ∑ e : E, x e * w e := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone x
  rw [lovaszExtension_eq_sum_greedyVec (fun S : Finset E ↦ ∑ e ∈ S, w e) hσ]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨i, rfl⟩ := σ.surjective e
  rw [greedyVec_sigma, chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i)]
  ring

private lemma lovaszSubgradient_finsetSum {E : Type*} [Fintype E]
    (w : E → ℝ) (x : EuclideanSpace ℝ E) :
    lovaszSubgradient (fun S : Finset E ↦ ∑ e ∈ S, w e) x = WithLp.toLp 2 w := by
  classical
  ext e
  rw [lovaszSubgradient_apply]
  set σ := (exists_equiv_antitone (x : E → ℝ)).choose
  obtain ⟨i, rfl⟩ := σ.surjective e
  rw [greedyVec_sigma, chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i)]
  ring

/-- **Joint intended-domain non-vacuity witness for Theorem 3.4 (`osga_dynamicAlphaRegret_le`)**:
inhabits `T = 2 > 0` on `V = Fin 2` with a constrained feasible set `Sset = {{0}, {1}}`,
time-varying nonnegative submodular objectives `f 0 ≠ f 1`, strict `β = 2 > 1` approximation
surrogates `ftilde t ≠ f t`, an active `OSGA` update sequence `S 0 = {1} → S 1 = {0}`, and
strictly positive comparator path variation `0 < pathVariation 2 Sstar`. -/
theorem exists_joint_witness_thm1 :
    ∃ (Sset : Set (Finset (Fin 2))) (α β L : ℝ)
      (f ftilde : Fin 2 → Finset (Fin 2) → ℝ)
      (S StildeStar Sstar : Fin 2 → Finset (Fin 2)),
      Sset.Nonempty ∧
      1 < β ∧ β ≤ α ∧ 0 < L ∧
      f 0 ≠ f 1 ∧
      (∀ t : Fin 2, ftilde t ≠ f t) ∧
      (∀ t : Fin 2, TauCeti.IsSubmodular (f t)) ∧
      (∀ t : Fin 2, IsBetaApprox β (f t) (ftilde t)) ∧
      (∀ t : Fin 2, ∀ S' ∈ Sset, 0 ≤ f t S') ∧
      (∀ t : Fin 2, IsSymmDiffLipschitz (ftilde t) L) ∧
      (∀ t : Fin 2, IsRoundMinimizer Sset (f t) (Sstar t)) ∧
      IsOSGASequence 2 Sset ftilde S StildeStar ∧
      S 0 ≠ S 1 ∧
      0 < pathVariation 2 Sstar ∧
      dynamicAlphaRegret 2 α f S Sstar ≤
        (f 0 (S 0) - α * f 0 (Sstar 0)) +
          (α * L * Real.sqrt (Fintype.card (Fin 2) : ℝ) / β) * pathVariation 2 StildeStar := by
  let Sset : Set (Finset (Fin 2)) := {({0} : Finset (Fin 2)), {1}}
  let w : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![1, 2] else ![2, 1]
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ ∑ e ∈ A, w t e
  let scale : Fin 2 → ℝ := fun t ↦ if t = 0 then 2 else 3 / 2
  let ftilde : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ scale t * f t A
  let Sstar : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {0} else {1}
  let S : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {1} else {0}
  have hf_ne : f 0 ≠ f 1 := by
    intro h
    have hval := congrFun h {0}
    simp [f, w] at hval
  have hft_ne : ∀ t : Fin 2, ftilde t ≠ f t := by
    intro t h
    have hval := congrFun h {0}
    fin_cases t <;> simp [ftilde, f, w, scale] at hval
  have hf_sub : ∀ t : Fin 2, TauCeti.IsSubmodular (f t) :=
    fun t ↦ TauCeti.isSubmodular_finsetSum (w t)
  have hw_nonneg : ∀ t e : Fin 2, 0 ≤ w t e := by
    intro t e
    fin_cases t <;> fin_cases e <;> norm_num [w]
  have hf_nonneg : ∀ (t : Fin 2) (A : Finset (Fin 2)), 0 ≤ f t A :=
    fun t A ↦ Finset.sum_nonneg fun e _ ↦ hw_nonneg t e
  have hβ : ∀ t : Fin 2, IsBetaApprox 2 (f t) (ftilde t) := by
    intro t
    refine ⟨by norm_num, fun A ↦ ?_⟩
    have hA := hf_nonneg t A
    rcases fin2_cases t with rfl | rfl
    · dsimp only [ftilde, scale]
      rw [ite_eq_left rfl]
      constructor <;> linarith
    · dsimp only [ftilde, scale]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      constructor <;> linarith
  have hL : ∀ t : Fin 2, IsSymmDiffLipschitz (ftilde t) 4 := by
    intro t
    have hsum_eq : ftilde t = fun A : Finset (Fin 2) ↦ ∑ e ∈ A, scale t * w t e := by
      ext A
      simp [ftilde, f, Finset.mul_sum]
    rw [hsum_eq]
    refine isSymmDiffLipschitz_finsetSum (fun e ↦ scale t * w t e) 4 fun e ↦ ?_
    fin_cases t <;> fin_cases e <;> norm_num [scale, w]
  have hSstar_mem : ∀ t : Fin 2, Sstar t ∈ Sset := by
    intro t
    fin_cases t
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hSstar_min : ∀ t : Fin 2, IsRoundMinimizer Sset (f t) (Sstar t) := by
    intro t
    refine ⟨hSstar_mem t, fun A hA ↦ ?_⟩
    rcases hA with rfl | rfl <;> fin_cases t <;> norm_num [f, w, Sstar]
  have hStilde_min : ∀ t : Fin 2, IsRoundMinimizer Sset (ftilde t) (Sstar t) := by
    intro t
    refine ⟨hSstar_mem t, fun A hA ↦ ?_⟩
    have hscale_pos : 0 < scale t := by fin_cases t <;> norm_num [scale]
    exact mul_le_mul_of_nonneg_left (hSstar_min t |>.le hA) hscale_pos.le
  have hosga : IsOSGASequence 2 Sset ftilde S Sstar := by
    refine ⟨fun _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _), hStilde_min, fun t ↦ ?_⟩
    fin_cases t
    rfl
  have hS_ne : S 0 ≠ S 1 := by decide
  have hvar_pos : 0 < pathVariation 2 Sstar := by
    rw [pathVariation_succ, Fin.sum_univ_one]
    have hcard2 : symmDiffCard (Sstar (0 : Fin 1).succ) (Sstar (0 : Fin 1).castSucc) = 2 := by
      decide
    rw [hcard2]
    norm_num
  have hreg := osga_dynamicAlphaRegret_le 2 Sset 2 2 4 (by norm_num) f ftilde S Sstar Sstar
    hβ (fun t A _ ↦ hf_nonneg t A) hL hSstar_min hosga le_rfl
  rw [dite_eq_left (by decide : 0 < 2)] at hreg
  exact ⟨Sset, 2, 2, 4, f, ftilde, S, Sstar, Sstar,
    ⟨{0}, Set.mem_insert _ _⟩, by norm_num, le_rfl, by norm_num,
    hf_ne, hft_ne, hf_sub, hβ, fun t A _ ↦ hf_nonneg t A, hL, hSstar_min, hosga,
    hS_ne, hvar_pos, hreg⟩

/-- **Joint intended-domain non-vacuity witness for Corollary 3.5
(`osga_unconstrained_dynamicRegret_le`)**: inhabits `T = 2 > 0` on `V = Fin 2` with
unconstrained feasible collection `Set.univ`, time-varying signed submodular objectives
`f 0 ≠ f 1` (taking negative values at optima), active unconstrained greedy updates
`S 0 = ∅ → S 1 = {0}`, and strictly positive comparator path variation `0 < pathVariation 2 Sstar`.
-/
theorem exists_joint_witness_cor1 :
    ∃ (L : ℝ) (f : Fin 2 → Finset (Fin 2) → ℝ) (S Sstar : Fin 2 → Finset (Fin 2)),
      0 < L ∧
      f 0 ≠ f 1 ∧
      (∀ t : Fin 2, TauCeti.IsSubmodular (f t)) ∧
      (∃ (t : Fin 2) (S' : Finset (Fin 2)), f t S' < 0) ∧
      (∀ t : Fin 2, IsSymmDiffLipschitz (f t) L) ∧
      (∀ t : Fin 2, IsRoundMinimizer Set.univ (f t) (Sstar t)) ∧
      IsOSGASequence 2 Set.univ f S Sstar ∧
      S 0 ≠ S 1 ∧
      0 < pathVariation 2 Sstar ∧
      dynamicRegret 2 f S Sstar ≤
        (f 0 (S 0) - f 0 (Sstar 0)) +
          (L * Real.sqrt (Fintype.card (Fin 2) : ℝ)) * pathVariation 2 Sstar := by
  let w : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![-1, 1] else ![1, -1]
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ ∑ e ∈ A, w t e
  let Sstar : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {0} else {1}
  let S : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then ∅ else {0}
  have hf_ne : f 0 ≠ f 1 := by
    intro h
    have hval := congrFun h {0}
    simp [f, w] at hval
    norm_num at hval
  have hf_sub : ∀ t : Fin 2, TauCeti.IsSubmodular (f t) :=
    fun t ↦ TauCeti.isSubmodular_finsetSum (w t)
  have hf_neg : ∃ (t : Fin 2) (S' : Finset (Fin 2)), f t S' < 0 := by
    refine ⟨0, {0}, ?_⟩
    simp [f, w]
  have hL : ∀ t : Fin 2, IsSymmDiffLipschitz (f t) 1 := by
    intro t
    refine isSymmDiffLipschitz_finsetSum (w t) 1 fun e ↦ ?_
    fin_cases t <;> fin_cases e <;> norm_num [w]
  have hSstar_min : ∀ t : Fin 2, IsRoundMinimizer Set.univ (f t) (Sstar t) := by
    intro t
    refine ⟨Set.mem_univ _, fun A _ ↦ ?_⟩
    rcases fin2_cases t with rfl | rfl
    · have hw0 : (fun e : Fin 2 ↦ w 0 e) = fun e ↦ ((![-1, 1] : Fin 2 → ℤ) e : ℝ) := by
        ext e; fin_cases e <;> norm_num [w]
      have hZ := (by
        decide : ∀ A : Finset (Fin 2),
          ∑ e ∈ ({0} : Finset (Fin 2)), (![-1, 1] : Fin 2 → ℤ) e ≤
            ∑ e ∈ A, (![-1, 1] : Fin 2 → ℤ) e) A
      dsimp only [f, Sstar]
      rw [ite_eq_left rfl, hw0]
      exact_mod_cast hZ
    · have hw1 : (fun e : Fin 2 ↦ w 1 e) = fun e ↦ ((![1, -1] : Fin 2 → ℤ) e : ℝ) := by
        ext e; fin_cases e <;> norm_num [w]
      have hZ := (by
        decide : ∀ A : Finset (Fin 2),
          ∑ e ∈ ({1} : Finset (Fin 2)), (![1, -1] : Fin 2 → ℤ) e ≤
            ∑ e ∈ A, (![1, -1] : Fin 2 → ℤ) e) A
      dsimp only [f, Sstar]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hw1]
      exact_mod_cast hZ
  have hosga : IsOSGASequence 2 Set.univ f S Sstar := by
    refine ⟨fun _ ↦ Set.mem_univ _, hSstar_min, fun t ↦ ?_⟩
    fin_cases t
    rfl
  have hS_ne : S 0 ≠ S 1 := by decide
  have hvar_pos : 0 < pathVariation 2 Sstar := by
    rw [pathVariation_succ, Fin.sum_univ_one]
    have hcard2 : symmDiffCard (Sstar (0 : Fin 1).succ) (Sstar (0 : Fin 1).castSucc) = 2 := by
      decide
    rw [hcard2]
    norm_num
  have hreg := osga_unconstrained_dynamicRegret_le 2 1 (by norm_num) f S Sstar
    hL hosga
  rw [dite_eq_left (by decide : 0 < 2)] at hreg
  exact ⟨1, f, S, Sstar, by norm_num, hf_ne, hf_sub, hf_neg, hL, hSstar_min, hosga,
    hS_ne, hvar_pos, hreg⟩

/-- **Joint intended-domain non-vacuity witness for Corollary 3.7
(`osgga_dynamicAlphaRegret_le`)**:
inhabits `T = 2 > 0` on `V = Fin 2` with constrained feasible set `Sset = {{0}, {1}}`,
strict `γ = 2 > 1` generic square-root approximations `fg t S = genericApprox (c t) S`,
time-varying submodular losses `f 0 ≠ f 1` bounded below by `ν = 1 > 0`, active `OSGGA` updates
`S 0 = {1} → S 1 = {0}`, and strictly positive path variation `0 < pathVariation 2 Sstar`. -/
theorem exists_joint_witness_cor2 :
    ∃ (Sset : Set (Finset (Fin 2))) (α γ ν Ltilde : ℝ)
      (f : Fin 2 → Finset (Fin 2) → ℝ) (c : Fin 2 → Fin 2 → ℝ)
      (S SgStar Sstar : Fin 2 → Finset (Fin 2)),
      Sset.Nonempty ∧
      1 < γ ∧ γ ≤ α ∧ 0 < ν ∧ 0 < Ltilde ∧
      f 0 ≠ f 1 ∧
      (∀ t : Fin 2, TauCeti.IsSubmodular (f t)) ∧
      (∀ t : Fin 2, IsGenericApprox γ (f t) (genericApprox (c t))) ∧
      (∀ t : Fin 2, ∀ S' ∈ Sset, ν ≤ f t S') ∧
      (∀ t : Fin 2, IsSymmDiffLipschitz (fun S' ↦ (genericApprox (c t) S') ^ 2) Ltilde) ∧
      (∀ t : Fin 2, IsRoundMinimizer Sset (f t) (Sstar t)) ∧
      IsOSGASequence 2 Sset (fun t S' ↦ (genericApprox (c t) S') ^ 2) S SgStar ∧
      S 0 ≠ S 1 ∧
      0 < pathVariation 2 Sstar ∧
      0 < pathVariation 2 SgStar ∧
      dynamicAlphaRegret 2 α f S Sstar ≤
        (f 0 (S 0) - α * f 0 (Sstar 0)) +
          (γ ^ 2 * Ltilde * Real.sqrt (Fintype.card (Fin 2) : ℝ) / ((1 + α) * ν)) *
            pathVariation 2 SgStar := by
  let Sset : Set (Finset (Fin 2)) := {({0} : Finset (Fin 2)), {1}}
  let w : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![1, 3] else ![3, 1]
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ ∑ e ∈ A, w t e
  let c : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![1, 4] else ![4, 1]
  let Sstar : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {0} else {1}
  let S : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {1} else {0}
  have hf_ne : f 0 ≠ f 1 := by
    intro h
    have hval := congrFun h {0}
    simp [f, w] at hval
  have hf_sub : ∀ t : Fin 2, TauCeti.IsSubmodular (f t) :=
    fun t ↦ TauCeti.isSubmodular_finsetSum (w t)
  have hc_nonneg : ∀ t i : Fin 2, 0 ≤ c t i := by
    intro t i
    fin_cases t <;> fin_cases i <;> norm_num [c]
  have hc_le : ∀ t i : Fin 2, c t i ≤ (2 : ℝ) ^ 2 := by
    intro t i
    fin_cases t <;> fin_cases i <;> norm_num [c]
  have hfg : ∀ t : Fin 2, IsGenericApprox 2 (f t) (genericApprox (c t)) := by
    intro t
    refine ⟨by norm_num, fun A ↦ ?_⟩
    rw [genericApprox_sq (c t) A (fun i _ ↦ hc_nonneg t i)]
    rcases fin2_cases t with rfl | rfl
    · have hc0 : (fun i : Fin 2 ↦ c 0 i) = fun i ↦ ((![1, 4] : Fin 2 → ℤ) i : ℝ) := by
        ext i; fin_cases i <;> simp [c]
      have hw0 : (fun e : Fin 2 ↦ w 0 e) = fun e ↦ ((![1, 3] : Fin 2 → ℤ) e : ℝ) := by
        ext e; fin_cases e <;> simp [w]
      have hZ := (by
        decide : ∀ A : Finset (Fin 2),
          (∑ i ∈ A, (![1, 4] : Fin 2 → ℤ) i) ≤ (∑ e ∈ A, (![1, 3] : Fin 2 → ℤ) e) ^ 2 ∧
            (∑ e ∈ A, (![1, 3] : Fin 2 → ℤ) e) ^ 2 ≤
              (2 : ℤ) ^ 2 * ∑ i ∈ A, (![1, 4] : Fin 2 → ℤ) i) A
      dsimp only [f]
      rw [hc0, hw0]
      exact ⟨by exact_mod_cast hZ.1, by exact_mod_cast hZ.2⟩
    · have hc1 : (fun i : Fin 2 ↦ c 1 i) = fun i ↦ ((![4, 1] : Fin 2 → ℤ) i : ℝ) := by
        ext i; fin_cases i <;> simp [c]
      have hw1 : (fun e : Fin 2 ↦ w 1 e) = fun e ↦ ((![3, 1] : Fin 2 → ℤ) e : ℝ) := by
        ext e; fin_cases e <;> simp [w]
      have hZ := (by
        decide : ∀ A : Finset (Fin 2),
          (∑ i ∈ A, (![4, 1] : Fin 2 → ℤ) i) ≤ (∑ e ∈ A, (![3, 1] : Fin 2 → ℤ) e) ^ 2 ∧
            (∑ e ∈ A, (![3, 1] : Fin 2 → ℤ) e) ^ 2 ≤
              (2 : ℤ) ^ 2 * ∑ i ∈ A, (![4, 1] : Fin 2 → ℤ) i) A
      dsimp only [f]
      rw [hc1, hw1]
      exact ⟨by exact_mod_cast hZ.1, by exact_mod_cast hZ.2⟩
  have hν_le : ∀ (t : Fin 2) (A : Finset (Fin 2)), A ∈ Sset → (1 : ℝ) ≤ f t A := by
    intro t A hA
    rcases hA with rfl | rfl <;> fin_cases t <;> norm_num [f, w]
  have hLg :
      ∀ t : Fin 2, IsSymmDiffLipschitz (fun A ↦ (genericApprox (c t) A) ^ 2) ((2 : ℝ) ^ 2) :=
    fun t ↦ isSymmDiffLipschitz_sq_genericApprox (c t) 2 fun i ↦ ⟨hc_nonneg t i, hc_le t i⟩
  have hSstar_mem : ∀ t : Fin 2, Sstar t ∈ Sset := by
    intro t
    fin_cases t
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hSstar_min : ∀ t : Fin 2, IsRoundMinimizer Sset (f t) (Sstar t) := by
    intro t
    refine ⟨hSstar_mem t, fun A hA ↦ ?_⟩
    rcases hA with rfl | rfl <;> fin_cases t <;> norm_num [f, w, Sstar]
  have hSg_min :
      ∀ t : Fin 2, IsRoundMinimizer Sset (fun A ↦ (genericApprox (c t) A) ^ 2) (Sstar t) := by
    intro t
    refine ⟨hSstar_mem t, fun A hA ↦ ?_⟩
    dsimp only
    rw [genericApprox_sq (c t) _ (fun i _ ↦ hc_nonneg t i),
      genericApprox_sq (c t) A (fun i _ ↦ hc_nonneg t i)]
    rcases hA with rfl | rfl <;> fin_cases t <;> norm_num [c, Sstar]
  have hosgga :
      IsOSGASequence 2 Sset (fun t A ↦ (genericApprox (c t) A) ^ 2) S Sstar := by
    refine ⟨fun _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _), hSg_min, fun t ↦ ?_⟩
    fin_cases t
    rfl
  have hS_ne : S 0 ≠ S 1 := by decide
  have hvar_pos : 0 < pathVariation 2 Sstar := by
    rw [pathVariation_succ, Fin.sum_univ_one]
    have hcard2 : symmDiffCard (Sstar (0 : Fin 1).succ) (Sstar (0 : Fin 1).castSucc) = 2 := by
      decide
    rw [hcard2]
    norm_num
  have hreg := osgga_dynamicAlphaRegret_le 2 Sset 2 2 1 ((2 : ℝ) ^ 2) f
    (fun t ↦ genericApprox (c t)) S Sstar Sstar hfg le_rfl (by norm_num) hν_le hLg
    hSstar_min hosgga
  rw [dite_eq_left (by decide : 0 < 2)] at hreg
  exact ⟨Sset, 2, 2, 1, (2 : ℝ) ^ 2, f, c, S, Sstar, Sstar,
    ⟨{0}, Set.mem_insert _ _⟩, by norm_num, le_rfl, by norm_num, by norm_num,
    hf_ne, hf_sub, hfg, hν_le, hLg, hSstar_min, hosgga, hS_ne, hvar_pos, hvar_pos, hreg⟩

/-- **Joint intended-domain non-vacuity witness for Theorem 4.1 (`ospgd_dynamicAlphaRegret_le`)
and Corollary 4.2 (`ospgd_threshold_expected_dynamicRegret_le` and
`ospgd_threshold_highProb_dynamicRegret_le`)**: inhabits `T = 2 > 0` on `V = Fin 2` with
`Sset = Set.univ`, time-varying normalized submodular objectives `f 0 ≠ f 1`, active `OSPGD`
iterates `x 1 ≠ x 0`, active deterministic `1`-rounding `round t (x t)`, strictly positive path
variation `0 < pathVariation 2 Sstar`, and all deterministic, expected, and high-probability
dynamic regret bounds simultaneously. -/
theorem exists_joint_witness_thm2_cor3 :
    ∃ (M δ α ε : ℝ) (f : Fin 2 → Finset (Fin 2) → ℝ)
      (Sstar : Fin 2 → Finset (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
      (hx₀ : x₀ ∈ feasibleHull (Set.univ : Set (Finset (Fin 2))))
      (round : Fin 2 → EuclideanSpace ℝ (Fin 2) → Finset (Fin 2)),
      0 < M ∧ 0 < δ ∧ 0 ≤ α ∧ 0 < ε ∧ ε ≤ 1 ∧
      f 0 ≠ f 1 ∧
      (∀ t : Fin 2, f t ∅ = 0) ∧
      (∀ t : Fin 2, TauCeti.IsSubmodular (f t)) ∧
      (∀ (t : Fin 2) (S : Finset (Fin 2)), |f t S| ≤ M) ∧
      (∀ t : Fin 2, IsRoundMinimizer Set.univ (f t) (Sstar t)) ∧
      (∀ t : Fin 2, IsAlphaRounding Set.univ α (f t) (round t)) ∧
      ospgdIterates Set.univ ⟨x₀, hx₀⟩ 2 f (δ / Real.sqrt (2 : ℝ)) x₀ 1 ≠
        ospgdIterates Set.univ ⟨x₀, hx₀⟩ 2 f (δ / Real.sqrt (2 : ℝ)) x₀ 0 ∧
      0 < pathVariation 2 Sstar ∧
      dynamicAlphaRegret 2 α f
          (fun t ↦ round t (ospgdIterates Set.univ ⟨x₀, hx₀⟩ 2 f (δ / Real.sqrt (2 : ℝ)) x₀ t.1))
          Sstar ≤
        α * ((Real.sqrt (Fintype.card (Fin 2) : ℝ) / δ) * pathVariation 2 Sstar +
          (5 * (Fintype.card (Fin 2) : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (2 : ℝ) ∧
      (∫ ω : Fin 2 → ℝ,
          dynamicRegret 2 f
            (fun t ↦ thresholdSet
              (ospgdIterates (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ 2 f
                (δ / Real.sqrt (2 : ℝ)) x₀ t.1 : Fin 2 → ℝ)
              (ω t))
            Sstar
        ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦
            MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
        ((Real.sqrt (Fintype.card (Fin 2) : ℝ) / δ) * pathVariation 2 Sstar +
          (5 * (Fintype.card (Fin 2) : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (2 : ℝ) ∧
      1 - ε ≤
        (MeasureTheory.Measure.pi fun _ : Fin 2 ↦
            MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real
          {ω : Fin 2 → ℝ |
            dynamicRegret 2 f
              (fun t ↦ thresholdSet
                (ospgdIterates (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ 2 f
                  (δ / Real.sqrt (2 : ℝ)) x₀ t.1 : Fin 2 → ℝ)
                (ω t))
              Sstar ≤
              ((Real.sqrt (Fintype.card (Fin 2) : ℝ) / δ) * pathVariation 2 Sstar +
                (5 * (Fintype.card (Fin 2) : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (2 : ℝ) +
                M * Real.sqrt (2 * (2 : ℝ) * Real.log (1 / ε))} := by
  let w : Fin 2 → Fin 2 → ℝ := fun t ↦ if t = 0 then ![-1, 1] else ![1, -1]
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ ∑ e ∈ A, w t e
  let Sstar : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {0} else {1}
  let x₀ : EuclideanSpace ℝ (Fin 2) := indicatorVec ({1} : Finset (Fin 2))
  let round : Fin 2 → EuclideanSpace ℝ (Fin 2) → Finset (Fin 2) := fun t x ↦
    if t = 0 then (if x 0 < x 1 then ∅ else {0}) else (if x 1 < x 0 then ∅ else {1})
  have hf_ne : f 0 ≠ f 1 := by
    intro h
    have hval := congrFun h {0}
    simp [f, w] at hval
    norm_num at hval
  have h0 : ∀ t : Fin 2, f t ∅ = 0 := fun t ↦ by simp [f]
  have hf_sub : ∀ t : Fin 2, TauCeti.IsSubmodular (f t) :=
    fun t ↦ TauCeti.isSubmodular_finsetSum (w t)
  have hM : ∀ (t : Fin 2) (A : Finset (Fin 2)), |f t A| ≤ 2 := by
    intro t A
    calc
      |f t A| ≤ ∑ e ∈ A, |w t e| := Finset.abs_sum_le_sum_abs (w t) A
      _ ≤ ∑ _e ∈ A, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          fin_cases t <;> fin_cases e <;> norm_num [w]
      _ = (A.card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast (Finset.card_le_univ A)
  have hSstar_min : ∀ t : Fin 2, IsRoundMinimizer Set.univ (f t) (Sstar t) := by
    intro t
    refine ⟨Set.mem_univ _, fun A _ ↦ ?_⟩
    rcases fin2_cases t with rfl | rfl
    · have hw0 : (fun e : Fin 2 ↦ w 0 e) = fun e ↦ ((![-1, 1] : Fin 2 → ℤ) e : ℝ) := by
        ext e; fin_cases e <;> norm_num [w]
      have hZ := (by
        decide : ∀ A : Finset (Fin 2),
          ∑ e ∈ ({0} : Finset (Fin 2)), (![-1, 1] : Fin 2 → ℤ) e ≤
            ∑ e ∈ A, (![-1, 1] : Fin 2 → ℤ) e) A
      dsimp only [f, Sstar]
      rw [ite_eq_left rfl, hw0]
      exact_mod_cast hZ
    · have hw1 : (fun e : Fin 2 ↦ w 1 e) = fun e ↦ ((![1, -1] : Fin 2 → ℤ) e : ℝ) := by
        ext e; fin_cases e <;> norm_num [w]
      have hZ := (by
        decide : ∀ A : Finset (Fin 2),
          ∑ e ∈ ({1} : Finset (Fin 2)), (![1, -1] : Fin 2 → ℤ) e ≤
            ∑ e ∈ A, (![1, -1] : Fin 2 → ℤ) e) A
      dsimp only [f, Sstar]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hw1]
      exact_mod_cast hZ
  have hx₀ : x₀ ∈ feasibleHull (Set.univ : Set (Finset (Fin 2))) :=
    indicatorVec_mem_feasibleHull (Set.mem_univ _)
  have hround : ∀ t : Fin 2, IsAlphaRounding Set.univ 1 (f t) (round t) := by
    intro t x hx
    refine ⟨Set.mem_univ _, ?_⟩
    have hx0 := mem_Icc_of_mem_feasibleHull hx 0
    have hx1 := mem_Icc_of_mem_feasibleHull hx 1
    rw [one_mul, lovaszExtension_finsetSum (w t) (x : Fin 2 → ℝ), Fin.sum_univ_two]
    rcases fin2_cases t with rfl | rfl
    · dsimp only [round, f, w]
      rw [ite_eq_left rfl, ite_eq_left rfl]
      split_ifs with hlt <;> simp <;> linarith [hx0.2, hx1.1]
    · dsimp only [round, f, w]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right h10, ite_eq_right h10]
      split_ifs with hlt <;> simp <;> linarith [hx0.1, hx1.2]
  have hx1_ne :
      ospgdIterates Set.univ ⟨x₀, hx₀⟩ 2 f (1 / Real.sqrt (2 : ℝ)) x₀ 1 ≠
        ospgdIterates Set.univ ⟨x₀, hx₀⟩ 2 f (1 / Real.sqrt (2 : ℝ)) x₀ 0 := by
    have hstep :
        ospgdIterates (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ 2 f
            (1 / Real.sqrt (2 : ℝ)) x₀ 1 =
          ospgdProjStep (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ (f 0)
            (1 / Real.sqrt (2 : ℝ)) x₀ :=
      ospgdIterates_succ_of_lt (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ 2 f
        (1 / Real.sqrt (2 : ℝ)) x₀ (by decide : 0 < 2)
    have hsubg : lovaszSubgradient (f 0) x₀ = WithLp.toLp 2 (w 0) :=
      lovaszSubgradient_finsetSum (w 0) x₀
    let η : ℝ := 1 / Real.sqrt (2 : ℝ)
    have hη_pos : 0 < η := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
    have hη_lt : η < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    let y : EuclideanSpace ℝ (Fin 2) := x₀ - η • lovaszSubgradient (f 0) x₀
    have hy_mem : y ∈ feasibleHull (Set.univ : Set (Finset (Fin 2))) := by
      have hy_eq :
          y = η • indicatorVec ({0} : Finset (Fin 2)) +
            (1 - η) • indicatorVec ({1} : Finset (Fin 2)) := by
        ext i
        fin_cases i <;> simp [y, x₀, hsubg, w, η]
      rw [hy_eq]
      exact convex_feasibleHull Set.univ
        (indicatorVec_mem_feasibleHull (Set.mem_univ _))
        (indicatorVec_mem_feasibleHull (Set.mem_univ _))
        hη_pos.le (by linarith) (by ring)
    have hproj :
        GameTheory.hilbertProjection (feasibleHull Set.univ) ⟨x₀, hx₀⟩
          (feasibleHull_isComplete Set.univ) (convex_feasibleHull Set.univ) y = y :=
      GameTheory.hilbertProjection_eq_self ⟨x₀, hx₀⟩
        (feasibleHull_isComplete Set.univ) (convex_feasibleHull Set.univ) hy_mem
    have hne_yx : y ≠ x₀ := by
      intro hyx
      have h0_eq : y 0 = x₀ 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hyx
      simp [y, x₀, hsubg, w] at h0_eq
      linarith
    have hstep' :
        ospgdIterates (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ 2 f η x₀ 1 = y := by
      simpa only [η, ospgdProjStep_def] using hstep.trans hproj
    have hzero : ospgdIterates (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ 2 f η x₀ 0 = x₀ :=
      ospgdIterates_zero _ _ _ _ _ _
    change ospgdIterates (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ 2 f η x₀ 1 ≠
      ospgdIterates (Set.univ : Set (Finset (Fin 2))) ⟨x₀, hx₀⟩ 2 f η x₀ 0
    rw [hstep', hzero]
    exact hne_yx
  have hvar_pos : 0 < pathVariation 2 Sstar := by
    rw [pathVariation_succ, Fin.sum_univ_one]
    have hcard2 : symmDiffCard (Sstar (0 : Fin 1).succ) (Sstar (0 : Fin 1).castSucc) = 2 := by
      decide
    rw [hcard2]
    norm_num
  exact ⟨2, 1, 1, 1 / 2, f, Sstar, x₀, hx₀, round,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hf_ne, h0, hf_sub, hM, hSstar_min, hround, hx1_ne, hvar_pos,
    ospgd_dynamicAlphaRegret_le h0 hf_sub hM (fun _ ↦ Set.mem_univ _) hx₀
      (by norm_num) (by norm_num) hround,
    ospgd_threshold_expected_dynamicRegret_le h0 hf_sub hM hx₀ (by norm_num),
    ospgd_threshold_highProb_dynamicRegret_le h0 hf_sub hM hx₀
      (by norm_num) (by norm_num) (by norm_num)⟩

end JointWitnesses

end Papers.arxiv_2306_10835

end
