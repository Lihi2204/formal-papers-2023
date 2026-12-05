module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14176.DifferenceDefs

import PaperLib.Probability.RandomWalk.DiscreteTorus.SpectralKernel
import Papers.arxiv_2311_14176.KolmogorovDuality

/-!
# Coupled Random Walks, Second-Moment Duality, and Difference Process

Establishes the structural symmetries, second-moment duality, Dirichlet-form identities, and
difference-process intertwining for $\mathrm{CRW}(\mathbb{T}^d_N)$, $Z_t = X_t - Y_t$, and the
defect-free double-rate walk $Z_t^0$.

## Main declarations

* `Papers.«arxiv-2311.14176».crwTransition_symm`,
  `Papers.«arxiv-2311.14176».crwTransition_nonneg`,
  `Papers.«arxiv-2311.14176».sum_crwTransition_row`,
  `Papers.«arxiv-2311.14176».sum_crwTransition_col`,
  `Papers.«arxiv-2311.14176».crwTransition_add_right`,
  `Papers.«arxiv-2311.14176».crwTransition_swap`,
  `Papers.«arxiv-2311.14176».crwTransition_neg`, `Papers.«arxiv-2311.14176».crwTransition_perm`:
  reversibility, stochasticity, and torus symmetries of $\mathrm{CRW}(\mathbb{T}^d_N)$.
* `Papers.«arxiv-2311.14176».avgGenerator_mul_eval`,
  `Papers.«arxiv-2311.14176».integral_etaTransition_mul_eq_crwTransition`,
  `Papers.«arxiv-2311.14176».integral_etaProcess_mul_eq_crwTransition`,
  `Papers.«arxiv-2311.14176».integral_etaKernel_mul_eq_crwTransition`: second-moment duality
  between $\mathrm{Avg}(\mathbb{T}^d_N)$ and $\mathrm{CRW}(\mathbb{T}^d_N)$.
* `Papers.«arxiv-2311.14176».dirichletForm_avg_div_eq_crw_diff`,
  `Papers.«arxiv-2311.14176».counterexample_dir_form_crw_two`: Dirichlet-form identity for
  $3 \le N$ and counterexample at $N = 2$.
* `Papers.«arxiv-2311.14176».jumpGenerator_diffRate_eq_diffGenerator`,
  `Papers.«arxiv-2311.14176».jumpGenerator_crwRate_sub`,
  `Papers.«arxiv-2311.14176».sum_crwTransition_sub_eq_diffKernel`,
  `Papers.«arxiv-2311.14176».dirichletForm_avg_div_eq_diffKernel_sub`,
  `Papers.«arxiv-2311.14176».dirichletForm_rw_div_eq_diffFreeKernel_sub`,
  `Papers.«arxiv-2311.14176».diffFreeKernel_sub_le_diffKernel_sub`: generator and semigroup
  intertwining for $Z_t = X_t - Y_t$, Dirichlet-form kernel formulas, and Jensen comparison.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2311.14176`), Section 3.1 (`sec:crw`,
  `eq:dual-CRW`, `pr:dir-form-CRW`, `eq:dir-form-CRW`) and Section 3.2 (`sec:difference-process`,
  `eq:dir-form-S`, `eq:dir-form-S0`, `eq:ineq-S-S0`).

## Formalization notes

* Proposition 3.1 (`pr:dir-form-CRW`, `eq:dir-form-CRW`, `main.tex` lines 427–432) and
  Proposition 3.2 (`eq:dir-form-S`, `main.tex` lines 481–486) omit the degree restriction
  $N \ge 3$: at $N = 2$, $+1 = -1$ in $\mathbb{Z}/2\mathbb{Z}$, so `discreteTorusGraph d 2` has
  degree $d$ rather than $2d$ (`counterexample_dir_form_crw_two`,
  `counterexample_dir_form_diffKernel_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Matrix

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
      (by rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)])

private lemma sum_neighborFinset_swap {d N : ℕ} [NeZero N]
    (F : (Fin d → ZMod N) → (Fin d → ZMod N) → ℝ) :
    ∑ u : Fin d → ZMod N, ∑ v ∈ (discreteTorusGraph d N).neighborFinset u, F u v =
      ∑ u : Fin d → ZMod N, ∑ v ∈ (discreteTorusGraph d N).neighborFinset u, F v u := by
  simp_rw [neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [(discreteTorusGraph d N).adj_comm]

private lemma sum_neighborFinset_sub_right {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N)
    (f : (Fin d → ZMod N) → ℝ) :
    ∑ v ∈ (discreteTorusGraph d N).neighborFinset x, f (v - y) =
      ∑ w ∈ (discreteTorusGraph d N).neighborFinset (x - y), f w := by
  refine Finset.sum_bij (fun v _ ↦ v - y) ?_ (fun _ _ _ _ h ↦ sub_left_injective h)
    (fun w hw ↦ ⟨w + y, ?_, add_sub_cancel_right w y⟩) (fun _ _ ↦ rfl)
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    simpa only [sub_eq_add_neg] using (discreteTorusGraph_adj_add_right d N x v (-y)).mpr hv
  · rw [mem_neighborFinset] at hw ⊢
    rw [← sub_add_cancel x y]
    exact (discreteTorusGraph_adj_add_right d N (x - y) w y).mpr hw

private lemma sum_neighborFinset_sub_left {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N)
    (f : (Fin d → ZMod N) → ℝ) :
    ∑ v ∈ (discreteTorusGraph d N).neighborFinset y, f (x - v) =
      ∑ w ∈ (discreteTorusGraph d N).neighborFinset (x - y), f w := by
  refine Finset.sum_bij (fun v _ ↦ x - v) ?_ (fun _ _ _ _ h ↦ sub_right_injective h)
    (fun w hw ↦ ⟨x - w, ?_, sub_sub_cancel x w⟩) (fun _ _ ↦ rfl)
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    have hv' := (discreteTorusGraph_adj_neg d N y v).mpr hv
    simpa only [sub_eq_add_neg] using (discreteTorusGraph_adj_add_left d N (-y) (-v) x).mpr hv'
  · rw [mem_neighborFinset] at hw ⊢
    have hw' := (discreteTorusGraph_adj_neg d N (x - y) w).mpr hw
    have ha := (discreteTorusGraph_adj_add_left d N (-(x - y)) (-w) x).mpr hw'
    simpa only [neg_sub, add_sub_cancel, ← sub_eq_add_neg] using ha

/-! ### 1. Properties and Symmetries of `crwRate` and `crwTransition` -/

private lemma sym2EdgeAvgMatrix_map_apply {d N : ℕ}
    (φ : (Fin d → ZMod N) ≃ (Fin d → ZMod N)) (e : Sym2 (Fin d → ZMod N))
    (x y : Fin d → ZMod N) :
    sym2EdgeAvgMatrix (Sym2.map φ e) (φ x) (φ y) = sym2EdgeAvgMatrix e x y := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.map_mk, sym2EdgeAvgMatrix_mk, edgeAvgMatrix_apply, edgeAvgUpdate_apply,
      Pi.single_apply, φ.injective.eq_iff]

private lemma crwRate_map_iso {d N : ℕ} [NeZero N]
    (φ : discreteTorusGraph d N ≃g discreteTorusGraph d N)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwRate d N (φ p.1, φ p.2) (φ q.1, φ q.2) = crwRate d N p q := by
  have heq_iff : (φ p.1, φ p.2) = (φ q.1, φ q.2) ↔ p = q := by
    simp [Prod.ext_iff, φ.injective.eq_iff]
  let eMap : Sym2 (Fin d → ZMod N) ≃ Sym2 (Fin d → ZMod N) :=
    { toFun := Sym2.map φ.toEquiv
      invFun := Sym2.map φ.toEquiv.symm
      left_inv := fun e ↦ by
        refine Sym2.ind (fun a b ↦ ?_) e
        exact congrArg₂ (fun u v ↦ s(u, v))
          (φ.toEquiv.symm_apply_apply a) (φ.toEquiv.symm_apply_apply b)
      right_inv := fun e ↦ by
        refine Sym2.ind (fun a b ↦ ?_) e
        exact congrArg₂ (fun u v ↦ s(u, v))
          (φ.toEquiv.apply_symm_apply a) (φ.toEquiv.apply_symm_apply b) }
  have he_mem : ∀ e, e ∈ (discreteTorusGraph d N).edgeFinset ↔
      eMap e ∈ (discreteTorusGraph d N).edgeFinset := fun e ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      simp only [eMap, Equiv.coe_fn_mk, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
      exact φ.map_rel_iff.symm
  simp only [crwRate_def, heq_iff]
  split_ifs with hpq
  · rfl
  · refine (Finset.sum_bij (fun e _ ↦ eMap e) (fun e he ↦ (he_mem e).mp he)
      (fun _ _ _ _ h ↦ eMap.injective h)
      (fun e' he' ↦ ⟨eMap.symm e', (he_mem (eMap.symm e')).mpr (by simpa using he'), by simp⟩)
      (fun e _ ↦ ?_)).symm
    have h1 := sym2EdgeAvgMatrix_map_apply φ.toEquiv e p.1 q.1
    have h2 := sym2EdgeAvgMatrix_map_apply φ.toEquiv e p.2 q.2
    simp only [RelIso.coe_fn_toEquiv] at h1 h2
    simp only [eMap, Equiv.coe_fn_mk, RelIso.coe_fn_toEquiv, h1, h2]

/-- Symmetry (reversibility with respect to counting measure) of `crwTransition`. -/
theorem crwTransition_symm (d N : ℕ) [NeZero N] (t : ℝ)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwTransition d N t p q = crwTransition d N t q p := by
  rw [crwTransition_def]
  simpa [Matrix.transpose_apply] using
    congrFun (congrFun (heatKernelMatrix_isSymm (crwRate_symm d N) t).eq q) p

/-- Entrywise nonnegativity of `crwTransition d N t` for `0 ≤ t`. -/
theorem crwTransition_nonneg (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    0 ≤ crwTransition d N t p q := by
  rw [crwTransition_def]
  exact heatKernelMatrix_nonneg (hasNonnegOffDiag_crwRate d N) ht p q

/-- Every row of `crwTransition d N t` sums to `1`. -/
theorem sum_crwTransition_row (d N : ℕ) [NeZero N] (t : ℝ)
    (p : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    ∑ q : (Fin d → ZMod N) × (Fin d → ZMod N), crwTransition d N t p q = 1 := by
  rw [crwTransition_def]
  exact sum_heatKernelMatrix_row (crwRate d N) t p

/-- Every column of `crwTransition d N t` sums to `1`. -/
theorem sum_crwTransition_col (d N : ℕ) [NeZero N] (t : ℝ)
    (q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    ∑ p : (Fin d → ZMod N) × (Fin d → ZMod N), crwTransition d N t p q = 1 := by
  simp_rw [crwTransition_symm d N t _ q]
  exact sum_crwTransition_row d N t q

/-- Entrywise upper bound `crwTransition d N t p q ≤ 1` for `0 ≤ t`. -/
theorem crwTransition_le_one (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwTransition d N t p q ≤ 1 := by
  rw [← sum_crwTransition_row d N t p]
  exact Finset.single_le_sum (fun r _ ↦ crwTransition_nonneg d N ht p r) (Finset.mem_univ q)

/-- Evaluation of `crwTransition` at `t = 0`. -/
@[simp] theorem crwTransition_zero (d N : ℕ) [NeZero N]
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwTransition d N 0 p q = if p = q then 1 else 0 := by
  rw [crwTransition_def, heatKernelMatrix_zero, Matrix.one_apply]

/-- Graph-automorphism invariance of `crwTransition`. -/
theorem crwTransition_iso (d N : ℕ) [NeZero N]
    (φ : discreteTorusGraph d N ≃g discreteTorusGraph d N) (t : ℝ)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwTransition d N t (φ p.1, φ p.2) (φ q.1, φ q.2) = crwTransition d N t p q := by
  rw [crwTransition_def]
  exact heatKernelMatrix_equiv (crwRate d N) (Equiv.prodCongr φ.toEquiv φ.toEquiv)
    (fun a b ↦ crwRate_map_iso φ a b) t p q

/-- Diagonal translation invariance of `crwTransition`. -/
theorem crwTransition_add_right (d N : ℕ) [NeZero N] (t : ℝ)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) (z : Fin d → ZMod N) :
    crwTransition d N t (p.1 + z, p.2 + z) (q.1 + z, q.2 + z) = crwTransition d N t p q :=
  crwTransition_iso d N (discreteTorusTranslateIso d N z) t p q

/-- Negation invariance of `crwTransition`. -/
theorem crwTransition_neg (d N : ℕ) [NeZero N] (t : ℝ)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwTransition d N t (-p.1, -p.2) (-q.1, -q.2) = crwTransition d N t p q :=
  crwTransition_iso d N (discreteTorusNegIso d N) t p q

/-- Coordinate-permutation invariance of `crwTransition`. -/
theorem crwTransition_perm (d N : ℕ) [NeZero N] (σ : Fin d ≃ Fin d) (t : ℝ)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwTransition d N t (p.1 ∘ σ, p.2 ∘ σ) (q.1 ∘ σ, q.2 ∘ σ) = crwTransition d N t p q :=
  crwTransition_iso d N (discreteTorusPermIso d N σ) t p q

/-- Particle-swap symmetry `(x, y) ↦ (y, x)` of `crwTransition`. -/
theorem crwTransition_swap (d N : ℕ) [NeZero N] (t : ℝ)
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwTransition d N t p.swap q.swap = crwTransition d N t p q := by
  have hrate : ∀ a b : (Fin d → ZMod N) × (Fin d → ZMod N),
      crwRate d N a.swap b.swap = crwRate d N a b := fun a b ↦ by
    simp only [crwRate_def, Prod.swap_inj]
    split_ifs
    · rfl
    · exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
  rw [crwTransition_def]
  exact heatKernelMatrix_equiv (crwRate d N) (Equiv.prodComm _ _) hrate t p q

/-- Edge-sum representation of `jumpGenerator (crwRate d N)`. -/
theorem jumpGenerator_crwRate_eq_sum_edgeFinset (d N : ℕ) [NeZero N]
    (Φ : ((Fin d → ZMod N) × (Fin d → ZMod N)) → ℝ)
    (p : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    jumpGenerator (crwRate d N) Φ p = ∑ e ∈ (discreteTorusGraph d N).edgeFinset,
      ((∑ q : (Fin d → ZMod N) × (Fin d → ZMod N),
        sym2EdgeAvgMatrix e p.1 q.1 * sym2EdgeAvgMatrix e p.2 q.2 * Φ q) - Φ p) := by
  have hterm : ∀ q : (Fin d → ZMod N) × (Fin d → ZMod N),
      crwRate d N p q * (Φ q - Φ p) =
        (∑ e ∈ (discreteTorusGraph d N).edgeFinset,
          sym2EdgeAvgMatrix e p.1 q.1 * sym2EdgeAvgMatrix e p.2 q.2) * (Φ q - Φ p) := fun q ↦ by
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [crwRate_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hpq h)]
  have hsum_one : ∀ e ∈ (discreteTorusGraph d N).edgeFinset,
      ∑ q : (Fin d → ZMod N) × (Fin d → ZMod N),
        sym2EdgeAvgMatrix e p.1 q.1 * sym2EdgeAvgMatrix e p.2 q.2 = 1 := fun e _ ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (isStochasticMatrix_sym2EdgeAvgMatrix e).row_sum p.2, mul_one,
      (isStochasticMatrix_sym2EdgeAvgMatrix e).row_sum p.1]
  rw [jumpGenerator_apply]
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_one e he, one_mul]

/-! ### 2. Second-Moment Duality -/

/-- Action of `avgGenerator` on quadratic pair observables equals
`jumpGenerator (crwRate d N)`. -/
theorem avgGenerator_mul_eval (d N : ℕ) [NeZero N] (x y : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → ℝ) :
    avgGenerator d N (fun ζ ↦ ζ x * ζ y) η =
      jumpGenerator (crwRate d N) (fun p ↦ η p.1 * η p.2) (x, y) := by
  rw [avgGenerator_eq_sum_edgeFinset, jumpGenerator_crwRate_eq_sum_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  have hvec : ∀ z : Fin d → ZMod N,
      (η ᵥ* sym2EdgeAvgMatrix e) z = ∑ u, sym2EdgeAvgMatrix e z u * η u := fun z ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun u _ ↦ by
      have hs := congrFun (congrFun (isSymm_sym2EdgeAvgMatrix e).eq z) u
      simpa [Matrix.transpose_apply, mul_comm] using congrArg (· * η u) hs
  rw [hvec x, hvec y, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

private lemma matrixAvgGenerator_entry_mul (d N : ℕ) [NeZero N] (x₁ x₂ y₁ y₂ : Fin d → ZMod N)
    (M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) :
    matrixAvgGenerator d N (fun A ↦ A x₁ y₁ * A x₂ y₂) M =
      jumpGenerator (crwRate d N) (fun q ↦ M x₁ q.1 * M x₂ q.2) (y₁, y₂) := by
  rw [matrixAvgGenerator_def, jumpGenerator_crwRate_eq_sum_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  have hmul : ∀ x y : Fin d → ZMod N,
      (M * sym2EdgeAvgMatrix e) x y = ∑ q, sym2EdgeAvgMatrix e y q * M x q := fun x y ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by
      have hs := congrFun (congrFun (isSymm_sym2EdgeAvgMatrix e).eq y) q
      simpa [Matrix.transpose_apply, mul_comm] using congrArg (M x q * ·) hs
  rw [hmul x₁ y₁, hmul x₂ y₂, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by ring

/-- Second-moment duality for the graphical transition matrix `etaTransition` (`0 ≤ t`). -/
theorem integral_etaTransition_mul_eq_crwTransition (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (x₁ x₂ y₁ y₂ : Fin d → ZMod N) :
    ∫ ω, etaTransition d N 0 t ω x₁ y₁ * etaTransition d N 0 t ω x₂ y₂ ∂avgEnvLaw d N =
      crwTransition d N t (x₁, x₂) (y₁, y₂) := by
  let q := crwRate d N
  let F : (Fin d → ZMod N) × (Fin d → ZMod N) →
      Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ := fun y M ↦ M x₁ y.1 * M x₂ y.2
  have hF_cont : ∀ y, Continuous (F y) := fun y ↦ by dsimp only [F]; fun_prop
  have hint : ∀ s z, Integrable (fun ω ↦ F z (etaTransition d N 0 s ω)) (avgEnvLaw d N) :=
    fun s z ↦ integrable_comp_etaTransition d N (hF_cont z) 0 s
  let m : ℝ → ((Fin d → ZMod N) × (Fin d → ZMod N)) → ℝ :=
    fun s z ↦ ∫ ω, F z (etaTransition d N 0 s ω) ∂avgEnvLaw d N
  let u : ℝ → ((Fin d → ZMod N) × (Fin d → ZMod N)) → ℝ :=
    fun s ↦ if 0 ≤ s then m s else jumpSemigroup q s (m 0)
  have hm0 : m 0 = fun z ↦ if z = (x₁, x₂) then 1 else 0 := by
    ext z
    simp only [m, F, etaTransition_self, Matrix.one_apply, integral_const, probReal_univ,
      smul_eq_mul]
    by_cases h1 : x₁ = z.1 <;> by_cases h2 : x₂ = z.2 <;>
      simp [h1, h2, Prod.ext_iff, eq_comm]
  have hu0 : u 0 = m 0 := by simp [u]
  have hm_deriv_Ici : ∀ {s : ℝ}, 0 ≤ s → ∀ z,
      HasDerivWithinAt (fun r ↦ m r z) (jumpGenerator q (m s) z) (Set.Ici 0) s := by
    intro s hs z
    have hd := hasDerivWithinAt_integral_etaTransition d N (hF_cont z) hs
    have hgen : ∫ ω, matrixAvgGenerator d N (F z) (etaTransition d N 0 s ω) ∂avgEnvLaw d N =
        jumpGenerator q (m s) z := by
      simp_rw [F, matrixAvgGenerator_entry_mul, jumpGenerator_apply]
      have hterm : (fun ω ↦ ∑ r : (Fin d → ZMod N) × (Fin d → ZMod N),
            crwRate d N (z.1, z.2) r *
              (etaTransition d N 0 s ω x₁ r.1 * etaTransition d N 0 s ω x₂ r.2 -
                etaTransition d N 0 s ω x₁ z.1 * etaTransition d N 0 s ω x₂ z.2)) =
          fun ω ↦ ∑ r : (Fin d → ZMod N) × (Fin d → ZMod N),
            (crwRate d N (z.1, z.2) r *
              (F r (etaTransition d N 0 s ω) - F z (etaTransition d N 0 s ω))) := rfl
      rw [hterm]
      rw [integral_finset_sum_fun Finset.univ
        (f := fun r ω ↦ crwRate d N (z.1, z.2) r *
          (F r (etaTransition d N 0 s ω) - F z (etaTransition d N 0 s ω)))
        fun r _ ↦ ((hint s r).sub (hint s z)).const_mul (crwRate d N (z.1, z.2) r)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, integral_sub (hint s r) (hint s z)]
    rwa [hgen] at hd
  have hu_deriv : ∀ s z, HasDerivAt (fun r ↦ u r z) (jumpGenerator q (u s) z) s := fun s z ↦ by
    rcases lt_trichotomy 0 s with hs | rfl | hs
    · have heq : (fun r ↦ u r z) =ᶠ[nhds s] fun r ↦ m r z := by
        filter_upwards [Ioi_mem_nhds hs] with r hr; simp [u, hr.le]
      simpa only [u, hs.le, ↓reduceIte] using
        ((hm_deriv_Ici hs.le z).hasDerivAt (Ici_mem_nhds hs)).congr_of_eventuallyEq heq
    · have h1 : HasDerivWithinAt (fun r ↦ u r z) (jumpGenerator q (u 0) z) (Set.Ici 0) 0 := by
        have hd := hm_deriv_Ici le_rfl z; rw [← hu0] at hd
        exact hd.congr (fun r hr ↦ by simp [u, Set.mem_Ici.mp hr]) (by simp [u])
      have h2 : HasDerivWithinAt (fun r ↦ u r z) (jumpGenerator q (u 0) z) (Set.Iic 0) 0 := by
        have hd : HasDerivWithinAt (fun r ↦ jumpSemigroup q r (m 0) z)
            (jumpGenerator q (u 0) z) (Set.Iic 0) 0 := by
          have h0 : jumpGenerator q (u 0) z = jumpGenerator q (jumpSemigroup q 0 (m 0)) z := by
            rw [hu0, jumpSemigroup_zero_apply]
          rw [h0]; exact (hasDerivAt_jumpSemigroup q (m 0) z 0).hasDerivWithinAt
        refine hd.congr (fun r hr ↦ ?_) (by simp [u])
        rcases eq_or_lt_of_le hr with rfl | hneg
        · simp [u]
        · simp [u, not_le.mpr hneg]
      have hunion := h1.union h2; rwa [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hunion
    · have heq : (fun r ↦ u r z) =ᶠ[nhds s] fun r ↦ jumpSemigroup q r (m 0) z := by
        filter_upwards [Iio_mem_nhds hs] with r hr; simp [u, not_le.mpr hr]
      simpa only [u, not_le.mpr hs, ↓reduceIte] using
        (hasDerivAt_jumpSemigroup q (m 0) z s).congr_of_eventuallyEq heq
  have heq := congrFun (eq_jumpSemigroup_of_hasDerivAt q u hu_deriv t) (y₁, y₂)
  simp only [u, ht, le_rfl, ↓reduceIte, hm0] at heq
  change m t (y₁, y₂) = _ at heq
  rw [← heatKernelMatrix_apply_eq_jumpSemigroup, ← crwTransition_def, crwTransition_symm] at heq
  exact heq

/-- Second-moment duality for general initial profiles `ξ` (`0 ≤ t`). -/
theorem integral_etaProcess_mul_eq_crwTransition (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t) (x y : Fin d → ZMod N) :
    ∫ ω, etaProcess d N ξ t ω x * etaProcess d N ξ t ω y ∂avgEnvLaw d N =
      ∑ p : (Fin d → ZMod N) × (Fin d → ZMod N),
        (ξ p.1 * ξ p.2) * crwTransition d N t p (x, y) := by
  have hint : ∀ p : (Fin d → ZMod N) × (Fin d → ZMod N),
      Integrable (fun ω ↦ (ξ p.1 * ξ p.2) *
        (etaTransition d N 0 t ω p.1 x * etaTransition d N 0 t ω p.2 y)) (avgEnvLaw d N) :=
    fun p ↦ integrable_comp_etaTransition d N
      (F := fun M ↦ (ξ p.1 * ξ p.2) * (M p.1 x * M p.2 y)) (by fun_prop) 0 t
  have hprod : (fun ω ↦ etaProcess d N ξ t ω x * etaProcess d N ξ t ω y) =
      fun ω ↦ ∑ p : (Fin d → ZMod N) × (Fin d → ZMod N), (ξ p.1 * ξ p.2) *
        (etaTransition d N 0 t ω p.1 x * etaTransition d N 0 t ω p.2 y) := funext fun ω ↦ by
    simp_rw [etaProcess_eq_sum_etaKernel, etaKernel_def, Finset.sum_mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod, integral_finset_sum_fun _ fun p _ ↦ hint p]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul, integral_etaTransition_mul_eq_crwTransition d N ht p.1 p.2 x y]

/-- Second-moment duality for point-mass initial configurations `η_t(z, ·)` (`0 ≤ t`). -/
theorem integral_etaKernel_mul_eq_crwTransition (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (z x y : Fin d → ZMod N) :
    ∫ ω, etaKernel d N t z x ω * etaKernel d N t z y ω ∂avgEnvLaw d N =
      crwTransition d N t (z, z) (x, y) := by
  simp_rw [etaKernel_def]
  exact integral_etaTransition_mul_eq_crwTransition d N ht z z x y

/-! ### 3. Dirichlet Form via Coupled Random Walks and $N = 2$ Counterexample -/

/-- Canonical first unit coordinate vector `torusUnitVec d N` is adjacent to `0` for `1 ≤ d`
and `2 ≤ N`. -/
theorem torusUnitVec_adj_zero {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) :
    (discreteTorusGraph d N).Adj 0 (torusUnitVec d N) := by
  rw [adj_comm, discreteTorusGraph_adj_zero_iff_of_two_le hN, torusUnitVec_def]
  have hd0 : 0 < d := hd
  refine ⟨⟨0, hd0⟩, 1, Or.inl rfl, ?_⟩
  simp only [hd0, ↓reduceDIte]

/-- Canonical first unit coordinate vector `torusUnitVec d N` lies at graph distance `1` from
`0` for `1 ≤ d` and `2 ≤ N`. -/
theorem torusUnitVec_dist_zero {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) :
    (discreteTorusGraph d N).dist 0 (torusUnitVec d N) = 1 :=
  dist_eq_one_iff_adj.mpr (torusUnitVec_adj_zero hd hN)

private lemma two_le_of_discreteTorusGraph_adj {d N : ℕ} [NeZero N] {x y : Fin d → ZMod N}
    (hxy : (discreteTorusGraph d N).Adj x y) : 2 ≤ N := by
  by_contra hlt
  have hN1 : N = 1 := by have := NeZero.pos N; omega
  subst hN1
  exact hxy.ne (Subsingleton.elim x y)

/-- All nearest neighbors of `0` have the same `crwTransition`-difference probability
`∑ x, crwTransition d N t (0, 0) (x + e, x)`. -/
theorem sum_crwTransition_zero_sub_eq_neighbor (d N : ℕ) [NeZero N] (t : ℝ)
    {e e' : Fin d → ZMod N} (he : (discreteTorusGraph d N).Adj 0 e)
    (he' : (discreteTorusGraph d N).Adj 0 e') :
    ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + e, x) =
      ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + e', x) := by
  have hN2 : 2 ≤ N := two_le_of_discreteTorusGraph_adj he
  rcases (discreteTorusGraph_adj_zero_iff_of_two_le hN2 e).mp he.symm with ⟨i, s, hs, rfl⟩
  rcases (discreteTorusGraph_adj_zero_iff_of_two_le hN2 e').mp he'.symm with ⟨i', s', hs', rfl⟩
  have hneg : ∀ u : Fin d → ZMod N,
      ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + -u, x) =
        ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + u, x) := fun u ↦ by
    refine Fintype.sum_equiv (Equiv.neg (Fin d → ZMod N)) _ _ fun x ↦ ?_
    have h0 := crwTransition_neg d N t (0, 0) (x + -u, x)
    have h1 : (-x + u, -x) = (-(x + -u), -x) := Prod.ext (by ring) rfl
    simpa [Equiv.neg_apply, neg_zero, h1] using h0.symm
  have hperm : ∀ j k : Fin d,
      ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + Pi.single j 1, x) =
        ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + Pi.single k 1, x) := fun j k ↦ by
    let σ := Equiv.swap j k
    let eσ : (Fin d → ZMod N) ≃ (Fin d → ZMod N) :=
      { toFun := fun x ↦ x ∘ σ
        invFun := fun x ↦ x ∘ σ.symm
        left_inv := fun x ↦ by ext m; simp
        right_inv := fun x ↦ by ext m; simp }
    refine (Fintype.sum_equiv eσ _ _ fun x ↦ ?_).symm
    have hcomp : (x ∘ σ) + Pi.single j (1 : ZMod N) = (x + Pi.single k 1) ∘ σ := by
      ext m; simp only [Pi.add_apply, Function.comp_apply, Pi.single_apply]
      have hiff : σ m = k ↔ m = j := by
        have h := Equiv.swap_apply_eq_iff (x := j) (y := k) (z := m) (w := k)
        simpa [σ, Equiv.swap_apply_right] using h
      simp [hiff]
    have hp := crwTransition_perm d N σ t (0, 0) (x + Pi.single k 1, x)
    have h0 : ((0 : Fin d → ZMod N) ∘ σ, (0 : Fin d → ZMod N) ∘ σ) = (0, 0) :=
      Prod.ext (by ext; simp) (by ext; simp)
    rw [h0] at hp
    change crwTransition d N t (0, 0) (x + Pi.single k 1, x) =
      crwTransition d N t (0, 0) (x ∘ σ + Pi.single j 1, x ∘ σ)
    rw [hcomp]
    exact hp.symm
  have h1 : ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + Pi.single i s, x) =
      ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + Pi.single i 1, x) := by
    rcases hs with rfl | rfl
    · rfl
    · simpa [Pi.single_neg] using hneg (Pi.single i 1)
  have h2 : ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + Pi.single i' s', x) =
      ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + Pi.single i' 1, x) := by
    rcases hs' with rfl | rfl
    · rfl
    · simpa [Pi.single_neg] using hneg (Pi.single i' 1)
  rw [h1, h2, hperm i i']

private lemma discreteTorusGraph_degree_eq_zero (d N : ℕ) [NeZero N] (x : Fin d → ZMod N) :
    (discreteTorusGraph d N).degree x = (discreteTorusGraph d N).degree 0 := by
  simp only [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y - x) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
  · intro y hy; rw [mem_neighborFinset] at hy ⊢
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      (discreteTorusGraph_adj_add_right d N x y (-x)).mpr hy
  · intro z hz; refine ⟨z + x, ?_, add_sub_cancel_right z x⟩
    rw [mem_neighborFinset] at hz ⊢
    simpa only [zero_add] using (discreteTorusGraph_adj_add_right d N 0 z x).mpr hz

/-- Exact degree-general identity expressing the expected Dirichlet form of `etaKernel` via
`crwTransition`, valid for all `d N : ℕ` with `[NeZero N]`, `0 ≤ t`, and `Adj 0 e`. -/
theorem mul_crw_diff_eq_integral_dirichletForm (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    {e : Fin d → ZMod N} (he : (discreteTorusGraph d N).Adj 0 e) :
    ((discreteTorusGraph d N).degree 0 : ℝ) / 2 * (N : ℝ) ^ d *
        ((∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x, x)) -
          (∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + e, x))) =
      ∫ ω, torusDirichletForm d N
        (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N := by
  have hsq_sum : ∀ f : (Fin d → ZMod N) → ℝ,
      ∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, (f x - f y) ^ 2 =
        2 * ∑ x : Fin d → ZMod N,
          ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, (f x ^ 2 - f x * f y) := fun f ↦ by
    have hswap : ∑ x : Fin d → ZMod N,
          ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, f y ^ 2 =
        ∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, f x ^ 2 :=
      sum_neighborFinset_swap fun _ y ↦ f y ^ 2
    have hlin : ∑ x : Fin d → ZMod N,
          ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, (f x - f y) ^ 2 =
        (∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, f x ^ 2) +
          (∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, f y ^ 2) -
          2 * ∑ x : Fin d → ZMod N,
            ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, f x * f y := by
      have hexp : ∀ x y, (f x - f y) ^ 2 = f x ^ 2 + f y ^ 2 - 2 * (f x * f y) :=
        fun _ _ ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsub : ∑ x : Fin d → ZMod N,
          ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, (f x ^ 2 - f x * f y) =
        (∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, f x ^ 2) -
          ∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, f x * f y := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hlin, hswap, hsub]; ring
  have hdir_rw : ∀ ω, torusDirichletForm d N
      (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) =
      ((N : ℝ) ^ d / 2) * ∑ x : Fin d → ZMod N,
        ∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
          (etaKernel d N t 0 x ω * etaKernel d N t 0 x ω -
            etaKernel d N t 0 x ω * etaKernel d N t 0 y ω) := fun ω ↦ by
    rw [torusDirichletForm_def]
    have hterm : ∀ x y : Fin d → ZMod N,
        (etaKernel d N t 0 x ω / torusUniform d N x -
          etaKernel d N t 0 y ω / torusUniform d N y) ^ 2 =
        ((N : ℝ) ^ d) ^ 2 * (etaKernel d N t 0 x ω - etaKernel d N t 0 y ω) ^ 2 := fun x y ↦ by
      simp only [torusUniform_apply, div_inv_eq_mul, ← sub_mul, mul_pow]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hsq_sum]
    have hNd : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
    have hsum_eq : ∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
          (etaKernel d N t 0 x ω ^ 2 - etaKernel d N t 0 x ω * etaKernel d N t 0 y ω) =
        ∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
          (etaKernel d N t 0 x ω * etaKernel d N t 0 x ω -
            etaKernel d N t 0 x ω * etaKernel d N t 0 y ω) := by
      simp_rw [sq]
    rw [hsum_eq]
    field_simp [hNd]
    ring
  have hint : ∀ x y : Fin d → ZMod N, Integrable (fun ω ↦
      etaKernel d N t 0 x ω * etaKernel d N t 0 x ω -
        etaKernel d N t 0 x ω * etaKernel d N t 0 y ω) (avgEnvLaw d N) := fun x y ↦ by
    simp_rw [etaKernel_def]
    exact integrable_comp_etaTransition d N
      (F := fun M ↦ M 0 x * M 0 x - M 0 x * M 0 y) (by fun_prop) 0 t
  have hint_row : ∀ x : Fin d → ZMod N, Integrable (fun ω ↦
      ∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
        (etaKernel d N t 0 x ω * etaKernel d N t 0 x ω -
          etaKernel d N t 0 x ω * etaKernel d N t 0 y ω)) (avgEnvLaw d N) := fun x ↦
    integrable_finset_sum_fun _ fun y _ ↦ hint x y
  have hsum_int :
      (∑ x : Fin d → ZMod N, ∫ ω, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
        (etaKernel d N t 0 x ω * etaKernel d N t 0 x ω -
          etaKernel d N t 0 x ω * etaKernel d N t 0 y ω) ∂avgEnvLaw d N) =
      ∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
        (crwTransition d N t (0, 0) (x, x) - crwTransition d N t (0, 0) (x, y)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_finset_sum_fun _ fun y _ ↦ hint x y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hint1 : Integrable (fun ω ↦ etaKernel d N t 0 x ω * etaKernel d N t 0 x ω)
        (avgEnvLaw d N) := by
      simp_rw [etaKernel_def]
      exact integrable_comp_etaTransition d N (F := fun M ↦ M 0 x * M 0 x) (by fun_prop) 0 t
    have hint2 : Integrable (fun ω ↦ etaKernel d N t 0 x ω * etaKernel d N t 0 y ω)
        (avgEnvLaw d N) := by
      simp_rw [etaKernel_def]
      exact integrable_comp_etaTransition d N (F := fun M ↦ M 0 x * M 0 y) (by fun_prop) 0 t
    rw [integral_sub hint1 hint2, integral_etaKernel_mul_eq_crwTransition d N ht 0 x x,
      integral_etaKernel_mul_eq_crwTransition d N ht 0 x y]
  have hsum1 : ∑ x : Fin d → ZMod N, ∑ _y ∈ (discreteTorusGraph d N).neighborFinset x,
      crwTransition d N t (0, 0) (x, x) =
      ((discreteTorusGraph d N).degree 0 : ℝ) *
        ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x, x) := by
    have hrow : ∀ x : Fin d → ZMod N,
        (∑ _y ∈ (discreteTorusGraph d N).neighborFinset x, crwTransition d N t (0, 0) (x, x)) =
          ((discreteTorusGraph d N).degree 0 : ℝ) * crwTransition d N t (0, 0) (x, x) :=
      fun x ↦ by
        rw [Finset.sum_const, (discreteTorusGraph d N).card_neighborFinset_eq_degree,
          discreteTorusGraph_degree_eq_zero d N x, nsmul_eq_mul]
    simp_rw [hrow, ← Finset.mul_sum]
  have hsum2 : ∑ x : Fin d → ZMod N, ∑ y ∈ (discreteTorusGraph d N).neighborFinset x,
      crwTransition d N t (0, 0) (x, y) =
      ((discreteTorusGraph d N).degree 0 : ℝ) *
        ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + e, x) := by
    have hreidx : ∀ x : Fin d → ZMod N,
        ∑ y ∈ (discreteTorusGraph d N).neighborFinset x, crwTransition d N t (0, 0) (x, y) =
          ∑ e' ∈ (discreteTorusGraph d N).neighborFinset 0,
            crwTransition d N t (0, 0) (x, x + e') := fun x ↦ by
      refine Finset.sum_bij (fun y _ ↦ y - x) ?_ (fun _ _ _ _ h ↦ sub_left_injective h)
        (fun e' he' ↦ ⟨x + e', ?_, add_sub_cancel_left x e'⟩) (fun y _ ↦ ?_)
      · intro y hy; rw [mem_neighborFinset] at hy ⊢
        simpa only [sub_eq_add_neg, add_neg_cancel] using
          (discreteTorusGraph_adj_add_right d N x y (-x)).mpr hy
      · rw [mem_neighborFinset] at he' ⊢
        simpa only [zero_add, add_comm e' x] using
          (discreteTorusGraph_adj_add_right d N 0 e' x).mpr he'
      · rw [add_sub_cancel]
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    have hinner : ∀ e' ∈ (discreteTorusGraph d N).neighborFinset 0,
        ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x, x + e') =
          ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + e, x) := fun e' he' ↦ by
      have hswap : ∀ x : Fin d → ZMod N,
          crwTransition d N t (0, 0) (x, x + e') = crwTransition d N t (0, 0) (x + e', x) :=
        fun x ↦ by simpa using (crwTransition_swap d N t (0, 0) (x, x + e')).symm
      simp_rw [hswap]
      exact sum_crwTransition_zero_sub_eq_neighbor d N t
        ((mem_neighborFinset (discreteTorusGraph d N) 0 e').mp he') he
    rw [Finset.sum_congr rfl hinner, Finset.sum_const,
      (discreteTorusGraph d N).card_neighborFinset_eq_degree, nsmul_eq_mul]
  simp_rw [hdir_rw, integral_const_mul]
  rw [integral_finset_sum_fun Finset.univ fun x _ ↦ hint_row x, hsum_int]
  simp_rw [Finset.sum_sub_distrib]
  rw [hsum1, hsum2]
  ring

/-- Expected Dirichlet form of the averaging process expressed via `crwTransition` for `1 ≤ d`,
`3 ≤ N`, `0 ≤ t`, and `Adj 0 e`. -/
theorem dirichletForm_avg_div_eq_crw_diff (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) {e : Fin d → ZMod N} (he : (discreteTorusGraph d N).Adj 0 e) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        ∫ ω, torusDirichletForm d N
          (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N =
      (∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x, x)) -
        (∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + e, x)) := by
  rw [← mul_crw_diff_eq_integral_dirichletForm d N ht he,
    discreteTorusGraph_degree_of_three_le hN 0]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  push_cast
  field_simp [hd_pos.ne', hNd_pos.ne']

/-- Graph-distance variant (`dist 0 e = 1`) of the expected Dirichlet form representation via
`crwTransition` for `1 ≤ d`, `3 ≤ N`, and `0 ≤ t`. -/
theorem dirichletForm_avg_div_eq_crw_diff_of_dist (d N : ℕ) [NeZero N] (hd : 1 ≤ d)
    (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) {e : Fin d → ZMod N}
    (he : (discreteTorusGraph d N).dist 0 e = 1) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        ∫ ω, torusDirichletForm d N
          (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N =
      (∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x, x)) -
        (∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + e, x)) :=
  dirichletForm_avg_div_eq_crw_diff d N hd hN ht (dist_eq_one_iff_adj.mp he)

/-- Counterexample at `N = 2` showing why `3 ≤ N` is needed in
`dirichletForm_avg_div_eq_crw_diff`: for `d = 1`, `N = 2`, `t = 0`, and `e = Pi.single 0 1`,
`(discreteTorusGraph 1 2).Adj 0 e` holds, yet the left-hand side equals `1 / 2` while the
right-hand side equals `1`. -/
theorem counterexample_dir_form_crw_two :
    let e : Fin 1 → ZMod 2 := Pi.single 0 1
    (discreteTorusGraph 1 2).Adj 0 e ∧
    (discreteTorusGraph 1 2).dist 0 e = 1 ∧
    (1 / ((1 : ℝ) * (2 : ℝ) ^ 1)) *
        ∫ ω, torusDirichletForm 1 2
          (fun x ↦ etaKernel 1 2 0 0 x ω / torusUniform 1 2 x) ∂avgEnvLaw 1 2 ≠
      (∑ x : Fin 1 → ZMod 2, crwTransition 1 2 0 (0, 0) (x, x)) -
        (∑ x : Fin 1 → ZMod 2, crwTransition 1 2 0 (0, 0) (x + e, x)) := by
  let e : Fin 1 → ZMod 2 := Pi.single 0 1
  have hadj : (discreteTorusGraph 1 2).Adj 0 e := by
    simpa [e, torusUnitVec_def] using torusUnitVec_adj_zero (d := 1) (N := 2) le_rfl (by norm_num)
  have hdist : (discreteTorusGraph 1 2).dist 0 e = 1 := dist_eq_one_iff_adj.mpr hadj
  have hrhs1 : ∑ x : Fin 1 → ZMod 2, crwTransition 1 2 0 (0, 0) (x, x) = 1 := by
    simp only [crwTransition_zero, Prod.mk.injEq, and_self]
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hx h.symm))
      (fun hx ↦ False.elim (hx (Finset.mem_univ 0)))]
    simp
  have hrhs2 : ∑ x : Fin 1 → ZMod 2, crwTransition 1 2 0 (0, 0) (x + e, x) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [crwTransition_zero]
    refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
    have hx : x = 0 := (Prod.ext_iff.mp h).2.symm
    have hxe : x + e = 0 := (Prod.ext_iff.mp h).1.symm
    rw [hx, zero_add] at hxe
    exact hadj.ne hxe.symm
  have hlhs : (1 / ((1 : ℝ) * (2 : ℝ) ^ 1)) *
      ∫ ω, torusDirichletForm 1 2
        (fun x ↦ etaKernel 1 2 0 0 x ω / torusUniform 1 2 x) ∂avgEnvLaw 1 2 = 1 / 2 := by
    rw [← mul_crw_diff_eq_integral_dirichletForm 1 2 le_rfl hadj,
      discreteTorusGraph_degree_two 1 0, hrhs1, hrhs2]
    norm_num
  refine ⟨hadj, hdist, ?_⟩
  rw [hlhs, hrhs1, hrhs2]
  norm_num

/-! ### 4. Difference Process Generator, Intertwining, and Kernel Comparison -/

/-- `jumpGenerator (diffRate d N)` coincides with `diffGenerator d N` for all `d N : ℕ` with
`[NeZero N]`. -/
theorem jumpGenerator_diffRate_eq_diffGenerator (d N : ℕ) [NeZero N]
    (ψ : (Fin d → ZMod N) → ℝ) :
    jumpGenerator (diffRate d N) ψ = diffGenerator d N ψ := by
  ext z
  rw [jumpGenerator_apply, diffGenerator_def, diffFreeGenerator_apply, diffDefectOp_def]
  by_cases hz0 : z = 0
  · subst hz0
    simp only [↓reduceIte, diffFreeGenerator_apply]
    have hhalf : 2 * jumpGenerator (torusSrwRate d N) ψ 0 +
        -(1 / 2 : ℝ) * (2 * jumpGenerator (torusSrwRate d N) ψ 0) =
        jumpGenerator (torusSrwRate d N) ψ 0 := by ring
    rw [hhalf, jumpGenerator_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w = 0
    · subst hw; simp
    · have h0w : (0 : Fin d → ZMod N) ≠ w := Ne.symm hw
      rw [diffRate_def]
      simp only [h0w, ↓reduceIte]
  · simp only [hz0, ↓reduceIte]
    by_cases hadj : (discreteTorusGraph d N).Adj 0 z
    · simp only [hadj, ↓reduceIte]
      have hterm : ∀ w : Fin d → ZMod N, diffRate d N z w * (ψ w - ψ z) =
          2 * torusSrwRate d N z w * (ψ w - ψ z) +
            (if w = 0 then -(1 / 2 : ℝ) * (ψ 0 - ψ z) else 0) +
            (if w = -z then (1 / 4 : ℝ) * (ψ (-z) - ψ z) else 0) := fun w ↦ by
        by_cases hwz : w = z
        · subst hwz
          simp only [diffRate_self, sub_self, mul_zero, zero_add]
          by_cases hw0 : w = 0
          · exact False.elim (hz0 hw0)
          · by_cases hwn : w = -w
            · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw0 h),
                ite_eq_left_iff.mpr fun h ↦ False.elim (h hwn), ← hwn, sub_self]
              ring
            · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw0 h),
                ite_eq_right_iff.mpr fun h ↦ False.elim (hwn h)]
              ring
        · by_cases hw0 : w = 0
          · subst hw0
            have h0nz : (0 : Fin d → ZMod N) ≠ -z := fun h ↦ hz0 (neg_eq_zero.mp h.symm)
            rw [diffRate_def]
            simp only [Ne.symm hwz, ↓reduceIte, hadj, h0nz, torusSrwRate_apply, hadj.symm]
            ring
          · rw [diffRate_def]
            simp only [Ne.symm hwz, ↓reduceIte, hz0, hadj, hw0]
            by_cases hwnz : w = -z
            · simp only [hwnz, ↓reduceIte]; ring
            · simp only [hwnz, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte, jumpGenerator_apply, Finset.mul_sum]
      have hsum_eq : ∑ x : Fin d → ZMod N, 2 * torusSrwRate d N z x * (ψ x - ψ z) =
          ∑ x : Fin d → ZMod N, 2 * (torusSrwRate d N z x * (ψ x - ψ z)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq]; ring
    · simp only [hadj, ↓reduceIte, add_zero, jumpGenerator_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hwz : w = z
      · subst hwz; simp
      · rw [diffRate_def]; simp only [Ne.symm hwz, ↓reduceIte, hz0, hadj]; ring

/-- Identification of `diffFreeKernel d N t` with the double-rate torus SRW heat kernel
`heatKernelMatrix (torusSrwRate d N) (2 * t)`. -/
theorem diffFreeKernel_eq_heatKernelMatrix_two_mul (d N : ℕ) [NeZero N] (t : ℝ) :
    diffFreeKernel d N t = heatKernelMatrix (torusSrwRate d N) (2 * t) := by
  ext x y
  rw [diffFreeKernel_def, heatKernelMatrix_apply_eq_jumpSemigroup,
    heatKernelMatrix_apply_eq_jumpSemigroup, diffFreeRate_def]
  change jumpSemigroup ((2 : ℝ) • torusSrwRate d N) t (fun k ↦ if k = y then 1 else 0) x = _
  rw [jumpSemigroup_def, jumpSemigroup_def, jumpGeneratorCLM_smul, smul_smul, mul_comm]

/-- Symmetry of `diffFreeKernel d N t`. -/
theorem diffFreeKernel_symm (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) :
    diffFreeKernel d N t x y = diffFreeKernel d N t y x := by
  rw [diffFreeKernel_eq_heatKernelMatrix_two_mul, heatKernelMatrix_torusSrwRate_symm]

/-- Pointwise nonnegativity of `diffFreeKernel d N t` for `0 ≤ t`. -/
theorem diffFreeKernel_nonneg (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (x y : Fin d → ZMod N) : 0 ≤ diffFreeKernel d N t x y := by
  rw [diffFreeKernel_eq_heatKernelMatrix_two_mul]
  exact heatKernelMatrix_nonneg (hasNonnegOffDiag_torusSrwRate d N) (by linarith) x y

/-- Every row of `diffFreeKernel d N t` sums to `1`. -/
theorem sum_diffFreeKernel_row (d N : ℕ) [NeZero N] (t : ℝ) (x : Fin d → ZMod N) :
    ∑ y : Fin d → ZMod N, diffFreeKernel d N t x y = 1 := by
  rw [diffFreeKernel_eq_heatKernelMatrix_two_mul]
  exact sum_heatKernelMatrix_row (torusSrwRate d N) (2 * t) x

/-- Every column of `diffFreeKernel d N t` sums to `1`. -/
theorem sum_diffFreeKernel_col (d N : ℕ) [NeZero N] (t : ℝ) (y : Fin d → ZMod N) :
    ∑ x : Fin d → ZMod N, diffFreeKernel d N t x y = 1 := by
  simp_rw [diffFreeKernel_symm d N t _ y]
  exact sum_diffFreeKernel_row d N t y

/-- Entrywise upper bound `diffFreeKernel d N t x y ≤ 1` for `0 ≤ t`. -/
theorem diffFreeKernel_le_one (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (x y : Fin d → ZMod N) :
    diffFreeKernel d N t x y ≤ 1 := by
  rw [← sum_diffFreeKernel_row d N t x]
  exact Finset.single_le_sum (fun z _ ↦ diffFreeKernel_nonneg d N ht x z) (Finset.mem_univ y)

/-- Evaluation of `diffFreeKernel` at `t = 0`. -/
@[simp] theorem diffFreeKernel_zero (d N : ℕ) [NeZero N] (x y : Fin d → ZMod N) :
    diffFreeKernel d N 0 x y = if x = y then 1 else 0 := by
  rw [diffFreeKernel_def, heatKernelMatrix_zero, Matrix.one_apply]

/-- Right translation invariance of `diffFreeKernel`. -/
theorem diffFreeKernel_add_right (d N : ℕ) [NeZero N] (t : ℝ) (x y z : Fin d → ZMod N) :
    diffFreeKernel d N t (x + z) (y + z) = diffFreeKernel d N t x y := by
  rw [diffFreeKernel_eq_heatKernelMatrix_two_mul, heatKernelMatrix_torusSrwRate_add_right]

/-- Negation invariance of `diffFreeKernel`. -/
theorem diffFreeKernel_neg (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) :
    diffFreeKernel d N t (-x) (-y) = diffFreeKernel d N t x y := by
  rw [diffFreeKernel_eq_heatKernelMatrix_two_mul, heatKernelMatrix_torusSrwRate_neg]

private lemma diffRate_map_iso_zero {d N : ℕ}
    (φ : discreteTorusGraph d N ≃g discreteTorusGraph d N) (hφ0 : φ 0 = 0)
    (hφneg : ∀ z, φ (-z) = -φ z) (z w : Fin d → ZMod N) :
    diffRate d N (φ z) (φ w) = diffRate d N z w := by
  have heq0 : ∀ u, φ u = 0 ↔ u = 0 := fun u ↦ by
    calc φ u = 0 ↔ φ u = φ 0 := by rw [hφ0]
      _ ↔ u = 0 := φ.injective.eq_iff
  have heqneg : φ w = -(φ z) ↔ w = -z := by rw [← hφneg z, φ.injective.eq_iff]
  have hadj0 : (discreteTorusGraph d N).Adj 0 (φ z) ↔ (discreteTorusGraph d N).Adj 0 z := by
    calc (discreteTorusGraph d N).Adj 0 (φ z)
        ↔ (discreteTorusGraph d N).Adj (φ 0) (φ z) := by rw [hφ0]
      _ ↔ (discreteTorusGraph d N).Adj 0 z := φ.map_rel_iff
  have hsrw : ∀ a b, torusSrwRate d N (φ a) (φ b) = torusSrwRate d N a b := fun a b ↦ by
    simp only [torusSrwRate_apply, φ.map_rel_iff]
  have hsrw0 : ∀ w, torusSrwRate d N 0 (φ w) = torusSrwRate d N 0 w := fun w ↦ by
    simpa only [hφ0] using hsrw 0 w
  simp only [diffRate_def, φ.injective.eq_iff, heq0 z, hadj0, heq0 w, heqneg]
  split_ifs <;> simp only [hsrw, hsrw0]

/-- Symmetry of `diffKernel d N t`. -/
theorem diffKernel_symm (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) :
    diffKernel d N t x y = diffKernel d N t y x := by
  rw [diffKernel_def]
  simpa [Matrix.transpose_apply] using
    congrFun (congrFun (heatKernelMatrix_isSymm (diffRate_symm d N) t).eq y) x

/-- Pointwise nonnegativity of `diffKernel d N t` for `0 ≤ t`. -/
theorem diffKernel_nonneg (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (x y : Fin d → ZMod N) :
    0 ≤ diffKernel d N t x y := by
  rw [diffKernel_def]
  exact heatKernelMatrix_nonneg (hasNonnegOffDiag_diffRate d N) ht x y

/-- Every row of `diffKernel d N t` sums to `1`. -/
theorem sum_diffKernel_row (d N : ℕ) [NeZero N] (t : ℝ) (x : Fin d → ZMod N) :
    ∑ y : Fin d → ZMod N, diffKernel d N t x y = 1 := by
  rw [diffKernel_def]
  exact sum_heatKernelMatrix_row (diffRate d N) t x

/-- Every column of `diffKernel d N t` sums to `1`. -/
theorem sum_diffKernel_col (d N : ℕ) [NeZero N] (t : ℝ) (y : Fin d → ZMod N) :
    ∑ x : Fin d → ZMod N, diffKernel d N t x y = 1 := by
  simp_rw [diffKernel_symm d N t _ y]
  exact sum_diffKernel_row d N t y

/-- Entrywise upper bound `diffKernel d N t x y ≤ 1` for `0 ≤ t`. -/
theorem diffKernel_le_one (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (x y : Fin d → ZMod N) :
    diffKernel d N t x y ≤ 1 := by
  rw [← sum_diffKernel_row d N t x]
  exact Finset.single_le_sum (fun z _ ↦ diffKernel_nonneg d N ht x z) (Finset.mem_univ y)

/-- Evaluation of `diffKernel` at `t = 0`. -/
@[simp] theorem diffKernel_zero (d N : ℕ) [NeZero N] (x y : Fin d → ZMod N) :
    diffKernel d N 0 x y = if x = y then 1 else 0 := by
  rw [diffKernel_def, heatKernelMatrix_zero, Matrix.one_apply]

/-- Negation invariance of `diffKernel`. -/
theorem diffKernel_neg (d N : ℕ) [NeZero N] (t : ℝ) (x y : Fin d → ZMod N) :
    diffKernel d N t (-x) (-y) = diffKernel d N t x y := by
  rw [diffKernel_def]
  exact heatKernelMatrix_equiv (diffRate d N) (Equiv.neg _)
    (fun z w ↦ diffRate_map_iso_zero (discreteTorusNegIso d N) (by simp) (fun _ ↦ by simp) z w)
    t x y

/-- Coordinate-permutation invariance of `diffKernel`. -/
theorem diffKernel_perm (d N : ℕ) [NeZero N] (σ : Fin d ≃ Fin d) (t : ℝ) (x y : Fin d → ZMod N) :
    diffKernel d N t (x ∘ σ) (y ∘ σ) = diffKernel d N t x y := by
  rw [diffKernel_def]
  exact heatKernelMatrix_equiv (diffRate d N) (discreteTorusPermIso d N σ).toEquiv
    (fun z w ↦ diffRate_map_iso_zero (discreteTorusPermIso d N σ) (by ext; simp)
      (fun _ ↦ by ext; simp) z w) t x y

/-- All nearest neighbors of `0` have equal `diffKernel d N t e 0`. -/
theorem diffKernel_neighbor_eq (d N : ℕ) [NeZero N] (t : ℝ) {e e' : Fin d → ZMod N}
    (he : (discreteTorusGraph d N).Adj 0 e) (he' : (discreteTorusGraph d N).Adj 0 e') :
    diffKernel d N t e 0 = diffKernel d N t e' 0 := by
  have hN2 : 2 ≤ N := two_le_of_discreteTorusGraph_adj he
  rcases (discreteTorusGraph_adj_zero_iff_of_two_le hN2 e).mp he.symm with ⟨i, s, hs, rfl⟩
  rcases (discreteTorusGraph_adj_zero_iff_of_two_le hN2 e').mp he'.symm with ⟨i', s', hs', rfl⟩
  have h1 : diffKernel d N t (Pi.single i s) 0 = diffKernel d N t (Pi.single i 1) 0 := by
    rcases hs with rfl | rfl
    · rfl
    · simpa [Pi.single_neg] using diffKernel_neg d N t (Pi.single i 1) 0
  have h2 : diffKernel d N t (Pi.single i' s') 0 = diffKernel d N t (Pi.single i' 1) 0 := by
    rcases hs' with rfl | rfl
    · rfl
    · simpa [Pi.single_neg] using diffKernel_neg d N t (Pi.single i' 1) 0
  have hcomp : Pi.single i' (1 : ZMod N) ∘ Equiv.swap i i' = Pi.single i 1 := by
    ext m; simp only [Function.comp_apply, Pi.single_apply]
    have hiff : (Equiv.swap i i') m = i' ↔ m = i := by
      have h := Equiv.swap_apply_eq_iff (x := i) (y := i') (z := m) (w := i')
      simpa [Equiv.swap_apply_right] using h
    simp [hiff]
  rw [h1, h2, ← hcomp]
  simpa using diffKernel_perm d N (Equiv.swap i i') t (Pi.single i' 1) 0

private lemma edge_pair_diff_eval (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ)
    (u v x y : Fin d → ZMod N) :
    (∑ q : (Fin d → ZMod N) × (Fin d → ZMod N),
        sym2EdgeAvgMatrix s(u, v) x q.1 * sym2EdgeAvgMatrix s(u, v) y q.2 * ψ (q.1 - q.2)) -
      ψ (x - y) =
      edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y) x - ψ (x - y) := by
  congr 1
  rw [sym2EdgeAvgMatrix_mk, Fintype.sum_prod_type]
  have hinner : ∀ q₁ : Fin d → ZMod N,
      (∑ q₂ : Fin d → ZMod N, edgeAvgMatrix u v x q₁ * edgeAvgMatrix u v y q₂ * ψ (q₁ - q₂)) =
        edgeAvgMatrix u v x q₁ * edgeAvgUpdate u v (fun b ↦ ψ (q₁ - b)) y := fun q₁ ↦ by
    have hmv := congrFun (edgeAvgMatrix_mulVec u v (fun b ↦ ψ (q₁ - b))) y
    simp only [Matrix.mulVec, dotProduct] at hmv
    simp_rw [mul_assoc, ← Finset.mul_sum, hmv]
  simp_rw [hinner]
  have hmv := congrFun (edgeAvgMatrix_mulVec u v
    (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y)) x
  simpa [Matrix.mulVec, dotProduct] using hmv

private lemma edge_pair_diff_eq {d N : ℕ} (ψ : (Fin d → ZMod N) → ℝ) {x y u v : Fin d → ZMod N}
    (hxy : x = y) (huv : u ≠ v) :
    edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y) x - ψ (x - y) =
      (if u = x then (1 / 4 : ℝ) * (ψ (u - v) - ψ 0) + (1 / 4 : ℝ) * (ψ (v - u) - ψ 0) else 0) +
      (if v = x then
        (1 / 4 : ℝ) * (ψ (v - u) - ψ 0) + (1 / 4 : ℝ) * (ψ (u - v) - ψ 0) else 0) := by
  subst hxy
  by_cases hux : u = x
  · subst hux
    have h1 : edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) u) u =
        (edgeAvgUpdate u v (fun b ↦ ψ (u - b)) u +
          edgeAvgUpdate u v (fun b ↦ ψ (v - b)) u) / 2 := by
      simp [edgeAvgUpdate_apply]
    have h2 : edgeAvgUpdate u v (fun b ↦ ψ (u - b)) u = (ψ 0 + ψ (u - v)) / 2 := by
      simp [edgeAvgUpdate_apply]
    have h3 : edgeAvgUpdate u v (fun b ↦ ψ (v - b)) u = (ψ (v - u) + ψ 0) / 2 := by
      simp [edgeAvgUpdate_apply]
    rw [h1, h2, h3, sub_self]
    simp only [↓reduceIte, huv.symm]; ring
  · by_cases hvx : v = x
    · subst hvx
      have h1 : edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) v) v =
          (edgeAvgUpdate u v (fun b ↦ ψ (u - b)) v +
            edgeAvgUpdate u v (fun b ↦ ψ (v - b)) v) / 2 := by
        simp [edgeAvgUpdate_apply]
      have h2 : edgeAvgUpdate u v (fun b ↦ ψ (u - b)) v = (ψ 0 + ψ (u - v)) / 2 := by
        simp [edgeAvgUpdate_apply]
      have h3 : edgeAvgUpdate u v (fun b ↦ ψ (v - b)) v = (ψ (v - u) + ψ 0) / 2 := by
        simp [edgeAvgUpdate_apply]
      rw [h1, h2, h3, sub_self]
      simp only [hux, ↓reduceIte]; ring
    · have hne1 : ¬(x = u ∨ x = v) := by tauto
      rw [edgeAvgUpdate_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne1 h)),
        edgeAvgUpdate_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne1 h))]
      simp [hux, hvx]

private lemma edge_pair_diff_ne {d N : ℕ} (ψ : (Fin d → ZMod N) → ℝ) {x y u v : Fin d → ZMod N}
    (hxy : x ≠ y) (huv : u ≠ v) :
    edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y) x - ψ (x - y) =
      (if u = x then (1 / 2 : ℝ) * (ψ (v - y) - ψ (x - y)) else 0) +
      (if v = x then (1 / 2 : ℝ) * (ψ (u - y) - ψ (x - y)) else 0) +
      (if u = y then (1 / 2 : ℝ) * (ψ (x - v) - ψ (x - y)) else 0) +
      (if v = y then (1 / 2 : ℝ) * (ψ (x - u) - ψ (x - y)) else 0) +
      ((if u = x ∧ v = y then -(1 / 2 : ℝ) * (ψ 0 - ψ (x - y)) +
          (1 / 4 : ℝ) * (ψ (-(x - y)) - ψ (x - y)) else 0) +
       (if v = x ∧ u = y then -(1 / 2 : ℝ) * (ψ 0 - ψ (x - y)) +
          (1 / 4 : ℝ) * (ψ (-(x - y)) - ψ (x - y)) else 0)) := by
  by_cases hux : u = x
  · subst hux
    have h1 : edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y) u =
        (edgeAvgUpdate u v (fun b ↦ ψ (u - b)) y +
          edgeAvgUpdate u v (fun b ↦ ψ (v - b)) y) / 2 := by
      simp [edgeAvgUpdate_apply]
    by_cases hvy : v = y
    · subst hvy
      have h2 : edgeAvgUpdate u v (fun b ↦ ψ (u - b)) v = (ψ 0 + ψ (u - v)) / 2 := by
        simp [edgeAvgUpdate_apply]
      have h3 : edgeAvgUpdate u v (fun b ↦ ψ (v - b)) v = (ψ (v - u) + ψ 0) / 2 := by
        simp [edgeAvgUpdate_apply]
      rw [h1, h2, h3, show v - u = -(u - v) by ring]
      simp only [↓reduceIte, huv.symm, hxy, and_self, sub_self]; ring
    · have hny : ¬(y = u ∨ y = v) := by tauto
      have h2 : edgeAvgUpdate u v (fun b ↦ ψ (u - b)) y = ψ (u - y) := by
        simp [edgeAvgUpdate_apply, hny]
      have h3 : edgeAvgUpdate u v (fun b ↦ ψ (v - b)) y = ψ (v - y) := by
        simp [edgeAvgUpdate_apply, hny]
      rw [h1, h2, h3]
      simp only [↓reduceIte, huv.symm, hxy, hvy, and_false]; ring
  · by_cases hvx : v = x
    · subst hvx
      have h1 : edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y) v =
          (edgeAvgUpdate u v (fun b ↦ ψ (u - b)) y +
            edgeAvgUpdate u v (fun b ↦ ψ (v - b)) y) / 2 := by
        simp [edgeAvgUpdate_apply]
      by_cases huy : u = y
      · subst huy
        have h2 : edgeAvgUpdate u v (fun b ↦ ψ (u - b)) u = (ψ 0 + ψ (u - v)) / 2 := by
          simp [edgeAvgUpdate_apply]
        have h3 : edgeAvgUpdate u v (fun b ↦ ψ (v - b)) u = (ψ (v - u) + ψ 0) / 2 := by
          simp [edgeAvgUpdate_apply]
        rw [h1, h2, h3, show u - v = -(v - u) by ring]
        simp only [hux, ↓reduceIte, hxy, and_self, sub_self]; ring
      · have hny : ¬(y = u ∨ y = v) := by tauto
        have h2 : edgeAvgUpdate u v (fun b ↦ ψ (u - b)) y = ψ (u - y) := by
          simp [edgeAvgUpdate_apply, hny]
        have h3 : edgeAvgUpdate u v (fun b ↦ ψ (v - b)) y = ψ (v - y) := by
          simp [edgeAvgUpdate_apply, hny]
        rw [h1, h2, h3]
        simp only [hux, ↓reduceIte, huy, hxy, and_false]; ring
    · have hnx : ¬(x = u ∨ x = v) := by tauto
      have h1 : edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y) x =
          edgeAvgUpdate u v (fun b ↦ ψ (x - b)) y := by
        simp [edgeAvgUpdate_apply, hnx]
      rw [h1]
      by_cases huy : u = y
      · subst huy
        have h2 : edgeAvgUpdate u v (fun b ↦ ψ (x - b)) u = (ψ (x - u) + ψ (x - v)) / 2 := by
          simp [edgeAvgUpdate_apply]
        rw [h2]
        simp only [hux, hvx, ↓reduceIte, huv.symm, false_and]; ring
      · by_cases hvy : v = y
        · subst hvy
          have h2 : edgeAvgUpdate u v (fun b ↦ ψ (x - b)) v = (ψ (x - u) + ψ (x - v)) / 2 := by
            simp [edgeAvgUpdate_apply]
          rw [h2]
          simp only [hux, hvx, huy, ↓reduceIte, false_and]; ring
        · have hny : ¬(y = u ∨ y = v) := by tauto
          have h2 : edgeAvgUpdate u v (fun b ↦ ψ (x - b)) y = ψ (x - y) := by
            simp [edgeAvgUpdate_apply, hny]
          rw [h2]
          simp only [hux, hvx, huy, hvy, ↓reduceIte, false_and]; ring

/-- Generator intertwining between `crwRate d N` and `diffGenerator d N` via `(x, y) ↦ x - y`. -/
theorem jumpGenerator_crwRate_sub (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ)
    (p : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    jumpGenerator (crwRate d N) (fun q ↦ ψ (q.1 - q.2)) p = diffGenerator d N ψ (p.1 - p.2) := by
  rcases p with ⟨x, y⟩
  let G := discreteTorusGraph d N
  let g : Sym2 (Fin d → ZMod N) → ℝ := fun e ↦
    (∑ q : (Fin d → ZMod N) × (Fin d → ZMod N),
      sym2EdgeAvgMatrix e x q.1 * sym2EdgeAvgMatrix e y q.2 * ψ (q.1 - q.2)) - ψ (x - y)
  have hdart : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u, g s(u, v) =
      ∑ d' : G.Dart, g d'.edge := by
    rw [← Finset.sum_sigma (s := Finset.univ) (t := fun u ↦ G.neighborFinset u)
      (f := fun q ↦ g s(q.1, q.2))]
    exact Finset.sum_bij
      (fun q hq ↦ ⟨(q.1, q.2), (mem_neighborFinset G q.1 q.2).mp (Finset.mem_sigma.mp hq).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun d' _ ↦ ⟨⟨d'.fst, d'.snd⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        (mem_neighborFinset G _ _).mpr d'.adj⟩, rfl⟩)
      (fun ⟨u, v⟩ _ ↦ by simp [Dart.edge])
  have hfiber : ∑ d' : G.Dart, g d'.edge = 2 * ∑ e ∈ G.edgeFinset, g e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d' _ ↦ mem_edgeFinset.mpr d'.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (fun d' hd' ↦ congrArg g (Finset.mem_filter.mp hd').2),
      Finset.sum_const, G.dart_edge_fiber_card e (mem_edgeFinset.mp he), nsmul_eq_mul,
      Nat.cast_two]
  rw [jumpGenerator_crwRate_eq_sum_edgeFinset]
  change ∑ e ∈ G.edgeFinset, g e = diffGenerator d N ψ (x - y)
  suffices hsum : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u, g s(u, v) =
      2 * diffGenerator d N ψ (x - y) by
    linarith [hdart, hfiber]
  simp_rw [g, edge_pair_diff_eval]
  by_cases hxy : x = y
  · have hcong : ∀ u : Fin d → ZMod N,
        ∑ v ∈ G.neighborFinset u,
          (edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y) x - ψ (x - y)) =
        ∑ v ∈ G.neighborFinset u,
          ((if u = x then (1 / 4 : ℝ) * (ψ (u - v) - ψ 0) + (1 / 4 : ℝ) * (ψ (v - u) - ψ 0)
              else 0) +
            (if v = x then (1 / 4 : ℝ) * (ψ (v - u) - ψ 0) + (1 / 4 : ℝ) * (ψ (u - v) - ψ 0)
              else 0)) := fun u ↦ Finset.sum_congr rfl fun v hv ↦
      edge_pair_diff_eq ψ hxy (G.ne_of_adj ((mem_neighborFinset G u v).mp hv))
    let F : (Fin d → ZMod N) → (Fin d → ZMod N) → ℝ := fun u v ↦
      if u = x then (1 / 4 : ℝ) * (ψ (u - v) - ψ 0) + (1 / 4 : ℝ) * (ψ (v - u) - ψ 0) else 0
    have hF : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u, F u v =
        jumpGenerator (torusSrwRate d N) ψ 0 := by
      rw [Finset.sum_eq_single x
        (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hu h))
        (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]
      simp only [↓reduceIte]
      have hsum_add := Finset.sum_add_distrib (s := G.neighborFinset x)
        (f := fun v ↦ (1 / 4 : ℝ) * (ψ (x - v) - ψ 0))
        (g := fun v ↦ (1 / 4 : ℝ) * (ψ (v - x) - ψ 0))
      rw [hsum_add, ← Finset.mul_sum, ← Finset.mul_sum,
        show G.neighborFinset x = (discreteTorusGraph d N).neighborFinset x from rfl,
        sum_neighborFinset_sub_left x x (fun w ↦ ψ w - ψ 0),
        sum_neighborFinset_sub_right x x (fun w ↦ ψ w - ψ 0), sub_self,
        jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
      ring
    rw [Finset.sum_congr rfl fun u _ ↦ hcong u]
    simp_rw [Finset.sum_add_distrib]
    change (∑ u, ∑ v ∈ G.neighborFinset u, F u v) +
        ∑ u, ∑ v ∈ G.neighborFinset u, F v u = 2 * diffGenerator d N ψ (x - y)
    rw [← sum_neighborFinset_swap F, hF, hxy, sub_self, diffGenerator_def, diffDefectOp_def,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), diffFreeGenerator_apply]
    ring
  · have hcong : ∀ u : Fin d → ZMod N,
        ∑ v ∈ G.neighborFinset u,
          (edgeAvgUpdate u v (fun a ↦ edgeAvgUpdate u v (fun b ↦ ψ (a - b)) y) x - ψ (x - y)) =
        ∑ v ∈ G.neighborFinset u,
          ((if u = x then (1 / 2 : ℝ) * (ψ (v - y) - ψ (x - y)) else 0) +
           (if v = x then (1 / 2 : ℝ) * (ψ (u - y) - ψ (x - y)) else 0) +
           (if u = y then (1 / 2 : ℝ) * (ψ (x - v) - ψ (x - y)) else 0) +
           (if v = y then (1 / 2 : ℝ) * (ψ (x - u) - ψ (x - y)) else 0) +
           ((if u = x ∧ v = y then -(1 / 2 : ℝ) * (ψ 0 - ψ (x - y)) +
                (1 / 4 : ℝ) * (ψ (-(x - y)) - ψ (x - y)) else 0) +
            (if v = x ∧ u = y then
              -(1 / 2 : ℝ) * (ψ 0 - ψ (x - y)) + (1 / 4 : ℝ) * (ψ (-(x - y)) - ψ (x - y))
              else 0))) := fun u ↦ Finset.sum_congr rfl fun v hv ↦
      edge_pair_diff_ne ψ hxy (G.ne_of_adj ((mem_neighborFinset G u v).mp hv))
    let A : (Fin d → ZMod N) → (Fin d → ZMod N) → ℝ := fun u v ↦
      if u = x then (1 / 2 : ℝ) * (ψ (v - y) - ψ (x - y)) else 0
    let B : (Fin d → ZMod N) → (Fin d → ZMod N) → ℝ := fun u v ↦
      if u = y then (1 / 2 : ℝ) * (ψ (x - v) - ψ (x - y)) else 0
    let c : ℝ := -(1 / 2 : ℝ) * (ψ 0 - ψ (x - y)) + (1 / 4 : ℝ) * (ψ (-(x - y)) - ψ (x - y))
    let C : (Fin d → ZMod N) → (Fin d → ZMod N) → ℝ := fun u v ↦
      if u = x ∧ v = y then c else 0
    have hA : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u, A u v =
        jumpGenerator (torusSrwRate d N) ψ (x - y) := by
      rw [Finset.sum_eq_single x
        (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hu h))
        (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]
      simp only [↓reduceIte, ← Finset.mul_sum]
      rw [show G.neighborFinset x = (discreteTorusGraph d N).neighborFinset x from rfl,
        sum_neighborFinset_sub_right x y (fun w ↦ ψ w - ψ (x - y)),
        jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
    have hB : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u, B u v =
        jumpGenerator (torusSrwRate d N) ψ (x - y) := by
      rw [Finset.sum_eq_single y
        (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hu h))
        (fun hy ↦ False.elim (hy (Finset.mem_univ y)))]
      simp only [↓reduceIte, ← Finset.mul_sum]
      rw [show G.neighborFinset y = (discreteTorusGraph d N).neighborFinset y from rfl,
        sum_neighborFinset_sub_left x y (fun w ↦ ψ w - ψ (x - y)),
        jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
    have hC : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u, C u v =
        diffDefectOp d N ψ (x - y) := by
      rw [Finset.sum_eq_single x
        (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (hu h.1))
        (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]
      have hz0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hadj_iff : G.Adj x y ↔ G.Adj 0 (x - y) := by
        calc G.Adj x y
            ↔ G.Adj (x + -y) (y + -y) := (discreteTorusGraph_adj_add_right d N x y (-y)).symm
          _ ↔ G.Adj (x - y) 0 := by simp [sub_eq_add_neg]
          _ ↔ G.Adj 0 (x - y) := SimpleGraph.adj_comm G (x - y) 0
      rw [diffDefectOp_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hz0 h)]
      by_cases hy_mem : y ∈ G.neighborFinset x
      · have hadj0 : G.Adj 0 (x - y) := hadj_iff.mp ((mem_neighborFinset G x y).mp hy_mem)
        rw [Finset.sum_eq_single y
          (fun v _ hvy ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hvy h.2))
          (fun h ↦ False.elim (h hy_mem))]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hadj0))]
        simp [c]
      · have hadj0 : ¬ G.Adj 0 (x - y) := fun h ↦
          hy_mem ((mem_neighborFinset G x y).mpr (hadj_iff.mpr h))
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadj0 h)]
        refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun h ↦ False.elim ?_
        exact hy_mem (h.2 ▸ hv)
    rw [Finset.sum_congr rfl fun u _ ↦ hcong u]
    simp_rw [Finset.sum_add_distrib]
    change (∑ u, ∑ v ∈ G.neighborFinset u, A u v) +
        (∑ u, ∑ v ∈ G.neighborFinset u, A v u) +
        (∑ u, ∑ v ∈ G.neighborFinset u, B u v) +
        (∑ u, ∑ v ∈ G.neighborFinset u, B v u) +
        ((∑ u, ∑ v ∈ G.neighborFinset u, C u v) +
         ∑ u, ∑ v ∈ G.neighborFinset u, C v u) = 2 * diffGenerator d N ψ (x - y)
    rw [← sum_neighborFinset_swap A, ← sum_neighborFinset_swap B, ← sum_neighborFinset_swap C,
      hA, hB, hC, diffGenerator_def, diffFreeGenerator_apply]
    ring

/-- Exact intertwining between `crwTransition` and `diffKernel` under `(x, y) ↦ x - y`. -/
theorem sum_crwTransition_sub_eq_diffKernel (d N : ℕ) [NeZero N] (t : ℝ)
    (p : (Fin d → ZMod N) × (Fin d → ZMod N)) (z : Fin d → ZMod N) :
    ∑ q ∈ Finset.univ.filter
        (fun q : (Fin d → ZMod N) × (Fin d → ZMod N) ↦ q.1 - q.2 = z),
        crwTransition d N t p q =
      diffKernel d N t (p.1 - p.2) z := by
  let ψ : (Fin d → ZMod N) → ℝ := fun w ↦ if w = z then 1 else 0
  let v : ℝ → ((Fin d → ZMod N) × (Fin d → ZMod N)) → ℝ :=
    fun s q ↦ jumpSemigroup (diffRate d N) s ψ (q.1 - q.2)
  have hv_deriv : ∀ s q, HasDerivAt (fun r ↦ v r q) (jumpGenerator (crwRate d N) (v s) q) s :=
    fun s q ↦ by
      have hd := hasDerivAt_jumpSemigroup (diffRate d N) ψ (q.1 - q.2) s
      rw [jumpGenerator_diffRate_eq_diffGenerator, ← jumpGenerator_crwRate_sub] at hd
      exact hd
  have heq := congrFun (eq_jumpSemigroup_of_hasDerivAt (crwRate d N) v hv_deriv t) p
  have hv0 : v 0 = fun q ↦ ψ (q.1 - q.2) := by ext q; simp [v]
  rw [hv0, ← heatKernelMatrix_mulVec, ← crwTransition_def] at heq
  have hlhs : (crwTransition d N t *ᵥ fun q ↦ ψ (q.1 - q.2)) p =
      ∑ q ∈ Finset.univ.filter
        (fun q : (Fin d → ZMod N) × (Fin d → ZMod N) ↦ q.1 - q.2 = z),
        crwTransition d N t p q := by
    simp only [Matrix.mulVec, dotProduct, ψ, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hrhs : v t p = diffKernel d N t (p.1 - p.2) z := by
    rw [diffKernel_def, heatKernelMatrix_apply_eq_jumpSemigroup]
  rw [← hlhs, ← hrhs, heq]

/-- Translated-sum form of the intertwining identity between `crwTransition` and `diffKernel`. -/
theorem sum_crwTransition_add_eq_diffKernel (d N : ℕ) [NeZero N] (t : ℝ)
    (p : (Fin d → ZMod N) × (Fin d → ZMod N)) (z : Fin d → ZMod N) :
    ∑ x : Fin d → ZMod N, crwTransition d N t p (x + z, x) = diffKernel d N t (p.1 - p.2) z := by
  rw [← sum_crwTransition_sub_eq_diffKernel d N t p z]
  refine Finset.sum_bij (fun x _ ↦ (x + z, x))
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)
    (fun q hq ↦ ⟨q.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩)
    (fun _ _ ↦ rfl)
  have hsub : q.1 - q.2 = z := (Finset.mem_filter.mp hq).2
  exact show q.2 + z = q.1 by rw [← hsub, add_sub_cancel]

/-- Expected Dirichlet form of the averaging process expressed in terms of `diffKernel`
(`eq:dir-form-S`) for `1 ≤ d`, `3 ≤ N`, `0 ≤ t`, and `Adj 0 e`. -/
theorem dirichletForm_avg_div_eq_diffKernel_sub (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) {e : Fin d → ZMod N} (he : (discreteTorusGraph d N).Adj 0 e) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        ∫ ω, torusDirichletForm d N
          (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N =
      diffKernel d N t 0 0 - diffKernel d N t e 0 := by
  rw [dirichletForm_avg_div_eq_crw_diff d N hd hN ht he,
    show (∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x, x)) =
      ∑ x : Fin d → ZMod N, crwTransition d N t (0, 0) (x + 0, x) by simp,
    sum_crwTransition_add_eq_diffKernel, sum_crwTransition_add_eq_diffKernel, sub_zero,
    diffKernel_symm d N t 0 e]

/-- Graph-distance variant (`dist 0 e = 1`) of `dirichletForm_avg_div_eq_diffKernel_sub`. -/
theorem dirichletForm_avg_div_eq_diffKernel_sub_of_dist (d N : ℕ) [NeZero N] (hd : 1 ≤ d)
    (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) {e : Fin d → ZMod N}
    (he : (discreteTorusGraph d N).dist 0 e = 1) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        ∫ ω, torusDirichletForm d N
          (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N =
      diffKernel d N t 0 0 - diffKernel d N t e 0 :=
  dirichletForm_avg_div_eq_diffKernel_sub d N hd hN ht (dist_eq_one_iff_adj.mp he)

/-- Counterexample at `N = 2` showing why `3 ≤ N` is needed in
`dirichletForm_avg_div_eq_diffKernel_sub` (`eq:dir-form-S`): for `d = 1`, `N = 2`, `t = 0`, and
`e = Pi.single 0 1`, `(discreteTorusGraph 1 2).Adj 0 e` holds, yet the left-hand side equals
`1 / 2` while `diffKernel 1 2 0 0 0 - diffKernel 1 2 0 e 0 = 1`. -/
theorem counterexample_dir_form_diffKernel_two :
    let e : Fin 1 → ZMod 2 := Pi.single 0 1
    (discreteTorusGraph 1 2).Adj 0 e ∧
    (discreteTorusGraph 1 2).dist 0 e = 1 ∧
    (1 / ((1 : ℝ) * (2 : ℝ) ^ 1)) *
        ∫ ω, torusDirichletForm 1 2
          (fun x ↦ etaKernel 1 2 0 0 x ω / torusUniform 1 2 x) ∂avgEnvLaw 1 2 ≠
      diffKernel 1 2 0 0 0 - diffKernel 1 2 0 e 0 := by
  let e : Fin 1 → ZMod 2 := Pi.single 0 1
  obtain ⟨hadj, hdist, hne⟩ := counterexample_dir_form_crw_two
  refine ⟨hadj, hdist, fun heq ↦ hne ?_⟩
  rw [heq, show (∑ x : Fin 1 → ZMod 2, crwTransition 1 2 0 (0, 0) (x, x)) =
      ∑ x : Fin 1 → ZMod 2, crwTransition 1 2 0 (0, 0) (x + 0, x) by simp,
    sum_crwTransition_add_eq_diffKernel, sum_crwTransition_add_eq_diffKernel, sub_zero,
    diffKernel_symm 1 2 0 0 e]

/-- Expected Dirichlet form of the averaging process equals `renewalUnknownU d N t` for `1 ≤ d`,
`3 ≤ N`, and `0 ≤ t`. -/
theorem dirichletForm_avg_div_eq_renewalUnknownU (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        ∫ ω, torusDirichletForm d N
          (fun x ↦ etaKernel d N t 0 x ω / torusUniform d N x) ∂avgEnvLaw d N =
      renewalUnknownU d N t := by
  rw [dirichletForm_avg_div_eq_diffKernel_sub d N hd hN ht (torusUnitVec_adj_zero hd (by omega)),
    renewalUnknownU_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht h)]

/-- Dirichlet form of the random-walk heat kernel via `diffFreeKernel` (`eq:dir-form-S0`)
for `1 ≤ d`, `3 ≤ N`, and `Adj 0 e`. -/
theorem dirichletForm_rw_div_eq_diffFreeKernel_sub (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    (t : ℝ) {e : Fin d → ZMod N} (he : (discreteTorusGraph d N).Adj 0 e) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      diffFreeKernel d N t 0 0 - diffFreeKernel d N t e 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  have hlhs : (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
      torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      torusDoubleSrw1D N t 0 ^ (d - 1) * (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) := by
    rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_mul_sub hN t]
    field_simp [hd_pos.ne', hNd_pos.ne']
  have h00 : diffFreeKernel d N t 0 0 = torusDoubleSrw1D N t 0 ^ d := by
    rw [diffFreeKernel_eq_heatKernelMatrix_two_mul,
      heatKernelMatrix_torusSrwRate_two_mul_eq_prod hN]
    simp [Finset.prod_const]
  rcases (discreteTorusGraph_adj_zero_iff_of_two_le (by omega) e).mp he.symm with ⟨i, s, hs, rfl⟩
  have he0 : diffFreeKernel d N t (Pi.single i s) 0 =
      torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 := by
    rw [diffFreeKernel_eq_heatKernelMatrix_two_mul,
      heatKernelMatrix_torusSrwRate_two_mul_eq_prod hN,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.single_eq_same]
    have hs1 : torusDoubleSrw1D N t s = torusDoubleSrw1D N t 1 := by
      rcases hs with rfl | rfl
      · rfl
      · exact torusDoubleSrw1D_neg t 1
    have hrest : (∏ j ∈ Finset.univ.erase i,
          torusDoubleSrw1D N t (Pi.single (M := fun _ ↦ ZMod N) i s j)) =
        torusDoubleSrw1D N t 0 ^ (d - 1) := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          torusDoubleSrw1D N t (Pi.single (M := fun _ ↦ ZMod N) i s j) =
            torusDoubleSrw1D N t 0 := fun j hj ↦ by
        simp only [Pi.single_apply, Finset.ne_of_mem_erase hj, ↓reduceIte]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hs1, hrest, mul_comm]
  have hpow : torusDoubleSrw1D N t 0 ^ d =
      torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  rw [hlhs, h00, he0, hpow]; ring

/-- Graph-distance variant (`dist 0 e = 1`) of `dirichletForm_rw_div_eq_diffFreeKernel_sub`. -/
theorem dirichletForm_rw_div_eq_diffFreeKernel_sub_of_dist (d N : ℕ) [NeZero N] (hd : 1 ≤ d)
    (hN : 3 ≤ N) (t : ℝ) {e : Fin d → ZMod N} (he : (discreteTorusGraph d N).dist 0 e = 1) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      diffFreeKernel d N t 0 0 - diffFreeKernel d N t e 0 :=
  dirichletForm_rw_div_eq_diffFreeKernel_sub d N hd hN t (dist_eq_one_iff_adj.mp he)

/-- Dirichlet form of the random-walk heat kernel equals `renewalSourceG d N t` for `1 ≤ d`,
`3 ≤ N`, and `0 ≤ t`. -/
theorem dirichletForm_rw_div_eq_renewalSourceG (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 / ((d : ℝ) * (N : ℝ) ^ d)) *
        torusDirichletForm d N
          (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      renewalSourceG d N t := by
  rw [dirichletForm_rw_div_eq_diffFreeKernel_sub d N hd hN t
      (torusUnitVec_adj_zero hd (by omega)),
    renewalSourceG_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht h)]

/-- Jensen comparison between the defect-free and perturbed difference kernels (`eq:ineq-S-S0`):
$S_t^0(0, 0) - S_t^0(e, 0) \le S_t(0, 0) - S_t(e, 0)$ for `1 ≤ d`, `3 ≤ N`, `0 ≤ t`, and
`Adj 0 e`. -/
theorem diffFreeKernel_sub_le_diffKernel_sub (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) {e : Fin d → ZMod N} (he : (discreteTorusGraph d N).Adj 0 e) :
    diffFreeKernel d N t 0 0 - diffFreeKernel d N t e 0 ≤
      diffKernel d N t 0 0 - diffKernel d N t e 0 := by
  let Ψ : AvgEnv d N → (Fin d → ZMod N) → ℝ :=
    fun ω x ↦ etaKernel d N t 0 x ω / torusUniform d N x
  have hInt : ∀ x : Fin d → ZMod N, Integrable (fun ω ↦ Ψ ω x) (avgEnvLaw d N) := fun x ↦ by
    simp_rw [Ψ, etaKernel_def]
    exact integrable_comp_etaTransition d N
      (F := fun M ↦ M 0 x / torusUniform d N x) (by fun_prop) 0 t
  have hIntSq : ∀ x y : Fin d → ZMod N,
      Integrable (fun ω ↦ (Ψ ω x - Ψ ω y) ^ 2) (avgEnvLaw d N) := fun x y ↦ by
    simp_rw [Ψ, etaKernel_def]
    exact integrable_comp_etaTransition d N
      (F := fun M ↦ (M 0 x / torusUniform d N x - M 0 y / torusUniform d N y) ^ 2)
      (by fun_prop) 0 t
  have hmean : (fun x ↦ ∫ ω, Ψ ω x ∂avgEnvLaw d N) =
      fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x := funext fun x ↦ by
    simp only [Ψ, integral_div, integral_etaKernel_eq_heatKernelMatrix d N ht 0 x]
  have hjensen := torusDirichletForm_integral_le (avgEnvLaw d N) Ψ hInt hIntSq
  rw [hmean] at hjensen
  have hscaled := mul_le_mul_of_nonneg_left hjensen
    (by positivity : (0 : ℝ) ≤ 1 / ((d : ℝ) * (N : ℝ) ^ d))
  rwa [dirichletForm_rw_div_eq_diffFreeKernel_sub d N hd hN t he,
    dirichletForm_avg_div_eq_diffKernel_sub d N hd hN ht he] at hscaled

/-- Pointwise Jensen bound `renewalSourceG d N t ≤ renewalUnknownU d N t` for `1 ≤ d` and
`3 ≤ N`. -/
theorem renewalSourceG_le_renewalUnknownU (d N : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : 3 ≤ N)
    (t : ℝ) : renewalSourceG d N t ≤ renewalUnknownU d N t := by
  by_cases ht : t < 0
  · rw [renewalSourceG_def, renewalUnknownU_def,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]
  · push Not at ht
    rw [renewalSourceG_def, renewalUnknownU_def,
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht h)]
    exact diffFreeKernel_sub_le_diffKernel_sub d N hd hN ht (torusUnitVec_adj_zero hd (by omega))

end Papers.arxiv_2311_14176
end
