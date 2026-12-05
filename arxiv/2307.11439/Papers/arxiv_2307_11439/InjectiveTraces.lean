module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.TensorModel
public import Papers.arxiv_2307_11439.TestHypergraph

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Probability.Independence.Integration

/-!
# Injective Trace Weights and Dependence Asymptotics

Normalized expected injective traces $\tau_N^0[T]$ (`\eqref{Def:Tau0}`), dependence-class weights
$\omega_N[T]$ (`\eqref{Def:Omega}`), the exact factorization identity (`\label{Lem:InjExpress}`,
`\eqref{Eq:InjExpress}`), and asymptotic vanishing and limit formulas in terms of the dependence
exponent $-k - k|\hat{E}| + |V|$.

## Main declarations

- `tauZero`, `phiN_prod_flattening_eq_sum_tauZero`: normalized expected injective trace and
  flattening-moment decomposition (`\eqref{Def:Tau0}`).
- `hypergraphWeight`, `tauZero_eq_hypergraphWeight`, `tauZero_quotient_eq_hypergraphWeight`:
  dependence-class weight and exact injective trace factorization.
- `hypergraphWeightLimit`, `tendsto_hypergraphWeight`, `hypergraphWeight_bounded`,
  `tauZero_eq_zero_of_card_one`, `tendsto_tauZero_of_exponent_lt`,
  `tendsto_tauZero_of_exponent_eq`: weight bounds and $N \to \infty$ asymptotics.

## Source correspondence

Formalizes Section 5.1 Eq. `\eqref{Def:Tau0}` and Section 5.2 Definition `\label{def:dependence}`
(`\eqref{Def:Omega}`) and Lemma `\label{Lem:InjExpress}` (`\eqref{Eq:InjExpress}`) of
`arXiv:2307.11439v1`. (Section 5.3 examples $T_1, T_2$ are formalized in `HypergraphExamples` and
`TwistedExampleT2`.)

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2307_11439

section InjectiveTraceAndWeight

/-- Normalized expected injective trace $\tau_N^0[T] = N^{-k} \mathbb{E}[\mathrm{Tr}^0[T(M_N)]]$
(`\eqref{Def:Tau0}`). -/
noncomputable def tauZero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : Ω → (Fin (2 * k) → Fin N) → ℂ) : ℂ :=
  ((N : ℂ) ^ k)⁻¹ * ∫ ω, hypergraphInjTrace T (M ω) ∂μ

theorem tauZero_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : Ω → (Fin (2 * k) → Fin N) → ℂ) :
    tauZero μ N k T M = ((N : ℂ) ^ k)⁻¹ * ∫ ω, hypergraphInjTrace T (M ω) ∂μ := by
  rw [tauZero]

/-- Under `IsRandomTensorModel`, the injective trace of any finite $^*$-test hypergraph is
integrable. -/
theorem IsRandomTensorModel.integrable_hypergraphInjTrace {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ}
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (N : ℕ)
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (T : StarTestHypergraph k V E) :
    Integrable (fun ω ↦ hypergraphInjTrace T (M N ω)) (μ N) := by
  simp_rw [hypergraphInjTrace_def]
  refine integrable_finsetSum _ fun j _ ↦ ?_
  have hprod : (fun ω ↦ ∏ e : E, edgeEval T (M N ω) j.1 e) =
      fun ω ↦ ∏ e : E, if T.adj e then star (M N ω (j.1 ∘ entryTuple T e))
        else M N ω (j.1 ∘ entryTuple T e) := by
    funext ω; refine Finset.prod_congr rfl fun e _ ↦ ?_
    cases h : T.adj e <;> simp [h]
  rw [hprod]
  exact hM.integrable_prod_entries N (fun e ↦ j.1 ∘ entryTuple T e) T.adj

/-- Normalized expected trace of a flattening product decomposes into the sum of $\tau_N^0[T^\pi]$
over all vertex partitions (`\eqref{StarMomentGraph}`,
`\eqref{Def:Tau0}`). -/
theorem phiN_prod_flattening_eq_sum_tauZero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N k L : ℕ) [NeZero L]
    (M : Ω → (Fin (2 * k) → Fin N) → ℂ)
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (hint : ∀ π : Finpartition (Finset.univ : Finset (Fin k × Fin L)),
      Integrable (fun ω ↦ hypergraphInjTrace ((stripHypergraph k L σ ε).quotient π) (M ω)) μ) :
    phiN μ N k (fun ω ↦
        (List.ofFn fun ℓ : Fin L ↦
          if ε ℓ then (flattening (M ω) (σ ℓ))ᴴ else flattening (M ω) (σ ℓ)).prod) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k × Fin L)),
        tauZero μ N k ((stripHypergraph k L σ ε).quotient π) M := by
  simpa only [tauZero_def] using normTrace_prod_flattening_eq_sum_injTrace μ N k L M σ ε hint

/-- Specialization of `phiN_prod_flattening_eq_sum_tauZero` to `IsRandomTensorModel`. -/
theorem IsRandomTensorModel.phiN_prod_flattening_eq_sum_tauZero {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ}
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (N L : ℕ) [NeZero L]
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool) :
    phiN (μ N) N k (fun ω ↦
        (List.ofFn fun ℓ : Fin L ↦
          if ε ℓ then (flattening (M N ω) (σ ℓ))ᴴ else flattening (M N ω) (σ ℓ)).prod) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k × Fin L)),
        tauZero (μ N) N k ((stripHypergraph k L σ ε).quotient π) (M N) :=
  Papers.arxiv_2307_11439.phiN_prod_flattening_eq_sum_tauZero (μ N) N k L (M N) σ ε
    (fun π ↦ hM.integrable_hypergraphInjTrace N ((stripHypergraph k L σ ε).quotient π))

/-- Dependence-class weight $\omega_N[T]$ of a $^*$-test hypergraph (`\eqref{Def:Omega}`). -/
noncomputable def hypergraphWeight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    {V E : Type*} [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : Ω → (Fin (2 * k) → Fin N) → ℂ) : ℂ :=
  if hN : 0 < N then
    ∏ cls ∈ depClasses T,
      (N : ℂ) ^ k *
        ∫ ω, (M ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassPosCount T cls) *
          star (M ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassNegCount T cls) ∂μ
  else 0

theorem hypergraphWeight_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    {V E : Type*} [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : Ω → (Fin (2 * k) → Fin N) → ℂ) :
    hypergraphWeight μ N k T M =
      if hN : 0 < N then
        ∏ cls ∈ depClasses T,
          (N : ℂ) ^ k *
            ∫ ω, (M ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassPosCount T cls) *
              star (M ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassNegCount T cls) ∂μ
      else 0 := by
  rw [hypergraphWeight]

@[simp] theorem hypergraphWeight_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ)
    {V E : Type*} [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : Ω → (Fin (2 * k) → Fin 0) → ℂ) :
    hypergraphWeight μ 0 k T M = 0 := by
  simp [hypergraphWeight_def]

theorem hypergraphWeight_pos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} (hN : 0 < N)
    (k : ℕ) {V E : Type*} [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : Ω → (Fin (2 * k) → Fin N) → ℂ) :
    hypergraphWeight μ N k T M =
      ∏ cls ∈ depClasses T,
        (N : ℂ) ^ k *
          ∫ ω, (M ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassPosCount T cls) *
            star (M ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassNegCount T cls) ∂μ := by
  rw [hypergraphWeight_def]; simp only [hN, ↓reduceDIte]

private lemma prod_edgeEval_eq_prod_depClasses {k N : ℕ} {V E : Type*} [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : (Fin (2 * k) → Fin N) → ℂ) (j : V → Fin N) :
    ∏ e : E, edgeEval T M j e =
      ∏ cls ∈ depClasses T,
        (M (j ∘ cls)) ^ (depClassPosCount T cls) *
          star (M (j ∘ cls)) ^ (depClassNegCount T cls) := by
  classical
  have hfib : ∏ e : E, edgeEval T M j e =
      ∏ cls ∈ depClasses T, ∏ e ∈ depClassEdges T cls, edgeEval T M j e := by
    have h := (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := depClasses T)
      (g := entryTuple T) (fun e _ ↦ (mem_depClasses_iff T _).2 ⟨e, rfl⟩)
      (fun e ↦ edgeEval T M j e)).symm
    refine h.trans (Finset.prod_congr rfl fun cls _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl)
    ext e; simp [mem_depClassEdges_iff]
  rw [hfib]
  refine Finset.prod_congr rfl fun cls _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not (depClassEdges T cls) (fun e ↦ T.adj e = false)]
  have hpos : ∏ e ∈ (depClassEdges T cls).filter (fun e ↦ T.adj e = false),
      edgeEval T M j e = (M (j ∘ cls)) ^ (depClassPosCount T cls) := by
    rw [depClassPosCount_def, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    obtain ⟨he_cls, he_adj⟩ := Finset.mem_filter.1 he
    rw [edgeEval_false T M j e he_adj, (mem_depClassEdges_iff T cls e).1 he_cls]
  have hneg : ∏ e ∈ (depClassEdges T cls).filter (fun e ↦ ¬ T.adj e = false),
      edgeEval T M j e = star (M (j ∘ cls)) ^ (depClassNegCount T cls) := by
    have hflt : (depClassEdges T cls).filter (fun e ↦ ¬ T.adj e = false) =
        (depClassEdges T cls).filter (fun e ↦ T.adj e = true) := by
      ext e; cases T.adj e <;> simp
    rw [hflt, depClassNegCount_def, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    obtain ⟨he_cls, he_adj⟩ := Finset.mem_filter.1 he
    rw [edgeEval_true T M j e he_adj, (mem_depClassEdges_iff T cls e).1 he_cls]
  rw [hpos, hneg]

/-- Exact injective-trace factorization (`\label{Lem:InjExpress}`, `\eqref{Eq:InjExpress}`):
$\tau_N^0[T] = N^{-k - k|\hat{E}|} \frac{N!}{(N - |V|)!} \omega_N[T]$. -/
theorem tauZero_eq_hypergraphWeight {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (T : StarTestHypergraph k V E) (N : ℕ) :
    tauZero (μ N) N k T (M N) =
      ((N : ℂ) ^ k)⁻¹ * (((N : ℂ) ^ k)⁻¹) ^ (depClasses T).card *
        (Nat.descFactorial N (Fintype.card V) : ℂ) *
        hypergraphWeight (μ N) N k T (M N) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty {j : V → Fin 0 // Function.Injective j} :=
      ⟨fun j ↦ Fin.elim0 (j.1 (Classical.arbitrary V))⟩
    simp_rw [tauZero_def, hypergraphInjTrace_def]
    simp
  · simp_rw [tauZero_def, hypergraphInjTrace_def]
    rw [integral_finsetSum _ fun j _ ↦ by
      have hprod : (fun ω ↦ ∏ e : E, edgeEval T (M N ω) j.1 e) =
          fun ω ↦ ∏ e : E, if T.adj e then star (M N ω (j.1 ∘ entryTuple T e))
            else M N ω (j.1 ∘ entryTuple T e) := by
        funext ω; refine Finset.prod_congr rfl fun e _ ↦ ?_
        cases h : T.adj e <;> simp [h]
      rw [hprod]
      exact hM.integrable_prod_entries N (fun e ↦ j.1 ∘ entryTuple T e) T.adj]
    have hterm : ∀ j : {j : V → Fin N // Function.Injective j},
        ∫ ω, (∏ e : E, edgeEval T (M N ω) j.1 e) ∂(μ N) =
          ∏ cls ∈ depClasses T,
            ∫ ω, (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassPosCount T cls) *
              star (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassNegCount T cls) ∂(μ N) := by
      intro j
      simp_rw [prod_edgeEval_eq_prod_depClasses]
      have hinj_cls : Function.Injective (fun cls : ↥(depClasses T) ↦ j.1 ∘ cls.1) :=
        fun cls₁ cls₂ h ↦ Subtype.ext (funext fun r ↦ j.2 (congr_fun h r))
      have hind := ((hM.indep N).precomp hinj_cls).integral_fun_prod_comp
        (f := fun (cls : ↥(depClasses T)) (z : ℂ) ↦
          z ^ (depClassPosCount T cls.1) * star z ^ (depClassNegCount T cls.1))
        (fun cls ↦ (hM.aestronglyMeasurable_m N _).aemeasurable)
        (fun cls ↦ ((continuous_pow _).mul
          (Complex.continuous_conj.pow _)).aestronglyMeasurable)
      have hprod_coe : (fun ω ↦ ∏ cls ∈ depClasses T,
          M N ω (j.1 ∘ cls) ^ (depClassPosCount T cls) *
            star (M N ω (j.1 ∘ cls)) ^ (depClassNegCount T cls)) =
          fun ω ↦ ∏ cls : ↥(depClasses T),
            M N ω (j.1 ∘ cls.1) ^ (depClassPosCount T cls.1) *
              star (M N ω (j.1 ∘ cls.1)) ^ (depClassNegCount T cls.1) := by
        funext ω; exact (Finset.prod_coe_sort (depClasses T) _).symm
      rw [hprod_coe, hind, ← Finset.prod_coe_sort (depClasses T)]
      refine Finset.prod_congr rfl fun cls _ ↦ ?_
      have hmeas : Measurable (fun z : ℂ ↦
          z ^ (depClassPosCount T cls.1) * star z ^ (depClassNegCount T cls.1)) :=
        ((continuous_pow _).mul (Complex.continuous_conj.pow _)).measurable
      exact ((hM.identDistrib N (j.1 ∘ cls.1) (fun _ ↦ ⟨0, hN⟩)).comp hmeas).integral_eq
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_injective_fun V N, nsmul_eq_mul,
      hypergraphWeight_pos _ hN, Finset.prod_mul_distrib, Finset.prod_const]
    have hinv : (((N : ℂ) ^ k)⁻¹) ^ (depClasses T).card *
        ((N : ℂ) ^ k) ^ (depClasses T).card = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne')), one_pow]
    have hcancel : ∀ x y a c b : ℂ, a * c = 1 → x * (y * b) = x * a * y * (c * b) :=
      fun x y a c b h ↦ by (conv_lhs => rw [← mul_one x, ← h]); ring
    exact hcancel _ _ _ _ _ hinv

/-- Quotient specialization of `tauZero_eq_hypergraphWeight` (`\eqref{Eq:InjExpress}`). -/
theorem tauZero_quotient_eq_hypergraphWeight {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (T : StarTestHypergraph k V E) (π : Finpartition (Finset.univ : Finset V)) (N : ℕ) :
    tauZero (μ N) N k (T.quotient π) (M N) =
      ((N : ℂ) ^ k)⁻¹ * (((N : ℂ) ^ k)⁻¹) ^ (depClasses (T.quotient π)).card *
        (Nat.descFactorial N π.parts.card : ℂ) *
        hypergraphWeight (μ N) N k (T.quotient π) (M N) := by
  have : Nonempty π.parts :=
    ⟨⟨π.part (Classical.arbitrary V), π.part_mem.2 (Finset.mem_univ _)⟩⟩
  simpa only [Fintype.card_coe] using tauZero_eq_hypergraphWeight hM (T.quotient π) N

end InjectiveTraceAndWeight

section WeightBoundednessAndLimits

/-- Limiting value $\lim_{N \to \infty} \omega_N[T]$ of `hypergraphWeight` when every dependence
class has cardinality $2$ (and $0$ otherwise). -/
noncomputable def hypergraphWeightLimit {k : ℕ} {V E : Type*} [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (c : ℝ) (c' : ℂ) : ℂ :=
  ∏ cls ∈ depClasses T,
    if (depClassEdges T cls).card = 2 then
      if depClassPosCount T cls = 1 then (c : ℂ)
      else if depClassPosCount T cls = 2 then c'
      else star c'
    else 0

theorem hypergraphWeightLimit_def {k : ℕ} {V E : Type*} [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (c : ℝ) (c' : ℂ) :
    hypergraphWeightLimit T c c' =
      ∏ cls ∈ depClasses T,
        if (depClassEdges T cls).card = 2 then
          if depClassPosCount T cls = 1 then (c : ℂ)
          else if depClassPosCount T cls = 2 then c'
          else star c'
        else 0 := by
  rw [hypergraphWeightLimit]

/-- If any dependence class has cardinality $\ne 2$, then `hypergraphWeightLimit` vanishes. -/
theorem hypergraphWeightLimit_eq_zero_of_ne_two {k : ℕ} {V E : Type*} [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (c : ℝ) (c' : ℂ)
    (h : ∃ cls ∈ depClasses T, (depClassEdges T cls).card ≠ 2) :
    hypergraphWeightLimit T c c' = 0 := by
  obtain ⟨cls, hcls, hne⟩ := h
  rw [hypergraphWeightLimit_def]
  exact Finset.prod_eq_zero hcls (by simp [hne])

/-- Convergence $\omega_N[T] \to \omega_\infty[T]$ as $N \to \infty$ for any hypergraph `T`. -/
theorem tendsto_hypergraphWeight {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [DecidableEq V] [Fintype E] (T : StarTestHypergraph k V E) :
    Tendsto (fun N ↦ hypergraphWeight (μ N) N k T (M N)) atTop
      (𝓝 (hypergraphWeightLimit T c c')) := by
  have hcongr : ∀ N ≥ 1, hypergraphWeight (μ N) N k T (M N) =
      ∏ cls ∈ depClasses T, if hN : 0 < N then (N : ℂ) ^ k *
        ∫ ω, (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassPosCount T cls) *
          star (M N ω (fun _ ↦ ⟨0, hN⟩)) ^ (depClassNegCount T cls) ∂(μ N) else 0 := by
    intro N hN
    have hpos : 0 < N := hN
    rw [hypergraphWeight_pos _ hpos]
    refine Finset.prod_congr rfl fun cls _ ↦ ?_
    simp [hpos]
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hcongr N hN).symm⟩) ?_
  rw [hypergraphWeightLimit_def]
  refine tendsto_finsetProd _ fun cls hcls ↦ ?_
  obtain ⟨e, he⟩ := (mem_depClasses_iff T cls).1 hcls
  have hge1 : 1 ≤ depClassPosCount T cls + depClassNegCount T cls := by
    rw [depClassPosCount_add_depClassNegCount]
    exact Finset.card_pos.mpr ⟨e, (mem_depClassEdges_iff T cls e).2 he⟩
  simpa [depClassPosCount_add_depClassNegCount] using
    hM.tendsto_mixedMoment (depClassPosCount T cls) (depClassNegCount T cls) hge1

/-- If any dependence class has cardinality $\ne 2$, then $\omega_N[T] \to 0$. -/
theorem tendsto_hypergraphWeight_zero_of_ne_two {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [DecidableEq V] [Fintype E] (T : StarTestHypergraph k V E)
    (h : ∃ cls ∈ depClasses T, (depClassEdges T cls).card ≠ 2) :
    Tendsto (fun N ↦ hypergraphWeight (μ N) N k T (M N)) atTop (𝓝 0) :=
  hypergraphWeightLimit_eq_zero_of_ne_two T c c' h ▸ tendsto_hypergraphWeight hM T

/-- Uniform boundedness of $\omega_N[T]$ in $N$. -/
theorem hypergraphWeight_bounded {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [DecidableEq V] [Fintype E] (T : StarTestHypergraph k V E) :
    ∃ C : ℝ, ∀ N : ℕ, ‖hypergraphWeight (μ N) N k T (M N)‖ ≤ C := by
  have hlim := tendsto_hypergraphWeight hM T
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
  let C : ℝ := max (‖hypergraphWeightLimit T c c'‖ + 1)
    ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N₀)⟩
      (fun n ↦ ‖hypergraphWeight (μ n) n k T (M n)‖))
  refine ⟨C, fun N ↦ ?_⟩
  by_cases hlt : N ≤ N₀
  · exact le_trans (Finset.le_sup' (fun n ↦ ‖hypergraphWeight (μ n) n k T (M n)‖)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hlt))) (le_max_right _ _)
  · have hdist := hN₀ N (by omega)
    rw [dist_eq_norm] at hdist
    have hle : ‖hypergraphWeight (μ N) N k T (M N)‖ ≤ ‖hypergraphWeightLimit T c c'‖ + 1 := by
      have htri := norm_sub_norm_le (hypergraphWeight (μ N) N k T (M N))
        (hypergraphWeightLimit T c c')
      linarith
    exact hle.trans (le_max_left _ _)

/-- If any dependence class has cardinality $1$, then $\omega_N[T] = 0$ for all $N$. -/
theorem hypergraphWeight_eq_zero_of_card_one {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [DecidableEq V] [Fintype E] (T : StarTestHypergraph k V E)
    (h : ∃ cls ∈ depClasses T, (depClassEdges T cls).card = 1) (N : ℕ) :
    hypergraphWeight (μ N) N k T (M N) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact hypergraphWeight_zero _ _ _ _
  · obtain ⟨cls, hcls, hcard⟩ := h
    rw [hypergraphWeight_pos _ hN]
    refine Finset.prod_eq_zero hcls ?_
    have hsum : depClassPosCount T cls + depClassNegCount T cls = 1 := by
      rw [depClassPosCount_add_depClassNegCount, hcard]
    rcases Nat.eq_zero_or_pos (depClassPosCount T cls) with hp0 | hppos
    · have hn1 : depClassNegCount T cls = 1 := by omega
      simp [hp0, hn1, integral_conj, hM.centered]
    · have hp1 : depClassPosCount T cls = 1 := by omega
      have hn0 : depClassNegCount T cls = 0 := by omega
      simp [hp1, hn0, hM.centered]

/-- If any dependence class has cardinality $1$, then $\tau_N^0[T] = 0$ for all $N$. -/
theorem tauZero_eq_zero_of_card_one {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (T : StarTestHypergraph k V E)
    (h : ∃ cls ∈ depClasses T, (depClassEdges T cls).card = 1) (N : ℕ) :
    tauZero (μ N) N k T (M N) = 0 := by
  rw [tauZero_eq_hypergraphWeight hM T N, hypergraphWeight_eq_zero_of_card_one hM T h N, mul_zero]

private lemma tendsto_descFactorial_div_pow (v : ℕ) :
    Tendsto (fun N : ℕ ↦ (Nat.descFactorial N v : ℂ) / (N : ℂ) ^ v) atTop (𝓝 1) := by
  have hcongr : ∀ N ≥ max v 1, (Nat.descFactorial N v : ℂ) / (N : ℂ) ^ v =
      ∏ i ∈ Finset.range v, (1 - (i : ℂ) / (N : ℂ)) := by
    intro N hN
    have hvN : v ≤ N := (le_max_left v 1).trans hN
    have h1N : 1 ≤ N := (le_max_right v 1).trans hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (N : ℂ) ^ v = ∏ _i ∈ Finset.range v, (N : ℂ) := by
      rw [Finset.prod_const, Finset.card_range]
    conv_lhs => rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiN : i ≤ N := (Finset.mem_range.1 hi).le.trans hvN
    rw [Nat.cast_sub hiN, sub_div, div_self hN0]
  refine Tendsto.congr' (eventually_atTop.mpr ⟨max v 1, fun N hN ↦ (hcongr N hN).symm⟩) ?_
  have hlim : Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range v, (1 - (i : ℂ) / (N : ℂ)))
      atTop (𝓝 (∏ _i ∈ Finset.range v, (1 : ℂ))) := by
    refine tendsto_finsetProd _ fun i _ ↦ ?_
    have h0 : Tendsto (fun N : ℕ ↦ (i : ℂ) / (N : ℂ)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun N : ℕ ↦ (i : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)
      exact ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun N ↦ by simp
    simpa using tendsto_const_nhds.sub h0
  simpa using hlim

private lemma tauZero_eq_prefactor_mul_weight {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (T : StarTestHypergraph k V E) {N : ℕ} (hN : 1 ≤ N) :
    tauZero (μ N) N k T (M N) =
      (((N : ℂ) ^ Fintype.card V) / ((N : ℂ) ^ (k + k * (depClasses T).card))) *
        ((Nat.descFactorial N (Fintype.card V) : ℂ) / (N : ℂ) ^ Fintype.card V) *
        hypergraphWeight (μ N) N k T (M N) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tauZero_eq_hypergraphWeight hM T N]
  congr 1
  rw [pow_add, pow_mul, inv_pow]
  field_simp

/-- When the dependence exponent $-k - k|\hat{E}| + |V|$ is strictly negative, $\tau_N^0[T] \to
0$. -/
theorem tendsto_tauZero_of_exponent_lt {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (T : StarTestHypergraph k V E)
    (hexp : -(k : ℤ) - (k : ℤ) * (depClasses T).card + (Fintype.card V : ℤ) < 0) :
    Tendsto (fun N ↦ tauZero (μ N) N k T (M N)) atTop (𝓝 0) := by
  have hlt : Fintype.card V < k + k * (depClasses T).card := by omega
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦
    (tauZero_eq_prefactor_mul_weight hM T hN).symm⟩) ?_
  have hlim := ((tendsto_natCast_pow_div_pow hlt).mul
    (tendsto_descFactorial_div_pow (Fintype.card V))).mul (tendsto_hypergraphWeight hM T)
  simpa using hlim

/-- When the dependence exponent $-k - k|\hat{E}| + |V| = 0$, $\tau_N^0[T] \to
\omega_\infty[T]$. -/
theorem tendsto_tauZero_of_exponent_eq {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ}
    {c : ℝ} {c' : ℂ} (hM : IsRandomTensorModel μ k M c c')
    {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (T : StarTestHypergraph k V E)
    (hexp : -(k : ℤ) - (k : ℤ) * (depClasses T).card + (Fintype.card V : ℤ) = 0) :
    Tendsto (fun N ↦ tauZero (μ N) N k T (M N)) atTop (𝓝 (hypergraphWeightLimit T c c')) := by
  have heq : Fintype.card V = k + k * (depClasses T).card := by omega
  have hcongr : ∀ N ≥ 1, tauZero (μ N) N k T (M N) =
      ((Nat.descFactorial N (Fintype.card V) : ℂ) / (N : ℂ) ^ Fintype.card V) *
        hypergraphWeight (μ N) N k T (M N) := fun N hN ↦ by
    rw [tauZero_eq_prefactor_mul_weight hM T hN, heq,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))), one_mul]
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hcongr N hN).symm⟩) ?_
  simpa using (tendsto_descFactorial_div_pow (Fintype.card V)).mul (tendsto_hypergraphWeight hM T)

end WeightBoundednessAndLimits

end Papers.arxiv_2307_11439
