module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "A Direct Reduction from
   the Polynomial to the Adversary Method", arXiv:2301.10317, https://arxiv.org/abs/2301.10317.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for the Direct Reduction from the Polynomial to the Adversary Method

Formalization of Section 2 (`sec:prelim`) of Aleksandrs Belovs, *"A Direct Reduction from the
Polynomial to the Adversary Method"* (`arXiv:2301.10317`): partial assignments over finite
alphabets, finite probability distributions and amplitude vectors `δ_μ`, Gram-preserving
isometries (`lem:isometry`), the coordinate-masking operation `Γ ∘ Δ_j` and the masking norm
trick (`prp:trick`), and unconditional proofs of both the worst-case negative-weight adversary
bound (`thm:adv`) and the distributional adversary bound (`thm:advDistrib`) in the quantum
value-query model `Cslib.Quantum.runValue` (and its Boolean specialization `Cslib.Quantum.run`).

## Main definitions

* `Papers.arxiv_2301_10317.Assignment`: partial assignments `Fin n → Option α`, together with
  `weight`, `Agrees`, `definedAt`, `extend`, `Compatible`, and `merge`.
* `Papers.arxiv_2301_10317.IsMeasure`, `Papers.arxiv_2301_10317.IsProbDist`,
  `Papers.arxiv_2301_10317.deltaVec`: nonnegative measures, probability distributions, and the
  square-root amplitude vector `δ_μ[x] = √(μ_x)` (`eqn:deltamu`).
* `Papers.arxiv_2301_10317.deltaMaskBy`, `Papers.arxiv_2301_10317.AgreesOnDeltaBy`:
  the Hadamard coordinate-disagreement map `Γ ∘ Δ_j` and the equivalence `Γ ↦^{Δ_j} B`.
* `Papers.arxiv_2301_10317.tau`: the fidelity function
  `τ(a, b) = √(a b) + √((1 - a)(1 - b))` (`eqn:tau`).

## Main results

* `Papers.arxiv_2301_10317.exists_linearIsometryEquiv_span_of_inner_eq`:
  Lemma 2 (`lem:isometry`), existence of a linear isometry between spans of Gram-equivalent
  vector families in arbitrary inner-product spaces.
* `Papers.arxiv_2301_10317.toEuclideanLin_apply_ofLp`,
  `Papers.arxiv_2301_10317.opNorm_le_of_inner`,
  `Papers.arxiv_2301_10317.abs_inner_toEuclideanLin_le_opNorm`,
  `Papers.arxiv_2301_10317.inner_toEuclideanLin_eq_sum`, and
  `Papers.arxiv_2301_10317.opNorm_submatrix_le`: rectangular `ℓ²` operator-norm API used across
  downstream modules.
* `Papers.arxiv_2301_10317.norm_deltaMaskBy_le_two_mul` and
  `Papers.arxiv_2301_10317.norm_deltaMaskBy_le_of_bool`:
  Proposition 4 (`prp:trick`), `‖Γ ∘ Δ_j‖ ≤ 2 ‖B‖` in general and `‖Γ ∘ Δ_j‖ ≤ ‖B‖` for
  Boolean alphabets whenever `Γ ↦^{Δ_j} B`.
* `Papers.arxiv_2301_10317.tau_le_one_sub_sq_div_eight`:
  equation (`eqn:tau`), `τ(a, b) ≤ 1 - |a - b|² / 8`.
* `Papers.arxiv_2301_10317.distributional_adversary_bound`:
  Theorem 5 (`thm:advDistrib`), distributional adversary lower bound on quantum value-query
  algorithms.
* `Papers.arxiv_2301_10317.general_adversary_bound`:
  Theorem 3 (`thm:adv`), negative-weight adversary lower bound for rectangular `X × Y` matrices
  on quantum value-query algorithms.
-/

public section

namespace Papers.arxiv_2301_10317

open Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Partial assignments -/

/-- A partial assignment on `[n]` with alphabet `α`, assigning values to a subset of coordinates. -/
abbrev Assignment (n : ℕ) (α : Type*) : Type _ := Fin n → Option α

namespace Assignment

variable {n : ℕ} {α : Type*}

/-- The empty assignment of weight `0`. -/
@[expose] def empty : Assignment n α := fun _ ↦ none

/-- The domain (set of assigned coordinates) of a partial assignment. -/
@[expose] def dom (a : Assignment n α) : Finset (Fin n) :=
  univ.filter fun i ↦ (a i).isSome

/-- The weight `|α|` of a partial assignment: the number of assigned coordinates. -/
@[expose] def weight (a : Assignment n α) : ℕ := a.dom.card

/-- Whether a partial assignment `a` is defined on coordinate `j`. -/
@[expose] def definedAt (a : Assignment n α) (j : Fin n) : Prop := (a j).isSome

/-- Whether an input string `x : Fin n → α` agrees with a partial assignment `a` (`x ∼ a`). -/
@[expose] def Agrees (a : Assignment n α) (x : Fin n → α) : Prop :=
  ∀ i v, a i = some v → x i = v

instance instDecidableAgrees [DecidableEq α] (a : Assignment n α) (x : Fin n → α) :
    Decidable (a.Agrees x) :=
  decidable_of_iff (∀ i : Fin n, a i = none ∨ a i = some (x i)) <| by
    constructor
    · intro h i v hiv
      rcases h i with hnone | hsome
      · rw [hnone] at hiv; cases hiv
      · rw [hsome] at hiv; exact Option.some.inj hiv
    · intro h i
      cases hai : a i with
      | none => exact Or.inl rfl
      | some v => exact Or.inr (congrArg some (h i v hai).symm)

/-- Extending a partial assignment `a` by fixing coordinate `i` to `v`. -/
@[expose] def extend (a : Assignment n α) (i : Fin n) (v : α) : Assignment n α :=
  Function.update a i (some v)

/-- Two partial assignments are compatible if they never assign distinct values to the same
coordinate. -/
@[expose] def Compatible (a b : Assignment n α) : Prop :=
  ∀ i u v, a i = some u → b i = some v → u = v

/-- Pointwise merge of two partial assignments (preferring `a` where both are defined). -/
@[expose] def merge (a b : Assignment n α) : Assignment n α :=
  fun i ↦ (a i).or (b i)

/-- The full assignment of weight `n` determined by an input string `x`. -/
@[expose] def ofInput (x : Fin n → α) : Assignment n α :=
  fun i ↦ some (x i)

@[simp] theorem empty_apply (i : Fin n) : (empty : Assignment n α) i = none := rfl

@[simp] theorem dom_empty : (empty : Assignment n α).dom = ∅ := by
  ext i
  simp [dom, empty]

@[simp] theorem weight_empty : (empty : Assignment n α).weight = 0 := by
  simp [weight]

@[simp] theorem agrees_empty (x : Fin n → α) : (empty : Assignment n α).Agrees x := by
  intro i v h
  simp [empty] at h

@[simp] theorem not_definedAt_empty (j : Fin n) : ¬ (empty : Assignment n α).definedAt j := by
  simp [definedAt, empty]

theorem mem_dom_iff {a : Assignment n α} {i : Fin n} : i ∈ a.dom ↔ a.definedAt i := by
  simp [dom, definedAt]

theorem mem_dom_iff_isSome {a : Assignment n α} {i : Fin n} : i ∈ a.dom ↔ (a i).isSome := by
  simp [dom]

theorem weight_eq_card_dom (a : Assignment n α) : a.weight = a.dom.card := rfl

theorem definedAt_of_eq_some {a : Assignment n α} {j : Fin n} {b : α} (h : a j = some b) :
    a.definedAt j := by
  simp [definedAt, h]

theorem eq_none_of_not_definedAt {a : Assignment n α} {j : Fin n} (h : ¬ a.definedAt j) :
    a j = none := by
  cases haj : a j with
  | none => rfl
  | some b => exact (h (definedAt_of_eq_some haj)).elim

theorem exists_some_of_definedAt {a : Assignment n α} {j : Fin n} (h : a.definedAt j) :
    ∃ b : α, a j = some b := by
  cases haj : a j with
  | none => simp [definedAt, haj] at h
  | some b => exact ⟨b, rfl⟩

theorem weight_le_n (a : Assignment n α) : a.weight ≤ n := by
  calc a.weight = a.dom.card := rfl
    _ ≤ (univ : Finset (Fin n)).card := card_le_univ _
    _ = n := by simp

theorem eq_empty_of_weight_eq_zero {a : Assignment n α} (h : a.weight = 0) : a = empty := by
  funext i
  have hdom : a.dom = ∅ := card_eq_zero.mp h
  have hi : i ∉ a.dom := by simp [hdom]
  rw [mem_dom_iff, definedAt] at hi
  cases hia : a i with
  | none => rfl
  | some v => simp [hia] at hi

theorem exists_not_definedAt_of_weight_lt {a : Assignment n α} (h : a.weight < n) :
    ∃ i : Fin n, a i = none := by
  by_contra hall
  push Not at hall
  have hdom : a.dom = univ := by
    ext i
    simp only [dom, mem_filter, mem_univ, true_and, iff_true]
    cases hai : a i with
    | none => exact (hall i hai).elim
    | some _ => rfl
  have hw : a.weight = n := by simp [weight, hdom]
  omega

theorem dom_extend (a : Assignment n α) (i : Fin n) (v : α) :
    (a.extend i v).dom = insert i a.dom := by
  ext j
  simp only [dom, mem_filter, mem_univ, true_and, mem_insert]
  by_cases hji : j = i
  · subst hji
    simp [extend]
  · simp [extend, hji]

theorem weight_extend_of_eq_none {a : Assignment n α} {i : Fin n} (hi : a i = none) (v : α) :
    (a.extend i v).weight = a.weight + 1 := by
  have hnot : i ∉ a.dom := by simp [dom, hi]
  rw [weight, dom_extend, card_insert_of_notMem hnot, weight]

theorem definedAt_extend_self (a : Assignment n α) (i : Fin n) (v : α) :
    (a.extend i v).definedAt i := by
  simp [definedAt, extend]

theorem definedAt_extend_of_definedAt {a : Assignment n α} {j : Fin n} (hj : a.definedAt j)
    (i : Fin n) (v : α) : (a.extend i v).definedAt j := by
  by_cases hji : j = i
  · subst hji; exact definedAt_extend_self a j v
  · simpa [definedAt, extend, Function.update_of_ne hji] using hj

theorem agrees_extend_iff {a : Assignment n α} {i : Fin n} (hi : a i = none) (v : α)
    {x : Fin n → α} : (a.extend i v).Agrees x ↔ a.Agrees x ∧ x i = v := by
  constructor
  · intro h
    refine ⟨fun j u hju ↦ ?_, h i v (by simp [extend])⟩
    have hji : j ≠ i := fun hjeq ↦ by rw [hjeq, hi] at hju; cases hju
    exact h j u (by simp [extend, Function.update_of_ne hji, hju])
  · rintro ⟨ha, hxi⟩ j u hju
    by_cases hji : j = i
    · subst hji
      simp only [extend, Function.update_self, Option.some.injEq] at hju
      exact hxi.trans hju
    · simp only [extend, Function.update_of_ne hji] at hju
      exact ha j u hju

theorem compatible_of_agrees {a b : Assignment n α} {x : Fin n → α}
    (ha : a.Agrees x) (hb : b.Agrees x) : a.Compatible b := by
  intro i u v hu hv
  rw [← ha i u hu, hb i v hv]

theorem agrees_merge_iff {a b : Assignment n α} (h : a.Compatible b) {x : Fin n → α} :
    (a.merge b).Agrees x ↔ a.Agrees x ∧ b.Agrees x := by
  constructor
  · intro hm
    refine ⟨fun i u hu ↦ hm i u (by simp [merge, hu]), fun i v hv ↦ ?_⟩
    cases hai : a i with
    | none => exact hm i v (by simp [merge, hai, hv])
    | some u =>
      have huv : u = v := h i u v hai hv
      subst huv
      exact hm i u (by simp [merge, hai])
  · rintro ⟨ha, hb⟩ i w hw
    cases hai : a i with
    | none =>
      simp only [merge, hai, Option.none_or] at hw
      exact hb i w hw
    | some u =>
      simp only [merge, hai, Option.some_or, Option.some.injEq] at hw
      subst hw
      exact ha i u hai

theorem weight_merge_le (a b : Assignment n α) : (a.merge b).weight ≤ a.weight + b.weight := by
  have hsub : (a.merge b).dom ⊆ a.dom ∪ b.dom := by
    intro i hi
    rw [mem_dom_iff, definedAt, merge] at hi
    rw [mem_union, mem_dom_iff, mem_dom_iff, definedAt, definedAt]
    cases hai : a i with
    | none =>
      simp only [hai, Option.none_or] at hi
      exact Or.inr hi
    | some _ => exact Or.inl (by simp)
  exact (card_le_card hsub).trans (card_union_le a.dom b.dom)

@[simp] theorem weight_ofInput (x : Fin n → α) : (ofInput x).weight = n := by
  have hdom : (ofInput x).dom = univ := by
    ext i
    simp [dom, ofInput]
  simp [weight, hdom]

theorem agrees_ofInput_iff {x y : Fin n → α} : (ofInput x).Agrees y ↔ y = x := by
  constructor
  · intro h
    funext i
    exact h i (x i) rfl
  · rintro rfl i v hv
    simp only [ofInput, Option.some.injEq] at hv
    exact hv

theorem eq_ofInput_of_weight_eq {a : Assignment n α} (h : a.weight = n) :
    ∃ x : Fin n → α, a = ofInput x := by
  have hdom : a.dom = univ := eq_univ_of_card a.dom (by simpa [weight] using h)
  have hall : ∀ i : Fin n, (a i).isSome := fun i ↦ by
    have hi : i ∈ a.dom := hdom ▸ mem_univ i
    exact (mem_dom_iff.mp hi)
  refine ⟨fun i ↦ (a i).get (hall i), ?_⟩
  funext i
  exact (Option.some_get (hall i)).symm

/-- For Boolean alphabets, `Assignment.Agrees` coincides with
`Cslib.BitString.PartialAssignment.Agrees`. -/
theorem agrees_iff_cslib_agrees (a : Assignment n Bool) (x : Fin n → Bool) :
    a.Agrees x ↔ Cslib.BitString.PartialAssignment.Agrees a x := Iff.rfl

end Assignment

/-! ### Finite measures, probability distributions, and amplitude vectors -/

/-- A measure on a finite set `X` is a nonnegative real-valued function on `X`. -/
@[expose] def IsMeasure {X : Type*} (μ : X → ℝ) : Prop :=
  ∀ x, 0 ≤ μ x

/-- A probability distribution on a finite set `X` is a measure with total mass `1`. -/
@[expose] def IsProbDist {X : Type*} [Fintype X] (μ : X → ℝ) : Prop :=
  IsMeasure μ ∧ ∑ x, μ x = 1

/-- The amplitude vector `δ_μ ∈ ℝ^X` with coordinates `δ_μ[x] = √(μ_x)` (`eqn:deltamu`). -/
@[expose] noncomputable def deltaVec {X : Type*} (μ : X → ℝ) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x ↦ √(μ x)

@[simp] theorem deltaVec_apply {X : Type*} (μ : X → ℝ) (x : X) :
    (deltaVec μ).ofLp x = √(μ x) := rfl

theorem norm_deltaVec_sq {X : Type*} [Fintype X] {μ : X → ℝ} (hμ : IsMeasure μ) :
    ‖deltaVec μ‖ ^ 2 = ∑ x, μ x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun x _ ↦ ?_
  exact Real.sq_sqrt (hμ x)

theorem norm_deltaVec_of_isProbDist {X : Type*} [Fintype X] {μ : X → ℝ} (hμ : IsProbDist μ) :
    ‖deltaVec μ‖ = 1 := by
  have hsq : ‖deltaVec μ‖ ^ 2 = 1 ^ 2 := by
    rw [norm_deltaVec_sq hμ.1, hμ.2, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Total mass under `μ` of elements of `ι` whose associated input agrees with `a`. -/
@[expose] noncomputable def probAgrees {n : ℕ} {α ι : Type*} [Fintype ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (a : Assignment n α) : ℝ :=
  let _ := Classical.decPred (fun x ↦ a.Agrees (val x))
  ∑ x with a.Agrees (val x), μ x

theorem probAgrees_eq_sum_ite {n : ℕ} {α ι : Type*} [Fintype ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) (a : Assignment n α) [DecidablePred (fun x ↦ a.Agrees (val x))] :
    probAgrees val μ a = ∑ x, if a.Agrees (val x) then μ x else 0 := by
  classical
  simp only [probAgrees, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> rfl

theorem probAgrees_empty {n : ℕ} {α ι : Type*} [Fintype ι] (val : ι → Fin n → α)
    (μ : ι → ℝ) : probAgrees val μ Assignment.empty = ∑ x, μ x := by
  classical
  simp [probAgrees_eq_sum_ite]

/-! ### Lemma 2 (`lem:isometry`): Gram-preserving isometry between spans -/

/-- **Lemma 2 (`lem:isometry`)**: if two families `(v_i)_{i ∈ A} ⊆ H` and `(w_i)_{i ∈ A} ⊆ K` in
inner-product spaces over `𝕜` have equal Gram inner products `⟪v_i, v_j⟫ = ⟪w_i, w_j⟫`, then
there exists a linear isometry equivalence `T : span_i v_i ≃ₗᵢ[𝕜] span_i w_i` sending each `v_i`
to `w_i`. -/
theorem exists_linearIsometryEquiv_span_of_inner_eq
    {𝕜 H K A : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    (v : A → H) (w : A → K) (hgram : ∀ i j, inner 𝕜 (v i) (v j) = inner 𝕜 (w i) (w j)) :
    ∃ T : Submodule.span 𝕜 (Set.range v) ≃ₗᵢ[𝕜] Submodule.span 𝕜 (Set.range w),
      ∀ i, (T ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : K) = w i := by
  classical
  let fv : (A →₀ 𝕜) →ₗ[𝕜] H := Finsupp.linearCombination 𝕜 v
  let fw : (A →₀ 𝕜) →ₗ[𝕜] K := Finsupp.linearCombination 𝕜 w
  have hinner : ∀ c d : A →₀ 𝕜, inner 𝕜 (fv c) (fv d) = inner 𝕜 (fw c) (fw d) := by
    intro c d
    simp only [fv, fw, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right]
    refine sum_congr rfl fun i _ ↦ congrArg (d i * ·) ?_
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hgram j i]
  have hnorm : ∀ c : A →₀ 𝕜, ‖fw c‖ = ‖fv c‖ := by
    intro c
    have hsq : (‖fw c‖ : 𝕜) ^ 2 = (‖fv c‖ : 𝕜) ^ 2 := by
      rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K, hinner c c]
    have hsqR : ‖fw c‖ ^ 2 = ‖fv c‖ ^ 2 := by
      have hre := congrArg RCLike.re hsq
      simpa only [← RCLike.ofReal_pow, RCLike.ofReal_re] using hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsqR
  have hker : LinearMap.ker fv = LinearMap.ker fw := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← norm_eq_zero (a := fv c),
      ← norm_eq_zero (a := fw c), hnorm c]
  have hrangeV : LinearMap.range fv = Submodule.span 𝕜 (Set.range v) :=
    Finsupp.range_linearCombination 𝕜 (v := v)
  have hrangeW : LinearMap.range fw = Submodule.span 𝕜 (Set.range w) :=
    Finsupp.range_linearCombination 𝕜 (v := w)
  let eV := fv.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrangeV)
  let eW := fw.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrangeW)
  let eQ := Submodule.quotEquivOfEq (LinearMap.ker fv) (LinearMap.ker fw) hker
  let e : Submodule.span 𝕜 (Set.range v) ≃ₗ[𝕜] Submodule.span 𝕜 (Set.range w) :=
    eV.symm.trans (eQ.trans eW)
  have he_apply : ∀ c : A →₀ 𝕜,
      (e ⟨fv c, hrangeV ▸ LinearMap.mem_range_self fv c⟩ : K) = fw c := by
    intro c
    have h1 : eV (Submodule.Quotient.mk c) = ⟨fv c, hrangeV ▸ LinearMap.mem_range_self fv c⟩ := by
      ext; rfl
    have h2 : eV.symm ⟨fv c, hrangeV ▸ LinearMap.mem_range_self fv c⟩ =
        Submodule.Quotient.mk c := by
      rw [← h1, LinearEquiv.symm_apply_apply]
    simp only [e, LinearEquiv.trans_apply, h2, eQ, Submodule.quotEquivOfEq_mk]
    rfl
  refine ⟨⟨e, fun x ↦ ?_⟩, fun i ↦ ?_⟩
  · have hx : (x : H) ∈ LinearMap.range fv := by rw [hrangeV]; exact x.2
    obtain ⟨c, hc⟩ := hx
    have hx' : x = ⟨fv c, hrangeV ▸ LinearMap.mem_range_self fv c⟩ := Subtype.ext hc.symm
    rw [hx']
    change ‖(e ⟨fv c, hrangeV ▸ LinearMap.mem_range_self fv c⟩ : K)‖ = ‖fv c‖
    rw [he_apply c, hnorm c]
  · have hsingle : fv (Finsupp.single i 1) = v i := by
      simp [fv]
    have hsingleW : fw (Finsupp.single i 1) = w i := by
      simp [fw]
    have hsub : (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span 𝕜 (Set.range v)) =
        ⟨fv (Finsupp.single i 1), hrangeV ▸ LinearMap.mem_range_self fv (Finsupp.single i 1)⟩ :=
      Subtype.ext hsingle.symm
    rw [hsub]
    change (e ⟨fv (Finsupp.single i 1),
      hrangeV ▸ LinearMap.mem_range_self fv (Finsupp.single i 1)⟩ : K) = w i
    rw [he_apply (Finsupp.single i 1), hsingleW]

/-! ### Rectangular Euclidean operator norm helpers and Proposition 4 (`prp:trick`) -/

/-- The rectangular `ℓ²` operator norm satisfies `‖A‖ ≤ C` if `⟪u, A v⟫ ≤ C` for all unit-ball
vectors `u` and `v`. -/
theorem opNorm_le_of_inner {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ),
      ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → inner ℝ u (Matrix.toEuclideanLin A v) ≤ C) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun v u hv hu ↦ ?_
  rw [RCLike.re_to_real, real_inner_comm]
  exact h u v hu.le hv.le

/-- Coordinate evaluation of `Matrix.toEuclideanLin A v`. -/
theorem toEuclideanLin_apply_ofLp {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) (x : ι) :
    (Matrix.toEuclideanLin A v).ofLp x = ∑ y, A x y * v.ofLp y := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Bilinear form bound for a rectangular real matrix `A`:
`|⟪u, A v⟫| ≤ ‖A‖ · ‖u‖ · ‖v‖`. -/
theorem abs_inner_toEuclideanLin_le_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    |inner ℝ u (Matrix.toEuclideanLin A v)| ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  have h1 := abs_real_inner_le_norm u (Matrix.toEuclideanLin A v)
  have h2 : ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
      LinearMap.toContinuousLinearMap A).le_opNorm v
  calc |inner ℝ u (Matrix.toEuclideanLin A v)|
      ≤ ‖u‖ * ‖Matrix.toEuclideanLin A v‖ := h1
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by ring

/-- Formula for the Euclidean inner product `⟪u, A v⟫` of a rectangular real matrix. -/
theorem inner_toEuclideanLin_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    inner ℝ u (Matrix.toEuclideanLin A v) = ∑ x, ∑ y, u.ofLp x * A x y * v.ofLp y := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp, sum_mul]
  refine sum_congr rfl fun y _ ↦ ?_
  ring

/-- Operator norm of a submatrix along injective row and column maps is at most the operator norm
of the ambient matrix. -/
theorem opNorm_submatrix_le {ι' ι κ' κ : Type*} [Fintype ι'] [Fintype ι] [Fintype κ'] [Fintype κ]
    [DecidableEq κ'] [DecidableEq κ]
    (A : Matrix ι κ ℝ) {e : ι' → ι} {f : κ' → κ}
    (he : Function.Injective e) (hf : Function.Injective f) :
    ‖A.submatrix e f‖ ≤ ‖A‖ := by
  classical
  refine opNorm_le_of_inner (A.submatrix e f) (norm_nonneg A) fun u v hu hv ↦ ?_
  let u' : EuclideanSpace ℝ ι := WithLp.toLp 2 fun x ↦
    if h : ∃ x', e x' = x then u.ofLp h.choose else 0
  let v' : EuclideanSpace ℝ κ := WithLp.toLp 2 fun y ↦
    if h : ∃ y', f y' = y then v.ofLp h.choose else 0
  have hu'_norm : ‖u'‖ ≤ 1 := by
    rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one] at hu ⊢
    calc ∑ x : ι, (u'.ofLp x) ^ 2
        = ∑ x ∈ univ.image e, (u'.ofLp x) ^ 2 := by
            symm
            refine sum_subset (subset_univ _) fun x _ hx ↦ ?_
            have hnot : ¬ ∃ x', e x' = x := by
              rintro ⟨x', rfl⟩
              exact hx (mem_image_of_mem e (mem_univ x'))
            simp [u', hnot]
      _ = ∑ x' : ι', (u.ofLp x') ^ 2 := by
            rw [sum_image (fun a _ b _ hab ↦ he hab)]
            refine sum_congr rfl fun x' _ ↦ ?_
            have hex : ∃ z, e z = e x' := ⟨x', rfl⟩
            have hch : hex.choose = x' := he hex.choose_spec
            simp [u', hex, hch]
      _ ≤ 1 := hu
  have hv'_norm : ‖v'‖ ≤ 1 := by
    rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one] at hv ⊢
    calc ∑ y : κ, (v'.ofLp y) ^ 2
        = ∑ y ∈ univ.image f, (v'.ofLp y) ^ 2 := by
            symm
            refine sum_subset (subset_univ _) fun y _ hy ↦ ?_
            have hnot : ¬ ∃ y', f y' = y := by
              rintro ⟨y', rfl⟩
              exact hy (mem_image_of_mem f (mem_univ y'))
            simp [v', hnot]
      _ = ∑ y' : κ', (v.ofLp y') ^ 2 := by
            rw [sum_image (fun a _ b _ hab ↦ hf hab)]
            refine sum_congr rfl fun y' _ ↦ ?_
            have hex : ∃ z, f z = f y' := ⟨y', rfl⟩
            have hch : hex.choose = y' := hf hex.choose_spec
            simp [v', hex, hch]
      _ ≤ 1 := hv
  have hinner_eq :
      inner ℝ u (Matrix.toEuclideanLin (A.submatrix e f) v) =
        inner ℝ u' (Matrix.toEuclideanLin A v') := by
    rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum]
    have hrow : ∀ x : ι, x ∉ univ.image e → ∑ y : κ, u'.ofLp x * A x y * v'.ofLp y = 0 := by
      intro x hx
      have hnot : ¬ ∃ x', e x' = x := by
        rintro ⟨x', rfl⟩; exact hx (mem_image_of_mem e (mem_univ x'))
      simp [u', hnot]
    have hcol : ∀ x : ι, ∀ y : κ, y ∉ univ.image f → u'.ofLp x * A x y * v'.ofLp y = 0 := by
      intro x y hy
      have hnot : ¬ ∃ y', f y' = y := by
        rintro ⟨y', rfl⟩; exact hy (mem_image_of_mem f (mem_univ y'))
      simp [v', hnot]
    symm
    calc ∑ x : ι, ∑ y : κ, u'.ofLp x * A x y * v'.ofLp y
        = ∑ x ∈ univ.image e, ∑ y : κ, u'.ofLp x * A x y * v'.ofLp y :=
            (sum_subset (subset_univ _) fun x _ hx ↦ hrow x hx).symm
      _ = ∑ x ∈ univ.image e, ∑ y ∈ univ.image f, u'.ofLp x * A x y * v'.ofLp y :=
            sum_congr rfl fun x _ ↦ (sum_subset (subset_univ _) fun y _ hy ↦ hcol x y hy).symm
      _ = ∑ x' : ι', ∑ y' : κ', u.ofLp x' * (A.submatrix e f) x' y' * v.ofLp y' := by
            rw [sum_image (fun a _ b _ hab ↦ he hab)]
            refine sum_congr rfl fun x' _ ↦ ?_
            rw [sum_image (fun a _ b _ hab ↦ hf hab)]
            refine sum_congr rfl fun y' _ ↦ ?_
            have hexX : ∃ z, e z = e x' := ⟨x', rfl⟩
            have hexY : ∃ z, f z = f y' := ⟨y', rfl⟩
            have hchX : hexX.choose = x' := he hexX.choose_spec
            have hchY : hexY.choose = y' := hf hexY.choose_spec
            simp [u', v', hexX, hexY, hchX, hchY]
  rw [hinner_eq]
  have hb := abs_inner_toEuclideanLin_le_opNorm A u' v'
  calc inner ℝ u' (Matrix.toEuclideanLin A v')
      ≤ |inner ℝ u' (Matrix.toEuclideanLin A v')| := le_abs_self _
    _ ≤ ‖A‖ * ‖u'‖ * ‖v'‖ := hb
    _ ≤ ‖A‖ * 1 * 1 := by
        gcongr
    _ = ‖A‖ := by ring

/-- The coordinate-disagreement masking operation `Γ ∘ Δ_j` for a rectangular matrix indexed by
input embeddings `valX : ι → Fin n → α` and `valY : κ → Fin n → α`. -/
@[expose] def deltaMaskBy {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (j : Fin n) (Γ : Matrix ι κ ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun x y ↦ if valX x j ≠ valY y j then Γ x y else 0

@[simp] theorem deltaMaskBy_apply {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (j : Fin n) (Γ : Matrix ι κ ℝ)
    (x : ι) (y : κ) :
    deltaMaskBy valX valY j Γ x y = if valX x j ≠ valY y j then Γ x y else 0 := rfl

theorem deltaMaskBy_sub {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (j : Fin n) (A B : Matrix ι κ ℝ) :
    deltaMaskBy valX valY j (A - B) = deltaMaskBy valX valY j A - deltaMaskBy valX valY j B := by
  ext x y
  simp only [deltaMaskBy_apply, Matrix.sub_apply]
  split_ifs <;> ring

theorem deltaMaskBy_add {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (j : Fin n) (A B : Matrix ι κ ℝ) :
    deltaMaskBy valX valY j (A + B) = deltaMaskBy valX valY j A + deltaMaskBy valX valY j B := by
  ext x y
  simp only [deltaMaskBy_apply, Matrix.add_apply]
  split_ifs <;> ring

/-- The relation `Γ ↦^{Δ_j} B`, meaning `(Γ - B) ∘ Δ_j = 0`. -/
@[expose] def AgreesOnDeltaBy {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (j : Fin n)
    (Γ B : Matrix ι κ ℝ) : Prop :=
  deltaMaskBy valX valY j (Γ - B) = 0

theorem agreesOnDeltaBy_iff {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {j : Fin n} {Γ B : Matrix ι κ ℝ} :
    AgreesOnDeltaBy valX valY j Γ B ↔ deltaMaskBy valX valY j (Γ - B) = 0 := Iff.rfl

theorem deltaMaskBy_eq_of_agreesOnDeltaBy {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {j : Fin n} {Γ B : Matrix ι κ ℝ}
    (h : AgreesOnDeltaBy valX valY j Γ B) :
    deltaMaskBy valX valY j Γ = deltaMaskBy valX valY j B := by
  rw [AgreesOnDeltaBy, deltaMaskBy_sub, sub_eq_zero] at h
  exact h

/-- For a matrix `B`, the block-diagonal part keeping only entries with `valX x j = valY y j`
has operator norm at most `‖B‖`. -/
private theorem norm_eqPart_le {n : ℕ} {α ι κ : Type*} [Finite α] [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (j : Fin n) (B : Matrix ι κ ℝ) :
    ‖B - deltaMaskBy valX valY j B‖ ≤ ‖B‖ := by
  have := Fintype.ofFinite α
  refine opNorm_le_of_inner (B - deltaMaskBy valX valY j B) (norm_nonneg B) fun u v hu hv ↦ ?_
  let uFiber (a : α) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun x ↦ if valX x j = a then u.ofLp x else 0
  let vFiber (a : α) : EuclideanSpace ℝ κ :=
    WithLp.toLp 2 fun y ↦ if valY y j = a then v.ofLp y else 0
  have hsum_inner :
      inner ℝ u (Matrix.toEuclideanLin (B - deltaMaskBy valX valY j B) v) =
        ∑ a : α, inner ℝ (uFiber a) (Matrix.toEuclideanLin B (vFiber a)) := by
    rw [inner_toEuclideanLin_eq_sum]
    simp only [inner_toEuclideanLin_eq_sum, uFiber, vFiber, Matrix.sub_apply, deltaMaskBy_apply]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : valX x j = valY y j
    · simp only [ne_eq, hxy, not_true_eq_false, ↓reduceIte, sub_zero]
      rw [sum_eq_single (valY y j)]
      · simp
      · intro a _ ha
        have : valY y j ≠ a := ha.symm
        simp [this]
      · intro hmem; exact (hmem (mem_univ _)).elim
    · simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte, sub_self, mul_zero, zero_mul]
      symm
      refine sum_eq_zero fun a _ ↦ ?_
      by_cases hxa : valX x j = a
      · have hya : valY y j ≠ a := fun h ↦ hxy (hxa.trans h.symm)
        simp [hxa, hya]
      · simp [hxa]
  have hu_sq : ∑ a : α, ‖uFiber a‖ ^ 2 ≤ 1 := by
    calc ∑ a : α, ‖uFiber a‖ ^ 2
        = ∑ a : α, ∑ x : ι, (if valX x j = a then u.ofLp x else 0) ^ 2 :=
            sum_congr rfl fun a _ ↦ EuclideanSpace.real_norm_sq_eq (uFiber a)
      _ = ∑ x : ι, ∑ a : α, (if valX x j = a then u.ofLp x else 0) ^ 2 := sum_comm
      _ = ∑ x : ι, u.ofLp x ^ 2 := sum_congr rfl fun x _ ↦ by
            rw [sum_eq_single (valX x j)]
            · simp
            · intro a _ ha; simp [Ne.symm ha]
            · intro hmem; exact (hmem (mem_univ _)).elim
      _ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).mp hu
  have hv_sq : ∑ a : α, ‖vFiber a‖ ^ 2 ≤ 1 := by
    calc ∑ a : α, ‖vFiber a‖ ^ 2
        = ∑ a : α, ∑ y : κ, (if valY y j = a then v.ofLp y else 0) ^ 2 :=
            sum_congr rfl fun a _ ↦ EuclideanSpace.real_norm_sq_eq (vFiber a)
      _ = ∑ y : κ, ∑ a : α, (if valY y j = a then v.ofLp y else 0) ^ 2 := sum_comm
      _ = ∑ y : κ, v.ofLp y ^ 2 := sum_congr rfl fun y _ ↦ by
            rw [sum_eq_single (valY y j)]
            · simp
            · intro a _ ha; simp [Ne.symm ha]
            · intro hmem; exact (hmem (mem_univ _)).elim
      _ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).mp hv
  rw [hsum_inner]
  calc ∑ a : α, inner ℝ (uFiber a) (Matrix.toEuclideanLin B (vFiber a))
      ≤ ∑ a : α, ‖B‖ * ‖uFiber a‖ * ‖vFiber a‖ := sum_le_sum fun a _ ↦
          (le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm B (uFiber a) (vFiber a))
    _ = ‖B‖ * ∑ a : α, ‖uFiber a‖ * ‖vFiber a‖ := by
          simp only [mul_assoc, ← mul_sum]
    _ ≤ ‖B‖ * (√(∑ a : α, ‖uFiber a‖ ^ 2) * √(∑ a : α, ‖vFiber a‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.sum_mul_le_sqrt_mul_sqrt univ (fun a ↦ ‖uFiber a‖) (fun a ↦ ‖vFiber a‖))
            (norm_nonneg B)
    _ ≤ ‖B‖ * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_one.mpr hu_sq) (Real.sqrt_le_one.mpr hv_sq)
            (Real.sqrt_nonneg _) zero_le_one) (norm_nonneg B)
    _ = ‖B‖ := by ring

/-- **Proposition 4 (`prp:trick`), general alphabet**: if `Γ ↦^{Δ_j} B`, then
`‖Γ ∘ Δ_j‖ ≤ 2 ‖B‖`. -/
theorem norm_deltaMaskBy_le_two_mul {n : ℕ} {α ι κ : Type*} [Finite α] [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {j : Fin n} {Γ B : Matrix ι κ ℝ}
    (h : AgreesOnDeltaBy valX valY j Γ B) :
    ‖deltaMaskBy valX valY j Γ‖ ≤ 2 * ‖B‖ := by
  rw [deltaMaskBy_eq_of_agreesOnDeltaBy h]
  have hrew : deltaMaskBy valX valY j B = B - (B - deltaMaskBy valX valY j B) := by
    ext x y
    simp only [Matrix.sub_apply]
    ring
  have h1 : ‖B - (B - deltaMaskBy valX valY j B)‖ ≤ ‖B‖ + ‖B - deltaMaskBy valX valY j B‖ :=
    norm_sub_le B (B - deltaMaskBy valX valY j B)
  have h2 : ‖B - deltaMaskBy valX valY j B‖ ≤ ‖B‖ := norm_eqPart_le valX valY j B
  rw [hrew]
  linarith

/-- **Proposition 4 (`prp:trick`), Boolean alphabet**: if `α = Bool` and `Γ ↦^{Δ_j} B`, then
`‖Γ ∘ Δ_j‖ ≤ ‖B‖`. -/
theorem norm_deltaMaskBy_le_of_bool {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {valX : ι → Fin n → Bool} {valY : κ → Fin n → Bool} {j : Fin n} {Γ B : Matrix ι κ ℝ}
    (h : AgreesOnDeltaBy valX valY j Γ B) :
    ‖deltaMaskBy valX valY j Γ‖ ≤ ‖B‖ := by
  rw [deltaMaskBy_eq_of_agreesOnDeltaBy h]
  refine opNorm_le_of_inner (deltaMaskBy valX valY j B) (norm_nonneg B) fun u v hu hv ↦ ?_
  let uFiber (b : Bool) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun x ↦ if valX x j = b then u.ofLp x else 0
  let vFiber (b : Bool) : EuclideanSpace ℝ κ :=
    WithLp.toLp 2 fun y ↦ if valY y j = b then v.ofLp y else 0
  have hsum_inner :
      inner ℝ u (Matrix.toEuclideanLin (deltaMaskBy valX valY j B) v) =
        ∑ b : Bool, inner ℝ (uFiber b) (Matrix.toEuclideanLin B (vFiber (!b))) := by
    rw [inner_toEuclideanLin_eq_sum]
    simp only [inner_toEuclideanLin_eq_sum, uFiber, vFiber, deltaMaskBy_apply, Fintype.sum_bool]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    cases hx : valX x j <;> cases hy : valY y j <;> simp
  have hu_sq : ∑ b : Bool, ‖uFiber b‖ ^ 2 ≤ 1 := by
    calc ∑ b : Bool, ‖uFiber b‖ ^ 2
        = ∑ b : Bool, ∑ x : ι, (if valX x j = b then u.ofLp x else 0) ^ 2 :=
            sum_congr rfl fun b _ ↦ EuclideanSpace.real_norm_sq_eq (uFiber b)
      _ = ∑ x : ι, ∑ b : Bool, (if valX x j = b then u.ofLp x else 0) ^ 2 := sum_comm
      _ = ∑ x : ι, u.ofLp x ^ 2 := sum_congr rfl fun x _ ↦ by
            cases valX x j <;> simp
      _ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).mp hu
  have hv_sq : ∑ b : Bool, ‖vFiber (!b)‖ ^ 2 ≤ 1 := by
    calc ∑ b : Bool, ‖vFiber (!b)‖ ^ 2
        = ∑ b : Bool, ∑ y : κ, (if valY y j = !b then v.ofLp y else 0) ^ 2 :=
            sum_congr rfl fun b _ ↦ EuclideanSpace.real_norm_sq_eq (vFiber (!b))
      _ = ∑ y : κ, ∑ b : Bool, (if valY y j = !b then v.ofLp y else 0) ^ 2 := sum_comm
      _ = ∑ y : κ, v.ofLp y ^ 2 := sum_congr rfl fun y _ ↦ by
            cases valY y j <;> simp
      _ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).mp hv
  rw [hsum_inner]
  calc ∑ b : Bool, inner ℝ (uFiber b) (Matrix.toEuclideanLin B (vFiber (!b)))
      ≤ ∑ b : Bool, ‖B‖ * ‖uFiber b‖ * ‖vFiber (!b)‖ := sum_le_sum fun b _ ↦
          (le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm B (uFiber b) (vFiber (!b)))
    _ = ‖B‖ * ∑ b : Bool, ‖uFiber b‖ * ‖vFiber (!b)‖ := by
          simp only [mul_assoc, ← mul_sum]
    _ ≤ ‖B‖ * (√(∑ b : Bool, ‖uFiber b‖ ^ 2) * √(∑ b : Bool, ‖vFiber (!b)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.sum_mul_le_sqrt_mul_sqrt univ (fun b ↦ ‖uFiber b‖) (fun b ↦ ‖vFiber (!b)‖))
            (norm_nonneg B)
    _ ≤ ‖B‖ * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_one.mpr hu_sq) (Real.sqrt_le_one.mpr hv_sq)
            (Real.sqrt_nonneg _) zero_le_one) (norm_nonneg B)
    _ = ‖B‖ := by ring

/-- Maximum coordinate-masked operator norm `max_{j ∈ [n]} ‖Γ ∘ Δ_j‖` (`0` when `n = 0`). -/
noncomputable def maxDeltaNormBy {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (Γ : Matrix ι κ ℝ) : ℝ :=
  (((univ : Finset (Fin n)).sup fun j ↦ ‖deltaMaskBy valX valY j Γ‖₊ : NNReal) : ℝ)

theorem maxDeltaNormBy_nonneg {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (Γ : Matrix ι κ ℝ) :
    0 ≤ maxDeltaNormBy valX valY Γ :=
  NNReal.coe_nonneg _

theorem norm_deltaMaskBy_le_maxDeltaNormBy {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (Γ : Matrix ι κ ℝ) (j : Fin n) :
    ‖deltaMaskBy valX valY j Γ‖ ≤ maxDeltaNormBy valX valY Γ :=
  NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i ↦ ‖deltaMaskBy valX valY i Γ‖₊) (mem_univ j))

theorem maxDeltaNormBy_le_iff {n : ℕ} {α ι κ : Type*} [DecidableEq α]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {valX : ι → Fin n → α} {valY : κ → Fin n → α} {Γ : Matrix ι κ ℝ} {K : ℝ} (hK : 0 ≤ K) :
    maxDeltaNormBy valX valY Γ ≤ K ↔ ∀ j, ‖deltaMaskBy valX valY j Γ‖ ≤ K := by
  refine ⟨fun h j ↦ (norm_deltaMaskBy_le_maxDeltaNormBy valX valY Γ j).trans h, fun h ↦ ?_⟩
  rw [maxDeltaNormBy, ← Real.coe_toNNReal K hK, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun j _ ↦ (Real.le_toNNReal_iff_coe_le hK).mpr (h j)

/-! ### Fidelity function `τ` (`eqn:tau`) -/

/-- The fidelity function `τ(a, b) = √(a b) + √((1 - a)(1 - b))` (`eqn:tau`). -/
@[expose] noncomputable def tau (a b : ℝ) : ℝ :=
  √(a * b) + √((1 - a) * (1 - b))

theorem tau_nonneg (a b : ℝ) : 0 ≤ tau a b :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem tau_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    tau a b ≤ 1 := by
  have h1a : 0 ≤ 1 - a := by linarith
  have h1b : 0 ≤ 1 - b := by linarith
  have hab : √(a * b) ≤ (a + b) / 2 := by
    have hsq : (√(a * b)) ^ 2 ≤ ((a + b) / 2) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg ha0 hb0)]
      nlinarith [sq_nonneg (a - b)]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp hsq
  have h1ab : √((1 - a) * (1 - b)) ≤ ((1 - a) + (1 - b)) / 2 := by
    have hsq : (√((1 - a) * (1 - b))) ^ 2 ≤ (((1 - a) + (1 - b)) / 2) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg h1a h1b)]
      nlinarith [sq_nonneg (a - b)]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp hsq
  rw [tau]
  linarith

/-- Sharp fidelity bound `τ(a, b) ≤ 1 - |a - b|² / 2` for `a, b ∈ [0, 1]`. -/
theorem tau_le_one_sub_sq_div_two {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    tau a b ≤ 1 - |a - b| ^ 2 / 2 := by
  have h1a : 0 ≤ 1 - a := by linarith
  have h1b : 0 ≤ 1 - b := by linarith
  have hτ0 : 0 ≤ tau a b := tau_nonneg a b
  have hτ1 : tau a b ≤ 1 := tau_le_one ha0 ha1 hb0 hb1
  have hprod : √(a * b) * √((1 - a) * (1 - b)) = √(a * (1 - b)) * √(b * (1 - a)) := by
    rw [← Real.sqrt_mul (mul_nonneg ha0 hb0), ← Real.sqrt_mul (mul_nonneg ha0 h1b)]
    congr 1
    ring
  have h1sub : 1 - (tau a b) ^ 2 = (√(a * (1 - b)) - √(b * (1 - a))) ^ 2 := by
    rw [tau, add_sq, sub_sq, Real.sq_sqrt (mul_nonneg ha0 hb0),
      Real.sq_sqrt (mul_nonneg h1a h1b), Real.sq_sqrt (mul_nonneg ha0 h1b),
      Real.sq_sqrt (mul_nonneg hb0 h1a)]
    nlinarith [hprod]
  have hsum_le : √(a * (1 - b)) + √(b * (1 - a)) ≤ 1 := by
    have h1 : √(a * (1 - b)) ≤ (a + (1 - b)) / 2 := by
      have hsq : (√(a * (1 - b))) ^ 2 ≤ ((a + (1 - b)) / 2) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg ha0 h1b)]
        nlinarith [sq_nonneg (a - (1 - b))]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp hsq
    have h2 : √(b * (1 - a)) ≤ (b + (1 - a)) / 2 := by
      have hsq : (√(b * (1 - a))) ^ 2 ≤ ((b + (1 - a)) / 2) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hb0 h1a)]
        nlinarith [sq_nonneg (b - (1 - a))]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp hsq
    linarith
  have hdiff_eq : a - b =
      (√(a * (1 - b)) - √(b * (1 - a))) * (√(a * (1 - b)) + √(b * (1 - a))) := by
    have hsq1 : (√(a * (1 - b))) ^ 2 = a * (1 - b) := Real.sq_sqrt (mul_nonneg ha0 h1b)
    have hsq2 : (√(b * (1 - a))) ^ 2 = b * (1 - a) := Real.sq_sqrt (mul_nonneg hb0 h1a)
    nlinarith
  have habs : |a - b| ≤ |√(a * (1 - b)) - √(b * (1 - a))| := by
    rw [hdiff_eq, abs_mul]
    have hpos : 0 ≤ √(a * (1 - b)) + √(b * (1 - a)) := by positivity
    rw [abs_of_nonneg hpos]
    exact mul_le_of_le_one_right (abs_nonneg _) hsum_le
  have hsq : |a - b| ^ 2 ≤ 1 - (tau a b) ^ 2 := by
    rw [h1sub, ← sq_abs (√(a * (1 - b)) - √(b * (1 - a)))]
    exact sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mpr habs
  nlinarith

/-- **Equation (`eqn:tau`)**: `τ(a, b) ≤ 1 - |a - b|² / 8` for `a, b ∈ [0, 1]`. -/
theorem tau_le_one_sub_sq_div_eight {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    tau a b ≤ 1 - |a - b| ^ 2 / 8 := by
  have h := tau_le_one_sub_sq_div_two ha0 ha1 hb0 hb1
  have hsq : 0 ≤ |a - b| ^ 2 := sq_nonneg _
  linarith

/-! ### Unconditional adversary bounds for `Cslib.Quantum.runValue` (`thm:advDistrib`, `thm:adv`) -/

section QuantumAdversary

open Cslib.Quantum

private theorem sum_sq_mul_coord_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℝ ι) (φ : ι → EuclideanSpace ℂ κ) :
    ∑ p : κ × Bool, ∑ x,
        (u.ofLp x * if p.2 then ((φ x).ofLp p.1).im else ((φ x).ofLp p.1).re) ^ 2 =
      ∑ x, (u.ofLp x * ‖φ x‖) ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type, mul_pow, EuclideanSpace.norm_sq_eq, mul_sum]
  exact sum_congr rfl fun k _ ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte]
    ring

/-- Rectangular vector-matrix-inner-product Cauchy–Schwarz bound:
`|∑ x y, M[x, y] u_x v_y Re⟨φ_x, ψ_y⟩| ≤ ‖M‖ √(∑ x u_x² ‖φ_x‖²) √(∑ y v_y² ‖ψ_y‖²)`. -/
private theorem abs_sum_mul_re_inner_le_rect {ι κ γ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ)
    (φ : ι → EuclideanSpace ℂ γ) (ψ : κ → EuclideanSpace ℂ γ) :
    |∑ x, ∑ y, M x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (ψ y))| ≤
      ‖M‖ * √(∑ x, (u.ofLp x * ‖φ x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖ψ y‖) ^ 2) := by
  let coordφ (x : ι) (p : γ × Bool) : ℝ :=
    if p.2 then ((φ x).ofLp p.1).im else ((φ x).ofLp p.1).re
  let coordψ (y : κ) (p : γ × Bool) : ℝ :=
    if p.2 then ((ψ y).ofLp p.1).im else ((ψ y).ofLp p.1).re
  have hre (x : ι) (y : κ) : RCLike.re (inner ℂ (φ x) (ψ y)) =
      ∑ p : γ × Bool, coordφ x p * coordψ y p := by
    rw [PiLp.inner_apply, map_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ ↦ by
      simp only [RCLike.inner_apply', RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, coordφ, coordψ]
      ring
  have hrewrite :
      (∑ x, ∑ y, M x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (ψ y))) =
      ∑ p : γ × Bool, ∑ x, ∑ y,
        (u.ofLp x * coordφ x p) * M x y * (v.ofLp y * coordψ y p) := by
    simp only [hre, mul_sum]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hrewrite]
  calc |∑ p : γ × Bool, ∑ x, ∑ y,
        (u.ofLp x * coordφ x p) * M x y * (v.ofLp y * coordψ y p)|
      ≤ ∑ p : γ × Bool, ‖M‖ * √(∑ x, (u.ofLp x * coordφ x p) ^ 2) *
          √(∑ y, (v.ofLp y * coordψ y p) ^ 2) :=
          (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun p _ ↦ Matrix.abs_sum_mul_le_l2_opNorm M _ _)
    _ = ‖M‖ * ∑ p : γ × Bool,
          √(∑ x, (u.ofLp x * coordφ x p) ^ 2) * √(∑ y, (v.ofLp y * coordψ y p) ^ 2) := by
          simp only [mul_assoc, ← mul_sum]
    _ ≤ ‖M‖ * (√(∑ p : γ × Bool, ∑ x, (u.ofLp x * coordφ x p) ^ 2) *
          √(∑ p : γ × Bool, ∑ y, (v.ofLp y * coordψ y p) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ
            (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
            (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) (norm_nonneg _)
    _ = ‖M‖ * √(∑ x, (u.ofLp x * ‖φ x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖ψ y‖) ^ 2) := by
          rw [sum_sq_mul_coord_eq u φ, sum_sq_mul_coord_eq v ψ, mul_assoc]

/-- Rectangular bilinear progress measure `W(φ, ψ) = ∑_{x,y} Γ[x, y] u_x v_y Re⟨φ_x, ψ_y⟩`. -/
private noncomputable def rectAdvForm {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    (Γ : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ)
    (φ : ι → EuclideanSpace ℂ γ) (ψ : κ → EuclideanSpace ℂ γ) : ℝ :=
  ∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (ψ y))

private theorem rectAdvForm_step_sub_le {n : ℕ} {α V W ι κ : Type*}
    [DecidableEq α] [Fintype V] [Fintype W] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (Γ : Matrix ι κ ℝ)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (t : ℕ) :
    |rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ (valX x) t)
        (fun y ↦ runValue step U ψ₀ (valY y) t) -
      rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ (valX x) (t + 1))
        (fun y ↦ runValue step U ψ₀ (valY y) (t + 1))| ≤
      2 * maxDeltaNormBy valX valY Γ := by
  set φX : ι → ValueState (Fin n) V W := fun x ↦ runValue step U ψ₀ (valX x) t
  set φY : κ → ValueState (Fin n) V W := fun y ↦ runValue step U ψ₀ (valY y) t
  set ψX : ι → ValueState (Fin n) V W := fun x ↦ valueOracle step (valX x) (φX x)
  set ψY : κ → ValueState (Fin n) V W := fun y ↦ valueOracle step (valY y) (φY y)
  have hdiff (x : ι) (y : κ) :
      RCLike.re (inner ℂ (φX x) (φY y)) -
        RCLike.re (inner ℂ (runValue step U ψ₀ (valX x) (t + 1))
          (runValue step U ψ₀ (valY y) (t + 1))) =
      ∑ j : Fin n, (if valX x j ≠ valY y j then (1 : ℝ) else 0) *
        (RCLike.re (inner ℂ (querySlice j (φX x)) (querySlice j (φY y))) -
         RCLike.re (inner ℂ (querySlice j (ψX x)) (querySlice j (ψY y)))) := by
    have hnext :
        inner ℂ (runValue step U ψ₀ (valX x) (t + 1)) (runValue step U ψ₀ (valY y) (t + 1)) =
          inner ℂ (ψX x) (ψY y) := by
      exact (U (t + 1)).inner_map_map (ψX x) (ψY y)
    rw [hnext, inner_eq_sum_inner_querySlice (φX x) (φY y),
      inner_eq_sum_inner_querySlice (ψX x) (ψY y), map_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hxy : valX x j = valY y j
    · simp only [ne_eq, hxy, not_true_eq_false, ↓reduceIte, zero_mul]
      rw [inner_querySlice_valueOracle_of_eq step hxy, sub_self]
    · simp [hxy]
  have hsplit :
      rectAdvForm Γ u v φX φY -
        rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ (valX x) (t + 1))
          (fun y ↦ runValue step U ψ₀ (valY y) (t + 1)) =
      (∑ j : Fin n, ∑ x, ∑ y,
        (deltaMaskBy valX valY j Γ) x y * u.ofLp x * v.ofLp y *
          RCLike.re (inner ℂ (querySlice j (φX x)) (querySlice j (φY y)))) -
      (∑ j : Fin n, ∑ x, ∑ y,
        (deltaMaskBy valX valY j Γ) x y * u.ofLp x * v.ofLp y *
          RCLike.re (inner ℂ (querySlice j (ψX x)) (querySlice j (ψY y)))) := by
    simp only [rectAdvForm, ← sum_sub_distrib, ← mul_sub, hdiff, mul_sum]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    simp only [deltaMaskBy_apply]
    split_ifs <;> ring
  have hsum_bound (χX : ι → ValueState (Fin n) V W) (χY : κ → ValueState (Fin n) V W)
      (hχX : ∀ x, ‖χX x‖ = 1) (hχY : ∀ y, ‖χY y‖ = 1) :
      |∑ j : Fin n, ∑ x, ∑ y,
        (deltaMaskBy valX valY j Γ) x y * u.ofLp x * v.ofLp y *
          RCLike.re (inner ℂ (querySlice j (χX x)) (querySlice j (χY y)))| ≤
        maxDeltaNormBy valX valY Γ := by
    have hnormU : ∑ j : Fin n, ∑ x, (u.ofLp x * ‖querySlice j (χX x)‖) ^ 2 ≤ 1 := by
      rw [sum_comm]
      calc ∑ x, ∑ j : Fin n, (u.ofLp x * ‖querySlice j (χX x)‖) ^ 2
          = ∑ x, u.ofLp x ^ 2 * ∑ j : Fin n, ‖querySlice j (χX x)‖ ^ 2 :=
              sum_congr rfl fun x _ ↦ by simp only [mul_pow, ← mul_sum]
        _ = ∑ x, u.ofLp x ^ 2 := sum_congr rfl fun x _ ↦ by
              rw [sum_sq_norm_querySlice, hχX x, one_pow, mul_one]
        _ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).mp hu
    have hnormV : ∑ j : Fin n, ∑ y, (v.ofLp y * ‖querySlice j (χY y)‖) ^ 2 ≤ 1 := by
      rw [sum_comm]
      calc ∑ y, ∑ j : Fin n, (v.ofLp y * ‖querySlice j (χY y)‖) ^ 2
          = ∑ y, v.ofLp y ^ 2 * ∑ j : Fin n, ‖querySlice j (χY y)‖ ^ 2 :=
              sum_congr rfl fun y _ ↦ by simp only [mul_pow, ← mul_sum]
        _ = ∑ y, v.ofLp y ^ 2 := sum_congr rfl fun y _ ↦ by
              rw [sum_sq_norm_querySlice, hχY y, one_pow, mul_one]
        _ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).mp hv
    calc |∑ j : Fin n, ∑ x, ∑ y,
          (deltaMaskBy valX valY j Γ) x y * u.ofLp x * v.ofLp y *
            RCLike.re (inner ℂ (querySlice j (χX x)) (querySlice j (χY y)))|
        ≤ ∑ j : Fin n, maxDeltaNormBy valX valY Γ *
            (√(∑ x, (u.ofLp x * ‖querySlice j (χX x)‖) ^ 2) *
             √(∑ y, (v.ofLp y * ‖querySlice j (χY y)‖) ^ 2)) :=
            (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ ↦ by
              have hb := abs_sum_mul_re_inner_le_rect (deltaMaskBy valX valY j Γ) u v
                (fun x ↦ querySlice j (χX x)) (fun y ↦ querySlice j (χY y))
              rw [mul_assoc] at hb
              exact hb.trans (mul_le_mul_of_nonneg_right
                (norm_deltaMaskBy_le_maxDeltaNormBy valX valY Γ j) (by positivity))
      _ = maxDeltaNormBy valX valY Γ * ∑ j : Fin n,
            √(∑ x, (u.ofLp x * ‖querySlice j (χX x)‖) ^ 2) *
            √(∑ y, (v.ofLp y * ‖querySlice j (χY y)‖) ^ 2) := (mul_sum _ _ _).symm
      _ ≤ maxDeltaNormBy valX valY Γ *
            (√(∑ j : Fin n, ∑ x, (u.ofLp x * ‖querySlice j (χX x)‖) ^ 2) *
             √(∑ j : Fin n, ∑ y, (v.ofLp y * ‖querySlice j (χY y)‖) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ
              (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
              (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) (maxDeltaNormBy_nonneg _ _ _)
      _ ≤ maxDeltaNormBy valX valY Γ * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_one.mpr hnormU) (Real.sqrt_le_one.mpr hnormV)
              (Real.sqrt_nonneg _) zero_le_one) (maxDeltaNormBy_nonneg _ _ _)
      _ = maxDeltaNormBy valX valY Γ := by ring
  have hφX_norm : ∀ x, ‖φX x‖ = 1 := fun x ↦ by rw [norm_runValue, hψ₀]
  have hφY_norm : ∀ y, ‖φY y‖ = 1 := fun y ↦ by rw [norm_runValue, hψ₀]
  have hψX_norm : ∀ x, ‖ψX x‖ = 1 := fun x ↦ by rw [LinearIsometryEquiv.norm_map, hφX_norm x]
  have hψY_norm : ∀ y, ‖ψY y‖ = 1 := fun y ↦ by rw [LinearIsometryEquiv.norm_map, hφY_norm y]
  rw [hsplit]
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ maxDeltaNormBy valX valY Γ + maxDeltaNormBy valX valY Γ :=
        add_le_add (hsum_bound φX φY hφX_norm hφY_norm) (hsum_bound ψX ψY hψX_norm hψY_norm)
    _ = 2 * maxDeltaNormBy valX valY Γ := by ring

private theorem abs_inner_sub_rectAdvForm_le {n : ℕ} {α V W ι κ : Type*}
    [DecidableEq α] [Fintype V] [Fintype W] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (valX : ι → Fin n → α) (valY : κ → Fin n → α) (Γ : Matrix ι κ ℝ)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) :
    |inner ℝ u (Matrix.toEuclideanLin Γ v) -
      rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ (valX x) T)
        (fun y ↦ runValue step U ψ₀ (valY y) T)| ≤
      2 * T * maxDeltaNormBy valX valY Γ := by
  have h0 : inner ℝ u (Matrix.toEuclideanLin Γ v) =
      rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ (valX x) 0)
        (fun y ↦ runValue step U ψ₀ (valY y) 0) := by
    have hinner : inner ℂ (U 0 ψ₀) (U 0 ψ₀) = (1 : ℂ) := by
      rw [LinearIsometry.inner_map_map, inner_self_eq_norm_sq_to_K, hψ₀]; norm_num
    rw [inner_toEuclideanLin_eq_sum]
    simp only [rectAdvForm, runValue, hinner, RCLike.one_re, mul_one]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [h0, (sum_range_sub' (fun t ↦ rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ (valX x) t)
    (fun y ↦ runValue step U ψ₀ (valY y) t)) T).symm]
  calc |∑ t ∈ range T, (rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ (valX x) t)
          (fun y ↦ runValue step U ψ₀ (valY y) t) -
        rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ (valX x) (t + 1))
          (fun y ↦ runValue step U ψ₀ (valY y) (t + 1)))|
      ≤ ∑ _t ∈ range T, 2 * maxDeltaNormBy valX valY Γ :=
          (abs_sum_le_sum_abs _ _).trans <|
            sum_le_sum fun t _ ↦ rectAdvForm_step_sub_le valX valY Γ u v hu hv step U hψ₀ t
    _ = 2 * T * maxDeltaNormBy valX valY Γ := by
          simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- **Theorem 5 (`thm:advDistrib`)**: distributional adversary bound for a `T`-query quantum
value-query algorithm `(step, U, ψ₀, S_acc)` on `D = [q]^n`, probability distributions `μ, ν` on
`D`, and any real `D × D` matrix `Γ`:
`δ_μ* Γ δ_ν - τ(s_μ, s_ν) ‖Γ‖ ≤ 2 T max_j ‖Γ ∘ Δ_j‖`. -/
theorem distributional_adversary_bound {n : ℕ} {α V W : Type*}
    [Fintype α] [DecidableEq α] [Fintype V] [Fintype W]
    (Γ : Matrix (Fin n → α) (Fin n → α) ℝ)
    {μ ν : (Fin n → α) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × V × W)) :
    let sμ := ∑ x, μ x * measureProb (runValue step U ψ₀ x T) S_acc
    let sν := ∑ y, ν y * measureProb (runValue step U ψ₀ y T) S_acc
    inner ℝ (deltaVec μ) (Matrix.toEuclideanLin Γ (deltaVec ν)) - tau sμ sν * ‖Γ‖ ≤
      2 * T * maxDeltaNormBy id id Γ := by
  classical
  intro sμ sν
  let αs : (Fin n → α) → ValueState (Fin n) V W :=
    fun x ↦ projOutcomes (· ∈ S_acc) (runValue step U ψ₀ x T)
  let βs : (Fin n → α) → ValueState (Fin n) V W :=
    fun x ↦ projOutcomes (fun k ↦ ¬(k ∈ S_acc)) (runValue step U ψ₀ x T)
  have hα_sq (x : Fin n → α) : ‖αs x‖ ^ 2 = measureProb (runValue step U ψ₀ x T) S_acc :=
    norm_projOutcomes_sq_mem S_acc _
  have hβ_sq (x : Fin n → α) : ‖βs x‖ ^ 2 = 1 - measureProb (runValue step U ψ₀ x T) S_acc := by
    have hcomp : univ.filter (fun k ↦ ¬(k ∈ S_acc)) = S_accᶜ :=
      ext fun _ ↦ by simp only [mem_filter, mem_univ, true_and, mem_compl]
    rw [norm_projOutcomes_sq, hcomp, measureProb_compl, norm_runValue, hψ₀, one_pow]
  have hsplit_final :
      rectAdvForm Γ (deltaVec μ) (deltaVec ν)
        (fun x ↦ runValue step U ψ₀ x T) (fun y ↦ runValue step U ψ₀ y T) =
      rectAdvForm Γ (deltaVec μ) (deltaVec ν) αs αs +
        rectAdvForm Γ (deltaVec μ) (deltaVec ν) βs βs := by
    simp only [rectAdvForm, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    have hx : runValue step U ψ₀ x T = αs x + βs x :=
      (projOutcomes_add_projOutcomes_not (· ∈ S_acc) _).symm
    have hy : runValue step U ψ₀ y T = αs y + βs y :=
      (projOutcomes_add_projOutcomes_not (· ∈ S_acc) _).symm
    have hαβ : inner ℂ (αs x) (βs y) = 0 :=
      inner_projOutcomes_eq_zero _ _ (fun _ ⟨h1, h2⟩ ↦ h2 h1) _ _
    have hβα : inner ℂ (βs x) (αs y) = 0 :=
      inner_projOutcomes_eq_zero _ _ (fun _ ⟨h1, h2⟩ ↦ h1 h2) _ _
    rw [hx, hy, inner_add_left, inner_add_right, inner_add_right, hαβ, hβα, add_zero, zero_add,
      map_add]
    ring
  have hsum_uα : ∑ x, ((deltaVec μ).ofLp x * ‖αs x‖) ^ 2 = sμ := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, deltaVec_apply, Real.sq_sqrt (hμ.1 x), hα_sq x]
  have hsum_vα : ∑ y, ((deltaVec ν).ofLp y * ‖αs y‖) ^ 2 = sν := by
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_pow, deltaVec_apply, Real.sq_sqrt (hν.1 y), hα_sq y]
  have hsum_uβ : ∑ x, ((deltaVec μ).ofLp x * ‖βs x‖) ^ 2 = 1 - sμ := by
    calc ∑ x, ((deltaVec μ).ofLp x * ‖βs x‖) ^ 2
        = ∑ x, (μ x - μ x * measureProb (runValue step U ψ₀ x T) S_acc) :=
            sum_congr rfl fun x _ ↦ by
              rw [mul_pow, deltaVec_apply, Real.sq_sqrt (hμ.1 x), hβ_sq x]; ring
      _ = ∑ x, μ x - sμ := sum_sub_distrib _ _
      _ = 1 - sμ := by rw [hμ.2]
  have hsum_vβ : ∑ y, ((deltaVec ν).ofLp y * ‖βs y‖) ^ 2 = 1 - sν := by
    calc ∑ y, ((deltaVec ν).ofLp y * ‖βs y‖) ^ 2
        = ∑ y, (ν y - ν y * measureProb (runValue step U ψ₀ y T) S_acc) :=
            sum_congr rfl fun y _ ↦ by
              rw [mul_pow, deltaVec_apply, Real.sq_sqrt (hν.1 y), hβ_sq y]; ring
      _ = ∑ y, ν y - sν := sum_sub_distrib _ _
      _ = 1 - sν := by rw [hν.2]
  have hsμ0 : 0 ≤ sμ := sum_nonneg fun x _ ↦ mul_nonneg (hμ.1 x) (measureProb_nonneg _ _)
  have hsμ1 : 0 ≤ 1 - sμ := hsum_uβ ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfinal :
      |rectAdvForm Γ (deltaVec μ) (deltaVec ν)
        (fun x ↦ runValue step U ψ₀ x T) (fun y ↦ runValue step U ψ₀ y T)| ≤
        tau sμ sν * ‖Γ‖ := by
    rw [hsplit_final]
    have hA := abs_sum_mul_re_inner_le_rect Γ (deltaVec μ) (deltaVec ν) αs αs
    have hB := abs_sum_mul_re_inner_le_rect Γ (deltaVec μ) (deltaVec ν) βs βs
    rw [hsum_uα, hsum_vα] at hA
    rw [hsum_uβ, hsum_vβ] at hB
    calc |rectAdvForm Γ (deltaVec μ) (deltaVec ν) αs αs +
            rectAdvForm Γ (deltaVec μ) (deltaVec ν) βs βs|
        ≤ |rectAdvForm Γ (deltaVec μ) (deltaVec ν) αs αs| +
            |rectAdvForm Γ (deltaVec μ) (deltaVec ν) βs βs| := abs_add_le _ _
      _ ≤ ‖Γ‖ * √sμ * √sν + ‖Γ‖ * √(1 - sμ) * √(1 - sν) := add_le_add hA hB
      _ = (√(sμ * sν) + √((1 - sμ) * (1 - sν))) * ‖Γ‖ := by
            rw [Real.sqrt_mul hsμ0, Real.sqrt_mul hsμ1]; ring
      _ = tau sμ sν * ‖Γ‖ := rfl
  have hstep := abs_inner_sub_rectAdvForm_le id id Γ (deltaVec μ) (deltaVec ν)
    (norm_deltaVec_of_isProbDist hμ).le (norm_deltaVec_of_isProbDist hν).le step U hψ₀ T
  dsimp only [id] at hstep
  linarith [(abs_le.mp hstep).2, (abs_le.mp hfinal).2]

/-- Boolean specialization of Theorem 5 (`thm:advDistrib`) for the standard phase-oracle model
`Cslib.Quantum.run`. -/
theorem distributional_adversary_bound_run {n : ℕ} {W : Type*} [Fintype W]
    (Γ : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    {μ ν : (Fin n → Bool) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × Bool × W)) :
    let sμ := ∑ x, μ x * measureProb (run U ψ₀ x T) S_acc
    let sν := ∑ y, ν y * measureProb (run U ψ₀ y T) S_acc
    inner ℝ (deltaVec μ) (Matrix.toEuclideanLin Γ (deltaVec ν)) - tau sμ sν * ‖Γ‖ ≤
      2 * T * maxDeltaNormBy id id Γ := by
  have h := distributional_adversary_bound Γ hμ hν phaseStep U hψ₀ T S_acc
  simpa only [runValue_phaseStep] using h

/-- Algebraic helper: `√((1 - p) q) + √(p (1 - q)) ≤ 2 √(ε (1 - ε))` for `0 ≤ p, q ≤ ε ≤ 1/2`. -/
private theorem sqrt_cross_le_two_mul_sqrt {p q ε : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpε : p ≤ ε) (hqε : q ≤ ε) (hε : 2 * ε ≤ 1) :
    √((1 - p) * q) + √(p * (1 - q)) ≤ 2 * √(ε * (1 - ε)) := by
  have h1p : 0 ≤ 1 - p := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hε0 : 0 ≤ ε := hp0.trans hpε
  have hε1 : 0 ≤ 1 - ε := by linarith
  have hquad {x : ℝ} (hx0 : 0 ≤ x) (hxε : x ≤ ε) : x * (1 - x) ≤ ε * (1 - ε) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxε) (by linarith : 0 ≤ 1 - ε - x)]
  have hprod : √((1 - p) * q) * √(p * (1 - q)) ≤ ε * (1 - ε) := by
    rw [← Real.sqrt_mul (mul_nonneg h1p hq0)]
    exact (Real.sqrt_le_sqrt <|
      (mul_le_mul (hquad hp0 hpε) (hquad hq0 hqε) (mul_nonneg hq0 h1q)
        (mul_nonneg hε0 hε1)).trans_eq' (by ring)).trans_eq
      (Real.sqrt_mul_self (mul_nonneg hε0 hε1))
  have hlin : (1 - p) * q + p * (1 - q) ≤ 2 * (ε * (1 - ε)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpε) (by linarith : 0 ≤ 1 - 2 * q),
      mul_nonneg (sub_nonneg.mpr hqε) (by linarith : 0 ≤ 1 - 2 * ε)]
  have hsq : (√((1 - p) * q) + √(p * (1 - q))) ^ 2 ≤ (2 * √(ε * (1 - ε))) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (mul_nonneg h1p hq0), Real.sq_sqrt (mul_nonneg hp0 h1q),
      mul_pow, Real.sq_sqrt (mul_nonneg hε0 hε1)]
    linarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-- **Theorem 3 (`thm:adv`)**: negative-weight adversary bound for a rectangular `X × Y` real
matrix `Γ` on inputs in `[q]^n` and any `T`-query quantum value-query algorithm distinguishing `X`
from `Y` with error at most `ε ≤ 1/2`:
`(1 - 2 √(ε (1 - ε))) ‖Γ‖ ≤ 2 T max_j ‖Γ ∘ Δ_j‖`. -/
theorem general_adversary_bound {n : ℕ} {α V W : Type*}
    [DecidableEq α] [Fintype V] [Fintype W]
    {X Y : Finset (Fin n → α)} (Γ : Matrix X Y ℝ)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × V × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (hX : ∀ x ∈ X, 1 - ε ≤ measureProb (runValue step U ψ₀ x T) S_acc)
    (hY : ∀ y ∈ Y, measureProb (runValue step U ψ₀ y T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * ‖Γ‖ ≤ 2 * T * maxDeltaNormBy Subtype.val Subtype.val Γ := by
  classical
  have hC : 0 ≤ 2 * √(ε * (1 - ε)) * ‖Γ‖ + 2 * T * maxDeltaNormBy Subtype.val Subtype.val Γ := by
    have := maxDeltaNormBy_nonneg (Subtype.val : X → Fin n → α) (Subtype.val : Y → Fin n → α) Γ
    positivity
  have hop := opNorm_le_of_inner Γ hC fun u v hu hv ↦ ?_
  · rw [sub_mul, one_mul]
    linarith
  let αX : X → ValueState (Fin n) V W :=
    fun x ↦ projOutcomes (· ∈ S_acc) (runValue step U ψ₀ x.1 T)
  let βX : X → ValueState (Fin n) V W :=
    fun x ↦ projOutcomes (fun k ↦ ¬(k ∈ S_acc)) (runValue step U ψ₀ x.1 T)
  let αY : Y → ValueState (Fin n) V W :=
    fun y ↦ projOutcomes (· ∈ S_acc) (runValue step U ψ₀ y.1 T)
  let βY : Y → ValueState (Fin n) V W :=
    fun y ↦ projOutcomes (fun k ↦ ¬(k ∈ S_acc)) (runValue step U ψ₀ y.1 T)
  have hαX_sq (x : X) : ‖αX x‖ ^ 2 = measureProb (runValue step U ψ₀ x.1 T) S_acc :=
    norm_projOutcomes_sq_mem S_acc _
  have hαY_sq (y : Y) : ‖αY y‖ ^ 2 = measureProb (runValue step U ψ₀ y.1 T) S_acc :=
    norm_projOutcomes_sq_mem S_acc _
  have hcomp : univ.filter (fun k : Fin n × V × W ↦ ¬(k ∈ S_acc)) = S_accᶜ :=
    ext fun _ ↦ by simp only [mem_filter, mem_univ, true_and, mem_compl]
  have hβX_sq (x : X) : ‖βX x‖ ^ 2 = 1 - measureProb (runValue step U ψ₀ x.1 T) S_acc := by
    rw [norm_projOutcomes_sq, hcomp, measureProb_compl, norm_runValue, hψ₀, one_pow]
  have hβY_sq (y : Y) : ‖βY y‖ ^ 2 = 1 - measureProb (runValue step U ψ₀ y.1 T) S_acc := by
    rw [norm_projOutcomes_sq, hcomp, measureProb_compl, norm_runValue, hψ₀, one_pow]
  set p := ∑ x : X, (u.ofLp x * ‖βX x‖) ^ 2
  set q := ∑ y : Y, (v.ofLp y * ‖αY y‖) ^ 2
  have hu1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).mp hu
  have hv1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).mp hv
  have hp0 : 0 ≤ p := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq0 : 0 ≤ q := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpε : p ≤ ε := by
    calc p = ∑ x : X, u.ofLp x ^ 2 * ‖βX x‖ ^ 2 :=
            sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
      _ ≤ ∑ x : X, u.ofLp x ^ 2 * ε := sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (by rw [hβX_sq]; linarith [hX x.1 x.2]) (sq_nonneg _)
      _ = (∑ x : X, u.ofLp x ^ 2) * ε := (sum_mul _ _ _).symm
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hu1 hε0
      _ = ε := one_mul ε
  have hqε : q ≤ ε := by
    calc q = ∑ y : Y, v.ofLp y ^ 2 * ‖αY y‖ ^ 2 :=
            sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
      _ ≤ ∑ y : Y, v.ofLp y ^ 2 * ε := sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (by rw [hαY_sq]; exact hY y.1 y.2) (sq_nonneg _)
      _ = (∑ y : Y, v.ofLp y ^ 2) * ε := (sum_mul _ _ _).symm
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hv1 hε0
      _ = ε := one_mul ε
  have hαX_sum : ∑ x : X, (u.ofLp x * ‖αX x‖) ^ 2 ≤ 1 - p := by
    have hadd : ∑ x : X, (u.ofLp x * ‖αX x‖) ^ 2 + p = ∑ x : X, u.ofLp x ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_pow, mul_pow, hαX_sq, hβX_sq]
      ring
    linarith
  have hβY_sum : ∑ y : Y, (v.ofLp y * ‖βY y‖) ^ 2 ≤ 1 - q := by
    have hadd : q + ∑ y : Y, (v.ofLp y * ‖βY y‖) ^ 2 = ∑ y : Y, v.ofLp y ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_pow, mul_pow, hαY_sq, hβY_sq]
      ring
    linarith
  have hsplit_final :
      rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x.1 T) (fun y ↦ runValue step U ψ₀ y.1 T) =
        rectAdvForm Γ u v αX αY + rectAdvForm Γ u v βX βY := by
    simp only [rectAdvForm, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    have hx : runValue step U ψ₀ x.1 T = αX x + βX x :=
      (projOutcomes_add_projOutcomes_not (· ∈ S_acc) _).symm
    have hy : runValue step U ψ₀ y.1 T = αY y + βY y :=
      (projOutcomes_add_projOutcomes_not (· ∈ S_acc) _).symm
    have hαβ : inner ℂ (αX x) (βY y) = 0 :=
      inner_projOutcomes_eq_zero _ _ (fun _ ⟨h1, h2⟩ ↦ h2 h1) _ _
    have hβα : inner ℂ (βX x) (αY y) = 0 :=
      inner_projOutcomes_eq_zero _ _ (fun _ ⟨h1, h2⟩ ↦ h1 h2) _ _
    rw [hx, hy, inner_add_left, inner_add_right, inner_add_right, hαβ, hβα, add_zero, zero_add,
      map_add]
    ring
  have hfinal :
      |rectAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x.1 T)
        (fun y ↦ runValue step U ψ₀ y.1 T)| ≤ 2 * √(ε * (1 - ε)) * ‖Γ‖ := by
    rw [hsplit_final]
    have hA := (abs_sum_mul_re_inner_le_rect Γ u v αX αY).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hαX_sum) (norm_nonneg Γ))
        (Real.sqrt_nonneg _)
    have hB := (abs_sum_mul_re_inner_le_rect Γ u v βX βY).trans <|
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hβY_sum) (by positivity)
    have h1p : 0 ≤ 1 - p := by linarith
    have hcross := sqrt_cross_le_two_mul_sqrt hp0 hq0 hpε hqε hε
    calc |rectAdvForm Γ u v αX αY + rectAdvForm Γ u v βX βY|
        ≤ |rectAdvForm Γ u v αX αY| + |rectAdvForm Γ u v βX βY| := abs_add_le _ _
      _ ≤ ‖Γ‖ * √(1 - p) * √q + ‖Γ‖ * √p * √(1 - q) := add_le_add hA hB
      _ = (√((1 - p) * q) + √(p * (1 - q))) * ‖Γ‖ := by
            rw [Real.sqrt_mul h1p, Real.sqrt_mul hp0]; ring
      _ ≤ 2 * √(ε * (1 - ε)) * ‖Γ‖ := mul_le_mul_of_nonneg_right hcross (norm_nonneg Γ)
  have hstep := abs_inner_sub_rectAdvForm_le Subtype.val Subtype.val Γ u v hu hv step U hψ₀ T
  linarith [(abs_le.mp hstep).2, (abs_le.mp hfinal).2]

end QuantumAdversary

end Papers.arxiv_2301_10317
