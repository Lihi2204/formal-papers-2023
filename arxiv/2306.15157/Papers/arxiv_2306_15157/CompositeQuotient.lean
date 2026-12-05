module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Petros Maragos,
   "Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural
   Networks", arXiv:2306.15157 (v1), https://arxiv.org/abs/2306.15157v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2306_15157.ApproxDivision
public import Papers.arxiv_2306_15157.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composite Tropical Polynomials, ReLU Neural Networks, and Composite Quotient Division

Extended polyhedral Newton-polytope descriptions, ReLU and multi-class softmax network reductions,
invertible-generator order characterizations, Frank–Wolfe composite-quotient linear programming,
and closed-form box linear programming (`arXiv:2306.15157v1`), under standard Lean axioms.

## Main declarations
* `extPolyhedralSet`, `newtonPolytope_finsetSum_eq_extPolyhedral`,
  `newtonPolytope_finsetSup_eq_balasLift`.
* `reluTerm`, `reluSumPoly`, `reluNetEval`, `reluNetEval_eq_diff_reluSumPoly`,
  `newtonPolytope_reluTerm`, `newtonPolytope_reluSumPoly`,
  `mem_newtonQuotientSet_reluSumPoly_iff`, `softmax`, `logisticSigmoid`,
  `softmax_div_sum_pair_eq_logisticSigmoid`, `shiftedLogit`, `softmax_shiftedLogit_eq`,
  `multiClassBarWeight`, `shiftedLogit_relu_eq_sum_form`.
* `newtonPolytope_reluSumPoly_subset_iff`, `enf_reluSumPoly_col`, `eval_reluSumPoly_le_iff`,
  `CompositeQuotientFeasible`, `CompositeQuotientFeasible.convex_combo`, `simplexOpt`,
  `prob5OptSlope`, `prob5Objective_le_prob5Opt`, `evalReal_reluSumPoly_single_zero`,
  `mem_newtonQuotientSet_reluSumPoly_single_zero`, `dotProduct_le_sum_mul_max_zero`,
  `isSampleFeasibleTerm_reluSumPoly_single_zero`, `boxOptSlope`, `dotProduct_le_boxOptSlope`,
  `evalReal_reluTerm_boxOptSlope_le`, `isSampleFeasibleTerm_boxOptSlope`.

## Source correspondence
* Subsection VI-B: `\label{Newt_component}`, Minkowski sum & Balas lift.
* Subsection VI-C: Examples 3–5.
* Subsection VI-D & Appendix:
  Lemma 1, Proposition 8, and Subsection VI-E.
-/
public section
open scoped Matrix Pointwise
namespace Papers.arxiv_2306_15157

/-! ### 1. Extended Polyhedral Descriptions of Composite Newton Polytopes (Subsection VI-B) -/
/-- Extended polyhedral description `{a ∈ ℝ^n | ∃ α ∈ ℝ^m, A *ᵥ α ≤ β ∧ F *ᵥ α = a}`. -/
def extPolyhedralSet {n m l : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin l) (Fin m) ℝ) (β : Fin l → ℝ) : Set (Fin n → ℝ) :=
  {a : Fin n → ℝ | ∃ α : Fin m → ℝ, A *ᵥ α ≤ β ∧ F *ᵥ α = a}
theorem extPolyhedralSet_def {n m l : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin l) (Fin m) ℝ) (β : Fin l → ℝ) :
    extPolyhedralSet F A β = {a : Fin n → ℝ | ∃ α : Fin m → ℝ, A *ᵥ α ≤ β ∧ F *ᵥ α = a} := (rfl)
@[simp] theorem mem_extPolyhedralSet_iff {n m l : ℕ} {F : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin l) (Fin m) ℝ} {β : Fin l → ℝ} {a : Fin n → ℝ} :
    a ∈ extPolyhedralSet F A β ↔ ∃ α : Fin m → ℝ, A *ᵥ α ≤ β ∧ F *ᵥ α = a := Iff.rfl
private lemma mem_finset_sum_set_iff {E ι : Type*} [AddCommMonoid E] (s : Finset ι)
    (S : ι → Set E) (a : E) :
    a ∈ ∑ ν ∈ s, S ν ↔ ∃ f : ι → E, (∀ ν ∈ s, f ν ∈ S ν) ∧ ∑ ν ∈ s, f ν = a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and]
    exact ⟨fun ha ↦ ⟨fun _ ↦ a, ha.symm⟩, fun ⟨_, ha⟩ ↦ ha.symm⟩
  | insert ν₀ s₀ hν₀ ih =>
    rw [Finset.sum_insert hν₀, Set.mem_add]
    refine ⟨?_, fun ⟨f, hf, hsum⟩ ↦ ⟨f ν₀, hf ν₀ (Finset.mem_insert_self ν₀ s₀),
      ∑ ν ∈ s₀, f ν, (ih _).mpr ⟨f, fun ν hν ↦ hf ν (Finset.mem_insert_of_mem hν), rfl⟩,
      by rw [← hsum, Finset.sum_insert hν₀]⟩⟩
    rintro ⟨x₀, hx₀, y, hy, rfl⟩; obtain ⟨g, hg, rfl⟩ := (ih y).mp hy
    refine ⟨fun ν ↦ if ν = ν₀ then x₀ else g ν, fun ν hν ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hν with rfl | hνs <;> simp [*, ne_of_mem_of_not_mem _ hν₀]
    · rw [Finset.sum_insert hν₀]; simp only [↓reduceIte]
      exact congrArg (x₀ + ·) (Finset.sum_congr rfl fun ν hν ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hν) hν₀)
/-- Minkowski-sum extended polyhedral description of `(TropPoly.finsetSum s p).newtonPolytope`. -/
theorem newtonPolytope_finsetSum_eq_extPolyhedral {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → TropPoly n) {m l : ι → ℕ} (F : ∀ ν, Matrix (Fin n) (Fin (m ν)) ℝ)
    (A : ∀ ν, Matrix (Fin (l ν)) (Fin (m ν)) ℝ) (β : ∀ ν, Fin (l ν) → ℝ)
    (hp : ∀ ν ∈ s, (p ν).newtonPolytope = extPolyhedralSet (F ν) (A ν) (β ν)) :
    (TropPoly.finsetSum s p).newtonPolytope =
      {a : Fin n → ℝ | ∃ α : ∀ ν, Fin (m ν) → ℝ,
        (∀ ν ∈ s, A ν *ᵥ α ν ≤ β ν) ∧ ∑ ν ∈ s, F ν *ᵥ α ν = a} := by
  classical
  rw [TropPoly.newtonPolytope_finsetSum]; ext a; rw [mem_finset_sum_set_iff]
  refine ⟨?_, fun ⟨α, hA, ha⟩ ↦ ⟨fun ν ↦ F ν *ᵥ α ν,
    fun ν hν ↦ (hp ν hν).symm ▸ ⟨α ν, hA ν hν, rfl⟩, ha⟩⟩
  rintro ⟨f, hf, rfl⟩
  have hex : ∀ ν, ∃ α : Fin (m ν) → ℝ, ν ∈ s → A ν *ᵥ α ≤ β ν ∧ F ν *ᵥ α = f ν := fun ν ↦
    if hν : ν ∈ s then let ⟨α₀, hA, hF⟩ := (hp ν hν ▸ hf ν hν); ⟨α₀, fun _ ↦ ⟨hA, hF⟩⟩
    else ⟨0, fun h ↦ absurd h hν⟩
  choose α hα using hex
  exact ⟨α, fun ν hν ↦ (hα ν hν).1, Finset.sum_congr rfl fun ν hν ↦ (hα ν hν).2⟩
private lemma mulVec_eq_zero_of_rec_mem_newtonPolytope {n m l : ℕ} {p : TropPoly n}
    {F : Matrix (Fin n) (Fin m) ℝ} {A : Matrix (Fin l) (Fin m) ℝ} {β : Fin l → ℝ}
    (hp : p.newtonPolytope = extPolyhedralSet F A β)
    (hne : ∃ α₀ : Fin m → ℝ, A *ᵥ α₀ ≤ β) {d : Fin m → ℝ} (hd : A *ᵥ d ≤ 0) :
    F *ᵥ d = 0 := by
  by_contra hFd_ne; obtain ⟨α₀, hα₀⟩ := hne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp
    p.isCompact_newtonPolytope.isBounded
  have hFd_pos : 0 < ‖F *ᵥ d‖ := norm_pos_iff.mpr hFd_ne
  let t : ℝ := (max R 0 + ‖F *ᵥ α₀‖ + 1) / ‖F *ᵥ d‖
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hFd_pos.le
  have hfeas : A *ᵥ (α₀ + t • d) ≤ β := fun r ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hα₀ r, mul_nonpos_of_nonneg_of_nonpos ht0 (hd r)]
  have hmem : F *ᵥ α₀ + t • (F *ᵥ d) ∈ p.newtonPolytope := by
    rw [hp, mem_extPolyhedralSet_iff]
    exact ⟨α₀ + t • d, hfeas, by rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩
  have hnorm : ‖F *ᵥ α₀ + t • (F *ᵥ d)‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hmem
  have htri : ‖t • (F *ᵥ d)‖ ≤ ‖F *ᵥ α₀ + t • (F *ᵥ d)‖ + ‖F *ᵥ α₀‖ := by
    simpa [add_comm] using norm_le_add_norm_add (t • (F *ᵥ d)) (F *ᵥ α₀)
  rw [norm_smul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hFd_pos.ne'] at htri
  linarith [le_max_left R 0]

/-- Balas extended formulation of `(TropPoly.finsetSup s p).newtonPolytope` when each lifting
polyhedron `{α | A ν *ᵥ α ≤ β ν}` is nonempty. -/
theorem newtonPolytope_finsetSup_eq_balasLift {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → TropPoly n) {m l : ι → ℕ} (F : ∀ ν, Matrix (Fin n) (Fin (m ν)) ℝ)
    (A : ∀ ν, Matrix (Fin (l ν)) (Fin (m ν)) ℝ) (β : ∀ ν, Fin (l ν) → ℝ)
    (hp : ∀ ν ∈ s, (p ν).newtonPolytope = extPolyhedralSet (F ν) (A ν) (β ν))
    (hne : ∀ ν ∈ s, ∃ α₀ : Fin (m ν) → ℝ, A ν *ᵥ α₀ ≤ β ν) :
    (TropPoly.finsetSup s p).newtonPolytope =
      {a : Fin n → ℝ | ∃ (α : ∀ ν, Fin (m ν) → ℝ) (lam : ι → ℝ),
        (∀ ν ∈ s, 0 ≤ lam ν) ∧ (∑ ν ∈ s, lam ν = 1) ∧
          (∀ ν ∈ s, A ν *ᵥ α ν ≤ lam ν • β ν) ∧ ∑ ν ∈ s, F ν *ᵥ α ν = a} := by
  classical
  rw [TropPoly.newtonPolytope_finsetSup]
  let B : Set (Fin n → ℝ) :=
    {a | ∃ (α : ∀ ν, Fin (m ν) → ℝ) (lam : ι → ℝ), (∀ ν ∈ s, 0 ≤ lam ν) ∧
      (∑ ν ∈ s, lam ν = 1) ∧ (∀ ν ∈ s, A ν *ᵥ α ν ≤ lam ν • β ν) ∧ ∑ ν ∈ s, F ν *ᵥ α ν = a}
  have hB_conv : Convex ℝ B := by
    rintro a₁ ⟨α₁, lam₁, hl₁0, hl₁1, hA₁, rfl⟩
      a₂ ⟨α₂, lam₂, hl₂0, hl₂1, hA₂, rfl⟩ c₁ c₂ hc₁ hc₂ hc
    refine ⟨fun ν ↦ c₁ • α₁ ν + c₂ • α₂ ν, fun ν ↦ c₁ * lam₁ ν + c₂ * lam₂ ν,
      fun ν hν ↦ add_nonneg (mul_nonneg hc₁ (hl₁0 ν hν)) (mul_nonneg hc₂ (hl₂0 ν hν)),
      by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hl₁1, hl₂1, mul_one, hc],
      fun ν hν r ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h₁ := mul_le_mul_of_nonneg_left (hA₁ ν hν r) hc₁
      have h₂ := mul_le_mul_of_nonneg_left (hA₂ ν hν r) hc₂
      simp only [Pi.smul_apply, smul_eq_mul] at h₁ h₂; linarith
    · simp_rw [Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  refine Set.Subset.antisymm (convexHull_min ?_ hB_conv) ?_
  · intro a ha; rcases Set.mem_iUnion₂.mp ha with ⟨ν₀, hν₀, ha₀⟩
    obtain ⟨γ₀, hγA, hγF⟩ := hp ν₀ hν₀ ▸ ha₀
    refine ⟨fun ν ↦ if h : ν = ν₀ then h.symm ▸ γ₀ else 0, fun ν ↦ if ν = ν₀ then 1 else 0,
      fun ν _ ↦ by dsimp only; split_ifs <;> norm_num,
      by simp [Finset.sum_ite_eq', hν₀], fun ν _ ↦ ?_, ?_⟩
    · by_cases h : ν = ν₀
      · subst h; simpa using hγA
      · simp [h]
    · have hsum : ∑ ν ∈ s, F ν *ᵥ (if h : ν = ν₀ then h.symm ▸ γ₀ else 0) =
          ∑ ν ∈ s, if ν = ν₀ then a else 0 := Finset.sum_congr rfl fun ν _ ↦ by
        by_cases h : ν = ν₀
        · subst h; simpa using hγF
        · simp [h]
      rw [hsum]; simp [Finset.sum_ite_eq', hν₀]
  · rintro a ⟨α, lam, hlam0, hlam1, hA, rfl⟩
    let U : Set (Fin n → ℝ) := ⋃ ν ∈ s, (p ν).newtonPolytope
    have hbase : ∀ ν, ∃ y₀ : Fin n → ℝ, ν ∈ s → y₀ ∈ U := fun ν ↦
      if hν : ν ∈ s then let ⟨α₀, hα₀⟩ := hne ν hν
        ⟨F ν *ᵥ α₀, fun _ ↦ Set.mem_iUnion₂.mpr ⟨ν, hν, (hp ν hν).symm ▸ ⟨α₀, hα₀, rfl⟩⟩⟩
      else ⟨0, fun h ↦ absurd h hν⟩
    choose y₀ hy₀ using hbase
    let y : ι → Fin n → ℝ := fun ν ↦ if lam ν = 0 then y₀ ν else (lam ν)⁻¹ • (F ν *ᵥ α ν)
    have hyU : ∀ ν ∈ s, y ν ∈ U := fun ν hν ↦ by
      dsimp only [y]; split_ifs with hz
      · exact hy₀ ν hν
      · have hpos : 0 < lam ν := lt_of_le_of_ne (hlam0 ν hν) (Ne.symm hz)
        refine Set.mem_iUnion₂.mpr ⟨ν, hν, (hp ν hν).symm ▸ ⟨(lam ν)⁻¹ • α ν, fun r ↦ ?_,
          by rw [Matrix.mulVec_smul]⟩⟩
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hAr := mul_le_mul_of_nonneg_left (hA ν hν r) (inv_nonneg.mpr hpos.le)
        simp only [Pi.smul_apply, smul_eq_mul] at hAr
        rwa [← mul_assoc, inv_mul_cancel₀ hz, one_mul] at hAr
    have hsmul : ∀ ν ∈ s, lam ν • y ν = F ν *ᵥ α ν := fun ν hν ↦ by
      dsimp only [y]; split_ifs with hz
      · rw [hz, zero_smul,
          mulVec_eq_zero_of_rec_mem_newtonPolytope (hp ν hν) (hne ν hν)
            (by simpa [hz] using hA ν hν)]
      · rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    simpa [Finset.centerMass, hlam1, inv_one, one_smul, Finset.sum_congr rfl hsmul] using
      s.centerMass_mem_convexHull hlam0 (by linarith) hyU

/-! ### 2. ReLU Neural Networks and Softmax Reductions (Subsection VI-C, Examples 3–5) -/

/-- Tropical polynomial representing a single ReLU unit `x ↦ max(aᵀ x + b, 0)`. -/
@[expose] def reluTerm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : TropPoly n :=
  (TropPoly.monomial a b).sup (TropPoly.zeroConst n)
theorem reluTerm_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    reluTerm a b = (TropPoly.monomial a b).sup (TropPoly.zeroConst n) := (rfl)
@[simp] theorem reluTerm_numTerms {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (reluTerm a b).numTerms = 2 := (rfl)
theorem reluTerm_numTerms_pos {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    0 < (reluTerm a b).numTerms := Nat.zero_lt_two
@[simp] theorem eval_reluTerm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    (reluTerm a b).eval x = ((max (dotProduct a x + b) 0 : ℝ) : WithBot ℝ) := by
  rw [reluTerm_def, TropPoly.eval_sup, TropPoly.eval_monomial, TropPoly.eval_zeroConst,
    WithBot.coe_max]
@[simp] theorem evalReal_reluTerm {n : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (hp : 0 < (reluTerm a b).numTerms) (x : Fin n → ℝ) :
    (reluTerm a b).evalReal hp x = max (dotProduct a x + b) 0 :=
  WithBot.coe_inj.mp (by rw [TropPoly.coe_evalReal, eval_reluTerm])
/-- Composite tropical polynomial `x ↦ ∑_{i=1}^m max(a_iᵀ x + b_i, 0)`. -/
noncomputable def reluSumPoly {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : TropPoly n :=
  TropPoly.finsetSum Finset.univ fun i ↦ reluTerm (a i) (b i)
theorem reluSumPoly_def {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    reluSumPoly a b = TropPoly.finsetSum Finset.univ fun i ↦ reluTerm (a i) (b i) := (rfl)
private lemma coe_WithBot_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ((f i : ℝ) : WithBot ℝ)) = ((∑ i ∈ s, f i : ℝ) : WithBot ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s₀ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, WithBot.coe_add]
@[simp] theorem eval_reluSumPoly {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    (reluSumPoly a b).eval x =
      ((∑ i : Fin m, max (dotProduct (a i) x + b i) 0 : ℝ) : WithBot ℝ) := by
  rw [reluSumPoly_def, TropPoly.eval_finsetSum]
  simp_rw [eval_reluTerm]; exact coe_WithBot_sum Finset.univ _
theorem reluSumPoly_numTerms_pos {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    0 < (reluSumPoly a b).numTerms :=
  Nat.pos_of_ne_zero fun h0 ↦
    WithBot.coe_ne_bot (eval_reluSumPoly a b 0 ▸ TropPoly.eval_eq_bot_iff.mpr h0)
@[simp] theorem evalReal_reluSumPoly {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (hp : 0 < (reluSumPoly a b).numTerms) (x : Fin n → ℝ) :
    (reluSumPoly a b).evalReal hp x = ∑ i : Fin m, max (dotProduct (a i) x + b i) 0 :=
  WithBot.coe_inj.mp (by rw [TropPoly.coe_evalReal, eval_reluSumPoly])
/-- Evaluation of a single-hidden-layer ReLU neural network. -/
def reluNetEval {n N : ℕ} (w1 : Fin N → Fin n → ℝ) (b1 w2 : Fin N → ℝ) (b2 : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (∑ ν : Fin N, w2 ν * max (dotProduct (w1 ν) x + b1 ν) 0) + b2
@[simp] theorem reluNetEval_apply {n N : ℕ} (w1 : Fin N → Fin n → ℝ) (b1 w2 : Fin N → ℝ)
    (b2 : ℝ) (x : Fin n → ℝ) :
    reluNetEval w1 b1 w2 b2 x =
      (∑ ν : Fin N, w2 ν * max (dotProduct (w1 ν) x + b1 ν) 0) + b2 := (rfl)
/-- Positive-weight composite tropical polynomial component of a ReLU network. -/
@[expose] noncomputable def reluNetPosPoly {n N : ℕ} (w1 : Fin N → Fin n → ℝ)
    (b1 w2 : Fin N → ℝ) : TropPoly n :=
  reluSumPoly (fun ν ↦ max (w2 ν) 0 • w1 ν) (fun ν ↦ max (w2 ν) 0 * b1 ν)
/-- Negative-weight composite tropical polynomial component of a ReLU network. -/
@[expose] noncomputable def reluNetNegPoly {n N : ℕ} (w1 : Fin N → Fin n → ℝ)
    (b1 w2 : Fin N → ℝ) : TropPoly n :=
  reluSumPoly (fun ν ↦ max (-w2 ν) 0 • w1 ν) (fun ν ↦ max (-w2 ν) 0 * b1 ν)
private lemma mul_max_zero_of_nonneg {c u : ℝ} (hc : 0 ≤ c) : c * max u 0 = max (c * u) 0 := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu, max_eq_left (mul_nonneg hc hu)]
  · rw [max_eq_right hu, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hu)]
private lemma self_eq_max_sub_max_neg (u : ℝ) : u = max u 0 - max (-u) 0 := by
  rcases le_total 0 u with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
/-- Every single-hidden-layer ReLU network decomposes as the difference of two composite tropical
polynomials plus its output bias. -/
theorem reluNetEval_eq_diff_reluSumPoly {n N : ℕ} (w1 : Fin N → Fin n → ℝ) (b1 w2 : Fin N → ℝ)
    (b2 : ℝ) (x : Fin n → ℝ) :
    reluNetEval w1 b1 w2 b2 x =
      (reluNetPosPoly w1 b1 w2).evalReal (reluSumPoly_numTerms_pos _ _) x -
        (reluNetNegPoly w1 b1 w2).evalReal (reluSumPoly_numTerms_pos _ _) x + b2 := by
  dsimp only [reluNetPosPoly, reluNetNegPoly]
  rw [reluNetEval_apply, evalReal_reluSumPoly, evalReal_reluSumPoly, ← Finset.sum_sub_distrib]
  refine congrArg (· + b2) (Finset.sum_congr rfl fun ν _ ↦ ?_)
  simp only [smul_dotProduct, smul_eq_mul, ← mul_add,
    ← mul_max_zero_of_nonneg (le_max_right (w2 ν) 0),
    ← mul_max_zero_of_nonneg (le_max_right (-w2 ν) 0), ← sub_mul, ← self_eq_max_sub_max_neg]

/-- The Newton polytope of `reluTerm a b` is the closed line segment `segment ℝ 0 a`. -/
theorem newtonPolytope_reluTerm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (reluTerm a b).newtonPolytope = segment ℝ 0 a := by
  rw [reluTerm_def, TropPoly.newtonPolytope_sup, TropPoly.newtonPolytope_monomial,
    TropPoly.zeroConst_def, TropPoly.const_def, TropPoly.newtonPolytope_monomial,
    Set.union_comm, Set.singleton_union, convexHull_pair]
/-- Extended-formulation description `{α • a | α ∈ [0, 1]}` of `(reluTerm a b).newtonPolytope`. -/
theorem newtonPolytope_reluTerm_eq_Icc_smul {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (reluTerm a b).newtonPolytope = {v : Fin n → ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, α • a = v} := by
  rw [newtonPolytope_reluTerm, segment_eq_image]; ext v; simp

private lemma extNewtonPolytope_reluTerm {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (reluTerm a b).extNewtonPolytope =
      {q : (Fin n → ℝ) × ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, (α • a, α * b) = q} := by
  rw [reluTerm_def, TropPoly.extNewtonPolytope_sup, TropPoly.extNewtonPolytope_monomial,
    TropPoly.zeroConst_def, TropPoly.const_def, TropPoly.extNewtonPolytope_monomial,
    Set.union_comm, Set.singleton_union, convexHull_pair, segment_eq_image]
  ext ⟨v, z⟩; simp [Prod.ext_iff]

/-- The Newton polytope of `reluSumPoly a b` is `Convex.zonotope Finset.univ a`. -/
theorem newtonPolytope_reluSumPoly {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    (reluSumPoly a b).newtonPolytope = Convex.zonotope Finset.univ a := by
  rw [reluSumPoly_def, TropPoly.newtonPolytope_finsetSum]
  suffices ∀ s : Finset (Fin m),
      (∑ i ∈ s, (reluTerm (a i) (b i)).newtonPolytope) = Convex.zonotope s a from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Convex.zonotope_empty]; rfl
  | insert i₀ s₀ hi₀ ih =>
    rw [Finset.sum_insert hi₀, ih, ← Finset.singleton_union,
      Convex.zonotope_union (Finset.disjoint_singleton_left.mpr hi₀),
      Convex.zonotope_singleton, newtonPolytope_reluTerm]
@[simp] theorem mem_newtonPolytope_reluSumPoly_iff {n m : ℕ} {a : Fin m → Fin n → ℝ}
    {b : Fin m → ℝ} {v : Fin n → ℝ} :
    v ∈ (reluSumPoly a b).newtonPolytope ↔
      ∃ α : Fin m → ℝ, (∀ i : Fin m, α i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin m, α i • a i = v := by
  rw [newtonPolytope_reluSumPoly, Convex.mem_zonotope_iff]; simp [Set.mem_Icc]

private lemma mem_extNewtonPolytope_reluSumPoly_iff {n m : ℕ} {a : Fin m → Fin n → ℝ}
    {b : Fin m → ℝ} {v : Fin n → ℝ} {z : ℝ} :
    (v, z) ∈ (reluSumPoly a b).extNewtonPolytope ↔
      ∃ α : Fin m → ℝ, (∀ i : Fin m, α i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ i : Fin m, α i • a i = v) ∧ ∑ i : Fin m, α i * b i = z := by
  rw [reluSumPoly_def, TropPoly.extNewtonPolytope_finsetSum, mem_finset_sum_set_iff]
  refine ⟨?_, fun ⟨α, hα, hv, hz⟩ ↦ ⟨fun i ↦ (α i • a i, α i * b i),
    fun i _ ↦ (extNewtonPolytope_reluTerm (a i) (b i)).symm ▸ ⟨α i, hα i, rfl⟩,
    by subst hv hz; ext k <;> simp [Prod.fst_sum, Prod.snd_sum]⟩⟩
  rintro ⟨f, hf, hsum⟩
  have hex : ∀ i : Fin m, ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ (α • a i, α * b i) = f i := fun i ↦ by
    have hi := hf i (Finset.mem_univ i); rwa [extNewtonPolytope_reluTerm, Set.mem_ofPred_eq] at hi
  choose α hαIcc hαeq using hex
  have h1 := congrArg Prod.fst hsum; rw [Prod.fst_sum] at h1
  have h2 := congrArg Prod.snd hsum; rw [Prod.snd_sum] at h2
  exact ⟨α, hαIcc, by simpa [← hαeq] using h1, by simpa [← hαeq] using h2⟩
/-- Zonotope characterization of membership in `newtonQuotientSet (reluSumPoly a b) d`. -/
theorem mem_newtonQuotientSet_reluSumPoly_iff {n m : ℕ} (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (d : TropPoly n) (a_hat : Fin n → ℝ) :
    a_hat ∈ newtonQuotientSet (reluSumPoly a b) d ↔
      ∃ lam : Fin d.numTerms → Fin m → ℝ, (∀ j l, lam j l ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ j : Fin d.numTerms, a_hat + d.slope j = ∑ l : Fin m, lam j l • a l := by
  rw [mem_newtonQuotientSet_iff]; simp_rw [mem_newtonPolytope_reluSumPoly_iff]
  refine ⟨fun h ↦ ?_, fun ⟨lam, hlam, hsum⟩ j ↦ ⟨lam j, hlam j, (hsum j).symm⟩⟩
  choose lam hlam hsum using h; exact ⟨lam, hlam, fun j ↦ (hsum j).symm⟩

/-- Multi-class softmax output `y_k = exp(z_k) / ∑_{k'} exp(z_{k'})` via `Finset.softmax`. -/
noncomputable def softmax {K : ℕ} (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  (Finset.univ : Finset (Fin K)).softmax z k
theorem softmax_def {K : ℕ} (z : Fin K → ℝ) :
    softmax z = (Finset.univ : Finset (Fin K)).softmax z := (rfl)
@[simp] theorem softmax_apply {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    softmax z k = Real.exp (z k) / ∑ k' : Fin K, Real.exp (z k') :=
  Finset.softmax_apply Finset.univ z k
/-- Logistic sigmoid activation `σ(u) = 1 / (1 + exp(-u))`, equal to canonical `Real.sigmoid`
(noting the `+` denominator sign required by equal-prior Bayesian conditioning of positive
exponential likelihoods, correcting the printed `-` sign in the source text). -/
noncomputable def logisticSigmoid (u : ℝ) : ℝ := Real.sigmoid u
theorem logisticSigmoid_def : logisticSigmoid = Real.sigmoid := (rfl)
@[simp] theorem logisticSigmoid_apply (u : ℝ) : logisticSigmoid u = 1 / (1 + Real.exp (-u)) := by
  rw [logisticSigmoid_def, Real.sigmoid_def, one_div]
/-- Relative binary softmax probability between `i₁` and `i₂` reduces to `logisticSigmoid`. -/
theorem softmax_div_add_eq_logisticSigmoid {K : ℕ} (z : Fin K → ℝ) (i₁ i₂ : Fin K) :
    softmax z i₁ / (softmax z i₁ + softmax z i₂) = logisticSigmoid (z i₁ - z i₂) := by
  have hS_ne : (∑ k' : Fin K, Real.exp (z k')) ≠ 0 :=
    (Finset.sum_exp_pos ⟨i₁, Finset.mem_univ i₁⟩ z).ne'
  rw [softmax_apply, softmax_apply, logisticSigmoid_apply, ← add_div,
    div_div_div_cancel_right₀ hS_ne, neg_sub, Real.exp_sub,
    one_add_div (Real.exp_pos (z i₁)).ne', div_div_eq_mul_div, one_mul, add_comm]
/-- Conditional probability of `i₁` given `{i₁, i₂}` (`i₁ ≠ i₂`) equals `logisticSigmoid`. -/
theorem softmax_div_sum_pair_eq_logisticSigmoid {K : ℕ} (z : Fin K → ℝ) {i₁ i₂ : Fin K}
    (hne : i₁ ≠ i₂) :
    softmax z i₁ / (∑ k ∈ ({i₁, i₂} : Finset (Fin K)), softmax z k) =
      logisticSigmoid (z i₁ - z i₂) := by
  rw [Finset.sum_pair hne, softmax_div_add_eq_logisticSigmoid]
/-- For linear logits `z_k = w2_kᵀ z1`, binary conditioning reduces to a single sigmoid neuron. -/
theorem softmax_linear_div_sum_pair_eq_logisticSigmoid {K N : ℕ}
    (w2 : Fin K → Fin N → ℝ) (z1 : Fin N → ℝ) {i₁ i₂ : Fin K} (hne : i₁ ≠ i₂) :
    softmax (fun k ↦ dotProduct (w2 k) z1) i₁ /
        (∑ k ∈ ({i₁, i₂} : Finset (Fin K)), softmax (fun k' ↦ dotProduct (w2 k') z1) k) =
      logisticSigmoid (dotProduct (w2 i₁ - w2 i₂) z1) := by
  rw [softmax_div_sum_pair_eq_logisticSigmoid _ hne, sub_dotProduct]

/-- Common-denominator shifted logit `z̃_k = p_pos k + (∑_{k' ≠ k} p_neg k') + b k`. -/
def shiftedLogit {K : ℕ} (p_pos p_neg b : Fin K → ℝ) (k : Fin K) : ℝ :=
  p_pos k + (∑ k' ∈ Finset.univ.erase k, p_neg k') + b k
@[simp] theorem shiftedLogit_apply {K : ℕ} (p_pos p_neg b : Fin K → ℝ) (k : Fin K) :
    shiftedLogit p_pos p_neg b k =
      p_pos k + (∑ k' ∈ Finset.univ.erase k, p_neg k') + b k := (rfl)
theorem shiftedLogit_eq_add_sum {K : ℕ} (p_pos p_neg b : Fin K → ℝ) (k : Fin K) :
    shiftedLogit p_pos p_neg b k = (p_pos k - p_neg k + b k) + ∑ k' : Fin K, p_neg k' := by
  rw [shiftedLogit_apply, ← Finset.add_sum_erase Finset.univ p_neg (Finset.mem_univ k)]; ring
/-- Softmax is invariant under replacing `p_pos k - p_neg k + b k` by `shiftedLogit`. -/
theorem softmax_shiftedLogit_eq {K : ℕ} (p_pos p_neg b : Fin K → ℝ) (k : Fin K) :
    softmax (shiftedLogit p_pos p_neg b) k =
      softmax (fun k' ↦ p_pos k' - p_neg k' + b k') k := by
  rw [softmax_def, softmax_def, funext (shiftedLogit_eq_add_sum p_pos p_neg b),
    Finset.softmax_add_const]
/-- Nonnegative effective weight `w̄_{k,i} = max(W_{k,i}, 0) + ∑_{k' ≠ k} max(-W_{k',i}, 0)`. -/
def multiClassBarWeight {K M : ℕ} (W : Fin K → Fin M → ℝ) (k : Fin K) (i : Fin M) : ℝ :=
  max (W k i) 0 + ∑ k' ∈ Finset.univ.erase k, max (-W k' i) 0
@[simp] theorem multiClassBarWeight_apply {K M : ℕ} (W : Fin K → Fin M → ℝ) (k : Fin K)
    (i : Fin M) :
    multiClassBarWeight W k i =
      max (W k i) 0 + ∑ k' ∈ Finset.univ.erase k, max (-W k' i) 0 := (rfl)
theorem multiClassBarWeight_nonneg {K M : ℕ} (W : Fin K → Fin M → ℝ) (k : Fin K) (i : Fin M) :
    0 ≤ multiClassBarWeight W k i :=
  add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
/-- Nonnegative ReLU expansion of `shiftedLogit` and softmax invariance. -/
theorem shiftedLogit_relu_eq_sum_form {K M : ℕ} (W : Fin K → Fin M → ℝ) (b : Fin K → ℝ)
    (z1 : Fin M → ℝ) (k : Fin K) :
    shiftedLogit (fun k' ↦ ∑ i : Fin M, max (W k' i) 0 * max (z1 i) 0)
        (fun k' ↦ ∑ i : Fin M, max (-W k' i) 0 * max (z1 i) 0) b k - b k =
      ∑ i : Fin M, multiClassBarWeight W k i * max (z1 i) 0 ∧
    softmax (fun k' ↦ (∑ i : Fin M, multiClassBarWeight W k' i * max (z1 i) 0) + b k') k =
      softmax (fun k' ↦ (∑ i : Fin M, W k' i * max (z1 i) 0) + b k') k := by
  let pPos : Fin K → ℝ := fun j ↦ ∑ i : Fin M, max (W j i) 0 * max (z1 i) 0
  let pNeg : Fin K → ℝ := fun j ↦ ∑ i : Fin M, max (-W j i) 0 * max (z1 i) 0
  have hexp : ∀ k' : Fin K, shiftedLogit pPos pNeg b k' =
      (∑ i : Fin M, multiClassBarWeight W k' i * max (z1 i) 0) + b k' := fun k' ↦ by
    rw [shiftedLogit_apply, Finset.sum_comm]
    refine congrArg (· + b k') ((Finset.sum_add_distrib).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [multiClassBarWeight_apply, add_mul, Finset.sum_mul]
  refine ⟨by linarith [hexp k], ?_⟩
  rw [show (fun k' ↦ (∑ i : Fin M, multiClassBarWeight W k' i * max (z1 i) 0) + b k') =
      shiftedLogit pPos pNeg b from funext fun k' ↦ (hexp k').symm, softmax_shiftedLogit_eq]
  congr 1; ext k'; dsimp only [pPos, pNeg]; rw [← Finset.sum_sub_distrib]
  refine congrArg (· + b k') (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← sub_mul, ← self_eq_max_sub_max_neg]

/-! ### 3. Composite Quotient Division and Frank–Wolfe LP (Subsection VI-D & Appendix) -/

private lemma mulVec_eq_sum_smul_col {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (μ : Fin m → ℝ) :
    M *ᵥ μ = ∑ i : Fin m, μ i • M.col i := by
  ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
private lemma mulVec_eq_iff_eq_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) {μ v : Fin n → ℝ} : A *ᵥ μ = v ↔ μ = A⁻¹ *ᵥ v :=
  ⟨fun h ↦ h ▸ by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec],
    fun h ↦ h ▸ by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]⟩

/-- Zonotope description `{A *ᵥ μ | μ ∈ [0, 1]^n}` of `(reluSumPoly A.col B).newtonPolytope`. -/
theorem newtonPolytope_reluSumPoly_col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) :
    (reluSumPoly A.col B).newtonPolytope =
      {v : Fin n → ℝ | ∃ μ ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), A *ᵥ μ = v} := by
  ext v; simp only [mem_newtonPolytope_reluSumPoly_iff, Set.mem_ofPred_eq, Set.mem_pi,
    Set.mem_univ, forall_true_left, mulVec_eq_sum_smul_col]
/-- Zonotope description `{∑ i, λ_i • â_i | λ ∈ [0, 1]^{mq}}` of
`(reluSumPoly a_hat b_hat).newtonPolytope`. -/
theorem newtonPolytope_reluSumPoly_pi {n mq : ℕ} (a_hat : Fin mq → Fin n → ℝ)
    (b_hat : Fin mq → ℝ) :
    (reluSumPoly a_hat b_hat).newtonPolytope =
      {v : Fin n → ℝ | ∃ lam ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        ∑ i : Fin mq, lam i • a_hat i = v} := by
  ext v; simp only [mem_newtonPolytope_reluSumPoly_iff, Set.mem_ofPred_eq, Set.mem_pi,
    Set.mem_univ, forall_true_left]
private lemma mem_newtonPolytope_reluSumPoly_col_iff_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) {B v : Fin n → ℝ} :
    v ∈ (reluSumPoly A.col B).newtonPolytope ↔ 0 ≤ A⁻¹ *ᵥ v ∧ A⁻¹ *ᵥ v ≤ fun _ ↦ (1 : ℝ) := by
  rw [newtonPolytope_reluSumPoly_col]
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left,
    mulVec_eq_iff_eq_inv_mulVec hA]
  exact ⟨fun ⟨μ, hμ, h⟩ ↦ h ▸ ⟨fun k ↦ (hμ k).1, fun k ↦ (hμ k).2⟩,
    fun ⟨h0, h1⟩ ↦ ⟨A⁻¹ *ᵥ v, fun k ↦ ⟨h0 k, h1 k⟩, rfl⟩⟩

/-- Linear-inequality characterization of zonotope Newton-polytope inclusion
`(reluSumPoly a_hat b_hat).newtonPolytope ⊆ (reluSumPoly A.col B).newtonPolytope`. -/
theorem newtonPolytope_reluSumPoly_subset_iff {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) (B : Fin n → ℝ) (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ) :
    (reluSumPoly a_hat b_hat).newtonPolytope ⊆ (reluSumPoly A.col B).newtonPolytope ↔
      (∀ i : Fin mq, 0 ≤ A⁻¹ *ᵥ a_hat i) ∧ A⁻¹ *ᵥ (∑ i : Fin mq, a_hat i) ≤ fun _ ↦ (1 : ℝ) := by
  constructor
  · intro hsub; refine ⟨fun i₀ ↦ ?_, ?_⟩
    · have hmem : a_hat i₀ ∈ (reluSumPoly a_hat b_hat).newtonPolytope :=
        mem_newtonPolytope_reluSumPoly_iff.mpr ⟨Pi.single i₀ 1,
          fun j ↦ by by_cases hj : j = i₀ <;> simp [hj], by simp [Pi.single_apply]⟩
      exact ((mem_newtonPolytope_reluSumPoly_col_iff_inv hA).mp (hsub hmem)).1
    · have hmem : (∑ i : Fin mq, a_hat i) ∈ (reluSumPoly a_hat b_hat).newtonPolytope :=
        mem_newtonPolytope_reluSumPoly_iff.mpr ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp⟩
      exact ((mem_newtonPolytope_reluSumPoly_col_iff_inv hA).mp (hsub hmem)).2
  · rintro ⟨hnonneg, hsum_le⟩ v hv
    obtain ⟨lam, hlam, rfl⟩ := mem_newtonPolytope_reluSumPoly_iff.mp hv
    rw [mem_newtonPolytope_reluSumPoly_col_iff_inv hA, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    refine ⟨fun k ↦ by rw [Finset.sum_apply]; exact
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i).1 (hnonneg i k), fun k ↦ ?_⟩
    rw [Finset.sum_apply]
    have hle1 : ∑ i : Fin mq, lam i * (A⁻¹ *ᵥ a_hat i) k ≤ ∑ i : Fin mq, (A⁻¹ *ᵥ a_hat i) k :=
      Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_right (hlam i).2 (hnonneg i k)).trans_eq (one_mul _)
    have hsum_k : (∑ i : Fin mq, (A⁻¹ *ᵥ a_hat i) k) = (A⁻¹ *ᵥ ∑ i : Fin mq, a_hat i) k := by
      rw [Matrix.mulVec_sum, Finset.sum_apply]
    exact hle1.trans (hsum_k.trans_le (hsum_le k))
/-- Explicit Extended Newton Function formula for `reluSumPoly A.col B` when `IsUnit A.det`. -/
theorem enf_reluSumPoly_col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (B v : Fin n → ℝ) :
    (reluSumPoly A.col B).enf v =
      @ite EReal (v ∈ (reluSumPoly A.col B).newtonPolytope) (Classical.propDecidable _)
        ((dotProduct B (A⁻¹ *ᵥ v) : ℝ) : EReal) ⊥ := by
  split_ifs with hv
  · rw [TropPoly.enf_def]
    have hset : {z : ℝ | (v, z) ∈ (reluSumPoly A.col B).extNewtonPolytope} =
        {dotProduct B (A⁻¹ *ᵥ v)} := by
      ext z; rw [Set.mem_ofPred_eq, mem_extNewtonPolytope_reluSumPoly_iff, Set.mem_singleton_iff]
      simp_rw [← mulVec_eq_sum_smul_col A, mulVec_eq_iff_eq_inv_mulVec hA]
      obtain ⟨h0, h1⟩ := (mem_newtonPolytope_reluSumPoly_col_iff_inv hA).mp hv
      exact ⟨fun ⟨_, _, hμ, hz⟩ ↦ hz.symm.trans (hμ ▸ dotProduct_comm _ B),
        fun hz ↦ ⟨A⁻¹ *ᵥ v, fun k ↦ ⟨h0 k, h1 k⟩, rfl,
          (dotProduct_comm (A⁻¹ *ᵥ v) B).trans hz.symm⟩⟩
    rw [hset, Set.image_singleton, sSup_singleton]
  · exact TropPoly.enf_eq_bot_iff.mpr hv
/-- Feasibility predicate for the linear inequalities characterizing `q ≤ p`. -/
@[expose] def CompositeQuotientFeasible {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ) (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ) : Prop :=
  (∀ i : Fin mq, 0 ≤ A⁻¹ *ᵥ a_hat i) ∧ (A⁻¹ *ᵥ (∑ i : Fin mq, a_hat i) ≤ fun _ ↦ (1 : ℝ)) ∧
    (∀ i : Fin mq, b_hat i ≤ dotProduct B (A⁻¹ *ᵥ a_hat i))
/-- Exact linear-inequality characterization of pointwise tropical dominance
`∀ x, (reluSumPoly a_hat b_hat).eval x ≤ (reluSumPoly A.col B).eval x` when `IsUnit A.det`. -/
theorem eval_reluSumPoly_le_iff {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (B : Fin n → ℝ) (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ) :
    (∀ x : Fin n → ℝ, (reluSumPoly a_hat b_hat).eval x ≤ (reluSumPoly A.col B).eval x) ↔
      (∀ i : Fin mq, 0 ≤ A⁻¹ *ᵥ a_hat i) ∧ (A⁻¹ *ᵥ (∑ i : Fin mq, a_hat i) ≤ fun _ ↦ (1 : ℝ)) ∧
        (∀ i : Fin mq, b_hat i ≤ dotProduct B (A⁻¹ *ᵥ a_hat i)) := by
  classical
  rw [TropPoly.eval_le_iff_enf_le]; constructor
  · intro henf
    have hsub : (reluSumPoly a_hat b_hat).newtonPolytope ⊆
        (reluSumPoly A.col B).newtonPolytope := fun v hv ↦ by
      by_contra hv_not; exact TropPoly.enf_eq_bot_iff.mp
        (le_bot_iff.mp ((henf v).trans_eq (TropPoly.enf_eq_bot_iff.mpr hv_not))) hv
    obtain ⟨h0, h1⟩ := (newtonPolytope_reluSumPoly_subset_iff A hA B a_hat b_hat).mp hsub
    refine ⟨h0, h1, fun i₀ ↦ ?_⟩
    have hext : (a_hat i₀, b_hat i₀) ∈ (reluSumPoly a_hat b_hat).extNewtonPolytope :=
      mem_extNewtonPolytope_reluSumPoly_iff.mpr ⟨Pi.single i₀ 1,
        fun j ↦ by by_cases hj : j = i₀ <;> simp [hj],
        by simp [Pi.single_apply], by simp [Pi.single_apply]⟩
    have ha_mem : a_hat i₀ ∈ (reluSumPoly A.col B).newtonPolytope :=
      hsub (TropPoly.mem_newtonPolytope_iff_exists_extNewtonPolytope.mpr ⟨b_hat i₀, hext⟩)
    have hle := (TropPoly.coe_le_enf_of_mem_extNewtonPolytope hext).trans (henf (a_hat i₀))
    rw [enf_reluSumPoly_col A hA B (a_hat i₀)] at hle; simpa [ha_mem] using hle
  · rintro ⟨h0, h1, hb⟩ v
    have hsub := (newtonPolytope_reluSumPoly_subset_iff A hA B a_hat b_hat).mpr ⟨h0, h1⟩
    by_cases hv : v ∈ (reluSumPoly a_hat b_hat).newtonPolytope
    · rw [enf_reluSumPoly_col A hA B v]; simp only [hsub hv, ↓reduceIte, TropPoly.enf_def]
      refine sSup_le ?_; rintro _ ⟨z, hz, rfl⟩
      obtain ⟨lam, hlam, rfl, rfl⟩ := mem_extNewtonPolytope_reluSumPoly_iff.mp hz
      rw [EReal.coe_le_coe_iff]
      calc ∑ i : Fin mq, lam i * b_hat i
          ≤ ∑ i : Fin mq, lam i * dotProduct B (A⁻¹ *ᵥ a_hat i) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i) (hlam i).1
        _ = dotProduct B (A⁻¹ *ᵥ ∑ i : Fin mq, lam i • a_hat i) := by
            rw [Matrix.mulVec_sum, dotProduct_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    · rw [TropPoly.enf_eq_bot_iff.mpr hv]; exact bot_le
/-- Phase-1 active-region indicator `y_{i,j} = 1` if `a_hat_iᵀ x^j + b_hat_i ≥ 0` else `0`. -/
noncomputable def phase1Indicator {n mq N : ℕ} (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ)
    (xSample : Fin N → Fin n → ℝ) (i : Fin mq) (j : Fin N) : ℝ :=
  @ite ℝ (0 ≤ dotProduct (a_hat i) (xSample j) + b_hat i) (Classical.propDecidable _) 1 0
/-- Phase-1 slope objective coefficients `c_{1,i} = ∑_j y_{i,j} x^j`. -/
noncomputable def phase1C1 {n mq N : ℕ} (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ)
    (xSample : Fin N → Fin n → ℝ) (i : Fin mq) : Fin n → ℝ :=
  ∑ j : Fin N, phase1Indicator a_hat b_hat xSample i j • xSample j
/-- Phase-1 intercept objective coefficients `c_{2,i} = ∑_j y_{i,j}`. -/
noncomputable def phase1C2 {n mq N : ℕ} (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ)
    (xSample : Fin N → Fin n → ℝ) (i : Fin mq) : ℝ :=
  ∑ j : Fin N, phase1Indicator a_hat b_hat xSample i j
theorem phase1C2_nonneg {n mq N : ℕ} (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ)
    (xSample : Fin N → Fin n → ℝ) (i : Fin mq) : 0 ≤ phase1C2 a_hat b_hat xSample i :=
  Finset.sum_nonneg fun _ _ ↦ by dsimp only [phase1Indicator]; split_ifs <;> norm_num
/-- Linear objective `(∑_i c_{1,i}ᵀ â_i) + (∑_i c_{2,i} b̂_i)` of the Phase-2 subproblem. -/
def prob5Objective {n mq : ℕ} (c1 : Fin mq → Fin n → ℝ) (c2 : Fin mq → ℝ)
    (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ) : ℝ :=
  (∑ i : Fin mq, dotProduct (c1 i) (a_hat i)) + ∑ i : Fin mq, c2 i * b_hat i
@[simp] theorem prob5Objective_apply {n mq : ℕ} (c1 : Fin mq → Fin n → ℝ) (c2 : Fin mq → ℝ)
    (a_hat : Fin mq → Fin n → ℝ) (b_hat : Fin mq → ℝ) :
    prob5Objective c1 c2 a_hat b_hat =
      (∑ i : Fin mq, dotProduct (c1 i) (a_hat i)) + ∑ i : Fin mq, c2 i * b_hat i := (rfl)
/-- Phase-1 linear objective matches the sample objective at `(a_hat, b_hat)` and minorizes it. -/
theorem prob5Objective_phase1_eq_and_le {n mq N : ℕ} (a_hat : Fin mq → Fin n → ℝ)
    (b_hat : Fin mq → ℝ) (xSample : Fin N → Fin n → ℝ) :
    prob5Objective (phase1C1 a_hat b_hat xSample) (phase1C2 a_hat b_hat xSample) a_hat b_hat =
        ∑ j : Fin N, ∑ i : Fin mq, max (dotProduct (a_hat i) (xSample j) + b_hat i) 0 ∧
      ∀ (a' : Fin mq → Fin n → ℝ) (b' : Fin mq → ℝ),
        prob5Objective (phase1C1 a_hat b_hat xSample) (phase1C2 a_hat b_hat xSample) a' b' ≤
          ∑ j : Fin N, ∑ i : Fin mq, max (dotProduct (a' i) (xSample j) + b' i) 0 := by
  have hrew : ∀ (a' : Fin mq → Fin n → ℝ) (b' : Fin mq → ℝ),
      prob5Objective (phase1C1 a_hat b_hat xSample) (phase1C2 a_hat b_hat xSample) a' b' =
        ∑ j : Fin N, ∑ i : Fin mq,
          phase1Indicator a_hat b_hat xSample i j * (dotProduct (a' i) (xSample j) + b' i) := by
    intro a' b'; rw [prob5Objective_apply, ← Finset.sum_add_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [phase1C1, phase1C2]
    rw [sum_dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (xSample j) (a' i), mul_add]
  refine ⟨?_, fun a' b' ↦ ?_⟩ <;> rw [hrew]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [phase1Indicator]; split_ifs with h
    · rw [one_mul, max_eq_left h]
    · rw [zero_mul, max_eq_right (le_of_not_ge h)]
  · refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [phase1Indicator]; split_ifs with h
    · rw [one_mul]; exact le_max_left _ _
    · rw [zero_mul]; exact le_max_right _ _
/-- Frank–Wolfe convex-combination step preserves `CompositeQuotientFeasible` for `ρ ∈ (0, 1)`. -/
theorem CompositeQuotientFeasible.convex_combo {n mq : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin n → ℝ} {a_hat a_new : Fin mq → Fin n → ℝ} {b_hat b_new : Fin mq → ℝ}
    (h_old : CompositeQuotientFeasible A B a_hat b_hat)
    (h_new : CompositeQuotientFeasible A B a_new b_new) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    CompositeQuotientFeasible A B ((1 - ρ) • a_hat + ρ • a_new)
      ((1 - ρ) • b_hat + ρ • b_new) := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2.le
  have hρ0 : 0 ≤ ρ := hρ.1.le
  rcases h_old with ⟨h0_old, h1_old, hb_old⟩; rcases h_new with ⟨h0_new, h1_new, hb_new⟩
  refine ⟨fun i k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg h1ρ (h0_old i k)) (mul_nonneg hρ0 (h0_new i k))
  · have hsum : (∑ i : Fin mq, ((1 - ρ) • a_hat + ρ • a_new) i) =
        (1 - ρ) • (∑ i : Fin mq, a_hat i) + ρ • (∑ i : Fin mq, a_new i) := by
      simp [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hsum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (h1_old k) h1ρ, mul_le_mul_of_nonneg_left (h1_new k) hρ0]
  · simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb_old i) h1ρ)
      (mul_le_mul_of_nonneg_left (hb_new i) hρ0)
/-- When `IsUnit A.det`, the Frank–Wolfe convex-combination update preserves `q_updated ≤ p`. -/
theorem eval_reluSumPoly_convex_combo_le {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) (B : Fin n → ℝ) {a_hat a_new : Fin mq → Fin n → ℝ}
    {b_hat b_new : Fin mq → ℝ}
    (h_old : ∀ x : Fin n → ℝ, (reluSumPoly a_hat b_hat).eval x ≤ (reluSumPoly A.col B).eval x)
    (h_new : ∀ x : Fin n → ℝ, (reluSumPoly a_new b_new).eval x ≤ (reluSumPoly A.col B).eval x)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (x : Fin n → ℝ) :
    (reluSumPoly ((1 - ρ) • a_hat + ρ • a_new) ((1 - ρ) • b_hat + ρ • b_new)).eval x ≤
      (reluSumPoly A.col B).eval x :=
  (eval_reluSumPoly_le_iff A hA B _ _).mpr
    (CompositeQuotientFeasible.convex_combo
      ((eval_reluSumPoly_le_iff A hA B a_hat b_hat).mp h_old)
      ((eval_reluSumPoly_le_iff A hA B a_new b_new).mp h_new) hρ) x
/-- Enumeration of the `mq + 1` vertices (`0` and `Pi.single i 1`) of the sub-simplex. -/
def simplexVertex (mq : ℕ) : Fin (mq + 1) → Fin mq → ℝ :=
  Fin.cases 0 fun i ↦ Pi.single i (1 : ℝ)
/-- Analytical vertex optimizer of `w ↦ γ ⬝ᵥ w` over `{w : Fin mq → ℝ | 0 ≤ w ∧ ∑ i, w i ≤ 1}`. -/
noncomputable def simplexOpt {mq : ℕ} (γ : Fin mq → ℝ) : Fin mq → ℝ :=
  @dite (Fin mq → ℝ) (∃ i : Fin mq, 0 < γ i) (Classical.propDecidable _)
    (fun h ↦ Pi.single
      (Finset.exists_max_image Finset.univ γ ⟨h.choose, Finset.mem_univ _⟩).choose (1 : ℝ))
    (fun _ ↦ 0)
/-- `simplexOpt γ` always coincides with one of the `mq + 1` vertices `simplexVertex mq idx`. -/
theorem simplexOpt_mem_vertices {mq : ℕ} (γ : Fin mq → ℝ) :
    ∃ idx : Fin (mq + 1), simplexOpt γ = simplexVertex mq idx := by
  dsimp only [simplexOpt]; split_ifs with h
  · exact ⟨(Finset.exists_max_image Finset.univ γ ⟨h.choose, Finset.mem_univ _⟩).choose.succ, rfl⟩
  · exact ⟨0, rfl⟩
/-- `simplexOpt γ` is feasible in `{w : Fin mq → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 1}`. -/
theorem simplexOpt_feasible {mq : ℕ} (γ : Fin mq → ℝ) :
    (∀ i : Fin mq, 0 ≤ simplexOpt γ i) ∧ ∑ i : Fin mq, simplexOpt γ i ≤ 1 := by
  dsimp only [simplexOpt]; split_ifs with h
  · refine ⟨fun i ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  · exact ⟨fun _ ↦ le_rfl, by simp⟩
/-- Analytical vertex optimality on `{w : Fin mq → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 1}`. -/
theorem dotProduct_le_simplexOpt {mq : ℕ} (γ : Fin mq → ℝ) {w : Fin mq → ℝ}
    (hw0 : ∀ i : Fin mq, 0 ≤ w i) (hw1 : ∑ i : Fin mq, w i ≤ 1) :
    dotProduct γ w ≤ dotProduct γ (simplexOpt γ) := by
  dsimp only [simplexOpt]; split_ifs with h
  · let spec := Finset.exists_max_image Finset.univ γ ⟨h.choose, Finset.mem_univ _⟩
    have hmax : ∀ i : Fin mq, γ i ≤ γ spec.choose := fun i ↦
      spec.choose_spec.2 i (Finset.mem_univ i)
    have hpos : 0 ≤ γ spec.choose := (h.choose_spec.trans_le (hmax h.choose)).le
    rw [dotProduct_single, mul_one, dotProduct]
    calc ∑ i : Fin mq, γ i * w i
        ≤ ∑ i : Fin mq, γ spec.choose * w i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmax i) (hw0 i)
      _ = γ spec.choose * ∑ i : Fin mq, w i := (Finset.mul_sum _ _ _).symm
      _ ≤ γ spec.choose := (mul_le_mul_of_nonneg_left hw1 hpos).trans_eq (mul_one _)
  · push Not at h; rw [dotProduct_zero, dotProduct]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (h i) (hw0 i)
/-- Effective LP coefficient `c_{1,i}ᵀ a_k + c_{2,i} B_k` after setting `b̂_i = Bᵀ A⁻¹ â_i`. -/
def prob5EffCoeff {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ)
    (c1 : Fin mq → Fin n → ℝ) (c2 : Fin mq → ℝ) (k : Fin n) (i : Fin mq) : ℝ :=
  dotProduct (c1 i) (A.col k) + c2 i * B k
/-- Closed-form optimal slope vectors `â_i = A *ᵥ (k ↦ w_opt k i)` of the Phase-2 LP. -/
noncomputable def prob5OptSlope {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ)
    (c1 : Fin mq → Fin n → ℝ) (c2 : Fin mq → ℝ) (i : Fin mq) : Fin n → ℝ :=
  A *ᵥ fun k ↦ simplexOpt (prob5EffCoeff A B c1 c2 k) i
/-- Closed-form optimal intercepts `b̂_i = Bᵀ w_opt(·, i)` of the Phase-2 LP. -/
noncomputable def prob5OptIntercept {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ)
    (c1 : Fin mq → Fin n → ℝ) (c2 : Fin mq → ℝ) (i : Fin mq) : ℝ :=
  dotProduct B fun k ↦ simplexOpt (prob5EffCoeff A B c1 c2 k) i
/-- When `IsUnit A.det`, `(prob5OptSlope, prob5OptIntercept)` is `CompositeQuotientFeasible` with
tight intercepts `prob5OptIntercept = Bᵀ A⁻¹ prob5OptSlope`. -/
theorem compositeQuotientFeasible_prob5Opt {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) (B : Fin n → ℝ) (c1 : Fin mq → Fin n → ℝ) (c2 : Fin mq → ℝ) :
    CompositeQuotientFeasible A B (prob5OptSlope A B c1 c2) (prob5OptIntercept A B c1 c2) ∧
      ∀ i : Fin mq,
        prob5OptIntercept A B c1 c2 i = dotProduct B (A⁻¹ *ᵥ prob5OptSlope A B c1 c2 i) := by
  have hinv : ∀ i : Fin mq,
      A⁻¹ *ᵥ prob5OptSlope A B c1 c2 i = fun k ↦ simplexOpt (prob5EffCoeff A B c1 c2 k) i := by
    intro i; dsimp only [prob5OptSlope]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  refine ⟨⟨fun i k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩, fun i ↦ by rw [hinv i]; rfl⟩
  · rw [hinv i]; exact (simplexOpt_feasible (prob5EffCoeff A B c1 c2 k)).1 i
  · rw [Matrix.mulVec_sum, Finset.sum_apply]; simp_rw [hinv]
    exact (simplexOpt_feasible (prob5EffCoeff A B c1 c2 k)).2
  · rw [hinv i]; exact le_rfl
/-- Global optimality of `(prob5OptSlope, prob5OptIntercept)` for the Phase-2 LP when
`IsUnit A.det` and `0 ≤ c2`. -/
theorem prob5Objective_le_prob5Opt {n mq : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (B : Fin n → ℝ) (c1 : Fin mq → Fin n → ℝ) {c2 : Fin mq → ℝ} (hc2 : ∀ i : Fin mq, 0 ≤ c2 i)
    {a_hat : Fin mq → Fin n → ℝ} {b_hat : Fin mq → ℝ}
    (hfeas : CompositeQuotientFeasible A B a_hat b_hat) :
    prob5Objective c1 c2 a_hat b_hat ≤
      prob5Objective c1 c2 (prob5OptSlope A B c1 c2) (prob5OptIntercept A B c1 c2) := by
  rcases hfeas with ⟨h0, h1, hb⟩
  have hdec : ∀ w : Fin n → Fin mq → ℝ,
      prob5Objective c1 c2 (fun i ↦ A *ᵥ fun k ↦ w k i) (fun i ↦ dotProduct B fun k ↦ w k i) =
        ∑ k : Fin n, dotProduct (prob5EffCoeff A B c1 c2 k) (w k) := fun w ↦ by
    rw [prob5Objective_apply, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin mq,
        dotProduct (c1 i) (A *ᵥ fun k ↦ w k i) + c2 i * dotProduct B (fun k ↦ w k i) =
          ∑ k : Fin n, prob5EffCoeff A B c1 c2 k i * w k i := fun i ↦ by
      rw [mulVec_eq_sum_smul_col, dotProduct_sum, dotProduct, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [dotProduct_smul, smul_eq_mul, prob5EffCoeff]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]; rfl
  let w : Fin n → Fin mq → ℝ := fun k i ↦ (A⁻¹ *ᵥ a_hat i) k
  have ha_eq : a_hat = fun i ↦ A *ᵥ fun k ↦ w k i := funext fun i ↦ by
    change a_hat i = A *ᵥ (A⁻¹ *ᵥ a_hat i)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  calc prob5Objective c1 c2 a_hat b_hat
      ≤ prob5Objective c1 c2 a_hat (fun i ↦ dotProduct B fun k ↦ w k i) := by
        rw [prob5Objective_apply, prob5Objective_apply]; exact add_le_add le_rfl
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i) (hc2 i))
    _ = ∑ k : Fin n, dotProduct (prob5EffCoeff A B c1 c2 k) (w k) :=
        (congrArg (fun a' ↦ prob5Objective c1 c2 a' (fun i ↦ dotProduct B fun k ↦ w k i))
          ha_eq).trans (hdec w)
    _ ≤ ∑ k : Fin n,
          dotProduct (prob5EffCoeff A B c1 c2 k) (simplexOpt (prob5EffCoeff A B c1 c2 k)) := by
        refine Finset.sum_le_sum fun k _ ↦ dotProduct_le_simplexOpt _ (fun i ↦ h0 i k) ?_
        have hsum_apply : (∑ i : Fin mq, w k i) = (A⁻¹ *ᵥ ∑ i : Fin mq, a_hat i) k := by
          rw [Matrix.mulVec_sum, Finset.sum_apply]
        exact hsum_apply.trans_le (h1 k)
    _ = prob5Objective c1 c2 (prob5OptSlope A B c1 c2) (prob5OptIntercept A B c1 c2) :=
        (hdec fun k ↦ simplexOpt (prob5EffCoeff A B c1 c2 k)).symm

/-! ### 4. Vector of Composite Polynomials Box LP (Subsection VI-E) -/
/-- When `0 ≤ w_bar`, `reluSumPoly (fun i ↦ Pi.single i (w_bar i)) 0` evaluates at `z` to
`∑ i, w_bar i * max (z i) 0`. -/
theorem evalReal_reluSumPoly_single_zero {M : ℕ} {w_bar : Fin M → ℝ}
    (hw : ∀ i : Fin M, 0 ≤ w_bar i) (z : Fin M → ℝ) :
    (reluSumPoly (fun i : Fin M ↦ Pi.single i (w_bar i)) 0).evalReal
        (reluSumPoly_numTerms_pos _ _) z =
      ∑ i : Fin M, w_bar i * max (z i) 0 := by
  rw [evalReal_reluSumPoly]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : dotProduct (Pi.single i (w_bar i) : Fin M → ℝ) z = w_bar i * z i := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot, Pi.zero_apply, add_zero, mul_max_zero_of_nonneg (hw i)]
/-- Any slope `a` in the box `∏ i, [0, w_bar i]` belongs to
`newtonQuotientSet (reluSumPoly (fun i ↦ Pi.single i (w_bar i)) 0) (TropPoly.zeroConst M)`. -/
theorem mem_newtonQuotientSet_reluSumPoly_single_zero {M : ℕ} {w_bar a : Fin M → ℝ}
    (ha : ∀ i : Fin M, 0 ≤ a i ∧ a i ≤ w_bar i) :
    a ∈ newtonQuotientSet (reluSumPoly (fun i : Fin M ↦ Pi.single i (w_bar i)) 0)
      (TropPoly.zeroConst M) := by
  classical
  rw [mem_newtonQuotientSet_reluSumPoly_iff]
  refine ⟨fun _ l ↦ if w_bar l = 0 then 0 else a l / w_bar l, fun _ l ↦ ?_, fun _ ↦ ?_⟩
  · dsimp only; split_ifs with hw0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < w_bar l :=
        lt_of_le_of_ne ((ha l).1.trans (ha l).2) (Ne.symm hw0)
      exact ⟨div_nonneg (ha l).1 hpos.le, (div_le_one hpos).mpr (ha l).2⟩
  · rw [TropPoly.zeroConst_slope, add_zero]
    have hterm : ∀ l : Fin M,
        (if w_bar l = 0 then (0 : ℝ) else a l / w_bar l) • Pi.single l (w_bar l) =
          Pi.single l (a l) := fun l ↦ by
      split_ifs with hw0
      · have ha0 : a l = 0 := le_antisymm (hw0 ▸ (ha l).2) (ha l).1
        simp [hw0, ha0]
      · ext k; by_cases hk : k = l <;> simp [hk, div_mul_cancel₀ _ hw0]
    simp_rw [hterm]
    ext k; simp [Finset.sum_apply, Pi.single_apply]
/-- Any slope `a` with `0 ≤ a i ≤ w_bar i` and intercept `0` minorizes
`∑ i, w_bar i * max (z i) 0` everywhere on `ℝ^M`. -/
theorem dotProduct_le_sum_mul_max_zero {M : ℕ} {w_bar a : Fin M → ℝ}
    (ha : ∀ i : Fin M, 0 ≤ a i ∧ a i ≤ w_bar i) (z : Fin M → ℝ) :
    dotProduct a z + 0 ≤ ∑ i : Fin M, w_bar i * max (z i) 0 := by
  rw [add_zero, dotProduct]; refine Finset.sum_le_sum fun i _ ↦ ?_
  calc a i * z i ≤ a i * max (z i) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (ha i).1
    _ ≤ w_bar i * max (z i) 0 := mul_le_mul_of_nonneg_right (ha i).2 (le_max_right _ _)
/-- Both constraints of `(Prob3)` are satisfied by any `(a, 0)` with `0 ≤ a i ≤ w_bar i` when
dividing `reluSumPoly (fun i ↦ Pi.single i (w_bar i)) 0` by `TropPoly.zeroConst M`. -/
theorem isSampleFeasibleTerm_reluSumPoly_single_zero {M N : ℕ} {w_bar a : Fin M → ℝ}
    (ha : ∀ i : Fin M, 0 ≤ a i ∧ a i ≤ w_bar i) (pts : Fin N → Fin M → ℝ) :
    IsSampleFeasibleTerm (reluSumPoly (fun i : Fin M ↦ Pi.single i (w_bar i)) 0)
      (TropPoly.zeroConst M) (reluSumPoly_numTerms_pos _ _)
      ((TropPoly.zeroConst_numTerms M).symm ▸ Nat.zero_lt_one) pts a 0 := by
  have hw : ∀ i : Fin M, 0 ≤ w_bar i := fun i ↦ (ha i).1.trans (ha i).2
  rw [isSampleFeasibleTerm_iff]
  refine ⟨fun j ↦ ?_, mem_newtonQuotientSet_reluSumPoly_single_zero ha⟩
  rw [polyDiffReal_def, TropPoly.evalReal_zeroConst, sub_zero,
    evalReal_reluSumPoly_single_zero hw (pts j)]
  exact dotProduct_le_sum_mul_max_zero ha (pts j)
/-- Closed-form optimal slope `â_i = w_bar_i` if `s_i > 0` and `0` otherwise for the box LP. -/
noncomputable def boxOptSlope {M : ℕ} (w_bar s : Fin M → ℝ) (i : Fin M) : ℝ :=
  @ite ℝ (0 < s i) (Classical.propDecidable _) (w_bar i) 0
@[simp] theorem boxOptSlope_apply {M : ℕ} (w_bar s : Fin M → ℝ) (i : Fin M) :
    boxOptSlope w_bar s i = @ite ℝ (0 < s i) (Classical.propDecidable _) (w_bar i) 0 := (rfl)
/-- When `0 ≤ w_bar`, `boxOptSlope w_bar s` satisfies `0 ≤ boxOptSlope w_bar s i ≤ w_bar i`. -/
theorem boxOptSlope_mem_Icc {M : ℕ} {w_bar : Fin M → ℝ} (hw : ∀ i : Fin M, 0 ≤ w_bar i)
    (s : Fin M → ℝ) (i : Fin M) :
    0 ≤ boxOptSlope w_bar s i ∧ boxOptSlope w_bar s i ≤ w_bar i := by
  rw [boxOptSlope_apply]; split_ifs; exacts [⟨hw i, le_rfl⟩, ⟨le_rfl, hw i⟩]
/-- Closed-form optimality on `[0, w_bar]`: `s ⬝ᵥ a ≤ s ⬝ᵥ boxOptSlope w_bar s`. -/
theorem dotProduct_le_boxOptSlope {M : ℕ} (w_bar s : Fin M → ℝ) {a : Fin M → ℝ}
    (ha : ∀ i : Fin M, 0 ≤ a i ∧ a i ≤ w_bar i) :
    dotProduct s a ≤ dotProduct s (boxOptSlope w_bar s) := by
  rw [dotProduct, dotProduct]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [boxOptSlope_apply]; split_ifs with hs
  · exact mul_le_mul_of_nonneg_left (ha i).2 hs.le
  · rw [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) (ha i).1
/-- `boxOptSlope w_bar s` with zero intercept minorizes `∑_i w_bar_i max(z_i, 0)` when
`0 ≤ w_bar`. -/
theorem evalReal_reluTerm_boxOptSlope_le {M : ℕ} {w_bar : Fin M → ℝ}
    (hw : ∀ i : Fin M, 0 ≤ w_bar i) (s z : Fin M → ℝ) :
    (reluTerm (boxOptSlope w_bar s) 0).evalReal (reluTerm_numTerms_pos _ 0) z ≤
      ∑ i : Fin M, w_bar i * max (z i) 0 := by
  have ha := boxOptSlope_mem_Icc hw s; rw [evalReal_reluTerm, add_zero]
  refine max_le (by simpa using dotProduct_le_sum_mul_max_zero ha z)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (le_max_right _ _))
/-- The closed-form box LP solution `(boxOptSlope w_bar s, 0)` satisfies both constraints of
`(Prob3)` whenever `0 ≤ w_bar`. -/
theorem isSampleFeasibleTerm_boxOptSlope {M N : ℕ} {w_bar : Fin M → ℝ}
    (hw : ∀ i : Fin M, 0 ≤ w_bar i) (s : Fin M → ℝ) (pts : Fin N → Fin M → ℝ) :
    IsSampleFeasibleTerm (reluSumPoly (fun i : Fin M ↦ Pi.single i (w_bar i)) 0)
      (TropPoly.zeroConst M) (reluSumPoly_numTerms_pos _ _)
      ((TropPoly.zeroConst_numTerms M).symm ▸ Nat.zero_lt_one) pts
      (boxOptSlope w_bar s) 0 :=
  isSampleFeasibleTerm_reluSumPoly_single_zero (boxOptSlope_mem_Icc hw s) pts
end Papers.arxiv_2306_15157
