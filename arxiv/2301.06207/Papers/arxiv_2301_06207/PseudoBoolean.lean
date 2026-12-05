module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Pseudo-Boolean Multilinear Representation and Möbius Inversion

Self-contained compatibility layer providing the pseudo-Boolean multilinear polynomial
representation (`Bool.toReal`, `BooleanFunction.boolSupport`, `Optimization.PseudoBoolean`)
previously imported from `PaperLib.Optimization.PseudoBoolean.Basic`.
-/

@[expose] public section

open scoped BigOperators

namespace Bool

/-- Cast a Boolean value to `0` or `1` in `ℝ`. -/
def toReal (b : Bool) : ℝ := if b then 1 else 0

lemma toReal_def (b : Bool) : b.toReal = if b then 1 else 0 := rfl

@[simp]
lemma toReal_true : true.toReal = 1 := rfl

@[simp]
lemma toReal_false : false.toReal = 0 := rfl

lemma toReal_nonneg (b : Bool) : 0 ≤ b.toReal := by
  cases b <;> norm_num

lemma toReal_le_one (b : Bool) : b.toReal ≤ 1 := by
  cases b <;> norm_num

end Bool

namespace BooleanFunction

/-- The support `{i | α i = true}` of a Boolean vector `α : ι → Bool`. -/
def boolSupport {ι : Type*} [Fintype ι] (α : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ α i = true

@[simp]
lemma mem_boolSupport_iff {ι : Type*} [Fintype ι] {α : ι → Bool} {i : ι} :
    i ∈ boolSupport α ↔ α i = true := by
  simp [boolSupport]

@[simp]
lemma boolSupport_const_false {ι : Type*} [Fintype ι] :
    boolSupport (fun _ : ι ↦ false) = ∅ := by
  ext i
  simp

end BooleanFunction

namespace Optimization.PseudoBoolean

/-- The multilinear degree (Hamming weight) of a Boolean exponent vector `α : ι → Bool`. -/
def monomialDeg {ι : Type*} [Fintype ι] (α : ι → Bool) : ℕ :=
  (BooleanFunction.boolSupport α).card

lemma monomialDeg_def {ι : Type*} [Fintype ι] (α : ι → Bool) :
    monomialDeg α = (BooleanFunction.boolSupport α).card := rfl

@[simp]
lemma monomialDeg_const_false {ι : Type*} [Fintype ι] :
    monomialDeg (fun _ : ι ↦ false) = 0 := by
  simp [monomialDeg]

lemma monomialDeg_eq_zero_iff {ι : Type*} [Fintype ι] {α : ι → Bool} :
    monomialDeg α = 0 ↔ α = fun _ ↦ false := by
  rw [monomialDeg_def, Finset.card_eq_zero]
  constructor
  · intro h
    ext i
    have hi : i ∉ BooleanFunction.boolSupport α := by rw [h]; exact Finset.notMem_empty i
    rw [BooleanFunction.mem_boolSupport_iff] at hi
    exact Bool.eq_false_iff.mpr hi
  · rintro rfl
    exact BooleanFunction.boolSupport_const_false

/-- The `i`-th standard unit Boolean exponent vector. -/
def unitExp {ι : Type*} [DecidableEq ι] (i : ι) : ι → Bool :=
  fun j ↦ decide (j = i)

lemma unitExp_def {ι : Type*} [DecidableEq ι] (i j : ι) :
    unitExp i j = decide (j = i) := rfl

@[simp]
lemma unitExp_same {ι : Type*} [DecidableEq ι] (i : ι) : unitExp i i = true := by
  simp [unitExp]

lemma unitExp_of_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : j ≠ i) :
    unitExp i j = false := by
  simp [unitExp, h]

@[simp]
lemma boolSupport_unitExp {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    BooleanFunction.boolSupport (unitExp i) = {i} := by
  ext j
  simp [unitExp]

@[simp]
lemma monomialDeg_unitExp {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    monomialDeg (unitExp i) = 1 := by
  rw [monomialDeg_def, boolSupport_unitExp, Finset.card_singleton]

/-- The slice of Boolean exponents with degree in `[a, b]`. -/
noncomputable def degSlice {ι : Type*} [Fintype ι] (a b : ℕ) : Finset (ι → Bool) := by
  classical exact Finset.univ.filter fun α ↦ a ≤ monomialDeg α ∧ monomialDeg α ≤ b

lemma mem_degSlice_iff {ι : Type*} [Fintype ι] {a b : ℕ} {α : ι → Bool} :
    α ∈ degSlice a b ↔ a ≤ monomialDeg α ∧ monomialDeg α ≤ b := by
  classical simp [degSlice]

lemma mem_degSlice_zero_zero_iff {ι : Type*} [Fintype ι] {α : ι → Bool} :
    α ∈ degSlice 0 0 ↔ α = fun _ ↦ false := by
  rw [mem_degSlice_iff]
  constructor
  · intro h
    exact monomialDeg_eq_zero_iff.mp (Nat.le_zero.mp h.2)
  · rintro rfl
    simp

lemma mem_degSlice_one_one_iff_exists_unitExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Bool} :
    α ∈ degSlice 1 1 ↔ ∃ i : ι, α = unitExp i := by
  rw [mem_degSlice_iff]
  constructor
  · intro h
    have hcard : (BooleanFunction.boolSupport α).card = 1 := by
      rw [← monomialDeg_def]; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      rw [unitExp_same]
      exact BooleanFunction.mem_boolSupport_iff.mp (hi ▸ Finset.mem_singleton_self j)
    · rw [unitExp_of_ne hji]
      have hnot : j ∉ BooleanFunction.boolSupport α := by
        rw [hi, Finset.mem_singleton]; exact hji
      rw [BooleanFunction.mem_boolSupport_iff] at hnot
      exact Bool.eq_false_iff.mpr hnot
  · rintro ⟨i, rfl⟩
    simp

/-- Evaluate a multilinear coefficient vector `c` at a real point `x : ι → ℝ`. -/
noncomputable def evalReal {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) (x : ι → ℝ) : ℝ := by
  classical exact ∑ α : ι → Bool, c α * ∏ i ∈ BooleanFunction.boolSupport α, x i

lemma evalReal_eq_sum {ι : Type*} [Fintype ι] [Fintype (ι → Bool)]
    (c : (ι → Bool) → ℝ) (x : ι → ℝ) :
    evalReal c x = ∑ α : ι → Bool, c α * ∏ i ∈ BooleanFunction.boolSupport α, x i := by
  unfold evalReal
  congr!

/-- Evaluate a multilinear coefficient vector `c` at a cube vertex `x : ι → Bool`. -/
noncomputable def evalCube {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ := by
  classical exact ∑ α ∈ Finset.univ.filter (· ≤ x), c α

lemma evalCube_eq_sum {ι : Type*} [Fintype ι] [Fintype (ι → Bool)]
    (c : (ι → Bool) → ℝ) (x : ι → Bool) [DecidablePred (· ≤ x)] :
    evalCube c x = ∑ α ∈ Finset.univ.filter (· ≤ x), c α := by
  unfold evalCube
  congr!

private lemma prod_boolSupport_toReal_eq_ite {ι : Type*} [Fintype ι] (α x : ι → Bool) :
    (∏ i ∈ BooleanFunction.boolSupport α, (x i).toReal) = if α ≤ x then 1 else 0 := by
  by_cases hle : α ≤ x
  · simp only [hle, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hαi : α i = true := BooleanFunction.mem_boolSupport_iff.mp hi
    have hxi : x i = true := by
      have := hle i
      rw [hαi] at this
      cases hx : x i
      · rw [hx] at this; exact False.elim ((by decide : ¬ (true ≤ false)) this)
      · rfl
    simp [hxi]
  · simp only [hle, ↓reduceIte]
    have hex : ∃ i : ι, ¬ (α i ≤ x i) := by
      by_contra hall
      push Not at hall
      exact hle hall
    obtain ⟨i, hi⟩ := hex
    have hαi : α i = true := by
      cases h : α i
      · exact False.elim (hi (h ▸ Bool.false_le _))
      · rfl
    have hxi : x i = false := by
      cases h : x i
      · rfl
      · exact False.elim (hi (h ▸ Bool.le_true _))
    exact Finset.prod_eq_zero (BooleanFunction.mem_boolSupport_iff.mpr hαi) (by simp [hxi])

lemma evalReal_toReal {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) (x : ι → Bool) :
    evalReal c (fun i ↦ (x i).toReal) = evalCube c x := by
  classical
  rw [evalReal_eq_sum, evalCube_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [prod_boolSupport_toReal_eq_ite]
  split_ifs <;> simp

/-- Möbius inversion coefficient of a pseudo-Boolean function `f : (ι → Bool) → ℝ`. -/
noncomputable def mobiusCoeff {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (α : ι → Bool) : ℝ := by
  classical
  exact ∑ β ∈ Finset.univ.filter (· ≤ α), (-1 : ℝ) ^ (monomialDeg α - monomialDeg β) * f β

lemma mobiusCoeff_def {ι : Type*} [Fintype ι] [Fintype (ι → Bool)]
    (f : (ι → Bool) → ℝ) (α : ι → Bool) [DecidablePred (· ≤ α)] :
    mobiusCoeff f α =
      ∑ β ∈ Finset.univ.filter (· ≤ α), (-1 : ℝ) ^ (monomialDeg α - monomialDeg β) * f β := by
  unfold mobiusCoeff
  congr!

private lemma boolSupport_subset_iff_le {ι : Type*} [Fintype ι] {β α : ι → Bool} :
    BooleanFunction.boolSupport β ⊆ BooleanFunction.boolSupport α ↔ β ≤ α := by
  constructor
  · intro h i
    cases hβ : β i
    · exact Bool.false_le _
    · have hα : α i = true := BooleanFunction.mem_boolSupport_iff.mp
        (h (BooleanFunction.mem_boolSupport_iff.mpr hβ))
      rw [hα]
  · intro h i hi
    have hβ : β i = true := BooleanFunction.mem_boolSupport_iff.mp hi
    have hle := h i
    rw [hβ] at hle
    cases hα : α i
    · rw [hα] at hle; exact False.elim ((by decide : ¬ (true ≤ false)) hle)
    · exact BooleanFunction.mem_boolSupport_iff.mpr hα

private lemma sum_neg_one_pow_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β x : ι → Bool) (hβx : β ≤ x) :
    (∑ α ∈ Finset.univ.filter (fun α : ι → Bool ↦ β ≤ α ∧ α ≤ x),
      (-1 : ℝ) ^ (monomialDeg α - monomialDeg β)) = if β = x then 1 else 0 := by
  let S : Finset ι := BooleanFunction.boolSupport x \ BooleanFunction.boolSupport β
  have hsub : BooleanFunction.boolSupport β ⊆ BooleanFunction.boolSupport x :=
    boolSupport_subset_iff_le.mpr hβx
  have hbij :
      (∑ α ∈ Finset.univ.filter (fun α : ι → Bool ↦ β ≤ α ∧ α ≤ x),
        (-1 : ℝ) ^ (monomialDeg α - monomialDeg β)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card := by
    refine Finset.sum_bij (fun α _ ↦ BooleanFunction.boolSupport α \ BooleanFunction.boolSupport β)
      ?_ ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter] at hα
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (boolSupport_subset_iff_le.mpr hα.2.2) (Finset.Subset.refl _)
    · intro α₁ hα₁ α₂ hα₂ hEq
      rw [Finset.mem_filter] at hα₁ hα₂
      have h1 := boolSupport_subset_iff_le.mpr hα₁.2.1
      have h2 := boolSupport_subset_iff_le.mpr hα₂.2.1
      have hsupp : BooleanFunction.boolSupport α₁ = BooleanFunction.boolSupport α₂ := by
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
      ext i
      have hi : α₁ i = true ↔ α₂ i = true := by
        rw [← BooleanFunction.mem_boolSupport_iff, ← BooleanFunction.mem_boolSupport_iff, hsupp]
      cases h1' : α₁ i <;> cases h2' : α₂ i <;> simp_all
    · intro T hT
      rw [Finset.mem_powerset] at hT
      let α : ι → Bool := fun i ↦ decide (i ∈ BooleanFunction.boolSupport β ∪ T)
      have hsupp : BooleanFunction.boolSupport α = BooleanFunction.boolSupport β ∪ T := by
        ext i; simp [α]
      have hdisj : Disjoint (BooleanFunction.boolSupport β) T :=
        Disjoint.mono_right hT Finset.disjoint_sdiff
      refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [← boolSupport_subset_iff_le, hsupp]; exact Finset.subset_union_left
      · rw [← boolSupport_subset_iff_le, hsupp]
        exact Finset.union_subset hsub (hT.trans Finset.sdiff_subset)
      · rw [hsupp, Finset.union_sdiff_cancel_left hdisj]
    · intro α hα
      rw [Finset.mem_filter] at hα
      have h1 := boolSupport_subset_iff_le.mpr hα.2.1
      rw [monomialDeg_def, monomialDeg_def, Finset.card_sdiff_of_subset h1]
  rw [hbij]
  have hprod : (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card) = ∏ _i ∈ S, ((-1 : ℝ) + (1 : ℝ)) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp [Finset.prod_const]
  rw [hprod]
  by_cases hEq : β = x
  · subst hEq
    simp [S]
  · simp only [hEq, ↓reduceIte]
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hEq
      have hsupp : BooleanFunction.boolSupport β = BooleanFunction.boolSupport x :=
        Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      ext i
      have hi : β i = true ↔ x i = true := by
        rw [← BooleanFunction.mem_boolSupport_iff, ← BooleanFunction.mem_boolSupport_iff, hsupp]
      cases h1 : β i <;> cases h2 : x i <;> simp_all
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.prod_eq_zero hi₀ (by norm_num)

private lemma sum_neg_one_pow_interval_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ α : ι → Bool) (hγα : γ ≤ α) :
    (∑ β ∈ Finset.univ.filter (fun β : ι → Bool ↦ γ ≤ β ∧ β ≤ α),
      (-1 : ℝ) ^ (monomialDeg α - monomialDeg β)) = if γ = α then 1 else 0 := by
  have hdeg : ∀ β ∈ Finset.univ.filter (fun β : ι → Bool ↦ γ ≤ β ∧ β ≤ α),
      (-1 : ℝ) ^ (monomialDeg α - monomialDeg β) =
        (-1 : ℝ) ^ (monomialDeg α - monomialDeg γ) *
          (-1 : ℝ) ^ (monomialDeg β - monomialDeg γ) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    have h1 : monomialDeg γ ≤ monomialDeg β :=
      Finset.card_le_card (boolSupport_subset_iff_le.mpr hβ.2.1)
    have h2 : monomialDeg β ≤ monomialDeg α :=
      Finset.card_le_card (boolSupport_subset_iff_le.mpr hβ.2.2)
    have hadd : (monomialDeg α - monomialDeg γ) + (monomialDeg β - monomialDeg γ) =
        (monomialDeg α - monomialDeg β) + 2 * (monomialDeg β - monomialDeg γ) := by omega
    rw [← pow_add, hadd, pow_add, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl hdeg, ← Finset.mul_sum, sum_neg_one_pow_interval γ α hγα]
  split_ifs with h
  · subst h; simp
  · simp

lemma evalCube_mobiusCoeff {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    evalCube (mobiusCoeff f) = f := by
  classical
  ext x
  rw [evalCube_eq_sum]
  simp_rw [mobiusCoeff_def, Finset.sum_filter]
  have hite : ∀ (p : Prop) [Decidable p] (g : (ι → Bool) → ℝ),
      (if p then ∑ b, g b else 0) = ∑ b, if p then g b else 0 := fun _ _ _ ↦ by
    split_ifs <;> simp
  simp_rw [hite]
  rw [Finset.sum_comm]
  have hinner : ∀ β : ι → Bool,
      (∑ α : ι → Bool, if α ≤ x then
          (if β ≤ α then (-1 : ℝ) ^ (monomialDeg α - monomialDeg β) * f β else 0) else 0) =
        if β = x then f x else 0 := by
    intro β
    have h1 :
        (∑ α : ι → Bool, if α ≤ x then
            (if β ≤ α then (-1 : ℝ) ^ (monomialDeg α - monomialDeg β) * f β else 0) else 0) =
          (∑ α ∈ Finset.univ.filter (fun α : ι → Bool ↦ β ≤ α ∧ α ≤ x),
            (-1 : ℝ) ^ (monomialDeg α - monomialDeg β)) * f β := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases h1 : α ≤ x <;> by_cases h2 : β ≤ α <;> simp [h1, h2]
    rw [h1]
    by_cases hβx : β ≤ x
    · rw [sum_neg_one_pow_interval β x hβx]
      split_ifs with h <;> simp [h]
    · have hemp : Finset.univ.filter (fun α : ι → Bool ↦ β ≤ α ∧ α ≤ x) = ∅ := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        exact hβx (h1.trans h2)
      have hne : β ≠ x := fun h ↦ hβx (h ▸ le_rfl)
      rw [hemp, Finset.sum_empty, zero_mul]
      simp [hne]
  simp_rw [hinner]
  simp

lemma mobiusCoeff_evalCube {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) :
    mobiusCoeff (evalCube c) = c := by
  classical
  ext α
  rw [mobiusCoeff_def]
  simp_rw [evalCube_eq_sum, Finset.mul_sum, Finset.sum_filter]
  have hite : ∀ (p : Prop) [Decidable p] (g : (ι → Bool) → ℝ),
      (if p then ∑ b, g b else 0) = ∑ b, if p then g b else 0 := fun _ _ _ ↦ by
    split_ifs <;> simp
  simp_rw [hite]
  rw [Finset.sum_comm]
  have hinner : ∀ γ : ι → Bool,
      (∑ β : ι → Bool, if β ≤ α then
          (if γ ≤ β then (-1 : ℝ) ^ (monomialDeg α - monomialDeg β) * c γ else 0) else 0) =
        if γ = α then c α else 0 := by
    intro γ
    have h1 :
        (∑ β : ι → Bool, if β ≤ α then
            (if γ ≤ β then (-1 : ℝ) ^ (monomialDeg α - monomialDeg β) * c γ else 0) else 0) =
          (∑ β ∈ Finset.univ.filter (fun β : ι → Bool ↦ γ ≤ β ∧ β ≤ α),
            (-1 : ℝ) ^ (monomialDeg α - monomialDeg β)) * c γ := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases h1 : β ≤ α <;> by_cases h2 : γ ≤ β <;> simp [h1, h2]
    rw [h1]
    by_cases hγα : γ ≤ α
    · rw [sum_neg_one_pow_interval_upper γ α hγα]
      split_ifs with h <;> simp [h]
    · have hemp : Finset.univ.filter (fun β : ι → Bool ↦ γ ≤ β ∧ β ≤ α) = ∅ := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        exact hγα (h1.trans h2)
      have hne : γ ≠ α := fun h ↦ hγα (h ▸ le_rfl)
      rw [hemp, Finset.sum_empty, zero_mul]
      simp [hne]
  simp_rw [hinner]
  simp

/-- The linear equivalence between multilinear coefficient vectors and pseudo-Boolean functions. -/
noncomputable def evalCubeLinearEquiv {ι : Type*} [Fintype ι] :
    ((ι → Bool) → ℝ) ≃ₗ[ℝ] ((ι → Bool) → ℝ) where
  toFun := evalCube
  map_add' c₁ c₂ := by
    classical
    ext x
    simp [evalCube_eq_sum, Finset.sum_add_distrib]
  map_smul' r c := by
    classical
    ext x
    simp [evalCube_eq_sum, Finset.mul_sum]
  invFun := mobiusCoeff
  left_inv := mobiusCoeff_evalCube
  right_inv := evalCube_mobiusCoeff

@[simp]
lemma evalCubeLinearEquiv_apply {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) :
    evalCubeLinearEquiv c = evalCube c := rfl

@[simp]
lemma evalCubeLinearEquiv_symm_apply {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    evalCubeLinearEquiv.symm f = mobiusCoeff f := rfl

/-- Predicate expressing that a multilinear polynomial has degree at most `1`. -/
def IsAffinePoly {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) : Prop :=
  ∀ α : ι → Bool, 2 ≤ monomialDeg α → c α = 0

lemma isAffinePoly_iff {ι : Type*} [Fintype ι] {c : (ι → Bool) → ℝ} :
    IsAffinePoly c ↔ ∀ α : ι → Bool, 2 ≤ monomialDeg α → c α = 0 := Iff.rfl

/-- Constant multilinear polynomial with constant term `a`. -/
def constPoly {ι : Type*} [Fintype ι] (a : ℝ) (α : ι → Bool) : ℝ :=
  if monomialDeg α = 0 then a else 0

lemma constPoly_def {ι : Type*} [Fintype ι] (a : ℝ) (α : ι → Bool) :
    constPoly a α = if monomialDeg α = 0 then a else 0 := rfl

lemma constPoly_of_monomialDeg_pos {ι : Type*} [Fintype ι] (a : ℝ) {α : ι → Bool}
    (h : 0 < monomialDeg α) : constPoly a α = 0 := by
  have hne : monomialDeg α ≠ 0 := Nat.ne_of_gt h
  simp [constPoly_def, hne]

lemma evalCube_constPoly {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → Bool) :
    evalCube (constPoly a) x = a := by
  classical
  rw [evalCube_eq_sum, Finset.sum_eq_single (fun _ : ι ↦ false)]
  · simp [constPoly_def]
  · intro α _ hne
    have hdeg : monomialDeg α ≠ 0 := mt monomialDeg_eq_zero_iff.mp hne
    simp [constPoly_def, hdeg]
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Bool.false_le _⟩))

/-- The multilinear polynomial degree of a coefficient vector `c`. -/
noncomputable def polyDegree {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun α ↦ c α ≠ 0).sup monomialDeg

lemma polyDegree_le_iff {ι : Type*} [Fintype ι] {c : (ι → Bool) → ℝ} {d : ℕ} :
    polyDegree c ≤ d ↔ ∀ α : ι → Bool, d < monomialDeg α → c α = 0 := by
  classical
  unfold polyDegree
  rw [Finset.sup_le_iff]
  constructor
  · intro h α hα
    by_contra hne
    have hle := h α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    omega
  · intro h α hα
    rw [Finset.mem_filter] at hα
    by_contra hgt
    exact hα.2 (h α (Nat.lt_of_not_ge hgt))

lemma monomialDeg_le_polyDegree_of_ne_zero {ι : Type*} [Fintype ι] {c : (ι → Bool) → ℝ}
    {α : ι → Bool} (h : c α ≠ 0) : monomialDeg α ≤ polyDegree c := by
  classical
  exact Finset.le_sup (f := monomialDeg) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Convert a Boolean vector `α : ι → Bool` into a `{0, 1}`-valued finitely supported exponent. -/
noncomputable def boolExp {ι : Type*} [Fintype ι] (α : ι → Bool) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ if α i then 1 else 0

@[simp]
lemma boolExp_apply {ι : Type*} [Fintype ι] (α : ι → Bool) (i : ι) :
    boolExp α i = if α i then 1 else 0 := rfl

private lemma boolExp_injective {ι : Type*} [Fintype ι] :
    Function.Injective (boolExp (ι := ι)) := by
  intro α₁ α₂ h
  ext i
  have hi : boolExp α₁ i = boolExp α₂ i := congr_arg (fun m : ι →₀ ℕ ↦ m i) h
  rw [boolExp_apply, boolExp_apply] at hi
  cases h1 : α₁ i <;> cases h2 : α₂ i <;> simp_all

/-- Convert a multilinear coefficient vector `c` into an `MvPolynomial ι ℝ`. -/
noncomputable def toMvPolynomial {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) :
    MvPolynomial ι ℝ := by
  classical exact ∑ α : ι → Bool, MvPolynomial.monomial (boolExp α) (c α)

lemma coeff_toMvPolynomial_boolExp {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ)
    (α : ι → Bool) :
    (toMvPolynomial c).coeff (boolExp α) = c α := by
  classical
  rw [toMvPolynomial, MvPolynomial.coeff_sum, Finset.sum_eq_single α]
  · simp [MvPolynomial.coeff_monomial]
  · intro β _ hne
    have hne' : boolExp β ≠ boolExp α := fun h ↦ hne (boolExp_injective h)
    simp [MvPolynomial.coeff_monomial, hne']
  · intro h; exact False.elim (h (Finset.mem_univ α))

/-- The submodule of multilinear (squarefree) polynomials in `MvPolynomial ι ℝ`. -/
noncomputable def multilinearSubmodule {ι : Type*} : Submodule ℝ (MvPolynomial ι ℝ) where
  carrier := {p : MvPolynomial ι ℝ | ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1}
  add_mem' {p q} hp hq m hm i := by
    classical
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h i
    · exact hq m h i
  zero_mem' m hm := by simp at hm
  smul_mem' r p hp m hm i := hp m (MvPolynomial.support_smul hm) i

lemma toMvPolynomial_mem_multilinearSubmodule {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) :
    toMvPolynomial c ∈ multilinearSubmodule := by
  intro m hm i
  classical
  have hne : (toMvPolynomial c).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [toMvPolynomial, MvPolynomial.coeff_sum] at hne
  obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [MvPolynomial.coeff_monomial] at hα
  split_ifs at hα with heq
  · rw [← heq, boolExp_apply]
    cases α i <;> decide
  · exact False.elim (hα rfl)

lemma eval_toMvPolynomial {ι : Type*} [Fintype ι] (c : (ι → Bool) → ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (toMvPolynomial c) = evalReal c x := by
  classical
  rw [toMvPolynomial, map_sum, evalReal_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  congr 1
  have hsupp : (boolExp α).support = BooleanFunction.boolSupport α := by
    ext i
    simp only [Finsupp.mem_support_iff, boolExp_apply, BooleanFunction.mem_boolSupport_iff]
    cases α i <;> simp
  rw [hsupp]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [boolExp_apply, BooleanFunction.mem_boolSupport_iff.mp hi]
  simp

/-- Linear equivalence between multilinear coefficient vectors and `multilinearSubmodule`. -/
noncomputable def multilinearEquiv {ι : Type*} [Fintype ι] :
    ((ι → Bool) → ℝ) ≃ₗ[ℝ] multilinearSubmodule (ι := ι) where
  toFun c := ⟨toMvPolynomial c, toMvPolynomial_mem_multilinearSubmodule c⟩
  map_add' c₁ c₂ := Subtype.ext <| by
    classical
    simp only [Submodule.coe_add, toMvPolynomial, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r c := Subtype.ext <| by
    classical
    simp only [SetLike.val_smul, toMvPolynomial, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.smul_sum, MvPolynomial.smul_monomial]
  invFun p α := p.1.coeff (boolExp α)
  left_inv c := by
    ext α
    exact coeff_toMvPolynomial_boolExp c α
  right_inv p := Subtype.ext <| by
    classical
    ext m
    change (toMvPolynomial (fun α ↦ p.1.coeff (boolExp α))).coeff m = p.1.coeff m
    by_cases hm : m ∈ p.1.support
    · have hm1 : ∀ i : ι, m i ≤ 1 := p.2 m hm
      let α : ι → Bool := fun i ↦ decide (m i = 1)
      have hαm : boolExp α = m := by
        ext i
        have hi : m i = 0 ∨ m i = 1 := by have := hm1 i; omega
        rcases hi with h | h <;> simp [α, h]
      rw [← hαm, coeff_toMvPolynomial_boolExp]
    · have h0 : p.1.coeff m = 0 := by
        rwa [MvPolynomial.mem_support_iff, not_not] at hm
      rw [h0, toMvPolynomial, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · rw [heq, h0]
      · rfl

end Optimization.PseudoBoolean
