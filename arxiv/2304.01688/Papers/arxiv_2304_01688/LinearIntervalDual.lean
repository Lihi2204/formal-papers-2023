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

public import Papers.arxiv_2304_01688.ConcaveDuality

import Mathlib.Tactic.FinCases

/-!
# Combinatorial Interval-Partition Reformulation for Linear Objective Uncertainty

Combinatorial interval-partition counterpart reducing linear interval
uncertainty over boxes `Set.Icc (uBar i) (uBar i + Δu i)` to finite cell minimization, together
with a `Fin 2` witness linking `linearDualCounterpart` and `linIntCounterpart`:

- `Papers.arxiv_2304_01688.linIntPartitionSet`, `Papers.arxiv_2304_01688.linIntCounterpart`,
  `Papers.arxiv_2304_01688.gammaCounterpart_eq_linIntCounterpart`,
  `Papers.arxiv_2304_01688.sInf_gammaCounterpart_eq_iInf_linInt`,
  `Papers.arxiv_2304_01688.gammaCounterpart_eq_linIntCounterpart_of_eqOn`,
  `Papers.arxiv_2304_01688.sInf_gammaCounterpart_eq_iInf_linInt_of_eqOn`.
- `Papers.arxiv_2304_01688.fin2_linear_and_linInt_counterpart_witness`,
  `Papers.arxiv_2304_01688.fin2_linear_eqOn_counterpart_witness`.

## Source correspondence

Corresponds to `arXiv:2304.01688v1`, `Non_Linear_Objective_Functions_OR.tex`,
`\label{Cor:LinInt}` and `\label{Prob:CombinatorialGammaCounterPartWithoutDualLinear}`
(lines 985--1088).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

open TauCeti (piDotPairing)

/-! ### Private `EReal`, pairing, and finite-sum helpers -/

section Helpers

private lemma coe_finset_sum_ereal {γ : Type*} (s : Finset γ) (g : γ → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma coe_max_ereal (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma coe_min_ereal (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

private lemma isGreatest_piDotPairing_Icc {κ : Type*} [Fintype κ] (uBar Δu : κ → ℝ)
    (hΔu : ∀ j, 0 ≤ Δu j) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) :
    IsGreatest ((fun u ↦ TauCeti.piDotPairing κ u c) '' Set.Icc uBar (uBar + Δu))
      (TauCeti.piDotPairing κ (uBar + Δu) c) := by
  refine ⟨⟨uBar + Δu, ⟨fun j ↦ le_add_of_nonneg_right (hΔu j), le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  simp only [TauCeti.piDotPairing_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hu.2 j) (hc j)

private lemma sum_max_zero_sub_eq_sum_filter {ι : Type*} [Fintype ι] (d : ι → ℝ) (t : ℝ)
    {Q : Finset ι} (hpos : ∀ q ∈ Q, 0 ≤ d q - t) (hnonpos : ∀ q, q ∉ Q → d q - t ≤ 0) :
    (∑ i : ι, max 0 (d i - t)) = ∑ q ∈ Q, (d q - t) := by
  classical
  have h1 : (∑ i : ι, max 0 (d i - t)) = ∑ i : ι, if i ∈ Q then d i - t else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i ∈ Q
      · simp [hi, max_eq_right (hpos i hi)]
      · simp [hi, max_eq_left (hnonpos i hi)]
  rw [h1, ← Finset.sum_filter]
  congr 1; ext i; simp

private lemma discreteBudgetMax_fin2_unit {a b : ℝ} (ha : 0 ≤ a) :
    Optimization.discreteBudgetMax 1 (![a, b] : Fin 2 → ℝ) = max a b := by
  refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_) ?_
  · rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simpa using le_max_of_le_left ha
    · have hcard : S = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi₀, fun j hj ↦ Finset.card_le_one.mp hS j hj i₀ hi₀⟩
      subst hcard
      fin_cases i₀ <;> simp
  · refine max_le ?_ ?_
    · simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := ![a, b]) (S := {0}) (by simp)
    · simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := ![a, b]) (S := {1}) (by simp)

private lemma gammaCounterpart_congr_eqOn {ι α : Type*} {β : ι → Type*} [Fintype ι]
    {X : Set α} {f g : ∀ i, α → β i → ℝ} {U : ∀ i, Set (β i)} {uBar : ∀ i, β i}
    (huBar : ∀ i, uBar i ∈ U i)
    (hfg : ∀ x ∈ X, ∀ i, ∀ u ∈ U i, f i x u = g i x u) (Γ : ℕ) :
    gammaCounterpart X f U uBar Γ = gammaCounterpart X g U uBar Γ := by
  classical
  rw [gammaCounterpart_apply, gammaCounterpart_apply]
  refine iInf_congr fun x ↦ iInf_congr fun hx ↦ iSup_congr fun S ↦ iSup_congr fun _ ↦ ?_
  rw [gammaSubsetObj_apply, gammaSubsetObj_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gammaTermSup_apply, gammaTermSup_apply]
    exact iSup_congr fun u ↦ iSup_congr fun hu ↦ congrArg Real.toEReal (hfg x hx i u hu)
  · exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.toEReal (hfg x hx i (uBar i) (huBar i))

end Helpers

/-! ### Section 5: Linear interval combinatorial partition reformulation -/

section LinInt

variable {ι α : Type*} {β : ι → Type*} [∀ i, Fintype (β i)]

/-- Partition subset $\mathcal{X}_{\mathcal{Q}}$ of `\label{Cor:LinInt}` for threshold index
`k : Option ι` and deviating-above index subset `Q : Finset ι`: consists of `x ∈ X` with
`0 ≤ Δu q ⬝ l x q - θ_k(x)` for `q ∈ Q` and `Δu q ⬝ l x q - θ_k(x) ≤ 0` for `q ∉ Q`. -/
def linIntPartitionSet (X : Set α) (Δu : ∀ i, β i → ℝ) (l : α → ∀ i, β i → ℝ)
    (k : Option ι) (Q : Finset ι) : Set α :=
  {x ∈ X |
    (∀ q ∈ Q, 0 ≤ piDotPairing (β q) (Δu q) (l x q) -
      Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j))) ∧
    (∀ q, q ∉ Q → piDotPairing (β q) (Δu q) (l x q) -
      Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) ≤ 0)}

lemma linIntPartitionSet_def (X : Set α) (Δu : ∀ i, β i → ℝ) (l : α → ∀ i, β i → ℝ)
    (k : Option ι) (Q : Finset ι) :
    linIntPartitionSet X Δu l k Q =
      {x ∈ X |
        (∀ q ∈ Q, 0 ≤ piDotPairing (β q) (Δu q) (l x q) -
          Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j))) ∧
        (∀ q, q ∉ Q → piDotPairing (β q) (Δu q) (l x q) -
          Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) ≤ 0)} := rfl

@[simp, grind =]
lemma mem_linIntPartitionSet_iff {X : Set α} {Δu : ∀ i, β i → ℝ} {l : α → ∀ i, β i → ℝ}
    {k : Option ι} {Q : Finset ι} {x : α} :
    x ∈ linIntPartitionSet X Δu l k Q ↔
      x ∈ X ∧
        (∀ q ∈ Q, 0 ≤ piDotPairing (β q) (Δu q) (l x q) -
          Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j))) ∧
        (∀ q, q ∉ Q → piDotPairing (β q) (Δu q) (l x q) -
          Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) ≤ 0) := Iff.rfl

@[simp, grind =]
lemma linIntPartitionSet_empty (Δu : ∀ i, β i → ℝ) (l : α → ∀ i, β i → ℝ)
    (k : Option ι) (Q : Finset ι) : linIntPartitionSet (∅ : Set α) Δu l k Q = ∅ := by
  ext x; simp

/-- Combinatorial interval-partition $\Gamma$-counterpart
`\eqref{Prob:CombinatorialGammaCounterPartWithoutDualLinear}` in `EReal` over `k : Option ι`,
`Q : Finset ι`, and `x ∈ linIntPartitionSet X Δu l k Q`, grouping the summand
`Δu q ⬝ l x q - θ_k(x)` inside `∑ q ∈ Q`. -/
noncomputable def linIntCounterpart [Fintype ι] (X : Set α) (uBar Δu : ∀ i, β i → ℝ)
    (l : α → ∀ i, β i → ℝ) (Γ : ℕ) : EReal :=
  ⨅ k : Option ι, ⨅ Q : Finset ι, ⨅ x ∈ linIntPartitionSet X Δu l k Q,
    (((Γ : ℝ) * Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) +
      (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
      ∑ q ∈ Q, (piDotPairing (β q) (Δu q) (l x q) -
        Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j))) : ℝ) : EReal)

lemma linIntCounterpart_def [Fintype ι] (X : Set α) (uBar Δu : ∀ i, β i → ℝ)
    (l : α → ∀ i, β i → ℝ) :
    linIntCounterpart X uBar Δu l = fun (Γ : ℕ) ↦
      ⨅ k : Option ι, ⨅ Q : Finset ι, ⨅ x ∈ linIntPartitionSet X Δu l k Q,
        (((Γ : ℝ) * Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) +
          (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
          ∑ q ∈ Q, (piDotPairing (β q) (Δu q) (l x q) -
            Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j))) : ℝ) : EReal) := rfl

@[grind =]
lemma linIntCounterpart_apply [Fintype ι] (X : Set α) (uBar Δu : ∀ i, β i → ℝ)
    (l : α → ∀ i, β i → ℝ) (Γ : ℕ) :
    linIntCounterpart X uBar Δu l Γ =
      ⨅ k : Option ι, ⨅ Q : Finset ι, ⨅ x ∈ linIntPartitionSet X Δu l k Q,
        (((Γ : ℝ) * Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) +
          (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
          ∑ q ∈ Q, (piDotPairing (β q) (Δu q) (l x q) -
            Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j))) : ℝ) : EReal) := rfl

@[simp, grind =]
lemma linIntCounterpart_empty [Fintype ι] (uBar Δu : ∀ i, β i → ℝ) (l : α → ∀ i, β i → ℝ)
    (Γ : ℕ) : linIntCounterpart (∅ : Set α) uBar Δu l Γ = ⊤ := by simp [linIntCounterpart_apply]

private lemma gammaDeviation_interval_piDotPairing {κ : Type*} [Fintype κ]
    (uBar Δu : κ → ℝ) (hΔu : ∀ j, 0 ≤ Δu j) {c : κ → ℝ} (hc : ∀ j, 0 ≤ c j) :
    gammaDeviation (fun (_ : Unit) u ↦ piDotPairing κ u c) (Set.Icc uBar (uBar + Δu)) uBar () =
      ((piDotPairing κ Δu c : ℝ) : EReal) := by
  have hatt := isGreatest_piDotPairing_Icc uBar Δu hΔu hc
  have hmem : uBar + Δu ∈ Set.Icc uBar (uBar + Δu) :=
    ⟨fun j ↦ le_add_of_nonneg_right (hΔu j), le_rfl⟩
  have hsup : gammaTermSup (fun (_ : Unit) u ↦ piDotPairing κ u c)
      (Set.Icc uBar (uBar + Δu)) () = ((piDotPairing κ (uBar + Δu) c : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_gammaTermSup (fun (_ : Unit) u ↦ piDotPairing κ u c) hmem ())
    rw [gammaTermSup_apply]
    exact iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (hatt.2 ⟨u, hu, rfl⟩)
  rw [gammaDeviation_apply, hsup, ← EReal.coe_sub, map_add, LinearMap.add_apply,
    add_sub_cancel_left]

private lemma exists_mem_linIntPartitionSet [Finite ι] {X : Set α}
    (Δu : ∀ i, β i → ℝ) (l : α → ∀ i, β i → ℝ) (k : Option ι) {x : α} (hx : x ∈ X) :
    ∃ Q : Finset ι, x ∈ linIntPartitionSet X Δu l k Q := by
  classical
  let _ := Fintype.ofFinite ι
  let t : ℝ := Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j))
  refine ⟨Finset.univ.filter fun q ↦ 0 ≤ piDotPairing (β q) (Δu q) (l x q) - t, ?_⟩
  rw [mem_linIntPartitionSet_iff]
  refine ⟨hx, fun q hq ↦ (Finset.mem_filter.mp hq).2, fun q hq ↦ ?_⟩
  by_contra! hgt
  exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hgt.le⟩)

private lemma linInt_real_obj_eq [Fintype ι] {X : Set α} (uBar Δu : ∀ i, β i → ℝ)
    (l : α → ∀ i, β i → ℝ) (Γ : ℕ) (k : Option ι) (Q : Finset ι) {x : α}
    (hQ : x ∈ linIntPartitionSet X Δu l k Q) :
    (Γ : ℝ) * Option.elim k 0 (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) +
        (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
        ∑ q ∈ Q, (piDotPairing (β q) (Δu q) (l x q) -
          Option.elim k 0 (fun j ↦ piDotPairing (β j) (Δu j) (l x j))) =
      (Γ : ℝ) * Option.elim k 0 (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) +
        ∑ i : ι, (piDotPairing (β i) (uBar i) (l x i) +
          max 0 (piDotPairing (β i) (Δu i) (l x i) -
            Option.elim k 0 (fun j ↦ piDotPairing (β j) (Δu j) (l x j)))) := by
  obtain ⟨_, hpos, hnonpos⟩ := mem_linIntPartitionSet_iff.mp hQ
  rw [Finset.sum_add_distrib, sum_max_zero_sub_eq_sum_filter _ _ hpos hnonpos]; ring

/-- **Combinatorial interval-partition reformulation**: for `1 ≤ Γ`, `0 ≤ Δu k`,
`0 ≤ l x k` on `X`, interval uncertainty `U k = Set.Icc (uBar k) (uBar k + Δu k)`, and
`f k x u = TauCeti.piDotPairing (β k) u (l x k)`, `gammaCounterpart` equals `linIntCounterpart` in
`EReal`. -/
theorem gammaCounterpart_eq_linIntCounterpart [Fintype ι]
    {X : Set α} (uBar : ∀ i, β i → ℝ) {Δu : ∀ i, β i → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ∀ i, β i → ℝ} (hl : ∀ x ∈ X, ∀ i, 0 ≤ l x i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X (fun i x u ↦ piDotPairing (β i) u (l x i))
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ = linIntCounterpart X uBar Δu l Γ := by
  have huBar : ∀ i, uBar i ∈ Set.Icc (uBar i) (uBar i + Δu i) :=
    fun i ↦ ⟨le_rfl, fun j ↦ le_add_of_nonneg_right (hΔu i j)⟩
  rw [gammaCounterpart_eq_noFenchelCounterpart X _ _ uBar huBar hΓ,
    noFenchelCounterpart_apply, linIntCounterpart_apply]
  refine iInf_congr fun k ↦ ?_; rw [noFenchelSubObj_apply]
  let d : α → ι → ℝ := fun x i ↦ piDotPairing (β i) (Δu i) (l x i)
  let t : α → ℝ := fun x ↦ Option.elim k (0 : ℝ) (d x)
  have hobj_eq : ∀ x ∈ X, ∀ Q : Finset ι, x ∈ linIntPartitionSet X Δu l k Q →
      ((Γ : EReal) * Option.elim k (0 : EReal) (fun j ↦ gammaDeviation
          (fun y u ↦ piDotPairing (β j) u (l y j)) (Set.Icc (uBar j) (uBar j + Δu j)) (uBar j)
          x) + ∑ i : ι, ((piDotPairing (β i) (uBar i) (l x i) : EReal) + max 0 (gammaDeviation
          (fun y u ↦ piDotPairing (β i) u (l y i)) (Set.Icc (uBar i) (uBar i + Δu i)) (uBar i)
          x - Option.elim k (0 : EReal) (fun j ↦ gammaDeviation
          (fun y u ↦ piDotPairing (β j) u (l y j)) (Set.Icc (uBar j) (uBar j + Δu j)) (uBar j)
          x)))) = (((Γ : ℝ) * t x + (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
        ∑ q ∈ Q, (d x q - t x) : ℝ) : EReal) := fun x hx Q hQ ↦ by
    have hdev : ∀ i : ι, gammaDeviation (fun y u ↦ piDotPairing (β i) u (l y i))
        (Set.Icc (uBar i) (uBar i + Δu i)) (uBar i) x = ((d x i : ℝ) : EReal) := fun i ↦ by
      have h := gammaDeviation_interval_piDotPairing (uBar i) (Δu i) (hΔu i) (hl x hx i)
      rw [gammaDeviation_apply, gammaTermSup_apply] at h ⊢; exact h
    have hθ : Option.elim k (0 : EReal) (fun j ↦ gammaDeviation
        (fun y u ↦ piDotPairing (β j) u (l y j)) (Set.Icc (uBar j) (uBar j + Δu j)) (uBar j) x) =
        ((t x : ℝ) : EReal) := by cases k with | none => rfl | some j => exact hdev j
    rw [hθ]; simp_rw [hdev]; rw [← EReal.coe_natCast, ← EReal.coe_mul]
    have hsum_e : (∑ i : ι, ((piDotPairing (β i) (uBar i) (l x i) : EReal) +
        max 0 (((d x i : ℝ) : EReal) - ((t x : ℝ) : EReal)))) =
        ((∑ i : ι, (piDotPairing (β i) (uBar i) (l x i) + max 0 (d x i - t x)) : ℝ) : EReal) := by
      rw [coe_finset_sum_ereal]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← EReal.coe_sub, ← EReal.coe_zero, ← coe_max_ereal, ← EReal.coe_add]
    rw [hsum_e, ← EReal.coe_add, EReal.coe_eq_coe_iff, linInt_real_obj_eq uBar Δu l Γ k Q hQ]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Q ↦ le_iInf₂ fun x hxQ ↦ ?_
    have hx : x ∈ X := (mem_linIntPartitionSet_iff.mp hxQ).1
    rw [← hobj_eq x hx Q hxQ]; exact iInf₂_le x hx
  · refine le_iInf₂ fun x hx ↦ ?_
    obtain ⟨Q, hxQ⟩ := exists_mem_linIntPartitionSet Δu l k hx
    rw [hobj_eq x hx Q hxQ]
    exact (iInf_le (fun Q ↦ ⨅ x ∈ linIntPartitionSet X Δu l k Q,
      (((Γ : ℝ) * t x + (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
        ∑ q ∈ Q, (d x q - t x) : ℝ) : EReal)) Q).trans (iInf₂_le x hxQ)

/-- Real-valued `sInf` corollary of `gammaCounterpart_eq_linIntCounterpart` restricting `Q` to
nonempty partition cells `{Q : Finset ι // (linIntPartitionSet X Δu l k Q).Nonempty}` so every
real-valued `sInf` is taken over a nonempty, lower-bounded image set. -/
theorem sInf_gammaCounterpart_eq_iInf_linInt [Fintype ι]
    {X : Set α} (hX : X.Nonempty) (uBar : ∀ i, β i → ℝ)
    {Δu : ∀ i, β i → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ∀ i, β i → ℝ} (hl : ∀ x ∈ X, ∀ i, 0 ≤ l x i) (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
      Optimization.discreteBudgetMax Γ (fun i ↦ piDotPairing (β i) (Δu i) (l x i))) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
      Optimization.discreteBudgetMax Γ (fun i ↦ piDotPairing (β i) (Δu i) (l x i))) '' X) =
      ⨅ k : Option ι, ⨅ Q : {Q : Finset ι // (linIntPartitionSet X Δu l k Q).Nonempty},
        sInf ((fun x ↦ (Γ : ℝ) * Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) +
          (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
          ∑ q ∈ Q.1, (piDotPairing (β q) (Δu q) (l x q) -
            Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)))) ''
          linIntPartitionSet X Δu l k Q.1) := by
  let U : ∀ i, Set (β i → ℝ) := fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)
  have huBar : ∀ i, uBar i ∈ U i := fun i ↦ ⟨le_rfl, fun j ↦ le_add_of_nonneg_right (hΔu i j)⟩
  have hU_bdd : ∀ x ∈ X, ∀ i, BddAbove ((fun u ↦ piDotPairing (β i) u (l x i)) '' U i) :=
    fun x hx i ↦ (isGreatest_piDotPairing_Icc (uBar i) (Δu i) (hΔu i) (hl x hx i)).bddAbove
  have hsSup_eq : ∀ x ∈ X, ∀ i,
      sSup ((fun u ↦ piDotPairing (β i) u (l x i)) '' U i) - piDotPairing (β i) (uBar i) (l x i) =
        piDotPairing (β i) (Δu i) (l x i) := fun x hx i ↦ by
    rw [(isGreatest_piDotPairing_Icc (uBar i) (Δu i) (hΔu i) (hl x hx i)).csSup_eq,
      map_add, LinearMap.add_apply, add_sub_cancel_left]
  let d : α → ι → ℝ := fun x i ↦ piDotPairing (β i) (Δu i) (l x i)
  let g₀ : α → ℝ := fun x ↦
    (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) + Optimization.discreteBudgetMax Γ (d x)
  let g_nf : α → ℝ := fun x ↦ (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
    Optimization.discreteBudgetMax Γ (fun i ↦
      sSup ((fun u ↦ piDotPairing (β i) u (l x i)) '' U i) - piDotPairing (β i) (uBar i) (l x i))
  have hset_eq : g_nf '' X = g₀ '' X := by
    ext r; refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; refine ⟨x, hx, ?_⟩
      dsimp [g_nf, g₀, d]; congr 2; ext i; exact (hsSup_eq x hx i).symm
    · rintro ⟨x, hx, rfl⟩; refine ⟨x, hx, ?_⟩
      dsimp [g_nf, g₀, d]; congr 2; ext i; exact hsSup_eq x hx i
  have hnf := sInf_gammaCounterpart_eq_iInf_noFenchel hX
    (fun i x u ↦ piDotPairing (β i) u (l x i)) U uBar huBar hU_bdd Γ (hset_eq ▸ hbdd)
  rw [hset_eq] at hnf
  refine hnf.trans (iInf_congr fun k ↦ ?_)
  let t : α → ℝ := fun x ↦ Option.elim k (0 : ℝ) (d x)
  let g_k : α → ℝ := fun x ↦
    (Γ : ℝ) * Option.elim k (0 : ℝ) (fun j ↦ sSup ((fun u ↦ piDotPairing (β j) u (l x j)) '' U j) -
        piDotPairing (β j) (uBar j) (l x j)) +
      ∑ i : ι, (piDotPairing (β i) (uBar i) (l x i) +
        max 0 ((sSup ((fun u ↦ piDotPairing (β i) u (l x i)) '' U i) -
            piDotPairing (β i) (uBar i) (l x i)) -
          Option.elim k (0 : ℝ) (fun j ↦ sSup ((fun u ↦ piDotPairing (β j) u (l x j)) '' U j) -
            piDotPairing (β j) (uBar j) (l x j))))
  let h_kQ : Finset ι → α → ℝ := fun Q x ↦
    (Γ : ℝ) * t x + (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) + ∑ q ∈ Q, (d x q - t x)
  change sInf (g_k '' X) = ⨅ Q : {Q : Finset ι // (linIntPartitionSet X Δu l k Q).Nonempty},
    sInf (h_kQ Q.1 '' linIntPartitionSet X Δu l k Q.1)
  have hθ_eq : ∀ x ∈ X, Option.elim k (0 : ℝ) (fun j ↦
      sSup ((fun u ↦ piDotPairing (β j) u (l x j)) '' U j) -
        piDotPairing (β j) (uBar j) (l x j)) = t x :=
    fun x hx ↦ by cases k with | none => rfl | some j => exact hsSup_eq x hx j
  have hmax_eq : ∀ x ∈ X, (∑ i : ι, max 0 ((sSup ((fun u ↦ piDotPairing (β i) u (l x i)) '' U i) -
      piDotPairing (β i) (uBar i) (l x i)) - t x)) = ∑ i : ι, max 0 (d x i - t x) :=
    fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsSup_eq x hx i]
  have hgk_eq : ∀ x ∈ X, ∀ Q : Finset ι, x ∈ linIntPartitionSet X Δu l k Q → h_kQ Q x = g_k x :=
    fun x hx Q hQ ↦ by
      dsimp [g_k, h_kQ]
      rw [hθ_eq x hx, Finset.sum_add_distrib, hmax_eq x hx, linInt_real_obj_eq uBar Δu l Γ k Q hQ,
        Finset.sum_add_distrib]
  obtain ⟨M, hM⟩ := hbdd
  have hgk_ge : ∀ x ∈ X, M ≤ g_k x := fun x hx ↦ by
    have hnonneg : ∀ i : ι, 0 ≤ d x i := fun i ↦ by
      rw [show d x i = piDotPairing (β i) (Δu i) (l x i) from rfl, TauCeti.piDotPairing_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΔu i j) (hl x hx i j)
    have hthr := Optimization.discreteBudgetMax_le_threshold Γ hnonneg k
    have h0 : g₀ x ≤ g_k x := by
      dsimp [g₀, g_k]; rw [hθ_eq x hx, Finset.sum_add_distrib, hmax_eq x hx]; linarith
    exact (hM ⟨x, hx, rfl⟩).trans h0
  have hbdd_gk : BddBelow (g_k '' X) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hgk_ge x hx⟩
  have hbdd_Q : ∀ Q : {Q : Finset ι // (linIntPartitionSet X Δu l k Q).Nonempty},
      BddBelow (h_kQ Q.1 '' linIntPartitionSet X Δu l k Q.1) := fun Q ↦ ⟨M, by
    rintro _ ⟨x, hxQ, rfl⟩
    rw [hgk_eq x (mem_linIntPartitionSet_iff.mp hxQ).1 Q.1 hxQ]
    exact hgk_ge x (mem_linIntPartitionSet_iff.mp hxQ).1⟩
  have ⟨x₀, hx₀⟩ := hX; obtain ⟨Q₀, hQ₀⟩ := exists_mem_linIntPartitionSet Δu l k hx₀
  have hnonempty : Nonempty {Q : Finset ι // (linIntPartitionSet X Δu l k Q).Nonempty} :=
    ⟨⟨Q₀, ⟨x₀, hQ₀⟩⟩⟩
  have hbdd_range : BddBelow (Set.range fun Q :
      {Q : Finset ι // (linIntPartitionSet X Δu l k Q).Nonempty} ↦
        sInf (h_kQ Q.1 '' linIntPartitionSet X Δu l k Q.1)) :=
    Set.Finite.bddBelow (Set.finite_range _)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun Q ↦ le_csInf (Set.Nonempty.image _ Q.2) ?_
    rintro _ ⟨x, hxQ, rfl⟩
    rw [hgk_eq x (mem_linIntPartitionSet_iff.mp hxQ).1 Q.1 hxQ]
    exact csInf_le hbdd_gk ⟨x, (mem_linIntPartitionSet_iff.mp hxQ).1, rfl⟩
  · refine le_csInf (Set.Nonempty.image _ hX) ?_
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨Q, hxQ⟩ := exists_mem_linIntPartitionSet Δu l k hx
    let Qsub : {Q : Finset ι // (linIntPartitionSet X Δu l k Q).Nonempty} := ⟨Q, ⟨x, hxQ⟩⟩
    rw [← hgk_eq x hx Q hxQ]
    exact (ciInf_le hbdd_range Qsub).trans (csInf_le (hbdd_Q Qsub) ⟨x, hxQ, rfl⟩)

/-- **Domain-restricted combinatorial interval-partition reformulation**: for `1 ≤ Γ`, `0 ≤ Δu k`,
`0 ≤ l x k` on `X`, interval uncertainty `U k = Set.Icc (uBar k) (uBar k + Δu k)`, and any
objective `f` agreeing with `TauCeti.piDotPairing (β k) u (l x k)` on `u ∈ U k` for all `x ∈ X`,
`gammaCounterpart` equals `linIntCounterpart` in `EReal`. -/
theorem gammaCounterpart_eq_linIntCounterpart_of_eqOn [Fintype ι]
    {X : Set α} (f : ∀ i, α → (β i → ℝ) → ℝ) (uBar : ∀ i, β i → ℝ)
    {Δu : ∀ i, β i → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ∀ i, β i → ℝ} (hl : ∀ x ∈ X, ∀ i, 0 ≤ l x i)
    (hf_eq : ∀ x ∈ X, ∀ i, ∀ u ∈ Set.Icc (uBar i) (uBar i + Δu i),
      f i x u = piDotPairing (β i) u (l x i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X f (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      linIntCounterpart X uBar Δu l Γ := by
  have huBar : ∀ i, uBar i ∈ Set.Icc (uBar i) (uBar i + Δu i) :=
    fun i ↦ ⟨le_rfl, fun j ↦ le_add_of_nonneg_right (hΔu i j)⟩
  exact (gammaCounterpart_congr_eqOn huBar hf_eq Γ).trans
    (gammaCounterpart_eq_linIntCounterpart uBar hΔu hl hΓ)

/-- Real-valued `sInf` corollary of `gammaCounterpart_eq_linIntCounterpart_of_eqOn` for an
arbitrary objective `f` agreeing with `TauCeti.piDotPairing (β i) u (l x i)` on
`Set.Icc (uBar i) (uBar i + Δu i)` for all `x ∈ X`. -/
theorem sInf_gammaCounterpart_eq_iInf_linInt_of_eqOn [Fintype ι]
    {X : Set α} (hX : X.Nonempty) (f : ∀ i, α → (β i → ℝ) → ℝ) (uBar : ∀ i, β i → ℝ)
    {Δu : ∀ i, β i → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ∀ i, β i → ℝ} (hl : ∀ x ∈ X, ∀ i, 0 ≤ l x i)
    (hf_eq : ∀ x ∈ X, ∀ i, ∀ u ∈ Set.Icc (uBar i) (uBar i + Δu i),
      f i x u = piDotPairing (β i) u (l x i)) (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ (∑ i : ι, f i x (uBar i)) +
      Optimization.discreteBudgetMax Γ (fun i ↦
        sSup (f i x '' Set.Icc (uBar i) (uBar i + Δu i)) - f i x (uBar i))) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ (fun i ↦
      sSup (f i x '' Set.Icc (uBar i) (uBar i + Δu i)) - f i x (uBar i))) '' X) =
      ⨅ k : Option ι, ⨅ Q : {Q : Finset ι // (linIntPartitionSet X Δu l k Q).Nonempty},
        sInf ((fun x ↦ (Γ : ℝ) * Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)) +
          (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
          ∑ q ∈ Q.1, (piDotPairing (β q) (Δu q) (l x q) -
            Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (β j) (Δu j) (l x j)))) ''
          linIntPartitionSet X Δu l k Q.1) := by
  let U : ∀ i, Set (β i → ℝ) := fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)
  have huBar : ∀ i, uBar i ∈ U i := fun i ↦ ⟨le_rfl, fun j ↦ le_add_of_nonneg_right (hΔu i j)⟩
  have hset_eq :
      (fun x ↦ (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ (fun i ↦
        sSup (f i x '' U i) - f i x (uBar i))) '' X =
      (fun x ↦ (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
        Optimization.discreteBudgetMax Γ (fun i ↦ piDotPairing (β i) (Δu i) (l x i))) '' X :=
    Set.image_congr fun x hx ↦ by
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ hf_eq x hx i (uBar i) (huBar i)
      · refine congrArg (Optimization.discreteBudgetMax Γ) (funext fun i ↦ ?_)
        rw [Set.image_congr (hf_eq x hx i), hf_eq x hx i (uBar i) (huBar i),
          (isGreatest_piDotPairing_Icc (uBar i) (Δu i) (hΔu i) (hl x hx i)).csSup_eq,
          map_add, LinearMap.add_apply, add_sub_cancel_left]
  rw [hset_eq] at hbdd ⊢
  exact sInf_gammaCounterpart_eq_iInf_linInt hX uBar hΔu hl Γ hbdd

end LinInt

/-! ### Non-vacuity witness on `Fin 2` -/

section NonVacuityWitnesses

/-- Non-vacuity witness on `Fin 2` at budget `Γ = 1` for both `linearDualCounterpart` and
`linIntCounterpart`: with `X = {![1, 0], ![0, 1]}`, `uBar = ![ ![2], ![5] ]`,
`Δu = ![ ![6], ![1] ]`, and `l x i = ![x i]`, nominally `![1, 0]` has strictly smaller cost
(`2 < 5`), whereas under `Γ = 1` robustness `![0, 1]` attains `6` across `gammaCounterpart`,
`linearDualCounterpart`, and `linIntCounterpart`. -/
theorem fin2_linear_and_linInt_counterpart_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let uBar : ∀ _ : Fin 2, Fin 1 → ℝ := ![ ![2], ![5] ]
    let Δu : ∀ _ : Fin 2, Fin 1 → ℝ := ![ ![6], ![1] ]
    let l : (Fin 2 → ℝ) → ∀ _ : Fin 2, Fin 1 → ℝ := fun x i _ ↦ x i
    let f : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun i x u ↦ piDotPairing (Fin 1) u (l x i)
    let U_int : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)
    let A_sym : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Z_sym : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun i ↦ Set.Icc (-Δu i) (Δu i)
    let U_sym : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun i ↦ (fun ζ ↦ uBar i + A_sym i *ᵥ ζ) '' Z_sym i
    (∀ i : Fin 2, Convex ℝ (Z_sym i)) ∧ (∀ i : Fin 2, uBar i ∈ intrinsicInterior ℝ (U_sym i)) ∧
      (∀ i : Fin 2, 0 ≤ Δu i) ∧ (∀ x ∈ X, ∀ i : Fin 2, 0 ≤ l x i) ∧
      gammaCounterpart X f U_sym uBar 1 = 6 ∧ linearDualCounterpart X l A_sym Z_sym uBar 1 = 6 ∧
      gammaCounterpart X f U_int uBar 1 = 6 ∧ linIntCounterpart X uBar Δu l 1 = 6 := by
  intro X uBar Δu l f U_int A_sym Z_sym U_sym
  have hZ_sym : ∀ i : Fin 2, Convex ℝ (Z_sym i) := fun _ ↦ convex_Icc _ _
  have hΔu : ∀ i : Fin 2, 0 ≤ Δu i := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Δu]
  have hl : ∀ x ∈ X, ∀ i : Fin 2, 0 ≤ l x i := by
    rintro x (rfl | rfl) i j <;> fin_cases i <;> fin_cases j <;> norm_num [l]
  have huBar_int : ∀ i : Fin 2, uBar i ∈ intrinsicInterior ℝ (U_sym i) := fun i ↦ by
    refine interior_subset_intrinsicInterior ?_; rw [mem_interior]
    refine ⟨Metric.ball (uBar i) 1, fun u hu ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hb := abs_lt.mp
      ((Real.norm_eq_abs ((u - uBar i) 0) ▸ norm_le_pi_norm (u - uBar i) 0).trans_lt hu)
    simp only [Pi.sub_apply] at hb
    have hΔ1 : (1 : ℝ) ≤ Δu i 0 := by fin_cases i <;> norm_num [Δu]
    refine ⟨u - uBar i, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · fin_cases j; change -Δu i 0 ≤ u 0 - uBar i 0; linarith
    · fin_cases j; change u 0 - uBar i 0 ≤ Δu i 0; linarith
    · ext j; fin_cases j; simp [A_sym]
  have hU_sym_eq : ∀ i : Fin 2, U_sym i = Set.Icc (uBar i - Δu i) (uBar i + Δu i) := fun i ↦ by
    ext u; constructor
    · rintro ⟨ζ, hζ, rfl⟩; simp only [A_sym, Matrix.one_mulVec]
      exact ⟨fun j ↦ by have := hζ.1 j; simp only [Pi.neg_apply] at this; dsimp; linarith,
        fun j ↦ by have := hζ.2 j; dsimp; linarith⟩
    · intro hu; refine ⟨u - uBar i, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, by simp [A_sym]⟩
      · have := hu.1 j; simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢; linarith
      · have := hu.2 j; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linarith
  have hdev_sym : ∀ x ∈ X, ∀ i : Fin 2,
      gammaDeviation (f i) (U_sym i) (uBar i) x = ((Δu i 0 * x i : ℝ) : EReal) := fun x hx i ↦ by
    have hmem : uBar i + Δu i ∈ U_sym i := by
      rw [hU_sym_eq i]; exact ⟨fun j ↦ by have h := hΔu i j; dsimp at h ⊢; linarith, le_rfl⟩
    have hatt : ∀ u ∈ U_sym i,
        piDotPairing (Fin 1) u (l x i) ≤ piDotPairing (Fin 1) (uBar i + Δu i) (l x i) :=
      fun u hu ↦ by
        rw [hU_sym_eq i] at hu; simp only [TauCeti.piDotPairing_apply]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hu.2 j) (hl x hx i j)
    have hsup : gammaTermSup (f i) (U_sym i) x =
        ((piDotPairing (Fin 1) (uBar i + Δu i) (l x i) : ℝ) : EReal) := le_antisymm
      (by rw [gammaTermSup_apply]; exact iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (hatt u hu))
      (le_gammaTermSup (f i) hmem x)
    rw [gammaDeviation_apply, hsup, ← EReal.coe_sub]; congr 1
    simp [f, TauCeti.piDotPairing_apply, l]
  have hdev_int : ∀ x ∈ X, ∀ i : Fin 2,
      gammaDeviation (f i) (U_int i) (uBar i) x = ((Δu i 0 * x i : ℝ) : EReal) := fun x hx i ↦ by
    have h := gammaDeviation_interval_piDotPairing (uBar i) (Δu i) (hΔu i) (hl x hx i)
    rw [gammaDeviation_apply, gammaTermSup_apply] at h ⊢
    simpa [U_int, f, TauCeti.piDotPairing_apply, l] using h
  have heval : ∀ U : ∀ _ : Fin 2, Set (Fin 1 → ℝ), (∀ i : Fin 2, uBar i ∈ U i) →
      (∀ x ∈ X, ∀ i : Fin 2, gammaDeviation (f i) (U i) (uBar i) x =
        ((Δu i 0 * x i : ℝ) : EReal)) → gammaCounterpart X f U uBar 1 = 6 :=
    fun U huBar hdev ↦ by
      rw [gammaCounterpart_apply]
      have hpt : ∀ x ∈ X, (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦
          S.card ≤ 1), gammaSubsetObj f U uBar S x) = (((∑ i : Fin 2, f i x (uBar i)) +
            Optimization.discreteBudgetMax 1 (fun i : Fin 2 ↦ Δu i 0 * x i) : ℝ) : EReal) :=
        fun x hx ↦ by
          have hfin : ∀ i : Fin 2, gammaDeviation (f i) (U i) (uBar i) x ≠ ⊤ := fun i ↦ by
            rw [hdev x hx i]; exact EReal.coe_ne_top _
          rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar 1 hfin]
          refine congrArg Real.toEReal (congrArg (_ + ·) (congrArg
            (Optimization.discreteBudgetMax 1)
            (funext fun i ↦ by rw [hdev x hx i, EReal.toReal_coe])))
      have hd1 : Optimization.discreteBudgetMax 1
          (fun i : Fin 2 ↦ Δu i 0 * (![1, 0] : Fin 2 → ℝ) i) = 6 := by
        rw [show (fun i : Fin 2 ↦ Δu i 0 * (![1, 0] : Fin 2 → ℝ) i) = ![6, 0] from by
          ext i; fin_cases i <;> norm_num [Δu], discreteBudgetMax_fin2_unit (by norm_num)]; norm_num
      have hd2 : Optimization.discreteBudgetMax 1
          (fun i : Fin 2 ↦ Δu i 0 * (![0, 1] : Fin 2 → ℝ) i) = 1 := by
        rw [show (fun i : Fin 2 ↦ Δu i 0 * (![0, 1] : Fin 2 → ℝ) i) = ![0, 1] from by
          ext i; fin_cases i <;> norm_num [Δu], discreteBudgetMax_fin2_unit le_rfl]; norm_num
      rw [iInf_pair, hpt _ (Or.inl rfl), hpt _ (Or.inr rfl), hd1, hd2, Fin.sum_univ_two,
        Fin.sum_univ_two, ← coe_min_ereal]
      exact congrArg Real.toEReal (by simp [f, TauCeti.piDotPairing_apply, l, uBar]; norm_num)
  have huBar_sym : ∀ i : Fin 2, uBar i ∈ U_sym i := fun i ↦ intrinsicInterior_subset (huBar_int i)
  have huBar_int_mem : ∀ i : Fin 2, uBar i ∈ U_int i :=
    fun i ↦ ⟨le_rfl, fun j ↦ le_add_of_nonneg_right (hΔu i j)⟩
  have hgsym : gammaCounterpart X f U_sym uBar 1 = 6 := heval U_sym huBar_sym hdev_sym
  have hgint : gammaCounterpart X f U_int uBar 1 = 6 := heval U_int huBar_int_mem hdev_int
  exact ⟨hZ_sym, huBar_int, hΔu, hl, hgsym,
    (gammaCounterpart_eq_linearDualCounterpart X l A_sym Z_sym uBar hZ_sym huBar_int
      (le_refl 1)).symm.trans hgsym,
    hgint, (gammaCounterpart_eq_linIntCounterpart uBar hΔu hl (le_refl 1)).symm.trans hgint⟩

/-- Non-vacuity witness on `Fin 2` at budget `Γ = 1` for
`gammaCounterpart_eq_linIntCounterpart_of_eqOn` and `sInf_gammaCounterpart_eq_iInf_linInt_of_eqOn`:
with `X = {![1, 0], ![0, 1]}`, `uBar = ![ ![2], ![5] ]`, `Δu = ![ ![6], ![1] ]`,
`l x i = ![x i]`, and `U_int i = Set.Icc (uBar i) (uBar i + Δu i)`, the piecewise-linear
objective `f i x u = TauCeti.piDotPairing (Fin 1) u (l x i) + max 0 (u 0 - (uBar i 0 + Δu i 0))`
agrees with `TauCeti.piDotPairing (Fin 1) u (l x i)` on `U_int i` while strictly differing at
`uBar 0 + Δu 0 + 1 ∉ U_int 0`, and both `gammaCounterpart` and its real-valued `sInf` reformulation
evaluate to `6`. -/
theorem fin2_linear_eqOn_counterpart_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let uBar : ∀ _ : Fin 2, Fin 1 → ℝ := ![ ![2], ![5] ]
    let Δu : ∀ _ : Fin 2, Fin 1 → ℝ := ![ ![6], ![1] ]
    let l : (Fin 2 → ℝ) → ∀ _ : Fin 2, Fin 1 → ℝ := fun x i _ ↦ x i
    let U_int : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)
    let f : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun i x u ↦ piDotPairing (Fin 1) u (l x i) + max 0 (u 0 - (uBar i 0 + Δu i 0))
    X.Nonempty ∧ (∀ i : Fin 2, 0 ≤ Δu i) ∧ (∀ x ∈ X, ∀ i : Fin 2, 0 ≤ l x i) ∧
      (∀ x ∈ X, ∀ i : Fin 2, ∀ u ∈ U_int i, f i x u = piDotPairing (Fin 1) u (l x i)) ∧
      f 0 ![1, 0] (uBar 0 + Δu 0 + 1) ≠
        piDotPairing (Fin 1) (uBar 0 + Δu 0 + 1) (l ![1, 0] 0) ∧
      BddBelow ((fun x ↦ (∑ i : Fin 2, f i x (uBar i)) +
        Optimization.discreteBudgetMax 1 (fun i ↦
          sSup (f i x '' U_int i) - f i x (uBar i))) '' X) ∧
      gammaCounterpart X f U_int uBar 1 = linIntCounterpart X uBar Δu l 1 ∧
      gammaCounterpart X f U_int uBar 1 = 6 ∧
      sInf ((fun x ↦ (∑ i : Fin 2, f i x (uBar i)) +
        Optimization.discreteBudgetMax 1 (fun i ↦
          sSup (f i x '' U_int i) - f i x (uBar i))) '' X) =
        ⨅ k : Option (Fin 2),
          ⨅ Q : {Q : Finset (Fin 2) // (linIntPartitionSet X Δu l k Q).Nonempty},
            sInf ((fun x ↦ (1 : ℝ) *
              Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (Fin 1) (Δu j) (l x j)) +
              (∑ i : Fin 2, piDotPairing (Fin 1) (uBar i) (l x i)) +
              ∑ q ∈ Q.1, (piDotPairing (Fin 1) (Δu q) (l x q) -
                Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (Fin 1) (Δu j) (l x j)))) ''
              linIntPartitionSet X Δu l k Q.1) ∧
      sInf ((fun x ↦ (∑ i : Fin 2, f i x (uBar i)) +
        Optimization.discreteBudgetMax 1 (fun i ↦
          sSup (f i x '' U_int i) - f i x (uBar i))) '' X) = 6 := by
  intro X uBar Δu l U_int f
  have hX : X.Nonempty := ⟨![1, 0], Or.inl rfl⟩
  have hΔu : ∀ i : Fin 2, 0 ≤ Δu i := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Δu]
  have hl : ∀ x ∈ X, ∀ i : Fin 2, 0 ≤ l x i := by
    rintro x (rfl | rfl) i j <;> fin_cases i <;> fin_cases j <;> norm_num [l]
  have hf_eq : ∀ x ∈ X, ∀ i : Fin 2, ∀ u ∈ U_int i, f i x u = piDotPairing (Fin 1) u (l x i) := by
    intro x _ i u hu
    have hle : u 0 - (uBar i 0 + Δu i 0) ≤ 0 := sub_nonpos.mpr (hu.2 0)
    simp [f, max_eq_left hle]
  have hf_ne : f 0 ![1, 0] (uBar 0 + Δu 0 + 1) ≠
      piDotPairing (Fin 1) (uBar 0 + Δu 0 + 1) (l ![1, 0] 0) := by
    simp [f, uBar, Δu, Matrix.vecHead]
  have huBar_mem : ∀ i : Fin 2, uBar i ∈ U_int i :=
    fun i ↦ ⟨le_rfl, fun j ↦ le_add_of_nonneg_right (hΔu i j)⟩
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦
    (∑ i : Fin 2, f i x (uBar i)) +
      Optimization.discreteBudgetMax 1 (fun i ↦ sSup (f i x '' U_int i) - f i x (uBar i))
  have hg_eval : ∀ x ∈ X, g x =
      (∑ i : Fin 2, piDotPairing (Fin 1) (uBar i) (l x i)) +
        Optimization.discreteBudgetMax 1 (fun i ↦ Δu i 0 * x i) := fun x hx ↦ by
    have hsum : (∑ i : Fin 2, f i x (uBar i)) =
        ∑ i : Fin 2, piDotPairing (Fin 1) (uBar i) (l x i) :=
      Finset.sum_congr rfl fun i _ ↦ hf_eq x hx i (uBar i) (huBar_mem i)
    have hdev : (fun i : Fin 2 ↦ sSup (f i x '' U_int i) - f i x (uBar i)) =
        fun i : Fin 2 ↦ Δu i 0 * x i := funext fun i ↦ by
      rw [Set.image_congr (hf_eq x hx i), hf_eq x hx i (uBar i) (huBar_mem i),
        (isGreatest_piDotPairing_Icc (uBar i) (Δu i) (hΔu i) (hl x hx i)).csSup_eq,
        map_add, LinearMap.add_apply, add_sub_cancel_left]
      simp [TauCeti.piDotPairing_apply, l]
    dsimp [g]; rw [hsum, hdev]
  have hg1 : g ![1, 0] = 8 := by
    rw [hg_eval _ (Or.inl rfl)]
    have hd1 : Optimization.discreteBudgetMax 1
        (fun i : Fin 2 ↦ Δu i 0 * (![1, 0] : Fin 2 → ℝ) i) = 6 := by
      rw [show (fun i : Fin 2 ↦ Δu i 0 * (![1, 0] : Fin 2 → ℝ) i) = ![6, 0] from by
        ext i; fin_cases i <;> norm_num [Δu], discreteBudgetMax_fin2_unit (by norm_num)]; norm_num
    rw [hd1, Fin.sum_univ_two]; simp [TauCeti.piDotPairing_apply, uBar, l]; norm_num
  have hg2 : g ![0, 1] = 6 := by
    rw [hg_eval _ (Or.inr rfl)]
    have hd2 : Optimization.discreteBudgetMax 1
        (fun i : Fin 2 ↦ Δu i 0 * (![0, 1] : Fin 2 → ℝ) i) = 1 := by
      rw [show (fun i : Fin 2 ↦ Δu i 0 * (![0, 1] : Fin 2 → ℝ) i) = ![0, 1] from by
        ext i; fin_cases i <;> norm_num [Δu], discreteBudgetMax_fin2_unit le_rfl]; norm_num
    rw [hd2, Fin.sum_univ_two]; simp [TauCeti.piDotPairing_apply, uBar, l]; norm_num
  have himg : g '' X = {8, 6} := by
    change g '' {![1, 0], ![0, 1]} = {8, 6}
    rw [Set.image_pair, hg1, hg2]
  have hbdd : BddBelow (g '' X) := by
    rw [himg]; exact Set.Finite.bddBelow (Set.toFinite _)
  have hsInf_val : sInf (g '' X) = 6 := by
    rw [himg, csInf_pair]; norm_num
  have hg_eq_lin : gammaCounterpart X f U_int uBar 1 = linIntCounterpart X uBar Δu l 1 :=
    gammaCounterpart_eq_linIntCounterpart_of_eqOn f uBar hΔu hl hf_eq (le_refl 1)
  have hg_val : gammaCounterpart X f U_int uBar 1 = 6 :=
    hg_eq_lin.trans fin2_linear_and_linInt_counterpart_witness.2.2.2.2.2.2.2
  have hsInf_eq_iInf : sInf (g '' X) =
      ⨅ k : Option (Fin 2),
        ⨅ Q : {Q : Finset (Fin 2) // (linIntPartitionSet X Δu l k Q).Nonempty},
          sInf ((fun x ↦ (1 : ℝ) *
            Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (Fin 1) (Δu j) (l x j)) +
            (∑ i : Fin 2, piDotPairing (Fin 1) (uBar i) (l x i)) +
            ∑ q ∈ Q.1, (piDotPairing (Fin 1) (Δu q) (l x q) -
              Option.elim k (0 : ℝ) (fun j ↦ piDotPairing (Fin 1) (Δu j) (l x j)))) ''
            linIntPartitionSet X Δu l k Q.1) := by
    simpa [g, U_int] using
      sInf_gammaCounterpart_eq_iInf_linInt_of_eqOn hX f uBar hΔu hl hf_eq 1 hbdd
  exact ⟨hX, hΔu, hl, hf_eq, hf_ne, hbdd, hg_eq_lin, hg_val, hsInf_eq_iInf, hsInf_val⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_01688
