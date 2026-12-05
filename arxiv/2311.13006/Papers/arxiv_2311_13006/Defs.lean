module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Agarwal, Eric Balkanski,
   "Learning-Augmented Dynamic Submodular Maximization", arXiv:2311.13006,
   https://arxiv.org/abs/2311.13006. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Learning-Augmented Dynamic Submodular Maximization

Shared definitions and foundational lemmas for the Lean 4 formalization of
Arpit Agarwal and Eric Balkanski, *Learning-Augmented Dynamic Submodular Maximization*
(`arXiv:2311.13006`).

## Main definitions

* `Papers.arxiv_2311_13006.optVal`: optimal value `max_{S ⊆ V, |S| ≤ k} f(S)` of a set function
  under a cardinality constraint `k`.
* `Papers.arxiv_2311_13006.setMarginalGain`: marginal gain `f(S ∪ T) - f(S)` of adding a finite
  set `T` to `S`, extending `Cslib.Algorithms.Lean.Submodular.marginalGain`.
* `Papers.arxiv_2311_13006.pmfExpect`: finite-support expectation `∑ x, (μ x).toReal * g x`
  built on `PMF` and `CslibFrontier.Probability.PMF.Expect`.
* `Papers.arxiv_2311_13006.PredictedStream`: dynamic element stream with actual and predicted
  insertion/deletion times, error set `E`, prediction error `η`, active set `V_t`, predicted
  window set `V̂_t`, predicted active set `V_t^1`, and unpredicted active set `V_t^2`.

## Main results

* `optVal_union_le_add`: subadditivity of `optVal` across a union `N₁ ∪ N₂` for nonnegative
  monotone submodular functions.
* `setMarginalGain_le_sum_marginalGain` and `setMarginalGain_anti_left`: subadditivity and
  antitonicity of set marginal gains.
* `telescoping_sdiff_eq_sum`: telescoping expansion of `f(L.toFinset \ D) - f ∅` along an ordered
  insertion list `L`, used across Appendices B and C.
* `PredictedStream.mem_predWindowSet_iff_exists_window`: exact characterization of `V̂_t` as the
  union of predicted active sets over the `[t - w, t + w]` window.
-/

public section

namespace Papers.arxiv_2311_13006

open Cslib.Algorithms.Lean.Submodular

/-! ## Optimal cardinality-constrained value -/

section OptVal

variable {α : Type*}

/-- The nonempty family of subsets of `V` having cardinality at most `k`. -/
def feasibleSubsets (V : Finset α) (k : ℕ) : Finset (Finset α) :=
  V.powerset.filter fun S ↦ S.card ≤ k

/-- Membership characterization for `feasibleSubsets`. -/
theorem mem_feasibleSubsets {V S : Finset α} {k : ℕ} :
    S ∈ feasibleSubsets V k ↔ S ⊆ V ∧ S.card ≤ k := by
  simp [feasibleSubsets, Finset.mem_powerset]

/-- The empty set is always feasible, so `feasibleSubsets V k` is nonempty. -/
theorem feasibleSubsets_nonempty (V : Finset α) (k : ℕ) :
    (feasibleSubsets V k).Nonempty :=
  ⟨∅, mem_feasibleSubsets.mpr ⟨Finset.empty_subset V, Nat.zero_le k⟩⟩

/-- Optimal value `OPT_k(V) = max_{S ⊆ V, |S| ≤ k} f(S)` of a real-valued set function `f`
over subsets of `V` of size at most `k`. -/
noncomputable def optVal (f : Finset α → ℝ) (V : Finset α) (k : ℕ) : ℝ :=
  (feasibleSubsets V k).sup' (feasibleSubsets_nonempty V k) f

/-- Every feasible subset `S ⊆ V` with `|S| ≤ k` has value at most `optVal f V k`. -/
theorem le_optVal (f : Finset α → ℝ) {V S : Finset α} {k : ℕ}
    (hSV : S ⊆ V) (hcard : S.card ≤ k) :
    f S ≤ optVal f V k :=
  Finset.le_sup' f (mem_feasibleSubsets.mpr ⟨hSV, hcard⟩)

/-- Upper bound criterion for `optVal`. -/
theorem optVal_le (f : Finset α → ℝ) {V : Finset α} {k : ℕ} {c : ℝ}
    (hc : ∀ S ⊆ V, S.card ≤ k → f S ≤ c) :
    optVal f V k ≤ c :=
  Finset.sup'_le (feasibleSubsets_nonempty V k) f fun S hS ↦
    let ⟨hSV, hcard⟩ := mem_feasibleSubsets.mp hS
    hc S hSV hcard

/-- Attainment of `optVal`: there exists an optimal feasible subset `O ⊆ V` with `|O| ≤ k`
and `f O = optVal f V k`. -/
theorem exists_eq_optVal (f : Finset α → ℝ) (V : Finset α) (k : ℕ) :
    ∃ O ⊆ V, O.card ≤ k ∧ f O = optVal f V k := by
  obtain ⟨O, hO, hmax⟩ := Finset.exists_mem_eq_sup' (feasibleSubsets_nonempty V k) f
  obtain ⟨hOV, hcard⟩ := mem_feasibleSubsets.mp hO
  exact ⟨O, hOV, hcard, hmax.symm⟩

/-- Monotonicity of `optVal` in the ground set `V`. -/
theorem optVal_mono (f : Finset α → ℝ) {V₁ V₂ : Finset α} {k : ℕ} (hV : V₁ ⊆ V₂) :
    optVal f V₁ k ≤ optVal f V₂ k :=
  optVal_le f fun _ hSV₁ hcard ↦ le_optVal f (hSV₁.trans hV) hcard

/-- Nonnegativity of `optVal` whenever `0 ≤ f ∅`. -/
theorem optVal_nonneg {f : Finset α → ℝ} (hf0 : 0 ≤ f ∅) (V : Finset α) (k : ℕ) :
    0 ≤ optVal f V k :=
  hf0.trans (le_optVal f (Finset.empty_subset V) (Nat.zero_le k))

/-- Subadditivity of `optVal` across a union `N₁ ∪ N₂` for nonnegative monotone submodular
functions. -/
theorem optVal_union_le_add [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    (N₁ N₂ : Finset α) (k : ℕ) :
    optVal f (N₁ ∪ N₂) k ≤ optVal f N₁ k + optVal f N₂ k := by
  refine optVal_le f fun O hO hk ↦ ?_
  have hOeq : O = (O ∩ N₁) ∪ (O ∩ N₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hO]
  have hsub := hf (O ∩ N₁) (O ∩ N₂)
  have hnonneg : 0 ≤ f ((O ∩ N₁) ∩ (O ∩ N₂)) :=
    nonneg_of_empty_nonneg_of_monotone hf0 hmono _
  have h1 : f (O ∩ N₁) ≤ optVal f N₁ k :=
    le_optVal f Finset.inter_subset_right
      ((Finset.card_le_card Finset.inter_subset_left).trans hk)
  have h2 : f (O ∩ N₂) ≤ optVal f N₂ k :=
    le_optVal f Finset.inter_subset_right
      ((Finset.card_le_card Finset.inter_subset_left).trans hk)
  rw [hOeq]
  linarith

end OptVal

/-! ## Set marginal gains and telescoping under deletions -/

section MarginalGain

variable {α : Type*} [DecidableEq α]

/-- Marginal gain `f_S(T) = f(S ∪ T) - f(S)` of adding a finite set `T` to `S`. -/
def setMarginalGain (f : Finset α → ℝ) (S T : Finset α) : ℝ :=
  f (S ∪ T) - f S

/-- Unfolding `setMarginalGain` to `f (S ∪ T) - f S`. -/
theorem setMarginalGain_eq (f : Finset α → ℝ) (S T : Finset α) :
    setMarginalGain f S T = f (S ∪ T) - f S := by
  rfl

/-- Marginal gain of the empty set is `0`. -/
@[simp] theorem setMarginalGain_empty (f : Finset α → ℝ) (S : Finset α) :
    setMarginalGain f S ∅ = 0 := by
  simp [setMarginalGain]

/-- Marginal gain of a singleton agrees with `Cslib.Algorithms.Lean.Submodular.marginalGain`. -/
@[simp] theorem setMarginalGain_singleton (f : Finset α → ℝ) (S : Finset α) (x : α) :
    setMarginalGain f S {x} = marginalGain f S x := by
  simp [setMarginalGain, marginalGain, Finset.union_singleton]

/-- Nonnegativity of `setMarginalGain` for monotone functions. -/
theorem setMarginalGain_nonneg_of_monotone {f : Finset α → ℝ} (hmono : Monotone f)
    (S T : Finset α) :
    0 ≤ setMarginalGain f S T :=
  sub_nonneg.mpr (hmono Finset.subset_union_left)

/-- Subadditivity of `setMarginalGain` over single-element marginal gains in `T \ S`. -/
theorem setMarginalGain_le_sum_marginalGain_sdiff {f : Finset α → ℝ}
    (hf : IsSubmodular f) (S T : Finset α) :
    setMarginalGain f S T ≤ ∑ x ∈ T \ S, marginalGain f S x :=
  hf.sub_le_sum_marginalGain_sdiff S T

/-- Subadditivity of `setMarginalGain` over all elements of `T` for monotone submodular `f`. -/
theorem setMarginalGain_le_sum_marginalGain {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (S T : Finset α) :
    setMarginalGain f S T ≤ ∑ x ∈ T, marginalGain f S x := by
  refine (setMarginalGain_le_sum_marginalGain_sdiff hf S T).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ ↦
    marginalGain_nonneg_of_monotone hmono S x

/-- Subadditivity of `setMarginalGain` in the second argument:
`f_S(T₁ ∪ T₂) ≤ f_S(T₁) + f_S(T₂)` for monotone submodular `f`. -/
theorem setMarginalGain_union_le {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (S T₁ T₂ : Finset α) :
    setMarginalGain f S (T₁ ∪ T₂) ≤ setMarginalGain f S T₁ + setMarginalGain f S T₂ := by
  have hsub := hf (S ∪ T₁) (S ∪ T₂)
  have hU : (S ∪ T₁) ∪ (S ∪ T₂) = S ∪ (T₁ ∪ T₂) := by
    ext x
    simp [or_left_comm]
  have hI : S ⊆ (S ∪ T₁) ∩ (S ∪ T₂) :=
    Finset.subset_inter Finset.subset_union_left Finset.subset_union_left
  have hmon := hmono hI
  rw [hU] at hsub
  simp only [setMarginalGain]
  linarith

/-- Diminishing returns for set marginal gains: if `A ⊆ B` and `f` is monotone submodular,
then `f_B(T) ≤ f_A(T)`. -/
theorem setMarginalGain_anti_left {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) {A B : Finset α} (hAB : A ⊆ B) (T : Finset α) :
    setMarginalGain f B T ≤ setMarginalGain f A T := by
  have hsub := hf B (A ∪ T)
  have hU : B ∪ (A ∪ T) = B ∪ T := by
    ext x
    simp only [Finset.mem_union]
    exact ⟨fun h ↦ h.elim Or.inl fun h2 ↦ h2.elim (fun hx ↦ Or.inl (hAB hx)) Or.inr,
      fun h ↦ h.elim Or.inl fun hx ↦ Or.inr (Or.inr hx)⟩
  have hI : A ⊆ B ∩ (A ∪ T) :=
    Finset.subset_inter hAB Finset.subset_union_left
  have hmon := hmono hI
  rw [hU] at hsub
  simp only [setMarginalGain]
  linarith

/-- Telescoping expansion of `f(L.toFinset \ D) - f ∅` along a list `L` with no duplicates. -/
theorem telescoping_sdiff_eq_sum (f : Finset α → ℝ) (D : Finset α) :
    ∀ (L : List α), L.Nodup →
      f (L.toFinset \ D) - f ∅ =
        ∑ i : Fin L.length,
          if L.get i ∉ D then
            marginalGain f ((L.take i.1).toFinset \ D) (L.get i)
          else 0 := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _
    simp
  | append_singleton L x ih =>
    intro hnd
    have hndL : L.Nodup := (List.nodup_append.mp hnd).1
    have hlen : (L ++ [x]).length = L.length + 1 := by simp
    have hsplit :
        ∑ i : Fin (L ++ [x]).length,
          (if (L ++ [x]).get i ∉ D then
            marginalGain f (((L ++ [x]).take i.1).toFinset \ D) ((L ++ [x]).get i)
          else 0) =
        (∑ i : Fin L.length,
          if L.get i ∉ D then
            marginalGain f ((L.take i.1).toFinset \ D) (L.get i)
          else 0) +
        (if x ∉ D then marginalGain f (L.toFinset \ D) x else 0) := by
      let g : Fin (L.length + 1) → ℝ := fun j ↦
        let i : Fin (L ++ [x]).length := j.cast hlen.symm
        if (L ++ [x]).get i ∉ D then
          marginalGain f (((L ++ [x]).take i.1).toFinset \ D) ((L ++ [x]).get i)
        else 0
      have hrew :
          (∑ i : Fin (L ++ [x]).length,
            if (L ++ [x]).get i ∉ D then
              marginalGain f (((L ++ [x]).take i.1).toFinset \ D) ((L ++ [x]).get i)
            else 0) = ∑ j : Fin (L.length + 1), g j := by
        refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
        simp [g]
      rw [hrew, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.1 < L.length := i.2
        have hget : (L ++ [x]).get ((i.castSucc).cast hlen.symm) = L.get i := by
          simp [List.getElem_append_left hi]
        have htake : (L ++ [x]).take i.1 = L.take i.1 :=
          List.take_append_of_le_length (Nat.le_of_lt hi)
        simp only [g, Fin.val_cast, Fin.val_castSucc, hget, htake]
      · have hget : (L ++ [x]).get ((Fin.last L.length).cast hlen.symm) = x := by
          simp
        have htake : (L ++ [x]).take L.length = L := by
          simp
        simp only [g, Fin.val_cast, Fin.val_last, hget, htake]
    rw [hsplit, ← ih hndL]
    have htoFin : (L ++ [x]).toFinset = insert x L.toFinset := by
      ext y
      simp
    rw [htoFin]
    by_cases hxD : x ∈ D
    · have hsdiff : insert x L.toFinset \ D = L.toFinset \ D := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨hy, hyD⟩ ↦ ⟨hy.resolve_left (fun h ↦ hyD (h ▸ hxD)), hyD⟩,
          fun ⟨hy, hyD⟩ ↦ ⟨Or.inr hy, hyD⟩⟩
      simp [hxD, hsdiff]
    · have hsdiff : insert x L.toFinset \ D = insert x (L.toFinset \ D) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨hy, hyD⟩ ↦ hy.elim Or.inl fun h ↦ Or.inr ⟨h, hyD⟩,
          fun h ↦ h.elim (fun hy ↦ ⟨Or.inl hy, hy ▸ hxD⟩) fun ⟨hy, hyD⟩ ↦ ⟨Or.inr hy, hyD⟩⟩
      simp only [hxD, not_false_eq_true, ↓reduceIte, hsdiff, marginalGain]
      ring

end MarginalGain

/-! ## Finite-support PMF expectation helpers -/

section Expectation

variable {α β : Type*}

/-- Finite-support real-valued expectation `𝔼_{x ~ μ}[g(x)] = ∑ x, (μ x).toReal * g x`. -/
noncomputable def pmfExpect [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ :=
  ∑ x, (μ x).toReal * g x

/-- Unfolding `pmfExpect` as a finite sum. -/
theorem pmfExpect_eq_sum [Fintype α] (μ : PMF α) (g : α → ℝ) :
    pmfExpect μ g = ∑ x, (μ x).toReal * g x := by
  rfl

/-- The real probabilities of a finite-type `PMF` sum to `1`. -/
theorem sum_pmf_toReal_eq_one [Fintype α] (μ : PMF α) :
    ∑ x, (μ x).toReal = 1 := by
  have h := Cslib.Probability.PMF.sum_affine μ 1 0 (fun _ ↦ (0 : ℝ))
  simpa using h

/-- Expectation under a point mass `PMF.pure`. -/
@[simp] theorem pmfExpect_pure [Fintype α] (x : α) (g : α → ℝ) :
    pmfExpect (PMF.pure x) g = g x := by
  classical
  simp only [pmfExpect, PMF.pure_apply]
  have h :
      (∑ y : α, (if y = x then (1 : ENNReal) else 0).toReal * g y) =
        ∑ y : α, if y = x then g y else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  rw [h, Finset.sum_ite_eq']
  simp

/-- Expectation of a constant function is that constant. -/
@[simp] theorem pmfExpect_const [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  simp only [pmfExpect, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- Expectation under `PMF.map`, delegating to `Cslib.Probability.PMF.sum_map_mul`. -/
theorem pmfExpect_map [Fintype α] [Fintype β] (μ : PMF α) (h : α → β) (g : β → ℝ) :
    pmfExpect (μ.map h) g = pmfExpect μ (fun a ↦ g (h a)) :=
  Cslib.Probability.PMF.sum_map_mul μ h g

/-- Expectation under `PMF.bind`, delegating to `Cslib.Probability.PMF.sum_bind_mul`. -/
theorem pmfExpect_bind [Fintype α] [Fintype β] (μ : PMF α) (κ : α → PMF β) (g : β → ℝ) :
    pmfExpect (μ.bind κ) g = pmfExpect μ (fun a ↦ pmfExpect (κ a) g) :=
  Cslib.Probability.PMF.sum_bind_mul μ κ g

/-- Linearity: expectation of a sum. -/
theorem pmfExpect_add [Fintype α] (μ : PMF α) (g₁ g₂ : α → ℝ) :
    pmfExpect μ (fun x ↦ g₁ x + g₂ x) = pmfExpect μ g₁ + pmfExpect μ g₂ := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

/-- Linearity: expectation of a difference. -/
theorem pmfExpect_sub [Fintype α] (μ : PMF α) (g₁ g₂ : α → ℝ) :
    pmfExpect μ (fun x ↦ g₁ x - g₂ x) = pmfExpect μ g₁ - pmfExpect μ g₂ := by
  simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]

/-- Linearity: pulling out a scalar factor. -/
theorem pmfExpect_const_mul [Fintype α] (μ : PMF α) (c : ℝ) (g : α → ℝ) :
    pmfExpect μ (fun x ↦ c * g x) = c * pmfExpect μ g := by
  simp only [pmfExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of expectation over the support of `μ`. -/
theorem pmfExpect_mono_on_support [Fintype α] (μ : PMF α) {g₁ g₂ : α → ℝ}
    (h : ∀ x ∈ μ.support, g₁ x ≤ g₂ x) :
    pmfExpect μ g₁ ≤ pmfExpect μ g₂ := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg
  · have h0 : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [h0]

/-- Monotonicity of expectation for pointwise-ordered functions. -/
theorem pmfExpect_mono [Fintype α] (μ : PMF α) {g₁ g₂ : α → ℝ}
    (h : ∀ x, g₁ x ≤ g₂ x) :
    pmfExpect μ g₁ ≤ pmfExpect μ g₂ :=
  pmfExpect_mono_on_support μ fun x _ ↦ h x

/-- Jensen's inequality for `max`: `max (𝔼[g₁]) (𝔼[g₂]) ≤ 𝔼[max g₁ g₂]`. -/
theorem max_pmfExpect_le_pmfExpect_max [Fintype α] (μ : PMF α) (g₁ g₂ : α → ℝ) :
    max (pmfExpect μ g₁) (pmfExpect μ g₂) ≤ pmfExpect μ (fun x ↦ max (g₁ x) (g₂ x)) :=
  max_le (pmfExpect_mono μ fun _ ↦ le_max_left _ _) (pmfExpect_mono μ fun _ ↦ le_max_right _ _)

/-- Expectation under `Cslib.Probability.PMF.uniformOfFinset` equals the uniform average. -/
theorem pmfExpect_uniformOfFinset [Fintype α]
    (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.uniformOfFinset s hs) g =
      (∑ x ∈ s, g x) / (s.card : ℝ) := by
  classical
  simp only [pmfExpect, Cslib.Probability.PMF.uniformOfFinset_apply]
  trans (∑ x : α, if x ∈ s then (s.card : ℝ)⁻¹ * g x else 0)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
      div_eq_inv_mul]

end Expectation

/-! ## Dynamic streams with insertion/deletion time predictions -/

/-- A finite dynamic stream with actual and predicted insertion/deletion times, together with
the prediction window parameter `w` (`main.tex:547-566`, `608-631`).

Each element `a ∈ ground` has actual active interval `[insTime a, delTime a)` and predicted
active interval `[predInsTime a, predDelTime a)`. In a sequential dynamic stream, each integer
time step corresponds to at most one predicted event (either a predicted insertion or a predicted
deletion of a single element). -/
@[ext]
structure PredictedStream (α : Type*) where
  /-- Finite ground universe of elements appearing in the stream. -/
  ground : Finset α
  /-- Window tolerance parameter `w ≥ 0`. -/
  w : ℕ
  /-- Actual insertion time `t_a^+`. -/
  insTime : α → ℤ
  /-- Actual deletion time `t_a^-`. -/
  delTime : α → ℤ
  /-- Predicted insertion time `t̂_a^+`. -/
  predInsTime : α → ℤ
  /-- Predicted deletion time `t̂_a^-`. -/
  predDelTime : α → ℤ
  /-- Every element is actually inserted strictly before it is deleted. -/
  ins_lt_del : ∀ a ∈ ground, insTime a < delTime a
  /-- Every element is predicted to be inserted strictly before it is deleted. -/
  predIns_lt_predDel : ∀ a ∈ ground, predInsTime a < predDelTime a
  /-- At most one element is predicted to be inserted at any given time step. -/
  predIns_inj : Set.InjOn predInsTime (ground : Set α)
  /-- At most one element is predicted to be deleted at any given time step. -/
  predDel_inj : Set.InjOn predDelTime (ground : Set α)
  /-- No time step hosts both a predicted insertion and a predicted deletion. -/
  predIns_ne_predDel : ∀ a ∈ ground, ∀ b ∈ ground, predInsTime a ≠ predDelTime b

namespace PredictedStream

section BasicSets

variable {α : Type*} (S : PredictedStream α)

/-- Error set `E = {a ∈ V : |t̂_a^+ - t_a^+| > w ∨ |t̂_a^- - t_a^-| > w}` (`main.tex:547`). -/
def errorSet : Finset α :=
  S.ground.filter fun a ↦
    (S.w : ℤ) < |S.predInsTime a - S.insTime a| ∨
      (S.w : ℤ) < |S.predDelTime a - S.delTime a|

/-- Prediction error `η = |E|` (`main.tex:549`). -/
def predError : ℕ :=
  S.errorSet.card

/-- Actual active set `V_t = {a ∈ V : t_a^+ ≤ t ∧ t_a^- > t}` at time `t` (`main.tex:551`). -/
def activeSet (t : ℤ) : Finset α :=
  S.ground.filter fun a ↦ S.insTime a ≤ t ∧ t < S.delTime a

/-- Predicted window set `V̂_t = {a ∈ V : t̂_a^+ ≤ t + w ∧ t̂_a^- > t - w}` at time `t`,
matching the union of predicted active sets over `[t - w, t + w]` (`main.tex:559,566`). -/
def predWindowSet (t : ℤ) : Finset α :=
  S.ground.filter fun a ↦ S.predInsTime a ≤ t + S.w ∧ t - S.w < S.predDelTime a

/-- Inclusive-lower-bound variant `{a ∈ V : t̂_a^+ ≤ t + w ∧ t̂_a^- ≥ t - w}` written in
`main.tex:554`, retained to verify the off-by-one boundary note. -/
def predWindowSetInclusive (t : ℤ) : Finset α :=
  S.ground.filter fun a ↦ S.predInsTime a ≤ t + S.w ∧ t - S.w ≤ S.predDelTime a

/-- Membership in `errorSet`. -/
theorem mem_errorSet {a : α} :
    a ∈ S.errorSet ↔
      a ∈ S.ground ∧
        ((S.w : ℤ) < |S.predInsTime a - S.insTime a| ∨
          (S.w : ℤ) < |S.predDelTime a - S.delTime a|) := by
  simp [errorSet]

/-- The prediction error `η` equals the cardinality of `errorSet`. -/
theorem predError_eq_card : S.predError = S.errorSet.card := by
  rfl

/-- Membership in `activeSet t`. -/
theorem mem_activeSet {t : ℤ} {a : α} :
    a ∈ S.activeSet t ↔ a ∈ S.ground ∧ S.insTime a ≤ t ∧ t < S.delTime a := by
  simp [activeSet]

/-- Membership in `predWindowSet t`. -/
theorem mem_predWindowSet {t : ℤ} {a : α} :
    a ∈ S.predWindowSet t ↔
      a ∈ S.ground ∧ S.predInsTime a ≤ t + S.w ∧ t - S.w < S.predDelTime a := by
  simp [predWindowSet]

/-- Membership in `predWindowSetInclusive t`. -/
theorem mem_predWindowSetInclusive {t : ℤ} {a : α} :
    a ∈ S.predWindowSetInclusive t ↔
      a ∈ S.ground ∧ S.predInsTime a ≤ t + S.w ∧ t - S.w ≤ S.predDelTime a := by
  simp [predWindowSetInclusive]

/-- Exact window-union characterization: `a ∈ V̂_t` iff `a` is predicted to be active at some
integer time step `i ∈ [t - w, t + w]`. -/
theorem mem_predWindowSet_iff_exists_window {t : ℤ} {a : α} :
    a ∈ S.predWindowSet t ↔
      a ∈ S.ground ∧
        ∃ i : ℤ, t - S.w ≤ i ∧ i ≤ t + S.w ∧ S.predInsTime a ≤ i ∧ i < S.predDelTime a := by
  rw [mem_predWindowSet]
  constructor
  · rintro ⟨ha, hins, hdel⟩
    refine ⟨ha, max (S.predInsTime a) (t - S.w), le_max_right _ _, ?_, le_max_left _ _, ?_⟩
    · exact max_le hins (by omega)
    · exact max_lt (S.predIns_lt_predDel a ha) hdel
  · rintro ⟨ha, i, hlo, hhi, hins, hdel⟩
    exact ⟨ha, hins.trans hhi, lt_of_le_of_lt hlo hdel⟩

end BasicSets

section PartitionSets

variable {α : Type*} [DecidableEq α] (S : PredictedStream α)

/-- Predicted active set `V_t^1 = V_t ∩ V̂_t` at time `t` (`main.tex:574-578`). -/
def predictedActive (t : ℤ) : Finset α :=
  S.activeSet t ∩ S.predWindowSet t

/-- Unpredicted active set `V_t^2 = V_t \ V̂_t` at time `t` (`main.tex:608`). -/
def unpredictedActive (t : ℤ) : Finset α :=
  S.activeSet t \ S.predWindowSet t

/-- Membership in `predictedActive t`. -/
theorem mem_predictedActive {t : ℤ} {a : α} :
    a ∈ S.predictedActive t ↔ a ∈ S.activeSet t ∧ a ∈ S.predWindowSet t := by
  simp [predictedActive]

/-- Membership in `unpredictedActive t`. -/
theorem mem_unpredictedActive {t : ℤ} {a : α} :
    a ∈ S.unpredictedActive t ↔ a ∈ S.activeSet t ∧ a ∉ S.predWindowSet t := by
  simp [unpredictedActive]

/-- `V_t^1 ⊆ V_t`. -/
theorem predictedActive_subset_activeSet (t : ℤ) :
    S.predictedActive t ⊆ S.activeSet t :=
  Finset.inter_subset_left

/-- `V_t^2 ⊆ V_t`. -/
theorem unpredictedActive_subset_activeSet (t : ℤ) :
    S.unpredictedActive t ⊆ S.activeSet t :=
  Finset.sdiff_subset

/-- `V_t^1` and `V_t^2` partition `V_t`: their union is `V_t`. -/
theorem predictedActive_union_unpredictedActive (t : ℤ) :
    S.predictedActive t ∪ S.unpredictedActive t = S.activeSet t := by
  ext a
  simp only [predictedActive, unpredictedActive, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff]
  tauto

/-- `V_t^1` and `V_t^2` are disjoint. -/
theorem disjoint_predictedActive_unpredictedActive (t : ℤ) :
    Disjoint (S.predictedActive t) (S.unpredictedActive t) := by
  exact Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2

/-- `V̂_t \ V_t^1` equals `V̂_t \ V_t` (`main.tex:575`). -/
theorem predWindowSet_sdiff_predictedActive (t : ℤ) :
    S.predWindowSet t \ S.predictedActive t = S.predWindowSet t \ S.activeSet t := by
  ext a
  simp only [predictedActive, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- `V̂_t \ (V̂_t \ V_t^1)` equals `V_t^1` (`main.tex:577`). -/
theorem predWindowSet_sdiff_sdiff_predictedActive (t : ℤ) :
    S.predWindowSet t \ (S.predWindowSet t \ S.predictedActive t) = S.predictedActive t := by
  ext a
  simp only [predictedActive, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- For any summary `P ⊆ V̂_t`, `P \ (V̂_t \ V_t^1) = P ∩ V_t^1` (`main.tex:574`). -/
theorem summary_sdiff_eq_inter_predictedActive {t : ℤ} {P : Finset α}
    (hP : P ⊆ S.predWindowSet t) :
    P \ (S.predWindowSet t \ S.predictedActive t) = P ∩ S.predictedActive t := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · rintro ⟨haP, hnot⟩
    refine ⟨haP, ?_⟩
    by_contra h1
    exact hnot ⟨hP haP, h1⟩
  · rintro ⟨haP, ha1⟩
    exact ⟨haP, fun h ↦ h.2 ha1⟩

end PartitionSets

end PredictedStream

end Papers.arxiv_2311_13006
