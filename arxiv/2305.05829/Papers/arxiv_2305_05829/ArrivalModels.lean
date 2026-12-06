module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, "Constant Approximation for
   Network Revenue Management with Markovian-Correlated Customer Arrivals", arXiv:2305.05829
   (v1), https://arxiv.org/abs/2305.05829v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05829.HighVarianceLP
public import Papers.arxiv_2305_05829.Model

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Specializations to Non-Stationary and Correlated Arrival Models

Formalizes the arrival-model embeddings from Section 1.1 and Appendix A (`sec:Corremodel`) of
Jiashuo Jiang's *"Constant Approximation for Network Revenue Management with Markovian-Correlated
Customer Arrivals"* (`arXiv:2305.05829v1`) for independent non-stationary arrivals, random-order
`INDEP` and `CORREL` arrivals, exogenous-state stochastic processes, and high-variance arrivals.

## Source correspondence

* Appendix A (`sec:Corremodel`), independent non-stationary: `indepNRMInstance`,
  `indep_marginalPMF_eq`, `indep_pathPMF_apply`.
* Appendix A (`sec:Corremodel`), `INDEP` / `CORREL` random-order: `PrefixCountState`,
  `prefixSeqWeight`, `sum_prefixSeqWeight_add_unitCount`, `randomOrderNRMInstance`,
  `randomOrder_prefixPathPMF_apply`, `randomOrder_prefixPathPMF_perm`,
  `randomOrder_fullArrivalCount_prob`, `indepJointCount`, `correlJointCount`.
* Appendix A (`sec:Corremodel`), exogenous-state process: `HistoryState`, `exogNRMInstance`,
  `exog_pathPMF_map_last_eq`, `exog_pathPMF_map_lastState_eq`, `exog_pathPMF_map_typeOf_eq`.
* Section 1.1 and Appendix A (`sec:Corremodel`), high-variance model: `hvArrivalCount`,
  `hv_arrivalCount_prob_of_lt`, `hv_arrivalCount_prob_top`, `hv_arrivalCount_map_eq_D`.

## Formalization Notes

None for the arrival-model specializations in Appendix A (`sec:Corremodel`).
-/

public section

namespace Papers.arxiv_2305_05829

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Nat

/-! ### 1. Independent Non-Stationary Arrival Model -/

section IndependentModel

/-- NRM instance on `Fin n` for independent non-stationary arrivals with law `dist t`. -/
@[expose] noncomputable def indepNRMInstance (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (dist : ℕ → PMF (Fin n)) :
    NRMInstance (Fin n) where
  T := T; m := m; n := n; C := C; hC := hC; r := r; a := a
  typeOf := id; initDist := dist 0; trans := fun t _ ↦ dist (t + 1)

@[simp] lemma indepNRMInstance_T (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ)
    (a : Fin n → Fin m → Bool) (dist : ℕ → PMF (Fin n)) :
    (indepNRMInstance T m n C hC r a dist).T = T := rfl

@[simp] lemma indepNRMInstance_initDist (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (dist : ℕ → PMF (Fin n)) :
    (indepNRMInstance T m n C hC r a dist).initDist = dist 0 := rfl

@[simp] lemma indepNRMInstance_trans (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (dist : ℕ → PMF (Fin n)) (t : ℕ) (s : Fin n) :
    (indepNRMInstance T m n C hC r a dist).trans t s = dist (t + 1) := rfl

@[simp] lemma indepNRMInstance_typeOf (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (dist : ℕ → PMF (Fin n)) :
    (indepNRMInstance T m n C hC r a dist).typeOf = id := rfl

/-- Marginal distribution of `indepNRMInstance` at period `t` equals `dist t`. -/
theorem indep_marginalPMF_eq (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (dist : ℕ → PMF (Fin n)) (t : ℕ) :
    marginalPMF (indepNRMInstance T m n C hC r a dist) t = dist t := by
  induction t with
  | zero => rw [marginalPMF_zero, indepNRMInstance_initDist]
  | succ t ih => rw [marginalPMF_succ, ih]; exact PMF.bind_const (dist t) (dist (t + 1))

/-- Prefix path distribution of `indepNRMInstance` factors as an exact product over periods. -/
lemma indep_prefixPathPMF_apply (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (dist : ℕ → PMF (Fin n))
    (k : ℕ) (w : Fin k → Fin n) :
    prefixPathPMF (indepNRMInstance T m n C hC r a dist) k w = ∏ t : Fin k, dist t.1 (w t) := by
  induction k with
  | zero => rw [prefixPathPMF_zero, PMF.pure_apply, Subsingleton.elim w Fin.elim0]; simp
  | succ k ih => cases k with
    | zero => rw [prefixPathPMF_one_apply, indepNRMInstance_initDist, Fin.prod_univ_one]; rfl
    | succ k =>
      rw [prefixPathPMF_succ_succ_apply, ih, indepNRMInstance_trans]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      simp [Fin.init]

/-- Finite-horizon trajectory law of `indepNRMInstance` equals `∏ t : Fin T, dist t.1 (w t)`. -/
theorem indep_pathPMF_apply (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (dist : ℕ → PMF (Fin n)) (w : Fin T → Fin n) :
    pathPMF (indepNRMInstance T m n C hC r a dist) w = ∏ t : Fin T, dist t.1 (w t) := by
  rw [pathPMF_def]; exact indep_prefixPathPMF_apply T m n C hC r a dist T w

end IndependentModel

/-! ### 2. Random-Order `INDEP` and `CORREL` Arrival Models -/

section RandomOrderModel

/-- Finite prefix-count state space `(Option (Fin n)) × {c : Fin n → ℕ // ∑ j, c j ≤ T}`
for random-order arrivals over `T` periods and `n` customer types. -/
@[expose] def PrefixCountState (T n : ℕ) : Type :=
  Option (Fin n) × {c : Fin n → ℕ // ∑ j, c j ≤ T}

/-- Construct a `PrefixCountState` from an arrival option `arr` and bounded count vector `c`. -/
def PrefixCountState.mk {T n : ℕ} (arr : Option (Fin n)) (c : Fin n → ℕ)
    (hc : ∑ j, c j ≤ T) : PrefixCountState T n := (arr, ⟨c, hc⟩)

/-- Arrival indicator of a `PrefixCountState` (`none` for no arrival, `some j` for type `j`). -/
def PrefixCountState.arr {T n : ℕ} (s : PrefixCountState T n) : Option (Fin n) := s.1

/-- Cumulative arrival count vector recorded by a `PrefixCountState`. -/
def PrefixCountState.counts {T n : ℕ} (s : PrefixCountState T n) : Fin n → ℕ := s.2.1

lemma PrefixCountState.counts_sum_le {T n : ℕ} (s : PrefixCountState T n) :
    ∑ j, s.counts j ≤ T := s.2.2

@[ext] lemma PrefixCountState.ext {T n : ℕ} {s₁ s₂ : PrefixCountState T n}
    (h₁ : s₁.arr = s₂.arr) (h₂ : s₁.counts = s₂.counts) : s₁ = s₂ :=
  Prod.ext h₁ (Subtype.ext h₂)

@[simp] lemma PrefixCountState.arr_mk {T n : ℕ} (arr : Option (Fin n)) (c : Fin n → ℕ)
    (hc : ∑ j, c j ≤ T) : (PrefixCountState.mk arr c hc).arr = arr := by rfl

@[simp] lemma PrefixCountState.counts_mk {T n : ℕ} (arr : Option (Fin n)) (c : Fin n → ℕ)
    (hc : ∑ j, c j ≤ T) : (PrefixCountState.mk arr c hc).counts = c := by rfl

/-- Local finiteness of bounded count vectors `{c : Fin n → ℕ // ∑ j, c j ≤ T}`. -/
@[nolint defsWithUnderscore] noncomputable local instance instFintypeBoundedCountSub (T n : ℕ) :
    Fintype {c : Fin n → ℕ // ∑ j, c j ≤ T} := by
  classical
  exact Fintype.ofEquiv {c : Fin n → Fin (T + 1) // ∑ j, (c j).1 ≤ T}
    ⟨fun c ↦ ⟨fun j ↦ (c.1 j).1, c.2⟩, fun c ↦ ⟨fun j ↦ ⟨c.1 j, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans c.2)⟩, c.2⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ rfl), fun _ ↦ Subtype.ext rfl⟩

noncomputable instance instFintypePrefixCountState (T n : ℕ) : Fintype (PrefixCountState T n) :=
  inferInstanceAs (Fintype (Option (Fin n) × {c : Fin n → ℕ // ∑ j, c j ≤ T}))

private lemma eq_zero_of_sum_le_zero {n : ℕ} {c : Fin n → ℕ} (hc : ∑ i, c i ≤ 0) : c = 0 :=
  funext fun i ↦ Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)).trans hc)

private lemma jointCount_zero_eq_one_of_T_zero {n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ 0) : jointCount 0 = 1 :=
  (tsum_eq_single (0 : Fin n → ℕ) fun N hN ↦ not_not.mp fun hne ↦ hN (eq_zero_of_sum_le_zero
    (hsupp N ((jointCount.mem_support_iff N).mpr hne)))).symm.trans jointCount.tsum_coe

private lemma sum_prefixCountState {T n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : PrefixCountState T n → M) : ∑ s : PrefixCountState T n, f s =
      (∑ c : {c : Fin n → ℕ // ∑ j, c j ≤ T}, f (PrefixCountState.mk none c.1 c.2)) +
        ∑ j : Fin n, ∑ c : {c : Fin n → ℕ // ∑ j, c j ≤ T},
          f (PrefixCountState.mk (some j) c.1 c.2) :=
  let e : PrefixCountState T n ≃ Option (Fin n) × {c : Fin n → ℕ // ∑ j, c j ≤ T} :=
    ⟨fun s ↦ (s.1, s.2), fun p ↦ (p.1, p.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  (Fintype.sum_equiv e f (fun p ↦ f (PrefixCountState.mk p.1 p.2.1 p.2.2)) fun _ ↦ rfl).trans
    (by rw [Fintype.sum_prod_type, Fintype.sum_option])

private lemma sum_prefixCountState_ite {T n : ℕ} {M : Type*} [AddCommMonoid M]
    (c₀ : Fin n → ℕ) (c₁ : Fin n → Fin n → ℕ) (g₀ : M) (g₁ : Fin n → M) :
    (∑ s : PrefixCountState T n, match s.arr with
      | none => if s.counts = c₀ then g₀ else 0
      | some j => if s.counts = c₁ j then g₁ j else 0) =
      (if ∑ i, c₀ i ≤ T then g₀ else 0) + ∑ j : Fin n, if ∑ i, c₁ j i ≤ T then g₁ j else 0 := by
  have hb (c' : Fin n → ℕ) (g : M) : (∑ c : {c : Fin n → ℕ // ∑ j, c j ≤ T},
      if c.1 = c' then g else 0) = if ∑ i, c' i ≤ T then g else 0 := by
    split_ifs with hc
    · exact (Finset.sum_eq_single ⟨c', hc⟩ (fun c _ hne ↦ by
        simp [show c.1 ≠ c' from fun h ↦ hne (Subtype.ext h)]) (by simp)).trans (by simp)
    · exact Finset.sum_eq_zero fun c _ ↦ by split_ifs with h <;> [exact absurd (h ▸ c.2) hc; rfl]
  rw [sum_prefixCountState]; simp only [PrefixCountState.arr_mk, PrefixCountState.counts_mk, hb]

private lemma sum_prefixCountState_of_counts {T n : ℕ} {M : Type*} [AddCommMonoid M]
    (c₀ : Fin n → ℕ) (hc₀ : ∑ i, c₀ i ≤ T) (c₁ : Fin n → Fin n → ℕ)
    (hc₁ : ∀ j, ∑ i, c₁ j i ≤ T) (f : PrefixCountState T n → M)
    (h0 : ∀ s, s.arr = none → s.counts ≠ c₀ → f s = 0)
    (h1 : ∀ s j, s.arr = some j → s.counts ≠ c₁ j → f s = 0) :
    ∑ s : PrefixCountState T n, f s = f (PrefixCountState.mk none c₀ hc₀) +
        ∑ j : Fin n, f (PrefixCountState.mk (some j) (c₁ j) (hc₁ j)) := by
  rw [sum_prefixCountState]; congr 1
  · exact Finset.sum_eq_single (⟨c₀, hc₀⟩ : {c : Fin n → ℕ // ∑ j, c j ≤ T})
      (fun _ _ h ↦ h0 _ rfl fun hc ↦ h (Subtype.ext hc)) (by simp)
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_eq_single (⟨c₁ j, hc₁ j⟩ :
      {c : Fin n → ℕ // ∑ j, c j ≤ T}) (fun _ _ h ↦ h1 _ j rfl fun hc ↦ h (Subtype.ext hc))
      (by simp)

/-- Unit count vector `e_j : Fin n → ℕ` with `1` at `j` and `0` elsewhere. -/
def unitCount {n : ℕ} (j : Fin n) : Fin n → ℕ := fun i ↦ if i = j then 1 else 0

@[simp] lemma unitCount_self {n : ℕ} (j : Fin n) : unitCount j j = 1 := by simp [unitCount]

lemma unitCount_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : unitCount j i = 0 := by
  simp [unitCount, h]

lemma sum_unitCount {n : ℕ} (j : Fin n) : ∑ i : Fin n, unitCount j i = 1 := by simp [unitCount]

lemma sum_add_unitCount {n : ℕ} (c : Fin n → ℕ) (j : Fin n) :
    ∑ i : Fin n, (c i + unitCount j i) = (∑ i : Fin n, c i) + 1 := by
  rw [Finset.sum_add_distrib, sum_unitCount]

private lemma eq_unitCount_of_sum_eq_one {n : ℕ} {c : Fin n → ℕ} {j : Fin n}
    (hs : ∑ i, c i = 1) (hj : 0 < c j) : c = unitCount j := by
  ext i; have h2 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ j)
  by_cases hij : i = j
  · subst hij; rw [unitCount_self]; omega
  · have := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr
      ⟨hij, Finset.mem_univ i⟩); rw [unitCount_of_ne hij]; omega

/-- Arrival count vector of a length-`k` sequence of customer types `j : Fin k → Fin n`. -/
def countVec {k n : ℕ} (j : Fin k → Fin n) : Fin n → ℕ :=
  fun i ↦ ∑ t : Fin k, if j t = i then 1 else 0

@[simp] lemma countVec_zero {n : ℕ} (j : Fin 0 → Fin n) : countVec j = 0 := by
  ext i; simp [countVec]

lemma countVec_one {n : ℕ} (j : Fin 1 → Fin n) : countVec j = unitCount (j 0) := by
  ext i; rw [countVec, Fin.sum_univ_one]; simp [unitCount, eq_comm]

lemma countVec_snoc {k n : ℕ} (j : Fin k → Fin n) (j' : Fin n) :
    countVec (Fin.snoc j j') = fun i ↦ countVec j i + unitCount j' i := by
  ext i; rw [countVec, Fin.sum_univ_castSucc]; simp [countVec, unitCount, eq_comm]

lemma sum_countVec {k n : ℕ} (j : Fin k → Fin n) : ∑ i : Fin n, countVec j i = k := by
  simp_rw [countVec]; rw [Finset.sum_comm]; simp

lemma countVec_comp_perm {k n : ℕ} (j : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    countVec (j ∘ σ) = countVec j := by
  ext i; exact Fintype.sum_equiv σ _ (fun t ↦ if j t = i then 1 else 0) (fun _ ↦ rfl)

/-- Finite set of all count vectors `N : Fin n → ℕ` satisfying `∑ j, N j ≤ T`. -/
noncomputable def boundedCountFinset (T n : ℕ) : Finset (Fin n → ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Fin (T + 1))).image
    (fun f j ↦ (f j).1)).filter (fun N ↦ ∑ j, N j ≤ T)

lemma mem_boundedCountFinset_iff {T n : ℕ} {N : Fin n → ℕ} :
    N ∈ boundedCountFinset T n ↔ ∑ j, N j ≤ T := by
  classical
  rw [boundedCountFinset, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun h ↦ h.2, fun hle ↦ ⟨⟨fun j ↦ ⟨N j, Nat.lt_succ_of_le ((Finset.single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hle)⟩, Finset.mem_univ _, rfl⟩, hle⟩⟩

/-- Prefix sequence weight `w(c)`: probability that the first `∑ c` uniformly randomly ordered
customers from `N ~ jointCount` produce counts `c` in a fixed order. -/
noncomputable def prefixSeqWeight (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (_hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (c : Fin n → ℕ) : ℝ :=
  ∑ N ∈ boundedCountFinset T n, if ∀ j, c j ≤ N j then
    (jointCount N).toReal * (∏ j : Fin n, (Nat.descFactorial (N j) (c j) : ℝ)) /
      (Nat.descFactorial (∑ j : Fin n, N j) (∑ j : Fin n, c j) : ℝ) else 0

lemma prefixSeqWeight_def (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (c : Fin n → ℕ) :
    prefixSeqWeight T n jointCount hsupp c = ∑ N ∈ boundedCountFinset T n, if ∀ j, c j ≤ N j then
      (jointCount N).toReal * (∏ j : Fin n, (Nat.descFactorial (N j) (c j) : ℝ)) /
        (Nat.descFactorial (∑ j : Fin n, N j) (∑ j : Fin n, c j) : ℝ) else 0 := by rfl

lemma prefixSeqWeight_nonneg (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (c : Fin n → ℕ) :
    0 ≤ prefixSeqWeight T n jointCount hsupp c := by
  rw [prefixSeqWeight_def]; exact Finset.sum_nonneg fun N _ ↦ by split_ifs <;> positivity

lemma prefixSeqWeight_zero (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) :
    prefixSeqWeight T n jointCount hsupp 0 = 1 := by
  rw [prefixSeqWeight_def]; simp only [Pi.zero_apply, Nat.zero_le, implies_true, ↓reduceIte,
    Nat.descFactorial_zero, Nat.cast_one, Finset.prod_const_one, mul_one, Finset.sum_const_zero,
    div_one, ← ENNReal.toReal_sum (fun N _ ↦ jointCount.apply_ne_top N)]
  rw [(tsum_eq_sum fun N hN ↦ not_not.mp fun hne ↦ hN (mem_boundedCountFinset_iff.mpr
    (hsupp N ((jointCount.mem_support_iff N).mpr hne)))).symm.trans jointCount.tsum_coe,
    ENNReal.toReal_one]

private lemma descFactorial_prod_add_unitCount {n : ℕ} (N c : Fin n → ℕ) (j : Fin n) :
    (∏ i : Fin n, (Nat.descFactorial (N i) (c i + unitCount j i) : ℝ)) =
      ((N j - c j : ℕ) : ℝ) * ∏ i : Fin n, (Nat.descFactorial (N i) (c i) : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), unitCount_self,
    Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 2; exact Finset.prod_congr rfl fun i hi ↦ by
    rw [unitCount_of_ne (Finset.mem_erase.mp hi).1, add_zero]

/-- Telescoping sum identity: summing `prefixSeqWeight (c + e_j)` over `j` equals the truncated
sum over realizations `N ≥ c` with strictly more than `∑ c` total arrivals. -/
theorem sum_prefixSeqWeight_add_unitCount (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (c : Fin n → ℕ) :
    ∑ j : Fin n, prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j i) =
      ∑ N ∈ boundedCountFinset T n, if (∀ j, c j ≤ N j) ∧ ∑ j, c j < ∑ j, N j then
        (jointCount N).toReal * (∏ j : Fin n, (Nat.descFactorial (N j) (c j) : ℝ)) /
          (Nat.descFactorial (∑ j : Fin n, N j) (∑ j : Fin n, c j) : ℝ) else 0 := by
  simp_rw [prefixSeqWeight_def]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun N _ ↦ ?_
  by_cases hN : (∀ i, c i ≤ N i) ∧ ∑ i, c i < ∑ i, N i
  · simp only [eq_true hN, ↓reduceIte]
    have hsd : ∑ j : Fin n, ((N j - c j : ℕ) : ℝ) = ((∑ i, N i - ∑ i, c i : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun j _ ↦ Nat.cast_sub (hN.1 j), Finset.sum_sub_distrib,
        Nat.cast_sub hN.2.le, Nat.cast_sum, Nat.cast_sum]
    rw [Finset.sum_congr rfl (fun j _ ↦ show (if ∀ i, c i + unitCount j i ≤ N i then _ else 0) =
          (jointCount N).toReal * ((N j - c j : ℕ) : ℝ) *
            (∏ i, (Nat.descFactorial (N i) (c i) : ℝ)) /
            (Nat.descFactorial (∑ i, N i) ((∑ i, c i) + 1) : ℝ) by
        by_cases hj : c j < N j
        · have hle (i : Fin n) : c i + unitCount j i ≤ N i := by
            rw [unitCount]; split_ifs with hij <;> [(subst hij; omega); exact hN.1 i]
          simp only [eq_true hle, ↓reduceIte, sum_add_unitCount, descFactorial_prod_add_unitCount]
          ring
        · simp [show ¬ ∀ i, c i + unitCount j i ≤ N i from fun h ↦ by
              have := h j; rw [unitCount_self] at this; omega,
            Nat.le_antisymm (not_lt.mp hj) (hN.1 j)]),
      ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hsd, Nat.descFactorial_succ,
      Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hN.2).ne']
  · simp only [eq_false hN, ↓reduceIte]; exact Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hle <;> [exact absurd ⟨fun i ↦ le_trans (Nat.le_add_right _ _) (hle i),
        Nat.lt_of_succ_le (by
          simpa [sum_add_unitCount] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle i)⟩
          hN; rfl]

/-- Exact difference between `prefixSeqWeight c` and `∑ j, prefixSeqWeight (c + e_j)`. -/
theorem prefixSeqWeight_sub_sum_add_unitCount (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (c : Fin n → ℕ) :
    prefixSeqWeight T n jointCount hsupp c -
        ∑ j : Fin n, prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j i) =
      if ∑ j : Fin n, c j ≤ T then
        (jointCount c).toReal * (∏ j : Fin n, ((c j)! : ℝ)) / (((∑ j : Fin n, c j)! : ℝ))
      else 0 := by
  classical
  rw [prefixSeqWeight_def, sum_prefixSeqWeight_add_unitCount, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun N _ ↦ show _ = if N = c then
        (jointCount c).toReal * (∏ j, ((c j)! : ℝ)) / (((∑ j, c j)! : ℝ)) else 0 from by
      by_cases hNc : N = c
      · subst hNc; simp [Nat.descFactorial_self]
      · by_cases hle : ∀ j, c j ≤ N j
        · have hlt : ∑ j, c j < ∑ j, N j := lt_of_le_of_ne (Finset.sum_le_sum fun j _ ↦ hle j)
            fun heq ↦ hNc (funext fun j ↦ ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp heq j
              (Finset.mem_univ j)).symm)
          simp [hle, hlt, hNc]
        · simp [hle, hNc], Finset.sum_ite_eq']
  by_cases hc : ∑ j : Fin n, c j ≤ T <;> simp [mem_boundedCountFinset_iff, hc]

lemma sum_prefixSeqWeight_add_unitCount_le (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (c : Fin n → ℕ) :
    ∑ j : Fin n, prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j i) ≤
      prefixSeqWeight T n jointCount hsupp c := by
  have h := prefixSeqWeight_sub_sum_add_unitCount T n jointCount hsupp c
  split_ifs at h <;> linarith [show (0 : ℝ) ≤
    (jointCount c).toReal * (∏ j, ((c j)! : ℝ)) / (((∑ j, c j)! : ℝ)) by positivity]

lemma prefixSeqWeight_of_sum_eq (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {c : Fin n → ℕ} (hc : ∑ j, c j = T) :
    prefixSeqWeight T n jointCount hsupp c =
      (jointCount c).toReal * (∏ j : Fin n, ((c j)! : ℝ)) / (((∑ j : Fin n, c j)! : ℝ)) := by
  have h0 (j : Fin n) :
      prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j i) = 0 := by
    rw [prefixSeqWeight_def]; refine Finset.sum_eq_zero fun N hN ↦ ?_; split_ifs with hle
    · have := (Finset.sum_le_sum fun i _ ↦ hle i).trans (mem_boundedCountFinset_iff.mp hN)
      rw [sum_add_unitCount, hc] at this; omega
    · rfl
  simpa [h0, hc] using prefixSeqWeight_sub_sum_add_unitCount T n jointCount hsupp c

private lemma prefixSeqWeight_add_unitCount_eq_zero {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {c : Fin n → ℕ}
    (hW : prefixSeqWeight T n jointCount hsupp c = 0) (j : Fin n) :
    prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j i) = 0 := by
  have hle := (Finset.single_le_sum (fun j' _ ↦ prefixSeqWeight_nonneg T n jointCount hsupp _)
    (Finset.mem_univ j)).trans (sum_prefixSeqWeight_add_unitCount_le T n jointCount hsupp c)
  linarith [prefixSeqWeight_nonneg T n jointCount hsupp (fun i ↦ c i + unitCount j i)]

private lemma jointCount_toReal_eq_zero_of_weight_zero {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {c : Fin n → ℕ} (hc : ∑ i, c i ≤ T)
    (hW : prefixSeqWeight T n jointCount hsupp c = 0) : (jointCount c).toReal = 0 := by
  have hsub := prefixSeqWeight_sub_sum_add_unitCount T n jointCount hsupp c
  simp only [hW, hc, ↓reduceIte, prefixSeqWeight_add_unitCount_eq_zero jointCount hsupp hW,
    Finset.sum_const_zero, sub_zero] at hsub
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hsub.symm).resolve_right
    (by positivity : (0 : ℝ) < (((∑ j, c j)! : ℝ))).ne')).resolve_right
    (by positivity : (0 : ℝ) < ∏ j, ((c j)! : ℝ)).ne'

/-- Initial distribution on `PrefixCountState T n` for the random-order arrival Markov chain. -/
noncomputable def randomOrderInitDist (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) : PMF (PrefixCountState T n) :=
  PMF.ofFintype (fun s : PrefixCountState T n ↦ match s.arr with
    | none => if s.counts = 0 then ENNReal.ofReal ((jointCount 0).toReal) else 0
    | some j => if s.counts = unitCount j then
        ENNReal.ofReal (prefixSeqWeight T n jointCount hsupp (unitCount j)) else 0) (by
    rw [sum_prefixCountState_ite]; simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.zero_le,
      ↓reduceIte]
    by_cases hT : T = 0
    · subst hT; simp [show ∀ j : Fin n, ¬ ∑ i : Fin n, unitCount j i ≤ 0 from fun j ↦ by
        rw [sum_unitCount]; omega, jointCount_zero_eq_one_of_T_zero jointCount hsupp]
    · have hsub := prefixSeqWeight_sub_sum_add_unitCount T n jointCount hsupp 0
      simp only [Pi.zero_apply, zero_add, Nat.factorial_zero, Nat.cast_one,
        Finset.prod_const_one, Finset.sum_const_zero, mul_one, div_one, Nat.zero_le, ↓reduceIte,
        prefixSeqWeight_zero] at hsub
      simp only [show ∀ j : Fin n, ∑ i : Fin n, unitCount j i ≤ T from fun j ↦ by
          rw [sum_unitCount]; omega, ↓reduceIte,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ prefixSeqWeight_nonneg _ _ _ _ _)]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (Finset.sum_nonneg fun j _ ↦
          prefixSeqWeight_nonneg _ _ _ _ _), ← hsub, sub_add_cancel, ENNReal.ofReal_one])

/-- One-step Markov transition kernel on `PrefixCountState T n` for the random-order arrival
model (`INDEP` / `CORREL`). -/
noncomputable def randomOrderTrans (T n : ℕ) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T)
    (s : PrefixCountState T n) : PMF (PrefixCountState T n) :=
  match s.arr with
  | none => PMF.pure s
  | some _ =>
    let c := s.counts; let W := prefixSeqWeight T n jointCount hsupp c
    if hlt : ∑ i, c i < T ∧ W ≠ 0 then
      PMF.ofFintype (fun s' : PrefixCountState T n ↦ match s'.arr with
        | none => if s'.counts = c then ENNReal.ofReal (1 - (∑ j : Fin n,
            prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j i)) / W) else 0
        | some j => if s'.counts = fun i ↦ c i + unitCount j i then ENNReal.ofReal
            (prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j i) / W) else 0) (by
        have hWpos : 0 < W := lt_of_le_of_ne (prefixSeqWeight_nonneg _ _ _ _ _) (Ne.symm hlt.2)
        have hnn (j : Fin n) := div_nonneg
          (prefixSeqWeight_nonneg T n jointCount hsupp (fun i ↦ c i + unitCount j i)) hWpos.le
        have hrem := sub_nonneg.mpr ((div_le_one hWpos).mpr
          (sum_prefixSeqWeight_add_unitCount_le T n jointCount hsupp c))
        rw [sum_prefixCountState_ite]; simp only [le_of_lt hlt.1, ↓reduceIte,
          show ∀ j : Fin n, ∑ i : Fin n, (c i + unitCount j i) ≤ T from fun j ↦ by
            rw [sum_add_unitCount]; exact hlt.1,
          ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j)]
        rw [← ENNReal.ofReal_add hrem (Finset.sum_nonneg fun j _ ↦ hnn j), ← Finset.sum_div,
          sub_add_cancel, ENNReal.ofReal_one])
    else PMF.pure (PrefixCountState.mk none c s.counts_sum_le)

private lemma randomOrderInitDist_apply {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (s : PrefixCountState T n) :
    randomOrderInitDist T n jointCount hsupp s = match s.arr with
      | none => if s.counts = 0 then ENNReal.ofReal ((jointCount 0).toReal) else 0
      | some j => if s.counts = unitCount j then
          ENNReal.ofReal (prefixSeqWeight T n jointCount hsupp (unitCount j)) else 0 := by
  rw [randomOrderInitDist, PMF.ofFintype_apply]

private lemma randomOrderTrans_none {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {s : PrefixCountState T n}
    (hs : s.arr = none) : randomOrderTrans T n jointCount hsupp s = PMF.pure s := by
  rw [randomOrderTrans, hs]

private lemma randomOrderTrans_some_apply {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {s s' : PrefixCountState T n}
    {j₀ : Fin n} (hs : s.arr = some j₀) :
    randomOrderTrans T n jointCount hsupp s s' =
      let c := s.counts; let W := prefixSeqWeight T n jointCount hsupp c
      if ∑ i, c i < T ∧ W ≠ 0 then match s'.arr with
        | none => if s'.counts = c then ENNReal.ofReal (1 - (∑ j : Fin n, prefixSeqWeight T n
            jointCount hsupp (fun i ↦ c i + unitCount j i)) / W) else 0
        | some j => if s'.counts = fun i ↦ c i + unitCount j i then ENNReal.ofReal
            (prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j i) / W) else 0
      else PMF.pure (PrefixCountState.mk none c s.counts_sum_le) s' := by
  rw [randomOrderTrans, hs]; dsimp only
  by_cases hlt : ∑ i, s.counts i < T ∧ prefixSeqWeight T n jointCount hsupp s.counts ≠ 0
  · simp only [eq_true hlt, ↓reduceDIte, ↓reduceIte, PMF.ofFintype_apply]
  · simp only [eq_false hlt, ↓reduceDIte, ↓reduceIte]

/-- Markovian NRM embedding of any random-order arrival model (`INDEP` or `CORREL`) with total
arrival count distribution `jointCount` supported on `{N | ∑ j, N j ≤ T}`. -/
@[expose] noncomputable def randomOrderNRMInstance (T m n : ℕ) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool)
    (jointCount : PMF (Fin n → ℕ)) (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) :
    NRMInstance (PrefixCountState T n) where
  T := T; m := m; n := n + 1; C := C; hC := hC
  r := Fin.cases 0 r; a := Fin.cases (fun _ ↦ false) a
  typeOf := fun s ↦ Option.elim s.arr 0 Fin.succ
  initDist := randomOrderInitDist T n jointCount hsupp
  trans := fun _ s ↦ randomOrderTrans T n jointCount hsupp s

/-- Prefix state path corresponding to arriving customer types `j : Fin k → Fin n` (`k ≤ T`). -/
def arrivalPrefixState {T k n : ℕ} (hk : k ≤ T) (j : Fin k → Fin n) :
    Fin k → PrefixCountState T n :=
  fun t ↦ PrefixCountState.mk (some (j t))
    (countVec (fun u : Fin (t.1 + 1) ↦ j ⟨u.1, by omega⟩)) (by rw [sum_countVec]; omega)

private lemma arrivalPrefixState_one {T n : ℕ} (h1 : 1 ≤ T) (j : Fin 1 → Fin n) :
    arrivalPrefixState h1 j 0 = PrefixCountState.mk (some (j 0)) (unitCount (j 0))
      (by rw [sum_unitCount]; exact h1) := PrefixCountState.ext rfl
  (by simpa [arrivalPrefixState] using countVec_one (fun u : Fin 1 ↦ j ⟨u.1, by omega⟩))

private lemma init_arrivalPrefixState {T k n : ℕ} (hk : k + 1 ≤ T) (j : Fin (k + 1) → Fin n) :
    Fin.init (arrivalPrefixState hk j) = arrivalPrefixState (Nat.le_of_succ_le hk) (Fin.init j) :=
  by ext t <;> simp [Fin.init, arrivalPrefixState, countVec]

private lemma arrivalPrefixState_last {T k n : ℕ} (hk : k + 1 ≤ T) (j : Fin (k + 1) → Fin n) :
    arrivalPrefixState hk j (Fin.last k) = PrefixCountState.mk (some (j (Fin.last k)))
      (countVec j) (by rw [sum_countVec]; exact hk) := by
  ext <;> simp [arrivalPrefixState, countVec]

/-- Exact prefix-path probability formula: for any arrival prefix `j : Fin k → Fin n` with
`k ≤ T`, `prefixPathPMF` at `arrivalPrefixState hk j` equals `ENNReal.ofReal (prefixSeqWeight ...)`
evaluated at `countVec j`. -/
theorem randomOrder_prefixPathPMF_apply (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T)
    {k : ℕ} (hk : k ≤ T) (j : Fin k → Fin n) :
    prefixPathPMF (randomOrderNRMInstance T m n C hC r a jointCount hsupp) k
        (arrivalPrefixState hk j) =
      ENNReal.ofReal (prefixSeqWeight T n jointCount hsupp (countVec j)) := by
  induction k with
  | zero =>
    rw [prefixPathPMF_zero, PMF.pure_apply, Subsingleton.elim (arrivalPrefixState hk j) Fin.elim0]
    simp [countVec_zero, prefixSeqWeight_zero]
  | succ k ih => cases k with
    | zero =>
      rw [prefixPathPMF_one_apply, arrivalPrefixState_one hk j]
      change randomOrderInitDist T n jointCount hsupp _ = _
      rw [randomOrderInitDist_apply]; simp [countVec_one]
    | succ k =>
      have hk1 : k + 1 ≤ T := Nat.le_of_succ_le hk
      rw [prefixPathPMF_succ_succ_apply, init_arrivalPrefixState hk j, ih hk1 (Fin.init j)]
      set j' := j (Fin.last (k + 1)); set c := countVec (Fin.init j)
      set W := prefixSeqWeight T n jointCount hsupp c
      have hcj : countVec j = fun i ↦ c i + unitCount j' i :=
        (congrArg countVec (Fin.snoc_init_self j)).symm.trans (countVec_snoc _ _)
      have hc'_le : ∑ i, (c i + unitCount j' i) ≤ T := by rw [← hcj, sum_countVec]; exact hk
      have hlast1 : arrivalPrefixState hk j (Fin.last k).castSucc = PrefixCountState.mk
          (some (Fin.init j (Fin.last k))) c (by rw [sum_countVec]; omega) :=
        (congrFun (init_arrivalPrefixState hk j) _).trans (arrivalPrefixState_last hk1 _)
      have hlast2 : arrivalPrefixState hk j (Fin.last (k + 1)) =
          PrefixCountState.mk (some j') (fun i ↦ c i + unitCount j' i) hc'_le :=
        (arrivalPrefixState_last hk j).trans (PrefixCountState.ext rfl hcj)
      change _ * randomOrderTrans T n jointCount hsupp _ _ = _
      rw [hlast1, hlast2, hcj]
      by_cases hW0 : W = 0
      · simp [hW0, prefixSeqWeight_add_unitCount_eq_zero jointCount hsupp hW0 j']
      · have hWpos : 0 < W := lt_of_le_of_ne (prefixSeqWeight_nonneg _ _ _ _ _) (Ne.symm hW0)
        rw [randomOrderTrans_some_apply (j₀ := Fin.init j (Fin.last k)) jointCount hsupp rfl]
        simp only [PrefixCountState.arr_mk, PrefixCountState.counts_mk, c, W, eq_true
            (⟨by rw [sum_countVec]; omega, hW0⟩ : ∑ i : Fin n, c i < T ∧ W ≠ 0),
          ↓reduceIte, ← ENNReal.ofReal_mul hWpos.le, mul_div_cancel₀ _ hW0]

/-- Permutation invariance (uniform random arrival order): permuting a prefix arrival sequence
`j : Fin k → Fin n` leaves its `prefixPathPMF` probability unchanged. -/
theorem randomOrder_prefixPathPMF_perm (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T)
    {k : ℕ} (hk : k ≤ T) (j : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    prefixPathPMF (randomOrderNRMInstance T m n C hC r a jointCount hsupp) k
        (arrivalPrefixState hk (j ∘ σ)) =
      prefixPathPMF (randomOrderNRMInstance T m n C hC r a jointCount hsupp) k
        (arrivalPrefixState hk j) := by
  rw [randomOrder_prefixPathPMF_apply, randomOrder_prefixPathPMF_apply, countVec_comp_perm]

/-! ##### Multinomial Helpers and Marginal State Law for Random-Order Model -/

private def multinomCoeff {n : ℕ} (c : Fin n → ℕ) : ℕ :=
  (∑ i : Fin n, c i)! / ∏ i : Fin n, (c i)!

private lemma multinomCoeff_pos {n : ℕ} (c : Fin n → ℕ) : 0 < multinomCoeff c :=
  Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _))
    (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)

private lemma multinomCoeff_spec {n : ℕ} (c : Fin n → ℕ) :
    (∏ i : Fin n, (c i)!) * multinomCoeff c = (∑ i : Fin n, c i)! :=
  Nat.mul_div_cancel' (Nat.prod_factorial_dvd_factorial_sum _ _)

private lemma multinomCoeff_zero {n : ℕ} : multinomCoeff (0 : Fin n → ℕ) = 1 := by
  simp [multinomCoeff]

private lemma sum_multinomCoeff_sub {n : ℕ} (c : Fin n → ℕ) (hc : 0 < ∑ j : Fin n, c j) :
    (∑ j : Fin n, if 0 < c j then multinomCoeff (fun i ↦ c i - unitCount j i) else 0) =
      multinomCoeff c := by
  have hrel (j : Fin n) (hj : 0 < c j) :
      (∑ i, c i) * multinomCoeff (fun i ↦ c i - unitCount j i) = c j * multinomCoeff c := by
    let c' : Fin n → ℕ := fun i ↦ c i - unitCount j i
    have hcj : c j = c' j + 1 := by simp only [c', unitCount_self]; omega
    have hc_eq (i : Fin n) : c i = c' i + unitCount j i := by
      simp only [c', unitCount]; split_ifs with hij <;> [(subst hij; omega); omega]
    have hsum_c : ∑ i, c i = (∑ i, c' i) + 1 :=
      (Finset.sum_congr rfl fun i _ ↦ hc_eq i).trans (sum_add_unitCount c' j)
    have hprod_c : ∏ i, (c i)! = c j * ∏ i, (c' i)! := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ (c' i)!) (Finset.mem_univ j), hcj,
        Nat.factorial_succ, ← hcj, mul_assoc, Finset.prod_congr rfl fun i hi ↦ by
          rw [hc_eq i, unitCount_of_ne (Finset.mem_erase.mp hi).1, add_zero]]
    apply Nat.mul_left_cancel (Finset.prod_pos fun i _ ↦ (c' i).factorial_pos)
    rw [mul_left_comm, multinomCoeff_spec, hsum_c, ← Nat.factorial_succ, ← hsum_c,
      ← multinomCoeff_spec c, hprod_c]; ring
  apply Nat.mul_left_cancel hc; rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hj <;> [exact hrel j hj; simp [Nat.eq_zero_of_not_pos hj]], ← Finset.sum_mul]

private lemma sum_multinomCoeff_sub_real {n : ℕ} (c : Fin n → ℕ) (hc : 0 < ∑ j : Fin n, c j) :
    (∑ j : Fin n, if 0 < c j then (multinomCoeff (fun i ↦ c i - unitCount j i) : ℝ) else 0) =
      (multinomCoeff c : ℝ) := by
  exact_mod_cast by simpa [apply_ite Nat.cast] using sum_multinomCoeff_sub c hc

private lemma prefixSeqWeight_mul_stop_prob {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {c : Fin n → ℕ}
    (hc : ∑ i, c i < T) (j : Fin n) (hc_le : ∑ i, c i ≤ T) :
    prefixSeqWeight T n jointCount hsupp c *
        (randomOrderTrans T n jointCount hsupp (PrefixCountState.mk (some j) c hc_le)
          (PrefixCountState.mk none c hc_le)).toReal =
      (jointCount c).toReal / (multinomCoeff c : ℝ) := by
  rw [randomOrderTrans_some_apply (j₀ := j) jointCount hsupp rfl]
  simp only [PrefixCountState.counts_mk, PrefixCountState.arr_mk]
  set W := prefixSeqWeight T n jointCount hsupp c
  by_cases hW0 : W = 0
  · simp [hW0, jointCount_toReal_eq_zero_of_weight_zero jointCount hsupp hc_le hW0]
  · have hWpos : 0 < W := lt_of_le_of_ne (prefixSeqWeight_nonneg _ _ _ _ _) (Ne.symm hW0)
    have hrem := sub_nonneg.mpr ((div_le_one hWpos).mpr
      (sum_prefixSeqWeight_add_unitCount_le T n jointCount hsupp c))
    have hsub := prefixSeqWeight_sub_sum_add_unitCount T n jointCount hsupp c
    simp only [hc_le, ↓reduceIte] at hsub
    simp only [eq_true (⟨hc, hW0⟩ : ∑ i, c i < T ∧ W ≠ 0), ↓reduceIte, ENNReal.toReal_ofReal hrem]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hW0, hsub,
      ← show (∏ i, ((c i)! : ℝ)) * (multinomCoeff c : ℝ) = ((∑ i, c i)! : ℝ) from by
        exact_mod_cast multinomCoeff_spec c]
    field_simp [Nat.cast_ne_zero.mpr (multinomCoeff_pos c).ne',
      (by positivity : (0 : ℝ) < ∏ i, ((c i)! : ℝ)).ne']

private lemma prefixSeqWeight_mul_step_prob {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {c : Fin n → ℕ}
    (hc : ∑ i, c i < T) (j j' : Fin n) (hc_le : ∑ i, c i ≤ T)
    (hc'_le : ∑ i, (c i + unitCount j' i) ≤ T) :
    prefixSeqWeight T n jointCount hsupp c *
        (randomOrderTrans T n jointCount hsupp (PrefixCountState.mk (some j) c hc_le)
          (PrefixCountState.mk (some j') (fun i ↦ c i + unitCount j' i) hc'_le)).toReal =
      prefixSeqWeight T n jointCount hsupp (fun i ↦ c i + unitCount j' i) := by
  rw [randomOrderTrans_some_apply (j₀ := j) jointCount hsupp rfl]
  simp only [PrefixCountState.counts_mk, PrefixCountState.arr_mk]
  set W := prefixSeqWeight T n jointCount hsupp c
  by_cases hW0 : W = 0
  · rw [hW0, zero_mul, prefixSeqWeight_add_unitCount_eq_zero jointCount hsupp hW0]
  · have hWpos : 0 < W := lt_of_le_of_ne (prefixSeqWeight_nonneg _ _ _ _ _) (Ne.symm hW0)
    simp only [eq_true (⟨hc, hW0⟩ : ∑ i, c i < T ∧ W ≠ 0), ↓reduceIte,
      ENNReal.toReal_ofReal (div_nonneg (prefixSeqWeight_nonneg _ _ _ _ _) hWpos.le),
      mul_div_cancel₀ _ hW0]

private lemma randomOrderInitDist_ne_zero_counts {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {s : PrefixCountState T n}
    (hs : randomOrderInitDist T n jointCount hsupp s ≠ 0) :
    ∀ j, s.counts j = if s.arr = some j then 1 else 0 := by
  rw [randomOrderInitDist_apply] at hs
  cases harr : s.arr <;> rw [harr] at hs <;> simp only at hs <;> split_ifs at hs with hc <;>
    try exact absurd rfl hs
  exacts [fun j ↦ by simp [hc], fun j ↦ by simp [hc, unitCount, eq_comm]]

private lemma randomOrderTrans_ne_zero_counts {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) {s s' : PrefixCountState T n}
    (htr : randomOrderTrans T n jointCount hsupp s s' ≠ 0) :
    ∀ j, s'.counts j = s.counts j + if s'.arr = some j then 1 else 0 := by
  cases hs : s.arr with
  | none =>
    rw [randomOrderTrans_none _ _ hs, PMF.pure_apply] at htr
    split_ifs at htr with heq <;> [(exact fun j ↦ by simp [heq, hs]); exact absurd rfl htr]
  | some j₀ =>
    rw [randomOrderTrans_some_apply (j₀ := j₀) _ _ hs] at htr; dsimp only at htr
    cases hs' : s'.arr <;> rw [hs'] at htr <;> simp only [PMF.pure_apply] at htr <;>
      split_ifs at htr with _ hc' <;> try exact absurd rfl htr
    exacts [fun j ↦ by simp [hc'], fun j ↦ by simp [‹s' = _›],
      fun j ↦ by simp [hc', unitCount, eq_comm],
      absurd ((congrArg PrefixCountState.arr ‹_›).symm.trans hs') (by simp)]

private noncomputable def roMarginModel {T n : ℕ} (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (t : ℕ) (s : PrefixCountState T n) : ℝ :=
  match s.arr with
  | none => if ∑ i, s.counts i ≤ t then (jointCount s.counts).toReal else 0
  | some j => if ∑ i, s.counts i = t + 1 ∧ 0 < s.counts j then
      (multinomCoeff (fun i ↦ s.counts i - unitCount j i) : ℝ) *
        prefixSeqWeight T n jointCount hsupp s.counts else 0

private lemma sum_roStep_eq {n : ℕ} {c : Fin n → ℕ} {k : ℕ} (hk : ∑ i, c i = k + 1)
    {W : ℝ} (X : ℝ) {P : Fin n → ℝ} (hP : ∀ j, 0 < c j → W * P j = X) :
    (∑ j : Fin n, (if ∑ i, c i = k + 1 ∧ 0 < c j then
        (multinomCoeff (fun i ↦ c i - unitCount j i) : ℝ) * W else 0) * P j) =
      (multinomCoeff c : ℝ) * X := by
  rw [Finset.sum_congr rfl (fun j _ ↦ show _ = (if 0 < c j then
        (multinomCoeff (fun i ↦ c i - unitCount j i) : ℝ) else 0) * X by
      simp only [hk, true_and]; split_ifs with hj <;> [rw [mul_assoc, hP j hj]; simp]),
    ← Finset.sum_mul, sum_multinomCoeff_sub_real c (by omega)]

private lemma randomOrder_marginalPMF_eq {T m n : ℕ} (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) :
    ∀ t < T, ∀ s : PrefixCountState T n,
      (marginalPMF (randomOrderNRMInstance T m n C hC r a jointCount hsupp) t s).toReal =
        roMarginModel jointCount hsupp t s := by
  intro t ht; induction t with
  | zero =>
    intro s; rw [marginalPMF_zero]; change (randomOrderInitDist T n jointCount hsupp s).toReal = _
    rw [randomOrderInitDist_apply, roMarginModel]; cases harr : s.arr with
    | none => by_cases hc : s.counts = 0 <;> [simp [hc];
        simp [hc, show ¬ ∑ i, s.counts i ≤ 0 from fun h ↦ hc (eq_zero_of_sum_le_zero h)]]
    | some j =>
      by_cases hc : s.counts = unitCount j
      · simp only [hc, ↓reduceIte, ENNReal.toReal_ofReal (prefixSeqWeight_nonneg _ _ _ _ _),
          sum_unitCount, unitCount_self, Nat.zero_lt_one, and_self,
          show (fun i ↦ unitCount j i - unitCount j i) = 0 from by ext i; simp,
          multinomCoeff_zero, Nat.cast_one, one_mul]
      · simp [hc, show ¬ (∑ i, s.counts i = 1 ∧ 0 < s.counts j) from
          fun ⟨hs, hj⟩ ↦ hc (eq_unitCount_of_sum_eq_one hs hj)]
  | succ t ih =>
    have ht' : t < T := Nat.lt_of_succ_lt ht
    intro s'; rw [marginalPMF_succ, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp_rw [ENNReal.toReal_mul, ih ht']
    change (∑ s : PrefixCountState T n, roMarginModel jointCount hsupp t s *
        (randomOrderTrans T n jointCount hsupp s s').toReal) = _
    rw [roMarginModel]; cases hs' : s'.arr with
    | none =>
      have hs'_eq : s' = PrefixCountState.mk none s'.counts s'.counts_sum_le :=
        PrefixCountState.ext hs' rfl
      rw [sum_prefixCountState_of_counts s'.counts s'.counts_sum_le (fun _ ↦ s'.counts)
          (fun _ ↦ s'.counts_sum_le) _ (fun s hs hne ↦ by
            simp [randomOrderTrans_none _ _ hs, PMF.pure_apply,
              show s' ≠ s from fun h ↦ hne (congrArg PrefixCountState.counts h.symm)])
          (fun s j _ hne ↦ by simp [show randomOrderTrans T n jointCount hsupp s s' = 0 from
            not_not.mp fun htr ↦ hne (funext fun i ↦ by simpa [hs'] using
              (randomOrderTrans_ne_zero_counts jointCount hsupp htr i).symm)])]
      simp only [roMarginModel, PrefixCountState.arr_mk, PrefixCountState.counts_mk]
      rw [randomOrderTrans_none _ _ rfl, PMF.pure_apply, ← hs'_eq]
      simp only [↓reduceIte, ENNReal.toReal_one, mul_one]
      by_cases hle : ∑ i, s'.counts i ≤ t
      · simp [hle, show ∑ i, s'.counts i ≠ t + 1 from by omega, Nat.le_succ_of_le hle]
      · by_cases heq : ∑ i, s'.counts i = t + 1
        · simp only [eq_false hle, eq_true (le_of_eq heq), ↓reduceIte, zero_add]
          rw [sum_roStep_eq heq ((jointCount s'.counts).toReal / (multinomCoeff s'.counts : ℝ))
            fun j _ ↦ by
              have hs := prefixSeqWeight_mul_stop_prob jointCount hsupp
                (by omega : ∑ i, s'.counts i < T) j s'.counts_sum_le
              rwa [← hs'_eq] at hs]
          exact mul_div_cancel₀ _ (by exact_mod_cast (multinomCoeff_pos s'.counts).ne')
        · simp [hle, heq, show ¬ ∑ i, s'.counts i ≤ t + 1 from by omega]
    | some j' =>
      let c₀ := fun i ↦ s'.counts i - unitCount j' i
      have hc₀_le : ∑ i, c₀ i ≤ T :=
        le_trans (Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _) s'.counts_sum_le
      have hnone (s : PrefixCountState T n) (hs : s.arr = none) :
          randomOrderTrans T n jointCount hsupp s s' = 0 := by
        rw [randomOrderTrans_none _ _ hs, PMF.pure_apply]; simp [show s' ≠ s from fun h ↦ by
          cases ((congrArg PrefixCountState.arr h).trans hs).symm.trans hs']
      rw [sum_prefixCountState_of_counts c₀ hc₀_le (fun _ ↦ c₀) (fun _ ↦ hc₀_le) _
        (fun s hs _ ↦ by simp [hnone s hs]) (fun s j _ hne ↦ by
          simp [show randomOrderTrans T n jointCount hsupp s s' = 0 from not_not.mp fun htr ↦ by
            apply hne; ext i; have hi := randomOrderTrans_ne_zero_counts jointCount hsupp htr i
            simp only [hs', Option.some.injEq] at hi; dsimp only [c₀]; rw [hi, unitCount]
            split_ifs <;> omega])]
      simp only [hnone (PrefixCountState.mk none c₀ hc₀_le) rfl, ENNReal.toReal_zero, mul_zero,
        zero_add]
      by_cases hcond' : ∑ i, s'.counts i = t + 2 ∧ 0 < s'.counts j'
      · simp only [eq_true hcond', ↓reduceIte]
        have hc₀_add : s'.counts = fun i ↦ c₀ i + unitCount j' i := funext fun i ↦ by
          simp only [c₀, unitCount]; split_ifs with hij <;> [(subst hij; omega); omega]
        have hc₀_sum : ∑ i, c₀ i = t + 1 := by
          have h1 := congrArg (∑ i, · i) hc₀_add; rw [sum_add_unitCount] at h1; omega
        have hs'_eq : s' = PrefixCountState.mk (some j') (fun i ↦ c₀ i + unitCount j' i)
            (hc₀_add ▸ s'.counts_sum_le) := PrefixCountState.ext hs' hc₀_add
        simp only [roMarginModel, PrefixCountState.arr_mk, PrefixCountState.counts_mk]
        rw [sum_roStep_eq hc₀_sum (prefixSeqWeight T n jointCount hsupp s'.counts) fun j _ ↦ by
          have hstep := prefixSeqWeight_mul_step_prob jointCount hsupp
            (by omega : ∑ i, c₀ i < T) j j' hc₀_le (hc₀_add ▸ s'.counts_sum_le)
          rwa [← hs'_eq, ← hc₀_add] at hstep]
      · simp only [eq_false hcond', ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hpre : ∑ i, c₀ i = t + 1 ∧ 0 < c₀ j
        · rw [show randomOrderTrans T n jointCount hsupp (PrefixCountState.mk (some j) c₀ hc₀_le)
              s' = 0 from not_not.mp fun htr ↦ by
            have hstep := randomOrderTrans_ne_zero_counts jointCount hsupp htr
            have h1 : ∑ i, s'.counts i = ∑ i, (c₀ i + unitCount j' i) := Finset.sum_congr rfl
              fun i _ ↦ by simpa [hs', unitCount, eq_comm] using hstep i
            rw [sum_add_unitCount, hpre.1] at h1
            exact hcond' ⟨h1, by have := hstep j'; simp only [hs', ↓reduceIte] at this; omega⟩]
          simp
        · simp [roMarginModel, hpre]

/-- Total customer arrival count vector along a full `T`-period trajectory `w`. -/
def trajArrivalCount (T n : ℕ) (w : Fin T → PrefixCountState T n) : Fin n → ℕ :=
  fun j ↦ ∑ t : Fin T, if (w t).arr = some j then 1 else 0

private lemma trajArrivalCount_eq_final_of_ne_zero {T m n : ℕ} (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool)
    (jointCount : PMF (Fin n → ℕ)) (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T)
    (hT : 0 < T) (w : Fin T → PrefixCountState T n)
    (hw : prefixPathPMF (randomOrderNRMInstance T m n C hC r a jointCount hsupp) T w ≠ 0) :
    trajArrivalCount T n w = (w ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).counts := by
  have hgen (k : ℕ) (h : Fin (k + 1) → PrefixCountState T n)
      (hh : prefixPathPMF (randomOrderNRMInstance T m n C hC r a jointCount hsupp) (k + 1) h ≠ 0) :
      (fun j ↦ ∑ t : Fin (k + 1), if (h t).arr = some j then 1 else 0) =
        (h (Fin.last k)).counts := by
    induction k with
    | zero => rw [prefixPathPMF_one_apply] at hh; ext j; rw [Fin.last_zero, Fin.sum_univ_one]
              exact (randomOrderInitDist_ne_zero_counts jointCount hsupp hh j).symm
    | succ k ih =>
      rw [prefixPathPMF_succ_succ_apply, mul_ne_zero_iff] at hh
      have h1 := congrFun (ih (Fin.init h) hh.1); dsimp only [Fin.init] at h1
      ext j; rw [Fin.sum_univ_castSucc, randomOrderTrans_ne_zero_counts _ _ hh.2 j, ← h1 j]; rfl
  cases T with | zero => exact absurd hT (lt_irrefl 0) | succ T' => exact hgen T' w hw

/-- Full-horizon arrival count recovery: pushing `pathPMF (randomOrderNRMInstance ...)` forward
via `trajArrivalCount` recovers `jointCount` identically. -/
theorem randomOrder_fullArrivalCount_map (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) :
    (pathPMF (randomOrderNRMInstance T m n C hC r a jointCount hsupp)).map
        (trajArrivalCount T n) = jointCount := by
  classical
  cases T with
  | zero =>
    rw [pathPMF_def]; change (prefixPathPMF _ 0).map (trajArrivalCount 0 n) = jointCount
    rw [prefixPathPMF_zero, PMF.pure_map]; ext c; rw [PMF.pure_apply]
    have hz : trajArrivalCount 0 n Fin.elim0 = 0 := funext fun _ ↦ by simp [trajArrivalCount]
    by_cases hc : c = 0
    · simp [hc, hz, jointCount_zero_eq_one_of_T_zero jointCount hsupp]
    · simp only [hc, hz, ↓reduceIte]; exact not_not.mp fun hne ↦ hc (eq_zero_of_sum_le_zero
        (hsupp c ((jointCount.mem_support_iff c).mpr (Ne.symm hne))))
  | succ T' =>
    rw [pathPMF_def]; let inst := randomOrderNRMInstance (T' + 1) m n C hC r a jointCount hsupp
    have heq_map : (prefixPathPMF inst (T' + 1)).map (trajArrivalCount (T' + 1) n) =
        (marginalPMF inst T').map PrefixCountState.counts := by
      have heval := prefixPathPMF_eval inst (T' + 1) (Fin.last T')
      simp only [Fin.val_last] at heval; rw [← heval, PMF.map_comp]
      ext c; simp only [PMF.map_apply]; exact tsum_congr fun w ↦ by
        by_cases hw : prefixPathPMF inst (T' + 1) w = 0 <;> [simp [hw];
          (rw [trajArrivalCount_eq_final_of_ne_zero C hC r a jointCount hsupp (Nat.succ_pos T')
            w hw]; rfl)]
    change (prefixPathPMF inst (T' + 1)).map (trajArrivalCount (T' + 1) n) = jointCount
    rw [heq_map]; ext c; rw [PMF.map_apply, tsum_fintype]
    rw [← ENNReal.ofReal_toReal (ENNReal.sum_lt_top.mpr fun _ _ ↦ by
        split_ifs <;> simp [PMF.apply_lt_top]).ne,
      ← ENNReal.ofReal_toReal (jointCount.apply_ne_top c)]
    congr 1; rw [ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
    by_cases hc_le : ∑ i, c i ≤ T' + 1
    · rw [sum_prefixCountState_of_counts c hc_le (fun _ ↦ c) (fun _ ↦ hc_le) _
        (fun _ _ hne ↦ by simp [Ne.symm hne]) (fun _ _ _ hne ↦ by simp [Ne.symm hne])]
      dsimp only [inst]; simp only [PrefixCountState.counts_mk, ↓reduceIte]
      simp_rw [randomOrder_marginalPMF_eq C hC r a jointCount hsupp T' (Nat.lt_succ_self T'),
        roMarginModel, PrefixCountState.arr_mk, PrefixCountState.counts_mk]
      by_cases hc_lt : ∑ i, c i ≤ T'
      · simp [hc_lt, show ∑ i, c i ≠ T' + 1 from by omega]
      · have hc_eq : ∑ i, c i = T' + 1 := by omega
        simp only [eq_false hc_lt, ↓reduceIte, zero_add]
        rw [Finset.sum_congr rfl fun j _ ↦ show _ = (if 0 < c j then
              (multinomCoeff (fun i ↦ c i - unitCount j i) : ℝ) else 0) *
              prefixSeqWeight (T' + 1) n jointCount hsupp c by simp [hc_eq],
          ← Finset.sum_mul, sum_multinomCoeff_sub_real c (by omega),
          prefixSeqWeight_of_sum_eq (T' + 1) n jointCount hsupp hc_eq,
          ← show (∏ i, ((c i)! : ℝ)) * (multinomCoeff c : ℝ) = ((∑ i, c i)! : ℝ) from by
            exact_mod_cast multinomCoeff_spec c]
        field_simp [(by positivity : (0 : ℝ) < ∏ i, ((c i)! : ℝ)).ne',
          Nat.cast_ne_zero.mpr (multinomCoeff_pos c).ne']
    · rw [Finset.sum_eq_zero fun s _ ↦ by simp [show c ≠ s.counts from
          fun h ↦ hc_le (h ▸ s.counts_sum_le)], eq_comm]
      exact not_not.mp fun hne ↦ hc_le (hsupp c ((jointCount.mem_support_iff c).mpr
        fun h0' ↦ hne (by rw [h0', ENNReal.toReal_zero])))

/-- Pointwise probability recovery: under `randomOrderNRMInstance`, the probability of observing
total arrival count vector `c` over the `T` periods equals `(jointCount c).toReal`. -/
theorem randomOrder_fullArrivalCount_prob (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (jointCount : PMF (Fin n → ℕ))
    (hsupp : ∀ N ∈ jointCount.support, ∑ j, N j ≤ T) (c : Fin n → ℕ) :
    ((pathPMF (randomOrderNRMInstance T m n C hC r a jointCount hsupp)).map
        (trajArrivalCount T n) c).toReal = (jointCount c).toReal := by
  rw [randomOrder_fullArrivalCount_map]

/-- Independent count-vector distribution (`INDEP` model in Aouad–Ma 2022) constructed as the
product PMF of typewise count distributions `D : Fin n → PMF ℕ`. -/
noncomputable def indepJointCount : (n : ℕ) → (Fin n → PMF ℕ) → PMF (Fin n → ℕ)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, D =>
    (indepJointCount n (Fin.init D)).bind fun N ↦ (D (Fin.last n)).map fun k ↦ Fin.snoc N k

lemma indepJointCount_apply (n : ℕ) (D : Fin n → PMF ℕ) (N : Fin n → ℕ) :
    indepJointCount n D N = ∏ j : Fin n, D j (N j) := by
  induction n with
  | zero => rw [indepJointCount, PMF.pure_apply, Subsingleton.elim N Fin.elim0]; simp
  | succ n ih =>
    rw [indepJointCount, PMF.bind_apply, Fin.prod_univ_castSucc, tsum_eq_single (Fin.init N)]
    · rw [ih, PMF.map_apply, tsum_eq_single (N (Fin.last n)) fun k hk ↦ by
        split_ifs with h
        · exact absurd (by simpa [Fin.snoc_last] using (congrFun h (Fin.last n)).symm) hk
        · rfl]
      simp [Fin.snoc_init_self, Fin.init]
    · exact fun N' hne ↦ mul_eq_zero_of_right _ (by
        rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun k ↦ by
          split_ifs with h <;> [exact absurd (funext fun j : Fin n ↦ by
            simpa [Fin.init] using (congrFun h j.castSucc).symm) hne; rfl])

lemma mem_support_indepJointCount_iff (n : ℕ) (D : Fin n → PMF ℕ) (N : Fin n → ℕ) :
    N ∈ (indepJointCount n D).support ↔ ∀ j : Fin n, N j ∈ (D j).support := by
  simp only [PMF.mem_support_iff, indepJointCount_apply, ne_eq, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

lemma indepJointCount_support_sum_le {T n : ℕ} (D : Fin n → PMF ℕ) (B : Fin n → ℕ)
    (hD : ∀ j, ∀ k ∈ (D j).support, k ≤ B j) (hB : ∑ j, B j ≤ T) :
    ∀ N ∈ (indepJointCount n D).support, ∑ j, N j ≤ T := fun N hN ↦
  (Finset.sum_le_sum fun j _ ↦
    hD j (N j) ((mem_support_indepJointCount_iff n D N).mp hN j)).trans hB

private noncomputable def exactCountFinset (d n : ℕ) : Finset (Fin n → ℕ) := by
  classical exact (boundedCountFinset d n).filter (fun N ↦ ∑ j, N j = d)

private lemma mem_exactCountFinset_iff {d n : ℕ} {N : Fin n → ℕ} :
    N ∈ exactCountFinset d n ↔ ∑ j, N j = d := by
  classical rw [exactCountFinset, Finset.mem_filter, mem_boundedCountFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩

private lemma multinomCoeff_snoc {n : ℕ} (N' : Fin n → ℕ) {k d : ℕ} (hk : k ≤ d)
    (hsum : ∑ j, N' j = k) :
    multinomCoeff (Fin.snoc N' (d - k)) = d.choose k * multinomCoeff N' := by
  have hsum' : ∑ j, Fin.snoc (α := fun _ ↦ ℕ) N' (d - k) j = d := by
    rw [Fin.sum_univ_castSucc]; simp [hsum, Nat.add_sub_cancel' hk]
  have hprod' : ∏ j, (Fin.snoc (α := fun _ ↦ ℕ) N' (d - k) j)! =
      (∏ j, (N' j)!) * (d - k)! := by rw [Fin.prod_univ_castSucc]; simp
  apply Nat.mul_left_cancel (Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
  rw [show ((∏ j, (N' j)!) * (k ! * (d - k)!)) *
      multinomCoeff (Fin.snoc (α := fun _ ↦ ℕ) N' (d - k)) = k ! * ((∏ j,
        (Fin.snoc (α := fun _ ↦ ℕ) N' (d - k) j)!) *
        multinomCoeff (Fin.snoc (α := fun _ ↦ ℕ) N' (d - k))) by rw [hprod']; ring,
    multinomCoeff_spec, hsum', ← Nat.choose_mul_factorial_mul_factorial hk,
    ← hsum, ← multinomCoeff_spec N']; ring

private lemma sum_pow_eq_sum_exactCountFinset : ∀ (n d : ℕ) (p : Fin n → ℝ),
    (∑ j : Fin n, p j) ^ d =
      ∑ N ∈ exactCountFinset d n, (multinomCoeff N : ℝ) * ∏ j : Fin n, p j ^ N j
  | 0, 0, p => by
    classical rw [show exactCountFinset 0 0 = {Fin.elim0} from by
        ext N; simp [mem_exactCountFinset_iff, Subsingleton.elim N Fin.elim0],
      Finset.sum_singleton, show (Fin.elim0 : Fin 0 → ℕ) = 0 from Subsingleton.elim _ _,
      multinomCoeff_zero]; simp
  | 0, d + 1, p => by
    classical rw [show exactCountFinset (d + 1) 0 = ∅ from Finset.eq_empty_iff_forall_notMem.mpr
      fun N hN ↦ by simp [mem_exactCountFinset_iff] at hN]; simp
  | n + 1, d, p => by
    classical
    have hmap : ∀ N ∈ exactCountFinset d (n + 1),
        (∑ j : Fin n, N j.castSucc) ∈ Finset.range (d + 1) := fun N hN ↦ Finset.mem_range.mpr
      (by rw [mem_exactCountFinset_iff, Fin.sum_univ_castSucc] at hN; omega)
    rw [Fin.sum_univ_castSucc, add_pow, ← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show (exactCountFinset d (n + 1)).filter (fun N ↦ ∑ j : Fin n, N j.castSucc = k) =
          (exactCountFinset k n).image (fun N' ↦ Fin.snoc N' (d - k)) from by
        ext N; simp only [Finset.mem_filter, Finset.mem_image, mem_exactCountFinset_iff]
        refine ⟨fun ⟨hs, hi⟩ ↦ ⟨Fin.init N, hi, ?_⟩, fun ⟨N', hN', h⟩ ↦ by
          subst h; rw [Fin.sum_univ_castSucc]; simp [hN', Nat.add_sub_cancel' hk_le]⟩
        rw [← show N (Fin.last n) = d - k by rw [Fin.sum_univ_castSucc] at hs; omega,
          Fin.snoc_init_self],
      Finset.sum_image (fun a _ b _ hab ↦ by
        ext j; simpa [Fin.snoc_castSucc] using congrFun hab j.castSucc),
      sum_pow_eq_sum_exactCountFinset n k (fun j ↦ p j.castSucc), Finset.sum_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun N' hN' ↦ by
      rw [multinomCoeff_snoc N' hk_le (mem_exactCountFinset_iff.mp hN'), Nat.cast_mul,
        Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

/-- Multinomial PMF `Multinomial(d, p)` on count vectors `Fin n → ℕ` summing to `d`. -/
noncomputable def multinomialPMF (n d : ℕ) (p : Fin n → ℝ)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) : PMF (Fin n → ℕ) := by
  classical
  refine PMF.ofFinset (fun N ↦ if ∑ j, N j = d then
      ENNReal.ofReal ((multinomCoeff N : ℝ) * ∏ j : Fin n, p j ^ N j) else 0)
    (exactCountFinset d n) ?_ fun N hN ↦ by
      simp [show ∑ j, N j ≠ d from fun h ↦ hN (mem_exactCountFinset_iff.mpr h)]
  rw [Finset.sum_congr rfl (fun N hN ↦ show (if ∑ j, N j = d then _ else 0) =
        ENNReal.ofReal ((multinomCoeff N : ℝ) * ∏ j : Fin n, p j ^ N j) from by
      simp [mem_exactCountFinset_iff.mp hN]),
    ← ENNReal.ofReal_sum_of_nonneg (fun N _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hp_nn j) _)),
    ← sum_pow_eq_sum_exactCountFinset, hp_sum, one_pow, ENNReal.ofReal_one]

lemma multinomialPMF_apply (n d : ℕ) (p : Fin n → ℝ) (hp_nn : ∀ j, 0 ≤ p j)
    (hp_sum : ∑ j, p j = 1) (N : Fin n → ℕ) :
    multinomialPMF n d p hp_nn hp_sum N = if ∑ j, N j = d then
        ENNReal.ofReal (((∑ i, N i)! / ∏ i, (N i)! : ℕ) * ∏ j : Fin n, p j ^ N j)
      else 0 := by rw [multinomialPMF, PMF.ofFinset_apply]; rfl

lemma sum_eq_of_mem_support_multinomialPMF {n d : ℕ} {p : Fin n → ℝ}
    {hp_nn : ∀ j, 0 ≤ p j} {hp_sum : ∑ j, p j = 1} {N : Fin n → ℕ}
    (hN : N ∈ (multinomialPMF n d p hp_nn hp_sum).support) : ∑ j, N j = d := by
  rw [PMF.mem_support_iff, multinomialPMF_apply] at hN; exact not_not.mp fun hne ↦ by simp_all

/-- Correlated multinomial-mixture count distribution (`CORREL` model in Aouad–Ma 2022): draw
total arrival count `d ~ D`, then draw type counts `(N_0, …, N_{n-1}) ~ Multinomial(d, p)`. -/
noncomputable def correlJointCount (D : PMF ℕ) (n : ℕ) (p : Fin n → ℝ)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) : PMF (Fin n → ℕ) :=
  D.bind fun d ↦ multinomialPMF n d p hp_nn hp_sum

lemma correlJointCount_apply (D : PMF ℕ) (n : ℕ) (p : Fin n → ℝ)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) (N : Fin n → ℕ) :
    correlJointCount D n p hp_nn hp_sum N = D (∑ j, N j) *
      ENNReal.ofReal (((∑ i, N i)! / ∏ i, (N i)! : ℕ) * ∏ j : Fin n, p j ^ N j) := by
  rw [correlJointCount, PMF.bind_apply, tsum_eq_single (∑ j, N j) fun d hd ↦ by
    rw [multinomialPMF_apply]; simp [Ne.symm hd]]; rw [multinomialPMF_apply]; simp

lemma correlJointCount_support_sum_le {T n : ℕ} (D : PMF ℕ) (hD : ∀ d ∈ D.support, d ≤ T)
    (p : Fin n → ℝ) (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) :
    ∀ N ∈ (correlJointCount D n p hp_nn hp_sum).support, ∑ j, N j ≤ T := fun N hN ↦ by
  obtain ⟨d, hd, hNd⟩ := (PMF.mem_support_bind_iff _ _ _).mp hN
  rw [sum_eq_of_mem_support_multinomialPMF hNd]; exact hD d hd

end RandomOrderModel

/-! ### 3. Exogenous-State General Stochastic Process Embedding -/

section ExogenousModel

/-- Finite tagged history state space `Unit ⊕ (Σ t : Fin T, Fin (t.1 + 1) → E)` for embedding
an arbitrary finite-horizon stochastic process `jointLaw : PMF (Fin T → E)` (`sec:Corremodel`). -/
@[expose] def HistoryState (T : ℕ) (E : Type*) : Type _ :=
  Unit ⊕ (Σ t : Fin T, Fin (t.1 + 1) → E)

/-- Degenerate empty history state used when `T = 0`. -/
def HistoryState.empty {T : ℕ} {E : Type*} : HistoryState T E := Sum.inl ()

/-- Tagged prefix history state at period `t : Fin T` recording observed trajectory `h`. -/
def HistoryState.hist {T : ℕ} {E : Type*} (t : Fin T) (h : Fin (t.1 + 1) → E) :
    HistoryState T E := Sum.inr ⟨t, h⟩

instance instFintypeHistoryState (T : ℕ) (E : Type*) [Fintype E] : Fintype (HistoryState T E) :=
  inferInstanceAs (Fintype (Unit ⊕ (Σ t : Fin T, Fin (t.1 + 1) → E)))

/-- Extract the full trajectory from a terminal `HistoryState` (falling back to a support element
of `jointLaw` on non-terminal or unreachable states). -/
noncomputable def lastState {T : ℕ} {E : Type*} (jointLaw : PMF (Fin T → E)) :
    HistoryState T E → Fin T → E
  | Sum.inl () => Classical.choose jointLaw.support_nonempty
  | Sum.inr ⟨t, h⟩ => if ht : t.1 + 1 = T then fun i ↦ h ⟨i.1, by omega⟩
    else Classical.choose jointLaw.support_nonempty

/-- Extract the full trajectory `Fin T → E` from `w : Fin T → HistoryState T E`. -/
noncomputable def lastPathState (T : ℕ) {E : Type*} (jointLaw : PMF (Fin T → E))
    (w : Fin T → HistoryState T E) : Fin T → E :=
  match T with | 0 => Fin.elim0 | T' + 1 => lastState jointLaw (w (Fin.last T'))

/-- Prefix restriction of a `T`-period trajectory `Fin T → E` to its first `k ≤ T` coordinates. -/
def prefixRestrict {T : ℕ} {E : Type*} (k : ℕ) (hk : k ≤ T) (x : Fin T → E) : Fin k → E :=
  fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- Prefix marginal PMF of `jointLaw` on `Fin k → E` (`k ≤ T`). -/
noncomputable def jointPrefixPMF (T : ℕ) {E : Type*} (jointLaw : PMF (Fin T → E))
    (k : ℕ) (hk : k ≤ T) : PMF (Fin k → E) := jointLaw.map (prefixRestrict k hk)

/-- Real-valued prefix marginal probability `P(S_0 = h_0, …, S_{k-1} = h_{k-1})`. -/
noncomputable def jointPrefixProb (T : ℕ) {E : Type*} (jointLaw : PMF (Fin T → E))
    (k : ℕ) (hk : k ≤ T) (h : Fin k → E) : ℝ :=
  (jointPrefixPMF T jointLaw k hk h).toReal

lemma jointPrefixProb_nonneg (T : ℕ) {E : Type*} (jointLaw : PMF (Fin T → E))
    (k : ℕ) (hk : k ≤ T) (h : Fin k → E) : 0 ≤ jointPrefixProb T jointLaw k hk h :=
  ENNReal.toReal_nonneg

lemma jointPrefixPMF_map_init (T : ℕ) {E : Type*} (jointLaw : PMF (Fin T → E))
    (k : ℕ) (hk : k + 1 ≤ T) :
    (jointPrefixPMF T jointLaw (k + 1) hk).map Fin.init =
      jointPrefixPMF T jointLaw k (Nat.le_of_succ_le hk) := by
  rw [jointPrefixPMF, jointPrefixPMF, PMF.map_comp]; rfl

private lemma sum_fin_succ_eq_sum_prod {k : ℕ} {E : Type*} [Fintype E] {M : Type*}
    [AddCommMonoid M] (f : (Fin (k + 1) → E) → M) :
    (∑ x : Fin (k + 1) → E, f x) = ∑ h : Fin k → E, ∑ e : E, f (Fin.snoc h e) := by
  classical
  rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ ↦ E)).symm _ (fun p ↦ f (Fin.snoc p.2 p.1))
    (fun x ↦ by simp [Fin.snocEquiv, Fin.snoc_init_self]), Fintype.sum_prod_type, Finset.sum_comm]

lemma sum_jointPrefixPMF_snoc (T : ℕ) {E : Type*} [Fintype E] (jointLaw : PMF (Fin T → E))
    (k : ℕ) (hk : k + 1 ≤ T) (h : Fin k → E) :
    ∑ e : E, jointPrefixPMF T jointLaw (k + 1) hk (Fin.snoc h e) =
      jointPrefixPMF T jointLaw k (Nat.le_of_succ_le hk) h := by
  classical
  rw [← jointPrefixPMF_map_init T jointLaw k hk, PMF.map_apply, tsum_fintype,
    sum_fin_succ_eq_sum_prod]
  simp_rw [show ∀ (h' : Fin k → E) (e : E), Fin.init (Fin.snoc (α := fun _ ↦ E) h' e) = h' from
    fun _ _ ↦ funext fun i ↦ by simp [Fin.init]]
  rw [Finset.sum_eq_single h (fun _ _ hh' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hh'.symm])
    (by simp)]; simp

lemma sum_jointPrefixProb_snoc (T : ℕ) {E : Type*} [Fintype E] (jointLaw : PMF (Fin T → E))
    (k : ℕ) (hk : k + 1 ≤ T) (h : Fin k → E) :
    ∑ e : E, jointPrefixProb T jointLaw (k + 1) hk (Fin.snoc h e) =
      jointPrefixProb T jointLaw k (Nat.le_of_succ_le hk) h := by
  rw [jointPrefixProb, ← sum_jointPrefixPMF_snoc T jointLaw k hk h,
    ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _]; rfl

/-- Lift a `k`-step exogenous trajectory `h : Fin k → E` (`k ≤ T`) into tagged history states. -/
def historyLift {T : ℕ} {E : Type*} (k : ℕ) (hk : k ≤ T) (h : Fin k → E) :
    Fin k → HistoryState T E :=
  fun t ↦ HistoryState.hist ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩
    (fun u ↦ h ⟨u.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Fin.is_le u)) t.2⟩)

private lemma historyState_hist_ext {T : ℕ} {E : Type*} {t₁ t₂ : Fin T}
    {h₁ : Fin (t₁.1 + 1) → E} {h₂ : Fin (t₂.1 + 1) → E} (ht : t₁ = t₂)
    (hh : ∀ i : Fin (t₁.1 + 1), h₁ i = h₂ ⟨i.1, by rw [← ht]; exact i.2⟩) :
    HistoryState.hist t₁ h₁ = HistoryState.hist t₂ h₂ := by
  subst ht; rw [HistoryState.hist, HistoryState.hist]; congr 2; exact funext hh

private lemma historyLift_snoc {T : ℕ} {E : Type*} {k : ℕ} (hk : k + 2 ≤ T)
    (h : Fin (k + 1) → E) (e : E) :
    Fin.snoc (historyLift (k + 1) (Nat.le_of_succ_le hk) h)
        (HistoryState.hist ⟨k + 1, hk⟩ (Fin.snoc h e)) =
      historyLift (k + 2) hk (Fin.snoc h e) := by
  ext t; refine Fin.lastCases ?_ (fun j ↦ ?_) t
  · rw [Fin.snoc_last]; exact historyState_hist_ext (Fin.ext (by simp)) fun _ ↦ rfl
  · rw [Fin.snoc_castSucc]; exact historyState_hist_ext (Fin.ext (by simp)) fun u ↦
      (Fin.snoc_castSucc (α := fun _ ↦ E) e h ⟨u.1, Nat.lt_of_lt_of_le u.2 j.2⟩).symm

private lemma historyLift_last {T : ℕ} {E : Type*} {k : ℕ} (hk : k + 1 ≤ T)
    (h : Fin (k + 1) → E) :
    historyLift (k + 1) hk h (Fin.last k) = HistoryState.hist ⟨k, hk⟩ h :=
  historyState_hist_ext (Fin.ext (by simp)) fun _ ↦ rfl

private noncomputable def exogCondNextPMF (T : ℕ) {E : Type*} [Fintype E]
    (jointLaw : PMF (Fin T → E)) (k : ℕ) (hk : k + 2 ≤ T) (h : Fin (k + 1) → E)
    (hP : jointPrefixProb T jointLaw (k + 1) (Nat.le_of_succ_le hk) h ≠ 0) : PMF E :=
  let P := jointPrefixProb T jointLaw (k + 1) (Nat.le_of_succ_le hk) h
  PMF.ofFintype (fun e : E ↦
      ENNReal.ofReal (jointPrefixProb T jointLaw (k + 2) hk (Fin.snoc h e) / P)) (by
    have hPpos := lt_of_le_of_ne (jointPrefixProb_nonneg T jointLaw (k + 1) _ h) (Ne.symm hP)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (jointPrefixProb_nonneg _ _ _ _ _)
        hPpos.le), ← Finset.sum_div, sum_jointPrefixProb_snoc, div_self hP, ENNReal.ofReal_one])

/-- Initial distribution on `HistoryState T E` matching the time-`0` marginal of `jointLaw`
when `T > 0` (and `PMF.pure HistoryState.empty` when `T = 0`). -/
noncomputable def exogInitDist (T : ℕ) {E : Type*} (jointLaw : PMF (Fin T → E)) :
    PMF (HistoryState T E) :=
  if hT : 0 < T then (jointPrefixPMF T jointLaw 1 hT).map (fun h₀ ↦ HistoryState.hist ⟨0, hT⟩ h₀)
  else PMF.pure HistoryState.empty

/-- One-step conditional transition kernel on `HistoryState T E` extending prefix `h` to
`Fin.snoc h e` (defaulting to `PMF.pure s` when unreachable or at the horizon). -/
noncomputable def exogTrans (T : ℕ) {E : Type*} [Fintype E] (jointLaw : PMF (Fin T → E))
    (s : HistoryState T E) : PMF (HistoryState T E) :=
  match s with
  | Sum.inl () => PMF.pure s
  | Sum.inr ⟨k, h⟩ =>
    if hcond : k.1 + 1 < T ∧ jointPrefixProb T jointLaw (k.1 + 1) k.2 h ≠ 0 then
      (exogCondNextPMF T jointLaw k.1 hcond.1 h hcond.2).map
        (fun e ↦ HistoryState.hist ⟨k.1 + 1, hcond.1⟩ (Fin.snoc h e))
    else PMF.pure s

private lemma exogTrans_hist {T : ℕ} {E : Type*} [Fintype E] (jointLaw : PMF (Fin T → E))
    {k : ℕ} (hk : k + 2 ≤ T) (h : Fin (k + 1) → E)
    (hP : jointPrefixProb T jointLaw (k + 1) (Nat.le_of_succ_le hk) h ≠ 0) :
    exogTrans T jointLaw (HistoryState.hist ⟨k, Nat.le_of_succ_le hk⟩ h) =
      (exogCondNextPMF T jointLaw k hk h hP).map
        (fun e ↦ HistoryState.hist ⟨k + 1, hk⟩ (Fin.snoc h e)) := by
  rw [exogTrans.eq_def, HistoryState.hist]; dsimp only
  split_ifs with hcond <;> [rfl; exact absurd ⟨hk, hP⟩ hcond]

/-- Markovian NRM embedding of an arbitrary finite-horizon exogenous state process
`jointLaw : PMF (Fin T → E)` (`sec:Corremodel`, Truong–Wang 2019). -/
@[expose] noncomputable def exogNRMInstance (T m n : ℕ) (hn : 0 < n) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) {E : Type*} [Fintype E]
    (jointLaw : PMF (Fin T → E)) (typeOfE : E → Fin n) :
    NRMInstance (HistoryState T E) where
  T := T; m := m; n := n; C := C; hC := hC; r := r; a := a
  typeOf := fun s ↦ match s with
    | Sum.inl () => ⟨0, hn⟩
    | Sum.inr ⟨k, h⟩ => typeOfE (h (Fin.last k.1))
  initDist := exogInitDist T jointLaw; trans := fun _ s ↦ exogTrans T jointLaw s

/-- Prefix-path law equivalence: for every `k ≤ T`, `prefixPathPMF (exogNRMInstance ...)` is the
pushforward of `jointPrefixPMF T jointLaw k hk` along `historyLift k hk`. -/
theorem exog_prefixPathPMF_eq (T m n : ℕ) (hn : 0 < n) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) {E : Type*} [Fintype E]
    (jointLaw : PMF (Fin T → E)) (typeOfE : E → Fin n) (k : ℕ) (hk : k ≤ T) :
    prefixPathPMF (exogNRMInstance T m n hn C hC r a jointLaw typeOfE) k =
      (jointPrefixPMF T jointLaw k hk).map (historyLift k hk) := by
  classical
  induction k with
  | zero =>
    rw [prefixPathPMF_zero]; ext w
    have hs : ∀ x : Fin 0 → E, x = Fin.elim0 := fun x ↦ Subsingleton.elim x _
    rw [PMF.pure_apply, Subsingleton.elim w Fin.elim0, PMF.map_apply,
      tsum_eq_single Fin.elim0 fun x hx ↦ absurd (hs x) hx]
    simp only [Subsingleton.elim (historyLift 0 hk Fin.elim0) Fin.elim0, ↓reduceIte]
    exact ((tsum_eq_single Fin.elim0 fun x hx ↦ absurd (hs x) hx).symm.trans
      (jointPrefixPMF T jointLaw 0 hk).tsum_coe).symm
  | succ k ih => cases k with
    | zero =>
      rw [prefixPathPMF_one]; change (exogInitDist T jointLaw).map (fun s _ ↦ s) = _
      rw [exogInitDist]; simp only [Nat.succ_le_iff.mp hk, ↓reduceDIte, PMF.map_comp]
      exact congrArg (jointPrefixPMF T jointLaw 1 hk).map (funext fun h₀ ↦ funext fun t ↦ by
        rw [Fin.fin_one_eq_zero t]; exact (historyLift_last hk h₀).symm)
    | succ k =>
      have hk1 : k + 1 ≤ T := Nat.le_of_succ_le hk
      rw [prefixPathPMF_succ_succ, ih hk1]
      simp_rw [show ∀ t s, (exogNRMInstance T m n hn C hC r a jointLaw typeOfE).trans t s =
          exogTrans T jointLaw s from fun _ _ ↦ rfl]
      rw [PMF.bind_map]; ext w; rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      conv_rhs => rw [sum_fin_succ_eq_sum_prod]
      refine Finset.sum_congr rfl fun h _ ↦ ?_; simp only [Function.comp_apply]
      by_cases hh : jointPrefixPMF T jointLaw (k + 1) hk1 h = 0
      · simp [hh, show ∀ e : E, jointPrefixPMF T jointLaw (k + 2) hk (Fin.snoc h e) = 0 from
          fun e ↦ by
            have h0 := sum_jointPrefixPMF_snoc T jointLaw (k + 1) hk h
            rw [hh, Finset.sum_eq_zero_iff] at h0; exact h0 e (Finset.mem_univ e)]
      · have hP0 : jointPrefixProb T jointLaw (k + 1) hk1 h ≠ 0 := fun hz ↦ hh (by
          rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ h), ← ENNReal.ofReal_zero]
          exact congrArg ENNReal.ofReal hz)
        have hPpos := lt_of_le_of_ne (jointPrefixProb_nonneg _ _ _ _ _) (Ne.symm hP0)
        rw [historyLift_last hk1 h, exogTrans_hist jointLaw hk h hP0, PMF.map_comp,
          show (fun s' ↦ Fin.snoc (historyLift (k + 1) hk1 h) s') ∘
              (fun e ↦ HistoryState.hist ⟨k + 1, hk⟩ (Fin.snoc h e)) =
              (fun e ↦ historyLift (k + 2) hk (Fin.snoc h e)) from
            funext fun e ↦ historyLift_snoc hk h e,
          PMF.map_apply, ← ENNReal.tsum_mul_left, tsum_fintype]
        refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [exogCondNextPMF, PMF.ofFintype_apply]
        split_ifs
        · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ h), ← ENNReal.ofReal_toReal
              (PMF.apply_ne_top (jointPrefixPMF T jointLaw (k + 2) hk) (Fin.snoc h e))]
          change ENNReal.ofReal (jointPrefixProb _ _ _ _ _) *
              ENNReal.ofReal (jointPrefixProb _ _ _ _ _ / jointPrefixProb _ _ _ _ _) = _
          rw [← ENNReal.ofReal_mul hPpos.le, mul_div_cancel₀ _ hP0]; rfl
        · rw [mul_zero]

/-- Full-horizon trajectory law of `exogNRMInstance` equals `jointLaw.map (historyLift T le_rfl)`.
-/
theorem exog_pathPMF_eq (T m n : ℕ) (hn : 0 < n) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) {E : Type*} [Fintype E]
    (jointLaw : PMF (Fin T → E)) (typeOfE : E → Fin n) :
    pathPMF (exogNRMInstance T m n hn C hC r a jointLaw typeOfE) =
      jointLaw.map (historyLift T le_rfl) := by
  rw [pathPMF_def]; change prefixPathPMF _ T = _
  rw [exog_prefixPathPMF_eq T m n hn C hC r a jointLaw typeOfE T le_rfl, jointPrefixPMF]
  exact congrArg (·.map (historyLift T le_rfl)) (PMF.map_id jointLaw)

/-- Exact exogenous process recovery: pushing `pathPMF (exogNRMInstance ...)` forward via
`lastPathState` recovers `jointLaw` identically. -/
theorem exog_pathPMF_map_last_eq (T m n : ℕ) (hn : 0 < n) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) {E : Type*} [Fintype E]
    (jointLaw : PMF (Fin T → E)) (typeOfE : E → Fin n) :
    (pathPMF (exogNRMInstance T m n hn C hC r a jointLaw typeOfE)).map
        (lastPathState T jointLaw) = jointLaw := by
  rw [exog_pathPMF_eq, PMF.map_comp, show lastPathState T jointLaw ∘ historyLift T le_rfl = id from
      by ext x i; cases T with | zero => exact Fin.elim0 i | succ T' =>
        simp [lastPathState, historyLift_last, HistoryState.hist, lastState], PMF.map_id]

/-- Exact exogenous process recovery via `lastState` for any positive horizon `0 < T`. -/
theorem exog_pathPMF_map_lastState_eq (T m n : ℕ) (hT : 0 < T) (hn : 0 < n) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) {E : Type*} [Fintype E]
    (jointLaw : PMF (Fin T → E)) (typeOfE : E → Fin n) :
    (pathPMF (exogNRMInstance T m n hn C hC r a jointLaw typeOfE)).map
        (fun w ↦ lastState jointLaw (w ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩)) = jointLaw := by
  cases T with | zero => exact absurd hT (lt_irrefl 0) | succ T' =>
    exact exog_pathPMF_map_last_eq (T' + 1) m n hn C hC r a jointLaw typeOfE

/-- Exact customer-type process recovery: pushing `pathPMF (exogNRMInstance ...)` forward by
the Markov customer-type map `typeOf` recovers `jointLaw.map (fun x t ↦ typeOfE (x t))`. -/
theorem exog_pathPMF_map_typeOf_eq (T m n : ℕ) (hn : 0 < n) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) {E : Type*} [Fintype E]
    (jointLaw : PMF (Fin T → E)) (typeOfE : E → Fin n) :
    (pathPMF (exogNRMInstance T m n hn C hC r a jointLaw typeOfE)).map
        (fun w t ↦ (exogNRMInstance T m n hn C hC r a jointLaw typeOfE).typeOf (w t)) =
      jointLaw.map (fun x t ↦ typeOfE (x t)) := by
  change (pathPMF (exogNRMInstance T m n hn C hC r a jointLaw typeOfE)).map
      (fun (w : Fin T → HistoryState T E) (t : Fin T) ↦
        (exogNRMInstance T m n hn C hC r a jointLaw typeOfE).typeOf (w t)) = _
  rw [exog_pathPMF_eq, PMF.map_comp]; rfl

end ExogenousModel

/-! ### 4. High-Variance Total Arrival Count Recovery -/

section HighVarianceCountModel

/-- Total customer arrival count along a trajectory `w : Fin hv.T → Fin (hv.n + 1)` of
`hvNRMInstance hv` (counting periods with non-zero state `w t ≠ 0`). -/
def hvArrivalCount (hv : HVModel) (w : Fin hv.T → Fin (hv.n + 1)) : ℕ :=
  ∑ t : Fin hv.T, if w t ≠ 0 then 1 else 0

private def hvPrefixCountActive (hv : HVModel) (k : ℕ)
    (w : Fin (k + 1) → Fin (hv.n + 1)) : ℕ × Bool :=
  (∑ t : Fin (k + 1), if w t ≠ 0 then 1 else 0, decide (w (Fin.last k) ≠ 0))

private noncomputable def hvCountStepPMF (hv : HVModel) (k : ℕ) :
    ℕ × Bool → PMF (ℕ × Bool)
  | (d, false) => PMF.pure (d, false)
  | (d, true) =>
    (boolPMF (survivalRate hv k) (survivalRate_nonneg hv k)
      (survivalRate_le_one hv k)).map fun b ↦ if b then (d + 1, true) else (d, false)

private lemma hvNRMInstance_trans_zero (hv : HVModel) (t : ℕ) :
    (hvNRMInstance hv).trans t 0 = PMF.pure 0 := by
  classical
  ext s; rw [PMF.pure_apply]; refine Fin.cases ?_ (fun j ↦ ?_) s
  · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hvNRMInstance_trans_zero_zero,
      ENNReal.ofReal_one]; simp
  · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hvNRMInstance_trans_zero_succ,
      ENNReal.ofReal_zero]; simp [Fin.succ_ne_zero]

private lemma hv_trans_map_prefixCountActive (hv : HVModel) (k : ℕ)
    (h : Fin (k + 1) → Fin (hv.n + 1)) :
    ((hvNRMInstance hv).trans k (h (Fin.last k))).map
        (fun s' ↦ hvPrefixCountActive hv (k + 1) (Fin.snoc h s')) =
      hvCountStepPMF hv k (hvPrefixCountActive hv k h) := by
  classical
  let d := ∑ t : Fin (k + 1), if h t ≠ 0 then 1 else 0
  have hsnoc : ∀ s', hvPrefixCountActive hv (k + 1) (Fin.snoc h s') =
      (d + (if s' ≠ 0 then 1 else 0), decide (s' ≠ 0)) := fun s' ↦ by
    dsimp [hvPrefixCountActive, d]; rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hsnoc]
  by_cases h0 : h (Fin.last k) = 0
  · have hact : hvPrefixCountActive hv k h = (d, false) := by
      dsimp [hvPrefixCountActive, d]; simp [h0]
    rw [hact, hvCountStepPMF, h0, hvNRMInstance_trans_zero, PMF.pure_map]; simp
  · have hact : hvPrefixCountActive hv k h = (d, true) := by
      dsimp [hvPrefixCountActive, d]; simp [h0]
    have hlt := (h (Fin.last k)).isLt
    have hpos : 0 < (h (Fin.last k)).1 := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
    let j : Fin hv.n := ⟨(h (Fin.last k)).1 - 1, Nat.sub_lt_left_of_lt_add hpos (by omega)⟩
    have hj : h (Fin.last k) = j.succ :=
      Fin.ext (by simp [j, Nat.sub_add_cancel hpos])
    rw [hact, hvCountStepPMF, hj]; ext ⟨d', b'⟩
    simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_succ, Fintype.sum_bool]
    have htr0 : (hvNRMInstance hv).trans k j.succ 0 = ENNReal.ofReal (1 - survivalRate hv k) := by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hvNRMInstance_trans_succ_zero]
    have htrS : ∀ j' : Fin hv.n, (hvNRMInstance hv).trans k j.succ j'.succ =
        ENNReal.ofReal (survivalRate hv k * hv.lam (k + 1) j') := fun j' ↦ by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hvNRMInstance_trans_succ_succ]
    have hsumS : (∑ j' : Fin hv.n, ENNReal.ofReal (survivalRate hv k * hv.lam (k + 1) j')) =
        ENNReal.ofReal (survivalRate hv k) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j' _ ↦ mul_nonneg (survivalRate_nonneg hv k)
          (hv.hlam_nn (k + 1) j')), ← Finset.mul_sum, hv.hlam_sum (k + 1), mul_one]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, decide_false, Fin.succ_ne_zero,
      htr0, htrS, boolPMF_apply, Bool.false_eq_true]
    have hsum' : (∑ x : Fin hv.n, if (d', b') = (d + 1, true) then
          ENNReal.ofReal (survivalRate hv k * hv.lam (k + 1) x) else 0) =
        if (d', b') = (d + 1, true) then ENNReal.ofReal (survivalRate hv k) else 0 := by
      by_cases hp : (d', b') = (d + 1, true) <;> simp [hp, hsumS]
    simpa [add_comm] using congrArg
      (· + if (d', b') = (d, false) then ENNReal.ofReal (1 - survivalRate hv k) else 0) hsum'

private noncomputable def hvCountModelVal (hv : HVModel) (k d : ℕ) (b : Bool) : ℝ≥0∞ :=
  if b then if d = k + 1 then ENNReal.ofReal (arrivalProb hv k) else 0
  else if 1 ≤ d ∧ d ≤ k then hv.D d else 0

private lemma hv_prefixPathPMF_map_countActive_apply (hv : HVModel) (k d' : ℕ) (b' : Bool) :
    ((prefixPathPMF (hvNRMInstance hv) (k + 1)).map (hvPrefixCountActive hv k)) (d', b') =
      hvCountModelVal hv k d' b' := by
  classical
  induction k generalizing d' b' with
  | zero =>
    rw [prefixPathPMF_one, PMF.map_comp, PMF.map_apply, tsum_fintype, Fin.sum_univ_succ]
    have hi0 : (hvNRMInstance hv).initDist 0 = 0 := by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hvNRMInstance_initDist_zero,
        ENNReal.ofReal_zero]
    have hiS : ∀ j : Fin hv.n, (hvNRMInstance hv).initDist j.succ = ENNReal.ofReal (hv.lam 0 j) :=
      fun j ↦ by rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hvNRMInstance_initDist_succ]
    have hactS : ∀ j : Fin hv.n, hvPrefixCountActive hv 0 (fun _ ↦ j.succ) = (1, true) :=
      fun _ ↦ by dsimp [hvPrefixCountActive]; simp
    have hlam : (∑ j : Fin hv.n, ENNReal.ofReal (hv.lam 0 j)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hv.hlam_nn 0 j), hv.hlam_sum 0,
        ENNReal.ofReal_one]
    simp only [Function.comp_apply, hi0, ite_self, zero_add]
    simp_rw [hiS, hactS]; cases b' <;> dsimp [hvCountModelVal]
    · rw [Finset.sum_eq_zero fun _ _ ↦ by simp]
      exact (ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ by omega).symm
    · by_cases hd : d' = 1 <;> simp [hd, hlam, arrivalProb_zero]
  | succ k ih =>
    have hstep : (prefixPathPMF (hvNRMInstance hv) (k + 2)).map (hvPrefixCountActive hv (k + 1)) =
        ((prefixPathPMF (hvNRMInstance hv) (k + 1)).map (hvPrefixCountActive hv k)).bind
          (hvCountStepPMF hv k) := by
      rw [prefixPathPMF_succ_succ, PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun h ↦ (PMF.map_comp _ _ _).trans
        (hv_trans_map_prefixCountActive hv k h))
    rw [hstep, PMF.bind_apply, tsum_eq_sum (s := (Finset.range (k + 2)) ×ˢ Finset.univ) fun p hp ↦
      by
        rcases p with ⟨d, b⟩; rw [ih d b]; refine mul_eq_zero.mpr (Or.inl ?_)
        dsimp [hvCountModelVal]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          split_ifs with hdk
        exacts [absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_univ _⟩) hp, rfl,
          absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_univ _⟩) hp, rfl]]
    rw [Finset.sum_product]; simp_rw [Fintype.sum_bool, ih, hvCountModelVal, hvCountStepPMF]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, PMF.map_apply, tsum_fintype,
      Fintype.sum_bool, boolPMF_apply]
    cases b' <;> dsimp [hvCountModelVal]
    · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true]
      rw [Finset.sum_add_distrib, Finset.sum_eq_single (k + 1) (fun d _ hd ↦ by simp [hd])
        (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hk1 : d' = k + 1
      · subst hk1
        rw [Finset.sum_eq_zero fun d _ ↦ by
            by_cases h1 : 1 ≤ d ∧ d ≤ k
            · simp [h1, show k + 1 ≠ d by omega]
            · simp [h1]]
        simp [← ENNReal.ofReal_mul (arrivalProb_nonneg hv k), mul_sub, mul_one,
          arrivalProb_mul_survivalRate, arrivalProb_sub_succ,
          ENNReal.ofReal_toReal (hv.D.apply_ne_top _)]
      · by_cases hrange : 1 ≤ d' ∧ d' ≤ k
        · rw [Finset.sum_eq_single d' (fun d _ hd ↦ by simp [hd.symm])
            (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
          simp [hrange, Nat.le_succ_of_le hrange.2, hk1]
        · rw [Finset.sum_eq_zero fun d _ ↦ by
              by_cases h1 : 1 ≤ d ∧ d ≤ k <;> by_cases h2 : d' = d <;> simp_all]
          simp [hk1, show ¬ (1 ≤ d' ∧ d' ≤ k + 1) by omega]
    · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, and_true]
      rw [Finset.sum_add_distrib, Finset.sum_eq_single (k + 1) (fun d _ hd ↦ by simp [hd])
        (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm),
        Finset.sum_eq_zero (fun _ _ ↦ by simp), add_zero]
      by_cases hk2 : d' = k + 2 <;>
        simp [hk2, ← ENNReal.ofReal_mul (arrivalProb_nonneg hv k), arrivalProb_mul_survivalRate]

private lemma hv_arrivalCount_pmf_apply (hv : HVModel) (hT : 0 < hv.T) (d : ℕ) :
    (pathPMF (hvNRMInstance hv)).map (hvArrivalCount hv) d =
      if d < hv.T then hv.D d else
        if d = hv.T then ENNReal.ofReal (arrivalProb hv (hv.T - 1)) else 0 := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  have hcast : ∀ m, hv.T = m → ((prefixPathPMF (hvNRMInstance hv) hv.T).map (hvArrivalCount hv)) d =
      ((prefixPathPMF (hvNRMInstance hv) m).map
        (fun w : Fin m → Fin (hv.n + 1) ↦ ∑ t, if w t ≠ 0 then 1 else 0)) d := by
    rintro _ rfl; rfl
  have hmap : (pathPMF (hvNRMInstance hv)).map (hvArrivalCount hv) d =
      (((prefixPathPMF (hvNRMInstance hv) (k + 1)).map (hvPrefixCountActive hv k)).map
        Prod.fst) d := by
    rw [pathPMF_def]; change ((prefixPathPMF (hvNRMInstance hv) hv.T).map (hvArrivalCount hv)) d = _
    rw [hcast (k + 1) hk, PMF.map_comp]; rfl
  rw [hmap, PMF.map_apply, tsum_eq_sum (s := (Finset.range (k + 2)) ×ˢ Finset.univ) fun p hp ↦ by
    rcases p with ⟨d₀, b₀⟩; rw [hv_prefixPathPMF_map_countActive_apply]
    dsimp [hvCountModelVal]; cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs with h1 h2
    exacts [absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩)
        hp, rfl, rfl,
      absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩) hp,
      rfl, rfl]]
  rw [Finset.sum_product]; simp_rw [Fintype.sum_bool, hv_prefixPathPMF_map_countActive_apply,
    hvCountModelVal]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : d < k + 2
  · rw [Finset.sum_eq_single d (fun d₀ _ hd ↦ by simp [hd.symm])
      (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm)]
    simp only [↓reduceIte]; by_cases hd0 : d = 0
    · subst hd0; simp [hv.hD0, hk]
    · by_cases hdk : d ≤ k
      · simp [hk, show d < k + 1 by omega, hdk, show d ≠ k + 1 by omega, show 1 ≤ d by omega]
      · have hdeq : d = k + 1 := by omega
        subst hdeq; simp [hk]
  · rw [Finset.sum_eq_zero fun d₀ hd₀ ↦ by
      have := Finset.mem_range.mp hd₀; simp [show d ≠ d₀ by omega]]
    simp [show ¬ d < hv.T by omega, show d ≠ hv.T by omega]

/-- Pointwise arrival-count recovery (`d < hv.T`): the probability of observing `d` customer
arrivals under `hvNRMInstance hv` equals `(hv.D d).toReal` (`sec:Corremodel`). -/
theorem hv_arrivalCount_prob_of_lt (hv : HVModel) (hT : 0 < hv.T) {d : ℕ} (hd : d < hv.T) :
    ((pathPMF (hvNRMInstance hv)).map (hvArrivalCount hv) d).toReal = (hv.D d).toReal := by
  rw [hv_arrivalCount_pmf_apply hv hT d, ite_eq_left_iff.mpr fun hn ↦ absurd hd hn]

/-- Horizon-truncated arrival-count recovery (`d = hv.T`): the probability of observing `hv.T`
arrivals under `hvNRMInstance hv` equals `P(D ≥ hv.T) = arrivalProb hv (hv.T - 1)`. -/
theorem hv_arrivalCount_prob_top (hv : HVModel) (hT : 0 < hv.T) :
    ((pathPMF (hvNRMInstance hv)).map (hvArrivalCount hv) hv.T).toReal =
      arrivalProb hv (hv.T - 1) := by
  rw [hv_arrivalCount_pmf_apply hv hT hv.T,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn, ENNReal.toReal_ofReal (arrivalProb_nonneg hv _)]

/-- Exact high-variance total arrival-count law recovery (`paper.tex:207`, `sec:Corremodel`):
when `D` is supported on `{1, …, hv.T}`, pushing `pathPMF (hvNRMInstance hv)` forward via
`hvArrivalCount hv` recovers `hv.D` identically. -/
theorem hv_arrivalCount_map_eq_D (hv : HVModel) (hsupp : ∀ d ∈ hv.D.support, d ≤ hv.T) :
    (pathPMF (hvNRMInstance hv)).map (hvArrivalCount hv) = hv.D := by
  have hT : 0 < hv.T := by
    obtain ⟨d₀, hd₀⟩ := hv.D.support_nonempty
    have h0 : d₀ ≠ 0 := fun h ↦ by simp [h, hv.hD0] at hd₀
    exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (hsupp d₀ hd₀)
  ext d; rw [hv_arrivalCount_pmf_apply hv hT d]
  split_ifs with hlt heq
  · rfl
  · subst heq
    have hap : arrivalProb hv (hv.T - 1) = (hv.D hv.T).toReal := by
      rw [arrivalProb_eq_tsum, show hv.T - 1 + 1 = hv.T by omega,
        tsum_eq_single hv.T fun d' hd' ↦ ?_, ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn]
      by_cases hle : hv.T ≤ d'
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn]
        have hgt : ¬ d' ≤ hv.T := by omega
        have h0 : hv.D d' = 0 := not_not.mp fun hn ↦
          hgt (hsupp d' ((hv.D.mem_support_iff d').mpr hn))
        rw [h0, ENNReal.toReal_zero]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
    rw [hap, ENNReal.ofReal_toReal (hv.D.apply_ne_top _)]
  · have hgt : ¬ d ≤ hv.T := by omega
    exact (not_not.mp fun hn ↦ hgt (hsupp d ((hv.D.mem_support_iff d).mpr hn))).symm

end HighVarianceCountModel

attribute [nolint defsWithUnderscore] indepNRMInstance PrefixCountState PrefixCountState.mk
  PrefixCountState.arr PrefixCountState.counts instFintypePrefixCountState unitCount countVec
  boundedCountFinset prefixSeqWeight randomOrderInitDist randomOrderTrans randomOrderNRMInstance
  arrivalPrefixState trajArrivalCount indepJointCount multinomialPMF correlJointCount HistoryState
  HistoryState.empty HistoryState.hist instFintypeHistoryState lastState lastPathState
  prefixRestrict jointPrefixPMF jointPrefixProb historyLift exogInitDist exogTrans
  exogNRMInstance hvArrivalCount

end Papers.arxiv_2305_05829
