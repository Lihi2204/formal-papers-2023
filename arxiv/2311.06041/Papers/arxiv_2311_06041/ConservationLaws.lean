module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Edgar van Boven, Ioannis
   Manolopoulos, Trivik Verma, Gert Buiten, Frank Pijpers, Hans van Hooff, Piet Van Mieghem,
   "Time Dynamics of the Dutch Municipality Network", arXiv:2311.06041 (v1),
   https://arxiv.org/abs/2311.06041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2311_06041.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conservation Laws for Area, Population, Zipf Scaling, and Abolishment

Formalization of the municipality count, area, log-area, population scaling, Zipf rank-size,
and abolishment likelihood conservation laws from Jokić et al., *Time Dynamics of the Dutch
Municipality Network* (`arXiv:2311.06041v1`):
- municipality count recurrence and pure-merging telescoping identity (Section 3.1),
- linear and logarithmic area merger conservation laws (Section 3.2 and Appendix G.1),
- multiplicative population increase and proportional scaling laws (Sections 4.1 and 4.4),
- Zipf rank-size population ratio, log-mean, log-variance, and power-law exponent relation
  (Section 3.3.1 and Appendices G.2–G.3),
- positivity and scale invariance of the abolishment likelihood index (Section 4.3).

All proofs rely solely on standard Lean axioms.
-/

namespace Papers.arxiv_2311_06041

public section

open scoped BigOperators

section NodeCountRecurrence

/-- Iterating the municipality count recurrence `N (j + 1) = N j + N_n j - N_a j` over `d`
steps yields the telescoping sum of net changes. -/
theorem nodeCount_iter (N N_n N_a : ℕ → ℤ)
    (hrec : ∀ j, N (j + 1) = N j + N_n j - N_a j) (m d : ℕ) :
    N (m + d) = N m + ∑ j ∈ Finset.range d, (N_n (m + j) - N_a (m + j)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, hrec (m + d), ih, Finset.sum_range_succ]
    ring

/-- Under pure merging `N (j + 1) = N j - N_a j`, the municipality count at step `k ≥ m` equals
the initial count at step `m` minus the cumulative number of abolished municipalities. -/
theorem nodeCount_iter_pure_merging (N N_a : ℕ → ℤ)
    (hrec : ∀ j, N (j + 1) = N j - N_a j) {m k : ℕ} (hmk : m ≤ k) :
    N k = N m - ∑ j ∈ Finset.Ico m k, N_a j := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [hrec k, ih, Finset.sum_Ico_succ_top hmk]
    ring

end NodeCountRecurrence

section AreaMergerLaws

variable {V : Type*}

/-- Area vector after abolishing the municipalities in `A` and annexing their areas into the
surviving municipality `η`. -/
noncomputable def mergedArea [DecidableEq V] (A : Finset V) (η : V) (s : V → ℝ) :
    {i : V // i ∉ A} → ℝ :=
  fun i => if i.1 = η then s η + ∑ j ∈ A, s j else s i.1

theorem mergedArea_def [DecidableEq V] (A : Finset V) (η : V) (s : V → ℝ) :
    mergedArea A η s = fun i => if i.1 = η then s η + ∑ j ∈ A, s j else s i.1 := by
  rfl

@[simp]
theorem mergedArea_apply [DecidableEq V] (A : Finset V) (η : V) (s : V → ℝ)
    (i : {i : V // i ∉ A}) :
    mergedArea A η s i = if i.1 = η then s η + ∑ j ∈ A, s j else s i.1 := by
  rfl

private lemma card_lt_of_not_mem [Fintype V] (A : Finset V) {η : V} (hη : η ∉ A) :
    A.card < Fintype.card V := by
  have hss : A ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h =>
    hη (h ▸ Finset.mem_univ η)
  simpa using Finset.card_lt_card hss

private lemma card_subtype_not_mem_eq [Fintype V] [DecidableEq V] (A : Finset V) :
    Fintype.card {i : V // i ∉ A} = Fintype.card V - A.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

private lemma card_subtype_not_mem_cast [Fintype V] [DecidableEq V] (A : Finset V) {η : V}
    (hη : η ∉ A) :
    (Fintype.card {i : V // i ∉ A} : ℝ) = (Fintype.card V : ℝ) - (A.card : ℝ) := by
  rw [card_subtype_not_mem_eq, Nat.cast_sub (le_of_lt (card_lt_of_not_mem A hη))]

private lemma card_sub_pos [Fintype V] (A : Finset V) {η : V} (hη : η ∉ A) :
    (0 : ℝ) < (Fintype.card V : ℝ) - (A.card : ℝ) := by
  have hlt : (A.card : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast card_lt_of_not_mem A hη
  linarith

private lemma card_pos_of_elem [Fintype V] (η : V) :
    (0 : ℝ) < (Fintype.card V : ℝ) := by
  have : Nonempty V := ⟨η⟩
  exact_mod_cast Fintype.card_pos (α := V)

private lemma sum_subtype_not_mem [Fintype V] [DecidableEq V] (A : Finset V) (f : V → ℝ) :
    ∑ i : {i : V // i ∉ A}, f i.1 = ∑ i ∈ Aᶜ, f i := by
  rw [← Finset.sum_subtype Aᶜ (fun x => Finset.mem_compl)]

/-- Annexing the abolished municipalities `A` into a surviving municipality `η ∉ A` preserves
the total area. -/
theorem totalArea_merged [Fintype V] [DecidableEq V] (A : Finset V) (η : V) (s : V → ℝ)
    (hη : η ∉ A) :
    ∑ i : {i : V // i ∉ A}, mergedArea A η s i = ∑ i : V, s i := by
  have hpoint :
      ∀ i : {i : V // i ∉ A},
        mergedArea A η s i = s i.1 + if i = ⟨η, hη⟩ then ∑ j ∈ A, s j else 0 := by
    intro i
    rw [mergedArea_apply]
    by_cases hi : i.1 = η
    · have hi' : i = ⟨η, hη⟩ := Subtype.ext hi
      simp [hi']
    · have hi' : i ≠ ⟨η, hη⟩ := fun h => hi (congrArg Subtype.val h)
      simp [hi, hi']
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_subtype_not_mem]
  exact Finset.sum_compl_add_sum A s

/-- Conservation law for the mean area after abolishing `A` into `η ∉ A`. -/
theorem area_mean_merger_law [Fintype V] [DecidableEq V] (A : Finset V) (η : V) (s : V → ℝ)
    (hη : η ∉ A) :
    vecMean (mergedArea A η s) =
      (1 + (A.card : ℝ) / ((Fintype.card V : ℝ) - (A.card : ℝ))) * vecMean s := by
  rw [vecMean_def, vecMean_def, totalArea_merged A η s hη, card_subtype_not_mem_cast A hη]
  have hN : (Fintype.card V : ℝ) ≠ 0 := (card_pos_of_elem η).ne'
  have hdiff : (Fintype.card V : ℝ) - (A.card : ℝ) ≠ 0 := (card_sub_pos A hη).ne'
  field_simp
  ring

/-- Ratio of post-merger to pre-merger average area equals the inverse ratio of municipality
counts. -/
theorem area_mean_ratio_merger [Fintype V] [DecidableEq V] (A : Finset V) (η : V) (s : V → ℝ)
    (hη : η ∉ A) (hs : vecMean s ≠ 0) :
    vecMean (mergedArea A η s) / vecMean s =
      (Fintype.card V : ℝ) / (Fintype.card {i : V // i ∉ A} : ℝ) := by
  rw [area_mean_merger_law A η s hη, card_subtype_not_mem_cast A hη]
  have hdiff : (Fintype.card V : ℝ) - (A.card : ℝ) ≠ 0 := (card_sub_pos A hη).ne'
  field_simp
  ring

/-- Mean of the logarithmic area vector expressed as the normalized logarithm of the product
of areas. -/
theorem logArea_mean_eq_log_prod [Fintype V] (s : V → ℝ) (hs : ∀ i, 0 < s i) :
    vecMean (logVec s) = Real.log (∏ i : V, s i) / (Fintype.card V : ℝ) := by
  rw [vecMean_def, Real.log_prod fun i _ => (hs i).ne']
  simp_rw [logVec_apply]

/-- Mean of the logarithmic area vector expressed as the logarithm of the geometric mean
`∏_i s_i^(1/N)` (Section 2.2.1, Footnote 17, L234). -/
theorem logArea_mean_eq_log_geomMean [Fintype V] (s : V → ℝ) (hs : ∀ i, 0 < s i) :
    vecMean (logVec s) =
      Real.log (∏ i : V, (s i) ^ ((1 : ℝ) / (Fintype.card V : ℝ))) := by
  rw [vecMean_def, Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hs i) _).ne']
  simp_rw [logVec_apply, Real.log_rpow (hs _), one_div, inv_mul_eq_div]
  rw [← Finset.sum_div]

/-- Conservation law for the mean of the logarithmic area vector after abolishing `A` into
a surviving municipality `η ∉ A`. -/
theorem logArea_mean_merger_law [Fintype V] [DecidableEq V] (A : Finset V) (η : V) (s : V → ℝ)
    (hη : η ∉ A) (hs : ∀ i, 0 < s i) :
    vecMean (logVec (mergedArea A η s)) =
      (1 + (A.card : ℝ) / ((Fintype.card V : ℝ) - (A.card : ℝ))) * vecMean (logVec s) +
        (1 / ((Fintype.card V : ℝ) - (A.card : ℝ))) *
          Real.log ((∑ i ∈ insert η A, s i) / (∏ j ∈ insert η A, s j)) := by
  let η' : {i : V // i ∉ A} := ⟨η, hη⟩
  have hsum_pos : 0 < ∑ i ∈ insert η A, s i :=
    Finset.sum_pos (fun i _ => hs i) ⟨η, Finset.mem_insert_self η A⟩
  have hprod_pos : 0 < ∏ j ∈ insert η A, s j :=
    Finset.prod_pos fun j _ => hs j
  have hsum_merged :
      ∑ i : {i : V // i ∉ A}, Real.log (mergedArea A η s i) =
        (∑ i : V, Real.log (s i)) +
          Real.log ((∑ i ∈ insert η A, s i) / (∏ j ∈ insert η A, s j)) := by
    have hpoint :
        ∀ i : {i : V // i ∉ A},
          Real.log (mergedArea A η s i) =
            Real.log (s i.1) +
              if i = η' then Real.log (∑ j ∈ insert η A, s j) - Real.log (s η) else 0 := by
      intro i
      rw [mergedArea_apply]
      by_cases hi : i.1 = η
      · have hi' : i = η' := Subtype.ext hi
        subst hi'
        simp only [η', ite_true, ← Finset.sum_insert hη]
        ring
      · have hi' : i ≠ η' := fun h => hi (congrArg Subtype.val h)
        simp only [hi, hi', ite_false, add_zero]
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sum_subtype_not_mem A (fun x => Real.log (s x))]
    have hcompl :
        ∑ i ∈ Aᶜ, Real.log (s i) =
          (∑ i : V, Real.log (s i)) - ∑ j ∈ A, Real.log (s j) := by
      have h := Finset.sum_compl_add_sum A (fun i => Real.log (s i))
      linarith
    have hlog_div :
        Real.log ((∑ i ∈ insert η A, s i) / (∏ j ∈ insert η A, s j)) =
          Real.log (∑ i ∈ insert η A, s i) -
            (Real.log (s η) + ∑ j ∈ A, Real.log (s j)) := by
      rw [Real.log_div hsum_pos.ne' hprod_pos.ne',
        Real.log_prod fun j _ => (hs j).ne',
        Finset.sum_insert (f := fun j => Real.log (s j)) hη]
    linarith
  rw [vecMean_def, vecMean_def, card_subtype_not_mem_cast A hη]
  simp_rw [logVec_apply]
  rw [hsum_merged]
  have hN : (Fintype.card V : ℝ) ≠ 0 := (card_pos_of_elem η).ne'
  have hdiff : (Fintype.card V : ℝ) - (A.card : ℝ) ≠ 0 := (card_sub_pos A hη).ne'
  field_simp
  ring

end AreaMergerLaws

section PopulationIncreaseModel

variable {V : Type*} [Fintype V]

/-- Multiplying every positive population entry by a positive constant `c` shifts the mean
logarithmic population by `log c`. -/
theorem logMean_mul_const [Nonempty V] (p : V → ℝ) (c : ℝ) (hc : 0 < c)
    (hp : ∀ i, 0 < p i) :
    vecMean (logVec (fun i => c * p i)) = Real.log c + vecMean (logVec p) := by
  rw [vecMean_def, vecMean_def]
  have hlog : ∀ i : V, logVec (fun j => c * p j) i = Real.log c + logVec p i := fun i => by
    simp only [logVec_apply]
    exact Real.log_mul hc.ne' (hp i).ne'
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := V)
  field_simp

/-- Multiplying every positive population entry by a positive constant `c` leaves the variance
of the logarithmic population vector invariant. -/
theorem logVar_mul_const [Nonempty V] (p : V → ℝ) (c : ℝ) (hc : 0 < c)
    (hp : ∀ i, 0 < p i) :
    vecVar (logVec (fun i => c * p i)) = vecVar (logVec p) := by
  rw [vecVar_def, vecVar_def, logMean_mul_const p c hc hp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlog : logVec (fun j => c * p j) i = Real.log c + logVec p i := by
    simp only [logVec_apply]
    exact Real.log_mul hc.ne' (hp i).ne'
  rw [hlog]
  ring_nf

/-- Under the uniform multiplicative population increase factor `1 + exp c₂`, the mean
logarithmic population increases by `log (1 + exp c₂)`. -/
theorem popIncrease_logMean [Nonempty V] (p : V → ℝ) (c₂ : ℝ) (hp : ∀ i, 0 < p i) :
    vecMean (logVec (fun i => (1 + Real.exp c₂) * p i)) =
      Real.log (1 + Real.exp c₂) + vecMean (logVec p) :=
  logMean_mul_const p (1 + Real.exp c₂) (by positivity) hp

/-- Under the uniform multiplicative population increase factor `1 + exp c₂`, the variance of
the logarithmic population vector is unchanged. -/
theorem popIncrease_logVar [Nonempty V] (p : V → ℝ) (c₂ : ℝ) (hp : ∀ i, 0 < p i) :
    vecVar (logVec (fun i => (1 + Real.exp c₂) * p i)) = vecVar (logVec p) :=
  logVar_mul_const p (1 + Real.exp c₂) (by positivity) hp

/-- Under the uniform multiplicative population increase `p[k+1] = (1 + exp c₂) p[k]`
(Section 4.1, Eq. (`Eq_Step_1_Governing_Law`), L552), the average population scales by
`1 + exp c₂`. -/
theorem popIncrease_linearMean (p : V → ℝ) (c₂ : ℝ) :
    vecMean (fun i => (1 + Real.exp c₂) * p i) = (1 + Real.exp c₂) * vecMean p := by
  rw [vecMean_def, vecMean_def, ← Finset.mul_sum, mul_div_assoc]

/-- Proportional population rescaling by `T' / T` sets the total population to `T'`. -/
theorem popScale_totalPop (p : V → ℝ) (T' : ℝ) (hT : totalPop p ≠ 0) :
    totalPop (fun i => (T' / totalPop p) * p i) = T' := by
  rw [totalPop_def, ← Finset.mul_sum, ← totalPop_def]
  exact div_mul_cancel₀ T' hT

/-- Proportional population rescaling to a positive target total population `T'` preserves the
variance of the logarithmic population vector. -/
theorem popScale_logVar [Nonempty V] (p : V → ℝ) (T' : ℝ) (hT' : 0 < T')
    (hp : ∀ i, 0 < p i) :
    vecVar (logVec (fun i => (T' / totalPop p) * p i)) = vecVar (logVec p) := by
  have hTpos : 0 < totalPop p := by
    rw [totalPop_def]
    exact Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  exact logVar_mul_const p (T' / totalPop p) (div_pos hT' hTpos) hp

end PopulationIncreaseModel

section ZipfRankSizeLaws

/-- Under Zipf rank-size scaling at constant rank `r`, the year-over-year population ratio
equals `r ^ (-b₁)` times the ratio of the largest municipality's population, where
`b₁ = β₁ - β₀` is the slope increment. -/
theorem zipf_pop_ratio {p₀ p₁ pA₀ pA₁ r β₀ β₁ b₁ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hpA₀ : 0 < pA₀) (hpA₁ : 0 < pA₁) (hr : 0 < r)
    (h₀ : Real.log p₀ = Real.log pA₀ - β₀ * Real.log r)
    (h₁ : Real.log p₁ = Real.log pA₁ - β₁ * Real.log r)
    (hb : β₁ - β₀ = b₁) :
    p₁ / p₀ = r ^ (-b₁) * (pA₁ / pA₀) := by
  have hposL : 0 < p₁ / p₀ := div_pos hp₁ hp₀
  have hposR : 0 < r ^ (-b₁) * (pA₁ / pA₀) :=
    mul_pos (Real.rpow_pos_of_pos hr (-b₁)) (div_pos hpA₁ hpA₀)
  refine Real.log_injOn_pos hposL hposR ?_
  rw [Real.log_div hp₁.ne' hp₀.ne', Real.log_mul (Real.rpow_pos_of_pos hr (-b₁)).ne'
    (div_pos hpA₁ hpA₀).ne', Real.log_rpow hr (-b₁), Real.log_div hpA₁.ne' hpA₀.ne',
    h₀, h₁, ← hb]
  ring

/-- Universal finite-size factor `g(N)` relating the logarithmic population variance to the
squared Zipf rank-size slope `β²`. -/
noncomputable def zipfVarFactor (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i ∈ Finset.Icc 1 N,
      (Real.log (((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) / (i : ℝ))) ^ 2

theorem zipfVarFactor_def (N : ℕ) :
    zipfVarFactor N =
      (1 / (N : ℝ)) *
        ∑ i ∈ Finset.Icc 1 N,
          (Real.log (((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) / (i : ℝ))) ^ 2 := by
  rfl

private lemma prod_fin_succ_eq_factorial (N : ℕ) :
    ∏ k : Fin N, ((k.1 + 1 : ℕ) : ℝ) = (N.factorial : ℝ) := by
  have hnat : ∏ k : Fin N, (k.1 + 1) = N.factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun k => k + 1) N]
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
  exact_mod_cast hnat

private lemma sum_fin_eq_sum_Icc (N : ℕ) (f : ℕ → ℝ) :
    ∑ k : Fin N, f (k.1 + 1) = ∑ i ∈ Finset.Icc 1 N, f i := by
  refine Finset.sum_bij (fun (k : Fin N) _ => k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le k.1), k.2⟩
  · intro k₁ _ k₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨h1, hN⟩
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel h1⟩
  · intro _ _
    rfl

/-- Under exact Zipf rank-size scaling `z i = zA - β * log (r i + 1)`, the empirical mean
equals `zA - β * log (N! ^ (1 / N))`. -/
theorem zipf_logMean {V : Type*} [Fintype V] [Nonempty V]
    (r : V ≃ Fin (Fintype.card V)) (z : V → ℝ) (zA β : ℝ)
    (hz : ∀ i, z i = zA - β * Real.log ((r i).1 + 1 : ℝ)) :
    vecMean z =
      zA - β * Real.log (((Fintype.card V).factorial : ℝ) ^ ((1 : ℝ) / (Fintype.card V : ℝ))) := by
  let N : ℕ := Fintype.card V
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hsum_log :
      ∑ i : V, Real.log ((r i).1 + 1 : ℝ) = Real.log (N.factorial : ℝ) := by
    calc
      ∑ i : V, Real.log ((r i).1 + 1 : ℝ)
          = ∑ k : Fin N, Real.log ((k.1 + 1 : ℕ) : ℝ) := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              Equiv.sum_comp r (fun k : Fin N => Real.log ((k.1 + 1 : ℕ) : ℝ))
      _ = Real.log (∏ k : Fin N, ((k.1 + 1 : ℕ) : ℝ)) := by
            symm
            exact Real.log_prod fun k _ => by positivity
      _ = Real.log (N.factorial : ℝ) := by
            rw [prod_fin_succ_eq_factorial N]
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hsum_z : ∑ i : V, z i = (N : ℝ) * zA - β * Real.log (N.factorial : ℝ) := by
    simp_rw [hz]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_log]
  rw [vecMean_def, hsum_z, Real.log_rpow hfac_pos ((1 : ℝ) / (N : ℝ))]
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  field_simp
  ring

/-- Exact Stirling remainder for `log(N!^(1/N))` (Section 3.3.1, Eq.
(`Eq_Pop_Rank_Mean_Variance_Approx`), L474): for every `N ≥ 1`, the difference between
`log(N!^(1/N))` and `log N - log e + (1 / (2 N)) log (2 π N)` equals
`log (stirlingSeq N / √π) / N ≥ 0`. -/
theorem log_factorial_root_stirling_eq {N : ℕ} (hN : N ≠ 0) :
    Real.log ((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) -
      (Real.log (N : ℝ) - Real.log (Real.exp 1) +
        (1 / (2 * (N : ℝ))) * Real.log (2 * Real.pi * (N : ℝ))) =
      Real.log (Stirling.stirlingSeq N / Real.sqrt Real.pi) / (N : ℝ) ∧
    0 ≤ Real.log (Stirling.stirlingSeq N / Real.sqrt Real.pi) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hsqrt_pi_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hseq_ge : Real.sqrt Real.pi ≤ Stirling.stirlingSeq N := Stirling.sqrt_pi_le_stirlingSeq hN
  have hseq_pos : (0 : ℝ) < Stirling.stirlingSeq N := lt_of_lt_of_le hsqrt_pi_pos hseq_ge
  have hform := Stirling.log_stirlingSeq_formula N
  have hlog_div_e : Real.log ((N : ℝ) / Real.exp 1) = Real.log (N : ℝ) - Real.log (Real.exp 1) :=
    Real.log_div hN_pos.ne' (Real.exp_pos 1).ne'
  have hlog_2piN :
      Real.log (2 * Real.pi * (N : ℝ)) =
        Real.log (2 * (N : ℝ)) + 2 * Real.log (Real.sqrt Real.pi) := by
    have hmul : 2 * Real.pi * (N : ℝ) = (2 * (N : ℝ)) * Real.pi := by ring
    rw [hmul, Real.log_mul (by positivity) Real.pi_pos.ne', Real.log_sqrt Real.pi_pos.le]
    ring
  have hlog_ratio :
      Real.log (Stirling.stirlingSeq N / Real.sqrt Real.pi) =
        Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi) :=
    Real.log_div hseq_pos.ne' hsqrt_pi_pos.ne'
  have hlog_rpow :
      Real.log ((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) =
        Real.log (N.factorial : ℝ) / (N : ℝ) := by
    rw [Real.log_rpow hfac_pos, one_div, inv_mul_eq_div]
  constructor
  · rw [hlog_rpow, hlog_ratio, hform, hlog_div_e, hlog_2piN]
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
    ring
  · refine div_nonneg ?_ hN_pos.le
    exact Real.log_nonneg ((one_le_div hsqrt_pi_pos).mpr hseq_ge)

/-- Asymptotic convergence of the Stirling approximation error in Eq.
(`Eq_Pop_Rank_Mean_Variance_Approx`, L474) to `0` as `N → ∞`. -/
theorem tendsto_log_factorial_root_stirling_error :
    Filter.Tendsto
      (fun N : ℕ =>
        Real.log ((N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))) -
          (Real.log (N : ℝ) - Real.log (Real.exp 1) +
            (1 / (2 * (N : ℝ))) * Real.log (2 * Real.pi * (N : ℝ))))
      Filter.atTop (nhds 0) := by
  have hsqrt_pi_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hratio :
      Filter.Tendsto (fun N : ℕ => Stirling.stirlingSeq N / Real.sqrt Real.pi)
        Filter.atTop (nhds 1) := by
    simpa [div_self hsqrt_pi_pos.ne'] using
      Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
  have hlog :
      Filter.Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq N / Real.sqrt Real.pi))
        Filter.atTop (nhds 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hdiv :
      Filter.Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq N / Real.sqrt Real.pi) / (N : ℝ))
        Filter.atTop (nhds 0) :=
    hlog.div_atTop tendsto_natCast_atTop_atTop
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with N hN
  exact (log_factorial_root_stirling_eq hN).1.symm

/-- Under exact Zipf rank-size scaling `z i = zA - β * log (r i + 1)`, the empirical variance
equals `β² * zipfVarFactor N`. -/
theorem zipf_logVar {V : Type*} [Fintype V] [Nonempty V]
    (r : V ≃ Fin (Fintype.card V)) (z : V → ℝ) (zA β : ℝ)
    (hz : ∀ i, z i = zA - β * Real.log ((r i).1 + 1 : ℝ)) :
    vecVar z = β ^ 2 * zipfVarFactor (Fintype.card V) := by
  let N : ℕ := Fintype.card V
  let g : ℝ := (N.factorial : ℝ) ^ ((1 : ℝ) / (N : ℝ))
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hg_pos : 0 < g := Real.rpow_pos_of_pos hfac_pos ((1 : ℝ) / (N : ℝ))
  rw [vecVar_def, zipf_logMean r z zA β hz, zipfVarFactor_def]
  have hterm :
      ∀ i : V,
        (zA - β * Real.log g - z i) ^ 2 =
          β ^ 2 * (Real.log (g / ((r i).1 + 1 : ℝ))) ^ 2 := by
    intro i
    have hr_pos : (0 : ℝ) < ((r i).1 : ℝ) + 1 := by positivity
    rw [hz i, Real.log_div hg_pos.ne' hr_pos.ne']
    ring
  have hsum :
      ∑ i : V, (zA - β * Real.log g - z i) ^ 2 =
        β ^ 2 * ∑ i : V, (Real.log (g / ((r i).1 + 1 : ℝ))) ^ 2 := by
    simp_rw [hterm]
    rw [← Finset.mul_sum]
  rw [hsum]
  have hreindex :
      ∑ i : V, (Real.log (g / ((r i).1 + 1 : ℝ))) ^ 2 =
        ∑ i ∈ Finset.Icc 1 N, (Real.log (g / (i : ℝ))) ^ 2 := by
    calc
      ∑ i : V, (Real.log (g / ((r i).1 + 1 : ℝ))) ^ 2
          = ∑ k : Fin N, (Real.log (g / ((k.1 + 1 : ℕ) : ℝ))) ^ 2 := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              Equiv.sum_comp r (fun k : Fin N => (Real.log (g / ((k.1 + 1 : ℕ) : ℝ))) ^ 2)
      _ = ∑ i ∈ Finset.Icc 1 N, (Real.log (g / (i : ℝ))) ^ 2 :=
            sum_fin_eq_sum_Icc N (fun i => (Real.log (g / (i : ℝ))) ^ 2)
  rw [hreindex]
  ring

/-- Comparing the complementary cumulative distribution functions of the rank-size law and a
power-law distribution at two distinct positive values yields `β = 1 / (τ - 1)`. -/
theorem zipf_slope_eq_inv_powerLaw_sub_one {N xA xmin τ β x₁ x₂ : ℝ}
    (hN : 0 < N) (hxA : 0 < xA) (hxmin : 0 < xmin) (hβ : β ≠ 0)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hne : x₁ ≠ x₂)
    (heq₁ : (x₁ / xmin) ^ (-(τ - 1)) = (1 / N) * (x₁ / xA) ^ (-(1 / β)))
    (heq₂ : (x₂ / xmin) ^ (-(τ - 1)) = (1 / N) * (x₂ / xA) ^ (-(1 / β))) :
    β = 1 / (τ - 1) := by
  have hlog : ∀ {x : ℝ}, 0 < x →
      (x / xmin) ^ (-(τ - 1)) = (1 / N) * (x / xA) ^ (-(1 / β)) →
      -(τ - 1) * (Real.log x - Real.log xmin) =
        Real.log (1 / N) + -(1 / β) * (Real.log x - Real.log xA) := by
    intro x hx heq
    have h1 : 0 < x / xmin := div_pos hx hxmin
    have h2 : 0 < x / xA := div_pos hx hxA
    have h3 : 0 < 1 / N := div_pos one_pos hN
    have h4 : 0 < (x / xA) ^ (-(1 / β)) := Real.rpow_pos_of_pos h2 _
    have hcongr := congrArg Real.log heq
    rw [Real.log_rpow h1, Real.log_mul h3.ne' h4.ne', Real.log_rpow h2,
      Real.log_div hx.ne' hxmin.ne', Real.log_div hx.ne' hxA.ne'] at hcongr
    exact hcongr
  have hl₁ := hlog hx₁ heq₁
  have hl₂ := hlog hx₂ heq₂
  have hsub : (-(τ - 1) - -(1 / β)) * (Real.log x₁ - Real.log x₂) = 0 := by
    linarith
  have hlog_ne : Real.log x₁ - Real.log x₂ ≠ 0 := by
    intro hzero
    exact hne (Real.log_injOn_pos hx₁ hx₂ (sub_eq_zero.mp hzero))
  have hexp : τ - 1 = 1 / β := by
    have hcoeff : -(τ - 1) - -(1 / β) = 0 := (mul_eq_zero.mp hsub).resolve_right hlog_ne
    linarith
  have htau : τ - 1 ≠ 0 := by
    rw [hexp]
    exact one_div_ne_zero hβ
  rw [eq_div_iff htau, hexp, mul_one_div_cancel hβ]

end ZipfRankSizeLaws

section AbolishmentIndexLaws

variable {V : Type*} [Fintype V]

/-- For a non-isolated municipality with positive populations and positive areas, the
abolishment likelihood index is strictly positive. -/
theorem abolishmentIndex_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (p s : V → ℝ) (i : V) (hdeg : 0 < G.degree i) (hp : ∀ j, 0 < p j)
    (hs : ∀ j, 0 < s j) :
    0 < abolishmentIndex G p s i := by
  rw [abolishmentIndex_def]
  have hne_nb : (G.neighborFinset i).Nonempty := Finset.card_pos.mp hdeg
  have hnum₁ : 0 < ∑ j ∈ G.neighborFinset i, p j :=
    Finset.sum_pos (fun j _ => hp j) hne_nb
  have hden₁ : 0 < (G.degree i : ℝ) * p i :=
    mul_pos (Nat.cast_pos.mpr hdeg) (hp i)
  have hmean : 0 < vecMean s := by
    rw [vecMean_def]
    have hne_univ : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
    have : Nonempty V := ⟨i⟩
    exact div_pos (Finset.sum_pos (fun j _ => hs j) hne_univ)
      (Nat.cast_pos.mpr Fintype.card_pos)
  exact add_pos (div_pos hnum₁ hden₁)
    (mul_pos (by norm_num) (div_pos hmean (hs i)))

/-- The abolishment likelihood index is invariant under independent positive rescalings of the
population vector `p` and the area vector `s`. -/
theorem abolishmentIndex_scale_invariant (G : SimpleGraph V) [DecidableRel G.Adj]
    (p s : V → ℝ) (c₁ c₂ : ℝ) (i : V) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    abolishmentIndex G (fun j => c₁ * p j) (fun j => c₂ * s j) i =
      abolishmentIndex G p s i := by
  rw [abolishmentIndex_def, abolishmentIndex_def, vecMean_def, vecMean_def,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 :
      (c₁ * ∑ j ∈ G.neighborFinset i, p j) / ((G.degree i : ℝ) * (c₁ * p i)) =
        (∑ j ∈ G.neighborFinset i, p j) / ((G.degree i : ℝ) * p i) := by
    rw [mul_left_comm (G.degree i : ℝ) c₁ (p i), mul_div_mul_left _ _ hc₁.ne']
  have h2 :
      (c₂ * ∑ j : V, s j) / (Fintype.card V : ℝ) / (c₂ * s i) =
        (∑ j : V, s j) / (Fintype.card V : ℝ) / s i := by
    rw [mul_div_assoc, mul_div_mul_left _ _ hc₂.ne']
  rw [h1, h2]

end AbolishmentIndexLaws

end

end Papers.arxiv_2311_06041
